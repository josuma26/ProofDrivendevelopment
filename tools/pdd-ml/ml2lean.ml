(* pdd-ml: translate a pure OCaml subset to Lean 4 (shallow embedding), like pdd-ts for TypeScript.

     ml2lean <pkg> <unit-relative-src> <out.lean> <conform.ml|-> <N> <A.cmt> <B.cmt> ...

   Reads the typed trees the compiler leaves in .cmt files (ocamlc -bin-annot), modules in
   dependency order, and writes
     <out.lean>     the definitions, one namespace per module: ml.<pkg>.<Module>
     <conform.ml>   (N > 0) an OCaml program that runs every monomorphic first-order function on N
                    random inputs and prints a Lean `#guard f args == result` per case: native
                    OCaml ≡ extracted Lean is the check of this translator (tools/pdd extract).

   The subset (v0); everything else is REJECTED with a reason, never guessed:
     types   int ↦ ML.int (63-bit, wrapping: PDD/OCaml.lean), bool, string (ASCII literals), unit,
             'a list, 'a option, ('a, 'e) result ↦ ML.result, tuples, arrows; type declarations:
             variants (recursive, mutually recursive, parameterised; not GADTs or inline records)
             ↦ inductive, immutable records ↦ structure, abbreviations ↦ abbrev.
     values  top-level `let` / `let rec … and …` (↦ def / mutual; Lean must see the recursion is
             structural or well-founded), `function` cases ↦ equations.
     exprs   variables, constants, application (not labelled/optional arguments), fun, local
             non-recursive let (variable/tuple patterns), match (exhaustive, no `when`, no
             exception cases, or-patterns at the top of a case), if-then-else, constructors,
             tuples, records (build, field, `with`), the Stdlib functions listed in [builtins].
     ints    + - * and unary -, / and mod only by a nonzero literal (no Division_by_zero).
   Not in v0: exceptions, mutation (ref, arrays, mutable fields), loops, sequencing, char, float,
   modules/functors, objects, polymorphic variants, GADTs, labelled arguments, int/char patterns. *)

open Types
open Typedtree

exception Reject of Location.t * string

let reject loc msg = raise (Reject (loc, msg))
let errors : (Location.t * string) list ref = ref []

let where (loc : Location.t) =
  let p = loc.loc_start in
  Printf.sprintf "%s:%d:%d" p.pos_fname p.pos_lnum (p.pos_cnum - p.pos_bol + 1)

let attempt f = try Some (f ()) with Reject (loc, m) -> errors := (loc, m) :: !errors; None

(* ── names ──────────────────────────────────────────────────────────────────────────────────── *)

let lean_keywords =
  [ "def"; "at"; "from"; "have"; "show"; "by"; "where"; "structure"; "inductive"; "instance";
    "theorem"; "example"; "universe"; "variable"; "mutual"; "deriving"; "import"; "export";
    "return"; "unless"; "catch"; "finally"; "break"; "continue"; "mut"; "local"; "abbrev";
    "axiom"; "opaque"; "calc"; "this"; "suffices"; "obtain"; "nomatch"; "nofun"; "namespace";
    "section"; "end"; "notation"; "infix"; "prefix"; "macro"; "syntax"; "set_option"; "attribute";
    "private"; "protected"; "partial"; "unsafe"; "noncomputable"; "Type"; "Prop"; "Sort"; "fun";
    "let"; "in"; "if"; "then"; "else"; "match"; "with"; "do"; "for"; "try"; "open"; "class";
    "exists"; "decreasing_by"; "termination_by"; "omit"; "include"; "then"; "deriving"; "extends" ]

let esc s = if List.mem s lean_keywords then "«" ^ s ^ "»" else s

let pkg = ref ""
let pkg_mods : string list ref = ref []
let cur_mod = ref ""
let qualify_all = ref false (* conformance: fully qualified Lean names *)
let is_actor = ref false

let is_pkg_mod m = List.mem m !pkg_mods
let lean_ns m = Printf.sprintf "ml.%s.%s" !pkg m

(* a name defined in package module [m] *)
let in_mod m x = if !qualify_all then lean_ns m ^ "." ^ esc x else if m = !cur_mod then esc x else m ^ "." ^ esc x

(* ── types ──────────────────────────────────────────────────────────────────────────────────── *)

let greek = [| "α"; "β"; "γ"; "δ"; "ε"; "ζ"; "η"; "θ" |]

(* type variables of the definition being translated: id ↦ Lean name, in order of appearance *)
type tvars = { names : (int, string) Hashtbl.t; mutable order : string list; mutable beq : string list }

let new_tvars () = { names = Hashtbl.create 8; order = []; beq = [] }

let tvar tv t =
  let id = get_id t in
  match Hashtbl.find_opt tv.names id with
  | Some n -> n
  | None ->
      let k = Hashtbl.length tv.names in
      let n = if k < Array.length greek then greek.(k) else Printf.sprintf "τ%d" k in
      Hashtbl.add tv.names id n;
      tv.order <- tv.order @ [ n ];
      n

(* the Lean name of a type constructor (without its arguments) *)
let type_name loc (p : Path.t) =
  if Path.same p Predef.path_int then "ML.int"
  else if Path.same p Predef.path_bool then "Bool"
  else if Path.same p Predef.path_string then "String"
  else if Path.same p Predef.path_unit then "Unit"
  else if Path.same p Predef.path_list then "List"
  else if Path.same p Predef.path_option then "Option"
  else
    match p with
    | Pdot (Pident m, "result") when Ident.name m = "Stdlib" -> "ML.result"
    | Pident id -> in_mod !cur_mod (Ident.name id)
    | Pdot (Pident m, x) when is_pkg_mod (Ident.name m) -> in_mod (Ident.name m) x
    | _ -> reject loc ("type `" ^ Path.name p ^ "` is not in the subset (char, float, … are not)")

(* ports: record types of functions marked [@@pdd.port], (module, name) ↦ fields *)
let ports : ((string * string) * (string * type_expr list * type_expr) list) list ref = ref []
let port_of_path (p : Path.t) = match p with
  | Pident id -> List.assoc_opt (!cur_mod, Ident.name id) !ports |> Option.map (fun f -> ((!cur_mod, Ident.name id), f))
  | Pdot (Pident m, x) -> List.assoc_opt (Ident.name m, x) !ports |> Option.map (fun f -> ((Ident.name m, x), f))
  | _ -> None
let is_port_path p = port_of_path p <> None
let is_port_type t = match get_desc t with Tconstr (p, _, _) -> is_port_path p | _ -> false
let rec mentions_port t = match get_desc t with
  | Tconstr (p, args, _) -> is_port_path p || List.exists mentions_port args
  | Tarrow (_, a, b, _) -> mentions_port a || mentions_port b
  | Ttuple ts -> List.exists mentions_port ts
  | Tpoly (t, _) -> mentions_port t
  | _ -> false

let rec ty ?(atom = false) tv loc t =
  let par s = if atom then "(" ^ s ^ ")" else s in
  match get_desc t with
  | Tconstr (p, [], _) when is_port_path p -> par (type_name loc p ^ " σ")
  | Tvar _ | Tunivar _ -> tvar tv t
  | Tarrow (Nolabel, a, b, _) -> par (ty ~atom:true tv loc a ^ " → " ^ ty tv loc b)
  | Tarrow _ -> reject loc "labelled or optional arguments are not in the subset"
  | Ttuple ts -> "(" ^ String.concat " × " (List.map (ty ~atom:true tv loc) ts) ^ ")"
  | Tconstr (p, [], _) -> type_name loc p
  | Tconstr (p, args, _) -> par (type_name loc p ^ " " ^ String.concat " " (List.map (ty ~atom:true tv loc) args))
  | Tpoly (t, []) -> ty ~atom tv loc t
  | _ -> reject loc "this type is not in the subset (objects, polymorphic variants, …)"

let rec has_arrow t =
  match get_desc t with
  | Tarrow _ -> true
  | Ttuple ts -> List.exists has_arrow ts
  | Tconstr (_, args, _) -> List.exists has_arrow args
  | _ -> false

let rec tvars_of t acc =
  match get_desc t with
  | Tvar _ | Tunivar _ -> if List.exists (fun u -> get_id u = get_id t) acc then acc else acc @ [ t ]
  | Tarrow (_, a, b, _) -> tvars_of b (tvars_of a acc)
  | Ttuple ts -> List.fold_left (fun acc t -> tvars_of t acc) acc ts
  | Tconstr (_, args, _) -> List.fold_left (fun acc t -> tvars_of t acc) acc args
  | Tpoly (t, _) -> tvars_of t acc
  | _ -> acc

let is_path p t = match get_desc t with Tconstr (q, _, _) -> Path.same p q | _ -> false

(* ── strings ────────────────────────────────────────────────────────────────────────────────── *)

let lean_string loc s =
  let b = Buffer.create (String.length s + 2) in
  Buffer.add_char b '"';
  String.iter
    (fun c ->
      match c with
      | '"' -> Buffer.add_string b "\\\""
      | '\\' -> Buffer.add_string b "\\\\"
      | '\n' -> Buffer.add_string b "\\n"
      | '\t' -> Buffer.add_string b "\\t"
      | c when Char.code c >= 32 && Char.code c < 127 -> Buffer.add_char b c
      | _ -> reject loc "string literals must be ASCII (OCaml strings are bytes; Lean's are Unicode)")
    s;
  Buffer.add_char b '"';
  Buffer.contents b

(* ── expressions ────────────────────────────────────────────────────────────────────────────── *)

(* Every compound result is parenthesised, so results compose without precedence questions.
   Multi-line results are relative to their first column; [indent] shifts the following lines. *)
let indent n s = String.concat ("\n" ^ String.make n ' ') (String.split_on_char '\n' s)

let bin op = function [ a; b ] -> "(" ^ a ^ " " ^ op ^ " " ^ b ^ ")" | _ -> assert false
let app f args = "(" ^ String.concat " " (f :: args) ^ ")"
let fn f = fun args -> app f args

(* Stdlib functions in the subset: name ↦ arity, template over the translated arguments. *)
let builtins : (string * (int * (string list -> string))) list =
  [ ("Stdlib.+", (2, bin "+")); ("Stdlib.-", (2, bin "-")); ("Stdlib.*", (2, bin "*"));
    ("Stdlib.~-", (1, fun a -> "(-" ^ List.hd a ^ ")"));
    ("Stdlib.&&", (2, bin "&&")); ("Stdlib.||", (2, bin "||"));
    ("Stdlib.not", (1, fun a -> "(!" ^ List.hd a ^ ")"));
    ("Stdlib.^", (2, bin "++")); ("Stdlib.@", (2, bin "++"));
    ("Stdlib.fst", (1, fn "Prod.fst")); ("Stdlib.snd", (1, fn "Prod.snd"));
    ("Stdlib.max", (2, fn "ML.max")); ("Stdlib.min", (2, fn "ML.min")); ("Stdlib.abs", (1, fn "ML.abs"));
    ("Stdlib.succ", (1, fn "ML.succ")); ("Stdlib.pred", (1, fn "ML.pred"));
    ("Stdlib.max_int", (0, fun _ -> "ML.int.max_int")); ("Stdlib.min_int", (0, fun _ -> "ML.int.min_int"));
    ("Stdlib.string_of_int", (1, fn "ML.string_of_int")); ("Stdlib.string_of_bool", (1, fn "ML.string_of_bool"));
    ("Stdlib.!", (1, fun a -> List.hd a));
    ("Stdlib.|>", (2, function [ x; f ] -> app f [ x ] | _ -> assert false));
    ("Stdlib.@@", (2, function [ f; x ] -> app f [ x ] | _ -> assert false));
    ("Stdlib.List.map", (2, fn "List.map")); ("Stdlib.List.filter", (2, fn "List.filter"));
    ("Stdlib.List.filter_map", (2, fn "List.filterMap")); ("Stdlib.List.concat_map", (2, fn "List.flatMap"));
    ("Stdlib.List.find_opt", (2, fn "List.find?")); ("Stdlib.List.fold_left", (3, fn "List.foldl"));
    ("Stdlib.List.rev", (1, fn "List.reverse")); ("Stdlib.List.append", (2, bin "++"));
    ("Stdlib.List.concat", (1, fn "List.flatten")); ("Stdlib.List.flatten", (1, fn "List.flatten"));
    ("Stdlib.List.length", (1, fn "ML.List.length")); ("Stdlib.List.exists", (2, fn "ML.List.«exists»"));
    ("Stdlib.List.for_all", (2, fn "ML.List.for_all")); ("Stdlib.List.mem", (2, fn "ML.List.mem"));
    ("Stdlib.List.fold_right", (3, fn "ML.List.fold_right")); ("Stdlib.List.assoc_opt", (2, fn "ML.List.assoc_opt"));
    ("Stdlib.List.mem_assoc", (2, fn "ML.List.mem_assoc")); ("Stdlib.List.mapi", (2, fn "ML.List.mapi"));
    ("Stdlib.String.concat", (2, fn "ML.String.concat")); ("Stdlib.String.length", (1, fn "ML.String.length"));
    ("Stdlib.String.equal", (2, bin "=="));
    ("Stdlib.Option.is_some", (1, fn "Option.isSome")); ("Stdlib.Option.is_none", (1, fn "Option.isNone"));
    ("Stdlib.Option.map", (2, fn "Option.map")) ]

(* builtins that need a type check of their (first) argument: equality and ordering *)
let comparisons = [ ("Stdlib.=", "=="); ("Stdlib.<>", "!="); ("Stdlib.<", "<"); ("Stdlib.>", ">");
                    ("Stdlib.<=", "≤"); ("Stdlib.>=", "≥") ]
(* functions that compare with OCaml's structural equality on their first argument's type *)
let uses_eq = [ "Stdlib.List.mem"; "Stdlib.List.assoc_opt"; "Stdlib.List.mem_assoc" ]

let fresh = ref 0
let gensym base = incr fresh; Printf.sprintf "%s_%d" base !fresh

let rec expr tv (e : expression) : string =
  let loc = e.exp_loc in
  match e.exp_desc with
  | Texp_ident (p, _, _) -> ident tv loc p e.exp_type []
  | Texp_constant c -> constant loc c
  | Texp_let (Nonrecursive, vbs, body) ->
      let binds =
        List.map
          (fun vb ->
            (match vb.vb_pat.pat_desc with
             | Tpat_var _ | Tpat_tuple _ | Tpat_any -> ()
             | _ -> reject vb.vb_loc "local `let` patterns: a variable or a tuple");
            "let " ^ pat tv vb.vb_pat ^ " := " ^ indent 2 (expr tv vb.vb_expr))
          vbs
      in
      "(" ^ String.concat "\n " binds ^ "\n " ^ indent 1 (expr tv body) ^ ")"
  | Texp_let (Recursive, _, _) -> reject loc "local `let rec`: define the function at the top level"
  | Texp_function (params, body) ->
      let ps, wrap = params_of tv params in
      let body = fun_body tv body in
      "(fun " ^ String.concat " " ps ^ " =>\n  " ^ indent 2 (wrap body) ^ ")"
  | Texp_apply (f, args) ->
      let args =
        List.map
          (function
            | Asttypes.Nolabel, Some a -> a
            | _, None -> reject loc "partial application with labelled arguments"
            | _ -> reject loc "labelled or optional arguments are not in the subset")
          args
      in
      (match f.exp_desc with
       | Texp_ident (p, _, _) -> ident tv loc p f.exp_type args
       | _ -> app (expr tv f) (List.map (expr tv) args))
  | Texp_match (_, _, _ :: _, _) -> reject loc "`exception` cases: exceptions are not in the subset"
  | Texp_match (_, _, _, Partial) -> reject loc "this match is not exhaustive (OCaml would raise Match_failure)"
  | Texp_match (s, cases, [], Total) ->
      let cases =
        List.map
          (fun c ->
            match split_pattern c.c_lhs with
            | Some v, None -> (v, c.c_guard, c.c_rhs)
            | _ -> reject c.c_lhs.pat_loc "`exception` patterns are not in the subset")
          cases
      in
      "(match " ^ expr tv s ^ " with" ^ arms tv cases ^ ")"
  | Texp_tuple es -> "(" ^ String.concat ", " (List.map (expr tv) es) ^ ")"
  | Texp_construct (_, cd, args) -> construct tv loc cd (List.map (expr tv) args)
  | Texp_record { fields; extended_expression = Some r; _ } ->
      let ups =
        Array.to_list fields
        |> List.filter_map (function
             | lbl, Overridden (_, e) -> Some (esc lbl.lbl_name ^ " := " ^ indent 2 (expr tv e))
             | _, Kept _ -> None)
      in
      "{ " ^ expr tv r ^ " with " ^ String.concat ", " ups ^ " }"
  | Texp_record { fields; extended_expression = None; _ } ->
      let fs =
        Array.to_list fields
        |> List.map (function
             | lbl, Overridden (_, e) -> esc lbl.lbl_name ^ " := " ^ indent 2 (expr tv e)
             | _, Kept _ -> reject loc "record field kept without `with`")
      in
      "({ " ^ String.concat ", " fs ^ " } : " ^ ty tv loc e.exp_type ^ ")"
  | Texp_field (r, _, lbl) ->
      if (match lbl.lbl_mut with Asttypes.Mutable -> true | _ -> false) then reject loc "mutable fields"
      else "(" ^ expr tv r ^ ")." ^ esc lbl.lbl_name
  | Texp_ifthenelse (c, t, Some f) ->
      "(if " ^ cond tv c ^ " then\n  " ^ indent 2 (expr tv t) ^ "\nelse\n  " ^ indent 2 (expr tv f) ^ ")"
  | Texp_ifthenelse (_, _, None) -> reject loc "`if` without `else` (a unit effect)"
  | Texp_open (_, e) -> expr tv e
  | Texp_sequence _ -> reject loc "sequencing (`;`): effects are not in the subset"
  | Texp_while _ | Texp_for _ -> reject loc "loops: use recursion"
  | Texp_try _ -> reject loc "`try`: exceptions are not in the subset"
  | Texp_setfield _ | Texp_array _ -> reject loc "mutation and arrays are not in the subset"
  | Texp_assert _ -> reject loc "`assert`: exceptions are not in the subset"
  | _ -> reject loc "this expression is not in the subset"

(* a condition: comparisons as decidable propositions, other booleans as they are *)
and cond tv c =
  match c.exp_desc with
  | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, [ (Nolabel, Some a); (Nolabel, Some b) ])
    when List.mem_assoc (Path.name p) comparisons && List.assoc (Path.name p) comparisons <> "=="
         && List.assoc (Path.name p) comparisons <> "!=" ->
      ordered tv c.exp_loc a;
      "(" ^ expr tv a ^ " " ^ List.assoc (Path.name p) comparisons ^ " " ^ expr tv b ^ ")"
  | _ -> expr tv c

and ordered tv loc a =
  if not (is_path Predef.path_int a.exp_type || is_path Predef.path_string a.exp_type) then
    reject loc "ordering (<, >, <=, >=) is in the subset for int and string only";
  ignore tv

and equality tv loc t =
  if has_arrow t then reject loc "equality on functions (OCaml raises Invalid_argument)";
  List.iter (fun v -> let n = tvar tv v in if not (List.mem n tv.beq) then tv.beq <- tv.beq @ [ n ]) (tvars_of t [])

and ident ?targs tv loc (p : Path.t) (fty : type_expr) (args : expression list) =
  let name = Path.name p in
  let targs = match targs with Some t -> t | None -> List.map (expr tv) args in
  let local () =
    match p with
    | Pident id -> esc (Ident.name id)
    | Pdot (Pident m, x) when is_pkg_mod (Ident.name m) -> in_mod (Ident.name m) x
    | _ -> reject loc ("`" ^ name ^ "` is not in the subset (no model of it in PDD/OCaml.lean)")
  in
  let arg_ty () = match get_desc fty with Tarrow (_, a, _, _) -> a | _ -> fty in
  if String.length name > 7 && String.sub name 0 7 = "Stdlib." then
    if List.mem_assoc name comparisons then begin
      let op = List.assoc name comparisons in
      (match args with
       | a :: _ -> if op = "==" || op = "!=" then equality tv loc a.exp_type else ordered tv loc a
       | [] -> if op = "==" || op = "!=" then equality tv loc (arg_ty ()) else reject loc "unapplied ordering");
      let tmpl = if op = "==" || op = "!=" then bin op else fun a -> "(decide " ^ bin op a ^ ")" in
      saturate 2 tmpl targs
    end
    else if name = "Stdlib./" || name = "Stdlib.mod" then begin
      (match args with
       | [ _; { exp_desc = Texp_constant (Const_int n); _ } ] when n <> 0 -> ()
       | _ -> reject loc "`/` and `mod` only by a nonzero literal (OCaml raises Division_by_zero)");
      saturate 2 (fn (if name = "Stdlib./" then "ML.int.div" else "ML.int.rem")) targs
    end
    else
      match List.assoc_opt name builtins with
      | Some _ when List.mem name [ "Stdlib.max"; "Stdlib.min" ] && not (is_path Predef.path_int (arg_ty ())) ->
          reject loc "max/min are in the subset for int only (annotate the argument: `(x : int)`)"
      | Some (n, tmpl) ->
          if List.mem name uses_eq then equality tv loc (arg_ty ());
          saturate n tmpl targs
      | None ->
          reject loc ("`" ^ name ^ "` is not in the subset (no model of it in PDD/OCaml.lean"
                      ^ (if List.mem name [ "Stdlib.List.hd"; "Stdlib.List.tl"; "Stdlib.List.nth"; "Stdlib.List.assoc";
                                            "Stdlib.failwith"; "Stdlib.raise"; "Stdlib.invalid_arg" ]
                         then "; it raises: use match / option" else "") ^ ")")
  else if targs = [] then local ()
  else app (local ()) targs

(* a builtin of arity [n] applied to [args]: missing arguments become a lambda, extra ones applied *)
and saturate n tmpl args =
  let k = List.length args in
  if k = n then tmpl args
  else if k > n then
    let rec split i l = if i = 0 then ([], l) else match l with x :: r -> let a, b = split (i - 1) r in (x :: a, b) | [] -> ([], []) in
    let now, rest = split n args in
    app (tmpl now) rest
  else
    let xs = List.init (n - k) (fun _ -> gensym "x") in
    "(fun " ^ String.concat " " xs ^ " => " ^ tmpl (args @ xs) ^ ")"

and constant loc = function
  | Const_int n -> Printf.sprintf "(%d : ML.int)" n
  | Const_string (s, _, _) -> lean_string loc s
  | _ -> reject loc "only int and string constants are in the subset"

and construct tv loc (cd : constructor_description) args =
  match (cd.cstr_name, args) with
  | "[]", [] -> "[]"
  | "::", [ a; b ] -> "(" ^ a ^ " :: " ^ b ^ ")"
  | "None", [] when is_path Predef.path_option cd.cstr_res -> "none"
  | "Some", [ a ] when is_path Predef.path_option cd.cstr_res -> "(some " ^ a ^ ")"
  | ("true" | "false"), [] -> cd.cstr_name
  | "()", [] -> "()"
  | c, args ->
      if cd.cstr_inlined <> None then reject loc "inline records in constructors";
      let t = match get_desc cd.cstr_res with Tconstr (p, _, _) -> type_name loc p | _ -> reject loc "constructor" in
      let c = t ^ "." ^ esc c in
      ignore tv;
      if args = [] then c else app c args

and pat tv (p : pattern) : string =
  let loc = p.pat_loc in
  match p.pat_desc with
  | Tpat_any -> "_"
  | Tpat_var (id, _, _) -> esc (Ident.name id)
  | Tpat_alias ({ pat_desc = Tpat_any; _ }, id, _, _) -> esc (Ident.name id)
  | Tpat_alias (q, id, _, _) -> esc (Ident.name id) ^ "@" ^ pat tv q
  | Tpat_constant (Const_string (s, _, _)) -> lean_string loc s
  | Tpat_constant _ -> reject loc "int/char patterns are not in the subset (compare with `=` instead)"
  | Tpat_tuple ps -> "(" ^ String.concat ", " (List.map (pat tv) ps) ^ ")"
  | Tpat_construct (_, cd, ps, _) -> construct tv loc cd (List.map (pat tv) ps)
  | Tpat_record (fields, _) ->
      let all = match fields with (_, l, _) :: _ -> Array.to_list l.lbl_all | [] -> [] in
      let one l =
        match List.find_opt (fun (_, l', _) -> l'.lbl_name = l.lbl_name) fields with
        | Some (_, _, q) -> esc l.lbl_name ^ " := " ^ pat tv q
        | None -> esc l.lbl_name ^ " := _"
      in
      "{ " ^ String.concat ", " (List.map one all) ^ " }"
  | Tpat_or _ -> reject loc "or-patterns inside a pattern (only at the top of a case)"
  | _ -> reject loc "this pattern is not in the subset"

and alternatives (p : pattern) = match p.pat_desc with Tpat_or (a, b, _) -> alternatives a @ alternatives b | _ -> [ p ]

and arms tv cases =
  String.concat ""
    (List.map
       (fun (p, guard, rhs) ->
         if guard <> None then reject p.pat_loc "`when` guards are not in the subset yet";
         let lhs = String.concat " | " (List.map (pat tv) (alternatives p)) in
         "\n  | " ^ lhs ^ " =>\n    " ^ indent 4 (expr tv rhs))
       cases)

(* parameters: (x : T) binders, and a wrapper matching non-variable patterns *)
and params_of tv params =
  let one fp =
    match fp.fp_kind with
    | Tparam_optional_default _ -> reject fp.fp_loc "optional arguments are not in the subset"
    | Tparam_pat p -> (
        if fp.fp_arg_label <> Nolabel then reject fp.fp_loc "labelled arguments are not in the subset";
        match p.pat_desc with
        | Tpat_var (id, _, _) | Tpat_alias ({ pat_desc = Tpat_any; _ }, id, _, _) ->
            ("(" ^ esc (Ident.name id) ^ " : " ^ ty tv p.pat_loc p.pat_type ^ ")", None)
        | Tpat_any -> ("(_ : " ^ ty tv p.pat_loc p.pat_type ^ ")", None)
        | _ ->
            if fp.fp_partial = Partial then reject fp.fp_loc "this parameter pattern is not exhaustive";
            let x = gensym "p" in
            ("(" ^ x ^ " : " ^ ty tv p.pat_loc p.pat_type ^ ")", Some (x, p)))
  in
  let ps = List.map one params in
  let wrap body =
    List.fold_right
      (fun (_, m) body ->
        match m with
        | None -> body
        | Some (x, p) -> "(match " ^ x ^ " with\n  | " ^ pat tv p ^ " =>\n    " ^ indent 4 body ^ ")")
      ps body
  in
  (List.map fst ps, wrap)

and fun_body tv = function
  | Tfunction_body e -> expr tv e
  | Tfunction_cases { cases; partial; loc; _ } ->
      if partial = Partial then reject loc "this `function` is not exhaustive";
      let x = gensym "x" in
      let t = match cases with c :: _ -> ty tv loc c.c_lhs.pat_type | [] -> reject loc "empty function" in
      "fun (" ^ x ^ " : " ^ t ^ ") => (match " ^ x ^ " with"
      ^ arms tv (List.map (fun c -> (c.c_lhs, c.c_guard, c.c_rhs)) cases) ^ ")"

(* ── effects: local state, errors, ports ───────────────────────────────────────────────────────

   A top-level function has an effect level:
     0  pure: translated by [expr];
     1  local state only (`ref`, `!`, `:=`, `;`, `for`, `List.iter`, `if` without `else`): pure from
        the outside, translated as `Id.run do …` with `let mut` variables;
     2  errors or ports (`failwith`, `raise (Failure _)`, `try`, a call through a [@@pdd.port]
        record, a call to a level-2 function): `{σ : Type} → … → PDD.Eff.M σ R`, the monad pdd-ts
        uses (PDD/Eff.lean), so specs and reasoning are shared. *)

let eff_tops : (string * string, int * bool) Hashtbl.t = Hashtbl.create 16 (* level, uses a port *)
let top_idents : Ident.t list ref = ref []
let loops : (string * string) list ref = ref [] (* functions with `for` loops: sampled with small ints *)
let has_for (e : expression) =
  let found = ref false in
  let it = { Tast_iterator.default_iterator with
             expr = (fun self e -> (match e.exp_desc with Texp_for _ -> found := true | _ -> ()); Tast_iterator.default_iterator.expr self e) } in
  it.expr it e; !found

let lookup_top (p : Path.t) = match p with
  | Pident id -> if List.exists (Ident.same id) !top_idents then Hashtbl.find_opt eff_tops (!cur_mod, Ident.name id) else None
  | Pdot (Pident m, x) when is_pkg_mod (Ident.name m) -> Hashtbl.find_opt eff_tops (Ident.name m, x)
  | _ -> None

let eff_level (e : expression) : int * bool =
  let lvl = ref 0 and port = ref false in
  let bump n = if n > !lvl then lvl := n in
  let it =
    { Tast_iterator.default_iterator with
      expr = (fun self e ->
        (match e.exp_desc with
         | Texp_ident (p, _, _) -> (
             match Path.name p with
             | "Stdlib.ref" | "Stdlib.:=" | "Stdlib.List.iter" -> bump 1
             | "Stdlib.failwith" | "Stdlib.raise" -> bump 2
             | _ -> (match lookup_top p with Some (2, up) -> bump 2; if up then port := true | _ -> ()))
         | Texp_sequence _ | Texp_for _ | Texp_while _ | Texp_ifthenelse (_, _, None) -> bump 1
         | Texp_try _ -> bump 2
         | Texp_field (r, _, _) when is_port_type r.exp_type -> bump 2; port := true
         | _ -> ());
        Tast_iterator.default_iterator.expr self e) }
  in
  it.expr it e;
  (!lvl, !port)

let pure_e e = fst (eff_level e) = 0
let seq items = String.concat "\n" items

(* the variables assigned (`x := …`) in [e] that it does not declare itself *)
let assigned_outside (e : expression) =
  let decl = ref [] and asg = ref [] in
  let it =
    { Tast_iterator.default_iterator with
      expr = (fun self e ->
        (match e.exp_desc with
         | Texp_let (_, vbs, _) ->
             List.iter (fun vb -> match vb.vb_pat.pat_desc with Tpat_var (id, _, _) -> decl := id :: !decl | _ -> ()) vbs
         | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, (_, Some { exp_desc = Texp_ident (Pident id, _, _); _ }) :: _)
           when Path.name p = "Stdlib.:=" -> asg := id :: !asg
         | _ -> ());
        Tast_iterator.default_iterator.expr self e) }
  in
  it.expr it e;
  List.filter (fun id -> not (List.exists (Ident.same id) !decl)) !asg

let value_cases cases =
  List.map
    (fun c ->
      match split_pattern c.c_lhs with
      | Some v, None -> (v, c.c_guard, c.c_rhs)
      | _ -> reject c.c_lhs.pat_loc "`exception` patterns are not in the subset")
    cases

(* [block e]: do-elements computing e's value (the last one yields it) *)
let rec block tv (e : expression) : string list =
  let loc = e.exp_loc in
  if pure_e e then [ "pure " ^ expr tv e ]
  else
    match e.exp_desc with
    | Texp_let (Nonrecursive, [ vb ], body) -> let_ tv vb @ block tv body
    | Texp_let (Nonrecursive, _, _) -> reject loc "`let … and …` in effectful code: use one `let` per name"
    | Texp_let (Recursive, _, _) -> reject loc "local `let rec`: define the function at the top level"
    | Texp_sequence (a, b) -> stmt tv a @ block tv b
    | Texp_ifthenelse (c, t, f) ->
        let pre, cv = cond_value tv c in
        pre @ [ "if " ^ cv ^ " then\n  " ^ indent 2 (seq (block tv t)) ^ "\nelse\n  "
                ^ indent 2 (seq (match f with Some f -> block tv f | None -> [ "pure ()" ])) ]
    | Texp_match (s, cases, [], Total) ->
        let pre, sv = value tv s in
        pre @ [ match_ tv sv (value_cases cases) block ]
    | Texp_match (_, _, _ :: _, _) -> reject loc "`exception` cases in `match`: use `try … with Failure m -> …`"
    | Texp_match (_, _, _, Partial) -> reject loc "this match is not exhaustive (OCaml would raise Match_failure)"
    | Texp_try (body, handlers, []) -> [ try_ tv loc body handlers ]
    | Texp_try _ -> reject loc "effect handlers are not in the subset"
    | Texp_for _ -> stmt tv e @ [ "pure ()" ]
    | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, _)
      when List.mem (Path.name p) [ "Stdlib.:="; "Stdlib.List.iter" ] -> stmt tv e @ [ "pure ()" ]
    | Texp_apply _ -> let pre, c = call_ tv e in pre @ [ c ]
    | Texp_open (_, e) -> block tv e
    | Texp_while _ -> reject loc "`while` loops: use `for`, `List.iter` or recursion (every function must terminate)"
    | Texp_function _ -> reject loc "functions with effects as values (only `List.iter (fun x -> …)`)"
    | _ -> reject loc "this expression is not in the effectful subset"

and let_ tv vb =
  match vb.vb_expr.exp_desc with
  | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, [ (Nolabel, Some init) ]) when Path.name p = "Stdlib.ref" ->
      let x = match vb.vb_pat.pat_desc with
        | Tpat_var (id, _, _) -> esc (Ident.name id)
        | _ -> reject vb.vb_loc "a reference is bound to a name: `let r = ref …`" in
      let pre, v = value tv init in
      pre @ [ "let mut " ^ x ^ " : " ^ ty tv vb.vb_loc init.exp_type ^ " := " ^ indent 2 v ]
  | _ ->
      (match vb.vb_pat.pat_desc with
       | Tpat_var _ | Tpat_tuple _ | Tpat_any -> ()
       | _ -> reject vb.vb_loc "local `let` patterns: a variable or a tuple");
      if pure_e vb.vb_expr then [ "let " ^ pat tv vb.vb_pat ^ " := " ^ indent 2 (expr tv vb.vb_expr) ]
      else [ "let " ^ pat tv vb.vb_pat ^ " ← " ^ indent 2 (action tv vb.vb_expr) ]

(* [stmt e]: do-elements running e for its effect (its value is unit or ignored) *)
and stmt tv (e : expression) : string list =
  let loc = e.exp_loc in
  if pure_e e then []
  else
    match e.exp_desc with
    | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, [ (_, Some r); (_, Some v) ]) when Path.name p = "Stdlib.:=" ->
        let x = match r.exp_desc with
          | Texp_ident (Pident id, _, _) -> esc (Ident.name id)
          | _ -> reject loc "assign to a reference bound by `let r = ref …` in this function" in
        let pre, vv = value tv v in
        pre @ [ x ^ " := " ^ indent 2 vv ]
    | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, [ (_, Some f); (_, Some l) ]) when Path.name p = "Stdlib.List.iter" ->
        let x, body = match f.exp_desc with
          | Texp_function ([ { fp_kind = Tparam_pat q; _ } ], Tfunction_body body) -> (pat tv q, body)
          | _ -> reject loc "`List.iter` takes a `fun x -> …` here" in
        let pre, lv = value tv l in
        pre @ [ "for " ^ x ^ " in " ^ lv ^ " do\n  " ^ indent 2 (seq (nonempty (stmt tv body))) ]
    | Texp_for (id, _, lo, hi, dir, body) ->
        let p1, l = value tv lo in
        let p2, h = value tv hi in
        let r = match dir with Asttypes.Upto -> "(ML.range " ^ l ^ " " ^ h ^ ")" | Asttypes.Downto -> "(ML.range " ^ h ^ " " ^ l ^ ").reverse" in
        p1 @ p2 @ [ "for " ^ esc (Ident.name id) ^ " in " ^ r ^ " do\n  " ^ indent 2 (seq (nonempty (stmt tv body))) ]
    | Texp_sequence (a, b) -> stmt tv a @ stmt tv b
    | Texp_ifthenelse (c, t, f) ->
        let pre, cv = cond_value tv c in
        pre @ [ "if " ^ cv ^ " then\n  " ^ indent 2 (seq (nonempty (stmt tv t)))
                ^ (match f with Some f -> "\nelse\n  " ^ indent 2 (seq (nonempty (stmt tv f))) | None -> "") ]
    | Texp_match (s, cases, [], Total) ->
        let pre, sv = value tv s in
        pre @ [ match_ tv sv (value_cases cases) (fun tv e -> nonempty (stmt tv e)) ]
    | Texp_let _ | Texp_try _ -> [ "do\n  " ^ indent 2 (seq (block tv e)) ]
    | Texp_apply ({ exp_desc = Texp_ident (p, _, _); _ }, [ (_, Some x) ]) when Path.name p = "Stdlib.ignore" ->
        let pre, c = (if pure_e x then ([], "pure ()") else ([], "discard " ^ action tv x)) in
        pre @ [ c ]
    | _ -> block tv e

and nonempty = function [] -> [ "pure ()" ] | l -> l

(* a value for use in a term: pure, or bound first *)
and value tv e =
  if pure_e e then ([], expr tv e)
  else let t = gensym "v" in ([ "let " ^ t ^ " ← " ^ indent 2 (action tv e) ], t)

and cond_value tv c = if pure_e c then ([], cond tv c) else value tv c

(* a term of type `M σ τ` (or `Id τ`) *)
and action tv e =
  if pure_e e then "(pure " ^ expr tv e ^ ")"
  else
    match block tv e with
    | [ one ] when not (String.contains one '\n') -> "(" ^ one ^ ")"
    | items -> "(do\n  " ^ indent 2 (seq items) ^ ")"

and match_ tv sv cases emit =
  "match " ^ sv ^ " with"
  ^ String.concat ""
      (List.map
         (fun (p, guard, rhs) ->
           if guard <> None then reject p.pat_loc "`when` guards are not in the subset yet";
           let lhs = String.concat " | " (List.map (pat tv) (alternatives p)) in
           "\n  | " ^ lhs ^ " =>\n    " ^ indent 4 (seq (emit tv rhs)))
         cases)

and try_ tv loc body handlers =
  if snd (eff_level body) then
    reject loc "a port call inside `try`: PDD.Eff would undo the port's state on an exception, OCaml does not";
  if assigned_outside body <> [] then
    reject loc "`try` assigns a reference declared outside it: Lean's `try` would undo the assignment on an exception, OCaml does not";
  let m, h = match handlers with
    | [ { c_lhs; c_guard = None; c_rhs } ] -> (
        match c_lhs.pat_desc with
        | Tpat_any -> ("_", c_rhs)
        | Tpat_construct (_, cd, [ q ], _) when cd.cstr_name = "Failure" -> (
            match q.pat_desc with
            | Tpat_var (id, _, _) -> (esc (Ident.name id), c_rhs)
            | Tpat_any -> ("_", c_rhs)
            | _ -> reject q.pat_loc "`Failure m` or `Failure _` (to compare messages, use `if m = …`)")
        | _ -> reject c_lhs.pat_loc "the subset raises only `Failure`: handle `Failure m` or `_`")
    | _ -> reject loc "one handler: `try … with Failure m -> …`"
  in
  "try\n  " ^ indent 2 (seq (block tv body)) ^ "\ncatch " ^ m ^ " =>\n  " ^ indent 2 (seq (block tv h))

(* a call with effects: (do-elements binding effectful arguments, the call as an action) *)
and call_ tv e =
  let loc = e.exp_loc in
  match e.exp_desc with
  | Texp_apply (f, args) ->
      let args = List.map (function Asttypes.Nolabel, Some a -> a | _ -> reject loc "labelled or optional arguments are not in the subset") args in
      if List.length (List.filter (fun a -> not (pure_e a)) args) > 1 then
        reject loc "two arguments with effects: OCaml's evaluation order is unspecified, name them with `let` first";
      let pres, vs = List.split (List.map (value tv) args) in
      let pre = List.concat pres in
      let c =
        match f.exp_desc with
        | Texp_ident (p, _, _) when Path.name p = "Stdlib.failwith" -> "throw " ^ List.hd vs
        | Texp_ident (p, _, _) when Path.name p = "Stdlib.raise" -> (
            match args with
            | [ { exp_desc = Texp_construct (_, cd, [ m ]); _ } ] when cd.cstr_name = "Failure" ->
                if pure_e m then "throw " ^ expr tv m else reject loc "name the message with `let` first"
            | _ -> reject loc "only `raise (Failure m)` (or `failwith m`) is in the subset")
        | Texp_field (r, _, lbl) when is_port_type r.exp_type ->
            let rv = if pure_e r then expr tv r else reject loc "a port is a variable here" in
            app (rv ^ "." ^ esc lbl.lbl_name) vs
        | Texp_ident (p, _, _) when (match lookup_top p with Some (2, _) -> true | _ -> false) ->
            ident ~targs:vs tv loc p f.exp_type args
        | Texp_ident (p, _, _) -> "pure " ^ ident ~targs:vs tv loc p f.exp_type args
        | _ -> reject loc "call a named function here"
      in
      (pre, c)
  | _ -> reject loc "this expression is not in the effectful subset"

(* ── top level ──────────────────────────────────────────────────────────────────────────────── *)

let doc loc = Printf.sprintf "/-- %s -/\n" (where loc)

(* the result type of a function value after [n] arguments *)
let rec result_after n t = if n = 0 then t else match get_desc t with Tarrow (_, _, b, _) -> result_after (n - 1) b | _ -> t

let binders tv = (if tv.order = [] then "" else " {" ^ String.concat " " tv.order ^ " : Type}")
                 ^ String.concat "" (List.map (fun a -> " [BEq " ^ a ^ "]") tv.beq)

let value_def (vb : value_binding) : string * string =
  let name =
    match vb.vb_pat.pat_desc with
    | Tpat_var (id, _, _) -> Ident.name id
    | _ -> reject vb.vb_loc "top-level bindings must name a value (`let x = …`)"
  in
  let tv = new_tvars () in
  List.iter (fun v -> ignore (tvar tv v)) (tvars_of vb.vb_expr.exp_type []);
  let loc = vb.vb_loc in
  let lvl = match Hashtbl.find_opt eff_tops (!cur_mod, name) with Some (l, _) -> l | None -> 0 in
  let text =
    match vb.vb_expr.exp_desc with
    | Texp_function (params, Tfunction_body body) when lvl > 0 ->
        let ps, wrap = params_of tv params in
        let rt = ty ~atom:(lvl = 2) tv loc (result_after (List.length params) vb.vb_expr.exp_type) in
        let b = wrap ((if lvl = 2 then "do\n  " else "Id.run do\n  ") ^ indent 2 (seq (block tv body))) in
        let bs = (if lvl = 2 then " {σ : Type}" else "") ^ binders tv in
        "def " ^ esc name ^ bs ^ " " ^ String.concat " " ps ^ " : " ^ (if lvl = 2 then "PDD.Eff.M σ " else "") ^ rt
        ^ " :=\n  " ^ indent 2 b
    | _ when lvl > 0 -> reject loc "a function with effects is written `let f x … = body` (no `function` cases)"
    | Texp_function (params, Tfunction_body body) ->
        let ps, wrap = params_of tv params in
        let rt = ty tv loc (result_after (List.length params) vb.vb_expr.exp_type) in
        let b = wrap (expr tv body) in
        let bs = binders tv in
        "def " ^ esc name ^ bs ^ " " ^ String.concat " " ps ^ " : " ^ rt ^ " :=\n  " ^ indent 2 b
    | Texp_function (params, (Tfunction_cases { cases; partial; loc = cl; _ } as fb)) ->
        if partial = Partial then reject cl "this `function` is not exhaustive";
        let ps, wrap = params_of tv params in
        let rt = ty tv loc (result_after (List.length params) vb.vb_expr.exp_type) in
        let body =
          if wrap "" <> "" then " :=\n  " ^ indent 2 (wrap (fun_body tv fb))
          else arms tv (List.map (fun c -> (c.c_lhs, c.c_guard, c.c_rhs)) cases)
        in
        let bs = binders tv in
        "def " ^ esc name ^ bs ^ (if ps = [] then "" else " " ^ String.concat " " ps) ^ " : " ^ rt ^ body
    | _ ->
        let t = ty tv loc vb.vb_expr.exp_type in
        let b = expr tv vb.vb_expr in
        let bs = binders tv in
        "def " ^ esc name ^ bs ^ " : " ^ t ^ " :=\n  " ^ indent 2 b
  in
  (name, doc loc ^ text)

(* type declarations *)
let type_group (decls : Typedtree.type_declaration list) : string * string list =
  let names = List.map (fun d -> Ident.name d.typ_id) decls in
  let mentions_group t =
    let rec go t = match get_desc t with
      | Tconstr (Pident id, args, _) -> List.mem (Ident.name id) names || List.exists go args
      | Tconstr (_, args, _) -> List.exists go args
      | Ttuple ts -> List.exists go ts
      | Tarrow (_, a, b, _) -> go a || go b
      | _ -> false
    in go t
  in
  let direct t = match get_desc t with Tconstr (Pident id, _, _) -> List.mem (Ident.name id) names | _ -> false in
  let nested = ref false in
  let one d =
    let loc = d.typ_loc in
    let tv = new_tvars () in
    let params =
      List.map
        (fun (ct, _) -> match get_desc ct.ctyp_type with Tvar _ -> tvar tv ct.ctyp_type | _ -> reject loc "type parameters must be variables")
        d.typ_params
    in
    let head = esc (Ident.name d.typ_id) ^ String.concat "" (List.map (fun a -> " (" ^ a ^ " : Type)") params) in
    match (d.typ_kind, d.typ_manifest) with
    | Ttype_abstract, Some ct -> (`Abbrev, doc loc ^ "abbrev " ^ head ^ " := " ^ ty tv loc ct.ctyp_type)
    | Ttype_abstract, None -> reject loc "abstract types are not in the subset"
    | Ttype_variant cds, _ ->
        let ctor cd =
          if cd.cd_res <> None then reject cd.cd_loc "GADTs are not in the subset";
          match cd.cd_args with
          | Typedtree.Cstr_record _ -> reject cd.cd_loc "inline records in constructors are not in the subset"
          | Typedtree.Cstr_tuple cts ->
              List.iter (fun ct -> if mentions_group ct.ctyp_type && not (direct ct.ctyp_type) then nested := true) cts;
              "\n  | " ^ esc cd.cd_name.txt
              ^ String.concat "" (List.mapi (fun i ct -> Printf.sprintf " (a%d : %s)" i (ty tv cd.cd_loc ct.ctyp_type)) cts)
        in
        (`Inductive, doc loc ^ "inductive " ^ head ^ " where" ^ String.concat "" (List.map ctor cds))
    | Ttype_record lds, _ when List.exists (fun (a : Parsetree.attribute) -> a.attr_name.txt = "pdd.port") d.typ_attributes ->
        if params <> [] then reject loc "a port has no type parameters";
        let field ld =
          let rec arrows t = match get_desc t with Tarrow (Nolabel, a, b, _) -> let xs, r = arrows b in (a :: xs, r) | Tpoly (t, []) -> arrows t | _ -> ([], t) in
          let args, ret = arrows ld.ld_type.ctyp_type in
          if args = [] then reject ld.ld_loc "port fields are functions (`unit -> t` for a query without arguments)";
          if ld.ld_mutable = Mutable then reject ld.ld_loc "mutable fields are not in the subset";
          (ld.ld_name.txt, args, ret)
        in
        let fs = List.map field lds in
        ports := ((!cur_mod, Ident.name d.typ_id), fs) :: !ports;
        (`Port, "/-- " ^ where loc ^ ": a port, operations reaching the world (each runs in `PDD.Eff.M σ`). -/\nstructure " ^ head ^ " (σ : Type) where"
                ^ String.concat "" (List.map (fun (f, args, ret) ->
                    "\n  " ^ esc f ^ " : " ^ String.concat "" (List.map (fun a -> ty ~atom:true tv loc a ^ " → ") args)
                    ^ "PDD.Eff.M σ " ^ ty ~atom:true tv loc ret) fs))
    | Ttype_record lds, _ ->
        let field ld =
          if ld.ld_mutable = Mutable then reject ld.ld_loc "mutable fields are not in the subset";
          if mentions_group ld.ld_type.ctyp_type then nested := true;
          "\n  " ^ esc ld.ld_name.txt ^ " : " ^ ty tv ld.ld_loc ld.ld_type.ctyp_type
        in
        (`Structure, doc loc ^ "structure " ^ head ^ " where" ^ String.concat "" (List.map field lds))
    | Ttype_open, _ -> reject loc "extensible types are not in the subset"
  in
  let items = List.map one decls in
  (* `==` comes from DecidableEq where Lean can derive it (lawful: proofs can use it); types nested
     through List/Option/tuples get a derived BEq instead *)
  let derivs = if !nested then "BEq, Hashable, Repr, Inhabited" else "DecidableEq, Hashable, Repr, Inhabited" in
  let derivable k = k <> `Abbrev && k <> `Port in
  match items with
  | [ (k, text) ] -> ((if derivable k then text ^ "\n  deriving " ^ derivs else text), names)
  | _ ->
      if List.exists (fun (k, _) -> k <> `Inductive) items then
        reject (List.hd decls).typ_loc "mutually recursive types must all be variants";
      let qual = String.concat ", " (List.map esc names) in
      ( "mutual\n" ^ String.concat "\n" (List.map snd items) ^ "\nend\nderiving instance "
        ^ (if !nested then "BEq, Hashable, Repr" else "DecidableEq, Hashable, Repr") ^ " for " ^ qual,
        names )

(* ── actors: a module with `state`, `msg`, `init`, `step` is a transition system ─────────────────

   type state = …   type msg = …   let init : state = …
   let step (s : state) (m : msg) : state option = …     (None: the message is refused in s)
     or                          : state                 (every message is accepted)
   let msgs (s : state) : msg list = …                   (optional: the messages the environment
                                                          may send in s; by default every msg value,
                                                          when msg has finitely many)
   generates `exec : PDD.ExecLTS state msg` (explored by `#pdd_explore` / falsify), `system :=
   exec.toLTS` (stated by specs), and the theorems `system_init`, `system_step` that read the
   system off the code, so a spec about `system` is a spec about `step`. *)

(* the Lean terms of every value of a type with finitely many (flat): bool, unit, enums *)
let rec enum_values (decls : (string * Typedtree.type_declaration) list) depth t : string list option =
  if depth > 3 then None
  else
    match get_desc t with
    | Tconstr (p, [], _) when Path.same p Predef.path_bool -> Some [ "true"; "false" ]
    | Tconstr (p, [], _) when Path.same p Predef.path_unit -> Some [ "()" ]
    | Tconstr (p, [], _) -> (
        let m, n = match p with Pident id -> (!cur_mod, Ident.name id) | Pdot (Pident m, x) -> (Ident.name m, x) | _ -> ("", "") in
        match List.find_opt (fun (m', d) -> m' = m && Ident.name d.typ_id = n) decls with
        | Some (_, { typ_kind = Ttype_variant cds; _ }) ->
            let ctor cd =
              match cd.cd_args with
              | Typedtree.Cstr_tuple cts ->
                  let rec prod = function
                    | [] -> Some [ [] ]
                    | ct :: rest -> (
                        match enum_values decls (depth + 1) ct.ctyp_type, prod rest with
                        | Some xs, Some ys -> Some (List.concat_map (fun x -> List.map (fun y -> x :: y) ys) xs)
                        | _ -> None)
                  in
                  let c = lean_ns m ^ "." ^ esc n ^ "." ^ esc cd.cd_name.txt in
                  Option.map (List.map (function [] -> c | args -> "(" ^ c ^ " " ^ String.concat " " args ^ ")")) (prod cts)
              | _ -> None
            in
            List.fold_right (fun cd acc -> match ctor cd, acc with Some a, Some b -> Some (a @ b) | _ -> None) cds (Some [])
        | _ -> None)
    | _ -> None

let actor m (decls : (string * Typedtree.type_declaration) list) (funs : (string * string * type_expr) list) : string option =
  let has_type n = List.exists (fun (m', d) -> m' = m && Ident.name d.typ_id = n) decls in
  let fn n = List.find_opt (fun (m', x, _) -> m' = m && x = n) funs in
  match fn "init", fn "step" with
  | Some _, Some (_, _, st) when has_type "state" && has_type "msg" ->
      (match Hashtbl.find_opt eff_tops (m, "step") with
       | Some (2, _) -> reject Location.none (m ^ ".step: an actor's step is pure (errors and ports are not transitions)")
       | _ -> ());
      let partial = match get_desc (result_after 2 st) with Tconstr (p, _, _) -> Path.same p Predef.path_option | _ -> false in
      let msg_ty = match get_desc st with Tarrow (_, _, b, _) -> (match get_desc b with Tarrow (_, a, _, _) -> a | _ -> b) | _ -> st in
      let msgs, complete =
        match fn "msgs" with
        | Some _ -> ("msgs s", "")
        | None -> (
            match enum_values decls 0 msg_ty with
            | Some vs ->
                let msg_decl = List.find (fun (m', d) -> m' = m && Ident.name d.typ_id = "msg") decls |> snd in
                let cases = match msg_decl.typ_kind with
                  | Ttype_variant cds ->
                      String.concat "" (List.map (fun cd ->
                          let k = match cd.cd_args with Typedtree.Cstr_tuple cts -> List.length cts | _ -> 0 in
                          let xs = List.init k (Printf.sprintf "a%d") in
                          "\n  | ." ^ esc cd.cd_name.txt ^ String.concat "" (List.map (fun x -> " " ^ x) xs) ^ " => by "
                          ^ String.concat "" (List.map (fun x -> "cases " ^ x ^ " <;> ") xs) ^ "decide") cds)
                  | _ -> "" in
                ( "allMsgs",
                  "/-- Every message (generated: `msg` has finitely many values). -/\ndef allMsgs : List msg := ["
                  ^ String.concat ", " vs ^ "]\n\ntheorem allMsgs_complete : ∀ m : msg, m ∈ allMsgs" ^ cases ^ "\n\n" )
            | None -> reject Location.none (m ^ ": `msg` has infinitely many values: define `msgs : state -> msg list`, the messages the environment may send in a state"))
      in
      let next = if partial then "(" ^ msgs ^ ").filterMap fun m => (step s m).map fun t => (m, t)" else "(" ^ msgs ^ ").map fun m => (m, step s m)" in
      let step_rel = if partial then "step s m = some t" else "step s m = t" in
      let msgs_of = if msgs = "allMsgs" then "allMsgs" else "msgs s" in
      Some (Printf.sprintf
        "/-! ## %s as a transition system (generated from init / step%s) -/\n\n%s/-- The code's transition system, executable: explored by `#pdd_explore` (tools/pdd falsify). -/\ndef exec : PDD.ExecLTS state msg where\n  init := [init]\n  next := fun s => %s\n\n/-- The code's transition system: what specs about this module state invariants of. -/\ndef system : PDD.LTS state msg := exec.toLTS\n\ntheorem system_init (s : state) : system.init s ↔ s = init := by\n  simp [system, exec, PDD.ExecLTS.toLTS]\n\ntheorem system_step (s t : state) (m : msg) : system.step s m t ↔ m ∈ %s ∧ %s := by\n  simp [system, exec, PDD.ExecLTS.toLTS]%s\n\n"
        m (if msgs = "allMsgs" then "" else " / msgs") complete next msgs_of step_rel
        (if partial then "\n  all_goals\n    constructor\n    · rintro ⟨m', h, t', hs, rfl, rfl⟩; exact ⟨h, hs⟩\n    · rintro ⟨h, hs⟩; exact ⟨m, h, t, hs, rfl, rfl⟩" else "\n  all_goals\n    constructor\n    · rintro ⟨m', h, rfl, rfl⟩; exact ⟨h, rfl⟩\n    · rintro ⟨h, rfl⟩; exact ⟨m, h, rfl, rfl⟩"))
  | _ -> None

(* ── conformance driver (OCaml source) ──────────────────────────────────────────────────────── *)

module Conform = struct
  (* decls of the package: (module, decl) *)
  let decls : (string * Typedtree.type_declaration) list ref = ref []
  let funs : (string * string * type_expr) list ref = ref [] (* module, name, type *)
  let skipped : string list ref = ref []

  exception Untestable

  let find_decl m n = List.find_opt (fun (m', d) -> m' = m && Ident.name d.typ_id = n) !decls

  let decl_of p = match p with
    | Path.Pident id -> (!cur_mod, Ident.name id)
    | Pdot (Pident m, x) when is_pkg_mod (Ident.name m) -> (Ident.name m, x)
    | _ -> raise Untestable

  (* env: tvar id ↦ (generator name, printer name, lean type name) *)
  let rec gen env t =
    match get_desc t with
    | Tvar _ -> (match List.assoc_opt (get_id t) env with Some (g, _, _) -> g | None -> raise Untestable)
    | Ttuple ts ->
        let gs = List.map (gen env) ts in
        "(fun d -> (" ^ String.concat ", " (List.map (fun g -> g ^ " d") gs) ^ "))"
    | Tconstr (p, args, _) ->
        let gs = List.map (fun a -> "(" ^ gen env a ^ ")") args in
        if Path.same p Predef.path_int then "gen_int"
        else if Path.same p Predef.path_bool then "gen_bool"
        else if Path.same p Predef.path_string then "gen_string"
        else if Path.same p Predef.path_unit then "(fun _ -> ())"
        else if Path.same p Predef.path_list then "(gen_list " ^ String.concat " " gs ^ ")"
        else if Path.same p Predef.path_option then "(gen_option " ^ String.concat " " gs ^ ")"
        else if Path.name p = "Stdlib.result" then "(gen_result " ^ String.concat " " gs ^ ")"
        else
          let m, n = decl_of p in
          if find_decl m n = None then raise Untestable;
          "(gen_" ^ m ^ "_" ^ n ^ (if gs = [] then "" else " " ^ String.concat " " gs) ^ ")"
    | Tpoly (t, []) -> gen env t
    | _ -> raise Untestable

  (* printer to a Lean term, and the Lean type (as OCaml string expression) *)
  let rec lty env t =
    let saved = !qualify_all in
    Fun.protect ~finally:(fun () -> qualify_all := saved) (fun () -> lty' env t)
  and lty' env t =
    match get_desc t with
    | Tpoly (t, []) -> lty' env t
    | Tvar _ -> (match List.assoc_opt (get_id t) env with Some (_, _, l) -> l | None -> raise Untestable)
    | _ ->
        if tvars_of t [] <> [] then
          (* parameterised declaration printers: build the type from the parameters' names *)
          let rec go t = match get_desc t with
            | Tvar _ -> (match List.assoc_opt (get_id t) env with Some (_, _, l) -> "\"(\" ^ " ^ l ^ " ^ \")\"" | None -> raise Untestable)
            | Ttuple ts -> "\"(\" ^ " ^ String.concat " ^ \" × \" ^ " (List.map go ts) ^ " ^ \")\""
            | Tconstr (p, args, _) ->
                qualify_all := true;
                let n = (try type_name Location.none p with Reject _ -> raise Untestable) in
                "\"(" ^ n ^ " \" ^ " ^ String.concat " ^ \" \" ^ " (List.map go args) ^ " ^ \")\""
            | _ -> raise Untestable
          in go t
        else begin
          qualify_all := true;
          let s = (try ty ~atom:true (new_tvars ()) Location.none t with Reject _ -> raise Untestable) in
          Printf.sprintf "%S" s
        end

  let rec pr env t =
    match get_desc t with
    | Tvar _ -> (match List.assoc_opt (get_id t) env with Some (_, p, _) -> p | None -> raise Untestable)
    | Ttuple ts ->
        let xs = List.mapi (fun i _ -> Printf.sprintf "x%d" i) ts in
        "(fun (" ^ String.concat ", " xs ^ ") -> \"(\" ^ "
        ^ String.concat " ^ \", \" ^ " (List.map2 (fun x t -> pr env t ^ " " ^ x) xs ts) ^ " ^ \")\")"
    | Tconstr (p, args, _) ->
        let ps = List.map (fun a -> "(" ^ pr env a ^ ") (" ^ lty env a ^ ")") args in
        if Path.same p Predef.path_int then "pr_int"
        else if Path.same p Predef.path_bool then "string_of_bool"
        else if Path.same p Predef.path_string then "pr_string"
        else if Path.same p Predef.path_unit then "(fun () -> \"()\")"
        else if Path.same p Predef.path_list then "(pr_list " ^ String.concat " " ps ^ ")"
        else if Path.same p Predef.path_option then "(pr_option " ^ String.concat " " ps ^ ")"
        else if Path.name p = "Stdlib.result" then "(pr_result " ^ String.concat " " ps ^ ")"
        else
          let m, n = decl_of p in
          "(pr_" ^ m ^ "_" ^ n ^ (if ps = [] then "" else " " ^ String.concat " " ps) ^ ")"
    | Tpoly (t, []) -> pr env t
    | _ -> raise Untestable

  (* generators and printers for one module's type group *)
  let group m (ds : Typedtree.type_declaration list) =
    let names = List.map (fun d -> Ident.name d.typ_id) ds in
    let recursive t =
      let rec go t = match get_desc t with
        | Tconstr (Pident id, args, _) -> List.mem (Ident.name id) names || List.exists go args
        | Tconstr (_, args, _) -> List.exists go args
        | Ttuple ts -> List.exists go ts
        | _ -> false in go t in
    let one d =
      let n = Ident.name d.typ_id in
      let ps = List.mapi (fun i (ct, _) -> (get_id ct.ctyp_type, (Printf.sprintf "g%d" i, Printf.sprintf "p%d" i, Printf.sprintf "t%d" i))) d.typ_params in
      let env = ps in
      let gargs = String.concat "" (List.map (fun (_, (g, _, _)) -> " " ^ g) ps) in
      let pargs = String.concat "" (List.map (fun (_, (_, p, t)) -> " " ^ p ^ " " ^ t) ps) in
      let self = "\"" ^ lean_ns m ^ "." ^ esc n ^ "\"" ^ String.concat "" (List.map (fun (_, (_, _, t)) -> " ^ \" (\" ^ " ^ t ^ " ^ \")\"") ps) in
      let q c = m ^ "." ^ c in
      match d.typ_kind, d.typ_manifest with
      | Ttype_abstract, Some ct ->
          ( Printf.sprintf "gen_%s_%s%s d = %s d" m n gargs (gen env ct.ctyp_type),
            Printf.sprintf "pr_%s_%s%s v = %s v" m n pargs (pr env ct.ctyp_type) )
      | Ttype_variant cds, _ ->
          let arg_tys cd = match cd.cd_args with Typedtree.Cstr_tuple cts -> List.map (fun ct -> ct.ctyp_type) cts | _ -> raise Untestable in
          let mk cd =
            let ts = arg_tys cd in
            let a = List.map (fun t -> "(" ^ gen env t ^ " (d - 1))") ts in
            "(fun () -> " ^ q cd.cd_name.txt ^ (match a with [] -> "" | [ x ] -> " " ^ x | _ -> " (" ^ String.concat ", " a ^ ")") ^ ")"
          in
          let nrec cd = List.length (List.filter recursive (arg_tys cd)) in
          let least = List.fold_left (fun m cd -> min m (nrec cd)) max_int cds in
          (* depth exhausted: constructors with the fewest recursive arguments (none, if possible) *)
          let base = List.filter (fun cd -> nrec cd = least) cds in
          let g = Printf.sprintf "gen_%s_%s%s d = pick d [| %s |] [| %s |]" m n gargs
                    (String.concat "; " (List.map mk base)) (String.concat "; " (List.map mk cds)) in
          let case cd =
            let ts = arg_tys cd in
            let xs = List.mapi (fun i _ -> Printf.sprintf "x%d" i) ts in
            let lhs = q cd.cd_name.txt ^ (match xs with [] -> "" | [ x ] -> " " ^ x | _ -> " (" ^ String.concat ", " xs ^ ")") in
            let ctor = "\"" ^ lean_ns m ^ "." ^ esc n ^ "." ^ esc cd.cd_name.txt ^ "\"" in
            let rhs = "\"(\" ^ " ^ ctor ^ String.concat "" (List.map2 (fun x t -> " ^ \" \" ^ " ^ pr env t ^ " " ^ x) xs ts) ^ " ^ \" : \" ^ " ^ self ^ " ^ \")\"" in
            "| " ^ lhs ^ " -> " ^ rhs
          in
          ( g, Printf.sprintf "pr_%s_%s%s v = match v with %s" m n pargs (String.concat " " (List.map case cds)) )
      | Ttype_record lds, _ ->
          let fs = List.map (fun ld -> (ld.ld_name.txt, ld.ld_type.ctyp_type)) lds in
          (* annotated: rows of different types may share field names *)
          let ann = if ps = [] then " : " ^ m ^ "." ^ n else "" in
          let g = Printf.sprintf "gen_%s_%s%s d = ({ %s }%s)" m n gargs
                    (String.concat "; " (List.map (fun (f, t) -> q f ^ " = " ^ gen env t ^ " d") fs)) ann in
          let p = Printf.sprintf "pr_%s_%s%s (v%s) = \"({ \" ^ %s ^ \" } : \" ^ %s ^ \")\"" m n pargs ann
                    (String.concat " ^ \", \" ^ " (List.map (fun (f, t) -> "\"" ^ esc f ^ " := \" ^ " ^ pr env t ^ " v." ^ q f) fs)) self in
          (g, p)
      | _ -> raise Untestable
    in
    match List.map one ds with
    | items -> Some ("let rec " ^ String.concat "\nand " (List.map fst items) ^ "\nlet rec " ^ String.concat "\nand " (List.map snd items))
    | exception Untestable -> skipped := ("type " ^ m ^ "." ^ String.concat "/" names) :: !skipped; None
    | exception Reject (_, msg) -> skipped := ("type " ^ m ^ "." ^ String.concat "/" names ^ " (" ^ msg ^ ")") :: !skipped; None

  let prelude = {|
let st = Random.State.make [| 20261206 |]
let small = ref false
let gen_int _ = if !small then Random.State.int st 21 - 5 else match Random.State.int st 12 with
  | 0 -> max_int - Random.State.int st 3 | 1 -> min_int + Random.State.int st 3
  | _ -> Random.State.int st 41 - 20
let gen_bool _ = Random.State.bool st
let gen_string _ = String.init (Random.State.int st 4) (fun _ -> "abxy_ 0".[Random.State.int st 7])
let gen_list g d = if d <= 0 then [] else List.init (Random.State.int st 4) (fun _ -> g (d - 1))
let gen_option g d = if Random.State.int st 3 = 0 then None else Some (g d)
let gen_result ga ge d = if Random.State.bool st then Ok (ga d) else Error (ge d)
let pick d base all =
  let a = if d <= 0 && Array.length base > 0 then base else all in
  a.(Random.State.int st (Array.length a)) ()
let pr_int n = Printf.sprintf "(%d : ML.int)" n
let pr_string s = Printf.sprintf "%S" s
let pr_list p t l = "([" ^ String.concat ", " (List.map p l) ^ "] : List " ^ t ^ ")"
let pr_option p t = function None -> "(none : Option " ^ t ^ ")" | Some x -> "(some " ^ p x ^ " : Option " ^ t ^ ")"
let pr_result pa ta pe te = function
  | Ok a -> "(ML.result.Ok " ^ pa a ^ " : ML.result " ^ ta ^ " " ^ te ^ ")"
  | Error e -> "(ML.result.Error " ^ pe e ^ " : ML.result " ^ ta ^ " " ^ te ^ ")"
let cases = ref 0
let skipped = ref 0
|}

  let rec arrows t = match get_desc t with Tarrow (Nolabel, a, b, _) -> let xs, r = arrows b in (a :: xs, r) | _ -> ([], t)

  (* scripted ports: every operation replays a random list of replies, the same in OCaml and Lean *)
  let lean_header = Buffer.create 256
  let scripted : (string * string) list ref = ref []
  let script_defs = Buffer.create 256
  let lean_ty t =
    let saved = !qualify_all in
    qualify_all := true;
    Fun.protect ~finally:(fun () -> qualify_all := saved) (fun () -> ty ~atom:true (new_tvars ()) Location.none t)
  let script ((pm, pn), fields) =
    let s = Printf.sprintf "Script_%s_%s" pm pn in
    if not (List.mem (pm, pn) !scripted) then begin
      scripted := (pm, pn) :: !scripted;
      let saved = !cur_mod in
      cur_mod := pm;
      Buffer.add_string lean_header
        (Printf.sprintf "structure %s where\n%s\ndef scriptPort_%s_%s : %s.%s %s where\n%s\n\n" s
           (String.concat "\n" (List.map (fun (f, _, r) -> "  " ^ esc f ^ " : List " ^ lean_ty r) fields))
           pm pn (lean_ns pm) (esc pn) s
           (String.concat "\n" (List.map (fun (f, a, _) ->
                Printf.sprintf "  %s := fun %s => do\n    let s ← MonadState.get\n    match s.%s with\n    | [] => throw \"script exhausted\"\n    | r :: rs => do\n      MonadState.set { s with %s := rs }\n      pure r"
                  (esc f) (String.concat " " (List.map (fun _ -> "_") a)) (esc f) (esc f)) fields)));
      Buffer.add_string script_defs
        (Printf.sprintf "let script_%s_%s () =\n%s\n  let init = \"({ \" ^ %s ^ \" } : %s)\" in\n  ({ %s }, init)\n"
           pm pn
           (String.concat "\n" (List.map (fun (f, _, r) -> Printf.sprintf "  let q_%s = ref (List.init (1 + Random.State.int st 6) (fun _ -> %s 3)) in" f (gen [] r)) fields))
           (String.concat " ^ \", \" ^ " (List.map (fun (f, _, r) -> Printf.sprintf "\"%s := \" ^ pr_list %s %s !q_%s" (esc f) (pr [] r) (lty [] r) f) fields))
           s
           (String.concat "; " (List.map (fun (f, a, _) ->
                Printf.sprintf "%s.%s = (fun %s -> match !q_%s with [] -> failwith \"script exhausted\" | r :: rs -> q_%s := rs; r)"
                  pm f (String.concat " " (List.map (fun _ -> "_") a)) f f) fields)));
      cur_mod := saved
    end;
    Printf.sprintf "scriptPort_%s_%s" pm pn

  let test_eff n (m, name, t) =
    let args, res = arrows t in
    let saved = !cur_mod in
    cur_mod := m;
    Fun.protect ~finally:(fun () -> cur_mod := saved) (fun () ->
    let portargs = List.filter_map (fun a -> match get_desc a with Tconstr (p, [], _) -> port_of_path p | _ -> None) args in
    if List.length portargs > 1 || tvars_of t [] <> [] || List.exists (fun a -> has_arrow a && not (is_port_type a)) (res :: args) then raise Untestable;
    let port_lean = match portargs with [ pt ] -> Some (script pt) | _ -> None in
    let xs = List.mapi (fun i _ -> Printf.sprintf "a%d" i) args in
    let lets = List.map2 (fun x a -> if is_port_type a then "" else "let " ^ x ^ " = " ^ gen [] a ^ " 3 in ") xs args in
    let lean_args = List.map2 (fun x a -> if is_port_type a then " ^ \" " ^ Option.get port_lean ^ "\"" else " ^ \" \" ^ " ^ pr [] a ^ " " ^ x) xs args in
    let port_setup, init = match portargs with
      | [ ((pm, pn), _) ] -> (Printf.sprintf "let port, init = script_%s_%s () in " pm pn, "init")
      | _ -> ("", "\"()\"") in
    let ocaml_args = List.map2 (fun x a -> if is_port_type a then "port" else x) xs args in
    let lean_f = lean_ns m ^ "." ^ esc name ^ (if portargs = [] then " (σ := Unit)" else "") in
    let call = Printf.sprintf "\"(%s\"%s ^ \")\"" lean_f (String.concat "" lean_args) in
    Some (Printf.sprintf
      "let () = for _ = 1 to %d do\n  %s%s\n  incr cases;\n  match %s.%s %s with\n  | r -> print_string (\"#guard match PDD.Eff.run \" ^ %s ^ \" \" ^ %s ^ \" with | .ok (r, _) => r == \" ^ %s r ^ \" | .error _ => false\\n\")\n  | exception Failure e -> print_string (\"#guard match PDD.Eff.run \" ^ %s ^ \" \" ^ %s ^ \" with | .ok _ => false | .error e => e == \" ^ pr_string e ^ \"\\n\")\ndone"
      (if args = [] then 1 else n) (String.concat "" lets) port_setup m name (String.concat " " (if ocaml_args = [] then [ "()" ] else ocaml_args))
      call init (pr [] res) call init))

  let test n (m, name, t) =
    let wrap = Option.map (fun s -> Printf.sprintf "let () = small := %b\n%s" (List.mem (m, name) !loops) s) in
    wrap @@
    match Hashtbl.find_opt eff_tops (m, name) with
    | Some (2, _) -> (try test_eff n (m, name, t) with Untestable | Reject _ -> skipped := (m ^ "." ^ name) :: !skipped; None)
    | _ ->
    let args, res = arrows t in
    try
      if tvars_of t [] <> [] || List.exists has_arrow (res :: args) then raise Untestable;
      let saved = !cur_mod in
      cur_mod := m;
      let gs = List.map (gen []) args and ps = List.map (pr []) args and pres = pr [] res in
      cur_mod := saved;
      let xs = List.mapi (fun i _ -> Printf.sprintf "a%d" i) args in
      let lean_f = lean_ns m ^ "." ^ esc name in
      Some
        (Printf.sprintf
           "let () = for _ = 1 to %d do\n  %s\n  match %s.%s %s with\n  | r -> incr cases; print_string (\"#guard %s\" %s ^ \" == \" ^ %s r ^ \"\\n\")\n  | exception _ -> incr skipped\ndone"
           (if args = [] then 1 else n)
           (String.concat " " (List.map2 (fun x g -> "let " ^ x ^ " = " ^ g ^ " 3 in") xs gs))
           m name (String.concat " " xs) lean_f
           (String.concat "" (List.map2 (fun x p -> " ^ \" \" ^ " ^ p ^ " " ^ x) xs ps))
           pres)
    with Untestable | Reject _ -> skipped := (m ^ "." ^ name) :: !skipped; None
end

(* ── driver ─────────────────────────────────────────────────────────────────────────────────── *)

let () =
  match Array.to_list Sys.argv with
  | _ :: p :: src :: out :: conform_out :: n :: cmts ->
      pkg := p;
      let n = int_of_string n in
      let mods = List.map (fun c -> String.capitalize_ascii (Filename.remove_extension (Filename.basename c))) cmts in
      pkg_mods := mods;
      let b = Buffer.create 4096 in
      let cb = Buffer.create 4096 in
      let tb = Buffer.create 1024 in
      let lean_mod = Filename.remove_extension (Filename.basename out) in
      Buffer.add_string cb Conform.prelude;
      Buffer.add_string b
        (Printf.sprintf
           "-- GENERATED by tools/pdd-ml (ml2lean) from %s. Do not edit.\n\
            -- Semantics: int ↦ ML.int (63-bit, wrapping; PDD/OCaml.lean), bool ↦ Bool, string ↦ String,\n\
            -- lists, options, tuples as Lean's; variants ↦ inductive, records ↦ structure.\n\
            -- Every definition is total: the subset contains no operation that can raise.\n\
            import PDD.OCaml\nimport PDD.Eff\nimport PDD.LTS\n\n"
           src);
      List.iter2
        (fun m cmt ->
          cur_mod := m;
          let info = Cmt_format.read_cmt cmt in
          let str = match info.cmt_annots with Implementation s -> s | _ -> failwith (cmt ^ ": no implementation") in
          Buffer.add_string b (Printf.sprintf "namespace %s\n\n" (lean_ns m));
          let types = ref [] in
          List.iter
            (fun item ->
              let loc = item.str_loc in
              ignore
                (attempt (fun () ->
                     match item.str_desc with
                     | Tstr_type (_, decls) ->
                         let text, names = type_group decls in
                         let is_port (d : Typedtree.type_declaration) = List.exists (fun (a : Parsetree.attribute) -> a.attr_name.txt = "pdd.port") d.typ_attributes in
                         let dataty = List.filter (fun (d : Typedtree.type_declaration) -> d.typ_kind <> Ttype_abstract && not (is_port d)) decls in
                         if dataty <> [] then begin
                           let ns = String.concat ", " (List.map (fun (d : Typedtree.type_declaration) -> esc (Ident.name d.typ_id)) dataty) in
                           Buffer.add_string tb (Printf.sprintf "namespace %s\nderiving instance Arbitrary for %s\n" (lean_ns m) ns);
                           List.iter (fun (d : Typedtree.type_declaration) ->
                               let ps = List.mapi (fun i _ -> Printf.sprintf "τ%d" i) d.typ_params in
                               let head = esc (Ident.name d.typ_id) ^ String.concat "" (List.map (fun p -> " " ^ p) ps) in
                               let binder = if ps = [] then "" else " {" ^ String.concat " " ps ^ " : Type}" in
                               Buffer.add_string tb (Printf.sprintf "instance%s : Shrinkable (%s) := ⟨fun _ => []⟩\n" binder head))
                             dataty;
                           Buffer.add_string tb (Printf.sprintf "end %s\n" (lean_ns m))
                         end;
                         types := names @ !types;
                         Buffer.add_string b (text ^ "\n\n");
                         List.iter (fun d -> Conform.decls := (m, d) :: !Conform.decls) decls;
                         (match List.filter (fun d -> not (is_port d)) decls with
                          | [] -> ()
                          | ds -> (match Conform.group m ds with Some s -> Buffer.add_string cb (s ^ "\n") | None -> ()))
                     | Tstr_value (rf, vbs) ->
                         (* effect levels, to a fixpoint over the recursive group *)
                         let named = List.filter_map (fun vb -> match vb.vb_pat.pat_desc with Tpat_var (id, _, _) -> Some (id, vb) | _ -> None) vbs in
                         List.iter (fun (id, _) -> top_idents := id :: !top_idents; Hashtbl.replace eff_tops (m, Ident.name id) (0, false)) named;
                         for _ = 1 to 3 do
                           List.iter (fun (id, vb) ->
                               let l, up = eff_level vb.vb_expr in
                               let l, up = if mentions_port vb.vb_expr.exp_type then (2, true) else (l, up) in
                               Hashtbl.replace eff_tops (m, Ident.name id) (l, up)) named
                         done;
                         List.iter (fun (id, vb) -> if has_for vb.vb_expr then loops := (m, Ident.name id) :: !loops) named;
                         let defs = List.map value_def vbs in
                         List.iter (fun (x, _) -> if List.mem x !types then reject loc ("the value `" ^ x ^ "` has the name of a type (Lean has one namespace for both)")) defs;
                         let texts = List.map snd defs in
                         (match (rf, texts) with
                          | Asttypes.Recursive, _ :: _ :: _ -> Buffer.add_string b ("mutual\n\n" ^ String.concat "\n\n" texts ^ "\n\nend\n\n")
                          | _ -> Buffer.add_string b (String.concat "\n\n" texts ^ "\n\n"));
                         List.iter
                           (fun vb -> match vb.vb_pat.pat_desc with
                              | Tpat_var (id, _, _) -> Conform.funs := (m, Ident.name id, vb.vb_expr.exp_type) :: !Conform.funs
                              | _ -> ())
                           vbs
                     | Tstr_open _ | Tstr_attribute _ -> ()
                     | Tstr_eval _ -> reject loc "top-level expressions (effects) are not in the subset"
                     | Tstr_module _ | Tstr_recmodule _ | Tstr_modtype _ | Tstr_include _ ->
                         reject loc "modules inside a file are not in the subset (one module per file)"
                     | Tstr_exception _ | Tstr_typext _ -> reject loc "exceptions are not in the subset"
                     | _ -> reject loc "this structure item is not in the subset")))
            str.str_items;
          (match attempt (fun () -> actor m !Conform.decls !Conform.funs) with
           | Some (Some text) -> Buffer.add_string b text; is_actor := true
           | _ -> ());
          Buffer.add_string b (Printf.sprintf "end %s\n\n" (lean_ns m)))
        mods cmts;
      if !errors <> [] then begin
        List.iter (fun (loc, m) -> prerr_endline (where loc ^ ": " ^ m)) (List.rev !errors);
        exit 1
      end;
      let oc = open_out out in
      Buffer.output_buffer oc b;
      close_out oc;
      let oc = open_out (Filename.concat (Filename.dirname out) (lean_mod ^ "Testing.lean")) in
      Printf.fprintf oc "-- GENERATED by tools/pdd-ml: generators for falsifying specs about ml.%s. Do not edit.\nimport Gen.ML.%s\nimport PDD.OCamlTesting\nopen Plausible PDD.Falsify.Data\n\n" !pkg lean_mod;
      Buffer.output_buffer oc tb;
      close_out oc;
      if n > 0 && conform_out <> "-" then begin
        let tests = List.filter_map (Conform.test n) (List.rev !Conform.funs) in
        Buffer.add_buffer cb Conform.script_defs;
        Buffer.add_string cb (Printf.sprintf "let () = print_string %S\n" (Buffer.contents Conform.lean_header));
        List.iter (fun s -> Buffer.add_string cb (s ^ "\n")) tests;
        Buffer.add_string cb "let () = Printf.eprintf \"%d %d\\n\" !cases !skipped\n";
        let oc = open_out conform_out in
        Buffer.output_buffer oc cb;
        close_out oc;
        if !Conform.skipped <> [] then
          prerr_endline ("not sampled (polymorphic or higher-order): " ^ String.concat ", " (List.rev !Conform.skipped))
      end
  | _ ->
      prerr_endline "usage: ml2lean <pkg> <src> <out.lean> <conform.ml|-> <N> <A.cmt> …";
      exit 2
