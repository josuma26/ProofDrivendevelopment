(* Closure conversion (design/compiler.md, "Functions and closures"), milestone 2.
   The core program: no function refers to a variable of an enclosing function. A variable is
   either local to the current function (its argument, a let or a letrec name: CVar) or captured,
   read from the current closure (CEnv i: its i-th captured value). Every fun becomes a numbered
   code, and a CClo building a closure of that code from the current values of what it captures. *)
open Syntax

type cexpr =
  | CNat of int
  | CBool of bool
  | CUnit
  | CVar of string
  | CEnv of int
  | CBinop of binop * cexpr * cexpr
  | CNot of cexpr
  | CLet of string * cexpr * cexpr
  | CIf of cexpr * cexpr * cexpr
  | CClo of int * cexpr list                       (* code number, captured values (CVar/CEnv) *)
  | CApp of cexpr * cexpr
  | CLetrec of (string * int * cexpr list) list * cexpr
      (* each name bound to a closure of its code; the captured values are read once all the
         names are bound, so they may be the letrec's own names *)

(* a code: its argument and its body (which reads captured values with CEnv) *)
type code = string * cexpr

let add (x : string) (xs : string list) : string list = if List.mem x xs then xs else xs @ [ x ]

let union (xs : string list) (ys : string list) : string list = List.fold_left (fun acc y -> add y acc) xs ys

let remove (x : string) (xs : string list) : string list = List.filter (fun y -> y <> x) xs

let rec remove_all (bound : string list) (xs : string list) : string list =
  match bound with [] -> xs | b :: rest -> remove_all rest (remove b xs)

let rec def_names (defs : (string * ty * expr) list) : string list =
  match defs with [] -> [] | (f, _, _) :: rest -> f :: def_names rest

(* the free variables of e, in order of first occurrence *)
let rec fv (e : expr) : string list =
  match e with
  | Nat _ | Bool _ | Unit -> []
  | Var x -> [ x ]
  | Binop (_, a, b) -> union (fv a) (fv b)
  | App (a, b) -> union (fv a) (fv b)
  | Not a -> fv a
  | Let (x, _, a, b) -> union (fv a) (remove x (fv b))
  | If (c, a, b) -> union (union (fv c) (fv a)) (fv b)
  | Fun (x, _, b) -> remove x (fv b)
  | Letrec (defs, b) -> remove_all (def_names defs) (union (fv_defs defs) (fv b))

and fv_defs (defs : (string * ty * expr) list) : string list =
  match defs with [] -> [] | (_, _, d) :: rest -> union (fv d) (fv_defs rest)

let rec index_of (x : string) (xs : string list) : int option =
  match xs with
  | [] -> None
  | y :: rest -> if y = x then Some 0 else (match index_of x rest with Some i -> Some (i + 1) | None -> None)

(* a variable of the current function: local when bound in it, otherwise captured *)
let var_ref (locals : string list) (captured : string list) (x : string) : cexpr =
  if List.mem x locals then CVar x
  else match index_of x captured with Some i -> CEnv i | None -> CVar x

(* convert e, in a function whose locals and captured variables are given; [codes] are the codes
   made so far (code k is the k-th), the result has the codes e adds after them *)
let rec cc (locals : string list) (captured : string list) (codes : code list) (e : expr) : cexpr * code list =
  match e with
  | Nat n -> (CNat n, codes)
  | Bool b -> (CBool b, codes)
  | Unit -> (CUnit, codes)
  | Var x -> (var_ref locals captured x, codes)
  | Binop (op, a, b) ->
      let ca, c1 = cc locals captured codes a in
      let cb, c2 = cc locals captured c1 b in
      (CBinop (op, ca, cb), c2)
  | App (a, b) ->
      let ca, c1 = cc locals captured codes a in
      let cb, c2 = cc locals captured c1 b in
      (CApp (ca, cb), c2)
  | Not a ->
      let ca, c1 = cc locals captured codes a in
      (CNot ca, c1)
  | Let (x, _, a, b) ->
      let ca, c1 = cc locals captured codes a in
      let cb, c2 = cc (x :: locals) captured c1 b in
      (CLet (x, ca, cb), c2)
  | If (c, a, b) ->
      let cc0, c1 = cc locals captured codes c in
      let ca, c2 = cc locals captured c1 a in
      let cb, c3 = cc locals captured c2 b in
      (CIf (cc0, ca, cb), c3)
  | Fun (x, _, b) ->
      let caps = remove x (fv b) in
      let cbody, c1 = cc [ x ] caps codes b in
      let k = List.length c1 in
      (CClo (k, List.map (var_ref locals captured) caps), c1 @ [ (x, cbody) ])
  | Letrec (defs, b) ->
      let locals2 = def_names defs @ locals in
      let cdefs, c1 = cc_defs locals2 captured codes defs in
      let cb, c2 = cc locals2 captured c1 b in
      (CLetrec (cdefs, cb), c2)

(* each definition (a fun) becomes a code and the closure's captured values, read with the
   letrec's names in scope *)
and cc_defs (locals : string list) (captured : string list) (codes : code list) (defs : (string * ty * expr) list) :
    (string * int * cexpr list) list * code list =
  match defs with
  | [] -> ([], codes)
  | (f, _, d) :: rest -> (
      match d with
      | Fun (x, _, b) ->
          let caps = remove x (fv b) in
          let cbody, c1 = cc [ x ] caps codes b in
          let k = List.length c1 in
          let c2 = c1 @ [ (x, cbody) ] in
          let crest, c3 = cc_defs locals captured c2 rest in
          ((f, k, List.map (var_ref locals captured) caps) :: crest, c3)
      | _ ->
          (* not a fun: rejected by the type checker; converted as a closure of no code *)
          let crest, c1 = cc_defs locals captured codes rest in
          ((f, 0 - 1, []) :: crest, c1))

(* the core program: its codes and its main expression *)
let convert (e : expr) : code list * cexpr =
  let main, codes = cc [] [] [] e in
  (codes, main)
