(* Parsing (design/compiler.md, "Syntax"), milestone 1: tokens to S-expressions to a program.
   Tokens come from the shell's tokenizer (characters are not in the pdd-ml subset yet). *)
open Syntax

type token = LP | RP | TAtom of string | TNum of int

type sexp = Atom of string | Num of int | Lst of sexp list

(* tokens to S-expressions: [stack] holds the items of every open list, latest first, reversed *)
let rec build (toks : token list) (stack : sexp list list) : (sexp list, string) result =
  match toks with
  | [] -> ( match stack with [ top ] -> Ok (List.rev top) | _ -> Error "missing )")
  | LP :: rest -> build rest ([] :: stack)
  | RP :: rest -> (
      match stack with
      | items :: parent :: up -> build rest ((Lst (List.rev items) :: parent) :: up)
      | _ -> Error "unexpected )")
  | TAtom a :: rest -> ( match stack with top :: up -> build rest ((Atom a :: top) :: up) | [] -> Error "unexpected )")
  | TNum n :: rest -> ( match stack with top :: up -> build rest ((Num n :: top) :: up) | [] -> Error "unexpected )")

let read (toks : token list) : (sexp list, string) result = build toks [ [] ]

let binop_of (s : string) : binop option =
  if s = "+" then Some Add else if s = "-" then Some Sub else if s = "*" then Some Mul
  else if s = "/" then Some Div else if s = "%" then Some Mod else if s = "<" then Some Lt
  else if s = "<=" then Some Le else if s = ">" then Some Gt else if s = ">=" then Some Ge
  else if s = "=" then Some Eq else if s = "<>" then Some Ne else if s = "and" then Some And
  else if s = "or" then Some Or else if s = "xor" then Some Xor else None

let keywords =
  [ "fun"; "let"; "letrec"; "tfun"; "inst"; "tuple"; "get"; "con"; "match"; "if"; "not"; "data";
    "alias"; "forall"; "true"; "false"; "Nat"; "Bool"; "Unit"; "->"; "_" ]

let is_name (s : string) : bool = (not (List.mem s keywords)) && binop_of s = None

let ty_of (s : sexp) : (ty, string) result =
  match s with
  | Atom a -> if a = "Nat" then Ok TNat else if a = "Bool" then Ok TBool else if a = "Unit" then Ok TUnit
      else Error ("unknown type " ^ a)
  | _ -> Error "expected a type"

let rec expr_of (s : sexp) : (expr, string) result =
  match s with
  | Num n -> Ok (Nat n)
  | Atom a ->
      if a = "true" then Ok (Bool true) else if a = "false" then Ok (Bool false)
      else if is_name a then Ok (Var a) else Error ("unexpected keyword " ^ a)
  | Lst [] -> Ok Unit
  | Lst [ Atom h; a ] ->
      if h = "not" then (match expr_of a with Ok ea -> Ok (Not ea) | Error m -> Error m)
      else Error ("cannot read (" ^ h ^ " ...)")
  | Lst [ Atom h; a; b ] -> (
      match binop_of h with
      | Some op -> (
          match (expr_of a, expr_of b) with
          | Ok ea, Ok eb -> Ok (Binop (op, ea, eb))
          | Error m, _ | _, Error m -> Error m)
      | None -> Error ("cannot read (" ^ h ^ " ...)"))
  | Lst [ Atom h; c; a; b ] ->
      if h = "if" then
        match (expr_of c, expr_of a, expr_of b) with
        | Ok ec, Ok ea, Ok eb -> Ok (If (ec, ea, eb))
        | Error m, _, _ | _, Error m, _ | _, _, Error m -> Error m
      else Error ("cannot read (" ^ h ^ " ...)")
  | Lst [ Atom h; Atom x; t; a; b ] ->
      if h = "let" then
        if not (is_name x) then Error ("cannot bind keyword " ^ x)
        else
          match (ty_of t, expr_of a, expr_of b) with
          | Ok tt, Ok ea, Ok eb -> Ok (Let (x, tt, ea, eb))
          | Error m, _, _ | _, Error m, _ | _, _, Error m -> Error m
      else Error ("cannot read (" ^ h ^ " ...)")
  | Lst _ -> Error "cannot read this list"

(* a program, milestone 1: exactly one expression *)
let program (toks : token list) : (expr, string) result =
  match read toks with
  | Error m -> Error m
  | Ok [ s ] -> expr_of s
  | Ok [] -> Error "empty program"
  | Ok _ -> Error "a program is one expression"
