(* The type checker (design/compiler.md, "Types"), milestone 2. *)
open Syntax

let rec ty_name (t : ty) : string =
  match t with
  | TNat -> "Nat" | TBool -> "Bool" | TUnit -> "Unit"
  | TFun (a, b) -> "(-> " ^ ty_name a ^ " " ^ ty_name b ^ ")"

let rec lookup (x : string) (env : (string * ty) list) : ty option =
  match env with [] -> None | (y, t) :: rest -> if x = y then Some t else lookup x rest

let op_name (op : binop) : string =
  match op with
  | Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Mod -> "%"
  | Lt -> "<" | Le -> "<=" | Gt -> ">" | Ge -> ">=" | Eq -> "=" | Ne -> "<>"
  | And -> "and" | Or -> "or" | Xor -> "xor"

(* the operand type an operation needs, and the type it gives; Eq/Ne take two equal types *)
let op_types (op : binop) : ty option * ty =
  match op with
  | Add | Sub | Mul | Div | Mod -> (Some TNat, TNat)
  | Lt | Le | Gt | Ge -> (Some TNat, TBool)
  | Eq | Ne -> (None, TBool)
  | And | Or | Xor -> (Some TBool, TBool)

let mismatch (what : string) (want : ty) (got : ty) : string =
  what ^ ": expected " ^ ty_name want ^ ", got " ^ ty_name got

let is_base (t : ty) : bool = match t with TNat | TBool | TUnit -> true | TFun (_, _) -> false

let is_fun (e : expr) : bool = match e with Fun (_, _, _) -> true | _ -> false

(* the letrec names with their declared types, in front of env *)
let rec bind_defs (defs : (string * ty * expr) list) (env : (string * ty) list) : (string * ty) list =
  match defs with [] -> env | (f, t, _) :: rest -> (f, t) :: bind_defs rest env

(* no name is defined twice (seen: the names before) *)
let rec distinct_defs (defs : (string * ty * expr) list) (seen : string list) : bool =
  match defs with [] -> true | (f, _, _) :: rest -> (not (List.mem f seen)) && distinct_defs rest (f :: seen)

let rec type_of (env : (string * ty) list) (e : expr) : (ty, string) result =
  match e with
  | Nat n -> if n < 0 then Error "negative constant" else Ok TNat
  | Bool _ -> Ok TBool
  | Unit -> Ok TUnit
  | Var x -> ( match lookup x env with Some t -> Ok t | None -> Error ("unbound variable " ^ x))
  | Binop (op, a, b) -> (
      match (type_of env a, type_of env b) with
      | Error m, _ | _, Error m -> Error m
      | Ok ta, Ok tb -> (
          match op_types op with
          | Some want, res ->
              if ta <> want then Error (mismatch ("left operand of " ^ op_name op) want ta)
              else if tb <> want then Error (mismatch ("right operand of " ^ op_name op) want tb)
              else Ok res
          | None, res ->
              if not (is_base ta) then Error ("operands of " ^ op_name op ^ ": cannot compare functions")
              else if ta <> tb then Error (mismatch ("right operand of " ^ op_name op) ta tb)
              else Ok res))
  | Not a -> (
      match type_of env a with
      | Error m -> Error m
      | Ok t -> if t <> TBool then Error (mismatch "operand of not" TBool t) else Ok TBool)
  | Let (x, t, a, b) -> (
      match type_of env a with
      | Error m -> Error m
      | Ok ta -> if ta <> t then Error (mismatch ("definition of " ^ x) t ta) else type_of ((x, t) :: env) b)
  | If (c, a, b) -> (
      match (type_of env c, type_of env a, type_of env b) with
      | Error m, _, _ | _, Error m, _ | _, _, Error m -> Error m
      | Ok tc, Ok ta, Ok tb ->
          if tc <> TBool then Error (mismatch "condition of if" TBool tc)
          else if ta <> tb then Error (mismatch "else branch of if" ta tb)
          else Ok ta)
  | Fun (x, t, body) -> (
      match type_of ((x, t) :: env) body with Error m -> Error m | Ok tb -> Ok (TFun (t, tb)))
  | App (f, a) -> (
      match (type_of env f, type_of env a) with
      | Error m, _ | _, Error m -> Error m
      | Ok tf, Ok ta -> (
          match tf with
          | TFun (targ, tres) -> if ta <> targ then Error (mismatch "argument" targ ta) else Ok tres
          | _ -> Error ("applying a " ^ ty_name tf ^ ", not a function")))
  | Letrec (defs, body) -> (
      let env2 = bind_defs defs env in
      if not (distinct_defs defs []) then Error "letrec: a name is defined twice"
      else match check_defs env2 defs with Error m -> Error m | Ok () -> type_of env2 body)

(* every definition is a fun of its declared type, with all the letrec's names in scope *)
and check_defs (env : (string * ty) list) (defs : (string * ty * expr) list) : (unit, string) result =
  match defs with
  | [] -> Ok ()
  | (f, t, d) :: rest -> (
      if not (is_fun d) then Error ("definition of " ^ f ^ ": letrec defines functions only")
      else
        match type_of env d with
        | Error m -> Error m
        | Ok td -> if td <> t then Error (mismatch ("definition of " ^ f) t td) else check_defs env rest)
