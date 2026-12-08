(* The type checker (design/compiler.md, "Types"), milestone 1. *)
open Syntax

let ty_name (t : ty) : string = match t with TNat -> "Nat" | TBool -> "Bool" | TUnit -> "Unit"

let rec lookup (x : string) (env : (string * ty) list) : ty option =
  match env with [] -> None | (y, t) :: rest -> if x = y then Some t else lookup x rest

let op_name (op : binop) : string =
  match op with
  | Add -> "+" | Sub -> "-" | Mul -> "*" | Div -> "/" | Mod -> "%"
  | Lt -> "<" | Le -> "<=" | Gt -> ">" | Ge -> ">=" | Eq -> "=" | Ne -> "<>"
  | And -> "and" | Or -> "or" | Xor -> "xor"

(* the operand type an operation needs, and the type it gives; Eq/Ne take any (equal) types *)
let op_types (op : binop) : ty option * ty =
  match op with
  | Add | Sub | Mul | Div | Mod -> (Some TNat, TNat)
  | Lt | Le | Gt | Ge -> (Some TNat, TBool)
  | Eq | Ne -> (None, TBool)
  | And | Or | Xor -> (Some TBool, TBool)

let mismatch (what : string) (want : ty) (got : ty) : string =
  what ^ ": expected " ^ ty_name want ^ ", got " ^ ty_name got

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
              if ta <> tb then Error (mismatch ("right operand of " ^ op_name op) ta tb) else Ok res))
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
