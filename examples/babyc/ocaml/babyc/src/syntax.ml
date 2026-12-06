(* babyc source language (design/babyc.md, "The language") *)
type expr =
  | Num of int
  | Var of string
  | Add of expr * expr
  | Sub of expr * expr
  | Mul of expr * expr
  | Less of expr * expr (* 1 if a < b, else 0 *)
  | If of expr * expr * expr (* if c <> 0 then a else b *)
  | Let of string * expr * expr

(* number of constructs *)
let rec size e =
  match e with
  | Num _ | Var _ -> 1
  | Add (a, b) | Sub (a, b) | Mul (a, b) | Less (a, b) -> 1 + size a + size b
  | If (c, a, b) -> 1 + size c + size a + size b
  | Let (_, a, b) -> 1 + size a + size b
