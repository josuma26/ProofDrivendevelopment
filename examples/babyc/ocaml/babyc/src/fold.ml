(* constant folding (design/babyc.md, "The optimizer") *)
open Syntax

let rec fold (e : expr) : expr =
  match e with
  | Num _ | Var _ -> e
  | Add (a, b) -> (
      match (fold a, fold b) with
      | Num x, Num y -> Num (x + y)
      | a', b' -> if b' = Num 0 then a' else if a' = Num 0 then b' else Add (a', b'))
  | Sub (a, b) -> (match (fold a, fold b) with Num x, Num y -> Num (x - y) | a', b' -> Sub (a', b'))
  | Mul (a, b) -> (
      match (fold a, fold b) with
      | Num x, Num y -> Num (x * y)
      | a', b' -> if b' = Num 1 then a' else if a' = Num 1 then b' else Mul (a', b'))
  | Less (a, b) -> (
      match (fold a, fold b) with Num x, Num y -> Num (if x < y then 1 else 0) | a', b' -> Less (a', b'))
  | If (c, a, b) -> (
      match fold c with Num v -> if v = 0 then fold b else fold a | c' -> If (c', fold a, fold b))
  | Let (x, a, b) -> Let (x, fold a, fold b)
