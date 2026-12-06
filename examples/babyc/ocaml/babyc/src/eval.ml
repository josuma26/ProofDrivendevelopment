(* the meaning of a program: evaluation in an environment (most recent binding first) *)
open Syntax

type env = (string * int) list

let rec eval (env : env) (e : expr) : int option =
  match e with
  | Num n -> Some n
  | Var x -> List.assoc_opt x env
  | Add (a, b) -> (match (eval env a, eval env b) with Some x, Some y -> Some (x + y) | _ -> None)
  | Sub (a, b) -> (match (eval env a, eval env b) with Some x, Some y -> Some (x - y) | _ -> None)
  | Mul (a, b) -> (match (eval env a, eval env b) with Some x, Some y -> Some (x * y) | _ -> None)
  | Less (a, b) ->
      (match (eval env a, eval env b) with Some x, Some y -> Some (if x < y then 1 else 0) | _ -> None)
  | If (c, a, b) -> (
      match eval env c with None -> None | Some v -> if v = 0 then eval env b else eval env a)
  | Let (x, a, b) -> (
      match eval env a with None -> None | Some v -> eval ((x, v) :: env) b)
