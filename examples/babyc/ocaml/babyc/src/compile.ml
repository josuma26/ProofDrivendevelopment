(* the compiler (design/babyc.md, "The compiler"). The names of the stack's slots: Some x for a
   variable, None for an operand being computed (no program name can refer to it). *)
open Syntax
open Machine

let rec index_of (x : string) (names : string option list) : int option =
  match names with
  | [] -> None
  | n :: rest -> (
      if n = Some x then Some 0 else match index_of x rest with Some i -> Some (i + 1) | None -> None)

(* the first operand's code, then the second's (computed with the first's value on the stack), then op *)
let binop ca cb op =
  match (ca, cb) with Ok ca, Ok cb -> Ok (ca @ cb @ [ op ]) | Error m, _ | _, Error m -> Error m

let rec compile (names : string option list) (e : expr) : (instr list, string) result =
  match e with
  | Num n -> Ok [ Push n ]
  | Var x -> (match index_of x names with Some i -> Ok [ Get i ] | None -> Error ("unbound variable " ^ x))
  | Add (a, b) -> binop (compile names a) (compile (None :: names) b) IAdd
  | Sub (a, b) -> binop (compile names a) (compile (None :: names) b) ISub
  | Mul (a, b) -> binop (compile names a) (compile (None :: names) b) IMul
  | Less (a, b) -> binop (compile names a) (compile (None :: names) b) ILess
  | If (c, a, b) -> (
      match (compile names c, compile names a, compile names b) with
      | Ok cc, Ok ca, Ok cb -> Ok (cc @ [ Branch (ca, cb) ])
      | Error m, _, _ | _, Error m, _ | _, _, Error m -> Error m)
  | Let (x, a, b) -> (
      match (compile names a, compile (Some x :: names) b) with
      | Ok ca, Ok cb -> Ok (ca @ cb @ [ Slide ])
      | Error m, _ | _, Error m -> Error m)

(* compile with nothing in scope, run on an empty stack *)
let run (e : expr) : (int, string) result =
  match compile [] e with
  | Error m -> Error m
  | Ok code -> ( match Machine.exec code [] with Some [ v ] -> Ok v | _ -> Error "machine error")
