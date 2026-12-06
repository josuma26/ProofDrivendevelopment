(* the stack machine (design/babyc.md, "The machine"); the stack's top is the head of the list *)
type instr =
  | Push of int
  | Get of int (* copy the value k places below the top *)
  | IAdd
  | ISub
  | IMul
  | ILess
  | Branch of instr list * instr list (* pop; run the first list if not 0, else the second *)
  | Slide (* remove the value just below the top *)

let rec nth (s : int list) (k : int) : int option =
  match s with [] -> None | v :: rest -> if k = 0 then Some v else nth rest (k - 1)

let rec exec (code : instr list) (s : int list) : int list option =
  match code with
  | [] -> Some s
  | Push n :: rest -> exec rest (n :: s)
  | Get k :: rest -> (match nth s k with Some v -> exec rest (v :: s) | None -> None)
  | IAdd :: rest -> (match s with b :: a :: s' -> exec rest ((a + b) :: s') | _ -> None)
  | ISub :: rest -> (match s with b :: a :: s' -> exec rest ((a - b) :: s') | _ -> None)
  | IMul :: rest -> (match s with b :: a :: s' -> exec rest ((a * b) :: s') | _ -> None)
  | ILess :: rest -> (match s with b :: a :: s' -> exec rest ((if a < b then 1 else 0) :: s') | _ -> None)
  | Branch (t, f) :: rest -> (
      match s with
      | v :: s' -> (
          match if v = 0 then exec f s' else exec t s' with Some s'' -> exec rest s'' | None -> None)
      | [] -> None)
  | Slide :: rest -> (match s with v :: _ :: s' -> exec rest (v :: s') | _ -> None)
