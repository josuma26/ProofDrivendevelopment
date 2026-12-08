(* Code generation (design/compiler.md, "The compiled program"), milestone 1.
   Every value is computed into rax. Variables and pending operands live on the stack: [names]
   gives the stack slots from the top (Some x for variable x, None for an operand), slot i is the
   word at [rsp + 8i]. Labels are numbers: 0, 1, 2 are the error stubs, the rest are fresh. *)
open Syntax
open X86

let overflow_label = 0
let div_zero_label = 1
let oom_label = 2
let overflow_code = 1
let div_zero_code = 2
let oom_code = 4
let first_label = 3

(* the largest program compiled has fewer constructs than this, so that every label, stack
   offset and immediate stays far from the limits of OCaml's ints and of the instructions *)
let max_constructs = 268435456

let cap (n : int) : int = if n >= max_constructs then max_constructs else n

(* the number of constructs of e, or max_constructs when it has at least that many (counting
   stops there, so the count never wraps around) *)
let rec constructs (e : expr) : int =
  match e with
  | Nat _ | Bool _ | Unit | Var _ -> 1
  | Binop (_, a, b) | Let (_, _, a, b) -> cap (1 + constructs a + constructs b)
  | Not a -> cap (1 + constructs a)
  | If (c, a, b) -> cap (1 + constructs c + constructs a + constructs b)

(* the most stack slots e's code uses at once (each slot is 8 bytes) *)
let rec depth (e : expr) : int =
  match e with
  | Nat _ | Bool _ | Unit | Var _ -> 0
  | Binop (And, a, b) | Binop (Or, a, b) -> max (depth a) (depth b)
  | Binop (_, a, b) | Let (_, _, a, b) -> max (depth a) (1 + depth b)
  | Not a -> depth a
  | If (c, a, b) -> max (depth c) (max (depth a) (depth b))

let rec slot (x : string) (names : string option list) : int option =
  match names with
  | [] -> None
  | n :: rest -> if n = Some x then Some 0 else (match slot x rest with Some i -> Some (i + 1) | None -> None)

(* a natural constant, tagged: one move when 2n+1 fits an int, otherwise n doubled plus one *)
let nat_const (n : int) : instr list =
  if n < 1073741824 * 1073741824 then [ Mov (Reg RAX, Imm ((2 * n) + 1)) ]
  else [ Mov (Reg RAX, Imm n); Add (Reg RAX, Reg RAX); Add (Reg RAX, Imm 1) ]

let cond_of (op : binop) : cond =
  match op with Lt -> B | Le -> BE | Gt -> A | Ge -> AE | Eq -> E | _ -> NE

(* the operation on rax (left) and rcx (right), result in rax; [next] is the next free label *)
let operate (op : binop) (next : int) : instr list * int =
  match op with
  | Add -> ([ Sub (Reg RAX, Imm 1); Add (Reg RAX, Reg RCX); Jcc (B, overflow_label) ], next)
  | Sub -> ([ Sub (Reg RAX, Reg RCX); Jcc (B, overflow_label); Add (Reg RAX, Imm 1) ], next)
  | Mul -> ([ Shr1 RAX; Sub (Reg RCX, Imm 1); Mul RCX; Jcc (B, overflow_label); Add (Reg RAX, Imm 1) ], next)
  | Div | Mod ->
      ( [ Shr1 RAX; Shr1 RCX; Cmp (Reg RCX, Imm 0); Jcc (E, div_zero_label); Mov (Reg RDX, Imm 0); Div RCX ]
        @ (if op = Mod then [ Mov (Reg RAX, Reg RDX) ] else [])
        @ [ Add (Reg RAX, Reg RAX); Add (Reg RAX, Imm 1) ],
        next )
  | Xor -> ([ Xor (Reg RAX, Reg RCX); Add (Reg RAX, Imm 1) ], next)
  | _ ->
      ( [ Cmp (Reg RAX, Reg RCX); Jcc (cond_of op, next); Mov (Reg RAX, Imm 1); Jmp (next + 1);
          Label next; Mov (Reg RAX, Imm 3); Label (next + 1) ],
        next + 2 )

(* code computing e into rax, leaving the stack as it was; and the next free label *)
let rec gen (names : string option list) (next : int) (e : expr) : (instr list * int, string) result =
  match e with
  | Nat n -> Ok (nat_const n, next)
  | Bool b -> Ok ([ Mov (Reg RAX, Imm (if b then 3 else 1)) ], next)
  | Unit -> Ok ([ Mov (Reg RAX, Imm 1) ], next)
  | Var x -> (
      match slot x names with
      | Some i -> Ok ([ Mov (Reg RAX, Mem (RSP, 8 * i)) ], next)
      | None -> Error ("unbound variable " ^ x))
  | Binop (And, a, b) | Binop (Or, a, b) -> (
      (* and (stop at 1 = false) / or (stop at 3 = true): when a's value is the stop value, it is
         the result and b is not evaluated *)
      let stop = (match e with Binop (And, _, _) -> 1 | _ -> 3) in
      match gen names (next + 1) a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen names n1 b with
          | Error m -> Error m
          | Ok (cb, n2) -> Ok (ca @ [ Cmp (Reg RAX, Imm stop); Jcc (E, next) ] @ cb @ [ Label next ], n2)))
  | Binop (op, a, b) -> (
      match gen names next a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen (None :: names) n1 b with
          | Error m -> Error m
          | Ok (cb, n2) ->
              let co, n3 = operate op n2 in
              Ok (ca @ [ Push RAX ] @ cb @ [ Mov (Reg RCX, Reg RAX); Pop RAX ] @ co, n3)))
  | Not a -> (
      match gen names next a with Error m -> Error m | Ok (ca, n1) -> Ok (ca @ [ Xor (Reg RAX, Imm 2) ], n1))
  | Let (x, _, a, b) -> (
      match gen names next a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen (Some x :: names) n1 b with
          | Error m -> Error m
          | Ok (cb, n2) -> Ok (ca @ [ Push RAX ] @ cb @ [ Add (Reg RSP, Imm 8) ], n2)))
  | If (c, a, b) -> (
      let l_else = next and l_end = next + 1 in
      match gen names (next + 2) c with
      | Error m -> Error m
      | Ok (cc, n1) -> (
          match gen names n1 a with
          | Error m -> Error m
          | Ok (ca, n2) -> (
              match gen names n2 b with
              | Error m -> Error m
              | Ok (cb, n3) ->
                  Ok
                    ( cc @ [ Cmp (Reg RAX, Imm 3); Jcc (NE, l_else) ] @ ca @ [ Jmp l_end; Label l_else ] @ cb
                      @ [ Label l_end ],
                      n3 ))))

(* the whole program: the stack check (rsp - 8 * depth must not wrap around and must stay at or
   above the limit in rdi), the code returning its value in rax, then the error stubs *)
let program (e : expr) : (instr list, string) result =
  match gen [] first_label e with
  | Error m -> Error m
  | Ok (code, _) ->
      Ok
        ([ Mov (Reg RCX, Reg RSP); Sub (Reg RCX, Imm (8 * depth e)); Jcc (B, oom_label); Cmp (Reg RCX, Reg RDI);
           Jcc (B, oom_label) ]
        @ code
        @ [ Ret; Label overflow_label; Fail overflow_code; Label div_zero_label; Fail div_zero_code;
            Label oom_label; Fail oom_code ])

(* the result type's code for the runtime: 0 Nat, 1 Bool, 2 Unit *)
let type_code (t : ty) : int = match t with TNat -> 0 | TBool -> 1 | TUnit -> 2

(* check, then generate: the code and the result type's code *)
let compile (e : expr) : (instr list * int, string) result =
  match Typecheck.type_of [] e with
  | Error m -> Error ("type error: " ^ m)
  | Ok t -> (
      if constructs e >= max_constructs then Error "program too large"
      else
        match t with
        | TNat | TBool | TUnit -> (
            match program e with Error m -> Error m | Ok code -> Ok (code, type_code t)))
