(* Code generation (design/compiler.md, "The compiled program"), milestone 2, from the core
   program (Closure). Every value is computed into rax. Variables and pending operands live on
   the stack: [names] gives the stack slots from the top (Some x for variable x, None for an
   operand or the closure), slot i is the word at [rsp + 8i]. In a code's body the last slot is
   the closure. Labels are numbers: 0, 1, 2 are the error stubs, code k is at label 3 + k, the
   rest are fresh. *)
open Syntax
open X86
open Closure

let overflow_label = 0
let div_zero_label = 1
let oom_label = 2
let overflow_code = 1
let div_zero_code = 2
let oom_code = 4
let first_label = 3

(* the largest program compiled has fewer constructs than this, so that every label, stack
   offset, closure offset and immediate stays far from the limits of OCaml's ints and of the
   instructions *)
let max_constructs = 134217728

let cap (n : int) : int = if n >= max_constructs then max_constructs else n

(* the number of constructs of e, or max_constructs when it has at least that many (counting
   stops there, so the count never wraps around) *)
let rec constructs (e : expr) : int =
  match e with
  | Nat _ | Bool _ | Unit | Var _ -> 1
  | Binop (_, a, b) | Let (_, _, a, b) | App (a, b) -> cap (1 + constructs a + constructs b)
  | Not a | Fun (_, _, a) -> cap (1 + constructs a)
  | If (c, a, b) -> cap (1 + constructs c + constructs a + constructs b)
  | Letrec (defs, b) -> cap (1 + constructs_defs defs + constructs b)

and constructs_defs (defs : (string * ty * expr) list) : int =
  match defs with [] -> 0 | (_, _, d) :: rest -> cap (constructs d + constructs_defs rest)

(* the most stack slots e's code uses at once (each slot is 8 bytes; a call's return address
   takes one) *)
let rec depth (e : cexpr) : int =
  match e with
  | CNat _ | CBool _ | CUnit | CVar _ | CEnv _ | CClo (_, _) -> 0
  | CBinop (And, a, b) | CBinop (Or, a, b) -> max (depth a) (depth b)
  | CBinop (_, a, b) | CLet (_, a, b) -> max (depth a) (1 + depth b)
  | CApp (a, b) -> max (depth a) (1 + depth b)
  | CNot a -> depth a
  | CIf (c, a, b) -> max (depth c) (max (depth a) (depth b))
  | CLetrec (defs, b) -> List.length defs + depth b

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

(* a captured value or a local variable into rax *)
let load (names : string option list) (v : cexpr) : (instr list, string) result =
  match v with
  | CVar x -> (
      match slot x names with
      | Some i -> Ok [ Mov (Reg RAX, Mem (RSP, 8 * i)) ]
      | None -> Error ("unbound variable " ^ x))
  | CEnv i -> (
      match names with
      | [] -> Error "captured variable outside a function"
      | _ -> Ok [ Mov (Reg RAX, Mem (RSP, 8 * (List.length names - 1))); Mov (Reg RAX, Mem (RAX, 16 + (8 * i))) ])
  | _ -> Error "a captured value is a variable"

(* stop with out of memory unless [words] more words fit in the heap (rsi + 8 words must not
   wrap around nor pass the end in r8) *)
let heap_check (words : int) : instr list =
  [ Mov (Reg RCX, Reg RSI); Add (Reg RCX, Imm (8 * words)); Jcc (B, oom_label); Cmp (Reg RCX, Reg R8);
    Jcc (A, oom_label) ]

(* the header word of a closure block with [fields] fields after it (kind 0: a function) *)
let header (fields : int) : int = 256 * fields

(* the block of a closure of code k with n captured values at rsi: its header and code address
   (the captured fields are written after) *)
let block_head (k : int) (n : int) : instr list =
  [ Mov (Reg RCX, Imm (header (1 + n))); Mov (Mem (RSI, 0), Reg RCX); Lea (RCX, first_label + k);
    Mov (Mem (RSI, 8), Reg RCX) ]

(* store the captured values into the block at [base_reg + 16 + 8j]: each is loaded into rax, the
   block's address is read by [addr] into rcx *)
let rec store_caps (names : string option list) (addr : instr list) (j : int) (caps : cexpr list) :
    (instr list, string) result =
  match caps with
  | [] -> Ok []
  | v :: rest -> (
      match (load names v, store_caps names addr (j + 1) rest) with
      | Error m, _ | _, Error m -> Error m
      | Ok cv, Ok cr -> Ok (cv @ addr @ [ Mov (Mem (RCX, 16 + (8 * j)), Reg RAX) ] @ cr))

(* code computing e into rax, leaving the stack as it was; and the next free label *)
let rec gen (names : string option list) (next : int) (e : cexpr) : (instr list * int, string) result =
  match e with
  | CNat n -> Ok (nat_const n, next)
  | CBool b -> Ok ([ Mov (Reg RAX, Imm (if b then 3 else 1)) ], next)
  | CUnit -> Ok ([ Mov (Reg RAX, Imm 1) ], next)
  | CVar _ | CEnv _ -> ( match load names e with Error m -> Error m | Ok c -> Ok (c, next))
  | CBinop (And, a, b) | CBinop (Or, a, b) -> (
      (* and (stop at 1 = false) / or (stop at 3 = true): when a's value is the stop value, it is
         the result and b is not evaluated *)
      let stop = (match e with CBinop (And, _, _) -> 1 | _ -> 3) in
      match gen names (next + 1) a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen names n1 b with
          | Error m -> Error m
          | Ok (cb, n2) -> Ok (ca @ [ Cmp (Reg RAX, Imm stop); Jcc (E, next) ] @ cb @ [ Label next ], n2)))
  | CBinop (op, a, b) -> (
      match gen names next a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen (None :: names) n1 b with
          | Error m -> Error m
          | Ok (cb, n2) ->
              let co, n3 = operate op n2 in
              Ok (ca @ [ Push RAX ] @ cb @ [ Mov (Reg RCX, Reg RAX); Pop RAX ] @ co, n3)))
  | CNot a -> (
      match gen names next a with Error m -> Error m | Ok (ca, n1) -> Ok (ca @ [ Xor (Reg RAX, Imm 2) ], n1))
  | CLet (x, a, b) -> (
      match gen names next a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen (Some x :: names) n1 b with
          | Error m -> Error m
          | Ok (cb, n2) -> Ok (ca @ [ Push RAX ] @ cb @ [ Add (Reg RSP, Imm 8) ], n2)))
  | CIf (c, a, b) -> (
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
  | CClo (k, caps) -> (
      let n = List.length caps in
      match store_caps names [ Mov (Reg RCX, Reg RSI) ] 0 caps with
      | Error m -> Error m
      | Ok cs ->
          Ok (heap_check (2 + n) @ block_head k n @ cs @ [ Mov (Reg RAX, Reg RSI); Add (Reg RSI, Imm (8 * (2 + n))) ], next))
  | CApp (a, b) -> (
      match gen names next a with
      | Error m -> Error m
      | Ok (ca, n1) -> (
          match gen (None :: names) n1 b with
          | Error m -> Error m
          | Ok (cb, n2) -> Ok (ca @ [ Push RAX ] @ cb @ [ Pop R9; CallMem (R9, 8) ], n2)))
  | CLetrec (defs, b) -> (
      let names2 = bind_names defs names in
      match (fill names2 defs, gen names2 next b) with
      | Error m, _ | _, Error m -> Error m
      | Ok cf, Ok (cb, n1) -> Ok (alloc defs @ cf @ cb @ [ Add (Reg RSP, Imm (8 * List.length defs)) ], n1))

(* the letrec's names on the stack, the last definition's on top *)
and bind_names (defs : (string * int * cexpr list) list) (names : string option list) : string option list =
  match defs with [] -> names | (f, _, _) :: rest -> bind_names rest (Some f :: names)

(* each definition's block, its address pushed *)
and alloc (defs : (string * int * cexpr list) list) : instr list =
  match defs with
  | [] -> []
  | (_, k, caps) :: rest ->
      let n = List.length caps in
      heap_check (2 + n) @ block_head k n @ [ Push RSI; Add (Reg RSI, Imm (8 * (2 + n))) ] @ alloc rest

(* each definition's captured values, read with all the names bound, stored into its block *)
and fill (names : string option list) (defs : (string * int * cexpr list) list) : (instr list, string) result =
  match defs with
  | [] -> Ok []
  | (f, k, caps) :: rest -> (
      if k < 0 then Error ("definition of " ^ f ^ ": letrec defines functions only")
      else
        match slot f names with
        | None -> Error ("unbound variable " ^ f)
        | Some i -> (
            match (store_caps names [ Mov (Reg RCX, Mem (RSP, 8 * i)) ] 0 caps, fill names rest) with
            | Error m, _ | _, Error m -> Error m
            | Ok cs, Ok cr -> Ok (cs @ cr)))

(* the stack check for [slots] more slots: rsp - 8 * slots must not wrap around and must stay at
   or above the limit in rdi *)
let stack_check (slots : int) : instr list =
  [ Mov (Reg RCX, Reg RSP); Sub (Reg RCX, Imm (8 * slots)); Jcc (B, oom_label); Cmp (Reg RCX, Reg RDI);
    Jcc (B, oom_label) ]

(* the codes, from code k on: each checks the stack for its frame, keeps the closure (r9) and the
   argument (rax) on the stack, computes its body and returns *)
let rec gen_codes (k : int) (next : int) (codes : code list) : (instr list * int, string) result =
  match codes with
  | [] -> Ok ([], next)
  | (arg, body) :: rest -> (
      match gen [ Some arg; None ] next body with
      | Error m -> Error m
      | Ok (cb, n1) -> (
          match gen_codes (k + 1) n1 rest with
          | Error m -> Error m
          | Ok (cr, n2) ->
              Ok
                ( [ Label (first_label + k) ] @ stack_check (2 + depth body) @ [ Push R9; Push RAX ] @ cb
                  @ [ Add (Reg RSP, Imm 16); Ret ] @ cr,
                  n2 )))

(* the whole program: the heap's end into r8 (the runtime passes the heap in rsi and rdx), the
   stack check, the main code returning its value in rax, the error stubs, then the codes *)
let program (e : expr) : (instr list, string) result =
  let codes, main = convert e in
  let start = first_label + List.length codes in
  match gen [] start main with
  | Error m -> Error m
  | Ok (cm, n1) -> (
      match gen_codes 0 n1 codes with
      | Error m -> Error m
      | Ok (cc, _) ->
          Ok
            ([ Mov (Reg R8, Reg RDX) ] @ stack_check (depth main) @ cm
            @ [ Ret; Label overflow_label; Fail overflow_code; Label div_zero_label; Fail div_zero_code;
                Label oom_label; Fail oom_code ]
            @ cc))

(* the result type's code for the runtime: 0 Nat, 1 Bool, 2 Unit *)
let type_code (t : ty) : int = match t with TNat -> 0 | TBool -> 1 | TUnit -> 2 | TFun (_, _) -> 3

(* check, then generate: the code and the result type's code *)
let compile (e : expr) : (instr list * int, string) result =
  match Typecheck.type_of [] e with
  | Error m -> Error ("type error: " ^ m)
  | Ok t -> (
      if constructs e >= max_constructs then Error "program too large"
      else
        match t with
        | TFun (_, _) -> Error "type error: the program's result is a function, which cannot be printed"
        | TNat | TBool | TUnit -> (
            match program e with Error m -> Error m | Ok code -> Ok (code, type_code t)))
