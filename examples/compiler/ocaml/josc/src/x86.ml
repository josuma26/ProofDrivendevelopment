(* The x86-64 instructions the compiler emits (design/compiler.md, "The machine"). Their meaning
   is a model in Lean (Spec/Compiler.lean); Asm prints them as NASM text.
   Values are tagged words: a natural n is 2n+1, false/true are 1/3, () is 1. *)

type reg = RAX | RCX | RDX | RSP | RDI   (* rdi: the stack limit at the program's entry *)

type operand =
  | Reg of reg
  | Imm of int          (* sign-extended to 64 bits *)
  | Mem of reg * int    (* the 8-byte word at [reg + offset] *)

(* unsigned conditions on the carry and zero flags *)
type cond = E | NE | B | BE | A | AE

type instr =
  | Mov of operand * operand     (* destination, source *)
  | Add of operand * operand
  | Sub of operand * operand
  | Xor of operand * operand
  | Cmp of operand * operand
  | Shr1 of reg                  (* shift right by one bit *)
  | Mul of reg                   (* rdx:rax := rax * reg, unsigned *)
  | Div of reg                   (* rax, rdx := rdx:rax / reg, rdx:rax % reg, unsigned *)
  | Push of reg
  | Pop of reg
  | Jcc of cond * int            (* jump to the label when the condition holds *)
  | Jmp of int
  | Label of int
  | Fail of int                  (* call the runtime's error routine with this code; never returns *)
  | Ret
