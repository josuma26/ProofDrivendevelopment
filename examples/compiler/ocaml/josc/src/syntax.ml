(* Joscript syntax (design/compiler.md, "Syntax"), milestone 1: naturals, booleans, unit,
   operations, let, if. Later milestones add functions, data and polymorphism. *)

type ty = TNat | TBool | TUnit

type binop =
  | Add | Sub | Mul | Div | Mod          (* on naturals *)
  | Lt | Le | Gt | Ge                    (* comparisons of naturals *)
  | Eq | Ne                              (* naturals, booleans or units *)
  | And | Or | Xor                       (* booleans; and/or short-circuit *)

type expr =
  | Nat of int
  | Bool of bool
  | Unit
  | Var of string
  | Binop of binop * expr * expr
  | Not of expr
  | Let of string * ty * expr * expr     (* (let x t e1 e2) *)
  | If of expr * expr * expr
