(* Joscript syntax (design/compiler.md, "Syntax"), milestone 2: naturals, booleans, unit,
   operations, let, if, functions, application, letrec. Later milestones add data and
   polymorphism. *)

type ty = TNat | TBool | TUnit | TFun of ty * ty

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
  | Fun of string * ty * expr            (* (fun (x t) e) *)
  | App of expr * expr                   (* (f e) *)
  | Letrec of (string * ty * expr) list * expr   (* (letrec ((f t e) ...) body), each e a fun *)
