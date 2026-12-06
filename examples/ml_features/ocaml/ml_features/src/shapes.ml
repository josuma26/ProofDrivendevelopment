(* pdd-ml feature tour: types *)
type color = Red | Green | Blue

type point = { x : int; y : int }

type shape =
  | Circle of point * int
  | Rect of point * point
  | Group of shape list

type 'a tree = Leaf | Node of 'a tree * 'a * 'a tree

type expr =
  | Num of int
  | Add of expr * expr
  | Neg of expr
  | IfZero of expr * stmt
and stmt =
  | Ret of expr
  | Seq of stmt * stmt

type env = (string * int) list

let origin = { x = 0; y = 0 }

let move p dx = { p with x = p.x + dx }

let is_warm = function Red -> true | Green | Blue -> false

let rec count_shapes s =
  match s with
  | Circle _ | Rect _ -> 1
  | Group ss -> List.fold_left (fun acc s -> acc + count_shapes s) 0 ss

let rec size = function Leaf -> 0 | Node (l, _, r) -> size l + 1 + size r

let rec insert (k : int) t =
  match t with
  | Leaf -> Node (Leaf, k, Leaf)
  | Node (l, v, r) as n -> if k < v then Node (insert k l, v, r) else if k > v then Node (l, v, insert k r) else n

let rec to_list t = match t with Leaf -> [] | Node (l, v, r) -> to_list l @ (v :: to_list r)

let rec eval_e e =
  match e with
  | Num n -> n
  | Add (a, b) -> eval_e a + eval_e b
  | Neg a -> - (eval_e a)
  | IfZero (a, s) -> if eval_e a = 0 then exec_s s else 1
and exec_s s = match s with Ret e -> eval_e e | Seq (_, b) -> exec_s b
