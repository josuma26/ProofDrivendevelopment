(* pdd-ml feature tour: values, Stdlib, another module *)
open Shapes

let wrap_add a b = a + b
let half n = n / 2
let parity n = n mod 2
let clamp (lo : int) hi n = max lo (min hi n)
let describe p = "(" ^ string_of_int p.x ^ ", " ^ string_of_int p.y ^ ")"
let lookup (env : env) k = match List.assoc_opt k env with Some v -> v | None -> 0
let names env = String.concat "," (List.map fst env)
let total_x ps = List.fold_left (fun acc p -> acc + p.x) 0 ps
let positives xs = List.filter (fun x -> x > 0) xs
let has_blue cs = List.exists (fun c -> c = Blue) cs
let sorted xs = Shapes.to_list (List.fold_left (fun t x -> Shapes.insert x t) Leaf xs)
let first_some xs = match xs with [] -> None | x :: _ -> Some x
let safe_div a b = if b = 0 then Error "division by zero" else Ok (a - b)
let pair_swap (a, b) = (b, a)
let len s = String.length s
let both_warm a b = is_warm a && is_warm b
let size_of_expr e = match e with Num _ -> 1 | Add _ | Neg _ | IfZero _ -> 2
