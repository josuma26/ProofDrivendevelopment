(* End-to-end check of the OCaml binding: random operation sequences run natively (bank.ml on the
   generated SQLite shell, one transaction per operation) and the same sequence in Lean (the
   extracted bank.ml on ofDB, i.e. PDD.SQL); prints one Lean #guard per sequence.
     check <schema.sql> <N> *)

let st = Random.State.make [| 20261206 |]
let transfers = ref 0
let ids = [| "a"; "b"; "c" |]
let id () = ids.(Random.State.int st 3)
let amount () = match Random.State.int st 6 with 0 -> 0 | 1 -> -3 | 2 -> max_int | _ -> Random.State.int st 50

type op = Open of string | Deposit of string * int | Withdraw of string * int | Transfer of string * string * int

let gen_op () = match Random.State.int st 4 with
  | 0 -> Open (id ())
  | 1 -> Deposit (id (), amount ())
  | 2 -> Withdraw (id (), amount ())
  | _ -> Transfer (id (), id (), amount ())

let lean_int n = Printf.sprintf "(%d : ML.int)" n
let lean_op = function
  | Open i -> Printf.sprintf "ml.bank.Bank_db.ofDB.openAccount %S" i
  | Deposit (i, n) -> Printf.sprintf "ml.bank.Bank.deposit ml.bank.Bank_db.ofDB %S %s" i (lean_int n)
  | Withdraw (i, n) -> Printf.sprintf "ml.bank.Bank.withdraw ml.bank.Bank_db.ofDB %S %s" i (lean_int n)
  | Transfer (i, j, n) -> Printf.sprintf "ml.bank.Bank.transfer ml.bank.Bank_db.ofDB %S %S %s" i j (lean_int n)

let () =
  let schema = In_channel.with_open_text Sys.argv.(1) In_channel.input_all in
  let n = int_of_string Sys.argv.(2) in
  print_string "import Gen.ML.BankSql\n\n";
  for _ = 1 to n do
    let db = Sqlite3.db_open ":memory:" in
    if Sqlite3.exec db schema <> Sqlite3.Rc.OK then failwith (Sqlite3.errmsg db);
    let q = Bank_sqlite.make db in
    (* half the sequences start with funded accounts, so transfers succeed often *)
    let setup = if Random.State.bool st then [ Open "a"; Open "b"; Deposit ("a", 100); Deposit ("b", 40) ] else [] in
    let ops = setup @ List.init (1 + Random.State.int st 8) (fun _ -> gen_op ()) in
    let results = List.map (fun op ->
        let before = Bank.total q in
        let r =
        match Bank_sqlite.transaction db (fun () -> match op with
            | Open i -> q.Bank_db.openAccount i
            | Deposit (i, a) -> Bank.deposit q i a
            | Withdraw (i, a) -> Bank.withdraw q i a
            | Transfer (i, j, a) -> Bank.transfer q i j a) with
        | () -> "ok"
        | exception Failure m -> m in
        (* B1 on the real database: a transfer that succeeds keeps the total *)
        (match op, r with
         | Transfer _, "ok" -> incr transfers; if Bank.total q <> before then (prerr_endline "B1 violated"; exit 1)
         | _ -> ());
        r) ops in
    let accts = q.Bank_db.allAccounts () in
    let expected = Printf.sprintf "([%s], [%s])"
        (String.concat ", " (List.map (Printf.sprintf "%S") results))
        (String.concat ", " (List.map (fun (r : Bank_db.allAccounts_row) -> Printf.sprintf "(%S, %s)" r.id (lean_int r.balance)) accts)) in
    let steps = List.mapi (fun k op -> Printf.sprintf "  let r%d ← tryCatch (do %s; pure \"ok\") (fun e => pure e)" k (lean_op op)) ops in
    Printf.printf "#guard match PDD.Eff.run (do\n%s\n  let all ← ml.bank.Bank_db.ofDB.allAccounts ()\n  pure ([%s], all.map fun r => (r.id, r.balance))) sql.bank.empty with\n  | .ok (v, _) => v == %s\n  | .error _ => false\n\n"
      (String.concat "\n" steps) (String.concat ", " (List.mapi (fun k _ -> Printf.sprintf "r%d" k) ops)) expected;
    ignore (Sqlite3.db_close db)
  done;
  Printf.eprintf "%d successful transfers kept the total (B1)\n" !transfers
