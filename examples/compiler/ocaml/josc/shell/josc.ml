(* josc: the compiler's shell (trusted, not extracted). Reads a .jos file, tokenizes it (characters
   are not in the pdd-ml subset yet), runs the extracted pipeline (Parse, Typecheck, Codegen, Asm),
   writes the assembly, and assembles and links it with the runtime.
   Usage: josc file.jos [-o out] [-S]   (-S: stop after writing out.asm) *)

let tokenize (s : string) : (Parse.token list, string) result =
  let n = String.length s in
  let rec go i acc =
    if i >= n then Ok (List.rev acc)
    else
      match s.[i] with
      | ' ' | '\t' | '\n' | '\r' -> go (i + 1) acc
      | ';' -> let rec skip j = if j < n && s.[j] <> '\n' then skip (j + 1) else j in go (skip i) acc
      | '(' -> go (i + 1) (Parse.LP :: acc)
      | ')' -> go (i + 1) (Parse.RP :: acc)
      | _ ->
          let rec stop j = if j < n && not (String.contains " \t\n\r();" s.[j]) then stop (j + 1) else j in
          let j = stop i in
          let a = String.sub s i (j - i) in
          if String.for_all (fun c -> c >= '0' && c <= '9') a then
            match int_of_string_opt a with
            | Some k -> go j (Parse.TNum k :: acc)
            | None -> Error ("constant too large: " ^ a ^ " (at most " ^ string_of_int max_int ^ ")")
          else go j (Parse.TAtom a :: acc)
  in
  go 0 []

let read_file f = In_channel.with_open_bin f In_channel.input_all

let () =
  let args = Array.to_list Sys.argv |> List.tl in
  let rec opts args (src, out, asm_only) =
    match args with
    | [] -> (src, out, asm_only)
    | "-o" :: o :: rest -> opts rest (src, Some o, asm_only)
    | "-S" :: rest -> opts rest (src, out, true)
    | f :: rest -> opts rest (Some f, out, asm_only)
  in
  let src, out, asm_only = opts args (None, None, false) in
  let src = match src with Some f -> f | None -> prerr_endline "usage: josc file.jos [-o out] [-S]"; exit 2 in
  let out = match out with Some o -> o | None -> Filename.remove_extension src in
  let fail m = prerr_endline ("josc: " ^ m); exit 1 in
  let toks = match tokenize (read_file src) with Ok t -> t | Error m -> fail m in
  let e = match Parse.program toks with Ok e -> e | Error m -> fail ("syntax: " ^ m) in
  let code, tc = match Codegen.compile e with Ok r -> r | Error m -> fail m in
  Out_channel.with_open_bin (out ^ ".asm") (fun oc -> output_string oc (Asm.file code tc));
  if not asm_only then begin
    let here = Filename.dirname Sys.executable_name in
    let runtime = Filename.concat here "../../../runtime/runtime.c" in
    let run c = if Sys.command c <> 0 then fail ("failed: " ^ c) in
    run (Printf.sprintf "nasm -f macho64 %s.asm -o %s.o" out out);
    run (Printf.sprintf "clang -arch x86_64 -w %s %s.o -o %s" (Filename.quote runtime) out (Filename.quote out))
  end
