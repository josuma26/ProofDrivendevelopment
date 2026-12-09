import Proofs.CompilerSimL
/-!
# Proofs: compiler — C1, the compiled program (milestone 2)

The program is `mov r8, rdx`, the main expression's stack check, its code, `ret`, the error and
out-of-memory stubs, then each function's code. With the runtime's registers this gives a context
`g` whose invariant `Glob g` holds; the simulation `sim_all` then runs the main expression from an
empty frame, and its `ret` (the stack pointer at the base) hands the value to the runtime. Out of
memory at call level 0 with nothing allocated is the specification's `OomOk`.
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimH Proofs.CompilerSimI Proofs.CompilerSimL

namespace Proofs.CompilerTop

/-! ## Code inside a list -/

theorem sub_pre {out X Y : List instr} (h : out = X ++ Y) : Sub out 0 X := by
  subst h; intro i hi; rw [Nat.zero_add, List.getElem?_append_left hi]

theorem sub_post {out P Y X : List instr} {off : Nat} (h : out = P ++ Y) (hs : Sub Y off X) :
    Sub out (P.length + off) X := by
  subst h; intro i hi
  rw [show P.length + off + i = P.length + (off + i) by omega, List.getElem?_append_right (by omega),
    Nat.add_sub_cancel_left]
  exact hs i hi

/-- Each function's code inside the code `gen_codes` makes: its label (`3 + k + j` for the `j`-th),
its stack check, the two pushes, its body's code, then dropping them and returning. -/
theorem gen_codes_at : ∀ (codes : List Closure.code) (k next n' : ML.int) (out : List instr),
    Codegen.gen_codes k next codes = .Ok (out, n') → 0 ≤ k.toInt → k.toInt + codes.length < 2 ^ 61 →
    ∀ (j : Nat) x body, codes[j]? = some (x, body) → ∃ off nx cb n1,
      Codegen.gen [some x, none] nx body = .Ok (cb, n1) ∧
      Sub out off ([.Label (ML.int.ofInt (3 + k.toInt + j))] ++ Codegen.stack_check (2 + Codegen.depth body) ++
        [.Push .R9, .Push .RAX] ++ cb ++ [.Add (.Reg .RSP) (.Imm 16), .Ret])
  | [], _, _, _, _, _, _, _, j, _, _, hj => by simp at hj
  | (arg, b) :: rest, k, next, n', out, h, hk0, hk, j, x, body, hj => by
    simp only [Codegen.gen_codes] at h
    cases h1 : Codegen.gen [some arg, none] next b with
    | Error _ => simp [h1] at h
    | Ok r1 =>
    obtain ⟨cb, n1⟩ := r1
    cases h2 : Codegen.gen_codes (k + 1) n1 rest with
    | Error _ => simp [h1, h2] at h
    | Ok r2 =>
    obtain ⟨cr, n2⟩ := r2
    simp only [h1, h2, ML.result.Ok.injEq, Prod.mk.injEq] at h; obtain ⟨rfl, rfl⟩ := h
    simp only [List.length_cons] at hk
    have hfl := Proofs.CompilerLabels.first_label_add k hk0 (by omega)
    cases j with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
      obtain ⟨rfl, rfl⟩ := hj
      have hlab : Codegen.first_label + k = ML.int.ofInt (3 + k.toInt + ((0 : Nat) : Int)) := by
        apply ML.int.toInt_inj.1
        rw [hfl, ML.int.toInt_ofInt_of_fits _ (by have := ML.int.toInt_lt k; omega)]; simp
      exact ⟨0, next, cb, n1, h1, sub_pre (Y := cr) (by rw [← hlab]; simp)⟩
    | succ j =>
      simp only [List.getElem?_cons_succ] at hj
      have hk1 : (k + 1).toInt = k.toInt + 1 := ML.int.toInt_add_one _ (by omega)
      obtain ⟨off, nx, cb', n1', hg, hs⟩ := gen_codes_at rest (k + 1) n1 n2 cr h2 (by omega) (by omega) j x body hj
      rw [hk1, show 3 + (k.toInt + 1) + (j : Int) = 3 + k.toInt + ((j + 1 : Nat) : Int) by push_cast; ring] at hs
      exact ⟨_, nx, cb', n1', hg, sub_post (P := [.Label (Codegen.first_label + k)] ++ Codegen.stack_check (2 + Codegen.depth b) ++
        [.Push .R9, .Push .RAX] ++ cb ++ [.Add (.Reg .RSP) (.Imm 16), .Ret]) (by simp) hs⟩

/-! ## How the run ends -/

/-- The statement of C1 for one program, its code and one budget. -/
def Goal1 (regs : X86.reg → BitVec 64) (addr : Nat → BitVec 64) (cd : List instr) (n : Nat) (e : expr) : Prop :=
  let r := exec n [] e
  let run := X86.run (configOf regs addr) cd
  match r.out with
  | .timeout => run n (X86.start regs) = .running ∨
      (run n (X86.start regs) = .failed 4 ∧ OomOk regs e r)
  | o => ∃ k, run k (X86.start regs) = expected o ∨
      (run k (X86.start regs) = .failed 4 ∧ OomOk regs e r)

/-- Out of memory, whatever the outcome. -/
theorem goal1_oom {regs : X86.reg → BitVec 64} {addr : Nat → BitVec 64} {cd : List instr} {n K : Nat} {e : expr}
    (hE : Ends (configOf regs addr) cd (X86.start regs) K (.failed 4)) (hO : OomOk regs e (exec n [] e))
    (hw : (exec n [] e).out ≠ .wrong) : Goal1 regs addr cd n e := by
  unfold Goal1; dsimp only
  have hK : run (configOf regs addr) cd K (X86.start regs) = .failed 4 := by simpa using hE 0
  cases ho : (exec n [] e).out with
  | wrong => exact absurd ho hw
  | timeout => rcases ends_run hE n with h | h
               · exact Or.inl h
               · exact Or.inr ⟨h, hO⟩
  | val v => exact ⟨K, Or.inr ⟨hK, hO⟩⟩
  | err er => exact ⟨K, Or.inr ⟨hK, hO⟩⟩

/-- From the simulation of the main expression (entered after `K` steps, with the stack pointer at
the stack's base and followed by `ret`). -/
theorem goal1_out {g : G} {regs : X86.reg → BitVec 64} {addr : Nat → BitVec 64} {cd : List instr} {n : Nat}
    {e : expr} {t : ty} (hst : g.st = configOf regs addr) (hcode : g.code = cd) (hN : g.N = constructs e)
    {m2 : Machine} {K : Nat} {Ψ : Heap} {sp R : Nat} {cm : List instr}
    (hs : Steps g.st g.code K (X86.start regs) m2) (hret : g.code[m2.pc + cm.length]? = some .Ret)
    (hrsp : m2.regs .RSP = g.st.base) (hb : isBase t = true) (hgood : Proofs.Compiler.Good t (exec n [] e).out)
    (h : Out g Ψ m2 m2.pc cm sp R 0 0 n (exec n [] e)) : Goal1 regs addr cd n e := by
  obtain ⟨st, code', codes, N⟩ := g
  simp only at hst hcode hN
  subst hst hcode hN
  have hoom : ∀ r, OomC ⟨configOf regs addr, code', codes, constructs e⟩ 0 0 r → OomOk regs e r := by
    intro r h; simpa [OomC, OomOk, configOf] using h
  unfold Goal1; dsimp only
  unfold Out at h
  cases ho : (exec n [] e).out with
  | wrong => exact absurd ho (good_ne_wrong hgood)
  | timeout =>
    rw [ho] at h; simp only at h
    exact timeout_of_steps hs (h.imp id (fun x => ⟨x.1, hoom _ x.2⟩))
  | err er =>
    rw [ho] at h; simp only at h
    obtain ⟨k, hk | ⟨hk, hO⟩⟩ := h
    · exact ⟨K + k, Or.inl (by simpa using (Ends.steps hs hk) 0)⟩
    · exact ⟨K + k, Or.inr ⟨by simpa using (Ends.steps hs hk) 0, hoom _ hO⟩⟩
  | val v =>
    rw [ho] at h; simp only at h
    rcases h with ⟨k, m', Ψ', R', st', pc', rel', -, -, -, -, -, -, rsp', -, -, -, -⟩ | ⟨k, hk, hO⟩
    · obtain ⟨hw, -⟩ := rel_base hb (good_val hgood ho) rel'
      have sr := step_ret (st := configOf regs addr) (code := code') (m := m') (by rw [pc']; exact hret)
        (by rw [rsp', hrsp])
      have := (Ends.steps (hs.trans st') (ends_of_step sr)) 0
      rw [hw] at this
      exact ⟨K + k + 1, Or.inl (by simpa [expected] using this)⟩
    · exact ⟨K + k, Or.inr ⟨by simpa using (Ends.steps hs hk) 0, hoom _ hO⟩⟩

/-! ## C1 -/

theorem _root_.Spec.Compiler.C1_proof : Spec.Compiler.C1 := by
  intro e code tc hc regs addr hinj hroom n
  show Goal1 regs addr code n e
  unfold Codegen.compile at hc
  cases ht : Typecheck.type_of [] e with
  | Error _ => simp [ht] at hc
  | Ok t =>
  simp only [ht] at hc
  split_ifs at hc with hbig
  have hsize := (Proofs.CompilerCount.small_iff e).1 hbig
  have hty := Proofs.Compiler.sound [] e t ht
  revert hc
  cases hp : Codegen.program e with
  | Error _ => intro h; cases t <;> simp at h
  | Ok pc =>
  intro hc
  have hpc : pc = code ∧ isBase t = true := by
    cases t <;> simp at hc <;> simp [isBase, hc.1]
  obtain ⟨rfl, hbase⟩ := hpc
  obtain ⟨cm, n1, cc', n2, h1, h2, rfl⟩ := Proofs.CompilerLabels.program_eq hp
  have hgood := Proofs.Compiler.exec_good n [] [] e t .nil hty
  -- bounds
  obtain ⟨hBm, hdm, hcb⟩ := Proofs.CompilerBound.cc_bnd e [] [] [] (constructs e) (by simp) le_rfl (by omega)
    (fun c hc => by simp at hc)
  obtain ⟨new, hnew, hsz⟩ := Proofs.CompilerLabels.cc_size [] [] [] e
  have hlen_new : new.length ≤ Proofs.CompilerLabels.csum new := by
    clear hnew hsz
    induction new with
    | nil => simp [Proofs.CompilerLabels.csum]
    | cons c rest ih =>
      simp only [Proofs.CompilerLabels.csum, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
      have := Proofs.CompilerLabels.cpos c.2; omega
  have hcodes_len : (Closure.convert e).1.length < 2 ^ 27 := by
    show (cc [] [] [] e).2.length < _
    rw [hnew]; simp; omega
  -- the code's layout
  set d := Codegen.depth (Closure.convert e).2 with hd
  set C := Proofs.CompilerLabels.prog d cm cc' with hC
  have hlen5 : (Codegen.stack_check d).length = 5 := by simp [Codegen.stack_check]
  have hClen : C.length = 13 + cm.length + cc'.length := by
    simp [hC, Proofs.CompilerLabels.prog, hlen5]; omega
  have hD := Proofs.CompilerLabels.prog_D hsize h1 h2 d
  have hc0 : C[0]? = some (.Mov (.Reg .R8) (.Reg .RDX)) := by simp [hC, Proofs.CompilerLabels.prog]
  have hsc : Sub C 1 (Codegen.stack_check d) :=
    sub_at (sub_post (P := [.Mov (.Reg .R8) (.Reg .RDX)]) (by simp [hC, Proofs.CompilerLabels.prog])
      (sub_pre (Y := cm ++ ([.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4] ++ cc')) rfl)) (by simp)
  have hcm : Sub C 6 cm :=
    sub_at (sub_post (P := [.Mov (.Reg .R8) (.Reg .RDX)] ++ Codegen.stack_check d)
      (by simp [hC, Proofs.CompilerLabels.prog])
      (sub_pre (Y := [.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4] ++ cc') rfl))
      (by simp [hlen5])
  have hT : Sub C (6 + cm.length) [.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4] :=
    sub_at (sub_post (P := [.Mov (.Reg .R8) (.Reg .RDX)] ++ Codegen.stack_check d ++ cm)
      (by simp [hC, Proofs.CompilerLabels.prog]) (sub_pre (Y := cc') rfl)) (by simp [hlen5]; omega)
  have hcc : ∀ off X, Sub cc' off X → Sub C (13 + cm.length + off) X := fun off X h =>
    sub_at (sub_post (P := [.Mov (.Reg .R8) (.Reg .RDX)] ++ Codegen.stack_check d ++ cm ++
      [.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4])
      (by simp [hC, Proofs.CompilerLabels.prog]) h) (by simp [hlen5]; omega)
  have hT' : ∀ i, i < 7 → C[6 + cm.length + i]? =
      ([.Ret, .Label 0, .Fail 1, .Label 1, .Fail 2, .Label 2, .Fail 4] : List instr)[i]? :=
    fun i hi => hT i (by simpa using hi)
  -- the context
  obtain ⟨g, hgst, hgcode, hgcodes, hgN⟩ : ∃ g : G, g.st = configOf regs addr ∧ g.code = C ∧
      g.codes = (Closure.convert e).1 ∧ g.N = constructs e := ⟨⟨_, _, _, _⟩, rfl, rfl, rfl, rfl⟩
  have hG : Glob g := {
    inj := by rw [hgst]; exact hinj
    stack := by rw [hgst]; exact BitVec.le_def.1 hroom.1
    heapRange := by rw [hgst]; exact BitVec.le_def.1 hroom.2.1
    disj := by
      rw [hgst]
      rcases hroom.2.2 with h | h
      · exact Or.inl (BitVec.le_def.1 h)
      · exact Or.inr (BitVec.le_def.1 h)
    dl := by rw [hgcode]; exact hD
    stubs := by
      rw [hgcode]
      intro er
      cases er
      · refine ⟨6 + cm.length + 1, Proofs.CompilerLabels.labelPos_D hD (hT' 1 (by omega)), hT' 1 (by omega),
          1, ?_, by rw [show (1 : ML.int).toInt = 1 by decide]; rfl⟩
        rw [show 6 + cm.length + 1 + 1 = 6 + cm.length + 2 by omega]; exact hT' 2 (by omega)
      · refine ⟨6 + cm.length + 3, Proofs.CompilerLabels.labelPos_D hD (hT' 3 (by omega)), hT' 3 (by omega),
          2, ?_, by rw [show (2 : ML.int).toInt = 2 by decide]; rfl⟩
        rw [show 6 + cm.length + 3 + 1 = 6 + cm.length + 4 by omega]; exact hT' 4 (by omega)
    oom := by
      rw [hgcode]
      refine ⟨6 + cm.length + 5, Proofs.CompilerLabels.labelPos_D hD (hT' 5 (by omega)), hT' 5 (by omega), ?_⟩
      rw [show 6 + cm.length + 5 + 1 = 6 + cm.length + 6 by omega]; exact hT' 6 (by omega)
    codes := by
      intro k x body hk
      rw [hgcodes] at hk
      obtain ⟨off, nx, cb, n1', hgen, hsub⟩ := gen_codes_at _ 0 n1 n2 cc' h2 (by simp) (by simp; omega) k x body hk
      simp only [Proofs.CompilerW1.lit0, add_zero] at hsub
      have hbx := hcb (x, body) (List.mem_of_getElem? hk)
      refine ⟨13 + cm.length + off, nx, cb, n1', ?_, hgen, ?_, ?_, ?_⟩
      · rw [hgcode]
        exact Proofs.CompilerLabels.labelPos_D hD (by simpa using hcc off _ hsub 0 (by simp))
      · rw [hgcode]; exact hcc off _ hsub
      · rw [hgN]; exact hbx.1
      · rw [hgN]; exact hbx.2
    small := by rw [hgN]; exact hsize }
  -- `mov r8, rdx`
  have s0 := step_mov_reg (st := g.st) (code := g.code) (m := X86.start regs) (r := .R8) (s := .Reg .RDX)
    (by rw [hgcode]; exact hc0) (read_reg _)
  set m1 := X86.next (setReg (X86.start regs) .R8 ((X86.start regs).regs .RDX)) with hm1
  have hm1pc : m1.pc = 1 := rfl
  have hm1r : ∀ r, r ≠ .R8 → m1.regs r = regs r := by
    intro r h; simp [hm1, X86.next, setReg, X86.start, h]
  have hm1r8 : m1.regs .R8 = regs .RDX := by simp [hm1, X86.next, setReg, X86.start]
  -- the main expression's stack check
  have hdm' : Proofs.CompilerBound.dep (Closure.convert e).2 ≤ constructs e := hdm
  have hw : imm (8 * d) = BitVec.ofNat 64 (8 * Proofs.CompilerBound.dep (cc [] [] [] e).1) :=
    imm8 _ _ (Proofs.CompilerBound.depth_eq _ (by omega)) (by omega)
  have sc := stack_check_run hG (m := m1) (sp := (regs .RSP).toNat) hw (by omega)
    (by rw [hm1pc, hgcode]; exact hsc) (by rw [hm1r _ (by decide), ofNat_toNat'])
    (by rw [hm1r _ (by decide), hgst]; rfl) (BitVec.isLt _)
  rcases sc with ⟨hlt, k, hk⟩ | ⟨hge, m2, hs2, hpc2, hr2, -⟩
  · -- out of memory before the main expression: its frame did not fit
    have hE := Ends.steps (Steps.one s0) hk
    rw [hgst, hgcode] at hE
    rw [hgst] at hlt
    simp only [configOf] at hlt
    have hq : 8 * constructs e + 24 ≤ (8 * constructs e + 24) * ((exec n [] e).depth + 1) :=
      Nat.le_mul_of_pos_right _ (Nat.zero_lt_succ _)
    have hdc : Proofs.CompilerBound.dep (cc [] [] [] e).1 ≤ constructs e := hdm
    exact goal1_oom hE (Or.inl (by omega)) (good_ne_wrong hgood)
  have hm2 : ∀ r, r ≠ .RCX → r ≠ .R8 → m2.regs r = regs r := fun r h h' => by rw [hr2 r h, hm1r r h']
  have hctx : Ctx g (fun _ => none) [] [] [] [] (regs .RSP).toNat m2 (regs .RSI).toNat := {
    rsp := by rw [hm2 _ (by decide) (by decide), ofNat_toNat']
    top := by rw [hgst]; simp [configOf]
    locs := fun y hy => by simp at hy
    caps := fun h => absurd rfl h
    heap := fun _ _ h => by simp at h
    rsi := by rw [hm2 _ (by decide) (by decide), ofNat_toNat']
    hR := by rw [hgst]; exact ⟨le_refl _, BitVec.le_def.1 hroom.2.1⟩
    r8 := by rw [hr2 _ (by decide), hm1r8, hgst]; rfl
    rdi := by rw [hm2 _ (by decide) (by decide), hgst]; rfl }
  have hfv : ∀ y ∈ Closure.fv e, y ∈ ([] : List String) ∨ y ∈ ([] : List String) :=
    fun y hy => absurd (Proofs.CompilerScope.fv_typed hty y hy) (by simp)
  have res := sim_all hG n [] e t hty [] .nil [] [] [] (by rw [hgcodes]; exact List.prefix_refl _) hfv
    (by rw [hgN]; exact hBm) [] _ cm n1 (fun _ => none) m2 (regs .RSP).toNat (regs .RSI).toNat 0 0 h1 hctx
    (by rw [hgcode, hpc2, hm1pc]; exact sub_at hcm (by omega))
    (by rw [hgcode, hpc2, hm1pc, hClen]; omega)
    hge (by rw [hgN]; simp; omega) (by rw [hgst]; simp [configOf]) (by rw [hgst]; simp [configOf])
  exact goal1_out hgst hgcode hgN (.step s0 hs2)
    (by rw [hpc2, hm1pc, show 1 + 5 + cm.length = 6 + cm.length + 0 by omega, hgcode]; exact hT' 0 (by omega))
    (by rw [hm2 _ (by decide) (by decide), hgst]; rfl) hbase hgood res

end Proofs.CompilerTop
