import Proofs.CompilerSimI
/-!
# Proofs: compiler — C1: `letrec` (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimF Proofs.CompilerSimG Proofs.CompilerSimH Proofs.CompilerSimI

namespace Proofs.CompilerSimJ

/-- A frame's variables, without the heap's invariant (while a letrec's blocks are being filled). -/
structure Frame (g : G) (Ψ : Heap) (env : List (String × Val)) (L C : List String) (names : List (Option String))
    (sp : Nat) (m : Machine) (R : Nat) : Prop where
  rsp : m.regs .RSP = BitVec.ofNat 64 sp
  top : sp + 8 * names.length ≤ g.st.base.toNat
  locs : ∀ y ∈ L, ∃ i v w, slotN y names = some i ∧ env.lookup y = some v ∧
    word m.mem (sp + 8 * i) = some w ∧ Rel Ψ v w
  caps : C ≠ [] → ∃ p, names ≠ [] ∧ word m.mem (sp + 8 * (names.length - 1)) = some (BitVec.ofNat 64 p) ∧
    g.st.hlo.toNat ≤ p ∧ p + 16 + 8 * C.length ≤ R ∧
    ∀ i y, C[i]? = some y → y ∉ L → ∃ v w, env.lookup y = some v ∧ word m.mem (p + 16 + 8 * i) = some w ∧ Rel Ψ v w
  hR : g.st.hlo.toNat ≤ R ∧ R ≤ g.st.hhi.toNat

theorem Ctx.frame {g : G} {Ψ : Heap} {env : List (String × Val)} {L C : List String} {names : List (Option String)}
    {sp : Nat} {m : Machine} {R : Nat} (h : Ctx g Ψ env L C names sp m R) : Frame g Ψ env L C names sp m R :=
  ⟨h.rsp, h.top, h.locs, h.caps, h.hR⟩

theorem load_run_f {g : G} {Ψ : Heap} {env : List (String × Val)} {L C : List String} {names : List (Option String)}
    {sp R : Nat} {m : Machine} {x : String} {c : List instr} (hctx : Frame g Ψ env L C names sp m R)
    (hlo : g.st.lo.toNat ≤ sp) (hn : names.length < 2 ^ 30)
    (hx : x ∈ L ∨ x ∈ C) (hbi : ∀ i, Closure.var_ref L C x = .CEnv i → i.toInt < 2 ^ 30)
    (hl : Codegen.load names (Closure.var_ref L C x) = .Ok c)
    (hsub : Sub g.code m.pc c) :
    ∃ u w m', env.lookup x = some u ∧ Rel Ψ u w ∧ Steps g.st g.code c.length m m' ∧ m'.pc = m.pc + c.length ∧
      m'.regs .RAX = w ∧ (∀ r, r ≠ .RAX → m'.regs r = m.regs r) ∧ m'.mem = m.mem := by
  unfold Closure.var_ref at hl
  by_cases hL : x ∈ L
  · rw [if_pos ((Proofs.CompilerScope.mem_iff x L).2 hL)] at hl
    obtain ⟨j, u, w, hj, hu, hw, hr⟩ := hctx.locs x hL
    simp only [Codegen.load] at hl
    cases hs : Codegen.slot x names with
    | none => rw [hs] at hl; cases hl
    | some i =>
    rw [hs] at hl; cases hl
    obtain ⟨j', hj', hij⟩ := slot_rel (by omega) hs
    rw [hj] at hj'; cases hj'
    have hjl := slotN_lt hj
    have hrd := read_stack (g := g) (m := m) hctx.rsp (imm8 i j hij (by omega)) hlo
      (by have := hctx.top; omega)
    rw [hw] at hrd
    simp only [sub_cons, sub_nil] at hsub
    have s1 := step_mov_reg (st := g.st) hsub.1 hrd
    exact ⟨u, w, _, hu, hr, .one s1, by simp, by simp, fun r h => by simp [h], by simp⟩
  · have hnm : ¬ ML.List.mem x L = true := fun h => hL ((Proofs.CompilerScope.mem_iff x L).1 h)
    rw [if_neg hnm] at hl
    have hxC : x ∈ C := hx.resolve_left hL
    cases hi : Closure.index_of x C with
    | none =>
      exfalso
      have : ∀ xs : List String, x ∈ xs → Closure.index_of x xs ≠ none := by
        intro xs hm; induction xs with
        | nil => simp at hm
        | cons y rest ih =>
          unfold Closure.index_of; split_ifs with e
          · simp
          · have : x ∈ rest := by rcases List.mem_cons.1 hm with h | h; exact absurd (beq_iff_eq.2 h.symm) e; exact h
            cases h' : Closure.index_of x rest
            · exact absurd h' (ih this)
            · simp
      exact this C hxC hi
    | some i =>
    rw [hi] at hl
    obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps (List.ne_nil_of_mem hxC)
    have := hhi_lt g; have := hctx.hR
    obtain ⟨j, hij, hCj⟩ := index_of_get (by omega) hi
    have hjl := (List.getElem?_eq_some_iff.1 hCj).1
    have hj30 : (j : Int) < 2 ^ 30 := by
      rw [← hij]; apply hbi; unfold Closure.var_ref; rw [if_neg hnm, hi]
    obtain ⟨u, w, hu, hw, hr⟩ := hf j x hCj hL
    simp only [Codegen.load] at hl
    cases hl
    simp only [sub_cons, sub_nil] at hsub
    have hlen := Proofs.CompilerScope.length_toInt names (by omega)
    have hpos : 1 ≤ names.length := by cases names; exact absurd rfl hne; simp
    have hl1 : (ML.List.length names - 1).toInt = (names.length - 1 : Nat) := by
      rw [Proofs.CompilerCount.toInt_sub _ _ (by rw [hlen, Proofs.CompilerCount.one_toInt]; omega), hlen,
        Proofs.CompilerCount.one_toInt]; omega
    have hrd1 := read_stack (g := g) (m := m) hctx.rsp (imm8 _ _ hl1 (by omega)) hlo
      (by have := hctx.top; omega)
    rw [hp] at hrd1
    have s1 := step_mov_reg (st := g.st) hsub.1 hrd1
    set m1 := X86.next (setReg m .RAX (BitVec.ofNat 64 p))
    have h16 : imm (16 + 8 * i) = BitVec.ofNat 64 (16 + 8 * j) := by
      apply imm_nat
      rw [Proofs.CompilerCount.add_fits _ _ 16 (8 * j) (by decide)
        (by rw [Proofs.CompilerCount.toInt_mul _ _ (by rw [Proofs.CompilerW1.lit8, hij]; omega),
          Proofs.CompilerW1.lit8, hij]) (by omega)]
      push_cast; ring
    have hR := hctx.hR
    have hrd2 := read_heap (g := g) (m := m1) (r := .RAX) (by simp [m1]) h16 hp0 (by omega)
    have hw' : word m1.mem (p + (16 + 8 * j)) = some w := by
      simp only [m1, next_mem, setReg_mem]; rw [← hw]; congr 1; omega
    rw [hw'] at hrd2
    have s2 := step_mov_reg (st := g.st) (m := m1) (by simpa [m1] using hsub.2.1) hrd2
    refine ⟨u, w, _, hu, hr, .step s1 (.one s2), by simp [m1], by simp, fun r h => by simp [m1, h], by simp [m1]⟩


/-- A frame survives changes of other registers and of memory in the heap at or above `R`. -/
theorem frame_outside {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} {m m' : Machine} (hctx : Frame g Ψ env L C names sp m R)
    (hlo : g.st.lo.toNat ≤ sp) (hrsp : m'.regs .RSP = m.regs .RSP)
    (hm : ∀ a : BitVec 64, a.toNat < R ∨ g.st.hhi.toNat ≤ a.toNat → m'.mem a = m.mem a) :
    Frame g Ψ env L C names sp m' R := by
  have := base_lt g; have := hhi_lt g; have htop := hctx.top; have hR := hctx.hR
  have wst : ∀ i, i < names.length → word m'.mem (sp + 8 * i) = word m.mem (sp + 8 * i) := by
    intro i hi; unfold word; apply hm; rw [toNat_ofNat_lt' (by omega)]; rcases hG.disj with h | h <;> omega
  refine ⟨by rw [hrsp]; exact hctx.rsp, htop, fun y hy => ?_, fun hC => ?_, hR⟩
  · obtain ⟨i, u, w, hi, hu, hw, hr⟩ := hctx.locs y hy
    exact ⟨i, u, w, hi, hu, by rw [wst i (slotN_lt hi)]; exact hw, hr⟩
  · obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps hC
    have hpos : 0 < names.length := by cases names; exact absurd rfl hne; simp
    refine ⟨p, hne, by rw [wst _ (by omega)]; exact hp, hp0, hpR, fun i y hy hyL => ?_⟩
    obtain ⟨u, w, hu, hw, hr⟩ := hf i y hy hyL
    have hi := (List.getElem?_eq_some_iff.1 hy).1
    refine ⟨u, w, hu, ?_, hr⟩
    unfold word at hw ⊢; rw [hm _ (Or.inl (by rw [toNat_ofNat_lt' (by omega)]; omega))]
    exact hw

/-- Storing the captured values `ys` into the block at `P` (whose address the code `addr` puts in
`rcx`, reading the stack word at `a0`), from field `j` on, in a frame whose blocks lie below `R ≤ P`. -/
theorem store_caps_f {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R P a0 : Nat} {w0 : BitVec 64} {addr : List instr} (hlo : g.st.lo.toNat ≤ sp)
    (hn : names.length < 2 ^ 30) (hRP : R ≤ P) (ha0 : g.st.lo.toNat ≤ a0 ∧ a0 < g.st.base.toNat)
    (haddr : ∀ m : Machine, m.regs .RSP = BitVec.ofNat 64 sp → word m.mem a0 = some w0 → Sub g.code m.pc addr →
      ∃ k m', Steps g.st g.code k m m' ∧ m'.pc = m.pc + addr.length ∧ m'.regs .RCX = BitVec.ofNat 64 P ∧
        (∀ r, r ≠ .RCX → m'.regs r = m.regs r) ∧ m'.mem = m.mem) :
    ∀ (ys : List String) (j : Nat) (jj : ML.int) (c : List instr) (m : Machine),
    jj.toInt = j → j + ys.length < 2 ^ 30 → (∀ y ∈ ys, y ∈ L ∨ y ∈ C) →
    (∀ y ∈ ys, ∀ i, Closure.var_ref L C y = .CEnv i → i.toInt < 2 ^ 30) →
    Codegen.store_caps names addr jj (ys.map (Closure.var_ref L C)) = .Ok c →
    Frame g Ψ env L C names sp m R → word m.mem a0 = some w0 → Sub g.code m.pc c →
    P + 16 + 8 * (j + ys.length) ≤ g.st.hhi.toNat →
    ∃ k m', Steps g.st g.code k m m' ∧ m'.pc = m.pc + c.length ∧
      m'.regs .RSP = m.regs .RSP ∧ m'.regs .RSI = m.regs .RSI ∧ m'.regs .R8 = m.regs .R8 ∧
      m'.regs .RDI = m.regs .RDI ∧
      (∀ a : BitVec 64, a.toNat < P + 16 + 8 * j ∨ P + 16 + 8 * (j + ys.length) ≤ a.toNat → m'.mem a = m.mem a) ∧
      ∀ i y, ys[i]? = some y → ∃ u fw, env.lookup y = some u ∧ word m'.mem (P + 16 + 8 * (j + i)) = some fw ∧
        Rel Ψ u fw := by
  intro ys
  induction ys with
  | nil =>
    intro j jj c m _ _ _ _ hs _ _ _ _
    simp only [List.map_nil, Codegen.store_caps, ML.result.Ok.injEq] at hs; subst hs
    exact ⟨0, m, .refl m, by simp, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun i y h => by simp at h⟩
  | cons y ys ih =>
    intro j jj c m hj hlen hmem hbi hs hctx hw0 hsub hR
    simp only [List.map_cons, Codegen.store_caps] at hs
    cases hl : Codegen.load names (Closure.var_ref L C y) with
    | Error _ => rw [hl] at hs; cases hs
    | Ok cv =>
    cases hr : Codegen.store_caps names addr (jj + 1) (ys.map (Closure.var_ref L C)) with
    | Error _ => rw [hl, hr] at hs; cases hs
    | Ok cr =>
    rw [hl, hr] at hs; simp only [ML.result.Ok.injEq] at hs; subst hs
    have := hhi_lt g; have hR0 := hctx.hR
    simp only [List.length_cons] at hlen hR
    rw [sub_append] at hsub
    obtain ⟨hsv, hsr⟩ := hsub
    rw [sub_append] at hsr
    obtain ⟨hsa, hsr⟩ := hsr
    simp only [sub_append, sub_cons, sub_nil, List.length_cons, List.length_nil] at hsr
    obtain ⟨⟨cst, -⟩, hsr'⟩ := hsr
    obtain ⟨u, w, m1, hu, hrel, hs1, hpc1, hrax1, hregs1, hmem1⟩ :=
      load_run_f hctx hlo hn (hmem y (by simp)) (hbi y (by simp)) hl hsv
    obtain ⟨k2, m2, hs2, hpc2, hrcx2, hregs2, hmem2⟩ := haddr m1 (by rw [hregs1 _ (by decide)]; exact hctx.rsp)
      (by rw [hmem1]; exact hw0) (sub_at hsa (by rw [hpc1]))
    have hoff : imm ((16 : ML.int) + 8 * jj) = BitVec.ofNat 64 (16 + 8 * j) :=
      imm_nat _ _ (by rw [off_toInt hj (by omega)]; push_cast; ring)
    have s3 := step_store (g := g) (m := m2) (r := .RCX) (s := .RAX) (P := P) (o := 16 + 8 * j)
      (by rw [hpc2, hpc1]; exact get_at cst (by omega)) hrcx2 hoff (by omega) (by omega)
    set m3 := X86.next { m2 with mem := upd m2.mem (P + (16 + 8 * j)) (m2.regs .RAX) } with hm3
    have hr3 : ∀ r, r ≠ .RAX → r ≠ .RCX → m3.regs r = m.regs r := by
      intro r h1 h2; simp only [m3, next_regs]; rw [hregs2 r h2, hregs1 r h1]
    have hm3 : ∀ a : BitVec 64, a.toNat ≠ P + (16 + 8 * j) → m3.mem a = m.mem a := by
      intro a h; simp only [m3, next_mem]; rw [upd_other (by omega) h, hmem2, hmem1]
    have ctx3 := frame_outside hG hctx hlo (hr3 _ (by decide) (by decide)) (fun a ha => hm3 a (by omega))
    have hw3 : word m3.mem a0 = some w0 := by
      have := base_lt g
      unfold word at hw0 ⊢
      rw [hm3 _ (by rw [toNat_ofNat_lt' (by omega)]; rcases hG.disj with h | h <;> omega)]; exact hw0
    obtain ⟨k', m', hs', hpc', hrsp', hrsi', hr8', hrdi', hmem', hf'⟩ :=
      ih (j + 1) (jj + 1) cr m3 (succ_toInt hj (by omega)) (by omega)
        (fun y' hy' => hmem y' (List.mem_cons_of_mem _ hy')) (fun y' hy' => hbi y' (List.mem_cons_of_mem _ hy'))
        hr ctx3 hw3 (sub_at hsr' (by simp [m3, hpc2, hpc1] <;> omega)) (by omega)
    refine ⟨_, m', hs1.trans (hs2.trans (.step s3 hs')), ?_, by rw [hrsp', hr3 _ (by decide) (by decide)],
      by rw [hrsi', hr3 _ (by decide) (by decide)], by rw [hr8', hr3 _ (by decide) (by decide)],
      by rw [hrdi', hr3 _ (by decide) (by decide)], fun a ha => ?_, fun i y' hy' => ?_⟩
    · rw [hpc']; simp [m3, hpc2, hpc1] <;> omega
    · simp only [List.length_cons] at ha
      rw [hmem' a (by omega), hm3 a (by omega)]
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hy'; subst hy'
        refine ⟨u, w, hu, ?_, hrel⟩
        have e : word m'.mem (P + 16 + 8 * (j + 0)) = word m3.mem (P + (16 + 8 * j)) := by
          unfold word; rw [show P + 16 + 8 * (j + 0) = P + (16 + 8 * j) by omega]
          apply hmem'; rw [toNat_ofNat_lt' (by omega)]; omega
        rw [e]; simp only [m3, next_mem, word_upd_same]
        rw [hregs2 _ (by decide), hrax1]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hy'
        obtain ⟨u', fw, hu', hw', hr'⟩ := hf' i y' hy'
        exact ⟨u', fw, hu', by rw [show j + (i + 1) = j + 1 + i by omega]; exact hw', hr'⟩

end Proofs.CompilerSimJ
