import Proofs.CompilerSim
/-!
# Proofs: compiler — C1: reading variables, constants (milestone 2)
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim

namespace Proofs.CompilerSimA

/-- The goal for one expression at budget `n` (the simulation statement after the typing). -/
def Goal (g : G) (n : Nat) (Γ : List (String × ty)) (e : expr) : Prop :=
  ∀ env, EnvType env Γ → ∀ (L C : List String) (cs : List Closure.code),
    (cc L C cs e).2 <+: g.codes → (∀ y ∈ Closure.fv e, y ∈ L ∨ y ∈ C) →
    Proofs.CompilerBound.Bnd g.N (cc L C cs e).1 →
    ∀ names next out n' Ψ (m : Machine) sp R d A, Codegen.gen names next (cc L C cs e).1 = .Ok (out, n') →
    Ctx g Ψ env L C names sp m R → Sub g.code m.pc out → m.pc + out.length < g.code.length →
    g.st.lo.toNat + 8 * Proofs.CompilerBound.dep (cc L C cs e).1 ≤ sp →
    names.length + Proofs.CompilerBound.dep (cc L C cs e).1 ≤ g.N + 2 →
    g.st.base.toNat - (sp + 8 * names.length) ≤ (8 * g.N + 24) * d →
    R - g.st.hlo.toNat ≤ (8 * g.N + 16) * A →
    Out g Ψ m m.pc out sp R d A n (exec n env e)

/-! ## Reading memory -/

theorem base_lt (g : G) : g.st.base.toNat < 2 ^ 64 := BitVec.isLt _

theorem ofNat_add_ofNat (a b : Nat) : BitVec.ofNat 64 a + BitVec.ofNat 64 b = BitVec.ofNat 64 (a + b) :=
  BitVec.ofNat_add_ofNat a b

theorem imm8 (i : ML.int) (j : Nat) (hi : i.toInt = j) (hj : j < 2 ^ 40) : imm (8 * i) = BitVec.ofNat 64 (8 * j) := by
  apply imm_nat
  rw [Proofs.CompilerCount.toInt_mul _ _ (by rw [Proofs.CompilerW1.lit8, hi]; omega), Proofs.CompilerW1.lit8, hi]
  push_cast; ring

/-- A stack word inside the frame is read. -/
theorem read_stack {g : G} {m : Machine} {sp a : Nat} {off : ML.int} (hrsp : m.regs .RSP = BitVec.ofNat 64 sp)
    (hoff : imm off = BitVec.ofNat 64 a) (hlo : g.st.lo.toNat ≤ sp) (hb : sp + a + 8 ≤ g.st.base.toNat) :
    read g.st m (.Mem .RSP off) = word m.mem (sp + a) := by
  have := base_lt g
  have hv : valid g.st m (BitVec.ofNat 64 (sp + a)) = true := by
    simp only [valid, hrsp, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    left
    simp only [BitVec.le_def, BitVec.lt_def, toNat_ofNat_lt' (show sp + a < 2 ^ 64 by omega),
      toNat_ofNat_lt' (show sp < 2 ^ 64 by omega)]
    omega
  rw [read_mem (by rw [hrsp, hoff, ofNat_add_ofNat]; exact hv), hrsp, hoff, ofNat_add_ofNat]; rfl

/-- A heap word inside the heap is read. -/
theorem read_heap {g : G} {m : Machine} {r : reg} {p a : Nat} {off : ML.int} (hr : m.regs r = BitVec.ofNat 64 p)
    (hoff : imm off = BitVec.ofNat 64 a) (hlo : g.st.hlo.toNat ≤ p) (hb : p + a + 8 ≤ g.st.hhi.toNat) :
    read g.st m (.Mem r off) = word m.mem (p + a) := by
  have := hhi_lt g
  have hv : valid g.st m (BitVec.ofNat 64 (p + a)) = true := by
    simp only [valid, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq]
    right
    simp only [BitVec.le_def, toNat_ofNat_lt' (show p + a < 2 ^ 64 by omega)]
    omega
  rw [read_mem (by rw [hr, hoff, ofNat_add_ofNat]; exact hv), hr, hoff, ofNat_add_ofNat]; rfl

/-! ## Variables -/

theorem index_of_get {x : String} : ∀ {xs : List String} {i : ML.int}, xs.length < 2 ^ 61 →
    Closure.index_of x xs = some i → ∃ j : Nat, i.toInt = j ∧ xs[j]? = some x
  | [], _, _, h => by simp [Closure.index_of] at h
  | y :: rest, i, hl, h => by
    unfold Closure.index_of at h
    split_ifs at h with e
    · cases h; exact ⟨0, by decide, by simp [beq_iff_eq.1 e]⟩
    · cases hr : Closure.index_of x rest with
      | none => rw [hr] at h; cases h
      | some k =>
        rw [hr] at h; cases h
        obtain ⟨j, hj, hg⟩ := index_of_get (by simp at hl; omega) hr
        have := (List.getElem?_eq_some_iff.1 hg).1
        refine ⟨j + 1, ?_, by simpa using hg⟩
        rw [ML.int.toInt_add_one _ (by simp at hl; omega), hj]; push_cast; rfl

/-- The code loading a variable puts a word for its value in `rax`, changing nothing else. -/
theorem load_run {g : G} {Ψ : Heap} {env : List (String × Val)} {L C : List String} {names : List (Option String)}
    {sp R : Nat} {m : Machine} {x : String} {c : List instr} (hctx : Ctx g Ψ env L C names sp m R)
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

/-! ## Constants and variables -/

theorem exec_nat {n : Nat} {env : List (String × Val)} {k : ML.int} (hn : 0 ≤ k.toInt) :
    exec n env (.Nat k) = ⟨.val (.nat k.toInt.toNat), 0, 0⟩ := by simp [exec, hn, Res.done]

theorem goal_nat {g : G} {n : Nat} {Γ : List (String × ty)} {k : ML.int} (hn : 0 ≤ k.toInt) : Goal g n Γ (.Nat k) := by
  intro env _ L C cs _ _ _ names next out n' Ψ m sp R d A hg hctx hsub _ _ _ _ hA
  simp only [cc, Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  rw [exec_nat hn]
  exact out_of_res (nat_res (k := k.toInt.toNat) (by omega) rfl hsub) (by simp) (by simp) hctx.heap hctx.rsi
    hctx.hR.2 hA

theorem goal_bool {g : G} {n : Nat} {Γ : List (String × ty)} {b : Bool} : Goal g n Γ (.Bool b) := by
  intro env _ L C cs _ _ _ names next out n' Ψ m sp R d A hg hctx hsub _ _ _ _ hA
  simp only [cc, Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have he : exec n env (.Bool b) = ⟨.val (.bool b), 0, 0⟩ := by simp [exec, Res.done]
  rw [he]
  exact out_of_res (res_mov rfl hsub (by rw [read_imm]; cases b <;> decide) (by simp [Bnd])) (by simp) (by simp)
    hctx.heap hctx.rsi hctx.hR.2 hA

theorem goal_unit {g : G} {n : Nat} {Γ : List (String × ty)} : Goal g n Γ .Unit := by
  intro env _ L C cs _ _ _ names next out n' Ψ m sp R d A hg hctx hsub _ _ _ _ hA
  simp only [cc, Codegen.gen, ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  have he : exec n env .Unit = ⟨.val .unit, 0, 0⟩ := by simp [exec, Res.done]
  rw [he]
  exact out_of_res (res_mov rfl hsub (by rw [read_imm]; decide) (by simp [Bnd])) (by simp) (by simp)
    hctx.heap hctx.rsi hctx.hR.2 hA

theorem goal_var {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {x : String} : Goal g n Γ (.Var x) := by
  intro env _ L C cs _ hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub _ hroom hnl _ hA
  simp only [cc] at hg hbnd hroom hnl
  have hx : x ∈ L ∨ x ∈ C := hfv x (by simp [Closure.fv])
  -- the load
  have hgen : Codegen.gen names next (Closure.var_ref L C x) = (match Codegen.load names (Closure.var_ref L C x) with
      | .Error e => .Error e
      | .Ok c => .Ok (c, next)) := by
    unfold Closure.var_ref; split
    · rfl
    · split <;> rfl
  rw [hgen] at hg
  obtain ⟨c, hl, rfl⟩ : ∃ c, Codegen.load names (Closure.var_ref L C x) = .Ok c ∧ out = c := by
    cases hl : Codegen.load names (Closure.var_ref L C x) with
    | Error _ => rw [hl] at hg; cases hg
    | Ok c => rw [hl] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; exact ⟨c, rfl, hg.1.symm⟩
  have hlo : g.st.lo.toNat ≤ sp := by omega
  have hsm := hG.small
  have hn30 : names.length < 2 ^ 30 := by omega
  obtain ⟨u, w, m', hu, hr, hs, hpc, hrax, hregs, hmem⟩ := load_run hctx hlo hn30 hx
    (fun i hi => by rw [hi] at hbnd; simp only [Proofs.CompilerBound.Bnd] at hbnd; omega) hl hsub
  have he : exec n env (.Var x) = ⟨.val u, 0, 0⟩ := by simp [exec, hu, Res.done]
  rw [he]
  refine out_of_post (v := u) rfl ⟨hs, hpc, by rw [hrax]; exact hr, grows_refl Ψ, by rw [hmem]; exact hctx.heap,
    le_refl _, hctx.hR.2, by simpa using hA, by rw [hregs _ (by decide)]; exact hctx.rsi,
    hregs _ (by decide), hregs _ (by decide), hregs _ (by decide), fun a _ _ => by rw [hmem],
    fun a _ _ => by rw [hmem]⟩

end Proofs.CompilerSimA
