import Proofs.CompilerSimJ
/-!
# Proofs: compiler — C1: `letrec` (milestone 2)

A letrec allocates one block per definition (header and code address written, address pushed),
then fills each block's captured values, then runs its body and pops the blocks' addresses. The
ghost heap registers every block before the fill (`place`), so the blocks may capture each other.
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure Proofs.CompilerSim Proofs.CompilerSimA Proofs.CompilerSimB Proofs.CompilerSimC Proofs.CompilerSimD
open Proofs.CompilerSimF Proofs.CompilerSimG Proofs.CompilerSimH Proofs.CompilerSimI Proofs.CompilerSimJ

namespace Proofs.CompilerSimK

/-- A letrec definition after closure conversion, with the names it captures. -/
abbrev DefY := String × ML.int × List String

def cv (L C : List String) (d : DefY) : String × ML.int × List cexpr := (d.1, d.2.1, d.2.2.map (Closure.var_ref L C))

/-! ## Blocks of a letrec -/

/-- The bytes of a letrec's blocks. -/
def bsz : List DefY → Nat
  | [] => 0
  | d :: rest => 8 * (2 + d.2.2.length) + bsz rest

theorem bsz_take_succ : ∀ (Y : List DefY) (j : Nat) (d : DefY), Y[j]? = some d →
    bsz (Y.take (j + 1)) = bsz (Y.take j) + 8 * (2 + d.2.2.length)
  | [], _, _, h => by simp at h
  | e :: rest, 0, d, h => by simp at h; subst h; simp [bsz]
  | e :: rest, j + 1, d, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, bsz]; rw [bsz_take_succ rest j d h]; omega

theorem bsz_take_le : ∀ (Y : List DefY) (j : Nat), bsz (Y.take j) ≤ bsz Y
  | [], _ => by simp [bsz]
  | e :: rest, 0 => by simp [bsz]
  | e :: rest, j + 1 => by simp only [List.take_succ_cons, bsz]; have := bsz_take_le rest j; omega

theorem bsz_take_succ_le {Y : List DefY} {j : Nat} {d : DefY} (h : Y[j]? = some d) :
    bsz (Y.take j) + 8 * (2 + d.2.2.length) ≤ bsz Y := by
  rw [← bsz_take_succ Y j d h]; exact bsz_take_le Y _

theorem bsz_le {N : Nat} : ∀ (Y : List DefY), (∀ d ∈ Y, d.2.2.length < N) → bsz Y ≤ (8 * N + 16) * Y.length
  | [], _ => by simp [bsz]
  | d :: rest, h => by
    have h1 := h d (by simp); have h2 := bsz_le rest (fun e he => h e (by simp [he]))
    simp only [bsz, List.length_cons]
    have e : (8 * N + 16) * (rest.length + 1) = (8 * N + 16) * rest.length + (8 * N + 16) := by ring
    omega

/-- The ghost heap with a letrec's blocks registered (at `R`, then one after the other). -/
def place (Ψ : Heap) (v : String → Val) : List DefY → Nat → Heap
  | [], _ => Ψ
  | d :: rest, R => fun p => if p = R then some (v d.1) else place Ψ v rest (R + 8 * (2 + d.2.2.length)) p

theorem place_old (Ψ : Heap) (v : String → Val) : ∀ (Y : List DefY) (R p : Nat), p < R → place Ψ v Y R p = Ψ p
  | [], _, _, _ => rfl
  | d :: rest, R, p, h => by
    simp only [place]
    rw [if_neg (by omega)]; exact place_old Ψ v rest _ p (by omega)

theorem place_at (Ψ : Heap) (v : String → Val) : ∀ (Y : List DefY) (R j : Nat) (d : DefY), Y[j]? = some d →
    place Ψ v Y R (R + bsz (Y.take j)) = some (v d.1)
  | [], _, _, _, h => by simp at h
  | e :: rest, R, 0, d, h => by
    simp at h; subst h
    simp [place, bsz]
  | e :: rest, R, j + 1, d, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.take_succ_cons, bsz, place]
    rw [if_neg (by omega), ← Nat.add_assoc]
    exact place_at Ψ v rest _ j d h

theorem place_cases (Ψ : Heap) (v : String → Val) : ∀ (Y : List DefY) (R p : Nat) (u : Val),
    place Ψ v Y R p = some u → Ψ p = some u ∨ ∃ j d, Y[j]? = some d ∧ p = R + bsz (Y.take j) ∧ u = v d.1
  | [], _, _, _, h => Or.inl h
  | d :: rest, R, p, u, h => by
    simp only [place] at h
    split_ifs at h with hp
    · right; exact ⟨0, d, by simp, by simp [bsz, hp], by simpa using h.symm⟩
    · rcases place_cases Ψ v rest _ p u h with h' | ⟨j, e, hj, hpj, hu⟩
      · exact Or.inl h'
      · right; refine ⟨j + 1, e, by simpa using hj, ?_, hu⟩
        simp only [List.take_succ_cons, bsz]; omega

/-! ## Names of a letrec -/

theorem bind_names_eq : ∀ (ds : List (String × ML.int × List cexpr)) (names : List (Option String)),
    Codegen.bind_names ds names = (ds.map (fun d => some d.1)).reverse ++ names
  | [], names => by simp [Codegen.bind_names]
  | (f, k, c) :: rest, names => by
    simp only [Codegen.bind_names]; rw [bind_names_eq rest]; simp

theorem bind_len (L C : List String) (Y : List DefY) (ns : List (Option String)) :
    (Codegen.bind_names (Y.map (cv L C)) ns).length = Y.length + ns.length := by
  rw [bind_names_eq]; simp

theorem slotN_bind_notin (L C : List String) (y : String) : ∀ (Y : List DefY) (ns : List (Option String)),
    y ∉ Y.map (·.1) → slotN y (Codegen.bind_names (Y.map (cv L C)) ns) = (slotN y ns).map (· + Y.length)
  | [], ns, _ => by simp [Codegen.bind_names]
  | d :: rest, ns, h => by
    simp only [List.map_cons, List.mem_cons, not_or] at h
    have e : cv L C d = (d.1, d.2.1, d.2.2.map (Closure.var_ref L C)) := rfl
    rw [List.map_cons, e]; simp only [Codegen.bind_names]
    rw [slotN_bind_notin L C y rest _ h.2, slotN_some, if_neg (Ne.symm h.1)]
    cases slotN y ns <;> simp <;> omega

theorem slotN_bind_in (L C : List String) : ∀ (Y : List DefY) (ns : List (Option String)) (j : Nat) (d : DefY),
    (Y.map (·.1)).Nodup → Y[j]? = some d →
    slotN d.1 (Codegen.bind_names (Y.map (cv L C)) ns) = some (Y.length - 1 - j)
  | [], _, _, _, _, h => by simp at h
  | e :: rest, ns, 0, d, hnd, h => by
    simp at h; subst h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have e' : cv L C e = (e.1, e.2.1, e.2.2.map (Closure.var_ref L C)) := rfl
    rw [List.map_cons, e']; simp only [Codegen.bind_names]
    rw [slotN_bind_notin L C _ rest _ hnd.1, slotN_some, if_pos rfl]
    simp
  | e :: rest, ns, j + 1, d, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    have hj := (List.getElem?_eq_some_iff.1 h).1
    simp only [List.map_cons, List.nodup_cons] at hnd
    have e' : cv L C e = (e.1, e.2.1, e.2.2.map (Closure.var_ref L C)) := rfl
    rw [List.map_cons, e']; simp only [Codegen.bind_names]
    rw [slotN_bind_in L C rest _ j d hnd.2 h]
    simp only [List.length_cons, Option.some.injEq]; omega

theorem lookup_recEnv_in (env : List (String × Val)) (defs : List (String × ty × expr)) (y : String)
    (h : y ∈ defs.map (·.1)) : (recEnv env defs).lookup y = some (.recClo env defs y) := by
  unfold recEnv
  suffices ∀ ds : List (String × ty × expr), y ∈ ds.map (·.1) →
      (ds.map (fun d => (d.1, Val.recClo env defs d.1)) ++ env).lookup y = some (.recClo env defs y) from this defs h
  intro ds hd
  induction ds with
  | nil => simp at hd
  | cons e rest ih =>
    by_cases hey : y = e.1
    · subst hey; simp [List.lookup]
    · have : y ∈ rest.map (·.1) := by
        simp only [List.map_cons, List.mem_cons] at hd
        rcases hd with h | h
        · exact absurd h hey
        · exact h
      simp only [List.map_cons, List.cons_append, List.lookup, show (y == e.1) = false from by simpa using hey]
      exact ih this

theorem lookup_recEnv_notin (env : List (String × Val)) (defs : List (String × ty × expr)) (y : String)
    (h : y ∉ defs.map (·.1)) : (recEnv env defs).lookup y = env.lookup y := by
  unfold recEnv
  suffices ∀ ds : List (String × ty × expr), y ∉ ds.map (·.1) →
      (ds.map (fun d => (d.1, Val.recClo env defs d.1)) ++ env).lookup y = env.lookup y from this defs h
  intro ds hd
  induction ds with
  | nil => simp
  | cons e rest ih =>
    simp only [List.map_cons, List.mem_cons, not_or] at hd
    simp only [List.map_cons, List.cons_append, List.lookup, show (y == e.1) = false from by simpa using hd.1]
    exact ih hd.2

theorem lookupDef_at : ∀ (defs : List (String × ty × expr)) (j : Nat) (f : String) (t : ty) (e : expr),
    (defs.map (·.1)).Nodup → defs[j]? = some (f, t, e) → lookupDef f defs = some e
  | [], _, _, _, _, _, h => by simp at h
  | d :: rest, 0, f, t, e, _, h => by simp at h; subst h; simp [lookupDef]
  | d :: rest, j + 1, f, t, e, hnd, h => by
    simp only [List.getElem?_cons_succ] at h
    simp only [List.map_cons, List.nodup_cons] at hnd
    have hf : f ∈ rest.map (·.1) := List.mem_map.2 ⟨_, List.mem_iff_getElem?.2 ⟨j, h⟩, rfl⟩
    have hne : d.1 ≠ f := fun he => hnd.1 (by rw [he]; exact hf)
    have := lookupDef_at rest j f t e hnd.2 h
    unfold lookupDef at this ⊢
    simp only [List.find?_cons, show (d.1 == f) = false from by simpa using hne]
    exact this

/-! ## Closure conversion of the definitions -/

theorem cc_defs_Y (L2 C : List String) : ∀ (defs : List (String × ty × expr)) (codes : List Closure.code),
    (∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body) →
    ∃ Y : List DefY, (cc_defs L2 C codes defs).1 = Y.map (cv L2 C) ∧ Y.length = defs.length ∧
      ∀ (j : Nat) (f : String) (t : ty) (e : expr), defs[j]? = some (f, t, e) → ∃ x a body cs0, e = expr.Fun x a body ∧
        Y[j]? = some (f, ML.List.length (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).2,
          Closure.remove x (Closure.fv body)) ∧
        (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).2 ++
          [(x, (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).1)] <+: (cc_defs L2 C codes defs).2
  | [], codes, _ => ⟨[], rfl, rfl, fun j f t e h => by simp at h⟩
  | (f, t, e) :: rest, codes, hfun => by
    obtain ⟨x, a, body, he⟩ := hfun (f, t, e) (by simp)
    simp only at he; subst he
    obtain ⟨Y', h1, h2, h3⟩ := cc_defs_Y L2 C rest
      ((cc [x] (Closure.remove x (Closure.fv body)) codes body).2 ++
        [(x, (cc [x] (Closure.remove x (Closure.fv body)) codes body).1)])
      (fun d hd => hfun d (by simp [hd]))
    obtain ⟨nr, hnr, -⟩ := Proofs.CompilerLabels.cc_defs_size L2 C
      ((cc [x] (Closure.remove x (Closure.fv body)) codes body).2 ++
        [(x, (cc [x] (Closure.remove x (Closure.fv body)) codes body).1)]) rest
    refine ⟨(f, ML.List.length (cc [x] (Closure.remove x (Closure.fv body)) codes body).2,
      Closure.remove x (Closure.fv body)) :: Y', ?_, by simp [h2], fun j f' t' e' hj => ?_⟩
    · simp only [cc_defs]; rw [h1]; rfl
    · cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq, Prod.mk.injEq] at hj
        obtain ⟨rfl, rfl, rfl⟩ := hj
        refine ⟨x, a, body, codes, rfl, rfl, ?_⟩
        simp only [cc_defs]; rw [hnr]; exact List.prefix_append _ _
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        obtain ⟨x', a', body', cs0, he', hY', hp'⟩ := h3 j f' t' e' hj
        refine ⟨x', a', body', cs0, he', by simpa using hY', ?_⟩
        simp only [cc_defs]; exact hp'

theorem lab_eq {α} (c : List α) :
    Codegen.first_label + ML.List.length c = ML.int.ofInt (3 + (c.length : Int)) := by
  apply ML.int.ext'
  simp only [Codegen.first_label, ML.List.length, ML.int.bv_add]
  show BitVec.ofInt 63 ((3 : Nat) : Int) + BitVec.ofInt 63 _ = BitVec.ofInt 63 _
  rw [← BitVec.ofInt_add]; push_cast; rfl

theorem imm_words {L C : List String} (ys : List String) (h : ys.length < 2 ^ 27) :
    imm (8 * (2 + ML.List.length (ys.map (Closure.var_ref L C)))) = BitVec.ofNat 64 (8 * (2 + ys.length)) := by
  have hnn : (ML.List.length (ys.map (Closure.var_ref L C))).toInt = ys.length := by
    rw [Proofs.CompilerScope.length_toInt _ (by simp; omega), List.length_map]
  exact imm8 _ _ (by rw [Proofs.CompilerCount.toInt_add _ _ (by rw [Proofs.CompilerCount.toInt_lit 2 (by norm_num), hnn]; omega),
      Proofs.CompilerCount.toInt_lit 2 (by norm_num), hnn]; push_cast; ring) (by omega)

/-! ## Allocating the blocks -/

theorem alloc_run {g : G} (hG : Glob g) (L C : List String) :
    ∀ (Y : List DefY) (m : Machine) (sp R : Nat),
    Sub g.code m.pc (Codegen.alloc (Y.map (cv L C))) →
    m.regs .RSP = BitVec.ofNat 64 sp → m.regs .RSI = BitVec.ofNat 64 R → m.regs .R8 = g.st.hhi →
    g.st.hlo.toNat ≤ R → R ≤ g.st.hhi.toNat → g.st.lo.toNat + 8 * Y.length ≤ sp → sp ≤ g.st.base.toNat →
    (∀ d ∈ Y, d.2.2.length < 2 ^ 27 ∧ ∃ Q, labelPos g.code (Codegen.first_label + d.2.1) = some Q) →
    (g.st.hhi.toNat < R + bsz Y ∧ ∃ k, Ends g.st g.code m k (.failed 4)) ∨
    (R + bsz Y ≤ g.st.hhi.toNat ∧ ∃ k m', Steps g.st g.code k m m' ∧
      m'.pc = m.pc + (Codegen.alloc (Y.map (cv L C))).length ∧
      m'.regs .RSP = BitVec.ofNat 64 (sp - 8 * Y.length) ∧ m'.regs .RSI = BitVec.ofNat 64 (R + bsz Y) ∧
      (∀ r, r ≠ .RCX → r ≠ .RSP → r ≠ .RSI → m'.regs r = m.regs r) ∧
      (∀ a : BitVec 64, (a.toNat < R ∨ R + bsz Y ≤ a.toNat) → (a.toNat < sp - 8 * Y.length ∨ sp ≤ a.toNat) →
        m'.mem a = m.mem a) ∧
      (∀ j d, Y[j]? = some d → word m'.mem (sp - 8 * (j + 1)) = some (BitVec.ofNat 64 (R + bsz (Y.take j)))) ∧
      (∀ j d Q, Y[j]? = some d → labelPos g.code (Codegen.first_label + d.2.1) = some Q →
        word m'.mem (R + bsz (Y.take j) + 8) = some (g.st.addr Q)))
  | [], m, sp, R, _, hrsp, hrsi, _, _, hR2, _, _, _ => by
    right
    refine ⟨by simp only [bsz]; omega, 0, m, .refl m, by simp [Codegen.alloc], by simpa using hrsp,
      by simpa [bsz] using hrsi, fun _ _ _ _ => rfl, fun _ _ _ => rfl, fun j d h => by simp at h,
      fun j d Q h => by simp at h⟩
  | (f, kk, ys) :: rest, m, sp, R, hsub, hrsp, hrsi, hr8, hR1, hR2, hlo, hb, hds => by
    have := base_lt g; have := hhi_lt g
    simp only [List.length_cons] at hlo
    obtain ⟨hys0, Q0, hQ0⟩ := hds (f, kk, ys) (by simp)
    have hys : ys.length < 2 ^ 27 := hys0
    have hbs : bsz ((f, kk, ys) :: rest) = 8 * (2 + ys.length) + bsz rest := rfl
    have e : cv L C (f, kk, ys) = (f, kk, ys.map (Closure.var_ref L C)) := rfl
    have hl5 : (Codegen.heap_check (2 + ML.List.length (ys.map (Closure.var_ref L C)))).length = 5 := by
      simp [Codegen.heap_check]
    have hl4 : (Codegen.block_head kk (ML.List.length (ys.map (Closure.var_ref L C)))).length = 4 := by
      simp [Codegen.block_head]
    have halen : (Codegen.alloc (List.map (cv L C) ((f, kk, ys) :: rest))).length =
        (Codegen.alloc (List.map (cv L C) rest)).length + 11 := by
      rw [List.map_cons, e]
      simp only [Codegen.alloc, List.length_append, hl5, hl4, List.length_cons, List.length_nil]; omega
    rw [List.map_cons, e] at hsub
    simp only [Codegen.alloc] at hsub
    rw [sub_append] at hsub; obtain ⟨hshc, hsr⟩ := hsub
    rw [sub_append] at hsr; obtain ⟨hsbh, hsr⟩ := hsr
    rw [sub_append] at hsr; obtain ⟨hspa, hsrest⟩ := hsr
    simp only [sub_cons, sub_nil] at hspa; obtain ⟨cpush, cadd, -⟩ := hspa
    simp only [List.length_cons, List.length_nil] at hsrest
    rw [hl5] at hsbh cpush cadd hsrest
    rw [hl4] at cpush cadd hsrest
    rcases heap_check_run hG (imm_words (L := L) (C := C) ys hys) (by omega) hshc hrsi hr8 hR2 with
      ⟨hgt, k, he⟩ | ⟨hle, m1, hs1, hpc1, hregs1, hmem1⟩
    · left; exact ⟨by rw [hbs]; omega, k, he⟩
    have hrsi1 : m1.regs .RSI = BitVec.ofNat 64 R := by rw [hregs1 _ (by decide)]; exact hrsi
    obtain ⟨m2, hs2, hpc2, hregs2, hw2, hmem2⟩ := block_head_run (g := g) (m := m1) (R := R)
      (sub_at hsbh (by rw [hpc1])) hrsi1 hR1 (by omega) hQ0
    have hrsp2 : m2.regs .RSP = BitVec.ofNat 64 sp := by
      rw [hregs2 _ (by decide), hregs1 _ (by decide)]; exact hrsp
    have c3 : g.code[m2.pc]? = some (.Push .RSI) := by rw [hpc2, hpc1]; exact cpush
    have s3 := step_pushM (g := g) c3 hrsp2 (by omega) hb
    set m3 := pushM m2 sp (m2.regs .RSI) with hm3
    have c4 : g.code[m3.pc]? = some (.Add (.Reg .RSI) (.Imm (8 * (2 + ML.List.length (ys.map (Closure.var_ref L C)))))) := by
      simp only [m3, pushM_pc]; rw [hpc2, hpc1]; exact cadd
    have s4 := step_add (st := g.st) (m := m3) c4 (read_imm _)
    set m4 := X86.next (setReg { m3 with flags := addFlags (m3.regs .RSI) (imm (8 * (2 + ML.List.length (ys.map (Closure.var_ref L C))))) } .RSI (m3.regs .RSI + imm (8 * (2 + ML.List.length (ys.map (Closure.var_ref L C)))))) with hm4
    have hrsi3 : m3.regs .RSI = BitVec.ofNat 64 R := by
      rw [pushM_regs _ _ _ _ (by decide), hregs2 _ (by decide)]; exact hrsi1
    have hrsi4 : m4.regs .RSI = BitVec.ofNat 64 (R + 8 * (2 + ys.length)) := by
      simp only [m4, next_regs, setReg_same]; rw [hrsi3, imm_words (L := L) (C := C) ys hys, ofNat_add_ofNat]
    have hrsp4 : m4.regs .RSP = BitVec.ofNat 64 (sp - 8) := by
      simp only [m4, next_regs, setReg_other _ _ _ _ (show reg.RSP ≠ reg.RSI by decide)]
      exact pushM_rsp _ _ _
    have hregs4 : ∀ r, r ≠ .RCX → r ≠ .RSP → r ≠ .RSI → m4.regs r = m.regs r := by
      intro r h1 h2 h3
      simp only [m4, next_regs, setReg_other _ _ _ _ h3]
      show m3.regs r = _
      rw [pushM_regs _ _ _ _ h2, hregs2 r h1, hregs1 r h1]
    have hpc4 : m4.pc = m.pc + 5 + 4 + 2 := by
      simp only [m4, m3, next_pc, setReg_pc, pushM_pc, hpc2, hpc1] <;> omega
    rcases alloc_run hG L C rest m4 (sp - 8) (R + 8 * (2 + ys.length)) (sub_at hsrest (by rw [hpc4])) hrsp4 hrsi4
      (by rw [hregs4 _ (by decide) (by decide) (by decide)]; exact hr8) (by omega) hle (by omega) (by omega)
      (fun e he => hds e (by simp [he])) with ⟨hgt, k, he⟩ | ⟨hle', k5, m5, hs5, hpc5, hrsp5, hrsi5, hregs5, hmem5, hst5, hhd5⟩
    · left; exact ⟨by rw [hbs]; omega, _, Ends.steps (hs1.trans (hs2.trans (.step s3 (.one s4)))) he⟩
    right
    refine ⟨by rw [hbs]; omega, _, m5, hs1.trans (hs2.trans (.step s3 (.step s4 hs5))), ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hpc5, hpc4, halen]; omega
    · rw [hrsp5]; congr 1; simp only [List.length_cons]; omega
    · rw [hrsi5, hbs, Nat.add_assoc]
    · intro r h1 h2 h3; rw [hregs5 r h1 h2 h3, hregs4 r h1 h2 h3]
    · intro a ha hb'
      simp only [List.length_cons] at hb'
      rw [hbs] at ha
      rw [hmem5 a (by omega) (by omega)]
      show m3.mem a = m.mem a
      simp only [m3, pushM, next_mem]
      rw [if_neg (ne_ofNat (by omega) (by omega)), hmem2 a (by omega) (by omega), hmem1]
    · intro j dd hj
      cases j with
      | zero =>
        have h3 : word m3.mem (sp - 8) = some (BitVec.ofNat 64 R) := by
          rw [hm3, pushM_word _ _ _ _ (by omega) (by omega), if_pos rfl, hregs2 _ (by decide), hrsi1]
        have h5 : word m5.mem (sp - 8) = word m3.mem (sp - 8) := by
          unfold word
          exact hmem5 _ (by rw [toNat_ofNat_lt' (by omega)]; rcases hG.disj with h | h <;> omega)
            (by rw [toNat_ofNat_lt' (by omega)]; omega)
        rw [show sp - 8 * (0 + 1) = sp - 8 by omega, h5, h3]; simp [bsz]
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        rw [show sp - 8 * (j + 1 + 1) = sp - 8 - 8 * (j + 1) by omega, hst5 j dd hj]
        congr 2; simp only [List.take_succ_cons, bsz]; omega
    · intro j dd Q hj hQ
      cases j with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hj; subst hj
        obtain rfl : Q = Q0 := Option.some.inj (hQ.symm.trans hQ0)
        have h5 : word m5.mem (R + 8) = word m3.mem (R + 8) := by
          unfold word
          exact hmem5 _ (by rw [toNat_ofNat_lt' (by omega)]; omega)
            (by rw [toNat_ofNat_lt' (by omega)]; rcases hG.disj with h | h <;> omega)
        rw [show R + bsz (List.take 0 ((f, kk, ys) :: rest)) + 8 = R + 8 by simp [bsz], h5, hm3,
          pushM_word _ _ _ _ (by omega) (by omega), if_neg (by rcases hG.disj with h | h <;> omega)]
        exact hw2
      | succ j =>
        simp only [List.getElem?_cons_succ] at hj
        rw [show R + bsz (List.take (j + 1) ((f, kk, ys) :: rest)) + 8 = R + 8 * (2 + ys.length) + bsz (rest.take j) + 8 by
          simp only [List.take_succ_cons, bsz]; omega]
        exact hhd5 j dd Q hj hQ

/-! ## Filling the blocks -/

theorem fill_run {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} (hlo : g.st.lo.toNat ≤ sp) (hn : names.length < 2 ^ 30) :
    ∀ (Y : List DefY) (Rb : Nat) (c : List instr) (m : Machine),
    Codegen.fill names (Y.map (cv L C)) = .Ok c → Frame g Ψ env L C names sp m R → Sub g.code m.pc c →
    R ≤ Rb → Rb + bsz Y ≤ g.st.hhi.toNat →
    (∀ i d, Y[i]? = some d → ∃ s, slotN d.1 names = some s ∧
      word m.mem (sp + 8 * s) = some (BitVec.ofNat 64 (Rb + bsz (Y.take i)))) →
    (∀ d ∈ Y, d.2.2.length < 2 ^ 27 ∧ (∀ y ∈ d.2.2, y ∈ L ∨ y ∈ C) ∧
      ∀ y ∈ d.2.2, ∀ i, Closure.var_ref L C y = .CEnv i → i.toInt < 2 ^ 30) →
    ∃ k m', Steps g.st g.code k m m' ∧ m'.pc = m.pc + c.length ∧
      m'.regs .RSP = m.regs .RSP ∧ m'.regs .RSI = m.regs .RSI ∧ m'.regs .R8 = m.regs .R8 ∧
      m'.regs .RDI = m.regs .RDI ∧
      (∀ a : BitVec 64, a.toNat < Rb ∨ Rb + bsz Y ≤ a.toNat → m'.mem a = m.mem a) ∧
      (∀ i d, Y[i]? = some d → word m'.mem (Rb + bsz (Y.take i) + 8) = word m.mem (Rb + bsz (Y.take i) + 8)) ∧
      (∀ i d, Y[i]? = some d → ∀ j y, d.2.2[j]? = some y → ∃ u fw, env.lookup y = some u ∧
        word m'.mem (Rb + bsz (Y.take i) + 16 + 8 * j) = some fw ∧ Rel Ψ u fw)
  | [], Rb, c, m, hf, _, _, _, _, _, _ => by
    simp only [List.map_nil, Codegen.fill, ML.result.Ok.injEq] at hf; subst hf
    exact ⟨0, m, .refl m, by simp, rfl, rfl, rfl, rfl, fun _ _ => rfl, fun i d h => by simp at h,
      fun i d h => by simp at h⟩
  | (f, kk, ys) :: rest, Rb, c, m, hf, hctx, hsub, hRb, hRh, hslots, hds => by
    have e : cv L C (f, kk, ys) = (f, kk, ys.map (Closure.var_ref L C)) := rfl
    have hbs : bsz ((f, kk, ys) :: rest) = 8 * (2 + ys.length) + bsz rest := rfl
    rw [List.map_cons, e] at hf
    simp only [Codegen.fill] at hf
    by_cases hk : kk < 0
    · rw [if_pos hk] at hf; cases hf
    rw [if_neg hk] at hf
    cases hs : Codegen.slot f names with
    | none => rw [hs] at hf; cases hf
    | some si =>
    rw [hs] at hf; simp only at hf
    cases hsc : Codegen.store_caps names [.Mov (.Reg .RCX) (.Mem .RSP (8 * si))] 0 (ys.map (Closure.var_ref L C)) with
    | Error _ => rw [hsc] at hf; first | cases hf | simp at hf
    | Ok cs =>
    cases hfr : Codegen.fill names (rest.map (cv L C)) with
    | Error _ => rw [hsc, hfr] at hf; first | cases hf | simp at hf
    | Ok cr =>
    rw [hsc, hfr] at hf; simp only [ML.result.Ok.injEq] at hf; subst hf
    have htop := hctx.top; have := base_lt g; have := hhi_lt g; have hR0 := hctx.hR
    obtain ⟨s, hsN, hsi⟩ := slot_rel (by omega) hs
    obtain ⟨s', hsN', hw0⟩ := hslots 0 (f, kk, ys) (by simp)
    rw [hsN] at hsN'; obtain rfl := Option.some.inj hsN'
    simp only [List.take_zero, bsz, Nat.add_zero] at hw0
    have hsl := slotN_lt hsN
    obtain ⟨hys0, hmem, hbi⟩ := hds (f, kk, ys) (by simp)
    have hys : ys.length < 2 ^ 27 := hys0
    rw [sub_append] at hsub; obtain ⟨hscs, hscr⟩ := hsub
    have haddr : ∀ m0 : Machine, m0.regs .RSP = BitVec.ofNat 64 sp → word m0.mem (sp + 8 * s) = some (BitVec.ofNat 64 Rb) →
        Sub g.code m0.pc [.Mov (.Reg .RCX) (.Mem .RSP (8 * si))] →
        ∃ k m', Steps g.st g.code k m0 m' ∧ m'.pc = m0.pc + [instr.Mov (.Reg .RCX) (.Mem .RSP (8 * si))].length ∧
          m'.regs .RCX = BitVec.ofNat 64 Rb ∧ (∀ r, r ≠ .RCX → m'.regs r = m0.regs r) ∧ m'.mem = m0.mem := by
      intro m0 hr0 hw hc
      simp only [sub_cons, sub_nil] at hc
      have hrd := read_stack (g := g) (m := m0) hr0 (imm8 si s hsi (by omega)) hlo (by omega)
      rw [hw] at hrd
      have s1 := step_mov_reg (st := g.st) hc.1 hrd
      exact ⟨1, _, .one s1, by simp, by simp, fun r h => by simp [h], by simp⟩
    obtain ⟨k1, m1, hs1, hpc1, hrsp1, hrsi1, hr81, hrdi1, hmem1, hf1⟩ :=
      store_caps_f hG hlo hn hRb (a0 := sp + 8 * s) (w0 := BitVec.ofNat 64 Rb) ⟨by omega, by omega⟩ haddr
        ys 0 0 cs m Proofs.CompilerCount.zero_toInt (by omega) hmem hbi hsc hctx hw0 hscs (by rw [hbs] at hRh; omega)
    have ctx1 := frame_outside hG hctx hlo hrsp1 (fun a ha => hmem1 a (by rw [hbs] at hRh; omega))
    obtain ⟨k2, m2, hs2, hpc2, hrsp2, hrsi2, hr82, hrdi2, hmem2, hhd2, hf2⟩ :=
      fill_run hG hlo hn rest (Rb + 8 * (2 + ys.length)) cr m1 hfr ctx1 (sub_at hscr (by rw [hpc1]))
        (by omega) (by rw [hbs] at hRh; omega)
        (fun i d hd => by
          obtain ⟨s2, h2, hw2⟩ := hslots (i + 1) d (by simpa using hd)
          refine ⟨s2, h2, ?_⟩
          have := slotN_lt h2
          have e2 : word m1.mem (sp + 8 * s2) = word m.mem (sp + 8 * s2) := by
            unfold word
            exact hmem1 _ (by rw [toNat_ofNat_lt' (by omega)]; rw [hbs] at hRh; rcases hG.disj with h | h <;> omega)
          rw [e2, hw2]; congr 2; simp only [List.take_succ_cons, bsz]; omega)
        (fun d hd => hds d (by simp [hd]))
    refine ⟨_, m2, hs1.trans hs2, by rw [hpc2, hpc1, List.length_append, Nat.add_assoc], hrsp2.trans hrsp1,
      hrsi2.trans hrsi1, hr82.trans hr81, hrdi2.trans hrdi1, fun a ha => ?_, fun i d hd => ?_, fun i d hd j y hy => ?_⟩
    · rw [hbs] at ha
      rw [hmem2 a (by omega), hmem1 a (by omega)]
    · cases i with
      | zero =>
        simp only [List.take_zero, bsz, Nat.add_zero]
        unfold word
        rw [hmem2 _ (by rw [toNat_ofNat_lt' (by omega)]; omega), hmem1 _ (by rw [toNat_ofNat_lt' (by omega)]; omega)]
      | succ i =>
        simp only [List.getElem?_cons_succ] at hd
        have hle := bsz_take_succ_le hd
        rw [hbs] at hRh
        rw [show Rb + bsz (List.take (i + 1) ((f, kk, ys) :: rest)) + 8 = Rb + 8 * (2 + ys.length) + bsz (rest.take i) + 8 by
          simp only [List.take_succ_cons, bsz]; omega, hhd2 i d hd]
        unfold word; exact hmem1 _ (by rw [toNat_ofNat_lt' (by omega)]; omega)
    · cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hd; subst hd
        obtain ⟨u, fw, hu, hfw, hr⟩ := hf1 j y hy
        have hj : j < ys.length := (List.getElem?_eq_some_iff.1 hy).1
        refine ⟨u, fw, hu, ?_, hr⟩
        simp only [List.take_zero, bsz, Nat.add_zero]
        unfold word at hfw ⊢
        rw [hbs] at hRh
        rw [hmem2 _ (by rw [toNat_ofNat_lt' (by omega)]; omega), show Rb + 16 + 8 * j = Rb + 16 + 8 * (0 + j) by omega]
        exact hfw
      | succ i =>
        simp only [List.getElem?_cons_succ] at hd
        obtain ⟨u, fw, hu, hfw, hr⟩ := hf2 i d hd j y hy
        refine ⟨u, fw, hu, ?_, hr⟩
        rw [show Rb + bsz (List.take (i + 1) ((f, kk, ys) :: rest)) + 16 + 8 * j =
          Rb + 8 * (2 + ys.length) + bsz (rest.take i) + 16 + 8 * j by simp only [List.take_succ_cons, bsz]; omega]
        exact hfw

/-! ## The frame of the letrec's body -/

theorem frame_ctx {g : G} {Ψ : Heap} {env : List (String × Val)} {L C : List String} {names : List (Option String)}
    {sp R R' : Nat} {m : Machine} (h : Frame g Ψ env L C names sp m R) (hRR : R ≤ R') (hR' : R' ≤ g.st.hhi.toNat)
    (hheap : HeapOK g Ψ m.mem R') (hrsi : m.regs .RSI = BitVec.ofNat 64 R') (hr8 : m.regs .R8 = g.st.hhi)
    (hrdi : m.regs .RDI = g.st.lo) : Ctx g Ψ env L C names sp m R' := by
  refine ⟨h.rsp, h.top, h.locs, fun hC => ?_, hheap, hrsi, ⟨by have := h.hR; omega, hR'⟩, hr8, hrdi⟩
  obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := h.caps hC
  exact ⟨p, hne, hp, hp0, by omega, hf⟩

theorem grows_place {g : G} {Ψ : Heap} {mm : BitVec 64 → Option (BitVec 64)} {R : Nat} (h : HeapOK g Ψ mm R)
    (v : String → Val) (Y : List DefY) : Grows Ψ (place Ψ v Y R) := by
  intro p u hp
  rw [place_old _ _ Y R p (by have := blkOf_lt (h p u hp); omega)]; exact hp

theorem frame_letrec {g : G} (hG : Glob g) {Ψ : Heap} {env : List (String × Val)} {L C : List String}
    {names : List (Option String)} {sp R : Nat} {m m1 : Machine} {defs : List (String × ty × expr)} {Y : List DefY}
    (hctx : Ctx g Ψ env L C names sp m R) (hnd : (defs.map (·.1)).Nodup) (hYn : Y.map (·.1) = defs.map (·.1))
    (hroom : g.st.lo.toNat + 8 * Y.length ≤ sp) (hRY : R + bsz Y ≤ g.st.hhi.toNat)
    (hrsp : m1.regs .RSP = BitVec.ofNat 64 (sp - 8 * Y.length))
    (hst : ∀ a : BitVec 64, sp ≤ a.toNat → a.toNat < g.st.base.toNat → m1.mem a = m.mem a)
    (hhp : ∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < R → m1.mem a = m.mem a)
    (hslot : ∀ j d, Y[j]? = some d → word m1.mem (sp - 8 * (j + 1)) = some (BitVec.ofNat 64 (R + bsz (Y.take j)))) :
    Frame g (place Ψ (fun f => .recClo env defs f) Y R) (recEnv env defs) (Closure.def_names defs ++ L) C
      (Codegen.bind_names (Y.map (cv (Closure.def_names defs ++ L) C)) names) (sp - 8 * Y.length) m1 R := by
  have := base_lt g; have := hhi_lt g; have htop := hctx.top; have hR := hctx.hR
  have hgrow := grows_place hctx.heap (fun f => Val.recClo env defs f) Y
  have hnd' : (Y.map (·.1)).Nodup := by rw [hYn]; exact hnd
  refine ⟨hrsp, by rw [bind_len]; omega, fun y hy => ?_, fun hC => ?_, hR⟩
  · by_cases hyd : y ∈ defs.map (·.1)
    · have hyd' := hyd
      rw [← hYn] at hyd'
      obtain ⟨dY, hdY, rfl⟩ := List.mem_map.1 hyd'
      obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hdY
      have hjl := (List.getElem?_eq_some_iff.1 hj).1
      have hb1 := bsz_take_le Y j
      refine ⟨Y.length - 1 - j, .recClo env defs dY.1, BitVec.ofNat 64 (R + bsz (Y.take j)),
        slotN_bind_in _ C Y names j dY hnd' hj, lookup_recEnv_in env defs dY.1 hyd, ?_, ?_⟩
      · rw [show sp - 8 * Y.length + 8 * (Y.length - 1 - j) = sp - 8 * (j + 1) by omega]; exact hslot j dY hj
      · show place Ψ (fun f => Val.recClo env defs f) Y R (BitVec.ofNat 64 (R + bsz (Y.take j))).toNat =
          some (Val.recClo env defs dY.1)
        rw [toNat_ofNat_lt' (by omega)]; exact place_at Ψ _ Y R j dY hj
    · have hyL : y ∈ L := by
        rw [Proofs.CompilerScope.def_names_eq] at hy
        rcases List.mem_append.1 hy with h | h
        · exact absurd h hyd
        · exact h
      obtain ⟨i, u, w, hi, hu, hw, hr⟩ := hctx.locs y hyL
      have hil := slotN_lt hi
      refine ⟨i + Y.length, u, w, ?_, by rw [lookup_recEnv_notin env defs y hyd]; exact hu, ?_, rel_grow hgrow hr⟩
      · rw [slotN_bind_notin _ C y Y names (by rw [hYn]; exact hyd), hi]; rfl
      · rw [show sp - 8 * Y.length + 8 * (i + Y.length) = sp + 8 * i by omega]
        unfold word at hw ⊢
        rw [hst _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]; exact hw
  · obtain ⟨p, hne, hp, hp0, hpR, hf⟩ := hctx.caps hC
    have hpos : 0 < names.length := by cases names; exact absurd rfl hne; simp
    refine ⟨p, by rw [bind_names_eq]; simp [hne], ?_, hp0, hpR, fun i y hy hyL => ?_⟩
    · rw [bind_len, show sp - 8 * Y.length + 8 * (Y.length + names.length - 1) = sp + 8 * (names.length - 1) by omega]
      unfold word at hp ⊢
      rw [hst _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]; exact hp
    · have hyd : y ∉ defs.map (·.1) := fun h =>
        hyL (by rw [Proofs.CompilerScope.def_names_eq]; exact List.mem_append_left _ h)
      have hyL' : y ∉ L := fun h => hyL (List.mem_append_right _ h)
      obtain ⟨u, w, hu, hw, hr⟩ := hf i y hy hyL'
      have hi := (List.getElem?_eq_some_iff.1 hy).1
      refine ⟨u, w, by rw [lookup_recEnv_notin env defs y hyd]; exact hu, ?_, rel_grow hgrow hr⟩
      unfold word at hw ⊢
      rw [hhp _ (by rw [toNat_ofNat_lt' (by omega)]; omega) (by rw [toNat_ofNat_lt' (by omega)]; omega)]; exact hw

theorem oomC_letrec {g : G} {d A k : Nat} {r : Res} (h : OomC g d (A + k) r) :
    OomC g d A { r with allocs := r.allocs + k } := by
  unfold OomC at h ⊢
  rcases h with h | h
  · exact Or.inl h
  · right; show _ < (8 * g.N + 16) * (A + (r.allocs + k))
    rw [show A + (r.allocs + k) = A + k + r.allocs by omega]; exact h

/-! ## `letrec` -/

theorem goal_letrec {g : G} (hG : Glob g) {n : Nat} {Γ : List (String × ty)} {defs : List (String × ty × expr)}
    {b : expr} {t : ty} (hnd : (defs.map (·.1)).Nodup) (hfun : ∀ d ∈ defs, ∃ x a body, d.2.2 = .Fun x a body)
    (hdty : ∀ d ∈ defs, HasType (bindDefs defs Γ) d.2.2 d.2.1) (hbt : HasType (bindDefs defs Γ) b t)
    (ihb : Goal g n (bindDefs defs Γ) b) : Goal g n Γ (.Letrec defs b) := by
  intro env henv L C cs hpre hfv hbnd names next out n' Ψ m sp R d A hg hctx hsub hlen hroom hnl hacc hA
  simp only [cc] at hpre hbnd hg hroom hnl
  obtain ⟨Y, hY, hYlen, hYinfo⟩ := cc_defs_Y (Closure.def_names defs ++ L) C defs cs hfun
  rw [hY] at hbnd hg hroom hnl
  simp only [Proofs.CompilerBound.Bnd, List.length_map] at hbnd
  simp only [Proofs.CompilerBound.dep, List.length_map] at hroom hnl
  simp only [Codegen.gen] at hg
  cases hfl : Codegen.fill (Codegen.bind_names (Y.map (cv (Closure.def_names defs ++ L) C)) names)
      (Y.map (cv (Closure.def_names defs ++ L) C)) with
  | Error _ => rw [hfl] at hg; simp at hg
  | Ok cf =>
  cases hgb : Codegen.gen (Codegen.bind_names (Y.map (cv (Closure.def_names defs ++ L) C)) names) next
      (cc (Closure.def_names defs ++ L) C (cc_defs (Closure.def_names defs ++ L) C cs defs).2 b).1 with
  | Error _ => rw [hfl, hgb] at hg; simp at hg
  | Ok r2 =>
  obtain ⟨cbc, n1⟩ := r2
  rw [hfl, hgb] at hg; simp only [ML.result.Ok.injEq, Prod.mk.injEq] at hg; obtain ⟨rfl, -⟩ := hg
  set L2 := Closure.def_names defs ++ L with hL2
  set names2 := Codegen.bind_names (Y.map (cv L2 C)) names with hn2
  have htop := hctx.top; have := base_lt g; have := hhi_lt g; have hR := hctx.hR; have hsm := hG.small
  have hpre' := pre_cc hpre
  -- what each definition became
  have hYd : ∀ (j : Nat) (dY : DefY), Y[j]? = some dY → ∃ f t x a body cs0, defs[j]? = some (f, t, expr.Fun x a body) ∧
      dY = (f, ML.List.length (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).2,
        Closure.remove x (Closure.fv body)) ∧
      (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).2 ++
        [(x, (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).1)] <+: (cc_defs L2 C cs defs).2 := by
    intro j dY hj
    have hjl : j < defs.length := by rw [← hYlen]; exact (List.getElem?_eq_some_iff.1 hj).1
    obtain ⟨⟨f, t, e⟩, hde⟩ : ∃ de, defs[j]? = some de := ⟨_, List.getElem?_eq_getElem hjl⟩
    obtain ⟨x, a, body, cs0, rfl, hYj, hpre0⟩ := hYinfo j f t e hde
    rw [hYj] at hj
    exact ⟨f, t, x, a, body, cs0, hde, (Option.some.inj hj).symm, hpre0⟩
  have hYn : Y.map (·.1) = defs.map (·.1) := by
    apply List.ext_getElem?; intro j
    simp only [List.getElem?_map]
    cases hj : Y[j]? with
    | none =>
      have : defs[j]? = none := by rw [List.getElem?_eq_none_iff] at hj ⊢; omega
      rw [this]; rfl
    | some dY =>
      obtain ⟨f, t, x, a, body, cs0, hde, rfl, -⟩ := hYd j dY hj
      rw [hde]; rfl
  have hfvd : ∀ (j : Nat) (dY : DefY), Y[j]? = some dY → ∀ y ∈ dY.2.2, y ∈ L2 ∨ y ∈ C := by
    intro j dY hj y hy
    obtain ⟨f, t, x, a, body, cs0, hde, rfl, -⟩ := hYd j dY hj
    by_cases hyd : y ∈ Closure.def_names defs
    · exact Or.inl (List.mem_append_left _ hyd)
    · have hm : y ∈ Closure.fv (.Letrec defs b) := by
        simp only [Closure.fv, Proofs.CompilerScope.mem_remove_all, Proofs.CompilerScope.mem_union,
          Proofs.CompilerScope.mem_fv_defs]
        refine ⟨Or.inl ⟨(f, t, .Fun x a body), List.mem_iff_getElem?.2 ⟨j, hde⟩, ?_⟩, hyd⟩
        simpa [Closure.fv] using hy
      rcases hfv y hm with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h
  have hcapd : ∀ dY ∈ Y, dY.2.2.length < g.N ∧ ∀ y ∈ dY.2.2, ∀ i, Closure.var_ref L2 C y = .CEnv i → i.toInt < 2 ^ 30 := by
    intro dY hdY
    obtain ⟨h1, h2⟩ := hbnd.2.1 (cv L2 C dY) (List.mem_map_of_mem hdY)
    refine ⟨by simpa [cv] using h1, fun y hy i hi => ?_⟩
    have := (h2 _ (by simp only [cv]; exact List.mem_map_of_mem hy) i hi).2
    omega
  have hlabs : ∀ dY ∈ Y, dY.2.2.length < 2 ^ 27 ∧ ∃ Q, labelPos g.code (Codegen.first_label + dY.2.1) = some Q := by
    intro dY hdY
    refine ⟨by have := (hcapd dY hdY).1; omega, ?_⟩
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hdY
    obtain ⟨f, t, x, a, body, cs0, hde, rfl, hp0⟩ := hYd j dY hj
    obtain ⟨tt, htt⟩ := hp0.trans hpre'
    obtain ⟨Q, -, -, -, hQ, -⟩ := hG.codes _ _ _ (show g.codes[(cc [x] (Closure.remove x (Closure.fv body)) cs0 body).2.length]? =
      some (x, (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).1) by rw [← htt]; simp)
    exact ⟨Q, by dsimp only; rw [lab_eq]; exact hQ⟩
  -- the code
  have hlo : g.st.lo.toNat ≤ sp := by omega
  rw [sub_append] at hsub; obtain ⟨hsal, hsr⟩ := hsub
  rw [sub_append] at hsr; obtain ⟨hsfl, hsr⟩ := hsr
  rw [sub_append] at hsr; obtain ⟨hsb, hsadd⟩ := hsr
  simp only [sub_cons, sub_nil] at hsadd
  simp only [List.length_append, List.length_cons, List.length_nil] at hlen
  have hw := good_ne_wrong (Proofs.Compiler.exec_good n env Γ _ t henv (.letrec hnd hfun hdty hbt))
  have hexec : exec n env (.Letrec defs b) =
      { exec n (recEnv env defs) b with allocs := (exec n (recEnv env defs) b).allocs + defs.length } := by
    rw [exec]
  rw [hexec] at hw ⊢
  have hbz := bsz_le Y (fun dY h => (hcapd dY h).1)
  -- allocate
  rcases alloc_run hG L2 C Y m sp R hsal hctx.rsp hctx.rsi hctx.r8 hR.1 hR.2 (by omega) (by omega) hlabs with
    ⟨hgt, k, he⟩ | ⟨hle, k1, m1, hs1, hpc1, hrsp1, hrsi1, hregs1, hmem1, hst1, hhd1⟩
  · refine out_oom he (Or.inr ?_) hw
    show g.st.hhi.toNat - g.st.hlo.toNat < (8 * g.N + 16) * (A + ((exec n (recEnv env defs) b).allocs + defs.length))
    have e1 : (8 * g.N + 16) * (A + ((exec n (recEnv env defs) b).allocs + defs.length)) =
        (8 * g.N + 16) * A + (8 * g.N + 16) * (exec n (recEnv env defs) b).allocs + (8 * g.N + 16) * Y.length := by
      rw [hYlen]; ring
    rw [e1]; omega
  have hYst : ∀ a : BitVec 64, sp ≤ a.toNat → a.toNat < g.st.base.toNat → m1.mem a = m.mem a := by
    intro a h0 h1; exact hmem1 a (by rcases hG.disj with h | h <;> omega) (Or.inr h0)
  have hYhp : ∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < R → m1.mem a = m.mem a := by
    intro a h0 h1; exact hmem1 a (Or.inl h1) (by rcases hG.disj with h | h <;> omega)
  have hgrow := grows_place hctx.heap (fun f => Val.recClo env defs f) Y
  have frame1 := frame_letrec hG hctx hnd hYn (by omega) hle hrsp1 hYst hYhp hst1
  -- fill
  have hn2len : names2.length = Y.length + names.length := bind_len _ _ Y names
  have hslotsF : ∀ (i : Nat) (dY : DefY), Y[i]? = some dY → ∃ s, slotN dY.1 names2 = some s ∧
      word m1.mem (sp - 8 * Y.length + 8 * s) = some (BitVec.ofNat 64 (R + bsz (Y.take i))) := by
    intro i dY hi
    have hil := (List.getElem?_eq_some_iff.1 hi).1
    refine ⟨Y.length - 1 - i, slotN_bind_in L2 C Y names i dY (by rw [hYn]; exact hnd) hi, ?_⟩
    rw [show sp - 8 * Y.length + 8 * (Y.length - 1 - i) = sp - 8 * (i + 1) by omega]; exact hst1 i dY hi
  have hdsF : ∀ dY ∈ Y, dY.2.2.length < 2 ^ 27 ∧ (∀ y ∈ dY.2.2, y ∈ L2 ∨ y ∈ C) ∧
      ∀ y ∈ dY.2.2, ∀ i, Closure.var_ref L2 C y = .CEnv i → i.toInt < 2 ^ 30 := by
    intro dY hdY
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.1 hdY
    exact ⟨by have := (hcapd dY hdY).1; omega, hfvd j dY hj, (hcapd dY hdY).2⟩
  obtain ⟨k2, m2, hs2, hpc2, hrsp2, hrsi2, hr82, hrdi2, hmem2, hhd2, hf2⟩ :=
    fill_run hG (by omega) (by omega) Y R cf m1 hfl frame1 (sub_at hsfl (by rw [hpc1])) (le_refl R) hle
      hslotsF hdsF
  -- every block is a closure of its definition
  have hheap2 : HeapOK g (place Ψ (fun f => Val.recClo env defs f) Y R) m2.mem (R + bsz Y) := by
    intro p u hp
    rcases place_cases Ψ _ Y R p u hp with hold | ⟨j, dY, hj, rfl, rfl⟩
    · have hk : KeepH g R m.mem m2.mem := fun a h0 h1 => by rw [hmem2 a (Or.inl h1), hYhp a h0 h1]
      exact blkOf_keep hgrow hk hR.2 (by omega) (hctx.heap p u hold)
    · have hb2 := bsz_take_succ_le hj
      have hh2 := hhd2 j dY hj
      have hf2' := hf2 j dY hj
      have hh1 := hhd1 j dY
      obtain ⟨f, t', x, a, body, cs0, hde, rfl, hp0⟩ := hYd j dY hj
      dsimp only at hb2 hf2' hh1
      obtain ⟨tt, htt⟩ := hp0.trans hpre'
      have hidx : g.codes[(cc [x] (Closure.remove x (Closure.fv body)) cs0 body).2.length]? =
          some (x, (cc [x] (Closure.remove x (Closure.fv body)) cs0 body).1) := by rw [← htt]; simp
      obtain ⟨Q, -, -, -, hQ, -⟩ := hG.codes _ _ _ hidx
      refine ⟨x, a, body, lookupDef_at defs j f t' _ hnd hde, hR.1.trans (Nat.le_add_right _ _), by omega,
        ⟨_, Q, ⟨cs0, (List.prefix_append _ _).trans (hp0.trans hpre'), hidx⟩, hQ, ?_⟩, fun i y hy => hf2' i y hy⟩
      rw [hh2]
      exact hh1 Q hj (by rw [lab_eq]; exact hQ)
  have frame2 := frame_outside hG frame1 (by omega) hrsp2 (fun a ha => hmem2 a (by omega))
  have ctxB := frame_ctx frame2 (by omega : R ≤ R + bsz Y) hle hheap2 (by rw [hrsi2]; exact hrsi1)
    (by rw [hr82, hregs1 _ (by decide) (by decide) (by decide)]; exact hctx.r8)
    (by rw [hrdi2, hregs1 _ (by decide) (by decide) (by decide)]; exact hctx.rdi)
  -- the body
  have hfvb : ∀ y ∈ Closure.fv b, y ∈ L2 ∨ y ∈ C := by
    intro y hy
    by_cases hyd : y ∈ Closure.def_names defs
    · exact Or.inl (List.mem_append_left _ hyd)
    · have hm : y ∈ Closure.fv (.Letrec defs b) := by
        simp only [Closure.fv, Proofs.CompilerScope.mem_remove_all, Proofs.CompilerScope.mem_union]
        exact ⟨Or.inr hy, hyd⟩
      rcases hfv y hm with h | h
      · exact Or.inl (List.mem_append_right _ h)
      · exact Or.inr h
  have h2 := ihb (recEnv env defs) (Proofs.Compiler.recEnv_type henv hnd hfun hdty) L2 C (cc_defs L2 C cs defs).2
    hpre hfvb hbnd.2.2 names2 next cbc n1 _ m2 (sp - 8 * Y.length) (R + bsz Y) d (A + Y.length) hgb ctxB
    (sub_at hsb (by rw [hpc2, hpc1])) (by rw [hpc2, hpc1]; omega) (by omega) (by rw [hn2len]; omega)
    (by rw [hn2len]; omega)
    (by have e2 : (8 * g.N + 16) * (A + Y.length) = (8 * g.N + 16) * A + (8 * g.N + 16) * Y.length := (by ring); omega)
  cases hr : (exec n (recEnv env defs) b).out with
  | val v =>
    rcases out_val hr h2 with ⟨k3, m3, Ψ2, R2, hp3⟩ | ⟨k3, he, ho⟩
    · obtain ⟨hs3, hpc3, hrel3, hg3, hheap3, hRR3, hR3, hA3, hrsi3, hsp3, hdi3, hr83, hst3, hhp3⟩ := hp3
      have c4 : g.code[m3.pc]? = some (.Add (.Reg .RSP) (.Imm (8 * ML.List.length (Y.map (cv L2 C))))) := by
        rw [hpc3, hpc2, hpc1]; exact hsadd.1
      obtain ⟨m4, s4, hpc4, hrsp4, hregs4, hmem4⟩ := step_add_rsp (g := g) (sp := sp) (k := Y.length) c4
        (imm8 _ _ (by rw [Proofs.CompilerScope.length_toInt _ (by simp; omega), List.length_map]) (by omega))
        (by rw [hsp3, hrsp2, hrsp1]) (by omega) (by omega)
      refine out_of_post (v := v) hr ⟨hs1.trans (hs2.trans (hs3.trans (.one s4))), ?_, ?_, grows_trans hgrow hg3,
        by rw [hmem4]; exact hheap3, by omega, hR3, ?_, by rw [hregs4 _ (by decide)]; exact hrsi3,
        by rw [hrsp4, hctx.rsp], ?_, ?_, ?_, ?_⟩
      · rw [hpc4, hpc3, hpc2, hpc1]; simp only [List.length_append, List.length_cons, List.length_nil]; omega
      · rw [hregs4 _ (by decide)]; exact hrel3
      · show R2 - g.st.hlo.toNat ≤ (8 * g.N + 16) * (A + ((exec n (recEnv env defs) b).allocs + defs.length))
        rw [← hYlen, show A + ((exec n (recEnv env defs) b).allocs + Y.length) =
          A + Y.length + (exec n (recEnv env defs) b).allocs by omega]
        exact hA3
      · rw [hregs4 _ (by decide), hdi3, hrdi2, hregs1 _ (by decide) (by decide) (by decide)]
      · rw [hregs4 _ (by decide), hr83, hr82, hregs1 _ (by decide) (by decide) (by decide)]
      · intro a h0 h1
        rw [hmem4, hst3 a (by omega) h1, hmem2 a (by rcases hG.disj with h | h <;> omega), hYst a h0 h1]
      · intro a h0 h1
        rw [hmem4, hhp3 a h0 (by omega), hmem2 a (Or.inl h1), hYhp a h0 h1]
    · exact out_oom (Ends.steps (hs1.trans hs2) he) (by rw [← hYlen]; exact oomC_letrec ho) hw
  | _ =>
    exact out_after (hs1.trans hs2) h2 (by simp [hr]) rfl (fun ho => by rw [← hYlen]; exact oomC_letrec ho)

end Proofs.CompilerSimK
