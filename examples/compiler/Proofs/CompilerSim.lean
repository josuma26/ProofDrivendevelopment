import Proofs.CompilerLabels
import Proofs.Compiler
/-!
# Proofs: compiler — C1: what the generated code does (milestone 2)

The relation between the program's values and the machine's words, the heap invariant, the frame
of a piece of code, and the simulation statement.

Closures are related through a ghost heap `Ψ`: for each closure block in use, the value it
represents. A word represents a closure when `Ψ` maps its address to that closure, and the heap
invariant says every block in `Ψ` holds its code's address and words representing its captured
values. The relation is then not recursive, so cyclic letrec closures need no special care.
-/
open PDD ml.josc ml.josc.X86 Syntax Spec.Compiler Spec.Compiler.X86 Proofs.CompilerMachine Proofs.CompilerOps
open Closure

namespace Proofs.CompilerSim


/-! ## The context of a proof: the program, its codes, the runtime's configuration -/

structure G where
  st : Config
  code : List instr
  codes : List Closure.code
  N : Nat

/-- The ghost heap: the value each closure block represents. -/
abbrev Heap := Nat → Option Val

def word (mm : BitVec 64 → Option (BitVec 64)) (a : Nat) : Option (BitVec 64) := mm (BitVec.ofNat 64 a)

/-- A word represents a value: naturals (in range), booleans and unit encoded; a function is a
pointer to a block the ghost heap maps to it. -/
def Rel (Ψ : Heap) : Val → BitVec 64 → Prop
  | .nat n, w => n ≤ maxNat ∧ w = encode (.nat n)
  | .bool b, w => w = encode (.bool b)
  | .unit, w => w = encode .unit
  | v, w => Ψ w.toNat = some v

/-- Code `k` is the conversion of a function `fun x -> b`. -/
def CodeOf (g : G) (x : String) (b : expr) (k : Nat) : Prop :=
  ∃ cs, (cc [x] (Closure.remove x (Closure.fv b)) cs b).2 <+: g.codes ∧
    g.codes[k]? = some (x, (cc [x] (Closure.remove x (Closure.fv b)) cs b).1)

/-- The block at `p` is a closure of `fun x -> b` in environment `env`: inside the heap in use, its
second word is the address of the code's label, then a word for each captured value. -/
def Blk (g : G) (Ψ : Heap) (mm : BitVec 64 → Option (BitVec 64)) (R p : Nat) (env : List (String × Val))
    (x : String) (b : expr) : Prop :=
  g.st.hlo.toNat ≤ p ∧ p + 16 + 8 * (Closure.remove x (Closure.fv b)).length ≤ R ∧
  (∃ k Q, CodeOf g x b k ∧ labelPos g.code (ML.int.ofInt (3 + (k : Int))) = some Q ∧ word mm (p + 8) = some (g.st.addr Q)) ∧
  ∀ i y, (Closure.remove x (Closure.fv b))[i]? = some y →
    ∃ u fw, env.lookup y = some u ∧ word mm (p + 16 + 8 * i) = some fw ∧ Rel Ψ u fw

def BlkOf (g : G) (Ψ : Heap) (mm : BitVec 64 → Option (BitVec 64)) (R p : Nat) : Val → Prop
  | .clo env x b => Blk g Ψ mm R p env x b
  | .recClo env defs f => ∃ x a b, lookupDef f defs = some (.Fun x a b) ∧ Blk g Ψ mm R p (recEnv env defs) x b
  | _ => False

/-- Every block of the ghost heap is a closure of the value it represents. -/
def HeapOK (g : G) (Ψ : Heap) (mm : BitVec 64 → Option (BitVec 64)) (R : Nat) : Prop :=
  ∀ p v, Ψ p = some v → BlkOf g Ψ mm R p v

/-! ## Stack slots -/

/-- Variable `x`'s slot, as a natural number. -/
def slotN (x : String) : List (Option String) → Option Nat
  | [] => none
  | n :: rest => if n = some x then some 0 else (slotN x rest).map (· + 1)

theorem slotN_lt {x : String} : ∀ {names : List (Option String)} {j : Nat}, slotN x names = some j → j < names.length
  | [], _, h => by simp [slotN] at h
  | n :: rest, j, h => by
    simp only [slotN] at h
    split_ifs at h with e
    · cases h; simp
    · cases hs : slotN x rest with
      | none => simp [hs] at h
      | some k => simp [hs] at h; subst h; have := slotN_lt hs; simp; omega

theorem slot_rel {x : String} : ∀ {names : List (Option String)} {i : ML.int}, names.length < 2 ^ 61 →
    Codegen.slot x names = some i → ∃ j, slotN x names = some j ∧ i.toInt = j
  | [], _, _, h => by simp [Codegen.slot] at h
  | n :: rest, i, hl, h => by
    rw [Codegen.slot.eq_2] at h
    simp only [slotN]
    by_cases e : n = some x
    · subst e; simp at h; subst h; exact ⟨0, by simp, by decide⟩
    · have e' : (n == some x) = false := by simpa using e
      simp only [e', Bool.false_eq_true, ↓reduceIte] at h
      rw [if_neg e]
      cases hs : Codegen.slot x rest with
      | none => simp [hs] at h
      | some k =>
        simp [hs] at h; subst h
        obtain ⟨j, hj, hk⟩ := slot_rel (by simp at hl; omega) hs
        have := slotN_lt hj
        refine ⟨j + 1, by simp [hj], ?_⟩
        rw [ML.int.toInt_add_one _ (by rw [hk]; simp at hl; omega), hk]; push_cast; rfl

theorem slotN_none (x : String) (names : List (Option String)) :
    slotN x (none :: names) = (slotN x names).map (· + 1) := by simp [slotN]

theorem slotN_some (x y : String) (names : List (Option String)) :
    slotN y (some x :: names) = if x = y then some 0 else (slotN y names).map (· + 1) := by simp [slotN]


/-! ## The frame of a piece of code -/

/-- Where code for an expression with locals `L` and captured variables `C` starts: the stack
pointer is `sp`, the slots `names` above it hold the locals' words, the last slot (when something
is captured) the closure's address; the heap's first free word is `R`. -/
structure Ctx (g : G) (Ψ : Heap) (env : List (String × Val)) (L C : List String) (names : List (Option String))
    (sp : Nat) (m : Machine) (R : Nat) : Prop where
  rsp : m.regs .RSP = BitVec.ofNat 64 sp
  top : sp + 8 * names.length ≤ g.st.base.toNat
  locs : ∀ y ∈ L, ∃ i v w, slotN y names = some i ∧ env.lookup y = some v ∧
    word m.mem (sp + 8 * i) = some w ∧ Rel Ψ v w
  caps : C ≠ [] → ∃ p, names ≠ [] ∧ word m.mem (sp + 8 * (names.length - 1)) = some (BitVec.ofNat 64 p) ∧
    g.st.hlo.toNat ≤ p ∧ p + 16 + 8 * C.length ≤ R ∧
    ∀ i y, C[i]? = some y → y ∉ L → ∃ v w, env.lookup y = some v ∧ word m.mem (p + 16 + 8 * i) = some w ∧ Rel Ψ v w
  heap : HeapOK g Ψ m.mem R
  rsi : m.regs .RSI = BitVec.ofNat 64 R
  hR : g.st.hlo.toNat ≤ R ∧ R ≤ g.st.hhi.toNat
  r8 : m.regs .R8 = g.st.hhi
  rdi : m.regs .RDI = g.st.lo

/-- Out of memory is justified at call level `d` with `A` closures allocated before. -/
def OomC (g : G) (d A : Nat) (r : Res) : Prop :=
  g.st.base.toNat - g.st.lo.toNat < (8 * g.N + 24) * (d + r.depth + 1) ∨
  g.st.hhi.toNat - g.st.hlo.toNat < (8 * g.N + 16) * (A + r.allocs)

/-- The ghost heap only grows. -/
def Grows (Ψ Ψ' : Heap) : Prop := ∀ p v, Ψ p = some v → Ψ' p = some v

/-- What running code `out` (at `P`, entered with stack pointer `sp`, heap top `R`) does, for an
evaluation result `r` with budget `n`: for a value, it reaches the end of `out` with a word for the
value in `rax`, the stack pointer, limit and heap end as they were, nothing at or above `sp` in the
stack nor below `R` in the heap changed, and the heap grown by at most a block per allocation; for
a runtime error it ends with its code; not finished within the budget, it is still running after
`n` steps. Each may instead end with out of memory, when justified. -/
def Out (g : G) (Ψ : Heap) (m : Machine) (P : Nat) (out : List instr) (sp R d A n : Nat) (r : Res) : Prop :=
  match r.out with
  | .val v => (∃ k m' Ψ' R', Steps g.st g.code k m m' ∧ m'.pc = P + out.length ∧ Rel Ψ' v (m'.regs .RAX) ∧
      Grows Ψ Ψ' ∧ HeapOK g Ψ' m'.mem R' ∧ R ≤ R' ∧ R' ≤ g.st.hhi.toNat ∧
      R' - g.st.hlo.toNat ≤ (8 * g.N + 16) * (A + r.allocs) ∧ m'.regs .RSI = BitVec.ofNat 64 R' ∧
      m'.regs .RSP = m.regs .RSP ∧ m'.regs .RDI = m.regs .RDI ∧ m'.regs .R8 = m.regs .R8 ∧
      (∀ a : BitVec 64, sp ≤ a.toNat → a.toNat < g.st.base.toNat → m'.mem a = m.mem a) ∧
      (∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < R → m'.mem a = m.mem a)) ∨
    (∃ k, Ends g.st g.code m k (.failed 4) ∧ OomC g d A r)
  | .err e => ∃ k, Ends g.st g.code m k (expected (.err e)) ∨ (Ends g.st g.code m k (.failed 4) ∧ OomC g d A r)
  | .timeout => run g.st g.code n m = .running ∨ (run g.st g.code n m = .failed 4 ∧ OomC g d A r)
  | .wrong => False

/-! ## Growing heaps, unchanged memory -/

theorem rel_grow {Ψ Ψ' : Heap} (hg : Grows Ψ Ψ') : ∀ {v : Val} {w : BitVec 64}, Rel Ψ v w → Rel Ψ' v w
  | .nat _, _, h => h
  | .bool _, _, h => h
  | .unit, _, h => h
  | .clo _ _ _, _, h => hg _ _ h
  | .recClo _ _ _, _, h => hg _ _ h

theorem grows_refl (Ψ : Heap) : Grows Ψ Ψ := fun _ _ h => h
theorem grows_trans {Ψ1 Ψ2 Ψ3 : Heap} (h1 : Grows Ψ1 Ψ2) (h2 : Grows Ψ2 Ψ3) : Grows Ψ1 Ψ3 :=
  fun p v h => h2 p v (h1 p v h)

/-- The memory of the heap below `R` is as it was. -/
def KeepH (g : G) (R : Nat) (mm mm' : BitVec 64 → Option (BitVec 64)) : Prop :=
  ∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < R → mm' a = mm a

theorem toNat_ofNat_lt' {k : Nat} (h : k < 2 ^ 64) : (BitVec.ofNat 64 k).toNat = k := toNat_ofNat_lt h

theorem hhi_lt (g : G) : g.st.hhi.toNat < 2 ^ 64 := BitVec.isLt _

theorem word_keep {g : G} {R : Nat} {mm mm' : BitVec 64 → Option (BitVec 64)} (hk : KeepH g R mm mm')
    (hR : R ≤ g.st.hhi.toNat) {a : Nat} (h0 : g.st.hlo.toNat ≤ a) (h1 : a + 8 ≤ R) : word mm' a = word mm a := by
  have := hhi_lt g
  unfold word; apply hk <;> rw [toNat_ofNat_lt' (by omega)] <;> omega

theorem blk_keep {g : G} {Ψ Ψ' : Heap} {mm mm' : BitVec 64 → Option (BitVec 64)} {R R' p : Nat}
    {env : List (String × Val)} {x : String} {b : expr} (hg : Grows Ψ Ψ') (hk : KeepH g R mm mm')
    (hR : R ≤ g.st.hhi.toNat) (hRR : R ≤ R') (h : Blk g Ψ mm R p env x b) : Blk g Ψ' mm' R' p env x b := by
  obtain ⟨h0, h1, ⟨k, Q, hc, hq, hw⟩, hf⟩ := h
  refine ⟨h0, by omega, ⟨k, Q, hc, hq, by rw [word_keep hk hR (by omega) (by omega)]; exact hw⟩, fun i y hy => ?_⟩
  obtain ⟨u, fw, hu, hw', hr⟩ := hf i y hy
  have hi := (List.getElem?_eq_some_iff.1 hy).1
  refine ⟨u, fw, hu, ?_, rel_grow hg hr⟩
  rw [word_keep hk hR (by omega) (by omega)]; exact hw'

theorem blkOf_keep {g : G} {Ψ Ψ' : Heap} {mm mm' : BitVec 64 → Option (BitVec 64)} {R R' p : Nat} {v : Val}
    (hg : Grows Ψ Ψ') (hk : KeepH g R mm mm') (hR : R ≤ g.st.hhi.toNat) (hRR : R ≤ R')
    (h : BlkOf g Ψ mm R p v) : BlkOf g Ψ' mm' R' p v := by
  cases v with
  | clo env x b => exact blk_keep hg hk hR hRR h
  | recClo env defs f =>
    obtain ⟨x, a, b, hl, hb⟩ := h
    exact ⟨x, a, b, hl, blk_keep hg hk hR hRR hb⟩
  | _ => exact h

/-- The heap invariant survives changes outside the heap in use, and the heap's growth. -/
theorem heapOK_keep {g : G} {Ψ : Heap} {mm mm' : BitVec 64 → Option (BitVec 64)} {R R' : Nat}
    (h : HeapOK g Ψ mm R) (hk : KeepH g R mm mm') (hR : R ≤ g.st.hhi.toNat) (hRR : R ≤ R') :
    HeapOK g Ψ mm' R' :=
  fun p v hp => blkOf_keep (grows_refl Ψ) hk hR hRR (h p v hp)

/-! ## The whole program's facts -/

/-- What the proof assumes of the program and the runtime (all established at the top). -/
structure Glob (g : G) : Prop where
  inj : Function.Injective g.st.addr
  stack : g.st.lo.toNat ≤ g.st.base.toNat
  heapRange : g.st.hlo.toNat ≤ g.st.hhi.toNat
  disj : g.st.hhi.toNat ≤ g.st.lo.toNat ∨ g.st.base.toNat ≤ g.st.hlo.toNat
  dl : Proofs.CompilerLabels.D g.code
  stubs : Stubs g.code
  oom : ∃ q, labelPos g.code 2 = some q ∧ g.code[q]? = some (.Label 2) ∧ g.code[q + 1]? = some (.Fail 4)
  codes : ∀ (k : Nat) x body, g.codes[k]? = some (x, body) → ∃ Q next cb n1,
    labelPos g.code (ML.int.ofInt (3 + (k : Int))) = some Q ∧ Codegen.gen [some x, none] next body = .Ok (cb, n1) ∧
    Sub g.code Q ([.Label (ML.int.ofInt (3 + (k : Int)))] ++ Codegen.stack_check (2 + Codegen.depth body) ++
      [.Push .R9, .Push .RAX] ++ cb ++ [.Add (.Reg .RSP) (.Imm 16), .Ret]) ∧
    Proofs.CompilerBound.Bnd g.N body ∧ Proofs.CompilerBound.dep body ≤ g.N
  small : g.N < 2 ^ 27

/-! ## Code that only computes `rax` -/

theorem res_mov {st : Config} {code : List instr} {m : Machine} {P sp : Nat} {s : operand} {v : Val}
    (hpc : m.pc = P) (hsub : Sub code P [.Mov (.Reg .RAX) s]) (hr : read st m s = some (encode v)) (hb : Bnd v) :
    Res st code m P [.Mov (.Reg .RAX) s] sp (.val v) := by
  simp only [sub_cons, sub_nil] at hsub
  have s1 := step_mov_reg (st := st) (m := m) (by rw [hpc]; exact hsub.1) hr
  exact ⟨1, _, le_refl _, .one s1, by simp [hpc], by simp, fun r h1 _ _ => by simp [h1], fun a _ => by simp, hb⟩

theorem big_lit : ((1073741824 : ML.int) * 1073741824).toInt = 2 ^ 60 := by decide

theorem nat_res {st : Config} {code : List instr} {m : Machine} {P : Nat} {n : ML.int} {k : Nat}
    (hk' : n.toInt = k) (hpc : m.pc = P) (hsub : Sub code P (Codegen.nat_const n)) :
    Res st code m P (Codegen.nat_const n) 0 (.val (.nat k)) := by
  have hk := ML.int.toInt_lt n
  have hb : Bnd (.nat k) := by simp only [Bnd, maxNat_eq]; omega
  unfold Codegen.nat_const at hsub ⊢
  by_cases hsmall : n < (1073741824 : ML.int) * 1073741824
  · rw [if_pos hsmall] at hsub ⊢
    rw [ML.int.lt_def, big_lit, hk'] at hsmall
    refine res_mov hpc hsub ?_ hb
    rw [read_imm, encode_nat]; congr 1
    apply imm_nat
    have hm : ((2 : ML.int) * n).toInt = 2 * k := by
      rw [Proofs.CompilerCount.toInt_mul _ _ (by rw [Proofs.CompilerCount.toInt_lit 2 (by norm_num), hk']; omega),
        Proofs.CompilerCount.toInt_lit 2 (by norm_num), hk']; rfl
    rw [Proofs.CompilerCount.toInt_add _ _ (by rw [hm, Proofs.CompilerCount.one_toInt]; omega), hm,
      Proofs.CompilerCount.one_toInt]; push_cast; rfl
  · rw [if_neg hsmall] at hsub ⊢
    simp only [sub_cons, sub_nil] at hsub
    obtain ⟨c0, c1, c2, -⟩ := hsub
    rw [← hpc] at c0
    have s1 := step_mov_reg (st := st) c0 (read_imm n)
    have c1' : code[(X86.next (setReg m .RAX (imm n))).pc]? = some (.Add (.Reg .RAX) (.Reg .RAX)) := by
      simpa [hpc] using c1
    have s2 := step_add (st := st) c1' (read_reg .RAX)
    have c2' : code[(X86.next (setReg { X86.next (setReg m .RAX (imm n)) with
        flags := addFlags ((X86.next (setReg m .RAX (imm n))).regs .RAX) ((X86.next (setReg m .RAX (imm n))).regs .RAX) }
        .RAX ((X86.next (setReg m .RAX (imm n))).regs .RAX + (X86.next (setReg m .RAX (imm n))).regs .RAX))).pc]? =
        some (.Add (.Reg .RAX) (.Imm 1)) := by simpa [hpc] using c2
    have s3 := step_add (st := st) c2' (read_imm 1)
    have hi : imm n = BitVec.ofNat 64 k := imm_nat _ _ hk'
    refine ⟨3, _, le_refl _, .step s1 (.step s2 (.one s3)), by simp [hpc], ?_, fun r h1 _ _ => by simp [h1],
      fun a _ => by simp, hb⟩
    simp only [next_regs, setReg_same, hi, imm_lit 1 (by norm_num), ofNat_add, encode_nat]; congr 1; omega

/-- A base value's word. -/
theorem rel_encode (Ψ : Heap) {v : Val} (hb : Bnd v) (hv : ∀ env x b, v ≠ .clo env x b)
    (hv' : ∀ env defs f, v ≠ .recClo env defs f) : Rel Ψ v (encode v) := by
  cases v with
  | nat n => exact ⟨hb, rfl⟩
  | bool b => rfl
  | unit => rfl
  | clo env x b => exact absurd rfl (hv env x b)
  | recClo env defs f => exact absurd rfl (hv' env defs f)

/-- Code computing a base value into `rax` (touching only `rax`, `rcx`, `rdx`) does what `Out` asks. -/
theorem out_of_res {g : G} {Ψ : Heap} {m : Machine} {P : Nat} {c : List instr} {sp R d A n : Nat} {v : Val}
    (h : Res g.st g.code m P c 0 (.val v)) (hv : ∀ env x b, v ≠ .clo env x b)
    (hv' : ∀ env defs f, v ≠ .recClo env defs f) (hheap : HeapOK g Ψ m.mem R)
    (hrsi : m.regs .RSI = BitVec.ofNat 64 R) (hR : R ≤ g.st.hhi.toNat) (hA : R - g.st.hlo.toNat ≤ (8 * g.N + 16) * A) :
    Out g Ψ m P c sp R d A n ⟨.val v, 0, 0⟩ := by
  obtain ⟨k, m', -, hs, hpc, hrax, hregs, hmem, hb⟩ := h
  have hmem' : m'.mem = m.mem := funext fun a => hmem a (Nat.zero_le _)
  left
  refine ⟨k, m', Ψ, R, hs, hpc, by rw [hrax]; exact rel_encode Ψ hb hv hv', grows_refl Ψ, by rw [hmem']; exact hheap,
    le_refl _, hR, by simpa using hA, ?_, hregs _ (by decide) (by decide) (by decide),
    hregs _ (by decide) (by decide) (by decide), hregs _ (by decide) (by decide) (by decide),
    fun a _ _ => by rw [hmem'], fun a _ _ => by rw [hmem']⟩
  rw [hregs _ (by decide) (by decide) (by decide), hrsi]

/-! ## The simulation statement -/

/-- For budget `n`: the code of every well-typed expression, converted with locals `L` and captured
`C` (its new codes among the program's), does in a matching frame what `exec` says. -/
def SimAt (g : G) (n : Nat) : Prop :=
  ∀ Γ e t, HasType Γ e t → ∀ env, EnvType env Γ → ∀ (L C : List String) (cs : List Closure.code),
    (cc L C cs e).2 <+: g.codes → (∀ y ∈ Closure.fv e, y ∈ L ∨ y ∈ C) →
    Proofs.CompilerBound.Bnd g.N (cc L C cs e).1 →
    ∀ names next out n' Ψ (m : Machine) sp R d A, Codegen.gen names next (cc L C cs e).1 = .Ok (out, n') →
    Ctx g Ψ env L C names sp m R → Sub g.code m.pc out → m.pc + out.length < g.code.length →
    g.st.lo.toNat + 8 * Proofs.CompilerBound.dep (cc L C cs e).1 ≤ sp →
    names.length + Proofs.CompilerBound.dep (cc L C cs e).1 ≤ g.N + 2 →
    g.st.base.toNat - (sp + 8 * names.length) ≤ (8 * g.N + 24) * d →
    R - g.st.hlo.toNat ≤ (8 * g.N + 16) * A →
    Out g Ψ m m.pc out sp R d A n (exec n env e)

/-! ## Runs -/

theorem run_stop {st : Config} {code : List instr} : ∀ (n : Nat) (m : Machine) (s : Status), run st code n m = s →
    s ≠ .running → ∀ f, run st code (n + f) m = s
  | 0, m, s, h, hs, _ => by simp [run] at h; exact absurd h.symm hs
  | n + 1, m, s, h, hs, f => by
    rw [show n + 1 + f = (n + f) + 1 by omega, run]
    rw [run] at h
    cases hst : X86.step st code m with
    | inl m' => rw [hst] at h; simp only at h ⊢; exact run_stop n m' s h hs f
    | inr s' => rw [hst] at h; simpa using h

theorem run_running {st : Config} {code : List instr} {n f : Nat} {m : Machine}
    (h : run st code (n + f) m = .running) : run st code n m = .running := by
  by_contra hc
  have := run_stop n m _ rfl hc f
  rw [h] at this; exact hc this.symm

/-- Before a run ends with `s`, it is still running. -/
theorem ends_run {st : Config} {code : List instr} {m : Machine} {k : Nat} {s : Status}
    (h : Ends st code m k s) (n : Nat) : run st code n m = .running ∨ run st code n m = s := by
  by_cases hr : run st code n m = .running
  · exact Or.inl hr
  · right
    have h1 := run_stop n m _ rfl hr k
    have h2 := h n
    rw [Nat.add_comm] at h2; rw [h1] at h2; exact h2

theorem oomC_mono {g : G} {d A : Nat} {r r' : Res} (h : OomC g d A r) (hd : r.depth ≤ r'.depth)
    (ha : r.allocs ≤ r'.allocs) : OomC g d A r' := by
  unfold OomC at *
  rcases h with h | h
  · left; exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by omega))
  · right; exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by omega))

/-- An `Out` whose run ends (error, timeout or out of memory) does not depend on the code's end. -/
theorem timeout_of_steps {g : G} {m m1 : Machine} {k n : Nat} {P : Prop}
    (hs : Steps g.st g.code k m m1)
    (h : run g.st g.code n m1 = .running ∨ (run g.st g.code n m1 = .failed 4 ∧ P)) :
    run g.st g.code n m = .running ∨ (run g.st g.code n m = .failed 4 ∧ P) := by
  have e := run_steps hs n
  rcases h with h | ⟨h, hp⟩
  · left; rw [h] at e; rw [Nat.add_comm] at e; exact run_running e
  · have hend : Ends g.st g.code m (k + n) (.failed 4) := fun f => by
      rw [Nat.add_assoc, run_steps hs]; exact run_stop n m1 _ h (by decide) f
    rcases ends_run hend n with h' | h'
    · exact Or.inl h'
    · exact Or.inr ⟨h', hp⟩

theorem timeout_of_ends {g : G} {m : Machine} {k n : Nat} {P : Prop}
    (h : Ends g.st g.code m k (.failed 4)) (hp : P) :
    run g.st g.code n m = .running ∨ (run g.st g.code n m = .failed 4 ∧ P) := by
  rcases ends_run h n with h' | h'
  · exact Or.inl h'
  · exact Or.inr ⟨h', hp⟩

/-- What `Out` says of a value, unfolded (used to continue after a piece of code). -/
def Post (g : G) (Ψ : Heap) (m : Machine) (P : Nat) (out : List instr) (sp R A : Nat) (r : Res) (v : Val)
    (k : Nat) (m' : Machine) (Ψ' : Heap) (R' : Nat) : Prop :=
  Steps g.st g.code k m m' ∧ m'.pc = P + out.length ∧ Rel Ψ' v (m'.regs .RAX) ∧
      Grows Ψ Ψ' ∧ HeapOK g Ψ' m'.mem R' ∧ R ≤ R' ∧ R' ≤ g.st.hhi.toNat ∧
      R' - g.st.hlo.toNat ≤ (8 * g.N + 16) * (A + r.allocs) ∧ m'.regs .RSI = BitVec.ofNat 64 R' ∧
      m'.regs .RSP = m.regs .RSP ∧ m'.regs .RDI = m.regs .RDI ∧ m'.regs .R8 = m.regs .R8 ∧
      (∀ a : BitVec 64, sp ≤ a.toNat → a.toNat < g.st.base.toNat → m'.mem a = m.mem a) ∧
      (∀ a : BitVec 64, g.st.hlo.toNat ≤ a.toNat → a.toNat < R → m'.mem a = m.mem a)

theorem out_val {g : G} {Ψ : Heap} {m : Machine} {P : Nat} {out : List instr} {sp R d A n : Nat} {r : Res} {v : Val}
    (hr : r.out = .val v) (h : Out g Ψ m P out sp R d A n r) :
    (∃ k m' Ψ' R', Post g Ψ m P out sp R A r v k m' Ψ' R') ∨ (∃ k, Ends g.st g.code m k (.failed 4) ∧ OomC g d A r) := by
  unfold Out at h; rw [hr] at h; exact h

theorem out_of_post {g : G} {Ψ : Heap} {m : Machine} {P : Nat} {out : List instr} {sp R d A n : Nat} {r : Res}
    {v : Val} (hr : r.out = .val v) {k : Nat} {m' : Machine} {Ψ' : Heap} {R' : Nat}
    (h : Post g Ψ m P out sp R A r v k m' Ψ' R') : Out g Ψ m P out sp R d A n r := by
  unfold Out; rw [hr]; exact Or.inl ⟨k, m', Ψ', R', h⟩

/-- Out of memory, whatever the result. -/
theorem out_oom {g : G} {Ψ : Heap} {m : Machine} {P : Nat} {out : List instr} {sp R d A n : Nat} {r : Res} {k : Nat}
    (he : Ends g.st g.code m k (.failed 4)) (ho : OomC g d A r) (hw : r.out ≠ .wrong) :
    Out g Ψ m P out sp R d A n r := by
  unfold Out
  cases hr : r.out with
  | val v => exact Or.inr ⟨k, he, ho⟩
  | err e => exact ⟨k, Or.inr ⟨he, ho⟩⟩
  | timeout => exact timeout_of_ends he ho
  | wrong => exact absurd hr hw

/-- An outcome that is not a value, reached after some steps. -/
theorem out_after {g : G} {Ψ Ψ1 : Heap} {m m1 : Machine} {P P1 : Nat} {out out1 : List instr}
    {sp sp1 R R1 d A A1 n k : Nat} {r r1 : Res} (hs : Steps g.st g.code k m m1)
    (h : Out g Ψ1 m1 P1 out1 sp1 R1 d A1 n r1) (hne : ∀ v, r1.out ≠ .val v) (hout : r.out = r1.out)
    (hoom : OomC g d A1 r1 → OomC g d A r) : Out g Ψ m P out sp R d A n r := by
  unfold Out at h ⊢
  rw [hout]
  cases hr : r1.out with
  | val v => exact absurd hr (hne v)
  | err e =>
    rw [hr] at h; obtain ⟨k1, h1 | ⟨h1, ho⟩⟩ := h
    · exact ⟨k + k1, Or.inl (Ends.steps hs h1)⟩
    · exact ⟨k + k1, Or.inr ⟨Ends.steps hs h1, hoom ho⟩⟩
  | timeout =>
    rw [hr] at h
    rcases timeout_of_steps hs h with h' | ⟨h', ho⟩
    · exact Or.inl h'
    · exact Or.inr ⟨h', hoom ho⟩
  | wrong => rw [hr] at h; exact h.elim

theorem post_trans {g : G} {Ψ Ψ1 Ψ2 : Heap} {m m1 m2 : Machine} {P : Nat} {ca rest : List instr}
    {sp R R1 R2 A k1 k2 : Nat} {r1 r2 r : Res} {v u : Val}
    (h1 : Post g Ψ m P ca sp R A r1 v k1 m1 Ψ1 R1)
    (h2 : Post g Ψ1 m1 (P + ca.length) rest sp R1 (A + r1.allocs) r2 u k2 m2 Ψ2 R2)
    (ha : r.allocs = r1.allocs + r2.allocs) :
    Post g Ψ m P (ca ++ rest) sp R A r u (k1 + k2) m2 Ψ2 R2 := by
  obtain ⟨s1, p1, -, g1, -, l1, -, -, -, sp1, di1, r81, st1, hp1⟩ := h1
  obtain ⟨s2, p2, rv, g2, hh, l2, u2, a2, si2, sp2, di2, r82, st2, hp2⟩ := h2
  refine ⟨s1.trans s2, by rw [p2, List.length_append, Nat.add_assoc], rv, grows_trans g1 g2, hh, by omega, u2, by rw [ha, ← Nat.add_assoc]; exact a2, si2,
    sp2.trans sp1, di2.trans di1, r82.trans r81, fun a h h' => (st2 a h h').trans (st1 a h h'),
    fun a h h' => (hp2 a h (by omega)).trans (hp1 a h h')⟩

theorem oomC_bind {g : G} {d A : Nat} {r1 r2 r : Res} (h : OomC g d (A + r1.allocs) r2)
    (hd : r2.depth ≤ r.depth) (ha : r1.allocs + r2.allocs ≤ r.allocs) : OomC g d A r := by
  unfold OomC at *
  rcases h with h | h
  · left; exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by omega))
  · right; exact lt_of_lt_of_le h (Nat.mul_le_mul_left _ (by omega))

/-- Code `ca` then code `rest`, for `r1` then (on a value) `f`. -/
theorem out_bind {g : G} {Ψ : Heap} {m : Machine} {P : Nat} {ca rest : List instr} {sp R d A n : Nat}
    {r1 : Res} {f : Val → Res} (hw : (r1.bind f).out ≠ .wrong)
    (h1 : Out g Ψ m P ca sp R d A n r1)
    (h2 : ∀ v k m1 Ψ1 R1, r1.out = .val v → Post g Ψ m P ca sp R A r1 v k m1 Ψ1 R1 →
      Out g Ψ1 m1 (P + ca.length) rest sp R1 d (A + r1.allocs) n (f v)) :
    Out g Ψ m P (ca ++ rest) sp R d A n (r1.bind f) := by
  cases hr : r1.out with
  | val v =>
    have hb : r1.bind f = ⟨(f v).out, r1.allocs + (f v).allocs, max r1.depth (f v).depth⟩ := by
      simp [Res.bind, hr]
    rw [hb] at hw ⊢
    rcases out_val hr h1 with ⟨k1, m1, Ψ1, R1, hp⟩ | ⟨k1, he, ho⟩
    · have h2' := h2 v k1 m1 Ψ1 R1 hr hp
      cases hr2 : (f v).out with
      | val u =>
        rcases out_val hr2 h2' with ⟨k2, m2, Ψ2, R2, hp2⟩ | ⟨k2, he2, ho2⟩
        · exact out_of_post (by simpa using hr2) (post_trans hp hp2 rfl)
        · exact out_oom (Ends.steps hp.1 he2) (oomC_bind ho2 (le_max_right _ _) (le_refl _)) (by simp [hr2])
      | _ =>
        exact out_after hp.1 h2' (by simp [hr2]) (by simp [hr2])
          (fun ho => oomC_bind ho (le_max_right _ _) (le_refl _))
    · exact out_oom he (oomC_mono ho (le_max_left _ _) (by simp only; omega)) hw
  | _ =>
    have hb : r1.bind f = ⟨r1.out, r1.allocs, r1.depth⟩ := by simp [Res.bind, hr]
    rw [hb]
    exact out_after (.refl m) h1 (by simp [hr]) rfl id

end Proofs.CompilerSim
