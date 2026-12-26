import OMAReductions.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R13.H1.R1.H3.R1.H1`

We prove that for every polynomial `p : Polynomial ℕ` and every polynomial-time verifier
`R : List Bool × List Bool → Bool`, the prefix-extension verifier
`(u, suf) ↦ decide ((pref ++ suf).length ≤ p.eval (delimit x ++ y).length) && R (delimit x ++ y, pref ++ suf)`
(where `undelimit` extracts `(x, y, pref)` from `u`, returning `false` on malformed `u`) is
computable in polynomial time (`IsPolyTime`).

We construct an explicit `FinTM2` machine `extTM p MR` that:
1. Decodes `bitEncode (u, suf)` into `u` and `suf.reverse`.
2. Runs three `undelimit` scans on `u` to obtain `x.reverse`, `y.reverse`, and `pref.reverse`.
3. Builds `z := delimit x ++ y` alongside unary `n := z.length` in a single linear pass, and
   concatenates `suf.reverse ++ pref.reverse = (pref ++ suf).reverse`.
4. Computes `p.eval n` in unary using Horner's rule (`hornerAcc`).
5. Checks `(pref ++ suf).length ≤ p.eval n`; if satisfied, emits `bitEncode (z, pref ++ suf)` onto
   `MR.tm.k₀`, runs the lifted machine `MR.tm`, reads its Boolean output, drains all working
   stacks, and halts with the result.
-/

namespace OMA.PneNPR13H1R1H3R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1 (eval_mono_nat undelimit_length_le)

/- =========================================================================
   Section 1: Bitstring encoding and Horner polynomial helpers
   ========================================================================= -/

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih =>
    rw [bitEncode_list_cons]
    simp only [List.length_cons, ih]; omega

private lemma bitEncode_bool (b : Bool) : bitEncode b = [b] := rfl

private lemma bitEncode_pair (a b : List Bool) :
    bitEncode (a, b) = delimit (bitEncode a) ++ bitEncode b := rfl

private lemma bitEncode_pair_len (a b : List Bool) :
    (bitEncode (a, b)).length = 6 * a.length + 1 + 3 * b.length := by
  rw [bitEncode_pair, List.length_append, length_delimit, bitEncode_list_len, bitEncode_list_len]
  omega

private lemma delimit_bitEncode_cons (b : Bool) (t : List Bool) :
    delimit (bitEncode (b :: t)) =
    true :: true :: true :: b :: true :: false :: delimit (bitEncode t) := rfl

private lemma delimit_bitEncode_nil : delimit (bitEncode ([] : List Bool)) = [false] := rfl

private def hornerAcc (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAcc p n k * n + p.coeff (p.natDegree - k)

private lemma hornerAcc_eval (p : Polynomial ℕ) (n : ℕ) :
    ∀ k, k ≤ p.natDegree + 1 →
      hornerAcc p n k * n ^ (p.natDegree + 1 - k) +
        ∑ i ∈ Finset.range (p.natDegree + 1 - k), p.coeff i * n ^ i = p.eval n := by
  intro k
  induction k with
  | zero =>
    intro _
    simp only [hornerAcc, Nat.zero_mul, zero_add, Nat.sub_zero]
    rw [Polynomial.eval_eq_sum_range]
  | succ k ih =>
    intro hk
    have hlt : k ≤ p.natDegree := by omega
    have hsub : p.natDegree + 1 - k = (p.natDegree - k) + 1 := by omega
    have hsub1 : p.natDegree + 1 - (k + 1) = p.natDegree - k := by omega
    have hprev := ih (by omega)
    rw [hsub, Finset.sum_range_succ, pow_succ] at hprev
    rw [hornerAcc, hsub1]
    have : (hornerAcc p n k * n + p.coeff (p.natDegree - k)) * n ^ (p.natDegree - k) +
        ∑ i ∈ Finset.range (p.natDegree - k), p.coeff i * n ^ i =
        hornerAcc p n k * (n ^ (p.natDegree - k) * n) +
        (∑ i ∈ Finset.range (p.natDegree - k), p.coeff i * n ^ i +
          p.coeff (p.natDegree - k) * n ^ (p.natDegree - k)) := by ring
    rw [this]
    exact hprev

private lemma hornerAcc_full (p : Polynomial ℕ) (n : ℕ) :
    hornerAcc p n (p.natDegree + 1) = p.eval n := by
  have h := hornerAcc_eval p n (p.natDegree + 1) (le_refl _)
  simpa using h

private lemma hornerAcc_mono_n (p : Polynomial ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ∀ k, hornerAcc p n₁ k ≤ hornerAcc p n₂ k
  | 0 => le_refl 0
  | k + 1 =>
    Nat.add_le_add_right (Nat.mul_le_mul (hornerAcc_mono_n p h k) h) _

private lemma hornerAcc_le_eval_succ (p : Polynomial ℕ) (n k : ℕ) (hk : k ≤ p.natDegree + 1) :
    hornerAcc p n k ≤ p.eval (n + 1) := by
  have hmono : ∀ j₁ j₂, j₁ ≤ j₂ → hornerAcc p (n + 1) j₁ ≤ hornerAcc p (n + 1) j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ih =>
      have h1 : hornerAcc p (n + 1) m ≤ hornerAcc p (n + 1) m * (n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      exact ih.trans (h1.trans (Nat.le_add_right _ _))
  calc hornerAcc p n k ≤ hornerAcc p (n + 1) k := hornerAcc_mono_n p (Nat.le_succ n) k
    _ ≤ hornerAcc p (n + 1) (p.natDegree + 1) := hmono k (p.natDegree + 1) hk
    _ = p.eval (n + 1) := hornerAcc_full p (n + 1)

private def extSpec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (us : List Bool × List Bool) : Bool :=
  match undelimit us.1 with
  | none => false
  | some (x, r1) =>
    match undelimit r1 with
    | none => false
    | some (y, r2) =>
      match undelimit r2 with
      | none => false
      | some (pref, _) =>
        decide ((pref ++ us.2).length ≤ p.eval (delimit x ++ y).length) &&
        R (delimit x ++ y, pref ++ us.2)

/- =========================================================================
   Section 2: `FinTM2` computing `extSpec p R`
   ========================================================================= -/

private inductive EPK
  | inp | sufStk | xStk | yStk | prefStk | zStk | nStk | pStk | tmp1 | tmp2 | out
  deriving DecidableEq

private instance : Fintype EPK where
  elems := {.inp, .sufStk, .xStk, .yStk, .prefStk, .zStk, .nStk, .pStk, .tmp1, .tmp2, .out}
  complete := by intro x; cases x <;> simp

private structure EPreStks where
  inp : List Bool := []
  sufStk : List Bool := []
  xStk : List Bool := []
  yStk : List Bool := []
  prefStk : List Bool := []
  zStk : List Bool := []
  nStk : List Bool := []
  pStk : List Bool := []
  tmp1 : List Bool := []
  tmp2 : List Bool := []
  out : List Bool := []

private def EPreStks.get (st : EPreStks) : EPK → List Bool
  | .inp => st.inp | .sufStk => st.sufStk | .xStk => st.xStk | .yStk => st.yStk
  | .prefStk => st.prefStk | .zStk => st.zStk | .nStk => st.nStk | .pStk => st.pStk
  | .tmp1 => st.tmp1 | .tmp2 => st.tmp2 | .out => st.out

private def EPreStks.set (st : EPreStks) (k : EPK) (v : List Bool) : EPreStks :=
  match k with
  | .inp => { st with inp := v }
  | .sufStk => { st with sufStk := v }
  | .xStk => { st with xStk := v }
  | .yStk => { st with yStk := v }
  | .prefStk => { st with prefStk := v }
  | .zStk => { st with zStk := v }
  | .nStk => { st with nStk := v }
  | .pStk => { st with pStk := v }
  | .tmp1 => { st with tmp1 := v }
  | .tmp2 => { st with tmp2 := v }
  | .out => { st with out := v }

@[simp] private lemma EPreStks.get_set_self (st : EPreStks) (k : EPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma EPreStks.get_set_ne (st : EPreStks) {k₁ k₂ : EPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma EPreStks.set_set_self (st : EPreStks) (k : EPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private def EPreStks.totalLen (st : EPreStks) : ℕ :=
  st.inp.length + st.sufStk.length + st.xStk.length + st.yStk.length +
  st.prefStk.length + st.zStk.length + st.nStk.length + st.pStk.length +
  st.tmp1.length + st.tmp2.length

private def epkOfFin : Fin 10 → EPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .sufStk | ⟨2, _⟩ => .xStk | ⟨3, _⟩ => .yStk
  | ⟨4, _⟩ => .prefStk | ⟨5, _⟩ => .zStk | ⟨6, _⟩ => .nStk | ⟨7, _⟩ => .pStk
  | ⟨8, _⟩ => .tmp1 | ⟨9, _⟩ => .tmp2

private inductive ELab (d : ℕ)
  | decodeU | decodeSuf | revU
  | parseX | parseY | parsePref
  | buildZY | buildZX | revSuf | appendSuf
  | hAdd (j : Fin (d + 1))
  | hMulMove (j : Fin d) | hMulOuter (j : Fin d) | hMulCopy (j : Fin d) | hMulRest (j : Fin d)
  | checkWLen | restW | revZ | emitMRW | emitMRX | afterMR
  | drainAll (res : Bool) (idx : Fin 10)
  deriving DecidableEq

private def eLabEquiv (d : ℕ) :
    ELab d ≃ Fin 16 ⊕ Fin (d + 1) ⊕ (Fin 4 × Fin d) ⊕ (Bool × Fin 10) where
  toFun
    | .decodeU => .inl 0 | .decodeSuf => .inl 1 | .revU => .inl 2
    | .parseX => .inl 3 | .parseY => .inl 4 | .parsePref => .inl 5
    | .buildZY => .inl 6 | .buildZX => .inl 7 | .revSuf => .inl 8 | .appendSuf => .inl 9
    | .checkWLen => .inl 10 | .restW => .inl 11 | .revZ => .inl 12
    | .emitMRW => .inl 13 | .emitMRX => .inl 14 | .afterMR => .inl 15
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (.inl (0, j)))
    | .hMulOuter j => .inr (.inr (.inl (1, j)))
    | .hMulCopy j => .inr (.inr (.inl (2, j)))
    | .hMulRest j => .inr (.inr (.inl (3, j)))
    | .drainAll b i => .inr (.inr (.inr (b, i)))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeU | 1 => .decodeSuf | 2 => .revU
      | 3 => .parseX | 4 => .parseY | 5 => .parsePref
      | 6 => .buildZY | 7 => .buildZX | 8 => .revSuf | 9 => .appendSuf
      | 10 => .checkWLen | 11 => .restW | 12 => .revZ
      | 13 => .emitMRW | 14 => .emitMRX | _ => .afterMR
    | .inr (.inl j) => .hAdd j
    | .inr (.inr (.inl (i, j))) =>
      match i.val with
      | 0 => .hMulMove j | 1 => .hMulOuter j | 2 => .hMulCopy j | _ => .hMulRest j
    | .inr (.inr (.inr (b, i))) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | j | ⟨a, j⟩ | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeELab (d : ℕ) : Fintype (ELab d) :=
  Fintype.ofEquiv _ (eLabEquiv d).symm

section ExtMachine

variable (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
variable (MR : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode R)

local instance : DecidableEq MR.tm.K := MR.tm.kDecidableEq
local instance : Fintype MR.tm.K := MR.tm.kFin
local instance : Fintype MR.tm.Λ := MR.tm.ΛFin
local instance : Fintype MR.tm.σ := MR.tm.σFin
local instance : Fintype (MR.tm.Γ MR.tm.k₀) := MR.tm.Γk₀Fin

private abbrev EK := EPK ⊕ MR.tm.K

private abbrev EΓ : EK MR → Type
  | .inl _ => Bool
  | .inr k => MR.tm.Γ k

private abbrev EΛ := ELab p.natDegree ⊕ MR.tm.Λ

private abbrev Eσ := Option Bool ⊕ MR.tm.σ

private def eOpt (v : Eσ MR) : Option Bool :=
  match v with
  | .inl o => o
  | .inr _ => none

private def liftMRStmt :
    TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ → TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR)
  | .push k f q =>
      .push (.inr k) (fun v => match v with | .inr s => f s | .inl _ => f MR.tm.initialState)
        (liftMRStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMRStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v with | .inr s => .inr (f s o) | _ => v)
        (liftMRStmt q)
  | .load f q =>
      .load (fun v => match v with | .inr s => .inr (f s) | _ => v) (liftMRStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v with | .inr s => f s | _ => false)
        (liftMRStmt q₁) (liftMRStmt q₂)
  | .goto f =>
      .goto (fun v => match v with | .inr s => .inr (f s) | _ => .inr MR.tm.main)
  | .halt =>
      .load (fun _ => .inl none) (.goto fun _ => .inl .afterMR)

private def pushTruesE (k : EPK) : ℕ →
    TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR) → TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR)
  | 0, q => q
  | n + 1, q => .push (.inl k) (fun _ => true) (pushTruesE k n q)

open Turing.TM2.Stmt in
private def extProg : EΛ p MR → TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR)
  | .inr l => liftMRStmt p MR (MR.tm.m l)
  -- Phase 0: decode `bitEncode (u, suf) = delimit (bitEncode u) ++ bitEncode suf`
  | .inl .decodeU =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).getD false)
      (pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ o => .inl o) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .decodeU))
      (load (fun _ => .inl none) (goto fun _ => .inl .decodeSuf))
  | .inl .decodeSuf =>
    peek (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (pop (.inl .inp) (fun _ _ => .inl none) <|
       pop (.inl .inp) (fun _ o => .inl o) <|
       pop (.inl .inp) (fun v _ => v) <|
       push (.inl .sufStk) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .decodeSuf))
      (load (fun _ => .inl none) (goto fun _ => .inl .revU))
  | .inl .revU =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .inp) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revU))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseX))
  -- Phase 1: three `undelimit` scans extracting `x.reverse`, `y.reverse`, `pref.reverse`
  | .inl .parseX =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (branch (fun v => (eOpt MR v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (eOpt MR v).isSome)
           (push (.inl .xStk) (fun v => (eOpt MR v).getD false) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parseX))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .parseY)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .parseY =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (branch (fun v => (eOpt MR v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (eOpt MR v).isSome)
           (push (.inl .yStk) (fun v => (eOpt MR v).getD false) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parseY))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .parsePref)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .parsePref =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (branch (fun v => (eOpt MR v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (eOpt MR v).isSome)
           (push (.inl .prefStk) (fun v => (eOpt MR v).getD false) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parsePref))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .buildZY)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  -- Phase 2: build `zStk = delimit x ++ y`, `nStk = 1^|z|`, and `prefStk = (pref ++ suf).reverse`
  | .inl .buildZY =>
    pop (.inl .yStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .zStk) (fun v => (eOpt MR v).getD false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildZY))
      (push (.inl .zStk) (fun _ => false) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildZX))
  | .inl .buildZX =>
    pop (.inl .xStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .zStk) (fun v => (eOpt MR v).getD false) <|
       push (.inl .zStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .buildZX))
      (load (fun _ => .inl none) (goto fun _ => .inl .revSuf))
  | .inl .revSuf =>
    pop (.inl .sufStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revSuf))
      (load (fun _ => .inl none) (goto fun _ => .inl .appendSuf))
  | .inl .appendSuf =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .prefStk) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .appendSuf))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 3: unary Horner evaluation of `p.eval |z|` onto `pStk`
  | .inl (.hAdd j) =>
    pushTruesE p MR .pStk (p.coeff (p.natDegree - j.val)) <|
    if h : j.val < p.natDegree then
      goto fun _ => .inl (.hMulMove ⟨j.val, h⟩)
    else
      goto fun _ => .inl .checkWLen
  | .inl (.hMulMove j) =>
    pop (.inl .pStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp1) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulMove j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter j)))
  | .inl (.hMulOuter j) =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd ⟨j.val + 1, by omega⟩)))
  | .inl (.hMulCopy j) =>
    pop (.inl .nStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp2) (fun _ => true) <|
       push (.inl .pStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest j)))
  | .inl (.hMulRest j) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter j)))
  -- Phase 4: check `|pref ++ suf| ≤ p.eval |z|`, emit `bitEncode (z, pref ++ suf)`, run `MR`
  | .inl .checkWLen =>
    pop (.inl .prefStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       pop (.inl .pStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt MR v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .checkWLen))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .restW))
  | .inl .restW =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .prefStk) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restW))
      (load (fun _ => .inl none) (goto fun _ => .inl .revZ))
  | .inl .revZ =>
    pop (.inl .zStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revZ))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitMRW))
  | .inl .emitMRW =>
    pop (.inl .prefStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((eOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMRW))
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMRX))
  | .inl .emitMRX =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((eOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitMRX))
      (load (fun _ => .inr MR.tm.initialState) (goto fun _ => .inr MR.tm.main))
  | .inl .afterMR =>
    pop (.inr MR.tm.k₁) (fun _ o => .inl (o.map MR.outputAlphabet.toFun)) <|
    branch (fun v => (eOpt MR v).getD false)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  -- Phase 5: drain all 10 working stacks and halt with output `res`
  | .inl (.drainAll res idx) =>
    pop (.inl (epkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 9 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private def extTM : FinTM2 where
  K := EK MR
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := EΓ MR
  Λ := EΛ p MR
  main := .inl .decodeU
  σ := Eσ MR
  initialState := .inl none
  m := extProg p MR

private abbrev ECfg := TM2.Cfg (EΓ MR) (EΛ p MR) (Eσ MR)

private def mkEStk (st : EPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    ∀ k : EK MR, List (EΓ MR k)
  | .inl k => st.get k
  | .inr k => sm k

private def empMR : ∀ k : MR.tm.K, List (MR.tm.Γ k) := fun _ => []

private def mkECfg (l : Option (EΛ p MR)) (v : Eσ MR) (st : EPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) : ECfg p MR :=
  ⟨l, v, mkEStk MR st sm⟩

@[simp] private lemma mkEStk_inl (st : EPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : EPK) : mkEStk MR st sm (.inl k) = st.get k := rfl

@[simp] private lemma mkEStk_inr (st : EPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : MR.tm.K) : mkEStk MR st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkEStk_inl (st : EPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : EPK) (val : List Bool) :
    Function.update (mkEStk MR st sm) (.inl k) val = mkEStk MR (st.set k val) sm := by
  funext j
  rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkEStk_inr (st : EPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : MR.tm.K) (val : List (MR.tm.Γ k)) :
    Function.update (mkEStk MR st sm) (.inr k) val =
    mkEStk MR st (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq sm k val) := by
  funext j
  rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def eStepIter (t : ℕ) (cfg : ECfg p MR) : Option (ECfg p MR) :=
  (fun o => Option.bind o (TM2.step (extProg p MR)))^[t] (some cfg)

private lemma eStepIter_succ (t : ℕ) (cfg cfg' : ECfg p MR)
    (h : TM2.step (extProg p MR) cfg = some cfg') :
    eStepIter p MR (t + 1) cfg = eStepIter p MR t cfg' := by
  unfold eStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma eStepIter_add (t1 t2 : ℕ) (cfg cfg1 : ECfg p MR)
    (h : eStepIter p MR t1 cfg = some cfg1) :
    eStepIter p MR (t1 + t2) cfg = eStepIter p MR t2 cfg1 := by
  unfold eStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma eStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : ECfg p MR} {res : Option (ECfg p MR)}
    (h1 : eStepIter p MR t1 cfg = some cfg1) (h2 : eStepIter p MR t2 cfg1 = res) :
    eStepIter p MR (t1 + t2) cfg = res := by
  rw [eStepIter_add p MR t1 t2 cfg cfg1 h1, h2]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesE (k : EPK) (n : ℕ)
    (q : TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR))
    (v : Eσ MR) (st : EPreStks) (sm : ∀ j : MR.tm.K, List (MR.tm.Γ j)) :
    TM2.stepAux (pushTruesE p MR k n q) v (mkEStk MR st sm) =
    TM2.stepAux q v (mkEStk MR (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesE, List.replicate_zero, List.nil_append]
    have hset : st.set k (st.get k) = st := by cases k <;> cases st <;> rfl
    rw [hset]
  | succ n ih =>
    simp only [pushTruesE, TM2.stepAux, mkEStk_inl, update_mkEStk_inl]
    rw [ih]
    simp only [EPreStks.get_set_self, EPreStks.set_set_self, replicate_true_append_cons]

/- Lifting `MR.tm` execution -/

private def liftMRCfg (st : EPreStks) (cfg : MR.tm.Cfg) : ECfg p MR :=
  match cfg.l with
  | some l => mkECfg p MR (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkECfg p MR (some (.inl .afterMR)) (.inl none) st cfg.stk

private lemma stepAux_liftMRStmt (st : EPreStks)
    (q : TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ)
    (v : MR.tm.σ) (S : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    TM2.stepAux (liftMRStmt p MR q) (.inr v) (mkEStk MR st S) =
    liftMRCfg p MR st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkEStk_inr, update_mkEStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkEStk_inr]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkEStk_inr, update_mkEStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (S k).tail =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f q ih =>
    simp only [liftMRStmt, TM2.stepAux]; exact ih (f v) S
  | branch f q₁ q₂ ih₁ ih₂ =>
    simp only [liftMRStmt, TM2.stepAux]
    cases f v
    · exact ih₂ v S
    · exact ih₁ v S
  | goto f => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkECfg]
  | halt => simp [liftMRStmt, TM2.stepAux, liftMRCfg, mkECfg]

private lemma run_MR_iter (st : EPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MR.tm.Cfg),
      (fun o => Option.bind o MR.tm.step)^[t] (some cfg) = some cfg' →
      eStepIter p MR t (liftMRCfg p MR st cfg) = some (liftMRCfg p MR st cfg') := by
  intro t
  induction t with
  | zero =>
    intro cfg cfg' h
    simp only [Function.iterate_zero_apply, Option.some.injEq] at h
    subst h; rfl
  | succ t ih =>
    intro cfg cfg' h
    have hnone : ∀ m, (fun o => Option.bind o MR.tm.step)^[m] none = none := by
      intro m; induction m with
      | zero => rfl
      | succ m ihm => rw [Function.iterate_succ_apply, Option.bind_none, ihm]
    simp only [Function.iterate_succ_apply, Option.bind_some] at h
    rcases cfg with ⟨l, v, S⟩
    cases l with
    | none =>
      have : MR.tm.step ⟨none, v, S⟩ = none := rfl
      rw [this, hnone] at h; cases h
    | some l =>
      cases hst : MR.tm.step ⟨some l, v, S⟩ with
      | none => rw [hst, hnone] at h; cases h
      | some cfg1 =>
        rw [hst] at h
        have hstep : TM2.step (extProg p MR) (liftMRCfg p MR st ⟨some l, v, S⟩) =
            some (liftMRCfg p MR st cfg1) := by
          simp only [liftMRCfg, TM2.step, extProg, mkECfg]
          rw [stepAux_liftMRStmt]
          change some (liftMRCfg p MR st (TM2.stepAux (MR.tm.m l) v S)) = _
          change some (TM2.stepAux (MR.tm.m l) v S) = some cfg1 at hst
          injection hst with hst
          rw [hst]; rfl
        rw [eStepIter_succ p MR t _ _ hstep]
        exact ih cfg1 cfg' h

/- =========================================================================
   Section 3: Phase-by-phase execution lemmas
   ========================================================================= -/

private lemma run_drainAll_step (res : Bool) (idx : Fin 10) (st : EPreStks) :
    eStepIter p MR ((st.get (epkOfFin idx)).length + 1)
      (mkECfg p MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
    some (if h : idx.val < 9 then
        mkECfg p MR (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
          (st.set (epkOfFin idx) []) (empMR MR)
      else
        mkECfg p MR none (.inl none)
          ((st.set (epkOfFin idx) []).set .out (res :: (st.set (epkOfFin idx) []).out))
          (empMR MR)) := by
  generalize hlen : (st.get (epkOfFin idx)).length = k
  induction k generalizing st with
  | zero =>
    have hnil : st.get (epkOfFin idx) = [] := List.eq_nil_of_length_eq_zero hlen
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, extProg, TM2.stepAux, eOpt, mkECfg, mkEStk_inl, hnil,
      List.head?_nil, Option.isSome_none, cond_false, update_mkEStk_inl, List.tail_nil]
    split_ifs with hi
    · simp only [TM2.stepAux]
    · simp only [TM2.stepAux, mkEStk_inl, update_mkEStk_inl, EPreStks.get]
  | succ k ih =>
    cases hs : st.get (epkOfFin idx) with
    | nil => simp [hs] at hlen
    | cons b t =>
      simp only [hs, List.length_cons, Nat.succ.injEq] at hlen
      rw [eStepIter_succ p MR (k + 1) _ (mkECfg p MR (some (.inl (.drainAll res idx)))
          (.inl none) (st.set (epkOfFin idx) t) (empMR MR))]
      · have hih := ih (st.set (epkOfFin idx) t) (by simp [hlen])
        simpa only [EPreStks.set_set_self] using hih
      · simp only [TM2.step, extProg, TM2.stepAux, eOpt, mkEStk_inl, hs,
          List.head?_cons, Option.isSome_some, cond_true, update_mkEStk_inl, List.tail_cons, mkECfg]

private lemma run_drainAll (res : Bool) (st : EPreStks) (hout : st.out = []) :
    eStepIter p MR (st.totalLen + 10)
      (mkECfg p MR (some (.inl (.drainAll res 0))) (.inl none) st (empMR MR)) =
    some (haltList (extTM p MR) (List.map (Equiv.refl Bool).invFun [res])) := by
  have stepAt : ∀ (i : Fin 10) (hi : i.val < 9) (s : EPreStks),
      eStepIter p MR ((s.get (epkOfFin i)).length + 1)
        (mkECfg p MR (some (.inl (.drainAll res i))) (.inl none) s (empMR MR)) =
      some (mkECfg p MR (some (.inl (.drainAll res ⟨i.val + 1, by omega⟩))) (.inl none)
        (s.set (epkOfFin i) []) (empMR MR)) := by
    intro i hi s
    have h := run_drainAll_step p MR res i s
    simp only [hi, ↓reduceDIte] at h
    exact h
  set s0 := st
  set s1 := s0.set .inp []
  set s2 := s1.set .sufStk []
  set s3 := s2.set .xStk []
  set s4 := s3.set .yStk []
  set s5 := s4.set .prefStk []
  set s6 := s5.set .zStk []
  set s7 := s6.set .nStk []
  set s8 := s7.set .pStk []
  set s9 := s8.set .tmp1 []
  have h0 := stepAt 0 (by decide) s0
  have h1 := stepAt 1 (by decide) s1
  have h2 := stepAt 2 (by decide) s2
  have h3 := stepAt 3 (by decide) s3
  have h4 := stepAt 4 (by decide) s4
  have h5 := stepAt 5 (by decide) s5
  have h6 := stepAt 6 (by decide) s6
  have h7 := stepAt 7 (by decide) s7
  have h8 := stepAt 8 (by decide) s8
  have h9 := run_drainAll_step p MR res 9 s9
  simp only [show ¬((9 : Fin 10).val < 9) by decide, ↓reduceDIte] at h9
  have a1 := eStepIter_trans p MR h0 h1
  have a2 := eStepIter_trans p MR a1 h2
  have a3 := eStepIter_trans p MR a2 h3
  have a4 := eStepIter_trans p MR a3 h4
  have a5 := eStepIter_trans p MR a4 h5
  have a6 := eStepIter_trans p MR a5 h6
  have a7 := eStepIter_trans p MR a6 h7
  have a8 := eStepIter_trans p MR a7 h8
  have a9 := eStepIter_trans p MR a8 h9
  have hsum :
      (s0.get (epkOfFin 0)).length + 1 + ((s1.get (epkOfFin 1)).length + 1) +
      ((s2.get (epkOfFin 2)).length + 1) + ((s3.get (epkOfFin 3)).length + 1) +
      ((s4.get (epkOfFin 4)).length + 1) + ((s5.get (epkOfFin 5)).length + 1) +
      ((s6.get (epkOfFin 6)).length + 1) + ((s7.get (epkOfFin 7)).length + 1) +
      ((s8.get (epkOfFin 8)).length + 1) + ((s9.get (epkOfFin 9)).length + 1) =
      st.totalLen + 10 := by
    simp only [s0, s1, s2, s3, s4, s5, s6, s7, s8, s9, epkOfFin,
      EPreStks.get, EPreStks.set, EPreStks.totalLen]
    omega
  rw [hsum] at a9
  rw [a9]
  congr 1
  dsimp only [mkECfg, haltList, extTM, mkEStk]
  congr 1
  funext k
  rcases k with k | k
  · cases k <;> (simp [s1, s2, s3, s4, s5, s6, s7, s8, s9, epkOfFin,
      EPreStks.get, EPreStks.set, hout]; try rfl)
  · simp [empMR]

/- Phase 0: Decoding `bitEncode (u, suf)` -/

private lemma run_decodeU (u suf : List Bool) :
    ∀ acc : List Bool,
      eStepIter p MR (u.length + 1)
        (mkECfg p MR (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode u) ++ bitEncode suf, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .decodeSuf)) (.inl none)
        { inp := bitEncode suf, tmp1 := u.reverse ++ acc } (empMR MR)) := by
  induction u with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      delimit_bitEncode_nil]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons, delimit_bitEncode_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode t) ++ bitEncode suf, tmp1 := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

private lemma run_decodeSuf (suf uRev : List Bool) :
    ∀ acc : List Bool,
      eStepIter p MR (suf.length + 1)
        (mkECfg p MR (some (.inl .decodeSuf)) (.inl none)
          { inp := bitEncode suf, sufStk := acc, tmp1 := uRev } (empMR MR)) =
      some (mkECfg p MR (some (.inl .revU)) (.inl none)
        { inp := [], sufStk := suf.reverse ++ acc, tmp1 := uRev } (empMR MR)) := by
  induction suf with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      bitEncode_list_nil]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons, bitEncode_list_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .decodeSuf)) (.inl none)
        { inp := bitEncode t, sufStk := b :: acc, tmp1 := uRev } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

private lemma run_revU (sufRev : List Bool) :
    ∀ l acc : List Bool,
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .revU)) (.inl none)
          { inp := acc, sufStk := sufRev, tmp1 := l } (empMR MR)) =
      some (mkECfg p MR (some (.inl .parseX)) (.inl none)
        { inp := l.reverse ++ acc, sufStk := sufRev } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .revU)) (.inl none)
        { inp := b :: acc, sufStk := sufRev, tmp1 := t } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

/- Phase 1: `undelimit` scans `parseX`, `parseY`, `parsePref` -/

private lemma run_parseX (sufRev : List Bool) :
    ∀ (u acc : List Bool),
      match undelimit u with
      | some (x, rest) =>
        eStepIter p MR (x.length + 1)
          (mkECfg p MR (some (.inl .parseX)) (.inl none)
            { inp := u, sufStk := sufRev, xStk := acc } (empMR MR)) =
        some (mkECfg p MR (some (.inl .parseY)) (.inl none)
          { inp := rest, sufStk := sufRev, xStk := x.reverse ++ acc } (empMR MR))
      | none =>
        ∃ t ≤ u.length + 1, ∃ u' acc' : List Bool,
          u'.length + acc'.length ≤ u.length + acc.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parseX)) (.inl none)
              { inp := u, sufStk := sufRev, xStk := acc } (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none)
            { inp := u', sufStk := sufRev, xStk := acc' } (empMR MR))
  | [], acc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, by simp, eStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | false :: rest, acc => by
    simp only [undelimit, List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | true :: [], acc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, by simp, eStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | true :: b :: rest, acc => by
    have hstep : TM2.step (extProg p MR)
        (mkECfg p MR (some (.inl .parseX)) (.inl none)
          { inp := true :: b :: rest, sufStk := sufRev, xStk := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .parseX)) (.inl none)
        { inp := rest, sufStk := sufRev, xStk := b :: acc } (empMR MR)) := by
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    have hrec := run_parseX sufRev rest (b :: acc)
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hrec; dsimp only at hrec
      obtain ⟨t, ht, u', acc', hlen, hrun⟩ := hrec
      refine ⟨t + 1, by simp; omega, u', acc', by simp at hlen ⊢; omega, ?_⟩
      rw [eStepIter_succ p MR t _ _ hstep]; exact hrun
    | some pair =>
      rw [hu] at hrec; simp only [Option.map_some] at hrec ⊢
      rw [List.length_cons, eStepIter_succ p MR (pair.1.length + 1) _ _ hstep, hrec]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseY (sufRev xRev : List Bool) :
    ∀ (u acc : List Bool),
      match undelimit u with
      | some (y, rest) =>
        eStepIter p MR (y.length + 1)
          (mkECfg p MR (some (.inl .parseY)) (.inl none)
            { inp := u, sufStk := sufRev, xStk := xRev, yStk := acc } (empMR MR)) =
        some (mkECfg p MR (some (.inl .parsePref)) (.inl none)
          { inp := rest, sufStk := sufRev, xStk := xRev, yStk := y.reverse ++ acc } (empMR MR))
      | none =>
        ∃ t ≤ u.length + 1, ∃ u' acc' : List Bool,
          u'.length + acc'.length ≤ u.length + acc.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parseY)) (.inl none)
              { inp := u, sufStk := sufRev, xStk := xRev, yStk := acc } (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none)
            { inp := u', sufStk := sufRev, xStk := xRev, yStk := acc' } (empMR MR))
  | [], acc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, by simp, eStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | false :: rest, acc => by
    simp only [undelimit, List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | true :: [], acc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, by simp, eStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | true :: b :: rest, acc => by
    have hstep : TM2.step (extProg p MR)
        (mkECfg p MR (some (.inl .parseY)) (.inl none)
          { inp := true :: b :: rest, sufStk := sufRev, xStk := xRev, yStk := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .parseY)) (.inl none)
        { inp := rest, sufStk := sufRev, xStk := xRev, yStk := b :: acc } (empMR MR)) := by
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    have hrec := run_parseY sufRev xRev rest (b :: acc)
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hrec; dsimp only at hrec
      obtain ⟨t, ht, u', acc', hlen, hrun⟩ := hrec
      refine ⟨t + 1, by simp; omega, u', acc', by simp at hlen ⊢; omega, ?_⟩
      rw [eStepIter_succ p MR t _ _ hstep]; exact hrun
    | some pair =>
      rw [hu] at hrec; simp only [Option.map_some] at hrec ⊢
      rw [List.length_cons, eStepIter_succ p MR (pair.1.length + 1) _ _ hstep, hrec]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parsePref (sufRev xRev yRev : List Bool) :
    ∀ (u acc : List Bool),
      match undelimit u with
      | some (pref, rest) =>
        eStepIter p MR (pref.length + 1)
          (mkECfg p MR (some (.inl .parsePref)) (.inl none)
            { inp := u, sufStk := sufRev, xStk := xRev, yStk := yRev, prefStk := acc } (empMR MR)) =
        some (mkECfg p MR (some (.inl .buildZY)) (.inl none)
          { inp := rest, sufStk := sufRev, xStk := xRev, yStk := yRev,
            prefStk := pref.reverse ++ acc } (empMR MR))
      | none =>
        ∃ t ≤ u.length + 1, ∃ u' acc' : List Bool,
          u'.length + acc'.length ≤ u.length + acc.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parsePref)) (.inl none)
              { inp := u, sufStk := sufRev, xStk := xRev, yStk := yRev, prefStk := acc } (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none)
            { inp := u', sufStk := sufRev, xStk := xRev, yStk := yRev, prefStk := acc' } (empMR MR))
  | [], acc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, by simp, eStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | false :: rest, acc => by
    simp only [undelimit, List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | true :: [], acc => by
    simp only [undelimit]
    refine ⟨1, by omega, [], acc, by simp, eStepIter_succ p MR 0 _ _ ?_⟩
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | true :: b :: rest, acc => by
    have hstep : TM2.step (extProg p MR)
        (mkECfg p MR (some (.inl .parsePref)) (.inl none)
          { inp := true :: b :: rest, sufStk := sufRev, xStk := xRev, yStk := yRev,
            prefStk := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .parsePref)) (.inl none)
        { inp := rest, sufStk := sufRev, xStk := xRev, yStk := yRev,
          prefStk := b :: acc } (empMR MR)) := by
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    have hrec := run_parsePref sufRev xRev yRev rest (b :: acc)
    simp only [undelimit]
    cases hu : undelimit rest with
    | none =>
      rw [hu] at hrec; dsimp only at hrec
      obtain ⟨t, ht, u', acc', hlen, hrun⟩ := hrec
      refine ⟨t + 1, by simp; omega, u', acc', by simp at hlen ⊢; omega, ?_⟩
      rw [eStepIter_succ p MR t _ _ hstep]; exact hrun
    | some pair =>
      rw [hu] at hrec; simp only [Option.map_some] at hrec ⊢
      rw [List.length_cons, eStepIter_succ p MR (pair.1.length + 1) _ _ hstep, hrec]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

/- Phase 2: Build `zStk = delimit x ++ y`, `nStk = 1^|z|`, `prefStk = (pref ++ suf).reverse` -/

private lemma run_buildZY (st : EPreStks) :
    ∀ (l zAcc : List Bool) (nAcc : ℕ),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .buildZY)) (.inl none)
          { st with yStk := l, zStk := zAcc, nStk := List.replicate nAcc true } (empMR MR)) =
      some (mkECfg p MR (some (.inl .buildZX)) (.inl none)
        { st with
          yStk := [], zStk := false :: (l.reverse ++ zAcc),
          nStk := List.replicate (l.length + nAcc + 1) true } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro zAcc nAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
      List.length_nil, zero_add]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
      List.replicate_succ]
  | cons b t ih =>
    intro zAcc nAcc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .buildZY)) (.inl none)
        { st with
          yStk := t, zStk := b :: zAcc,
          nStk := List.replicate (nAcc + 1) true } (empMR MR))]
    · rw [ih (b :: zAcc) (nAcc + 1)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
      congr 2; congr 1; congr 1; omega
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]

private lemma delimit_eq_foldl_reverse :
    ∀ (x tail : List Bool),
      x.reverse.foldl (fun acc b => true :: b :: acc) (false :: tail) = delimit x ++ tail := by
  intro x
  induction x with
  | nil => intro tail; rfl
  | cons b t ih =>
    intro tail
    simp only [List.reverse_cons, List.foldl_append, List.foldl_cons, List.foldl_nil,
      delimit, List.cons_append, ih]

private lemma run_buildZX (st : EPreStks) :
    ∀ (l zAcc : List Bool) (nAcc : ℕ),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .buildZX)) (.inl none)
          { st with xStk := l, zStk := zAcc, nStk := List.replicate nAcc true } (empMR MR)) =
      some (mkECfg p MR (some (.inl .revSuf)) (.inl none)
        { st with
          xStk := [], zStk := l.foldl (fun acc b => true :: b :: acc) zAcc,
          nStk := List.replicate (2 * l.length + nAcc) true } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro zAcc nAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.mul_zero, zero_add]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro zAcc nAcc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .buildZX)) (.inl none)
        { st with
          xStk := t, zStk := true :: b :: zAcc,
          nStk := List.replicate (nAcc + 2) true } (empMR MR))]
    · rw [ih (true :: b :: zAcc) (nAcc + 2)]
      simp only [List.foldl_cons]
      congr 2; congr 1; congr 1; omega
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]

private lemma run_revSuf (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .revSuf)) (.inl none)
          { st with sufStk := l, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .appendSuf)) (.inl none)
        { st with sufStk := [], tmp1 := l.reverse ++ acc } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .revSuf)) (.inl none)
        { st with sufStk := t, tmp1 := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

private lemma run_appendSuf (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .appendSuf)) (.inl none)
          { st with tmp1 := l, prefStk := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with tmp1 := [], prefStk := l.reverse ++ acc } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .appendSuf)) (.inl none)
        { st with tmp1 := t, prefStk := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

/- Phase 3: Unary Horner evaluation of `p.eval n` onto `pStk` -/

private lemma run_hMul (st : EPreStks) (n : ℕ) (j : Fin p.natDegree) (a : ℕ) :
    eStepIter p MR (a * (2 * n + 4) + 2)
      (mkECfg p MR (some (.inl (.hMulMove j))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate a true,
          tmp1 := [], tmp2 := [] } (empMR MR)) =
    some (mkECfg p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩))) (.inl none)
      { st with
        nStk := List.replicate n true, pStk := List.replicate (a * n) true,
        tmp1 := [], tmp2 := [] } (empMR MR)) := by
  have hMove : ∀ k r,
      eStepIter p MR (k + 1)
        (mkECfg p MR (some (.inl (.hMulMove j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate k true,
            tmp1 := List.replicate r true, tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := [],
          tmp1 := List.replicate (k + r) true, tmp2 := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine eStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    | succ k ih =>
      intro r
      rw [eStepIter_succ p MR (k + 1) _ (mkECfg p MR (some (.inl (.hMulMove j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate k true,
            tmp1 := List.replicate (r + 1) true, tmp2 := [] } (empMR MR))]
      · rw [ih (r + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
  have hCopy : ∀ m b t r,
      eStepIter p MR (m + 1)
        (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
          { st with
            nStk := List.replicate m true, pStk := List.replicate b true,
            tmp1 := List.replicate r true, tmp2 := List.replicate t true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
        { st with
          nStk := [], pStk := List.replicate (m + b) true,
          tmp1 := List.replicate r true, tmp2 := List.replicate (m + t) true } (empMR MR)) := by
    intro m; induction m with
    | zero =>
      intro b t r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine eStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    | succ m ih =>
      intro b t r
      rw [eStepIter_succ p MR (m + 1) _ (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
          { st with
            nStk := List.replicate m true, pStk := List.replicate (b + 1) true,
            tmp1 := List.replicate r true, tmp2 := List.replicate (t + 1) true } (empMR MR))]
      · rw [ih (b + 1) (t + 1) r]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
  have hRest : ∀ t m b r,
      eStepIter p MR (t + 1)
        (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
          { st with
            nStk := List.replicate m true, pStk := List.replicate b true,
            tmp1 := List.replicate r true, tmp2 := List.replicate t true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
        { st with
          nStk := List.replicate (t + m) true, pStk := List.replicate b true,
          tmp1 := List.replicate r true, tmp2 := [] } (empMR MR)) := by
    intro t; induction t with
    | zero =>
      intro m b r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine eStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    | succ t ih =>
      intro m b r
      rw [eStepIter_succ p MR (t + 1) _ (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
          { st with
            nStk := List.replicate (m + 1) true, pStk := List.replicate b true,
            tmp1 := List.replicate r true, tmp2 := List.replicate t true } (empMR MR))]
      · rw [ih (m + 1) b r]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
  have hOuter : ∀ r b,
      eStepIter p MR (r * (2 * n + 3) + 1)
        (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate b true,
            tmp1 := List.replicate r true, tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (r * n + b) true,
          tmp1 := [], tmp2 := [] } (empMR MR)) := by
    intro r; induction r with
    | zero =>
      intro b; simp only [Nat.zero_mul, zero_add]
      refine eStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    | succ r ih =>
      intro b
      have hst0 : TM2.step (extProg p MR)
          (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
            { st with
              nStk := List.replicate n true, pStk := List.replicate b true,
              tmp1 := List.replicate (r + 1) true, tmp2 := [] } (empMR MR)) =
        some (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate b true,
            tmp1 := List.replicate r true, tmp2 := [] } (empMR MR)) := by
        simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      have sc := hCopy n b 0 r; simp only [List.replicate_zero, add_zero] at sc
      have sr := hRest n 0 (n + b) r; simp only [List.replicate_zero, add_zero] at sr
      have s1 := eStepIter_succ p MR (n + 1) _ _ hst0; rw [sc] at s1
      have s2 := eStepIter_add p MR (n + 2) (n + 1) _ _ s1; rw [sr] at s2
      have s3 := eStepIter_add p MR _ (r * (2 * n + 3) + 1) _ _ s2; rw [ih (n + b)] at s3
      rw [show (r + 1) * (2 * n + 3) + 1 = n + 2 + (n + 1) + (r * (2 * n + 3) + 1) by ring]
      rw [show (r + 1) * n + b = r * n + (n + b) by ring]
      exact s3
  have s1 := hMove a 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hOuter a 0; simp only [List.replicate_zero, add_zero] at s2
  have s := eStepIter_add p MR (a + 1) (a * (2 * n + 3) + 1) _ _ s1; rw [s2] at s
  rw [show a * (2 * n + 4) + 2 = a + 1 + (a * (2 * n + 3) + 1) by ring]; exact s

private lemma run_hornerFrom (st : EPreStks) (n : ℕ) :
    ∀ rem, rem ≤ p.natDegree →
      let j := p.natDegree - rem
      ∃ t ≤ (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        eStepIter p MR t
          (mkECfg p MR (some (.inl (.hAdd ⟨j, by omega⟩))) (.inl none)
            { st with
              nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n j * n) true,
              tmp1 := [], tmp2 := [] } (empMR MR)) =
        some (mkECfg p MR (some (.inl .checkWLen)) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate (p.eval n) true,
            tmp1 := [], tmp2 := [] } (empMR MR)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_add, one_mul]
    refine ⟨1, by omega, ?_⟩
    refine eStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, extProg, mkECfg]
    rw [stepAux_pushTruesE]
    simp only [Nat.lt_irrefl, ↓reduceDIte, TM2.stepAux, EPreStks.get, EPreStks.set,
      ← List.replicate_add]
    have heq : p.coeff (p.natDegree - p.natDegree) + hornerAcc p n p.natDegree * n = p.eval n := by
      have hf := hornerAcc_full p n
      rw [hornerAcc] at hf
      omega
    rw [heq]
  | succ rem ih =>
    intro hrem
    set j := p.natDegree - (rem + 1)
    have hlt : j < p.natDegree := by omega
    have hj1 : j + 1 = p.natDegree - rem := by omega
    have hstep0 : TM2.step (extProg p MR)
        (mkECfg p MR (some (.inl (.hAdd ⟨j, by omega⟩))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n j * n) true,
            tmp1 := [], tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulMove ⟨j, hlt⟩))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n (j + 1)) true,
          tmp1 := [], tmp2 := [] } (empMR MR)) := by
      simp only [TM2.step, extProg, mkECfg]
      rw [stepAux_pushTruesE]
      simp only [hlt, ↓reduceDIte, TM2.stepAux, EPreStks.get, EPreStks.set,
        ← List.replicate_add]
      have heq : p.coeff (p.natDegree - j) + hornerAcc p n j * n = hornerAcc p n (j + 1) := by
        rw [hornerAcc]; omega
      rw [heq]
    have hmul := run_hMul p MR st n ⟨j, hlt⟩ (hornerAcc p n (j + 1))
    have hmul' : eStepIter p MR (hornerAcc p n (j + 1) * (2 * n + 4) + 2)
        (mkECfg p MR (some (.inl (.hMulMove ⟨j, hlt⟩))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n (j + 1)) true,
            tmp1 := [], tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hAdd ⟨p.natDegree - rem, by omega⟩))) (.inl none)
        { st with
          nStk := List.replicate n true,
          pStk := List.replicate (hornerAcc p n (p.natDegree - rem) * n) true,
          tmp1 := [], tmp2 := [] } (empMR MR)) := by
      simpa only [hj1] using hmul
    obtain ⟨trest, htrest, hrestRun⟩ := ih (by omega)
    have s1 := eStepIter_succ p MR (hornerAcc p n (j + 1) * (2 * n + 4) + 2) _ _ hstep0
    rw [hmul'] at s1
    have s2 := eStepIter_trans p MR s1 hrestRun
    have hacc_le : hornerAcc p n (j + 1) ≤ p.eval (n + 1) := hornerAcc_le_eval_succ p n (j + 1) (by omega)
    have hprod_le : hornerAcc p n (j + 1) * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) :=
      Nat.mul_le_mul_right _ hacc_le
    refine ⟨hornerAcc p n (j + 1) * (2 * n + 4) + 2 + 1 + trest, ?_, s2⟩
    have hring : (rem + 1 + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) =
        (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) + (p.eval (n + 1) * (2 * n + 4) + 3) := by ring
    omega

private lemma run_horner (st : EPreStks) (n : ℕ) :
    ∃ t ≤ (p.natDegree + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
      eStepIter p MR t
        (mkECfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
          { st with nStk := List.replicate n true, pStk := [], tmp1 := [], tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl .checkWLen)) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (p.eval n) true,
          tmp1 := [], tmp2 := [] } (empMR MR)) := by
  have h := run_hornerFrom p MR st n p.natDegree (le_refl _)
  simpa only [Nat.sub_self, hornerAcc, Nat.zero_mul, List.replicate_zero] using h

/- Phase 4: Check `|w| ≤ Pn`, restore `w`, reverse `z`, emit `MR` input, run `MR` -/

private lemma run_checkWLen_le (st : EPreStks) :
    ∀ (w acc : List Bool) (Pn : ℕ), w.length ≤ Pn →
      eStepIter p MR (w.length + 1)
        (mkECfg p MR (some (.inl .checkWLen)) (.inl none)
          { st with prefStk := w, pStk := List.replicate Pn true, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .restW)) (.inl none)
        { st with
          prefStk := [], pStk := List.replicate (Pn - w.length) true,
          tmp1 := w.reverse ++ acc } (empMR MR)) := by
  intro w
  induction w with
  | nil =>
    intro acc Pn _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc Pn hle
    cases Pn with
    | zero => simp at hle
    | succ Pn =>
      simp only [List.length_cons] at hle ⊢
      rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .checkWLen)) (.inl none)
          { st with prefStk := t, pStk := List.replicate Pn true, tmp1 := b :: acc } (empMR MR))]
      · rw [ih (b :: acc) Pn (by omega)]
        simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
          Nat.succ_sub_succ_eq_sub]
      · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]

private lemma run_checkWLen_gt (st : EPreStks) :
    ∀ (w acc : List Bool) (Pn : ℕ), Pn < w.length →
      ∃ w' acc' : List Bool,
        w'.length + acc'.length = w.length + acc.length ∧
        eStepIter p MR (Pn + 1)
          (mkECfg p MR (some (.inl .checkWLen)) (.inl none)
            { st with prefStk := w, pStk := List.replicate Pn true, tmp1 := acc } (empMR MR)) =
        some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none)
          { st with prefStk := w', pStk := [], tmp1 := acc' } (empMR MR)) := by
  intro w
  induction w with
  | nil => intro _ _ h; simp at h
  | cons b t ih =>
    intro acc Pn hgt
    cases Pn with
    | zero =>
      refine ⟨t, b :: acc, by simp; omega, ?_⟩
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      refine eStepIter_succ p MR 0 _ _ ?_
      simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    | succ Pn =>
      simp only [List.length_cons] at hgt
      obtain ⟨w', acc', hlen, hrec⟩ := ih (b :: acc) Pn (by omega)
      refine ⟨w', acc', by simp at hlen ⊢; omega, ?_⟩
      rw [eStepIter_succ p MR (Pn + 1) _ (mkECfg p MR (some (.inl .checkWLen)) (.inl none)
          { st with prefStk := t, pStk := List.replicate Pn true, tmp1 := b :: acc } (empMR MR))]
      · exact hrec
      · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]

private lemma run_restW (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .restW)) (.inl none)
          { st with tmp1 := l, prefStk := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .revZ)) (.inl none)
        { st with tmp1 := [], prefStk := l.reverse ++ acc } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .restW)) (.inl none)
        { st with tmp1 := t, prefStk := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

private lemma run_revZ (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .revZ)) (.inl none)
          { st with zStk := l, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .emitMRW)) (.inl none)
        { st with zStk := [], tmp1 := l.reverse ++ acc } (empMR MR)) := by
  intro l
  induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    rw [eStepIter_succ p MR (t.length + 1) _ (mkECfg p MR (some (.inl .revZ)) (.inl none)
        { st with zStk := t, tmp1 := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
    · simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]

private lemma run_emitMRW (st : EPreStks) :
    ∀ (l tail : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .emitMRW)) (.inl none)
          { st with prefStk := l }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
      some (mkECfg p MR (some (.inl .emitMRX)) (.inl none)
        { st with prefStk := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (false :: bitEncode l.reverse ++ tail)))) := by
  intro l
  induction l with
  | nil =>
    intro tail
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, bitEncode_list_nil,
      List.cons_append, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, mkEStk_inr,
      EPreStks.get, EPreStks.set, List.head?_nil, Option.isSome_none, cond_false,
      update_mkEStk_inl, update_mkEStk_inr, List.tail_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkEStk]
      by_cases h : j = MR.tm.k₀
      · subst h; simp [Function.update]
      · simp [Function.update, h]
  | cons b t ih =>
    intro tail
    rw [List.length_cons]
    have hstep : TM2.step (extProg p MR)
        (mkECfg p MR (some (.inl .emitMRW)) (.inl none)
          { st with prefStk := b :: t }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
      some (mkECfg p MR (some (.inl .emitMRW)) (.inl none)
        { st with prefStk := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (true :: b :: false :: tail)))) := by
      simp only [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, mkEStk_inr,
        EPreStks.get, EPreStks.set, List.head?_cons, Option.isSome_some, cond_true,
        Option.getD_some, update_mkEStk_inl, update_mkEStk_inr, List.tail_cons]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkEStk]
        by_cases h : j = MR.tm.k₀
        · subst h; simp [Function.update]
        · simp [Function.update, h]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hstep, ih (true :: b :: false :: tail)]
    have hbe : ∀ (a : List Bool),
        bitEncode (a ++ [b]) = bitEncode a ++ [true, b, false] := by
      intro a; induction a with
      | nil => rfl
      | cons x xs iha =>
        simp only [List.cons_append, bitEncode_list_cons, iha]
    rw [List.reverse_cons, hbe t.reverse]
    simp only [List.cons_append, List.append_assoc, List.nil_append]

private def delimitBitBody : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: true :: false :: delimitBitBody t

private lemma delimitBitBody_append_false :
    ∀ x : List Bool, delimitBitBody x ++ [false] = delimit (bitEncode x) := by
  intro x
  induction x with
  | nil => rfl
  | cons b t ih =>
    simp only [delimitBitBody, delimit_bitEncode_cons, List.cons_append, ih]

private lemma delimitBitBody_append :
    ∀ a b : List Bool, delimitBitBody (a ++ b) = delimitBitBody a ++ delimitBitBody b := by
  intro a
  induction a with
  | nil => intro b; rfl
  | cons x xs ih =>
    intro b
    simp only [List.cons_append, delimitBitBody, ih]

private lemma run_emitMRX (st : EPreStks) :
    ∀ (l tail : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .emitMRX)) (.inl none)
          { st with tmp1 := l }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
      some (mkECfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState)
        { st with tmp1 := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (delimitBitBody l.reverse ++ tail)))) := by
  intro l
  induction l with
  | nil =>
    intro tail
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, delimitBitBody,
      List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro tail
    rw [List.length_cons]
    have hstep : TM2.step (extProg p MR)
        (mkECfg p MR (some (.inl .emitMRX)) (.inl none)
          { st with tmp1 := b :: t }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun tail))) =
      some (mkECfg p MR (some (.inl .emitMRX)) (.inl none)
        { st with tmp1 := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (List.map MR.inputAlphabet.invFun
            (true :: true :: true :: b :: true :: false :: tail)))) := by
      simp only [TM2.step, extProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, mkEStk_inr,
        EPreStks.get, EPreStks.set, List.head?_cons, Option.isSome_some, cond_true,
        Option.getD_some, update_mkEStk_inl, update_mkEStk_inr, List.tail_cons]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkEStk]
        by_cases h : j = MR.tm.k₀
        · subst h; simp [Function.update]
        · simp [Function.update, h]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hstep,
      ih (true :: true :: true :: b :: true :: false :: tail)]
    rw [List.reverse_cons, delimitBitBody_append]
    simp only [delimitBitBody, List.append_assoc, List.cons_append, List.nil_append]

/- =========================================================================
   Section 4: End-to-end correctness & polynomial time bound
   ========================================================================= -/

private noncomputable def extTimePoly : Polynomial ℕ :=
  Polynomial.C (p.natDegree + 1) *
    (p.comp (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 3) +
  MR.time.comp (Polynomial.C 9 * Polynomial.X + Polynomial.C 1) +
  Polynomial.C 2 * p + Polynomial.C 30 * Polynomial.X + Polynomial.C 60

private lemma extTimePoly_eval (N : ℕ) :
    (extTimePoly p MR).eval N =
      (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
      MR.time.eval (9 * N + 1) + 2 * p.eval N + 30 * N + 60 := by
  simp only [extTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]

private lemma ext_exists_steps (us : List Bool × List Bool) :
    ∃ t ≤ (extTimePoly p MR).eval (bitEncode us).length,
      eStepIter p MR t (initList (extTM p MR) (List.map (Equiv.refl Bool).invFun (bitEncode us))) =
      some (haltList (extTM p MR) (List.map (Equiv.refl Bool).invFun [extSpec p R us])) := by
  rcases us with ⟨u, suf⟩
  set N := (bitEncode (u, suf)).length
  have hN_eq : N = 6 * u.length + 1 + 3 * suf.length := bitEncode_pair_len u suf
  have hres_eq : ∀ b1 b2 : Bool, b1 = b2 →
      some (haltList (extTM p MR) (List.map (Equiv.refl Bool).invFun [b1])) =
      some (haltList (extTM p MR) (List.map (Equiv.refl Bool).invFun [b2])) :=
    fun _ _ h => congrArg (fun b : Bool =>
      some (haltList (extTM p MR) (List.map (Equiv.refl Bool).invFun [b]))) h
  have hinit : initList (extTM p MR) (List.map (Equiv.refl Bool).invFun (bitEncode (u, suf))) =
      mkECfg p MR (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode u) ++ bitEncode suf } (empMR MR) := by
    dsimp only [initList, mkECfg, extTM]
    congr 1; funext k; rcases k with k | k
    · cases k <;> simp [EPreStks.get, bitEncode_pair]
    · simp [empMR]
  rw [hinit]
  have hdU := run_decodeU p MR u suf []
  simp only [List.append_nil] at hdU
  have hdS := run_decodeSuf p MR suf u.reverse []
  simp only [List.append_nil] at hdS
  have hrU := run_revU p MR suf.reverse u.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrU
  have s1 := eStepIter_trans p MR hdU hdS
  have s2 := eStepIter_trans p MR s1 hrU
  have hpX := run_parseX p MR suf.reverse u []
  cases huX : undelimit u with
  | none =>
    rw [huX] at hpX; dsimp only at hpX
    obtain ⟨tx, htx, u', acc', hlen', hrunX⟩ := hpX
    set stF : EPreStks := { inp := u', sufStk := suf.reverse, xStk := acc' }
    have hd := run_drainAll p MR false stF rfl
    have s3 := eStepIter_trans p MR s2 hrunX
    have s4 := eStepIter_trans p MR s3 hd
    refine ⟨_, ?_, s4.trans (hres_eq _ _ (by simp [extSpec, huX]))⟩
    rw [extTimePoly_eval]
    simp only [stF, EPreStks.totalLen, List.length_nil, List.length_reverse] at hlen' ⊢
    omega
  | some p1 =>
    rcases p1 with ⟨x, r1⟩
    rw [huX] at hpX; dsimp only at hpX
    simp only [List.append_nil] at hpX
    have hlenX := undelimit_length_le u x r1 huX
    have s3 := eStepIter_trans p MR s2 hpX
    have hpY := run_parseY p MR suf.reverse x.reverse r1 []
    cases huY : undelimit r1 with
    | none =>
      rw [huY] at hpY; dsimp only at hpY
      obtain ⟨ty, hty, u', acc', hlen', hrunY⟩ := hpY
      set stF : EPreStks := { inp := u', sufStk := suf.reverse, xStk := x.reverse, yStk := acc' }
      have hd := run_drainAll p MR false stF rfl
      have s4 := eStepIter_trans p MR s3 hrunY
      have s5 := eStepIter_trans p MR s4 hd
      refine ⟨_, ?_, s5.trans (hres_eq _ _ (by simp [extSpec, huX, huY]))⟩
      rw [extTimePoly_eval]
      simp only [stF, EPreStks.totalLen, List.length_nil, List.length_reverse] at hlen' ⊢
      omega
    | some p2 =>
      rcases p2 with ⟨y, r2⟩
      rw [huY] at hpY; dsimp only at hpY
      simp only [List.append_nil] at hpY
      have hlenY := undelimit_length_le r1 y r2 huY
      have s4 := eStepIter_trans p MR s3 hpY
      have hpP := run_parsePref p MR suf.reverse x.reverse y.reverse r2 []
      cases huP : undelimit r2 with
      | none =>
        rw [huP] at hpP; dsimp only at hpP
        obtain ⟨tp, htp, u', acc', hlen', hrunP⟩ := hpP
        set stF : EPreStks :=
          { inp := u', sufStk := suf.reverse, xStk := x.reverse, yStk := y.reverse, prefStk := acc' }
        have hd := run_drainAll p MR false stF rfl
        have s5 := eStepIter_trans p MR s4 hrunP
        have s6 := eStepIter_trans p MR s5 hd
        refine ⟨_, ?_, s6.trans (hres_eq _ _ (by simp [extSpec, huX, huY, huP]))⟩
        rw [extTimePoly_eval]
        simp only [stF, EPreStks.totalLen, List.length_nil, List.length_reverse] at hlen' ⊢
        omega
      | some p3 =>
        rcases p3 with ⟨pref, r3⟩
        rw [huP] at hpP; dsimp only at hpP
        simp only [List.append_nil] at hpP
        have hlenP := undelimit_length_le r2 pref r3 huP
        have s5 := eStepIter_trans p MR s4 hpP
        -- Phase 2: build `z = delimit x ++ y`, `n = z.length`, and `prefStk = (pref ++ suf).reverse`
        set z := delimit x ++ y
        set w := pref ++ suf
        have hz_len : z.length = 2 * x.length + y.length + 1 := by
          simp only [z, List.length_append, length_delimit]; omega
        have hz_le_N : z.length ≤ N := by omega
        have hw_le_N : w.length ≤ N := by
          simp only [w, List.length_append]; omega
        have hbY := run_buildZY p MR
          { inp := r3, sufStk := suf.reverse, xStk := x.reverse, prefStk := pref.reverse }
          y.reverse [] 0
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil, add_zero,
          List.replicate_zero] at hbY
        have hbX := run_buildZX p MR
          { inp := r3, sufStk := suf.reverse, prefStk := pref.reverse }
          x.reverse (false :: y) (y.length + 1)
        simp only [List.length_reverse, delimit_eq_foldl_reverse] at hbX
        have hnz : 2 * x.length + (y.length + 1) = z.length := by omega
        rw [hnz] at hbX
        have hrS := run_revSuf p MR
          { inp := r3, prefStk := pref.reverse, zStk := z, nStk := List.replicate z.length true }
          suf.reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrS
        have haS := run_appendSuf p MR
          { inp := r3, zStk := z, nStk := List.replicate z.length true }
          suf pref.reverse
        have hw_rev : suf.reverse ++ pref.reverse = w.reverse := by
          simp only [w, List.reverse_append]
        rw [hw_rev] at haS
        have s6 := eStepIter_trans p MR s5 hbY
        have s7 := eStepIter_trans p MR s6 hbX
        have s8 := eStepIter_trans p MR s7 hrS
        have s9 := eStepIter_trans p MR s8 haS
        -- Phase 3: Horner evaluation of `p.eval z.length`
        obtain ⟨th, hth, hHorner⟩ := run_horner p MR
          { inp := r3, prefStk := w.reverse, zStk := z } z.length
        have hth_N : th ≤ (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
          have hp1 : p.eval (z.length + 1) ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
          have hm1 : p.eval (z.length + 1) * (2 * z.length + 4) ≤ p.eval (N + 1) * (2 * N + 4) :=
            Nat.mul_le_mul hp1 (by omega)
          exact hth.trans (Nat.mul_le_mul_left _ (by omega))
        have hpN : p.eval z.length ≤ p.eval N := eval_mono_nat p hz_le_N
        have s10 := eStepIter_trans p MR s9 hHorner
        -- Phase 4: branch on `w.length ≤ p.eval z.length`
        by_cases hle : w.length ≤ p.eval z.length
        · have hchk := run_checkWLen_le p MR
            { inp := r3, zStk := z, nStk := List.replicate z.length true }
            w.reverse [] (p.eval z.length) (by simpa using hle)
          simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hchk
          have hrW := run_restW p MR
            { inp := r3, zStk := z, nStk := List.replicate z.length true,
              pStk := List.replicate (p.eval z.length - w.length) true }
            w []
          simp only [List.append_nil] at hrW
          have hrZ := run_revZ p MR
            { inp := r3, prefStk := w.reverse, nStk := List.replicate z.length true,
              pStk := List.replicate (p.eval z.length - w.length) true }
            z []
          simp only [List.append_nil] at hrZ
          set stMR : EPreStks :=
            { inp := r3, nStk := List.replicate z.length true,
              pStk := List.replicate (p.eval z.length - w.length) true }
          have hemp_upd :
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun [])) = empMR MR := by
            funext j; by_cases h : j = MR.tm.k₀
            · subst h; simp [Function.update, empMR]
            · simp [Function.update, h, empMR]
          have hemW := run_emitMRW p MR
            { stMR with tmp1 := z.reverse } w.reverse []
          simp only [hemp_upd, List.length_reverse, List.reverse_reverse, List.append_nil] at hemW
          have hemX := run_emitMRX p MR stMR z.reverse (false :: bitEncode w)
          simp only [List.length_reverse, List.reverse_reverse] at hemX
          have hbe_zw : delimitBitBody z ++ (false :: bitEncode w) = bitEncode (z, w) := by
            rw [bitEncode_pair, ← delimitBitBody_append_false z, List.append_assoc,
              List.singleton_append]
          rw [hbe_zw] at hemX
          have s11 := eStepIter_trans p MR s10 hchk
          have s12 := eStepIter_trans p MR s11 hrW
          have s13 := eStepIter_trans p MR s12 hrZ
          have s14 := eStepIter_trans p MR s13 hemW
          have s15 := eStepIter_trans p MR s14 hemX
          -- Run lifted `MR.tm` on `(z, w)`
          have hmr := MR.outputsFun (z, w)
          have hmr_init :
              mkECfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState) stMR
                (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                  (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode (z, w)))) =
              liftMRCfg p MR stMR (initList MR.tm (List.map MR.inputAlphabet.invFun (bitEncode (z, w)))) := by
            dsimp only [liftMRCfg, initList, mkECfg]
            congr 1; funext j; rcases j with j | j
            · rfl
            · dsimp only [mkEStk, Function.update, empMR]; split_ifs with h
              · subst h; rfl
              · rfl
          have hmrRun := run_MR_iter p MR stMR hmr.steps _ _ hmr.evals_in_steps
          dsimp only [bitEncode] at hmr_init
          rw [← hmr_init] at hmrRun
          have hmr_halt :
              liftMRCfg p MR stMR (haltList MR.tm (List.map MR.outputAlphabet.invFun (bitEncode (R (z, w))))) =
              mkECfg p MR (some (.inl .afterMR)) (.inl none) stMR
                (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                  (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (z, w))]) := by
            dsimp only [liftMRCfg, haltList, mkECfg, bitEncode_bool, List.map_cons, List.map_nil]
            congr 1; funext j; rcases j with j | j
            · rfl
            · dsimp only [mkEStk, Function.update, empMR]; split_ifs with h
              · subst h; rfl
              · rfl
          dsimp only [bitEncode] at hmr_halt
          rw [hmr_halt] at hmrRun
          have s16 := eStepIter_trans p MR s15 hmrRun
          have hmr_le : hmr.steps ≤ MR.time.eval (9 * N + 1) := by
            have h0 := hmr.steps_le_m
            have hl : ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
                (z, w)).length = 6 * z.length + 1 + 3 * w.length := bitEncode_pair_len z w
            exact (le_trans h0 (le_of_eq (congrArg MR.time.eval hl))).trans
              (eval_mono_nat MR.time (by omega))
          have hafter : TM2.step (extProg p MR)
              (mkECfg p MR (some (.inl .afterMR)) (.inl none) stMR
                (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                  (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (z, w))])) =
            some (mkECfg p MR (some (.inl (.drainAll (R (z, w)) 0))) (.inl none) stMR (empMR MR)) := by
            cases hR : R (z, w) with
            | false =>
              simp only [TM2.step, extProg, TM2.stepAux, eOpt, mkECfg, mkEStk_inr,
                Function.update_self, List.head?_cons, Option.map_some, update_mkEStk_inr,
                List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv false, cond_false]
              congr 2; funext j; rcases j with j | j
              · cases j <;> rfl
              · dsimp only [mkEStk]
                by_cases h : j = MR.tm.k₁
                · subst h; simp [Function.update, empMR]
                · simp [Function.update, h, empMR]
            | true =>
              simp only [TM2.step, extProg, TM2.stepAux, eOpt, mkECfg, mkEStk_inr,
                Function.update_self, List.head?_cons, Option.map_some, update_mkEStk_inr,
                List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv true, cond_true]
              congr 2; funext j; rcases j with j | j
              · cases j <;> rfl
              · dsimp only [mkEStk]
                by_cases h : j = MR.tm.k₁
                · subst h; simp [Function.update, empMR]
                · simp [Function.update, h, empMR]
          have hd := run_drainAll p MR (R (z, w)) stMR rfl
          have s17 := eStepIter_add p MR _ (stMR.totalLen + 11) _ _ s16
          rw [show stMR.totalLen + 11 = (stMR.totalLen + 10) + 1 from rfl,
            eStepIter_succ p MR (stMR.totalLen + 10) _ _ hafter, hd] at s17
          refine ⟨_, ?_, s17.trans (hres_eq _ _ ?_)⟩
          · rw [extTimePoly_eval]
            simp only [stMR, EPreStks.totalLen, List.length_nil, List.length_replicate]
            omega
          · dsimp only [extSpec]
            rw [huX]; dsimp only; rw [huY]; dsimp only; rw [huP]; dsimp only
            have htrue : decide ((pref ++ suf).length ≤ p.eval (delimit x ++ y).length) = true :=
              decide_eq_true hle
            simp only [htrue, Bool.true_and, z, w]
        · have hgt : p.eval z.length < w.reverse.length := by
            simp only [List.length_reverse]; omega
          obtain ⟨w', acc', hlen', hchk⟩ := run_checkWLen_gt p MR
            { inp := r3, zStk := z, nStk := List.replicate z.length true }
            w.reverse [] (p.eval z.length) hgt
          simp only [List.length_nil, add_zero, List.length_reverse] at hlen'
          set stF : EPreStks :=
            { inp := r3, prefStk := w', zStk := z, nStk := List.replicate z.length true,
              tmp1 := acc' }
          have hd := run_drainAll p MR false stF rfl
          have s11 := eStepIter_trans p MR s10 hchk
          have s12 := eStepIter_trans p MR s11 hd
          refine ⟨_, ?_, s12.trans (hres_eq _ _ ?_)⟩
          · rw [extTimePoly_eval]
            simp only [stF, EPreStks.totalLen, List.length_nil, List.length_replicate]
            omega
          · dsimp only [extSpec]
            rw [huX]; dsimp only; rw [huY]; dsimp only; rw [huP]; dsimp only
            have hfalse : decide ((pref ++ suf).length ≤ p.eval (delimit x ++ y).length) = false :=
              decide_eq_false hle
            simp only [hfalse, Bool.false_and]

private noncomputable def extComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (extSpec p R) where
  tm := extTM p MR
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := extTimePoly p MR
  outputsFun us :=
    { steps := (ext_exists_steps p MR us).choose
      evals_in_steps := (ext_exists_steps p MR us).choose_spec.2
      steps_le_m := (ext_exists_steps p MR us).choose_spec.1 }

end ExtMachine

end OMA.PneNPR13H1R1H3R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R13_H1_R1_H3_R1.H1 := by
  intro p R ⟨MR⟩
  exact ⟨OMA.PneNPR13H1R1H3R1H1.extComputable p MR⟩

