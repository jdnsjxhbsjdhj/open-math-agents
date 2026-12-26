import OMAReductions.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R2.H3.R2.H1.R1.H1`

We prove that for every polynomial `p : Polynomial ℕ` and every polynomial-time verifier
`R : List Bool × List Bool → Bool`, the padded prefix-extension verifier

`fun us => match undelimit us.1 with | none => false | some (v, rest) => match undelimit rest with | none => false | some (pre, _) => decide ((pre ++ us.2).length ≤ p.eval v.length) && R (v, pre ++ us.2)`

is computable in polynomial time (`IsPolyTime`).
-/

namespace OMA.PneNPR2H3R2H1R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1 (eval_mono_nat undelimit_length_le)

private lemma bitEncode_list_cons (b : Bool) (t : List Bool) :
    bitEncode (b :: t) = true :: b :: false :: bitEncode t := rfl

private lemma bitEncode_list_nil : bitEncode ([] : List Bool) = [] := rfl

private lemma bitEncode_list_append :
    ∀ (a b : List Bool), bitEncode (a ++ b) = bitEncode a ++ bitEncode b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, bitEncode_list_cons, ih]

private lemma bitEncode_list_len (x : List Bool) : (bitEncode x).length = 3 * x.length := by
  induction x with
  | nil => rfl
  | cons b t ih => rw [bitEncode_list_cons]; simp only [List.length_cons, ih]; omega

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

private def delimitBitBody : List Bool → List Bool
  | [] => []
  | b :: t => true :: true :: true :: b :: true :: false :: delimitBitBody t

private lemma delimitBitBody_append_false :
    ∀ x : List Bool, delimitBitBody x ++ [false] = delimit (bitEncode x) := by
  intro x; induction x with
  | nil => rfl
  | cons b t ih => simp only [delimitBitBody, delimit_bitEncode_cons, List.cons_append, ih]

private lemma delimitBitBody_append :
    ∀ a b : List Bool, delimitBitBody (a ++ b) = delimitBitBody a ++ delimitBitBody b := by
  intro a; induction a with
  | nil => intro b; rfl
  | cons x xs ih => intro b; simp only [List.cons_append, delimitBitBody, ih]

private def hornerAcc (poly : Polynomial ℕ) (d n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAcc poly d n k * n + poly.coeff (d - k)

private lemma hornerAcc_eval (poly : Polynomial ℕ) (d n : ℕ) (hd : poly.natDegree ≤ d) :
    ∀ k, k ≤ d + 1 →
      hornerAcc poly d n k * n ^ (d + 1 - k) +
        ∑ i ∈ Finset.range (d + 1 - k), poly.coeff i * n ^ i = poly.eval n := by
  intro k; induction k with
  | zero =>
    intro _
    simp only [hornerAcc, Nat.zero_mul, zero_add, Nat.sub_zero]
    exact (Polynomial.eval_eq_sum_range' (p := poly) (n := d + 1) (by omega) n).symm
  | succ k ih =>
    intro hk
    have hsub : d + 1 - k = (d - k) + 1 := by omega
    have hsub1 : d + 1 - (k + 1) = d - k := by omega
    have hprev := ih (by omega)
    rw [hsub, Finset.sum_range_succ, pow_succ] at hprev
    rw [hornerAcc, hsub1]
    have : (hornerAcc poly d n k * n + poly.coeff (d - k)) * n ^ (d - k) +
        ∑ i ∈ Finset.range (d - k), poly.coeff i * n ^ i =
        hornerAcc poly d n k * (n ^ (d - k) * n) +
        (∑ i ∈ Finset.range (d - k), poly.coeff i * n ^ i +
          poly.coeff (d - k) * n ^ (d - k)) := by ring
    rw [this]; exact hprev

private lemma hornerAcc_full (poly : Polynomial ℕ) (d n : ℕ) (hd : poly.natDegree ≤ d) :
    hornerAcc poly d n (d + 1) = poly.eval n := by
  have h := hornerAcc_eval poly d n hd (d + 1) (le_refl _)
  simpa using h

private lemma hornerAcc_mono_n (poly : Polynomial ℕ) (d : ℕ) {n₁ n₂ : ℕ} (h : n₁ ≤ n₂) :
    ∀ k, hornerAcc poly d n₁ k ≤ hornerAcc poly d n₂ k
  | 0 => le_refl 0
  | k + 1 => Nat.add_le_add_right (Nat.mul_le_mul (hornerAcc_mono_n poly d h k) h) _

private lemma hornerAcc_le_eval_succ (poly : Polynomial ℕ) (d n k : ℕ)
    (hd : poly.natDegree ≤ d) (hk : k ≤ d + 1) :
    hornerAcc poly d n k ≤ poly.eval (n + 1) := by
  have hmono : ∀ j₁ j₂, j₁ ≤ j₂ → hornerAcc poly d (n + 1) j₁ ≤ hornerAcc poly d (n + 1) j₂ := by
    intro j₁ j₂ hle
    induction hle with
    | refl => exact le_refl _
    | @step m _ ih =>
      have h1 : hornerAcc poly d (n + 1) m ≤ hornerAcc poly d (n + 1) m * (n + 1) :=
        Nat.le_mul_of_pos_right _ (Nat.succ_pos n)
      exact ih.trans (h1.trans (Nat.le_add_right _ _))
  calc hornerAcc poly d n k ≤ hornerAcc poly d (n + 1) k := hornerAcc_mono_n poly d (Nat.le_succ n) k
    _ ≤ hornerAcc poly d (n + 1) (d + 1) := hmono k (d + 1) hk
    _ = poly.eval (n + 1) := hornerAcc_full poly d (n + 1) hd

private def pextSpec (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (us : List Bool × List Bool) : Bool :=
  match undelimit us.1 with
  | none => false
  | some (v, rest) =>
    match undelimit rest with
    | none => false
    | some (pre, _) =>
      decide ((pre ++ us.2).length ≤ p.eval v.length) && R (v, pre ++ us.2)

private inductive EPK
  | inp | vStk | preStk | sStk | nStk | pStk | tmp1 | tmp2 | out
  deriving DecidableEq

private instance : Fintype EPK :=
  Fintype.ofEquiv (Fin 9)
    { toFun := fun i => match i.1 with
        | 0 => .inp | 1 => .vStk | 2 => .preStk | 3 => .sStk
        | 4 => .nStk | 5 => .pStk | 6 => .tmp1 | 7 => .tmp2 | _ => .out
      invFun := fun
        | .inp => ⟨0, by decide⟩ | .vStk => ⟨1, by decide⟩ | .preStk => ⟨2, by decide⟩
        | .sStk => ⟨3, by decide⟩ | .nStk => ⟨4, by decide⟩ | .pStk => ⟨5, by decide⟩
        | .tmp1 => ⟨6, by decide⟩ | .tmp2 => ⟨7, by decide⟩ | .out => ⟨8, by decide⟩
      left_inv := fun ⟨i, hi⟩ => by interval_cases i <;> rfl
      right_inv := fun k => by cases k <;> rfl }

private structure EPreStks where
  inp    : List Bool := []
  vStk   : List Bool := []
  preStk : List Bool := []
  sStk   : List Bool := []
  nStk   : List Bool := []
  pStk   : List Bool := []
  tmp1   : List Bool := []
  tmp2   : List Bool := []
  out    : List Bool := []

private def EPreStks.get (st : EPreStks) : EPK → List Bool
  | .inp => st.inp | .vStk => st.vStk | .preStk => st.preStk | .sStk => st.sStk
  | .nStk => st.nStk | .pStk => st.pStk | .tmp1 => st.tmp1 | .tmp2 => st.tmp2 | .out => st.out

private def EPreStks.set (st : EPreStks) (k : EPK) (v : List Bool) : EPreStks :=
  match k with
  | .inp => { st with inp := v } | .vStk => { st with vStk := v }
  | .preStk => { st with preStk := v } | .sStk => { st with sStk := v }
  | .nStk => { st with nStk := v } | .pStk => { st with pStk := v }
  | .tmp1 => { st with tmp1 := v } | .tmp2 => { st with tmp2 := v }
  | .out => { st with out := v }

@[simp] private lemma EPreStks.get_set_self (st : EPreStks) (k : EPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma EPreStks.get_set_ne (st : EPreStks) {k₁ k₂ : EPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma EPreStks.set_set_self (st : EPreStks) (k : EPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private lemma EPreStks.set_get_self (st : EPreStks) (k : EPK) :
    st.set k (st.get k) = st := by cases k <;> cases st <;> rfl

private def EPreStks.totalLen (st : EPreStks) : ℕ :=
  st.inp.length + st.vStk.length + st.preStk.length + st.sStk.length +
  st.nStk.length + st.pStk.length + st.tmp1.length + st.tmp2.length

private def epkOfFin : Fin 8 → EPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .vStk | ⟨2, _⟩ => .preStk | ⟨3, _⟩ => .sStk
  | ⟨4, _⟩ => .nStk | ⟨5, _⟩ => .pStk | ⟨6, _⟩ => .tmp1 | ⟨7, _⟩ => .tmp2

private inductive ELab (d : ℕ)
  | decodeU | decodeS | revU
  | parseV | parsePre
  | moveS | catPS
  | cmpPS | restPS | emitPS | emitV | afterMR
  | hAdd (j : Fin (d + 1))
  | hMulMove (j : Fin d)
  | hMulOuter (j : Fin d)
  | hMulCopy (j : Fin d)
  | hMulRest (j : Fin d)
  | drainAll (res : Bool) (idx : Fin 8)
  deriving DecidableEq

private def eLabEquiv (d : ℕ) :
    ELab d ≃ Fin 12 ⊕ Fin (d + 1) ⊕ (Fin 4 × Fin d) ⊕ (Bool × Fin 8) where
  toFun
    | .decodeU => .inl 0 | .decodeS => .inl 1 | .revU => .inl 2
    | .parseV => .inl 3 | .parsePre => .inl 4 | .moveS => .inl 5
    | .catPS => .inl 6 | .cmpPS => .inl 7 | .restPS => .inl 8
    | .emitPS => .inl 9 | .emitV => .inl 10 | .afterMR => .inl 11
    | .hAdd j => .inr (.inl j)
    | .hMulMove j => .inr (.inr (.inl (0, j)))
    | .hMulOuter j => .inr (.inr (.inl (1, j)))
    | .hMulCopy j => .inr (.inr (.inl (2, j)))
    | .hMulRest j => .inr (.inr (.inl (3, j)))
    | .drainAll b i => .inr (.inr (.inr (b, i)))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeU | 1 => .decodeS | 2 => .revU
      | 3 => .parseV | 4 => .parsePre | 5 => .moveS
      | 6 => .catPS | 7 => .cmpPS | 8 => .restPS
      | 9 => .emitPS | 10 => .emitV | _ => .afterMR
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

private instance (d : ℕ) : Fintype (ELab d) := Fintype.ofEquiv _ (eLabEquiv d).symm
private instance (d : ℕ) : Inhabited (ELab d) := ⟨.decodeU⟩

section PExtMachine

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

private def eOpt : Eσ MR → Option Bool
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
  | 0, s => s
  | n + 1, s => .push (.inl k) (fun _ => true) (pushTruesE k n s)

open Turing.TM2.Stmt in
private def pextProg : EΛ p MR → TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR)
  | .inr l => liftMRStmt p MR (MR.tm.m l)
  | .inl .decodeU =>
    peek (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).getD false)
      (pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       pop (.inl .inp) (fun v _ => v) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeU)
      (pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeS)
  | .inl .decodeS =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (pop (.inl .inp) (fun _ o => .inl o) <|
       push (.inl .sStk) (fun v => (eOpt MR v).getD false) <|
       pop (.inl .inp) (fun _ _ => .inl none) <|
       goto fun _ => .inl .decodeS)
      (load (fun _ => .inl none) (goto fun _ => .inl .revU))
  | .inl .revU =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .inp) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .revU))
      (load (fun _ => .inl none) (goto fun _ => .inl .parseV))
  | .inl .parseV =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (branch (fun v => (eOpt MR v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (eOpt MR v).isSome)
           (push (.inl .vStk) (fun v => (eOpt MR v).getD false) <|
            push (.inl .nStk) (fun _ => true) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parseV))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .parsePre)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .parsePre =>
    pop (.inl .inp) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (branch (fun v => (eOpt MR v).getD false)
        (pop (.inl .inp) (fun _ o => .inl o) <|
         branch (fun v => (eOpt MR v).isSome)
           (push (.inl .preStk) (fun v => (eOpt MR v).getD false) <|
            load (fun _ => .inl none) (goto fun _ => .inl .parsePre))
           (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
        (load (fun _ => .inl none) (goto fun _ => .inl .moveS)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl .moveS =>
    pop (.inl .sStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .moveS))
      (load (fun _ => .inl none) (goto fun _ => .inl .catPS))
  | .inl .catPS =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .preStk) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .catPS))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
  | .inl (.hAdd j) =>
    pushTruesE p MR .pStk (p.coeff (p.natDegree - j.val)) <|
    if h : j.val < p.natDegree then
      load (fun _ => .inl none) (goto fun _ => .inl (.hMulMove ⟨j.val, h⟩))
    else
      load (fun _ => .inl none) (goto fun _ => .inl .cmpPS)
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
      (push (.inl .pStk) (fun _ => true) <|
       push (.inl .tmp2) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest j)))
  | .inl (.hMulRest j) =>
    pop (.inl .tmp2) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun _ => .inl none) (goto fun _ => .inl (.hMulRest j)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.hMulOuter j)))
  | .inl .cmpPS =>
    pop (.inl .preStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .tmp1) (fun v => (eOpt MR v).getD false) <|
       pop (.inl .pStk) (fun _ o => .inl o) <|
       branch (fun v => (eOpt MR v).isSome)
         (load (fun _ => .inl none) (goto fun _ => .inl .cmpPS))
         (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0))))
      (load (fun _ => .inl none) (goto fun _ => .inl .restPS))
  | .inl .restPS =>
    pop (.inl .tmp1) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inl .preStk) (fun v => (eOpt MR v).getD false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .restPS))
      (load (fun _ => .inl none) (goto fun _ => .inl .emitPS))
  | .inl .emitPS =>
    pop (.inl .preStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((eOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitPS))
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitV))
  | .inl .emitV =>
    pop (.inl .vStk) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((eOpt MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun _ => .inl none) (goto fun _ => .inl .emitV))
      (load (fun _ => .inr MR.tm.initialState) (goto fun _ => .inr MR.tm.main))
  | .inl .afterMR =>
    pop (.inr MR.tm.k₁) (fun _ o => .inl (o.map MR.outputAlphabet.toFun)) <|
    branch (fun v => (eOpt MR v).getD false)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll true 0)))
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll false 0)))
  | .inl (.drainAll res idx) =>
    pop (.inl (epkOfFin idx)) (fun _ o => .inl o) <|
    branch (fun v => (eOpt MR v).isSome)
      (load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 7 then
        load (fun _ => .inl none) (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
      else
        push (.inl .out) (fun _ => res) <|
        load (fun _ => .inl none) halt)

private def pextTM : FinTM2 where
  K := EK MR
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := EΓ MR
  Λ := EΛ p MR
  main := .inl .decodeU
  σ := Eσ MR
  initialState := .inl none
  m := pextProg p MR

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
  funext j; rcases j with j | j
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h, Ne.symm h]
  · simp [Function.update]

@[simp] private lemma update_mkEStk_inr (st : EPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : MR.tm.K) (val : List (MR.tm.Γ k)) :
    Function.update (mkEStk MR st sm) (.inr k) val =
    mkEStk MR st (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq sm k val) := by
  funext j; rcases j with j | j
  · simp [Function.update]
  · by_cases h : j = k
    · subst h; simp [Function.update]
    · simp [Function.update, h]

private def eStepIter (t : ℕ) (cfg : ECfg p MR) : Option (ECfg p MR) :=
  (fun o => Option.bind o (TM2.step (pextProg p MR)))^[t] (some cfg)

private lemma eStepIter_succ (t : ℕ) (cfg cfg' : ECfg p MR)
    (h : TM2.step (pextProg p MR) cfg = some cfg') :
    eStepIter p MR (t + 1) cfg = eStepIter p MR t cfg' := by
  unfold eStepIter
  rw [Function.iterate_succ_apply, Option.bind_some, h]

private lemma eStepIter_trans {t1 t2 : ℕ} {cfg cfg1 : ECfg p MR} {res : Option (ECfg p MR)}
    (h1 : eStepIter p MR t1 cfg = some cfg1) (h2 : eStepIter p MR t2 cfg1 = res) :
    eStepIter p MR (t1 + t2) cfg = res := by
  unfold eStepIter at h1 h2 ⊢
  rw [add_comm, Function.iterate_add_apply, h1, h2]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesE (k : EPK) (n : ℕ)
    (s : TM2.Stmt (EΓ MR) (EΛ p MR) (Eσ MR))
    (v : Eσ MR) (st : EPreStks) (sm : ∀ j : MR.tm.K, List (MR.tm.Γ j)) :
    TM2.stepAux (pushTruesE p MR k n s) v (mkEStk MR st sm) =
    TM2.stepAux s v (mkEStk MR (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesE, List.replicate_zero, List.nil_append, EPreStks.set_get_self]
  | succ n ih =>
    simp only [pushTruesE, TM2.stepAux, mkEStk_inl, update_mkEStk_inl]
    rw [ih]
    simp only [EPreStks.get_set_self, EPreStks.set_set_self, replicate_true_append_cons]

private def liftMRCfg (st : EPreStks) (cfg : MR.tm.Cfg) : ECfg p MR :=
  match cfg.l with
  | some l => mkECfg p MR (some (.inr l)) (.inr cfg.var) st cfg.stk
  | none => mkECfg p MR (some (.inl .afterMR)) (.inl none) st cfg.stk

private lemma stepAux_liftMRStmt (st : EPreStks)
    (s : TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ)
    (v : MR.tm.σ) (S : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    TM2.stepAux (liftMRStmt p MR s) (.inr v) (mkEStk MR st S) =
    liftMRCfg p MR st (TM2.stepAux s v S) := by
  induction s generalizing v S with
  | push k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkEStk_inr, update_mkEStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkEStk_inr]; exact ih (f v (S k).head?) S
  | pop k f s ih =>
    simp only [liftMRStmt, TM2.stepAux, mkEStk_inr, update_mkEStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (S k).tail =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (S k).tail := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih (f v (S k).head?) _
  | load f s ih =>
    simp only [liftMRStmt, TM2.stepAux]; exact ih (f v) S
  | branch f s₁ s₂ ih₁ ih₂ =>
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
  intro t; induction t with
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
        have hstep : TM2.step (pextProg p MR) (liftMRCfg p MR st ⟨some l, v, S⟩) =
            some (liftMRCfg p MR st cfg1) := by
          simp only [liftMRCfg, TM2.step, pextProg, mkECfg]
          rw [stepAux_liftMRStmt]
          have hst' : some (TM2.stepAux (MR.tm.m l) v S) = some cfg1 := hst
          cases hst'; rfl
        rw [eStepIter_succ p MR t _ _ hstep]
        exact ih cfg1 cfg' h

private lemma run_drainOne (res : Bool) (idx : Fin 8) :
    ∀ (l : List Bool) (st : EPreStks), st.get (epkOfFin idx) = l →
      eStepIter p MR l.length
        (mkECfg p MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
      some (mkECfg p MR (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (epkOfFin idx) []) (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro st h
    have hset : st.set (epkOfFin idx) [] = st := by rw [← h, EPreStks.set_get_self]
    rw [hset]; rfl
  | cons b t ih =>
    intro st h
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
      some (mkECfg p MR (some (.inl (.drainAll res idx))) (.inl none)
        (st.set (epkOfFin idx) t) (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, h]
    rw [eStepIter_succ p MR t.length _ _ hst, ih (st.set (epkOfFin idx) t) (by simp)]
    simp only [EPreStks.set_set_self]

private lemma step_drainNext (res : Bool) (idx : Fin 8) (hidx : idx.val < 7)
    (st : EPreStks) (hemp : st.get (epkOfFin idx) = []) :
    eStepIter p MR 1
      (mkECfg p MR (some (.inl (.drainAll res idx))) (.inl none) st (empMR MR)) =
    some (mkECfg p MR (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩))) (.inl none)
      st (empMR MR)) := by
  refine eStepIter_succ p MR 0 _ _ ?_
  have hset : st.set (epkOfFin idx) [] = st := by rw [← hemp, EPreStks.set_get_self]
  simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, hemp, hidx, hset]

private lemma run_drainAll (res : Bool) (st : EPreStks) (hout : st.out = []) :
    eStepIter p MR (st.totalLen + 8)
      (mkECfg p MR (some (.inl (.drainAll res 0))) (.inl none) st (empMR MR)) =
    some (haltList (pextTM p MR) (List.map (Equiv.refl Bool).invFun [res])) := by
  rcases st with ⟨s0, s1, s2, s3, s4, s5, s6, s7, sout⟩
  dsimp only at hout; subst hout
  let st0 : EPreStks :=
    { inp := s0, vStk := s1, preStk := s2, sStk := s3,
      nStk := s4, pStk := s5, tmp1 := s6, tmp2 := s7, out := [] }
  let st1 : EPreStks := { st0 with inp := [] }
  let st2 : EPreStks := { st1 with vStk := [] }
  let st3 : EPreStks := { st2 with preStk := [] }
  let st4 : EPreStks := { st3 with sStk := [] }
  let st5 : EPreStks := { st4 with nStk := [] }
  let st6 : EPreStks := { st5 with pStk := [] }
  let st7 : EPreStks := { st6 with tmp1 := [] }
  have d0 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨0, by omega⟩ s0 st0 rfl)
    (step_drainNext p MR res ⟨0, by omega⟩ (by decide) st1 rfl)
  have d1 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨1, by omega⟩ s1 st1 rfl)
    (step_drainNext p MR res ⟨1, by omega⟩ (by decide) st2 rfl)
  have d2 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨2, by omega⟩ s2 st2 rfl)
    (step_drainNext p MR res ⟨2, by omega⟩ (by decide) st3 rfl)
  have d3 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨3, by omega⟩ s3 st3 rfl)
    (step_drainNext p MR res ⟨3, by omega⟩ (by decide) st4 rfl)
  have d4 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨4, by omega⟩ s4 st4 rfl)
    (step_drainNext p MR res ⟨4, by omega⟩ (by decide) st5 rfl)
  have d5 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨5, by omega⟩ s5 st5 rfl)
    (step_drainNext p MR res ⟨5, by omega⟩ (by decide) st6 rfl)
  have d6 := eStepIter_trans p MR
    (run_drainOne p MR res ⟨6, by omega⟩ s6 st6 rfl)
    (step_drainNext p MR res ⟨6, by omega⟩ (by decide) st7 rfl)
  have d7a := run_drainOne p MR res ⟨7, by omega⟩ s7 st7 rfl
  have d7b : eStepIter p MR 1
      (mkECfg p MR (some (.inl (.drainAll res ⟨7, by omega⟩))) (.inl none)
        { inp := [], vStk := [], preStk := [], sStk := [],
          nStk := [], pStk := [], tmp1 := [], tmp2 := [], out := [] } (empMR MR)) =
      some (haltList (pextTM p MR) (List.map (Equiv.refl Bool).invFun [res])) := by
    refine eStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, update_mkEStk_inl,
      epkOfFin, EPreStks.get, EPreStks.set, List.head?_nil, List.tail_nil, Option.isSome_none,
      cond_false, lt_self_iff_false, dite_false, haltList, pextTM, List.map_cons, List.map_nil]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · rfl
  have d7 := eStepIter_trans p MR d7a d7b
  have c1 := eStepIter_trans p MR d0 d1
  have c2 := eStepIter_trans p MR c1 d2
  have c3 := eStepIter_trans p MR c2 d3
  have c4 := eStepIter_trans p MR c3 d4
  have c5 := eStepIter_trans p MR c4 d5
  have c6 := eStepIter_trans p MR c5 d6
  have c7 := eStepIter_trans p MR c6 d7
  have hsum :
      s0.length + 1 + (s1.length + 1) + (s2.length + 1) + (s3.length + 1) +
        (s4.length + 1) + (s5.length + 1) + (s6.length + 1) + (s7.length + 1) =
      EPreStks.totalLen
        { inp := s0, vStk := s1, preStk := s2, sStk := s3,
          nStk := s4, pStk := s5, tmp1 := s6, tmp2 := s7, out := [] } + 8 := by
    dsimp only [EPreStks.totalLen]; omega
  rw [← hsum]; exact c7

private lemma run_decodeU :
    ∀ (u s acc : List Bool),
      eStepIter p MR (u.length + 1)
        (mkECfg p MR (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode u) ++ bitEncode s, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .decodeS)) (.inl none)
        { inp := bitEncode s, tmp1 := u.reverse ++ acc } (empMR MR)) := by
  intro u; induction u with
  | nil =>
    intro s acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, delimit_bitEncode_nil,
      EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro s acc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .decodeU)) (.inl none)
          { inp := delimit (bitEncode (b :: t)) ++ bitEncode s, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode t) ++ bitEncode s, tmp1 := b :: acc } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, delimit_bitEncode_cons,
        EPreStks.get, EPreStks.set]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih s (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_decodeS :
    ∀ (s uAcc sAcc : List Bool),
      eStepIter p MR (s.length + 1)
        (mkECfg p MR (some (.inl .decodeS)) (.inl none)
          { inp := bitEncode s, sStk := sAcc, tmp1 := uAcc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .revU)) (.inl none)
        { inp := [], sStk := s.reverse ++ sAcc, tmp1 := uAcc } (empMR MR)) := by
  intro s; induction s with
  | nil =>
    intro uAcc sAcc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, bitEncode_list_nil,
      EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro uAcc sAcc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .decodeS)) (.inl none)
          { inp := bitEncode (b :: t), sStk := sAcc, tmp1 := uAcc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .decodeS)) (.inl none)
        { inp := bitEncode t, sStk := b :: sAcc, tmp1 := uAcc } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, bitEncode_list_cons,
        EPreStks.get, EPreStks.set]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih uAcc (b :: sAcc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_revU :
    ∀ (l acc sStk : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .revU)) (.inl none)
          { inp := acc, sStk := sStk, tmp1 := l } (empMR MR)) =
      some (mkECfg p MR (some (.inl .parseV)) (.inl none)
        { inp := l.reverse ++ acc, sStk := sStk, tmp1 := [] } (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro acc sStk
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc sStk
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .revU)) (.inl none)
          { inp := acc, sStk := sStk, tmp1 := b :: t } (empMR MR)) =
      some (mkECfg p MR (some (.inl .revU)) (.inl none)
        { inp := b :: acc, sStk := sStk, tmp1 := t } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih (b :: acc) sStk]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_parseV :
    ∀ (u sStk vAcc nAcc : List Bool),
      match undelimit u with
      | none =>
        ∃ (t : ℕ) (st : EPreStks),
          t ≤ u.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ u.length + sStk.length + vAcc.length + nAcc.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parseV)) (.inl none)
              { inp := u, vStk := vAcc, sStk := sStk, nStk := nAcc } (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none) st (empMR MR))
      | some (v, rest) =>
        eStepIter p MR (v.length + 1)
          (mkECfg p MR (some (.inl .parseV)) (.inl none)
            { inp := u, vStk := vAcc, sStk := sStk, nStk := nAcc } (empMR MR)) =
        some (mkECfg p MR (some (.inl .parsePre)) (.inl none)
          { inp := rest, vStk := v.reverse ++ vAcc, sStk := sStk,
            nStk := List.replicate v.length true ++ nAcc } (empMR MR)) := by
  have haux : ∀ (n : ℕ) (u sStk vAcc nAcc : List Bool), u.length ≤ n →
      match undelimit u with
      | none =>
        ∃ (t : ℕ) (st : EPreStks),
          t ≤ u.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ u.length + sStk.length + vAcc.length + nAcc.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parseV)) (.inl none)
              { inp := u, vStk := vAcc, sStk := sStk, nStk := nAcc } (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none) st (empMR MR))
      | some (v, rest) =>
        eStepIter p MR (v.length + 1)
          (mkECfg p MR (some (.inl .parseV)) (.inl none)
            { inp := u, vStk := vAcc, sStk := sStk, nStk := nAcc } (empMR MR)) =
        some (mkECfg p MR (some (.inl .parsePre)) (.inl none)
          { inp := rest, vStk := v.reverse ++ vAcc, sStk := sStk,
            nStk := List.replicate v.length true ++ nAcc } (empMR MR)) := by
    intro n; induction n with
    | zero =>
      intro u sStk vAcc nAcc hu
      cases u with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], vStk := vAcc, sStk := sStk, nStk := nAcc }, by simp, rfl,
          by dsimp only [EPreStks.totalLen]; simp; omega, eStepIter_succ p MR 0 _ _ ?_⟩
        simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      | cons _ _ => simp at hu
    | succ n ih =>
      intro u sStk vAcc nAcc hu
      cases u with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], vStk := vAcc, sStk := sStk, nStk := nAcc }, by simp, rfl,
          by dsimp only [EPreStks.totalLen]; simp; omega, eStepIter_succ p MR 0 _ _ ?_⟩
        simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      | cons b r =>
        cases b with
        | false =>
          dsimp only [undelimit]
          rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append,
            List.length_nil, List.replicate_zero, List.nil_append]
          refine eStepIter_succ p MR 0 _ _ ?_
          simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
        | true =>
          cases r with
          | nil =>
            dsimp only [undelimit]
            refine ⟨1, { inp := [], vStk := vAcc, sStk := sStk, nStk := nAcc }, by simp, rfl,
              by dsimp only [EPreStks.totalLen]; simp; omega, eStepIter_succ p MR 0 _ _ ?_⟩
            simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
          | cons c rest =>
            have hst : TM2.step (pextProg p MR)
                (mkECfg p MR (some (.inl .parseV)) (.inl none)
                  { inp := true :: c :: rest, vStk := vAcc, sStk := sStk, nStk := nAcc } (empMR MR)) =
              some (mkECfg p MR (some (.inl .parseV)) (.inl none)
                { inp := rest, vStk := c :: vAcc, sStk := sStk, nStk := true :: nAcc } (empMR MR)) := by
              simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
            have hrec := ih rest sStk (c :: vAcc) (true :: nAcc) (by simp at hu; omega)
            have hu1 : undelimit (true :: c :: rest) =
                (undelimit rest).map (fun pr => (c :: pr.1, pr.2)) := rfl
            rw [hu1]
            cases hr : undelimit rest with
            | none =>
              rw [hr] at hrec; dsimp only [Option.map_none] at hrec ⊢
              rcases hrec with ⟨t, st, ht, hout, hlen, hrun⟩
              refine ⟨t + 1, st, by simp; omega, hout, by simp at hlen ⊢; omega, ?_⟩
              rw [eStepIter_succ p MR t _ _ hst]; exact hrun
            | some pr =>
              rw [hr] at hrec; dsimp only [Option.map_some] at hrec ⊢
              rw [List.length_cons, eStepIter_succ p MR (pr.1.length + 1) _ _ hst, hrec]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append,
                replicate_true_append_cons]
  exact fun u sStk vAcc nAcc => haux u.length u sStk vAcc nAcc (le_refl _)

private lemma run_parsePre :
    ∀ (rest vStk preAcc sStk nStk : List Bool),
      match undelimit rest with
      | none =>
        ∃ (t : ℕ) (st : EPreStks),
          t ≤ rest.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ rest.length + vStk.length + preAcc.length + sStk.length + nStk.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parsePre)) (.inl none)
              { inp := rest, vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk }
              (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none) st (empMR MR))
      | some (pre, pad) =>
        eStepIter p MR (pre.length + 1)
          (mkECfg p MR (some (.inl .parsePre)) (.inl none)
            { inp := rest, vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk }
            (empMR MR)) =
        some (mkECfg p MR (some (.inl .moveS)) (.inl none)
          { inp := pad, vStk := vStk, preStk := pre.reverse ++ preAcc,
            sStk := sStk, nStk := nStk } (empMR MR)) := by
  have haux : ∀ (n : ℕ) (rest vStk preAcc sStk nStk : List Bool), rest.length ≤ n →
      match undelimit rest with
      | none =>
        ∃ (t : ℕ) (st : EPreStks),
          t ≤ rest.length + 1 ∧ st.out = [] ∧
          st.totalLen ≤ rest.length + vStk.length + preAcc.length + sStk.length + nStk.length ∧
          eStepIter p MR t
            (mkECfg p MR (some (.inl .parsePre)) (.inl none)
              { inp := rest, vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk }
              (empMR MR)) =
          some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none) st (empMR MR))
      | some (pre, pad) =>
        eStepIter p MR (pre.length + 1)
          (mkECfg p MR (some (.inl .parsePre)) (.inl none)
            { inp := rest, vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk }
            (empMR MR)) =
        some (mkECfg p MR (some (.inl .moveS)) (.inl none)
          { inp := pad, vStk := vStk, preStk := pre.reverse ++ preAcc,
            sStk := sStk, nStk := nStk } (empMR MR)) := by
    intro n; induction n with
    | zero =>
      intro rest vStk preAcc sStk nStk hr
      cases rest with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk },
          by simp, rfl, by dsimp only [EPreStks.totalLen]; simp, eStepIter_succ p MR 0 _ _ ?_⟩
        simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      | cons _ _ => simp at hr
    | succ n ih =>
      intro rest vStk preAcc sStk nStk hr
      cases rest with
      | nil =>
        dsimp only [undelimit]
        refine ⟨1, { inp := [], vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk },
          by simp, rfl, by dsimp only [EPreStks.totalLen]; simp, eStepIter_succ p MR 0 _ _ ?_⟩
        simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
      | cons b r =>
        cases b with
        | false =>
          dsimp only [undelimit]
          rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
          refine eStepIter_succ p MR 0 _ _ ?_
          simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
        | true =>
          cases r with
          | nil =>
            dsimp only [undelimit]
            refine ⟨1, { inp := [], vStk := vStk, preStk := preAcc, sStk := sStk, nStk := nStk },
              by simp, rfl, by dsimp only [EPreStks.totalLen]; simp, eStepIter_succ p MR 0 _ _ ?_⟩
            simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
          | cons c tail =>
            have hst : TM2.step (pextProg p MR)
                (mkECfg p MR (some (.inl .parsePre)) (.inl none)
                  { inp := true :: c :: tail, vStk := vStk, preStk := preAcc,
                    sStk := sStk, nStk := nStk } (empMR MR)) =
              some (mkECfg p MR (some (.inl .parsePre)) (.inl none)
                { inp := tail, vStk := vStk, preStk := c :: preAcc,
                  sStk := sStk, nStk := nStk } (empMR MR)) := by
              simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
            have hrec := ih tail vStk (c :: preAcc) sStk nStk (by simp at hr; omega)
            have hu1 : undelimit (true :: c :: tail) =
                (undelimit tail).map (fun pr => (c :: pr.1, pr.2)) := rfl
            rw [hu1]
            cases hrt : undelimit tail with
            | none =>
              rw [hrt] at hrec; dsimp only [Option.map_none] at hrec ⊢
              rcases hrec with ⟨t, st, ht, hout, hlen, hrun⟩
              refine ⟨t + 1, st, by simp; omega, hout, by simp at hlen ⊢; omega, ?_⟩
              rw [eStepIter_succ p MR t _ _ hst]; exact hrun
            | some pr =>
              rw [hrt] at hrec; dsimp only [Option.map_some] at hrec ⊢
              rw [List.length_cons, eStepIter_succ p MR (pr.1.length + 1) _ _ hst, hrec]
              simp only [List.reverse_cons, List.append_assoc, List.singleton_append]
  exact fun rest vStk preAcc sStk nStk => haux rest.length rest vStk preAcc sStk nStk (le_refl _)

private lemma run_moveS (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .moveS)) (.inl none)
          { st with sStk := l, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .catPS)) (.inl none)
        { st with sStk := [], tmp1 := l.reverse ++ acc } (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .moveS)) (.inl none)
          { st with sStk := b :: t, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .moveS)) (.inl none)
        { st with sStk := t, tmp1 := b :: acc } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_catPS (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .catPS)) (.inl none)
          { st with preStk := acc, tmp1 := l } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
        { st with preStk := l.reverse ++ acc, tmp1 := [] } (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .catPS)) (.inl none)
          { st with preStk := acc, tmp1 := b :: t } (empMR MR)) =
      some (mkECfg p MR (some (.inl .catPS)) (.inl none)
        { st with preStk := b :: acc, tmp1 := t } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_hMulMove (j : Fin p.natDegree) (st : EPreStks) :
    ∀ (a b : ℕ),
      eStepIter p MR (a + 1)
        (mkECfg p MR (some (.inl (.hMulMove j))) (.inl none)
          { st with pStk := List.replicate a true, tmp1 := List.replicate b true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
        { st with pStk := [], tmp1 := List.replicate (a + b) true } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro b; rw [Nat.zero_add]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl (.hMulMove j))) (.inl none)
          { st with pStk := List.replicate (a + 1) true, tmp1 := List.replicate b true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulMove j))) (.inl none)
        { st with pStk := List.replicate a true, tmp1 := List.replicate (b + 1) true } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [eStepIter_succ p MR (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_hMulCopy (j : Fin p.natDegree) (st : EPreStks) :
    ∀ (a b e : ℕ),
      eStepIter p MR (a + 1)
        (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
          { st with
            nStk := List.replicate a true, pStk := List.replicate b true,
            tmp2 := List.replicate e true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
        { st with
          nStk := [], pStk := List.replicate (a + b) true,
          tmp2 := List.replicate (a + e) true } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro b e; simp only [Nat.zero_add]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ a ih =>
    intro b e
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
          { st with
            nStk := List.replicate (a + 1) true, pStk := List.replicate b true,
            tmp2 := List.replicate e true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
        { st with
          nStk := List.replicate a true, pStk := List.replicate (b + 1) true,
          tmp2 := List.replicate (e + 1) true } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [eStepIter_succ p MR (a + 1) _ _ hst, ih (b + 1) (e + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega, show a + (e + 1) = a + 1 + e by omega]

private lemma run_hMulRest (j : Fin p.natDegree) (st : EPreStks) :
    ∀ (a b : ℕ),
      eStepIter p MR (a + 1)
        (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
          { st with nStk := List.replicate b true, tmp2 := List.replicate a true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
        { st with nStk := List.replicate (a + b) true, tmp2 := [] } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro b; rw [Nat.zero_add]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ a ih =>
    intro b
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
          { st with nStk := List.replicate b true, tmp2 := List.replicate (a + 1) true } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulRest j))) (.inl none)
        { st with nStk := List.replicate (b + 1) true, tmp2 := List.replicate a true } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    rw [eStepIter_succ p MR (a + 1) _ _ hst, ih (b + 1)]
    rw [show a + (b + 1) = a + 1 + b by omega]

private lemma run_hMulOuter (j : Fin p.natDegree) (st : EPreStks) (n : ℕ) :
    ∀ (a acc : ℕ),
      eStepIter p MR (a * (2 * n + 3) + 1)
        (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate acc true,
            tmp1 := List.replicate a true, tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate (a * n + acc) true,
          tmp1 := [], tmp2 := [] } (empMR MR)) := by
  intro a; induction a with
  | zero =>
    intro acc; simp only [Nat.zero_mul, Nat.zero_add]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ a ih =>
    intro acc
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl (.hMulOuter j))) (.inl none)
          { st with
            nStk := List.replicate n true, pStk := List.replicate acc true,
            tmp1 := List.replicate (a + 1) true, tmp2 := [] } (empMR MR)) =
      some (mkECfg p MR (some (.inl (.hMulCopy j))) (.inl none)
        { st with
          nStk := List.replicate n true, pStk := List.replicate acc true,
          tmp1 := List.replicate a true, tmp2 := [] } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
        List.replicate_succ]
    have s1 : eStepIter p MR 1 _ = some _ := eStepIter_succ p MR 0 _ _ hst
    have s2 := run_hMulCopy p MR j { st with tmp1 := List.replicate a true } n acc 0
    simp only [List.replicate_zero, Nat.add_zero] at s2
    have s3 := run_hMulRest p MR j
      { st with pStk := List.replicate (n + acc) true, tmp1 := List.replicate a true } n 0
    simp only [List.replicate_zero, Nat.add_zero] at s3
    have s4 := ih (n + acc)
    have c1 := eStepIter_trans p MR s1 s2
    have c2 := eStepIter_trans p MR c1 s3
    have c3 := eStepIter_trans p MR c2 s4
    rw [show 1 + (n + 1) + (n + 1) + (a * (2 * n + 3) + 1) = (a + 1) * (2 * n + 3) + 1 by ring,
        show a * n + (n + acc) = (a + 1) * n + acc by ring] at c3
    exact c3

private lemma run_horner_from (st : EPreStks) (n : ℕ) :
    ∀ (rem : ℕ) (j : Fin (p.natDegree + 1)), p.natDegree - j.val = rem →
      ∃ t ≤ (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        eStepIter p MR t
          (mkECfg p MR (some (.inl (.hAdd j))) (.inl none)
            { st with
              nStk := List.replicate n true,
              pStk := List.replicate (hornerAcc p p.natDegree n j.val * n) true,
              tmp1 := [], tmp2 := [] } (empMR MR)) =
        some (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
          { st with
            nStk := List.replicate n true,
            pStk := List.replicate (p.eval n) true,
            tmp1 := [], tmp2 := [] } (empMR MR)) := by
  intro rem; induction rem with
  | zero =>
    intro j hj
    have hj_eq : j.val = p.natDegree := by omega
    have hnotlt : ¬ j.val < p.natDegree := by omega
    have hpush :
        List.replicate (p.coeff (p.natDegree - j.val)) true ++
        List.replicate (hornerAcc p p.natDegree n j.val * n) true =
        List.replicate (p.eval n) true := by
      rw [← List.replicate_add]
      congr 1
      have hfull := hornerAcc_full p p.natDegree n (le_refl _)
      rw [← hfull]
      have h1 : hornerAcc p p.natDegree n (p.natDegree + 1) =
          hornerAcc p p.natDegree n (j.val + 1) := by rw [hj_eq]
      rw [h1, hornerAcc]; omega
    refine ⟨1, by nlinarith, eStepIter_succ p MR 0 _ _ ?_⟩
    simp only [TM2.step, pextProg, mkECfg, stepAux_pushTruesE, EPreStks.get, EPreStks.set,
      hpush, hnotlt, dite_false, TM2.stepAux]
  | succ rem ih =>
    intro j hj
    have hlt : j.val < p.natDegree := by omega
    set A := hornerAcc p p.natDegree n (j.val + 1)
    have hpush :
        List.replicate (p.coeff (p.natDegree - j.val)) true ++
        List.replicate (hornerAcc p p.natDegree n j.val * n) true =
        List.replicate A true := by
      rw [← List.replicate_add]
      congr 1; simp only [A, hornerAcc]; omega
    have s1 : eStepIter p MR 1
        (mkECfg p MR (some (.inl (.hAdd j))) (.inl none)
          { st with
            nStk := List.replicate n true,
            pStk := List.replicate (hornerAcc p p.natDegree n j.val * n) true,
            tmp1 := [], tmp2 := [] } (empMR MR)) =
        some (mkECfg p MR (some (.inl (.hMulMove ⟨j.val, hlt⟩))) (.inl none)
          { st with
            nStk := List.replicate n true,
            pStk := List.replicate A true, tmp1 := [], tmp2 := [] } (empMR MR)) := by
      refine eStepIter_succ p MR 0 _ _ ?_
      simp only [TM2.step, pextProg, mkECfg, stepAux_pushTruesE, EPreStks.get, EPreStks.set,
        hpush, hlt, dite_true, TM2.stepAux]
    have s2 := run_hMulMove p MR ⟨j.val, hlt⟩
      { st with nStk := List.replicate n true, tmp2 := [] } A 0
    simp only [List.replicate_zero, Nat.add_zero] at s2
    have s3 := run_hMulOuter p MR ⟨j.val, hlt⟩ st n A 0
    simp only [List.replicate_zero, Nat.add_zero] at s3
    obtain ⟨t', ht', s4⟩ := ih ⟨j.val + 1, by omega⟩ (by dsimp only; omega)
    have c1 := eStepIter_trans p MR s1 s2
    have c2 := eStepIter_trans p MR c1 s3
    have c3 := eStepIter_trans p MR c2 s4
    refine ⟨_, ?_, c3⟩
    have hA : A ≤ p.eval (n + 1) :=
      hornerAcc_le_eval_succ p p.natDegree n (j.val + 1) (le_refl _) (by omega)
    have hstage : 1 + (A + 1) + (A * (2 * n + 3) + 1) ≤ p.eval (n + 1) * (2 * n + 4) + 3 := by
      have hmul : A * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) := Nat.mul_le_mul_right _ hA
      nlinarith
    have hmul_add : (rem + 1 + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) =
        (p.eval (n + 1) * (2 * n + 4) + 3) + (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) := by
      ring
    linarith

private lemma run_horner (st : EPreStks) (n : ℕ) :
    ∃ t ≤ (p.natDegree + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
      eStepIter p MR t
        (mkECfg p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩))) (.inl none)
          { st with nStk := List.replicate n true, pStk := [], tmp1 := [], tmp2 := [] }
          (empMR MR)) =
      some (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
        { st with
          nStk := List.replicate n true,
          pStk := List.replicate (p.eval n) true,
          tmp1 := [], tmp2 := [] } (empMR MR)) := by
  have h := run_horner_from p MR st n p.natDegree ⟨0, Nat.zero_lt_succ _⟩ (by simp)
  simpa [hornerAcc] using h

private lemma run_cmpPS_le (st : EPreStks) :
    ∀ (l acc : List Bool) (pn : ℕ), l.length ≤ pn →
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
          { st with preStk := l, pStk := List.replicate pn true, tmp1 := acc } (empMR MR)) =
      some (mkECfg p MR (some (.inl .restPS)) (.inl none)
        { st with
          preStk := [], pStk := List.replicate (pn - l.length) true,
          tmp1 := l.reverse ++ acc } (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro acc pn _
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.length_nil, Nat.sub_zero,
      List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc pn hle
    cases pn with
    | zero => simp at hle
    | succ pn =>
      rw [List.length_cons]
      have hst : TM2.step (pextProg p MR)
          (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
            { st with preStk := b :: t, pStk := List.replicate (pn + 1) true, tmp1 := acc }
            (empMR MR)) =
        some (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
          { st with preStk := t, pStk := List.replicate pn true, tmp1 := b :: acc }
          (empMR MR)) := by
        simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih (b :: acc) pn (by simp at hle; omega)]
      simp only [List.reverse_cons, List.append_assoc, List.singleton_append, Nat.succ_sub_succ]

private lemma run_cmpPS_gt (st : EPreStks) :
    ∀ (pn : ℕ) (l acc : List Bool), pn < l.length →
      ∃ st' : EPreStks, st'.out = st.out ∧
        st'.totalLen ≤ ({ st with preStk := l, pStk := [], tmp1 := acc } : EPreStks).totalLen ∧
        eStepIter p MR (pn + 1)
          (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
            { st with preStk := l, pStk := List.replicate pn true, tmp1 := acc } (empMR MR)) =
        some (mkECfg p MR (some (.inl (.drainAll false 0))) (.inl none) st' (empMR MR)) := by
  intro pn; induction pn with
  | zero =>
    intro l acc hlt
    cases l with
    | nil => simp at hlt
    | cons b t =>
      refine ⟨{ st with preStk := t, pStk := [], tmp1 := b :: acc }, rfl,
        by dsimp only [EPreStks.totalLen]; simp; omega, eStepIter_succ p MR 0 _ _ ?_⟩
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | succ pn ih =>
    intro l acc hlt
    cases l with
    | nil => simp at hlt
    | cons b t =>
      have hst : TM2.step (pextProg p MR)
          (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
            { st with preStk := b :: t, pStk := List.replicate (pn + 1) true, tmp1 := acc }
            (empMR MR)) =
        some (mkECfg p MR (some (.inl .cmpPS)) (.inl none)
          { st with preStk := t, pStk := List.replicate pn true, tmp1 := b :: acc }
          (empMR MR)) := by
        simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set,
          List.replicate_succ]
      obtain ⟨st', hout, hlen, hrun⟩ := ih t (b :: acc) (by simp at hlt; omega)
      refine ⟨st', hout, ?_, ?_⟩
      · dsimp only [EPreStks.totalLen] at hlen ⊢; simp at hlen ⊢; omega
      · rw [eStepIter_succ p MR (pn + 1) _ _ hst]; exact hrun

private lemma run_restPS (st : EPreStks) :
    ∀ (l acc : List Bool),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .restPS)) (.inl none)
          { st with preStk := acc, tmp1 := l } (empMR MR)) =
      some (mkECfg p MR (some (.inl .emitPS)) (.inl none)
        { st with preStk := l.reverse ++ acc, tmp1 := [] } (empMR MR)) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .restPS)) (.inl none)
          { st with preStk := acc, tmp1 := b :: t } (empMR MR)) =
      some (mkECfg p MR (some (.inl .restPS)) (.inl none)
        { st with preStk := b :: acc, tmp1 := t } (empMR MR)) := by
      simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih (b :: acc)]
    simp only [List.reverse_cons, List.append_assoc, List.singleton_append]

private lemma run_emitPS (st : EPreStks) :
    ∀ (l : List Bool) (acc : List (MR.tm.Γ MR.tm.k₀)),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .emitPS)) (.inl none)
          { st with preStk := l }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkECfg p MR (some (.inl .emitV)) (.inl none)
        { st with preStk := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (MR.inputAlphabet.invFun false ::
            (List.map MR.inputAlphabet.invFun (bitEncode l.reverse) ++ acc)))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, bitEncode_list_nil,
      List.map_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp only [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, update_mkEStk_inl,
      mkEStk_inr, update_mkEStk_inr, EPreStks.get, EPreStks.set, List.head?_nil, List.tail_nil,
      Option.isSome_none, cond_false, Function.update_self, Function.update_idem]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .emitPS)) (.inl none)
          { st with preStk := b :: t }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkECfg p MR (some (.inl .emitPS)) (.inl none)
        { st with preStk := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun b ::
            MR.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, update_mkEStk_inl,
        mkEStk_inr, update_mkEStk_inr, EPreStks.get, EPreStks.set, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, Function.update_self, Function.update_idem]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, bitEncode_list_append, bitEncode_list_cons, bitEncode_list_nil,
      List.map_append, List.map_cons, List.map_nil, List.append_assoc, List.cons_append,
      List.nil_append]

private lemma run_emitV (st : EPreStks) :
    ∀ (l : List Bool) (acc : List (MR.tm.Γ MR.tm.k₀)),
      eStepIter p MR (l.length + 1)
        (mkECfg p MR (some (.inl .emitV)) (.inl none)
          { st with vStk := l }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkECfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState)
        { st with vStk := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (List.map MR.inputAlphabet.invFun (delimitBitBody l.reverse) ++ acc))) := by
  intro l; induction l with
  | nil =>
    intro acc
    rw [show ([] : List Bool).length + 1 = 1 from rfl, List.reverse_nil, delimitBitBody,
      List.map_nil, List.nil_append]
    refine eStepIter_succ p MR 0 _ _ ?_
    simp [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, EPreStks.get, EPreStks.set]
  | cons b t ih =>
    intro acc
    rw [List.length_cons]
    have hst : TM2.step (pextProg p MR)
        (mkECfg p MR (some (.inl .emitV)) (.inl none)
          { st with vStk := b :: t }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ acc)) =
      some (mkECfg p MR (some (.inl .emitV)) (.inl none)
        { st with vStk := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun true ::
            MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun b ::
            MR.inputAlphabet.invFun true :: MR.inputAlphabet.invFun false :: acc))) := by
      simp only [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inl, update_mkEStk_inl,
        mkEStk_inr, update_mkEStk_inr, EPreStks.get, EPreStks.set, List.head?_cons, List.tail_cons,
        Option.isSome_some, cond_true, Option.getD_some, Function.update_self, Function.update_idem]
    rw [eStepIter_succ p MR (t.length + 1) _ _ hst, ih]
    simp only [List.reverse_cons, delimitBitBody_append, delimitBitBody, List.map_append,
      List.map_cons, List.map_nil, List.append_assoc, List.cons_append, List.nil_append]

private noncomputable def pextTimePoly : Polynomial ℕ :=
  Polynomial.C 25 * Polynomial.X + Polynomial.C 40 +
  p.comp (Polynomial.X + Polynomial.C 1) +
  Polynomial.C (p.natDegree + 1) *
    (p.comp (Polynomial.X + Polynomial.C 1) * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) +
      Polynomial.C 3) +
  MR.time

private lemma pextTimePoly_eval (N : ℕ) :
    (pextTimePoly p MR).eval N =
    25 * N + 40 + p.eval (N + 1) +
    (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
    MR.time.eval N := by
  simp only [pextTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X, Polynomial.eval_comp]

private lemma pext_exists_steps (us : List Bool × List Bool) :
    ∃ t ≤ (pextTimePoly p MR).eval (bitEncode us).length,
      eStepIter p MR t
        (initList (pextTM p MR) (List.map (Equiv.refl Bool).invFun (bitEncode us))) =
      some (haltList (pextTM p MR)
        (List.map (Equiv.refl Bool).invFun [pextSpec p R us])) := by
  rcases us with ⟨u, s⟩
  set N := (bitEncode (u, s)).length
  have hN : N = 6 * u.length + 1 + 3 * s.length := bitEncode_pair_len u s
  have hu_le : u.length ≤ N := by omega
  have hs_le : s.length ≤ N := by omega
  have hPT : (pextTimePoly p MR).eval N =
      25 * N + 40 + p.eval (N + 1) +
      (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) +
      MR.time.eval N := pextTimePoly_eval p MR N
  have hinit : initList (pextTM p MR) (List.map (Equiv.refl Bool).invFun (bitEncode (u, s))) =
      mkECfg p MR (some (.inl .decodeU)) (.inl none)
        { inp := delimit (bitEncode u) ++ bitEncode s } (empMR MR) := by
    dsimp only [initList, mkECfg, pextTM]
    congr 1; funext j; rcases j with j | j
    · cases j <;> simp [mkEStk, EPreStks.get, bitEncode_pair]
    · simp [mkEStk, empMR]
  have s0a := run_decodeU p MR u s []
  simp only [List.append_nil] at s0a
  have s0b := run_decodeS p MR s u.reverse []
  simp only [List.append_nil] at s0b
  have s0c := run_revU p MR u.reverse [] s.reverse
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at s0c
  have c0 := eStepIter_trans p MR (eStepIter_trans p MR s0a s0b) s0c
  have hpv := run_parseV p MR u s.reverse [] []
  simp only [List.length_nil, add_zero, List.append_nil] at hpv
  dsimp only [pextSpec]
  cases hu_und : undelimit u with
  | none =>
    rw [hu_und] at hpv; dsimp only at hpv ⊢
    rcases hpv with ⟨tpv, stF, htpv, houtF, hlenF, hrunPv⟩
    have sDrain := run_drainAll p MR false stF houtF
    have cF := eStepIter_trans p MR (eStepIter_trans p MR c0 hrunPv) sDrain
    rw [← hinit] at cF
    refine ⟨_, ?_, cF⟩
    rw [List.length_reverse] at hlenF
    rw [hPT]; linarith [Nat.zero_le (p.eval (N + 1)),
      Nat.zero_le ((p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3)),
      Nat.zero_le (MR.time.eval N)]
  | some pr1 =>
    rcases pr1 with ⟨v, rest⟩
    rw [hu_und] at hpv; dsimp only at hpv ⊢
    have hvrest := undelimit_length_le u v rest hu_und
    have c1 := eStepIter_trans p MR c0 hpv
    have hpp := run_parsePre p MR rest v.reverse [] s.reverse (List.replicate v.length true)
    simp only [List.length_nil, add_zero, List.append_nil] at hpp
    cases hr_und : undelimit rest with
    | none =>
      rw [hr_und] at hpp; dsimp only at hpp ⊢
      rcases hpp with ⟨tpp, stF, htpp, houtF, hlenF, hrunPp⟩
      have sDrain := run_drainAll p MR false stF houtF
      have cF := eStepIter_trans p MR (eStepIter_trans p MR c1 hrunPp) sDrain
      rw [← hinit] at cF
      refine ⟨_, ?_, cF⟩
      simp only [List.length_reverse, List.length_replicate] at hlenF
      rw [hPT]; linarith [Nat.zero_le (p.eval (N + 1)),
        Nat.zero_le ((p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3)),
        Nat.zero_le (MR.time.eval N)]
    | some pr2 =>
      rcases pr2 with ⟨pre, pad⟩
      rw [hr_und] at hpp; dsimp only at hpp ⊢
      have hprepad := undelimit_length_le rest pre pad hr_und
      have sMS := run_moveS p MR
        { inp := pad, vStk := v.reverse, preStk := pre.reverse,
          nStk := List.replicate v.length true } s.reverse []
      simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sMS
      have sCat := run_catPS p MR
        { inp := pad, vStk := v.reverse, nStk := List.replicate v.length true } s pre.reverse
      rw [← List.reverse_append] at sCat
      obtain ⟨tH, htH, sHorner⟩ := run_horner p MR
        { inp := pad, vStk := v.reverse, preStk := (pre ++ s).reverse } v.length
      have htH_le : tH ≤ (p.natDegree + 1) * (p.eval (N + 1) * (2 * N + 4) + 3) := by
        have hp1 : p.eval (v.length + 1) ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
        have hmul : p.eval (v.length + 1) * (2 * v.length + 4) ≤ p.eval (N + 1) * (2 * N + 4) :=
          Nat.mul_le_mul hp1 (by omega)
        exact htH.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_right hmul 3))
      have hp_le : p.eval v.length ≤ p.eval (N + 1) := eval_mono_nat p (by omega)
      have c2 := eStepIter_trans p MR (eStepIter_trans p MR c1 hpp)
        (eStepIter_trans p MR sMS (eStepIter_trans p MR sCat sHorner))
      by_cases hps_ok : (pre ++ s).length ≤ p.eval v.length
      · have hspec : (decide ((pre ++ s).length ≤ p.eval v.length) && R (v, pre ++ s)) =
            R (v, pre ++ s) := by rw [decide_eq_true hps_ok]; simp
        rw [hspec]
        have sCmp := run_cmpPS_le p MR
          { inp := pad, vStk := v.reverse, nStk := List.replicate v.length true }
          (pre ++ s).reverse [] (p.eval v.length) (by simp only [List.length_reverse]; exact hps_ok)
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sCmp
        set remP := p.eval v.length - (pre ++ s).length
        have sRest := run_restPS p MR
          { inp := pad, vStk := v.reverse, nStk := List.replicate v.length true,
            pStk := List.replicate remP true } (pre ++ s) []
        simp only [List.append_nil] at sRest
        set stHold : EPreStks :=
          { inp := pad, nStk := List.replicate v.length true, pStk := List.replicate remP true }
        have hempK0 : (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ []) = empMR MR := by
          funext k; dsimp only [Function.update, empMR]; split_ifs with h
          · subst h; rfl
          · rfl
        have sEmitPS := run_emitPS p MR { stHold with vStk := v.reverse } (pre ++ s).reverse []
        simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at sEmitPS
        rw [hempK0] at sEmitPS
        have sEmitV := run_emitV p MR stHold v.reverse
          (MR.inputAlphabet.invFun false ::
            List.map MR.inputAlphabet.invFun (bitEncode (pre ++ s)))
        simp only [List.length_reverse, List.reverse_reverse] at sEmitV
        have hBitEq :
            List.map MR.inputAlphabet.invFun (delimitBitBody v) ++
              MR.inputAlphabet.invFun false ::
                List.map MR.inputAlphabet.invFun (bitEncode (pre ++ s)) =
            List.map MR.inputAlphabet.invFun (bitEncode (v, pre ++ s)) := by
          simp only [bitEncode_pair, ← delimitBitBody_append_false, List.append_assoc,
            List.map_append, List.map_cons, List.singleton_append]
        rw [hBitEq] at sEmitV
        have hmr := MR.outputsFun (v, pre ++ s)
        have hmr_init :
            mkECfg p MR (some (.inr MR.tm.main)) (.inr MR.tm.initialState) stHold
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode (v, pre ++ s)))) =
            liftMRCfg p MR stHold
              (initList MR.tm (List.map MR.inputAlphabet.invFun (bitEncode (v, pre ++ s)))) := by
          dsimp only [liftMRCfg, initList, mkECfg]
          congr 1; funext j; rcases j with j | j
          · rfl
          · dsimp only [mkEStk, Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
        have hmr_halt :
            liftMRCfg p MR stHold
              (haltList MR.tm (List.map MR.outputAlphabet.invFun (bitEncode (R (v, pre ++ s))))) =
            mkECfg p MR (some (.inl .afterMR)) (.inl none) stHold
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (v, pre ++ s))]) := by
          dsimp only [liftMRCfg, haltList, mkECfg, bitEncode_bool, List.map_cons, List.map_nil]
          congr 1; funext j; rcases j with j | j
          · rfl
          · dsimp only [mkEStk, Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
        have sMR := run_MR_iter p MR stHold hmr.steps _ _ hmr.evals_in_steps
        dsimp only [bitEncode] at hmr_init hmr_halt
        rw [← hmr_init, hmr_halt] at sMR
        have hAfterStep : ∀ b : Bool, TM2.step (pextProg p MR)
            (mkECfg p MR (some (.inl .afterMR)) (.inl none) stHold
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b])) =
          some (mkECfg p MR (some (.inl (.drainAll b 0))) (.inl none) stHold (empMR MR)) := by
          intro b
          have hclear :
              (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                  (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b])
                MR.tm.k₁ []) = empMR MR := by
            funext k; dsimp only [Function.update, empMR]; split_ifs with h
            · subst h; rfl
            · rfl
          have hinv : MR.outputAlphabet.toFun (MR.outputAlphabet.invFun b) = b :=
            MR.outputAlphabet.right_inv b
          cases b
          · simp only [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inr,
              Function.update_self, List.head?_cons, Option.map_some, update_mkEStk_inr,
              List.tail_cons, Option.getD_some, hinv, cond_false, hclear]
          · simp only [TM2.step, pextProg, TM2.stepAux, mkECfg, eOpt, mkEStk_inr,
              Function.update_self, List.head?_cons, Option.map_some, update_mkEStk_inr,
              List.tail_cons, Option.getD_some, hinv, cond_true, hclear]
        have sAfter : eStepIter p MR 1 _ = some _ :=
          eStepIter_succ p MR 0 _ _ (hAfterStep (R (v, pre ++ s)))
        have sDrain := run_drainAll p MR (R (v, pre ++ s)) stHold rfl
        have c3 := eStepIter_trans p MR
          (eStepIter_trans p MR (eStepIter_trans p MR c2 sCmp) sRest)
          (eStepIter_trans p MR sEmitPS
            (eStepIter_trans p MR sEmitV
              (eStepIter_trans p MR sMR (eStepIter_trans p MR sAfter sDrain))))
        rw [← hinit] at c3
        refine ⟨_, ?_, c3⟩
        have hmr_le : hmr.steps ≤ MR.time.eval N := by
          have h0 := hmr.steps_le_m
          have hlen_vp : (bitEncode (v, pre ++ s)).length ≤ N := by
            have := bitEncode_pair_len v (pre ++ s)
            simp only [List.length_append] at this
            omega
          dsimp only [bitEncode] at hlen_vp ⊢
          exact h0.trans (eval_mono_nat MR.time hlen_vp)
        have hHoldLen : stHold.totalLen ≤ pad.length + v.length + p.eval v.length := by
          dsimp only [stHold, EPreStks.totalLen, remP]
          simp only [List.length_nil, List.length_replicate]; omega
        have hps_len : (pre ++ s).length = pre.length + s.length := List.length_append
        rw [hPT]; linarith
      · have hspec : (decide ((pre ++ s).length ≤ p.eval v.length) && R (v, pre ++ s)) =
            false := by rw [decide_eq_false hps_ok]; simp
        rw [hspec]
        obtain ⟨stF, houtF, hlenF, sCmp⟩ := run_cmpPS_gt p MR
          { inp := pad, vStk := v.reverse, nStk := List.replicate v.length true }
          (p.eval v.length) (pre ++ s).reverse [] (by simp only [List.length_reverse]; exact Nat.lt_of_not_ge hps_ok)
        have sDrain := run_drainAll p MR false stF houtF
        have cF := eStepIter_trans p MR (eStepIter_trans p MR c2 sCmp) sDrain
        rw [← hinit] at cF
        refine ⟨_, ?_, cF⟩
        have hstF : stF.totalLen ≤ pad.length + v.length + (pre.length + s.length) + v.length := by
          dsimp only [EPreStks.totalLen] at hlenF ⊢
          simp only [List.length_nil, List.length_reverse, List.length_append,
            List.length_replicate] at hlenF
          omega
        rw [hPT]; linarith [Nat.zero_le (MR.time.eval N)]

private noncomputable def pextComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (pextSpec p R) where
  tm := pextTM p MR
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := pextTimePoly p MR
  outputsFun us :=
    { steps := (pext_exists_steps p MR us).choose
      evals_in_steps := (pext_exists_steps p MR us).choose_spec.2
      steps_le_m := (pext_exists_steps p MR us).choose_spec.1 }

end PExtMachine

end OMA.PneNPR2H3R2H1R1H1

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R2_H3_R2_H1_R1.H1 := by
  intro p R ⟨MR⟩
  exact ⟨OMA.PneNPR2H3R2H1R1H1.pextComputable p MR⟩
