import OMAReductions.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1

-- Credit: @Zauberio

/-!
# Proof of `ComplexityTheory.P_ne_NP.R16.H3.R1.H4.R1.H1`

We prove that the Hartmanis–Immerman–Sewelson census-and-bit-extraction tally language `T` lies in
`Σ₁ᴾ` (level `1` of the polynomial hierarchy).

Given sparsity degree `c`, witness polynomial `p`, and polynomial-time verifier `R` (computed by
`MR`), we encode an `NP`-witness for `(xs, ws)` as the flat self-delimiting stream
`encodeWitness xs ws = (xs.zip ws).flatMap (fun (x, w) => delimit x ++ delimit w)`.
We define a polynomial-time verifier `verifySpec c p R` and construct a `FinTM2` computing its
complement `D u = !(verifySpec c p R u)` (so `M := verifySpec c p R` satisfies `Mᶜ = D ∈ P`).
The machine decodes `u = delimit y ++ w`, checks `y ∈ {1}*`, computes `Nat.unpair` three times in
linear time via odd-number subtraction (`1 + 3 + ... + (2s - 1) = s²`), computes `n^c + c` and
`p.eval n` in unary, and verifies all `k` pairs `(x_j, w_j)` in sequence using a single-pass
left-to-right comparison for `val x_{j-1} < val x_j`, the embedded `MR.tm`, and a countdown on `r`
for the `(r - 1)`-th string's `i`-th bit.
-/

namespace OMA.PneNPR16H3R1H4R1H1

open Computability Turing ComplexityTheory BitstringEncoding StateTransition
open OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1 (eval_mono_nat)

/- =========================================================================
   Section 1: Bitstring encoding helpers and pure verifier specification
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

private def val (x : List Bool) : ℕ :=
  x.foldr (fun b acc => 2 * acc + cond b 1 0) 0

private lemma val_cons (b : Bool) (t : List Bool) :
    val (b :: t) = 2 * val t + if b then 1 else 0 := by
  cases b <;> rfl

/-- Single-pass left-to-right `<` comparison for equal-length LSB-first bitstrings. -/
private def ltValAux : List Bool → List Bool → Bool → Bool
  | [], [], acc => acc
  | a :: as, b :: bs, acc => ltValAux as bs (if a == b then acc else !a)
  | _, _, _ => false

private lemma ltValAux_iff :
    ∀ (x y : List Bool) (acc : Bool), x.length = y.length →
      (ltValAux x y acc = true ↔ val x < val y ∨ (val x = val y ∧ acc = true)) := by
  intro x
  induction x with
  | nil =>
    intro y acc hlen
    cases y with
    | nil => simp [ltValAux, val]
    | cons _ _ => simp at hlen
  | cons a as ih =>
    intro y acc hlen
    cases y with
    | nil => simp at hlen
    | cons b bs =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [ltValAux, ih bs _ hlen, val_cons, val_cons]
      cases a <;> cases b <;> cases acc <;> simp <;> omega

private lemma ltValAux_false_iff (x y : List Bool) (hlen : x.length = y.length) :
    ltValAux x y false = true ↔ val x < val y := by
  rw [ltValAux_iff x y false hlen]
  simp

private def encodeWitness : List (List Bool) → List (List Bool) → List Bool
  | [], _ => []
  | _, [] => []
  | x :: xs, w :: ws => delimit x ++ delimit w ++ encodeWitness xs ws

private lemma encodeWitness_length_le :
    ∀ (xs ws : List (List Bool)) (n Pn : ℕ),
      xs.length = ws.length →
      (∀ x ∈ xs, x.length = n) →
      (∀ j < xs.length, (ws[j]?.getD []).length ≤ Pn) →
      (encodeWitness xs ws).length ≤ xs.length * (2 * n + 2 * Pn + 2) := by
  intro xs
  induction xs with
  | nil =>
    intro ws _ _ _ _ _
    simp [encodeWitness]
  | cons x xs ih =>
    intro ws n Pn hlen hx hw
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      have hx0 : x.length = n := hx x (by simp)
      have hw0 : w.length ≤ Pn := by
        have := hw 0 (by simp)
        simpa using this
      have hrec := ih ws n Pn hlen (fun a ha => hx a (by simp [ha])) fun j hj => by
        have := hw (j + 1) (by simp; omega)
        simpa using this
      simp only [encodeWitness, List.length_append, length_delimit, List.length_cons, hx0]
      have hmul : (xs.length + 1) * (2 * n + 2 * Pn + 2) =
          xs.length * (2 * n + 2 * Pn + 2) + (2 * n + 2 * Pn + 2) := by ring
      omega

private def checkPrev : Option (List Bool) → List Bool → Bool
  | none, _ => true
  | some px, x => ltValAux px x false

private def checkPairs (R : List Bool × List Bool → Bool) (n Pn i : ℕ) :
    ℕ → ℕ → Option (List Bool) → Bool → List Bool → Bool
  | 0, _, _, bitOk, w => w.isEmpty && bitOk
  | kRem + 1, rRem, prev, bitOk, w =>
      match undelimit w with
      | none => false
      | some (curX, w1) =>
        match undelimit w1 with
        | none => false
        | some (curW, w2) =>
          if curX.length == n && decide (curW.length ≤ Pn) &&
             checkPrev prev curX &&
             R (curX, curW)
          then
            let rRem' := rRem - 1
            let bitOk' := if rRem == 1 then curX[i]?.getD false else bitOk
            checkPairs R n Pn i kRem rRem' (some curX) bitOk' w2
          else
            false

private def verifySpec (c : ℕ) (p : Polynomial ℕ) (R : List Bool × List Bool → Bool)
    (u : List Bool) : Bool :=
  match undelimit u with
  | none => false
  | some (y, w) =>
    if y.all id then
      let p1 := Nat.unpair y.length
      let nk := Nat.unpair p1.1
      let ri := Nat.unpair p1.2
      if nk.2 ≤ nk.1 ^ c + c then
        checkPairs R nk.1 (p.eval nk.1) ri.2 nk.2 ri.1 none (ri.1 == 0) w
      else false
    else false

private lemma checkPairs_zero_false (R : List Bool × List Bool → Bool) (n Pn i : ℕ) :
    ∀ (kRem : ℕ) (prev : Option (List Bool)) (w : List Bool),
      checkPairs R n Pn i kRem 0 prev false w = false := by
  intro kRem
  induction kRem with
  | zero =>
    intro prev w
    simp [checkPairs]
  | succ kRem ih =>
    intro prev w
    unfold checkPairs
    cases hu1 : undelimit w with
    | none => simp
    | some p1 =>
      dsimp only
      cases hu2 : undelimit p1.2 with
      | none => simp
      | some p2 =>
        dsimp only
        simp only [Nat.zero_sub, show ((0 : ℕ) == 1) = false from rfl, Bool.false_eq_true, ↓reduceIte]
        split_ifs
        · exact ih (some p1.1) p2.2
        · rfl

private lemma checkPairs_complete (R : List Bool × List Bool → Bool) (n Pn i : ℕ) :
    ∀ (xs ws : List (List Bool)) (rRem : ℕ) (prev : Option (List Bool)) (bitOk : Bool),
      ws.length = xs.length →
      (∀ x ∈ xs, x.length = n) →
      xs.Pairwise (fun a b => val a < val b) →
      (∀ px, prev = some px → px.length = n ∧ ∀ x ∈ xs, val px < val x) →
      (∀ j < xs.length, (ws[j]?.getD []).length ≤ Pn ∧ R (xs[j]?.getD [], ws[j]?.getD []) = true) →
      ((rRem = 0 ∧ bitOk = true) ∨
        (1 ≤ rRem ∧ rRem - 1 < xs.length ∧ (xs[rRem - 1]?.getD [])[i]?.getD false = true)) →
      checkPairs R n Pn i xs.length rRem prev bitOk (encodeWitness xs ws) = true := by
  intro xs
  induction xs with
  | nil =>
    intro ws rRem prev bitOk hlen _ _ _ _ hbit
    rcases hbit with ⟨_, hok⟩ | ⟨_, hlt, _⟩
    · simp [encodeWitness, checkPairs, hok]
    · simp at hlt
  | cons x xs ih =>
    intro ws rRem prev bitOk hlen hx hpw hprev hw hbit
    cases ws with
    | nil => simp at hlen
    | cons w ws =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.pairwise_cons] at hpw
      have hx0 : x.length = n := hx x (by simp)
      have hw0 : w.length ≤ Pn ∧ R (x, w) = true := by
        have := hw 0 (by simp)
        simpa using this
      have hcond : (x.length == n && decide (w.length ≤ Pn) &&
          checkPrev prev x && R (x, w)) = true := by
        cases prev with
        | none => simp [checkPrev, hx0, hw0.1, hw0.2]
        | some px =>
          obtain ⟨hpxlen, hpxlt⟩ := hprev px rfl
          have hlt := (ltValAux_false_iff px x (by omega)).2 (hpxlt x (by simp))
          simp [checkPrev, hx0, hw0.1, hw0.2, hlt]
      simp only [encodeWitness, List.length_cons, checkPairs, List.append_assoc,
        undelimit_delimit]
      rw [hcond, if_pos rfl]
      refine ih ws (rRem - 1) (some x) (if rRem == 1 then x[i]?.getD false else bitOk) hlen
        (fun a ha => hx a (by simp [ha])) hpw.2
        (fun px hpx => by
          injection hpx with hpx; subst hpx
          exact ⟨hx0, hpw.1⟩)
        (fun j hj => by
          have := hw (j + 1) (by simp; omega)
          simpa using this) ?_
      rcases hbit with ⟨hr0, hok⟩ | ⟨hr1, hlt, hget⟩
      · left; simp [hr0, hok]
      · by_cases heq1 : rRem = 1
        · left
          subst heq1
          simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte, true_and]
          simpa using hget
        · right
          have hge2 : 2 ≤ rRem := by omega
          have hlt' : rRem - 1 - 1 < xs.length := by simp at hlt; omega
          refine ⟨by omega, hlt', ?_⟩
          have hidx : rRem - 1 = (rRem - 1 - 1) + 1 := by omega
          rw [hidx] at hget
          simpa using hget

private lemma checkPairs_sound (R : List Bool × List Bool → Bool) (n Pn i : ℕ) :
    ∀ (kRem rRem : ℕ) (prev : Option (List Bool)) (bitOk : Bool) (w : List Bool),
      (∀ px, prev = some px → px.length = n) →
      ((rRem = 0 ∧ bitOk = true) ∨ (1 ≤ rRem ∧ bitOk = false)) →
      checkPairs R n Pn i kRem rRem prev bitOk w = true →
      ∃ xs ws : List (List Bool),
        xs.length = kRem ∧ ws.length = kRem ∧
        (∀ x ∈ xs, x.length = n) ∧
        xs.Pairwise (fun a b => val a < val b) ∧
        (∀ px, prev = some px → ∀ x ∈ xs, val px < val x) ∧
        (∀ j < kRem, (ws[j]?.getD []).length ≤ Pn ∧ R (xs[j]?.getD [], ws[j]?.getD []) = true) ∧
        (rRem = 0 ∨ (rRem - 1 < kRem ∧ (xs[rRem - 1]?.getD [])[i]?.getD false = true)) := by
  intro kRem
  induction kRem with
  | zero =>
    intro rRem prev bitOk w _ hrb hchk
    simp only [checkPairs, Bool.and_eq_true] at hchk
    refine ⟨[], [], rfl, rfl, by simp, List.Pairwise.nil, by simp, by simp, ?_⟩
    rcases hrb with ⟨hr0, _⟩ | ⟨_, hbf⟩
    · left; exact hr0
    · rw [hbf] at hchk; exact absurd hchk.2 (by decide)
  | succ kRem ih =>
    intro rRem prev bitOk w hprev hrb hchk
    unfold checkPairs at hchk
    cases hu1 : undelimit w with
    | none => rw [hu1] at hchk; simp at hchk
    | some p1 =>
      rw [hu1] at hchk; dsimp only at hchk
      cases hu2 : undelimit p1.2 with
      | none => rw [hu2] at hchk; simp at hchk
      | some p2 =>
        rw [hu2] at hchk; dsimp only at hchk
        by_cases hcond : (p1.1.length == n && decide (p2.1.length ≤ Pn) &&
            checkPrev prev p1.1 && R (p1.1, p2.1)) = true
        · rw [if_pos hcond] at hchk
          simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hcond
          rcases hcond with ⟨⟨⟨hxlen, hwlen⟩, hlt⟩, hR⟩
          have hbit_next :
              (rRem - 1 = 0 ∧ (if rRem == 1 then p1.1[i]?.getD false else bitOk) = true) ∨
              (1 ≤ rRem - 1 ∧ (if rRem == 1 then p1.1[i]?.getD false else bitOk) = false) := by
            rcases hrb with ⟨hr0, hok⟩ | ⟨hr1, hbf⟩
            · left; simp [hr0, hok]
            · by_cases heq1 : rRem = 1
              · subst heq1
                simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte] at hchk ⊢
                cases hbi : p1.1[i]?.getD false
                · rw [hbi, checkPairs_zero_false] at hchk
                  exact absurd hchk (by decide)
                · left; exact ⟨trivial, rfl⟩
              · right
                have hne1 : (rRem == 1) = false := beq_false_of_ne heq1
                simp [hne1, hbf]; omega
          obtain ⟨xs, ws, hxsl, hwsl, hxall, hpw, hgt, hjs, hbit_rec⟩ :=
            ih (rRem - 1) (some p1.1) (if rRem == 1 then p1.1[i]?.getD false else bitOk) p2.2
              (fun px hpx => by injection hpx with hpx; subst hpx; exact hxlen) hbit_next hchk
          refine ⟨p1.1 :: xs, p2.1 :: ws, by simp [hxsl], by simp [hwsl], ?_, ?_, ?_, ?_, ?_⟩
          · intro x hx
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hxlen
            · exact hxall x hx
          · rw [List.pairwise_cons]
            exact ⟨hgt p1.1 rfl, hpw⟩
          · intro px hpx x hx
            subst hpx
            have hlt1 : val px < val p1.1 :=
              (ltValAux_false_iff px p1.1 (by rw [hprev px rfl, hxlen])).1 hlt
            simp only [List.mem_cons] at hx
            rcases hx with rfl | hx
            · exact hlt1
            · exact Nat.lt_trans hlt1 (hgt p1.1 rfl x hx)
          · intro j hj
            cases j with
            | zero => simpa using And.intro hwlen hR
            | succ j => simpa using hjs j (by omega)
          · rcases hrb with ⟨hr0, _⟩ | ⟨hr1, hbf⟩
            · left; exact hr0
            · by_cases heq1 : rRem = 1
              · right
                subst heq1
                simp only [Nat.sub_self, beq_self_eq_true, ↓reduceIte] at hchk ⊢
                refine ⟨Nat.zero_lt_succ _, ?_⟩
                cases hbi : p1.1[i]?.getD false
                · rw [hbi, checkPairs_zero_false] at hchk
                  exact absurd hchk (by decide)
                · simpa using hbi
              · right
                rcases hbit_rec with h0 | ⟨hlt', hget'⟩
                · omega
                · refine ⟨by omega, ?_⟩
                  have hidx : rRem - 1 = (rRem - 1 - 1) + 1 := by omega
                  rw [hidx]
                  simpa using hget'
        · rw [if_neg hcond] at hchk
          exact absurd hchk (by decide)

/- =========================================================================
   Section 2: Unary Horner accumulator helpers
   ========================================================================= -/

private def hornerAcc (p : Polynomial ℕ) (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | k + 1 => hornerAcc p n k * n + p.coeff (p.natDegree - k)

private lemma hornerAcc_eval (p : Polynomial ℕ) (n : ℕ) :
    ∀ k ≤ p.natDegree + 1,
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

/- =========================================================================
   Section 3: Polynomial-time `FinTM2` computing `D u := !(verifySpec c p R u)`
   ========================================================================= -/

private inductive VPK
  | inp | nStk | kRem | rRem | iStk | pStk
  | prevX | curX | curW
  | uRem | uOdd | uS | uTmp | uOut1 | uOut2 | out
  deriving DecidableEq

private instance : Fintype VPK where
  elems := {.inp, .nStk, .kRem, .rRem, .iStk, .pStk, .prevX, .curX, .curW,
    .uRem, .uOdd, .uS, .uTmp, .uOut1, .uOut2, .out}
  complete := by intro x; cases x <;> simp

private structure VPreStks where
  inp : List Bool := []
  nStk : List Bool := []
  kRem : List Bool := []
  rRem : List Bool := []
  iStk : List Bool := []
  pStk : List Bool := []
  prevX : List Bool := []
  curX : List Bool := []
  curW : List Bool := []
  uRem : List Bool := []
  uOdd : List Bool := []
  uS : List Bool := []
  uTmp : List Bool := []
  uOut1 : List Bool := []
  uOut2 : List Bool := []
  out : List Bool := []

private def VPreStks.get (st : VPreStks) : VPK → List Bool
  | .inp => st.inp | .nStk => st.nStk | .kRem => st.kRem | .rRem => st.rRem
  | .iStk => st.iStk | .pStk => st.pStk | .prevX => st.prevX | .curX => st.curX
  | .curW => st.curW | .uRem => st.uRem | .uOdd => st.uOdd | .uS => st.uS
  | .uTmp => st.uTmp | .uOut1 => st.uOut1 | .uOut2 => st.uOut2 | .out => st.out

private def VPreStks.set (st : VPreStks) (k : VPK) (v : List Bool) : VPreStks :=
  match k with
  | .inp => { st with inp := v }
  | .nStk => { st with nStk := v }
  | .kRem => { st with kRem := v }
  | .rRem => { st with rRem := v }
  | .iStk => { st with iStk := v }
  | .pStk => { st with pStk := v }
  | .prevX => { st with prevX := v }
  | .curX => { st with curX := v }
  | .curW => { st with curW := v }
  | .uRem => { st with uRem := v }
  | .uOdd => { st with uOdd := v }
  | .uS => { st with uS := v }
  | .uTmp => { st with uTmp := v }
  | .uOut1 => { st with uOut1 := v }
  | .uOut2 => { st with uOut2 := v }
  | .out => { st with out := v }

@[simp] private lemma VPreStks.get_set_self (st : VPreStks) (k : VPK) (v : List Bool) :
    (st.set k v).get k = v := by cases k <;> rfl

@[simp] private lemma VPreStks.get_set_ne (st : VPreStks) {k₁ k₂ : VPK} (h : k₁ ≠ k₂)
    (v : List Bool) : (st.set k₁ v).get k₂ = st.get k₂ := by
  cases k₁ <;> cases k₂ <;> first | exact absurd rfl h | rfl

@[simp] private lemma VPreStks.set_set_self (st : VPreStks) (k : VPK) (v₁ v₂ : List Bool) :
    (st.set k v₁).set k v₂ = st.set k v₂ := by cases k <;> rfl

private def VPreStks.totalLen (st : VPreStks) : ℕ :=
  st.inp.length + st.nStk.length + st.kRem.length + st.rRem.length +
  st.iStk.length + st.pStk.length + st.prevX.length + st.curX.length +
  st.curW.length + st.uRem.length + st.uOdd.length + st.uS.length +
  st.uTmp.length + st.uOut1.length + st.uOut2.length

private def vpkOfFin : Fin 15 → VPK
  | ⟨0, _⟩ => .inp | ⟨1, _⟩ => .nStk | ⟨2, _⟩ => .kRem | ⟨3, _⟩ => .rRem
  | ⟨4, _⟩ => .iStk | ⟨5, _⟩ => .pStk | ⟨6, _⟩ => .prevX | ⟨7, _⟩ => .curX
  | ⟨8, _⟩ => .curW | ⟨9, _⟩ => .uRem | ⟨10, _⟩ => .uOdd | ⟨11, _⟩ => .uS
  | ⟨12, _⟩ => .uTmp | ⟨13, _⟩ => .uOut1 | ⟨14, _⟩ => .uOut2

private inductive VLab (c d : ℕ)
  | decodeU | revU | parseY
  | unpairCmp | unpairRestore | unpairDrainOdd
  | unpairSplit | unpairMoveGe | unpairCopyLt | unpairRestLt | unpairAddSLt
  | uRet0A | uRet0B
  | uRet1A | uRet1B | uRet1C
  | uRet2A | uRet2B
  | powMove (idx : Fin c) | powOuter (idx : Fin c) | powCopy (idx : Fin c) | powRest (idx : Fin c)
  | powAddC | cmpKB | drainB | restK
  | hAdd (j : Fin (d + 1))
  | hMulMove (j : Fin d) | hMulOuter (j : Fin d) | hMulCopy (j : Fin d) | hMulRest (j : Fin d)
  | initLoop | loopHead
  | parseCurX | parseCurW
  | checkXLen | restN
  | checkWLen | restP | revWForMR
  | cmpPrev | moveUStoCurX
  | emitMRW | emitMRX | afterMR
  | checkBitI | restPrevAfterBit
  | drainAll (res : Bool) (idx : Fin 15)
  deriving DecidableEq

private def vLabEquiv (c d : ℕ) :
    VLab c d ≃ Fin 38 ⊕ (Fin 4 × Fin c) ⊕ Fin (d + 1) ⊕ (Fin 4 × Fin d) ⊕ (Bool × Fin 15) where
  toFun
    | .decodeU => .inl 0 | .revU => .inl 1 | .parseY => .inl 2
    | .unpairCmp => .inl 3 | .unpairRestore => .inl 4 | .unpairDrainOdd => .inl 5
    | .unpairSplit => .inl 6 | .unpairMoveGe => .inl 7 | .unpairCopyLt => .inl 8
    | .unpairRestLt => .inl 9 | .unpairAddSLt => .inl 10
    | .uRet0A => .inl 11 | .uRet0B => .inl 12
    | .uRet1A => .inl 13 | .uRet1B => .inl 14 | .uRet1C => .inl 15
    | .uRet2A => .inl 16 | .uRet2B => .inl 17
    | .powAddC => .inl 18 | .cmpKB => .inl 19 | .drainB => .inl 20 | .restK => .inl 21
    | .initLoop => .inl 22 | .loopHead => .inl 23
    | .parseCurX => .inl 24 | .parseCurW => .inl 25
    | .checkXLen => .inl 26 | .restN => .inl 27
    | .checkWLen => .inl 28 | .restP => .inl 29 | .revWForMR => .inl 30
    | .cmpPrev => .inl 31 | .moveUStoCurX => .inl 32
    | .emitMRW => .inl 33 | .emitMRX => .inl 34 | .afterMR => .inl 35
    | .checkBitI => .inl 36 | .restPrevAfterBit => .inl 37
    | .powMove i => .inr (.inl (0, i))
    | .powOuter i => .inr (.inl (1, i))
    | .powCopy i => .inr (.inl (2, i))
    | .powRest i => .inr (.inl (3, i))
    | .hAdd j => .inr (.inr (.inl j))
    | .hMulMove j => .inr (.inr (.inr (.inl (0, j))))
    | .hMulOuter j => .inr (.inr (.inr (.inl (1, j))))
    | .hMulCopy j => .inr (.inr (.inr (.inl (2, j))))
    | .hMulRest j => .inr (.inr (.inr (.inl (3, j))))
    | .drainAll b i => .inr (.inr (.inr (.inr (b, i))))
  invFun
    | .inl i =>
      match i.val with
      | 0 => .decodeU | 1 => .revU | 2 => .parseY
      | 3 => .unpairCmp | 4 => .unpairRestore | 5 => .unpairDrainOdd
      | 6 => .unpairSplit | 7 => .unpairMoveGe | 8 => .unpairCopyLt
      | 9 => .unpairRestLt | 10 => .unpairAddSLt
      | 11 => .uRet0A | 12 => .uRet0B
      | 13 => .uRet1A | 14 => .uRet1B | 15 => .uRet1C
      | 16 => .uRet2A | 17 => .uRet2B
      | 18 => .powAddC | 19 => .cmpKB | 20 => .drainB | 21 => .restK
      | 22 => .initLoop | 23 => .loopHead
      | 24 => .parseCurX | 25 => .parseCurW
      | 26 => .checkXLen | 27 => .restN
      | 28 => .checkWLen | 29 => .restP | 30 => .revWForMR
      | 31 => .cmpPrev | 32 => .moveUStoCurX
      | 33 => .emitMRW | 34 => .emitMRX | 35 => .afterMR
      | 36 => .checkBitI | _ => .restPrevAfterBit
    | .inr (.inl (i, idx)) =>
      match i.val with
      | 0 => .powMove idx | 1 => .powOuter idx | 2 => .powCopy idx | _ => .powRest idx
    | .inr (.inr (.inl j)) => .hAdd j
    | .inr (.inr (.inr (.inl (i, j)))) =>
      match i.val with
      | 0 => .hMulMove j | 1 => .hMulOuter j | 2 => .hMulCopy j | _ => .hMulRest j
    | .inr (.inr (.inr (.inr (b, i)))) => .drainAll b i
  left_inv := by intro x; cases x <;> rfl
  right_inv := by
    rintro (a | ⟨a, idx⟩ | j | ⟨a, j⟩ | ⟨b, i⟩)
    · fin_cases a <;> rfl
    · fin_cases a <;> rfl
    · rfl
    · fin_cases a <;> rfl
    · rfl

private instance instFintypeVLab (c d : ℕ) : Fintype (VLab c d) :=
  Fintype.ofEquiv _ (vLabEquiv c d).symm

section VerMachine

variable (c : ℕ) (p : Polynomial ℕ) {R : List Bool × List Bool → Bool}
variable (MR : TM2ComputableInPolyTime
  (BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
  (BitstringEncoding.toEncoding : Encoding Bool Bool).encode R)

local instance : DecidableEq MR.tm.K := MR.tm.kDecidableEq
local instance : Fintype MR.tm.K := MR.tm.kFin
local instance : Fintype MR.tm.Λ := MR.tm.ΛFin
local instance : Fintype MR.tm.σ := MR.tm.σFin
local instance : Fintype (MR.tm.Γ MR.tm.k₀) := MR.tm.Γk₀Fin

private abbrev VK := VPK ⊕ MR.tm.K

private abbrev VΓ : VK MR → Type
  | .inl _ => Bool
  | .inr k => MR.tm.Γ k

private abbrev VΛ := VLab c p.natDegree ⊕ MR.tm.Λ

private abbrev Vσ := (Bool × Bool × Bool) × ((Fin 3 × Option Bool × Option Bool) ⊕ MR.tm.σ)

private def vRet (v : Vσ MR) : Fin 3 :=
  match v.2 with
  | .inl (r, _, _) => r
  | .inr _ => 0

private def vS1 (v : Vσ MR) : Option Bool :=
  match v.2 with
  | .inl (_, o, _) => o
  | .inr _ => none

private def vS2 (v : Vσ MR) : Option Bool :=
  match v.2 with
  | .inl (_, _, o) => o
  | .inr _ => none

private def setS1 (v : Vσ MR) (o : Option Bool) : Vσ MR :=
  match v.2 with
  | .inl (r, _, o2) => (v.1, .inl (r, o, o2))
  | .inr _ => (v.1, .inl (0, o, none))

private def setS2 (v : Vσ MR) (o : Option Bool) : Vσ MR :=
  match v.2 with
  | .inl (r, o1, _) => (v.1, .inl (r, o1, o))
  | .inr _ => (v.1, .inl (0, none, o))

private def liftMRStmt :
    TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ → TM2.Stmt (VΓ MR) (VΛ c p MR) (Vσ MR)
  | .push k f q =>
      .push (.inr k) (fun v => match v.2 with | .inr s => f s | _ => f MR.tm.initialState)
        (liftMRStmt q)
  | .peek k f q =>
      .peek (.inr k) (fun v o => match v.2 with | .inr s => (v.1, .inr (f s o)) | _ => v)
        (liftMRStmt q)
  | .pop k f q =>
      .pop (.inr k) (fun v o => match v.2 with | .inr s => (v.1, .inr (f s o)) | _ => v)
        (liftMRStmt q)
  | .load f q =>
      .load (fun v => match v.2 with | .inr s => (v.1, .inr (f s)) | _ => v) (liftMRStmt q)
  | .branch f q₁ q₂ =>
      .branch (fun v => match v.2 with | .inr s => f s | _ => false)
        (liftMRStmt q₁) (liftMRStmt q₂)
  | .goto f =>
      .goto (fun v => match v.2 with | .inr s => .inr (f s) | _ => .inr MR.tm.main)
  | .halt =>
      .load (fun v => (v.1, .inl (0, none, none))) (.goto fun _ => .inl .afterMR)

private def pushTruesV (k : VPK) : ℕ →
    TM2.Stmt (VΓ MR) (VΛ c p MR) (Vσ MR) → TM2.Stmt (VΓ MR) (VΛ c p MR) (Vσ MR)
  | 0, q => q
  | n + 1, q => .push (.inl k) (fun _ => true) (pushTruesV k n q)

private def unpairRetLab (ret : Fin 3) : VLab c p.natDegree :=
  match ret with
  | ⟨0, _⟩ => .uRet0A
  | ⟨1, _⟩ => .uRet1A
  | ⟨2, _⟩ => .uRet2A

open Turing.TM2.Stmt in
private def verProg : VΛ c p MR → TM2.Stmt (VΓ MR) (VΛ c p MR) (Vσ MR)
  | .inr l => liftMRStmt c p MR (MR.tm.m l)
  -- Phase 0: decode `bitEncode u` into raw `u` on `inp`
  | .inl .decodeU =>
    peek (.inl .inp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (pop (.inl .inp) (fun v _ => setS1 MR v none) <|
       pop (.inl .inp) (fun v o => setS1 MR v o) <|
       pop (.inl .inp) (fun v _ => v) <|
       push (.inl .uTmp) (fun v => (vS1 MR v).getD false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .decodeU))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .revU))
  | .inl .revU =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .inp) (fun v => (vS1 MR v).getD false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .revU))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .parseY))
  -- Phase 1: parse `undelimit u = some (y, w)`, check `y.all id`, count `m = y.length` on `uRem`
  | .inl .parseY =>
    pop (.inl .inp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (branch (fun v => (vS1 MR v).getD false)
        (pop (.inl .inp) (fun v o => setS1 MR v o) <|
         branch (fun v => (vS1 MR v).isSome)
           (branch (fun v => (vS1 MR v).getD false)
             (push (.inl .uRem) (fun _ => true) <|
              load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .parseY))
             (load (fun _ => ((false, false, false), .inl (0, none, none)))
               (goto fun _ => .inl (.drainAll true 0))))
           (load (fun _ => ((false, false, false), .inl (0, none, none)))
             (goto fun _ => .inl (.drainAll true 0))))
        (push (.inl .uOdd) (fun _ => true) <|
         load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .unpairCmp)))
      (load (fun _ => ((false, false, false), .inl (0, none, none)))
        (goto fun _ => .inl (.drainAll true 0)))
  -- Phase 2: reusable linear-time unary `Nat.unpair` subroutine
  | .inl .unpairCmp =>
    peek (.inl .uOdd) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (peek (.inl .uRem) (fun v o => setS1 MR v o) <|
       branch (fun v => (vS1 MR v).isSome)
         (pop (.inl .uOdd) (fun v _ => setS1 MR v none) <|
          pop (.inl .uRem) (fun v _ => setS1 MR v none) <|
          push (.inl .uTmp) (fun _ => true) <|
          goto fun _ => .inl .unpairCmp)
         (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairDrainOdd)))
      (push (.inl .uS) (fun _ => true) <|
       push (.inl .uOdd) (fun _ => true) <|
       push (.inl .uOdd) (fun _ => true) <|
       load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairRestore))
  | .inl .unpairRestore =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uOdd) (fun _ => true) <|
       load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairRestore))
      (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairCmp))
  | .inl .unpairDrainOdd =>
    pop (.inl .uOdd) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairDrainOdd))
      (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairSplit))
  | .inl .unpairSplit =>
    peek (.inl .uS) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (peek (.inl .uTmp) (fun v o => setS1 MR v o) <|
       branch (fun v => (vS1 MR v).isSome)
         (pop (.inl .uS) (fun v _ => setS1 MR v none) <|
          pop (.inl .uTmp) (fun v _ => setS1 MR v none) <|
          push (.inl .uOut1) (fun _ => true) <|
          goto fun _ => .inl .unpairSplit)
         (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairCopyLt)))
      (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairMoveGe))
  | .inl .unpairMoveGe =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uOut2) (fun _ => true) <|
       load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairMoveGe))
      (load (fun v => setS1 MR v none) <|
       goto fun v => .inl (unpairRetLab c p (vRet MR v)))
  | .inl .unpairCopyLt =>
    pop (.inl .uOut1) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uOdd) (fun _ => true) <|
       push (.inl .uOut2) (fun _ => true) <|
       load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairCopyLt))
      (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairRestLt))
  | .inl .unpairRestLt =>
    pop (.inl .uOdd) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uOut1) (fun _ => true) <|
       load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairRestLt))
      (load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairAddSLt))
  | .inl .unpairAddSLt =>
    pop (.inl .uS) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uOut2) (fun _ => true) <|
       load (fun v => setS1 MR v none) (goto fun _ => .inl .unpairAddSLt))
      (load (fun v => setS1 MR v none) <|
       goto fun v => .inl (unpairRetLab c p (vRet MR v)))
  -- Unpair call 0 return: `uOut2 → pStk` (`p1.2`), `uOut1 → uRem` (`p1.1`), call unpair 1
  | .inl .uRet0A =>
    pop (.inl .uOut2) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .pStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .uRet0A))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .uRet0B))
  | .inl .uRet0B =>
    pop (.inl .uOut1) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .uRet0B))
      (push (.inl .uOdd) (fun _ => true) <|
       load (fun v => (v.1, .inl (1, none, none))) (goto fun _ => .inl .unpairCmp))
  -- Unpair call 1 return: `uOut1 → nStk`, `uOut2 → kRem`, `pStk → uRem`, call unpair 2
  | .inl .uRet1A =>
    pop (.inl .uOut1) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (1, none, none))) (goto fun _ => .inl .uRet1A))
      (load (fun v => (v.1, .inl (1, none, none))) (goto fun _ => .inl .uRet1B))
  | .inl .uRet1B =>
    pop (.inl .uOut2) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .kRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (1, none, none))) (goto fun _ => .inl .uRet1B))
      (load (fun v => (v.1, .inl (1, none, none))) (goto fun _ => .inl .uRet1C))
  | .inl .uRet1C =>
    pop (.inl .pStk) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (1, none, none))) (goto fun _ => .inl .uRet1C))
      (push (.inl .uOdd) (fun _ => true) <|
       load (fun v => (v.1, .inl (2, none, none))) (goto fun _ => .inl .unpairCmp))
  -- Unpair call 2 return: `uOut1 → rRem`, `uOut2 → iStk`, then start `B = n^c + c`
  | .inl .uRet2A =>
    pop (.inl .uOut1) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .rRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (2, none, none))) (goto fun _ => .inl .uRet2A))
      (load (fun v => (v.1, .inl (2, none, none))) (goto fun _ => .inl .uRet2B))
  | .inl .uRet2B =>
    pop (.inl .uOut2) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .iStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (2, none, none))) (goto fun _ => .inl .uRet2B))
      (push (.inl .uOut1) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) <|
       if h : 0 < c then goto fun _ => .inl (.powMove ⟨0, h⟩) else goto fun _ => .inl .powAddC)
  -- Phase 3: compute `B = n^c + c` on `uOut1` and check `k ≤ B`
  | .inl (.powMove idx) =>
    pop (.inl .uOut1) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powMove idx)))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powOuter idx)))
  | .inl (.powOuter idx) =>
    pop (.inl .uRem) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powCopy idx)))
      (load (fun v => (v.1, .inl (0, none, none))) <|
        if h : idx.val + 1 < c then
          goto fun _ => .inl (.powMove ⟨idx.val + 1, h⟩)
        else
          goto fun _ => .inl .powAddC)
  | .inl (.powCopy idx) =>
    pop (.inl .nStk) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uTmp) (fun _ => true) <|
       push (.inl .uOut1) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powCopy idx)))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powRest idx)))
  | .inl (.powRest idx) =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powRest idx)))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.powOuter idx)))
  | .inl .powAddC =>
    pushTruesV c p MR .uOut1 c (goto fun _ => .inl .cmpKB)
  | .inl .cmpKB =>
    peek (.inl .kRem) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (peek (.inl .uOut1) (fun v o => setS1 MR v o) <|
       branch (fun v => (vS1 MR v).isSome)
         (pop (.inl .kRem) (fun v _ => setS1 MR v none) <|
          pop (.inl .uOut1) (fun v _ => setS1 MR v none) <|
          push (.inl .uTmp) (fun _ => true) <|
          goto fun _ => .inl .cmpKB)
         (load (fun _ => ((false, false, false), .inl (0, none, none)))
           (goto fun _ => .inl (.drainAll true 0))))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .drainB))
  | .inl .drainB =>
    pop (.inl .uOut1) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .drainB))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restK))
  | .inl .restK =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .kRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restK))
      (load (fun v => (v.1, .inl (0, none, none)))
        (goto fun _ => .inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
  -- Phase 4: unary Horner evaluation of `p.eval n` onto `pStk`
  | .inl (.hAdd j) =>
    pushTruesV c p MR .pStk (p.coeff (p.natDegree - j.val)) <|
      if h : j.val < p.natDegree then
        goto fun _ => .inl (.hMulMove ⟨j.val, h⟩)
      else
        goto fun _ => .inl .initLoop
  | .inl (.hMulMove j) =>
    pop (.inl .pStk) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uRem) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulMove j)))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulOuter j)))
  | .inl (.hMulOuter j) =>
    pop (.inl .uRem) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun v => (v.1, .inl (0, none, none)))
        (goto fun _ => .inl (.hAdd ⟨j.val + 1, by omega⟩)))
  | .inl (.hMulCopy j) =>
    pop (.inl .nStk) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .uTmp) (fun _ => true) <|
       push (.inl .pStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulCopy j)))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulRest j)))
  | .inl (.hMulRest j) =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulRest j)))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl (.hMulOuter j)))
  -- Phase 5: main verification loop over `kRem` pairs
  | .inl .initLoop =>
    peek (.inl .rRem) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun _ => ((false, false, false), .inl (0, none, none))) (goto fun _ => .inl .loopHead))
      (load (fun _ => ((false, true, false), .inl (0, none, none))) (goto fun _ => .inl .loopHead))
  | .inl .loopHead =>
    pop (.inl .kRem) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .parseCurX))
      (peek (.inl .inp) (fun v o => setS1 MR v o) <|
       branch (fun v => (vS1 MR v).isSome)
         (load (fun _ => ((false, false, false), .inl (0, none, none)))
           (goto fun _ => .inl (.drainAll true 0)))
         (branch (fun v => v.1.2.1)
           (load (fun _ => ((false, false, false), .inl (0, none, none)))
             (goto fun _ => .inl (.drainAll false 0)))
           (load (fun _ => ((false, false, false), .inl (0, none, none)))
             (goto fun _ => .inl (.drainAll true 0)))))
  | .inl .parseCurX =>
    pop (.inl .inp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (branch (fun v => (vS1 MR v).getD false)
        (pop (.inl .inp) (fun v o => setS1 MR v o) <|
         branch (fun v => (vS1 MR v).isSome)
           (push (.inl .curX) (fun v => (vS1 MR v).getD false) <|
            load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .parseCurX))
           (load (fun _ => ((false, false, false), .inl (0, none, none)))
             (goto fun _ => .inl (.drainAll true 0))))
        (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .parseCurW)))
      (load (fun _ => ((false, false, false), .inl (0, none, none)))
        (goto fun _ => .inl (.drainAll true 0)))
  | .inl .parseCurW =>
    pop (.inl .inp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (branch (fun v => (vS1 MR v).getD false)
        (pop (.inl .inp) (fun v o => setS1 MR v o) <|
         branch (fun v => (vS1 MR v).isSome)
           (push (.inl .curW) (fun v => (vS1 MR v).getD false) <|
            load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .parseCurW))
           (load (fun _ => ((false, false, false), .inl (0, none, none)))
             (goto fun _ => .inl (.drainAll true 0))))
        (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .checkXLen)))
      (load (fun _ => ((false, false, false), .inl (0, none, none)))
        (goto fun _ => .inl (.drainAll true 0)))
  | .inl .checkXLen =>
    pop (.inl .curX) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (pop (.inl .nStk) (fun v o => setS2 MR v o) <|
       branch (fun v => (vS2 MR v).isSome)
         (push (.inl .uS) (fun v => (vS1 MR v).getD false) <|
          push (.inl .uOdd) (fun _ => true) <|
          load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .checkXLen))
         (load (fun _ => ((false, false, false), .inl (0, none, none)))
           (goto fun _ => .inl (.drainAll true 0))))
      (peek (.inl .nStk) (fun v o => setS2 MR v o) <|
       branch (fun v => (vS2 MR v).isSome)
         (load (fun _ => ((false, false, false), .inl (0, none, none)))
           (goto fun _ => .inl (.drainAll true 0)))
         (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restN)))
  | .inl .restN =>
    pop (.inl .uOdd) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .nStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restN))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .checkWLen))
  | .inl .checkWLen =>
    pop (.inl .curW) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (pop (.inl .pStk) (fun v o => setS2 MR v o) <|
       branch (fun v => (vS2 MR v).isSome)
         (push (.inl .uTmp) (fun v => (vS1 MR v).getD false) <|
          push (.inl .uOdd) (fun _ => true) <|
          load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .checkWLen))
         (load (fun _ => ((false, false, false), .inl (0, none, none)))
           (goto fun _ => .inl (.drainAll true 0))))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restP))
  | .inl .restP =>
    pop (.inl .uOdd) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .pStk) (fun _ => true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restP))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .revWForMR))
  | .inl .revWForMR =>
    pop (.inl .uTmp) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .curW) (fun v => (vS1 MR v).getD false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .revWForMR))
      (branch (fun v => v.1.1)
        (load (fun v => ((true, v.1.2.1, false), .inl (0, none, none)))
          (goto fun _ => .inl .cmpPrev))
        (load (fun v => ((false, v.1.2.1, false), .inl (0, none, none)))
          (goto fun _ => .inl .moveUStoCurX)))
  | .inl .cmpPrev =>
    pop (.inl .prevX) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (pop (.inl .uS) (fun v o => setS2 MR v o) <|
       push (.inl .curX) (fun v => (vS2 MR v).getD false) <|
       load (fun v =>
         let ba := (vS1 MR v).getD false
         let bb := (vS2 MR v).getD false
         ((v.1.1, v.1.2.1, if ba == bb then v.1.2.2 else !ba), .inl (0, none, none)))
       (goto fun _ => .inl .cmpPrev))
      (branch (fun v => v.1.2.2)
        (load (fun v => ((v.1.1, v.1.2.1, false), .inl (0, none, none)))
          (goto fun _ => .inl .emitMRW))
        (load (fun _ => ((false, false, false), .inl (0, none, none)))
          (goto fun _ => .inl (.drainAll true 0))))
  | .inl .moveUStoCurX =>
    pop (.inl .uS) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .curX) (fun v => (vS1 MR v).getD false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .moveUStoCurX))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .emitMRW))
  | .inl .emitMRW =>
    pop (.inl .curW) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((vS1 MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .emitMRW))
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .emitMRX))
  | .inl .emitMRX =>
    pop (.inl .curX) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun false) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun v => MR.inputAlphabet.invFun ((vS1 MR v).getD false)) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inr MR.tm.k₀) (fun _ => MR.inputAlphabet.invFun true) <|
       push (.inl .prevX) (fun v => (vS1 MR v).getD false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .emitMRX))
      (load (fun v => (v.1, .inr MR.tm.initialState)) (goto fun _ => .inr MR.tm.main))
  | .inl .afterMR =>
    pop (.inr MR.tm.k₁) (fun v o => setS1 MR v (o.map MR.outputAlphabet.toFun)) <|
    branch (fun v => (vS1 MR v).getD false)
      (pop (.inl .rRem) (fun v o => setS1 MR v o) <|
       branch (fun v => (vS1 MR v).isSome)
         (peek (.inl .rRem) (fun v o => setS1 MR v o) <|
          branch (fun v => (vS1 MR v).isSome)
            (load (fun v => ((true, v.1.2.1, false), .inl (0, none, none)))
              (goto fun _ => .inl .loopHead))
            (load (fun v => ((true, v.1.2.1, false), .inl (0, none, none)))
              (goto fun _ => .inl .checkBitI)))
         (load (fun v => ((true, v.1.2.1, false), .inl (0, none, none)))
           (goto fun _ => .inl .loopHead)))
      (load (fun _ => ((false, false, false), .inl (0, none, none)))
        (goto fun _ => .inl (.drainAll true 0)))
  | .inl .checkBitI =>
    pop (.inl .prevX) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .curX) (fun v => (vS1 MR v).getD false) <|
       pop (.inl .iStk) (fun v o => setS2 MR v o) <|
       branch (fun v => (vS2 MR v).isSome)
         (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .checkBitI))
         (load (fun v => ((true, (vS1 MR v).getD false, false), .inl (0, none, none)))
           (goto fun _ => .inl .restPrevAfterBit)))
      (load (fun _ => ((true, false, false), .inl (0, none, none)))
        (goto fun _ => .inl .restPrevAfterBit))
  | .inl .restPrevAfterBit =>
    pop (.inl .curX) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (push (.inl .prevX) (fun v => (vS1 MR v).getD false) <|
       load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .restPrevAfterBit))
      (load (fun v => (v.1, .inl (0, none, none))) (goto fun _ => .inl .loopHead))
  | .inl (.drainAll res idx) =>
    pop (.inl (vpkOfFin idx)) (fun v o => setS1 MR v o) <|
    branch (fun v => (vS1 MR v).isSome)
      (load (fun _ => ((false, false, false), .inl (0, none, none)))
        (goto fun _ => .inl (.drainAll res idx)))
      (if h : idx.val < 14 then
         load (fun _ => ((false, false, false), .inl (0, none, none)))
           (goto fun _ => .inl (.drainAll res ⟨idx.val + 1, by omega⟩))
       else
         push (.inl .out) (fun _ => res) <|
         load (fun _ => ((false, false, false), .inl (0, none, none))) halt)

private def verTM : FinTM2 where
  K := VK MR
  k₀ := .inl .inp
  k₁ := .inl .out
  Γ := VΓ MR
  Λ := VΛ c p MR
  main := .inl .decodeU
  σ := Vσ MR
  initialState := ((false, false, false), .inl (0, none, none))
  m := verProg c p MR

private abbrev VCfg := TM2.Cfg (VΓ MR) (VΛ c p MR) (Vσ MR)

private def mkVStk (st : VPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    ∀ k : VK MR, List (VΓ MR k)
  | .inl k => st.get k
  | .inr k => sm k

private abbrev empMR : ∀ k : MR.tm.K, List (MR.tm.Γ k) := fun _ => []

private abbrev mkVCfg (l : Option (VΛ c p MR)) (v : Vσ MR) (st : VPreStks)
    (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) : VCfg c p MR :=
  ⟨l, v, mkVStk MR st sm⟩

@[simp] private lemma mkVStk_inl (st : VPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : VPK) :
    mkVStk MR st sm (.inl k) = st.get k := rfl

@[simp] private lemma mkVStk_inr (st : VPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k))
    (k : MR.tm.K) : mkVStk MR st sm (.inr k) = sm k := rfl

@[simp] private lemma update_mkVStk_inl {inst : DecidableEq (VK MR)}
    (st : VPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : VPK) (v : List Bool) :
    @Function.update (VK MR) (fun k => List (VΓ MR k)) inst (mkVStk MR st sm) (.inl k) v =
    mkVStk MR (st.set k v) sm := by
  funext j; rcases j with j | j
  · dsimp only [Function.update, mkVStk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte, VPreStks.get_set_self]
    · have hne : (Sum.inl j : VK MR) ≠ Sum.inl k := by
        intro h; injection h with h; exact hjk h
      simp only [hne, ↓reduceDIte]
      exact (VPreStks.get_set_ne st (Ne.symm hjk) v).symm
  · simp [Function.update, mkVStk]

@[simp] private lemma update_mkVStk_inr {inst : DecidableEq (VK MR)}
    (st : VPreStks) (sm : ∀ k : MR.tm.K, List (MR.tm.Γ k)) (k : MR.tm.K) (v : List (MR.tm.Γ k)) :
    @Function.update (VK MR) (fun k => List (VΓ MR k)) inst (mkVStk MR st sm) (.inr k) v =
    mkVStk MR st (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq sm k v) := by
  funext j; rcases j with j | j
  · simp [Function.update, mkVStk]
  · dsimp only [Function.update, mkVStk]
    by_cases hjk : j = k
    · subst hjk; simp only [↓reduceDIte]
    · have hne : (Sum.inr j : VK MR) ≠ Sum.inr k := by
        intro h; injection h with h; exact hjk h
      simp only [hne, hjk, ↓reduceDIte]

private def vStepIter (t : ℕ) (cfg : VCfg c p MR) : Option (VCfg c p MR) :=
  (fun o => Option.bind o (TM2.step (verProg c p MR)))^[t] (some cfg)

private lemma vStepIter_succ (t : ℕ) (cfg cfg' : VCfg c p MR)
    (h : TM2.step (verProg c p MR) cfg = some cfg') :
    vStepIter c p MR (t + 1) cfg = vStepIter c p MR t cfg' := by
  simp only [vStepIter, Function.iterate_succ_apply, Option.bind_some, h]

private lemma vStepIter_add (t1 t2 : ℕ) (cfg cfg1 : VCfg c p MR)
    (h : vStepIter c p MR t1 cfg = some cfg1) :
    vStepIter c p MR (t1 + t2) cfg = vStepIter c p MR t2 cfg1 := by
  unfold vStepIter at h ⊢
  rw [add_comm, Function.iterate_add_apply, h]

private lemma replicate_true_append_cons (n : ℕ) (l : List Bool) :
    List.replicate n true ++ true :: l = List.replicate (n + 1) true ++ l := by
  induction n with
  | zero => rfl
  | succ n ih => simp only [List.replicate_succ, List.cons_append, ih]

private lemma stepAux_pushTruesV (k : VPK) (n : ℕ)
    (q : TM2.Stmt (VΓ MR) (VΛ c p MR) (Vσ MR))
    (v : Vσ MR) (st : VPreStks) (sm : ∀ j : MR.tm.K, List (MR.tm.Γ j)) :
    TM2.stepAux (pushTruesV c p MR k n q) v (mkVStk MR st sm) =
    TM2.stepAux q v (mkVStk MR (st.set k (List.replicate n true ++ st.get k)) sm) := by
  induction n generalizing st with
  | zero =>
    simp only [pushTruesV, List.replicate_zero, List.nil_append]
    have hset : st.set k (st.get k) = st := by cases k <;> cases st <;> rfl
    rw [hset]
  | succ n ih =>
    simp only [pushTruesV, TM2.stepAux, mkVStk_inl, update_mkVStk_inl]
    rw [ih]
    simp only [VPreStks.get_set_self, VPreStks.set_set_self, replicate_true_append_cons]

/- Lifting `MR.tm` execution -/

private def liftMRCfg (flags : Bool × Bool × Bool) (st : VPreStks) (cfg : MR.tm.Cfg) :
    VCfg c p MR :=
  match cfg.l with
  | some l => mkVCfg c p MR (some (.inr l)) (flags, .inr cfg.var) st cfg.stk
  | none => mkVCfg c p MR (some (.inl .afterMR)) (flags, .inl (0, none, none)) st cfg.stk

private lemma stepAux_liftMRStmt (flags : Bool × Bool × Bool) (st : VPreStks)
    (q : TM2.Stmt MR.tm.Γ MR.tm.Λ MR.tm.σ)
    (v : MR.tm.σ) (S : ∀ k : MR.tm.K, List (MR.tm.Γ k)) :
    TM2.stepAux (liftMRStmt c p MR q) (flags, .inr v) (mkVStk MR st S) =
    liftMRCfg c p MR flags st (TM2.stepAux q v S) := by
  induction q generalizing v S with
  | push k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkVStk_inr, update_mkVStk_inr]
    have hfun : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq S k (f v :: S k) =
        @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) (Classical.decEq MR.tm.K) S k (f v :: S k) := by
      funext j; dsimp only [Function.update]; split_ifs <;> rfl
    rw [hfun]; exact ih v _
  | peek k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkVStk_inr]; exact ih (f v (S k).head?) S
  | pop k f q ih =>
    simp only [liftMRStmt, TM2.stepAux, mkVStk_inr, update_mkVStk_inr]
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
  | goto f => simp [liftMRStmt, TM2.stepAux, liftMRCfg]
  | halt => simp [liftMRStmt, TM2.stepAux, liftMRCfg]

private lemma run_MR_iter (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (t : ℕ) (cfg cfg' : MR.tm.Cfg),
      (fun o => Option.bind o MR.tm.step)^[t] (some cfg) = some cfg' →
      vStepIter c p MR t (liftMRCfg c p MR flags st cfg) = some (liftMRCfg c p MR flags st cfg') := by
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
        have hstep : TM2.step (verProg c p MR) (liftMRCfg c p MR flags st ⟨some l, v, S⟩) =
            some (liftMRCfg c p MR flags st cfg1) := by
          simp only [liftMRCfg, TM2.step, verProg]
          rw [stepAux_liftMRStmt]
          change some (liftMRCfg c p MR flags st (TM2.stepAux (MR.tm.m l) v S)) = _
          change some (TM2.stepAux (MR.tm.m l) v S) = some cfg1 at hst
          injection hst with hst
          rw [hst]; rfl
        rw [vStepIter_succ c p MR t _ _ hstep]
        exact ih cfg1 cfg' h

/- Drain all 15 stacks and halt with output `res` -/

private lemma run_drainAll_step (res : Bool) (idx : Fin 15) (st : VPreStks) :
    vStepIter c p MR ((st.get (vpkOfFin idx)).length + 1)
      (mkVCfg c p MR (some (.inl (.drainAll res idx))) ((false, false, false), .inl (0, none, none))
        st (empMR MR)) =
    some (if h : idx.val < 14 then
        mkVCfg c p MR (some (.inl (.drainAll res ⟨idx.val + 1, by omega⟩)))
          ((false, false, false), .inl (0, none, none)) (st.set (vpkOfFin idx) []) (empMR MR)
      else
        mkVCfg c p MR none ((false, false, false), .inl (0, none, none))
          ((st.set (vpkOfFin idx) []).set .out (res :: (st.set (vpkOfFin idx) []).out)) (empMR MR)) := by
  generalize hlen : (st.get (vpkOfFin idx)).length = k
  induction k generalizing st with
  | zero =>
    have hnil : st.get (vpkOfFin idx) = [] := List.eq_nil_of_length_eq_zero hlen
    rw [show (0 : ℕ) + 1 = 1 from rfl]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inl, hnil,
      List.head?_nil, Option.isSome_none, cond_false, update_mkVStk_inl, List.tail_nil]
    split_ifs with hi
    · simp only [TM2.stepAux, mkVCfg]
    · simp only [TM2.stepAux, mkVCfg, mkVStk_inl, update_mkVStk_inl, VPreStks.get]
  | succ k ih =>
    cases hs : st.get (vpkOfFin idx) with
    | nil => simp [hs] at hlen
    | cons b t =>
      simp only [hs, List.length_cons, Nat.succ.injEq] at hlen
      rw [vStepIter_succ c p MR (k + 1) _ (mkVCfg c p MR (some (.inl (.drainAll res idx)))
          ((false, false, false), .inl (0, none, none)) (st.set (vpkOfFin idx) t) (empMR MR))]
      · have hih := ih (st.set (vpkOfFin idx) t) (by rw [VPreStks.get_set_self]; exact hlen)
        rw [hih, VPreStks.set_set_self]
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, hs]

private lemma run_drainAll (res : Bool) (st : VPreStks) (hout : st.out = []) :
    vStepIter c p MR (st.totalLen + 15)
      (mkVCfg c p MR (some (.inl (.drainAll res 0))) ((false, false, false), .inl (0, none, none))
        st (empMR MR)) =
    some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [res])) := by
  have h0 := run_drainAll_step c p MR res 0 st
  have h1 := run_drainAll_step c p MR res 1 { st with inp := [] }
  have h2 := run_drainAll_step c p MR res 2 { st with inp := [], nStk := [] }
  have h3 := run_drainAll_step c p MR res 3 { st with inp := [], nStk := [], kRem := [] }
  have h4 := run_drainAll_step c p MR res 4 { st with inp := [], nStk := [], kRem := [], rRem := [] }
  have h5 := run_drainAll_step c p MR res 5 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [] }
  have h6 := run_drainAll_step c p MR res 6 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [] }
  have h7 := run_drainAll_step c p MR res 7 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [] }
  have h8 := run_drainAll_step c p MR res 8 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [] }
  have h9 := run_drainAll_step c p MR res 9 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [], curW := [] }
  have h10 := run_drainAll_step c p MR res 10 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [], curW := [], uRem := [] }
  have h11 := run_drainAll_step c p MR res 11 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [], curW := [], uRem := [], uOdd := [] }
  have h12 := run_drainAll_step c p MR res 12 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [], curW := [], uRem := [], uOdd := [], uS := [] }
  have h13 := run_drainAll_step c p MR res 13 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [], curW := [], uRem := [], uOdd := [], uS := [], uTmp := [] }
  have h14 := run_drainAll_step c p MR res 14 { st with inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [], prevX := [], curX := [], curW := [], uRem := [], uOdd := [], uS := [], uTmp := [], uOut1 := [] }
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (0 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(0 : Fin 15).val + 1, by omega⟩ : Fin 15) = 1 from rfl] at h0
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (1 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(1 : Fin 15).val + 1, by omega⟩ : Fin 15) = 2 from rfl] at h1
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (2 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(2 : Fin 15).val + 1, by omega⟩ : Fin 15) = 3 from rfl] at h2
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (3 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(3 : Fin 15).val + 1, by omega⟩ : Fin 15) = 4 from rfl] at h3
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (4 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(4 : Fin 15).val + 1, by omega⟩ : Fin 15) = 5 from rfl] at h4
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (5 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(5 : Fin 15).val + 1, by omega⟩ : Fin 15) = 6 from rfl] at h5
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (6 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(6 : Fin 15).val + 1, by omega⟩ : Fin 15) = 7 from rfl] at h6
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (7 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(7 : Fin 15).val + 1, by omega⟩ : Fin 15) = 8 from rfl] at h7
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (8 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(8 : Fin 15).val + 1, by omega⟩ : Fin 15) = 9 from rfl] at h8
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (9 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(9 : Fin 15).val + 1, by omega⟩ : Fin 15) = 10 from rfl] at h9
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (10 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(10 : Fin 15).val + 1, by omega⟩ : Fin 15) = 11 from rfl] at h10
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (11 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(11 : Fin 15).val + 1, by omega⟩ : Fin 15) = 12 from rfl] at h11
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (12 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(12 : Fin 15).val + 1, by omega⟩ : Fin 15) = 13 from rfl] at h12
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show (13 : Fin 15).val < 14 by decide, ↓reduceDIte, show (⟨(13 : Fin 15).val + 1, by omega⟩ : Fin 15) = 14 from rfl] at h13
  simp only [vpkOfFin, VPreStks.get, VPreStks.set, show ¬ (14 : Fin 15).val < 14 by decide, ↓reduceDIte] at h14
  have a1 := vStepIter_add c p MR _ (st.nStk.length + 1) _ _ h0; rw [h1] at a1
  have a2 := vStepIter_add c p MR _ (st.kRem.length + 1) _ _ a1; rw [h2] at a2
  have a3 := vStepIter_add c p MR _ (st.rRem.length + 1) _ _ a2; rw [h3] at a3
  have a4 := vStepIter_add c p MR _ (st.iStk.length + 1) _ _ a3; rw [h4] at a4
  have a5 := vStepIter_add c p MR _ (st.pStk.length + 1) _ _ a4; rw [h5] at a5
  have a6 := vStepIter_add c p MR _ (st.prevX.length + 1) _ _ a5; rw [h6] at a6
  have a7 := vStepIter_add c p MR _ (st.curX.length + 1) _ _ a6; rw [h7] at a7
  have a8 := vStepIter_add c p MR _ (st.curW.length + 1) _ _ a7; rw [h8] at a8
  have a9 := vStepIter_add c p MR _ (st.uRem.length + 1) _ _ a8; rw [h9] at a9
  have a10 := vStepIter_add c p MR _ (st.uOdd.length + 1) _ _ a9; rw [h10] at a10
  have a11 := vStepIter_add c p MR _ (st.uS.length + 1) _ _ a10; rw [h11] at a11
  have a12 := vStepIter_add c p MR _ (st.uTmp.length + 1) _ _ a11; rw [h12] at a12
  have a13 := vStepIter_add c p MR _ (st.uOut1.length + 1) _ _ a12; rw [h13] at a13
  have a14 := vStepIter_add c p MR _ (st.uOut2.length + 1) _ _ a13; rw [h14] at a14
  rw [hout] at a14
  have hhalt : mkVCfg c p MR none ((false, false, false), .inl (0, none, none))
      { st with
        inp := [], nStk := [], kRem := [], rRem := [], iStk := [], pStk := [],
        prevX := [], curX := [], curW := [], uRem := [], uOdd := [], uS := [],
        uTmp := [], uOut1 := [], uOut2 := [], out := [res] } (empMR MR) =
      haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [res]) := by
    dsimp only [mkVCfg, haltList, verTM]
    congr 1; funext k; rcases k with k | k
    · cases k <;> simp [mkVStk, VPreStks.get]
    · simp [mkVStk, empMR]
  rw [hhalt] at a14
  rw [show st.totalLen + 15 = st.inp.length + 1 + (st.nStk.length + 1) + (st.kRem.length + 1) +
      (st.rRem.length + 1) + (st.iStk.length + 1) + (st.pStk.length + 1) + (st.prevX.length + 1) +
      (st.curX.length + 1) + (st.curW.length + 1) + (st.uRem.length + 1) + (st.uOdd.length + 1) +
      (st.uS.length + 1) + (st.uTmp.length + 1) + (st.uOut1.length + 1) + (st.uOut2.length + 1)
    by unfold VPreStks.totalLen; omega]
  exact a14

/- =========================================================================
   Phase 2: Linear-time unary `Nat.unpair` subroutine
   ========================================================================= -/

private lemma run_unpairCmp_ge (ret : Fin 3) (st : VPreStks) (odd rem' t : ℕ) :
    vStepIter c p MR (odd + 1)
      (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := List.replicate (odd + rem') true, uOdd := List.replicate odd true,
          uTmp := List.replicate t true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .unpairRestore)) ((false, false, false), .inl (ret, none, none))
      { st with
        uRem := List.replicate rem' true, uOdd := List.replicate 2 true,
        uS := true :: st.uS, uTmp := List.replicate (odd + t) true } (empMR MR)) := by
  induction odd generalizing t with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | succ odd ih =>
    rw [show odd + 1 + rem' = (odd + rem') + 1 by omega]
    rw [vStepIter_succ c p MR (odd + 1) _ (mkVCfg c p MR (some (.inl .unpairCmp))
        ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := List.replicate (odd + rem') true, uOdd := List.replicate odd true,
          uTmp := List.replicate (t + 1) true } (empMR MR))]
    · rw [ih (t + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_unpairCmp_lt (ret : Fin 3) (st : VPreStks) (rem d t : ℕ) :
    vStepIter c p MR (rem + 1)
      (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := List.replicate rem true, uOdd := List.replicate (rem + d + 1) true,
          uTmp := List.replicate t true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .unpairDrainOdd)) ((false, false, false), .inl (ret, none, none))
      { st with
        uRem := [], uOdd := List.replicate (d + 1) true,
        uTmp := List.replicate (rem + t) true } (empMR MR)) := by
  induction rem generalizing t with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
      VPreStks.get, VPreStks.set, List.replicate_succ]
  | succ rem ih =>
    rw [show rem + 1 + d + 1 = (rem + d + 1) + 1 by omega]
    rw [vStepIter_succ c p MR (rem + 1) _ (mkVCfg c p MR (some (.inl .unpairCmp))
        ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := List.replicate rem true, uOdd := List.replicate (rem + d + 1) true,
          uTmp := List.replicate (t + 1) true } (empMR MR))]
    · rw [ih (t + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_unpairRestore (ret : Fin 3) (st : VPreStks) (t odd : ℕ) :
    vStepIter c p MR (t + 1)
      (mkVCfg c p MR (some (.inl .unpairRestore)) ((false, false, false), .inl (ret, none, none))
        { st with uOdd := List.replicate odd true, uTmp := List.replicate t true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
      { st with uOdd := List.replicate (t + odd) true, uTmp := [] } (empMR MR)) := by
  induction t generalizing odd with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | succ t ih =>
    rw [vStepIter_succ c p MR (t + 1) _ (mkVCfg c p MR (some (.inl .unpairRestore))
        ((false, false, false), .inl (ret, none, none))
        { st with uOdd := List.replicate (odd + 1) true, uTmp := List.replicate t true } (empMR MR))]
    · rw [ih (odd + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_unpairLoop (ret : Fin 3) (st : VPreStks) (z : ℕ) :
    ∀ (k s : ℕ), s + k = Nat.sqrt z →
      ∃ t ≤ 2 * (z - s * s) + 3 * (Nat.sqrt z - s) + 2 * Nat.sqrt z + 3,
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := List.replicate (z - s * s) true,
              uOdd := List.replicate (2 * s + 1) true,
              uS := List.replicate s true, uTmp := [] } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .unpairSplit)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := List.replicate (Nat.sqrt z) true,
            uTmp := List.replicate (z - Nat.sqrt z * Nat.sqrt z) true } (empMR MR)) := by
  intro k
  induction k with
  | zero =>
    intro s hs
    have hseq : s = Nat.sqrt z := by omega
    subst hseq
    have hlt_sq : z < (Nat.sqrt z + 1) * (Nat.sqrt z + 1) := Nat.lt_succ_sqrt z
    have hle_sq : Nat.sqrt z * Nat.sqrt z ≤ z := Nat.sqrt_le z
    set rem := z - Nat.sqrt z * Nat.sqrt z
    have hrem_lt : rem < 2 * Nat.sqrt z + 1 := by
      have hexp : (Nat.sqrt z + 1) * (Nat.sqrt z + 1) = Nat.sqrt z * Nat.sqrt z + 2 * Nat.sqrt z + 1 := by ring
      omega
    set d := 2 * Nat.sqrt z - rem
    have hodd_eq : 2 * Nat.sqrt z + 1 = rem + d + 1 := by omega
    have hcmp := run_unpairCmp_lt c p MR ret
      { st with uS := List.replicate (Nat.sqrt z) true } rem d 0
    simp only [List.replicate_zero, add_zero] at hcmp
    have hdrain : ∀ m,
        vStepIter c p MR (m + 1)
          (mkVCfg c p MR (some (.inl .unpairDrainOdd)) ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := List.replicate m true,
              uS := List.replicate (Nat.sqrt z) true, uTmp := List.replicate rem true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .unpairSplit)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := List.replicate (Nat.sqrt z) true,
            uTmp := List.replicate rem true } (empMR MR)) := by
      intro m; induction m with
      | zero =>
        rw [show (0 : ℕ) + 1 = 1 from rfl]
        refine vStepIter_succ c p MR 0 _ _ ?_
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
      | succ m ih =>
        rw [vStepIter_succ c p MR (m + 1) _ (mkVCfg c p MR (some (.inl .unpairDrainOdd))
            ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := List.replicate m true,
              uS := List.replicate (Nat.sqrt z) true, uTmp := List.replicate rem true } (empMR MR))]
        · exact ih
        · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
            VPreStks.get, VPreStks.set, List.replicate_succ]
    have s1 := vStepIter_add c p MR (rem + 1) (d + 1 + 1) _ _ hcmp
    rw [hdrain (d + 1)] at s1
    refine ⟨rem + 1 + (d + 1 + 1), by omega, ?_⟩
    rw [hodd_eq]; exact s1
  | succ k ih =>
    intro s hs
    have hs1_le : (s + 1) * (s + 1) ≤ z := by
      have h1 : s + 1 ≤ Nat.sqrt z := by omega
      calc (s + 1) * (s + 1) ≤ Nat.sqrt z * Nat.sqrt z := Nat.mul_le_mul h1 h1
        _ ≤ z := Nat.sqrt_le z
    have hrem_split : z - s * s = (2 * s + 1) + (z - (s + 1) * (s + 1)) := by
      have hexp : (s + 1) * (s + 1) = s * s + (2 * s + 1) := by ring
      omega
    have hcmp := run_unpairCmp_ge c p MR ret { st with uS := List.replicate s true }
      (2 * s + 1) (z - (s + 1) * (s + 1)) 0
    simp only [List.replicate_zero, add_zero] at hcmp
    have hrest := run_unpairRestore c p MR ret
      { st with
        uRem := List.replicate (z - (s + 1) * (s + 1)) true,
        uS := List.replicate (s + 1) true } (2 * s + 1) 2
    have hcmp' : vStepIter c p MR (2 * s + 1 + 1)
        (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := List.replicate (z - s * s) true,
            uOdd := List.replicate (2 * s + 1) true,
            uS := List.replicate s true, uTmp := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairRestore)) ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := List.replicate (z - (s + 1) * (s + 1)) true,
          uOdd := List.replicate 2 true,
          uS := List.replicate (s + 1) true,
          uTmp := List.replicate (2 * s + 1) true } (empMR MR)) := by
      rw [hrem_split]; simpa only [List.replicate_succ] using hcmp
    have hrest' : vStepIter c p MR (2 * s + 1 + 1)
        (mkVCfg c p MR (some (.inl .unpairRestore)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := List.replicate (z - (s + 1) * (s + 1)) true,
            uOdd := List.replicate 2 true,
            uS := List.replicate (s + 1) true,
            uTmp := List.replicate (2 * s + 1) true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := List.replicate (z - (s + 1) * (s + 1)) true,
          uOdd := List.replicate (2 * (s + 1) + 1) true,
          uS := List.replicate (s + 1) true, uTmp := [] } (empMR MR)) := by
      simpa only [show 2 * s + 1 + 2 = 2 * (s + 1) + 1 by omega] using hrest
    obtain ⟨trest, htrest, hrec⟩ := ih (s + 1) (by omega)
    have s1 := vStepIter_add c p MR (2 * s + 1 + 1) (2 * s + 1 + 1) _ _ hcmp'
    rw [hrest'] at s1
    have s2 := vStepIter_add c p MR _ trest _ _ s1
    rw [hrec] at s2
    refine ⟨2 * s + 1 + 1 + (2 * s + 1 + 1) + trest, by omega, s2⟩

private lemma run_unpairSplit_ge (ret : Fin 3) (st : VPreStks) (s d out1 : ℕ) :
    vStepIter c p MR (s + 1)
      (mkVCfg c p MR (some (.inl .unpairSplit)) ((false, false, false), .inl (ret, none, none))
        { st with
          uS := List.replicate s true, uTmp := List.replicate (s + d) true,
          uOut1 := List.replicate out1 true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .unpairMoveGe)) ((false, false, false), .inl (ret, none, none))
      { st with
        uS := [], uTmp := List.replicate d true,
        uOut1 := List.replicate (s + out1) true } (empMR MR)) := by
  induction s generalizing out1 with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | succ s ih =>
    rw [show s + 1 + d = (s + d) + 1 by omega]
    rw [vStepIter_succ c p MR (s + 1) _ (mkVCfg c p MR (some (.inl .unpairSplit))
        ((false, false, false), .inl (ret, none, none))
        { st with
          uS := List.replicate s true, uTmp := List.replicate (s + d) true,
          uOut1 := List.replicate (out1 + 1) true } (empMR MR))]
    · rw [ih (out1 + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_unpairSplit_lt (ret : Fin 3) (st : VPreStks) (rem d out1 : ℕ) :
    vStepIter c p MR (rem + 1)
      (mkVCfg c p MR (some (.inl .unpairSplit)) ((false, false, false), .inl (ret, none, none))
        { st with
          uS := List.replicate (rem + d + 1) true, uTmp := List.replicate rem true,
          uOut1 := List.replicate out1 true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .unpairCopyLt)) ((false, false, false), .inl (ret, none, none))
      { st with
        uS := List.replicate (d + 1) true, uTmp := [],
        uOut1 := List.replicate (rem + out1) true } (empMR MR)) := by
  induction rem generalizing out1 with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
      VPreStks.get, VPreStks.set, List.replicate_succ]
  | succ rem ih =>
    rw [show rem + 1 + d + 1 = (rem + d + 1) + 1 by omega]
    rw [vStepIter_succ c p MR (rem + 1) _ (mkVCfg c p MR (some (.inl .unpairSplit))
        ((false, false, false), .inl (ret, none, none))
        { st with
          uS := List.replicate (rem + d + 1) true, uTmp := List.replicate rem true,
          uOut1 := List.replicate (out1 + 1) true } (empMR MR))]
    · rw [ih (out1 + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_unpairSub (ret : Fin 3) (st : VPreStks) (z : ℕ) :
    ∃ t ≤ 10 * z + 15,
      vStepIter c p MR t
        (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := List.replicate z true, uOdd := [true], uS := [], uTmp := [],
            uOut1 := [], uOut2 := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (unpairRetLab c p ret)))
        ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := [], uOdd := [], uS := [], uTmp := [],
          uOut1 := List.replicate (Nat.unpair z).1 true,
          uOut2 := List.replicate (Nat.unpair z).2 true } (empMR MR)) := by
  set s := Nat.sqrt z
  set rem := z - s * s
  have hs_le : s ≤ z := Nat.sqrt_le_self z
  have hrem_le : rem ≤ z := Nat.sub_le _ _
  have hst0 := run_unpairLoop c p MR ret { st with uOut1 := [], uOut2 := [] } z s 0 (by omega)
  simp only [Nat.sub_zero, List.replicate_zero, Nat.mul_zero, zero_add] at hst0
  obtain ⟨t1, ht1, hloop⟩ := hst0
  have ht1' : t1 ≤ 2 * z + 5 * s + 3 := by
    have : t1 ≤ 2 * z + 3 * s + 2 * s + 3 := ht1
    omega
  by_cases hlt : rem < s
  · set d := s - rem - 1
    have hs_eq : s = rem + d + 1 := by omega
    have hsp := run_unpairSplit_lt c p MR ret
      { st with uRem := [], uOdd := [], uOut2 := [] } rem d 0
    simp only [List.replicate_zero, add_zero] at hsp
    have hcp : ∀ m odd o2,
        vStepIter c p MR (m + 1)
          (mkVCfg c p MR (some (.inl .unpairCopyLt)) ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := List.replicate odd true, uS := List.replicate (d + 1) true,
              uTmp := [], uOut1 := List.replicate m true, uOut2 := List.replicate o2 true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .unpairRestLt)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := List.replicate (m + odd) true, uS := List.replicate (d + 1) true,
            uTmp := [], uOut1 := [], uOut2 := List.replicate (m + o2) true } (empMR MR)) := by
      intro m; induction m with
      | zero =>
        intro odd o2; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
        refine vStepIter_succ c p MR 0 _ _ ?_
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
      | succ m ih =>
        intro odd o2
        rw [vStepIter_succ c p MR (m + 1) _ (mkVCfg c p MR (some (.inl .unpairCopyLt))
            ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := List.replicate (odd + 1) true, uS := List.replicate (d + 1) true,
              uTmp := [], uOut1 := List.replicate m true, uOut2 := List.replicate (o2 + 1) true } (empMR MR))]
        · rw [ih (odd + 1) (o2 + 1)]; congr 2; congr 1 <;> (congr 1; omega)
        · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
            VPreStks.get, VPreStks.set, List.replicate_succ]
    have hrt : ∀ odd o1,
        vStepIter c p MR (odd + 1)
          (mkVCfg c p MR (some (.inl .unpairRestLt)) ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := List.replicate odd true, uS := List.replicate (d + 1) true,
              uTmp := [], uOut1 := List.replicate o1 true, uOut2 := List.replicate rem true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .unpairAddSLt)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := List.replicate (d + 1) true,
            uTmp := [], uOut1 := List.replicate (odd + o1) true, uOut2 := List.replicate rem true } (empMR MR)) := by
      intro odd; induction odd with
      | zero =>
        intro o1; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
        refine vStepIter_succ c p MR 0 _ _ ?_
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
      | succ odd ih =>
        intro o1
        rw [vStepIter_succ c p MR (odd + 1) _ (mkVCfg c p MR (some (.inl .unpairRestLt))
            ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := List.replicate odd true, uS := List.replicate (d + 1) true,
              uTmp := [], uOut1 := List.replicate (o1 + 1) true, uOut2 := List.replicate rem true } (empMR MR))]
        · rw [ih (o1 + 1)]; congr 2; congr 1; congr 1; omega
        · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
            VPreStks.get, VPreStks.set, List.replicate_succ]
    have had : ∀ us o2,
        vStepIter c p MR (us + 1)
          (mkVCfg c p MR (some (.inl .unpairAddSLt)) ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := [], uS := List.replicate us true,
              uTmp := [], uOut1 := List.replicate rem true, uOut2 := List.replicate o2 true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (unpairRetLab c p ret)))
          ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := [],
            uTmp := [], uOut1 := List.replicate rem true, uOut2 := List.replicate (us + o2) true } (empMR MR)) := by
      intro us; induction us with
      | zero =>
        intro o2; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
        refine vStepIter_succ c p MR 0 _ _ ?_
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vRet, vS1, setS1, VPreStks.get, VPreStks.set]
      | succ us ih =>
        intro o2
        rw [vStepIter_succ c p MR (us + 1) _ (mkVCfg c p MR (some (.inl .unpairAddSLt))
            ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := [], uS := List.replicate us true,
              uTmp := [], uOut1 := List.replicate rem true, uOut2 := List.replicate (o2 + 1) true } (empMR MR))]
        · rw [ih (o2 + 1)]; congr 2; congr 1; congr 1; omega
        · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
            VPreStks.get, VPreStks.set, List.replicate_succ]
    have hsp' : vStepIter c p MR (rem + 1)
        (mkVCfg c p MR (some (.inl .unpairSplit)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := List.replicate s true,
            uTmp := List.replicate rem true, uOut1 := [], uOut2 := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairCopyLt)) ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := [], uOdd := [], uS := List.replicate (d + 1) true,
          uTmp := [], uOut1 := List.replicate rem true, uOut2 := [] } (empMR MR)) := by
      rw [hs_eq]; exact hsp
    have hcp0 := hcp rem 0 0; simp only [List.replicate_zero, add_zero] at hcp0
    have hrt0 := hrt rem 0; simp only [List.replicate_zero, add_zero] at hrt0
    have had0 := had (d + 1) rem
    have c1 := vStepIter_add c p MR t1 (rem + 1) _ _ hloop; rw [hsp'] at c1
    have c2 := vStepIter_add c p MR _ (rem + 1) _ _ c1; rw [hcp0] at c2
    have c3 := vStepIter_add c p MR _ (rem + 1) _ _ c2; rw [hrt0] at c3
    have c4 := vStepIter_add c p MR _ (d + 1 + 1) _ _ c3; rw [had0] at c4
    have hunp : Nat.unpair z = (rem, s) := by
      rw [Nat.unpair]; exact if_pos hlt
    refine ⟨t1 + (rem + 1) + (rem + 1) + (rem + 1) + (d + 1 + 1), by omega, ?_⟩
    rw [hunp]
    rw [show d + 1 + rem = s by omega] at c4
    exact c4
  · set d := rem - s
    have hrem_eq : rem = s + d := by omega
    have hsp := run_unpairSplit_ge c p MR ret
      { st with uRem := [], uOdd := [], uOut2 := [] } s d 0
    simp only [List.replicate_zero, add_zero] at hsp
    have hmv : ∀ m o2,
        vStepIter c p MR (m + 1)
          (mkVCfg c p MR (some (.inl .unpairMoveGe)) ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := [], uS := [], uTmp := List.replicate m true,
              uOut1 := List.replicate s true, uOut2 := List.replicate o2 true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (unpairRetLab c p ret)))
          ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := [], uTmp := [],
            uOut1 := List.replicate s true, uOut2 := List.replicate (m + o2) true } (empMR MR)) := by
      intro m; induction m with
      | zero =>
        intro o2; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
        refine vStepIter_succ c p MR 0 _ _ ?_
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vRet, vS1, setS1, VPreStks.get, VPreStks.set]
      | succ m ih =>
        intro o2
        rw [vStepIter_succ c p MR (m + 1) _ (mkVCfg c p MR (some (.inl .unpairMoveGe))
            ((false, false, false), .inl (ret, none, none))
            { st with
              uRem := [], uOdd := [], uS := [], uTmp := List.replicate m true,
              uOut1 := List.replicate s true, uOut2 := List.replicate (o2 + 1) true } (empMR MR))]
        · rw [ih (o2 + 1)]; congr 2; congr 1; congr 1; omega
        · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
            VPreStks.get, VPreStks.set, List.replicate_succ]
    have hsp' : vStepIter c p MR (s + 1)
        (mkVCfg c p MR (some (.inl .unpairSplit)) ((false, false, false), .inl (ret, none, none))
          { st with
            uRem := [], uOdd := [], uS := List.replicate s true,
            uTmp := List.replicate rem true, uOut1 := [], uOut2 := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairMoveGe)) ((false, false, false), .inl (ret, none, none))
        { st with
          uRem := [], uOdd := [], uS := [],
          uTmp := List.replicate d true, uOut1 := List.replicate s true, uOut2 := [] } (empMR MR)) := by
      rw [hrem_eq]; exact hsp
    have hmv0 := hmv d 0; simp only [List.replicate_zero, add_zero] at hmv0
    have c1 := vStepIter_add c p MR t1 (s + 1) _ _ hloop; rw [hsp'] at c1
    have c2 := vStepIter_add c p MR _ (d + 1) _ _ c1; rw [hmv0] at c2
    have hunp : Nat.unpair z = (s, d) := by
      rw [Nat.unpair]; exact if_neg hlt
    refine ⟨t1 + (s + 1) + (d + 1), by omega, ?_⟩
    rw [hunp]; exact c2

/- Helper: linear stack-to-stack move loops for `uRet0/1/2` -/

private lemma run_unpairAll (w : List Bool) (m : ℕ) :
    let p1 := Nat.unpair m
    let nk := Nat.unpair p1.1
    let ri := Nat.unpair p1.2
    ∃ t ≤ 38 * m + 60,
      vStepIter c p MR t
        (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (0, none, none))
          { inp := w, uRem := List.replicate m true, uOdd := [true] } (empMR MR)) =
      some (mkVCfg c p MR
        (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
        ((false, false, false), .inl (0, none, none))
        { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
          rRem := List.replicate ri.1 true, iStk := List.replicate ri.2 true,
          uOut1 := [true] } (empMR MR)) := by
  intro p1 nk ri
  have hp1_le : p1.1 ≤ m ∧ p1.2 ≤ m := by
    have heq : Nat.pair p1.1 p1.2 = m := Nat.pair_unpair m
    exact ⟨heq ▸ Nat.left_le_pair p1.1 p1.2, heq ▸ Nat.right_le_pair p1.1 p1.2⟩
  have hnk_le : nk.1 ≤ m ∧ nk.2 ≤ m := by
    have heq : Nat.pair nk.1 nk.2 = p1.1 := Nat.pair_unpair p1.1
    exact ⟨(heq ▸ Nat.left_le_pair nk.1 nk.2).trans hp1_le.1,
      (heq ▸ Nat.right_le_pair nk.1 nk.2).trans hp1_le.1⟩
  have hri_le : ri.1 ≤ m ∧ ri.2 ≤ m := by
    have heq : Nat.pair ri.1 ri.2 = p1.2 := Nat.pair_unpair p1.2
    exact ⟨(heq ▸ Nat.left_le_pair ri.1 ri.2).trans hp1_le.2,
      (heq ▸ Nat.right_le_pair ri.1 ri.2).trans hp1_le.2⟩
  obtain ⟨t1, ht1, hu1⟩ := run_unpairSub c p MR 0 { inp := w } m
  dsimp only [unpairRetLab] at hu1
  have h0A : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet0A)) ((false, false, false), .inl (0, none, none))
          { inp := w, pStk := List.replicate b true, uOut1 := List.replicate p1.1 true,
            uOut2 := List.replicate a true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .uRet0B)) ((false, false, false), .inl (0, none, none))
        { inp := w, pStk := List.replicate (a + b) true, uOut1 := List.replicate p1.1 true } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet0A))
          ((false, false, false), .inl (0, none, none))
          { inp := w, pStk := List.replicate (b + 1) true, uOut1 := List.replicate p1.1 true,
            uOut2 := List.replicate a true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have h0B : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet0B)) ((false, false, false), .inl (0, none, none))
          { inp := w, pStk := List.replicate p1.2 true, uRem := List.replicate b true,
            uOut1 := List.replicate a true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (1, none, none))
        { inp := w, pStk := List.replicate p1.2 true, uRem := List.replicate (a + b) true,
          uOdd := [true] } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet0B))
          ((false, false, false), .inl (0, none, none))
          { inp := w, pStk := List.replicate p1.2 true, uRem := List.replicate (b + 1) true,
            uOut1 := List.replicate a true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  obtain ⟨t2, ht2, hu2⟩ := run_unpairSub c p MR 1 { inp := w, pStk := List.replicate p1.2 true } p1.1
  dsimp only [unpairRetLab] at hu2
  have h1A : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet1A)) ((false, false, false), .inl (1, none, none))
          { inp := w, nStk := List.replicate b true, pStk := List.replicate p1.2 true,
            uOut1 := List.replicate a true, uOut2 := List.replicate nk.2 true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .uRet1B)) ((false, false, false), .inl (1, none, none))
        { inp := w, nStk := List.replicate (a + b) true, pStk := List.replicate p1.2 true,
          uOut2 := List.replicate nk.2 true } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet1A))
          ((false, false, false), .inl (1, none, none))
          { inp := w, nStk := List.replicate (b + 1) true, pStk := List.replicate p1.2 true,
            uOut1 := List.replicate a true, uOut2 := List.replicate nk.2 true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have h1B : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet1B)) ((false, false, false), .inl (1, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate b true,
            pStk := List.replicate p1.2 true, uOut2 := List.replicate a true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .uRet1C)) ((false, false, false), .inl (1, none, none))
        { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate (a + b) true,
          pStk := List.replicate p1.2 true } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet1B))
          ((false, false, false), .inl (1, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate (b + 1) true,
            pStk := List.replicate p1.2 true, uOut2 := List.replicate a true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have h1C : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet1C)) ((false, false, false), .inl (1, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
            pStk := List.replicate a true, uRem := List.replicate b true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (2, none, none))
        { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
          uRem := List.replicate (a + b) true, uOdd := [true] } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet1C))
          ((false, false, false), .inl (1, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
            pStk := List.replicate a true, uRem := List.replicate (b + 1) true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  obtain ⟨t3, ht3, hu3⟩ := run_unpairSub c p MR 2
    { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true } p1.2
  dsimp only [unpairRetLab] at hu3
  have h2A : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet2A)) ((false, false, false), .inl (2, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
            rRem := List.replicate b true, uOut1 := List.replicate a true,
            uOut2 := List.replicate ri.2 true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .uRet2B)) ((false, false, false), .inl (2, none, none))
        { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
          rRem := List.replicate (a + b) true, uOut2 := List.replicate ri.2 true } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet2A))
          ((false, false, false), .inl (2, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
            rRem := List.replicate (b + 1) true, uOut1 := List.replicate a true,
            uOut2 := List.replicate ri.2 true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have h2B : ∀ a b,
      vStepIter c p MR (a + 1)
        (mkVCfg c p MR (some (.inl .uRet2B)) ((false, false, false), .inl (2, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
            rRem := List.replicate ri.1 true, iStk := List.replicate b true,
            uOut2 := List.replicate a true } (empMR MR)) =
      some (mkVCfg c p MR
        (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
        ((false, false, false), .inl (0, none, none))
        { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
          rRem := List.replicate ri.1 true, iStk := List.replicate (a + b) true,
          uOut1 := [true] } (empMR MR)) := by
    intro a; induction a with
    | zero =>
      intro b; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      split_ifs with hc <;>
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set, hc]
    | succ a ih =>
      intro b
      rw [vStepIter_succ c p MR (a + 1) _ (mkVCfg c p MR (some (.inl .uRet2B))
          ((false, false, false), .inl (2, none, none))
          { inp := w, nStk := List.replicate nk.1 true, kRem := List.replicate nk.2 true,
            rRem := List.replicate ri.1 true, iStk := List.replicate (b + 1) true,
            uOut2 := List.replicate a true } (empMR MR))]
      · rw [ih (b + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have s0A := h0A p1.2 0; simp only [List.replicate_zero, add_zero] at s0A
  have s0B := h0B p1.1 0; simp only [List.replicate_zero, add_zero] at s0B
  have s1A := h1A nk.1 0; simp only [List.replicate_zero, add_zero] at s1A
  have s1B := h1B nk.2 0; simp only [List.replicate_zero, add_zero] at s1B
  have s1C := h1C p1.2 0; simp only [List.replicate_zero, add_zero] at s1C
  have s2A := h2A ri.1 0; simp only [List.replicate_zero, add_zero] at s2A
  have s2B := h2B ri.2 0; simp only [List.replicate_zero, add_zero] at s2B
  have c1 := vStepIter_add c p MR t1 (p1.2 + 1) _ _ hu1; rw [s0A] at c1
  have c2 := vStepIter_add c p MR _ (p1.1 + 1) _ _ c1; rw [s0B] at c2
  have c3 := vStepIter_add c p MR _ t2 _ _ c2; rw [hu2] at c3
  have c4 := vStepIter_add c p MR _ (nk.1 + 1) _ _ c3; rw [s1A] at c4
  have c5 := vStepIter_add c p MR _ (nk.2 + 1) _ _ c4; rw [s1B] at c5
  have c6 := vStepIter_add c p MR _ (p1.2 + 1) _ _ c5; rw [s1C] at c6
  have c7 := vStepIter_add c p MR _ t3 _ _ c6; rw [hu3] at c7
  have c8 := vStepIter_add c p MR _ (ri.1 + 1) _ _ c7; rw [s2A] at c8
  have c9 := vStepIter_add c p MR _ (ri.2 + 1) _ _ c8; rw [s2B] at c9
  exact ⟨t1 + (p1.2 + 1) + (p1.1 + 1) + t2 + (nk.1 + 1) + (nk.2 + 1) + (p1.2 + 1) +
      t3 + (ri.1 + 1) + (ri.2 + 1), by omega, c9⟩

/- =========================================================================
   Phase 3: Compute `B = n^c + c` and compare `k ≤ B`
   ========================================================================= -/

private lemma run_powStage (st : VPreStks) (n : ℕ) (idx : Fin c) (a : ℕ) :
    vStepIter c p MR (a * (2 * n + 4) + 2)
      (mkVCfg c p MR (some (.inl (.powMove idx))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, uRem := [], uTmp := [],
          uOut1 := List.replicate a true } (empMR MR)) =
    some (mkVCfg c p MR
      (some (.inl (if h : idx.val + 1 < c then .powMove ⟨idx.val + 1, h⟩ else .powAddC)))
      ((false, false, false), .inl (0, none, none))
      { st with
        nStk := List.replicate n true, uRem := [], uTmp := [],
        uOut1 := List.replicate (a * n) true } (empMR MR)) := by
  have hMove : ∀ k r,
      vStepIter c p MR (k + 1)
        (mkVCfg c p MR (some (.inl (.powMove idx))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, uRem := List.replicate r true, uTmp := [],
            uOut1 := List.replicate k true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.powOuter idx))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, uRem := List.replicate (k + r) true, uTmp := [],
          uOut1 := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ k ih =>
      intro r
      rw [vStepIter_succ c p MR (k + 1) _ (mkVCfg c p MR (some (.inl (.powMove idx)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, uRem := List.replicate (r + 1) true, uTmp := [],
            uOut1 := List.replicate k true } (empMR MR))]
      · rw [ih (r + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hCopy : ∀ m b t r,
      vStepIter c p MR (m + 1)
        (mkVCfg c p MR (some (.inl (.powCopy idx))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate m true, uRem := List.replicate r true,
            uTmp := List.replicate t true, uOut1 := List.replicate b true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.powRest idx))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := [], uRem := List.replicate r true,
          uTmp := List.replicate (m + t) true, uOut1 := List.replicate (m + b) true } (empMR MR)) := by
    intro m; induction m with
    | zero =>
      intro b t r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ m ih =>
      intro b t r
      rw [vStepIter_succ c p MR (m + 1) _ (mkVCfg c p MR (some (.inl (.powCopy idx)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate m true, uRem := List.replicate r true,
            uTmp := List.replicate (t + 1) true, uOut1 := List.replicate (b + 1) true } (empMR MR))]
      · rw [ih (b + 1) (t + 1) r]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hRest : ∀ t m b r,
      vStepIter c p MR (t + 1)
        (mkVCfg c p MR (some (.inl (.powRest idx))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate m true, uRem := List.replicate r true,
            uTmp := List.replicate t true, uOut1 := List.replicate b true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.powOuter idx))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate (t + m) true, uRem := List.replicate r true,
          uTmp := [], uOut1 := List.replicate b true } (empMR MR)) := by
    intro t; induction t with
    | zero =>
      intro m b r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ t ih =>
      intro m b r
      rw [vStepIter_succ c p MR (t + 1) _ (mkVCfg c p MR (some (.inl (.powRest idx)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate (m + 1) true, uRem := List.replicate r true,
            uTmp := List.replicate t true, uOut1 := List.replicate b true } (empMR MR))]
      · rw [ih (m + 1) b r]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hOuter : ∀ r b,
      vStepIter c p MR (r * (2 * n + 3) + 1)
        (mkVCfg c p MR (some (.inl (.powOuter idx))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, uRem := List.replicate r true,
            uTmp := [], uOut1 := List.replicate b true } (empMR MR)) =
      some (mkVCfg c p MR
        (some (.inl (if h : idx.val + 1 < c then .powMove ⟨idx.val + 1, h⟩ else .powAddC)))
        ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, uRem := [], uTmp := [],
          uOut1 := List.replicate (r * n + b) true } (empMR MR)) := by
    intro r; induction r with
    | zero =>
      intro b; simp only [Nat.zero_mul, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      split_ifs with h <;>
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set, h]
    | succ r ih =>
      intro b
      have hst0 : TM2.step (verProg c p MR)
          (mkVCfg c p MR (some (.inl (.powOuter idx))) ((false, false, false), .inl (0, none, none))
            { st with
              nStk := List.replicate n true, uRem := List.replicate (r + 1) true,
              uTmp := [], uOut1 := List.replicate b true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.powCopy idx))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, uRem := List.replicate r true,
            uTmp := [], uOut1 := List.replicate b true } (empMR MR)) := by
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
      have sc := hCopy n b 0 r; simp only [List.replicate_zero, add_zero] at sc
      have sr := hRest n 0 (n + b) r; simp only [List.replicate_zero, add_zero] at sr
      have s1 := vStepIter_succ c p MR (n + 1) _ _ hst0; rw [sc] at s1
      have s2 := vStepIter_add c p MR (n + 2) (n + 1) _ _ s1; rw [sr] at s2
      have s3 := vStepIter_add c p MR _ (r * (2 * n + 3) + 1) _ _ s2; rw [ih (n + b)] at s3
      rw [show (r + 1) * (2 * n + 3) + 1 = n + 2 + (n + 1) + (r * (2 * n + 3) + 1) by ring]
      rw [show (r + 1) * n + b = r * n + (n + b) by ring]
      exact s3
  have s1 := hMove a 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hOuter a 0; simp only [List.replicate_zero, add_zero] at s2
  have s := vStepIter_add c p MR (a + 1) (a * (2 * n + 3) + 1) _ _ s1; rw [s2] at s
  rw [show a * (2 * n + 4) + 2 = a + 1 + (a * (2 * n + 3) + 1) by ring]; exact s

private lemma run_powFrom (st : VPreStks) (n : ℕ) :
    ∀ rem, rem ≤ c →
      let idx := c - rem
      ∃ t ≤ rem * ((n + 1) ^ c * (2 * n + 4) + 2) + 1,
        vStepIter c p MR t
          (mkVCfg c p MR
            (some (.inl (if h : idx < c then .powMove ⟨idx, h⟩ else .powAddC)))
            ((false, false, false), .inl (0, none, none))
            { st with
              nStk := List.replicate n true, uRem := [], uTmp := [],
              uOut1 := List.replicate (n ^ idx) true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .cmpKB)) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, uRem := [], uTmp := [],
            uOut1 := List.replicate (n ^ c + c) true } (empMR MR)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, Nat.lt_irrefl, ↓reduceDIte, Nat.zero_mul, zero_add]
    refine ⟨1, le_refl 1, ?_⟩
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp only [TM2.step, verProg]
    rw [stepAux_pushTruesV]
    simp only [TM2.stepAux, VPreStks.get, VPreStks.set, ← List.replicate_add]
    rw [Nat.add_comm c (n ^ c)]
  | succ rem ih =>
    intro hrem
    set idx := c - (rem + 1)
    have hlt : idx < c := by omega
    have hidx1 : idx + 1 = c - rem := by omega
    simp only [hlt, ↓reduceDIte]
    have hst := run_powStage c p MR st n ⟨idx, hlt⟩ (n ^ idx)
    have hpow : n ^ idx * n = n ^ (idx + 1) := (pow_succ n idx).symm
    rw [hpow] at hst
    have hpow_le : n ^ idx ≤ (n + 1) ^ c := by
      calc n ^ idx ≤ (n + 1) ^ idx := Nat.pow_le_pow_left (Nat.le_succ n) idx
        _ ≤ (n + 1) ^ c := Nat.pow_le_pow_right (Nat.succ_pos n) (by omega)
    obtain ⟨trest, htrest, hrestRun⟩ := ih (by omega)
    have hst' : vStepIter c p MR (n ^ idx * (2 * n + 4) + 2)
        (mkVCfg c p MR (some (.inl (.powMove ⟨idx, hlt⟩))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, uRem := [], uTmp := [],
            uOut1 := List.replicate (n ^ idx) true } (empMR MR)) =
      some (mkVCfg c p MR
        (some (.inl (if h : c - rem < c then .powMove ⟨c - rem, h⟩ else .powAddC)))
        ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, uRem := [], uTmp := [],
          uOut1 := List.replicate (n ^ (c - rem)) true } (empMR MR)) := by
      simpa only [hidx1] using hst
    have s := vStepIter_add c p MR _ trest _ _ hst'; rw [hrestRun] at s
    refine ⟨n ^ idx * (2 * n + 4) + 2 + trest, ?_, s⟩
    have hm : n ^ idx * (2 * n + 4) ≤ (n + 1) ^ c * (2 * n + 4) := Nat.mul_le_mul_right _ hpow_le
    have hring : (rem + 1) * ((n + 1) ^ c * (2 * n + 4) + 2) + 1 =
        rem * ((n + 1) ^ c * (2 * n + 4) + 2) + 1 + ((n + 1) ^ c * (2 * n + 4) + 2) := by ring
    omega

private lemma run_cmpKB_le (st : VPreStks) (k B : ℕ) (hle : k ≤ B) :
    ∃ t ≤ 2 * k + B + 3,
      vStepIter c p MR t
        (mkVCfg c p MR (some (.inl .cmpKB)) ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate k true, uTmp := [],
            uOut1 := List.replicate B true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
        ((false, false, false), .inl (0, none, none))
        { st with
          kRem := List.replicate k true, uTmp := [], uOut1 := [] } (empMR MR)) := by
  have hCmp : ∀ m d t,
      vStepIter c p MR (m + 1)
        (mkVCfg c p MR (some (.inl .cmpKB)) ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate m true, uTmp := List.replicate t true,
            uOut1 := List.replicate (m + d) true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .drainB)) ((false, false, false), .inl (0, none, none))
        { st with
          kRem := [], uTmp := List.replicate (m + t) true,
          uOut1 := List.replicate d true } (empMR MR)) := by
    intro m; induction m with
    | zero =>
      intro d t; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ m ih =>
      intro d t
      rw [show m + 1 + d = (m + d) + 1 by omega]
      rw [vStepIter_succ c p MR (m + 1) _ (mkVCfg c p MR (some (.inl .cmpKB))
          ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate m true, uTmp := List.replicate (t + 1) true,
            uOut1 := List.replicate (m + d) true } (empMR MR))]
      · rw [ih d (t + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hDrain : ∀ d,
      vStepIter c p MR (d + 1)
        (mkVCfg c p MR (some (.inl .drainB)) ((false, false, false), .inl (0, none, none))
          { st with
            kRem := [], uTmp := List.replicate k true,
            uOut1 := List.replicate d true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .restK)) ((false, false, false), .inl (0, none, none))
        { st with
          kRem := [], uTmp := List.replicate k true, uOut1 := [] } (empMR MR)) := by
    intro d; induction d with
    | zero =>
      rw [show (0 : ℕ) + 1 = 1 from rfl]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ d ih =>
      rw [vStepIter_succ c p MR (d + 1) _ (mkVCfg c p MR (some (.inl .drainB))
          ((false, false, false), .inl (0, none, none))
          { st with
            kRem := [], uTmp := List.replicate k true,
            uOut1 := List.replicate d true } (empMR MR))]
      · exact ih
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hRest : ∀ t m,
      vStepIter c p MR (t + 1)
        (mkVCfg c p MR (some (.inl .restK)) ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate m true, uTmp := List.replicate t true,
            uOut1 := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hAdd ⟨0, Nat.zero_lt_succ _⟩)))
        ((false, false, false), .inl (0, none, none))
        { st with
          kRem := List.replicate (t + m) true, uTmp := [], uOut1 := [] } (empMR MR)) := by
    intro t; induction t with
    | zero =>
      intro m; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ t ih =>
      intro m
      rw [vStepIter_succ c p MR (t + 1) _ (mkVCfg c p MR (some (.inl .restK))
          ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate (m + 1) true, uTmp := List.replicate t true,
            uOut1 := [] } (empMR MR))]
      · rw [ih (m + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  set d := B - k
  have hBeq : B = k + d := by omega
  have s1 := hCmp k d 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hDrain d
  have s3 := hRest k 0; simp only [List.replicate_zero, add_zero] at s3
  have c1 := vStepIter_add c p MR (k + 1) (d + 1) _ _ s1; rw [s2] at c1
  have c2 := vStepIter_add c p MR _ (k + 1) _ _ c1; rw [s3] at c2
  refine ⟨k + 1 + (d + 1) + (k + 1), by omega, ?_⟩
  rw [hBeq]; exact c2

private lemma run_cmpKB_gt (st : VPreStks) (k B : ℕ) (hgt : B < k) (hout : st.out = []) :
    ∃ t ≤ st.totalLen + k + B + 20,
      vStepIter c p MR t
        (mkVCfg c p MR (some (.inl .cmpKB)) ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate k true, uTmp := [],
            uOut1 := List.replicate B true } (empMR MR)) =
      some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [true])) := by
  have hCmp : ∀ b d t,
      vStepIter c p MR (b + 1)
        (mkVCfg c p MR (some (.inl .cmpKB)) ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate (b + d + 1) true, uTmp := List.replicate t true,
            uOut1 := List.replicate b true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
        ((false, false, false), .inl (0, none, none))
        { st with
          kRem := List.replicate (d + 1) true, uTmp := List.replicate (b + t) true,
          uOut1 := [] } (empMR MR)) := by
    intro b; induction b with
    | zero =>
      intro d t; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]
    | succ b ih =>
      intro d t
      rw [show b + 1 + d + 1 = (b + d + 1) + 1 by omega]
      rw [vStepIter_succ c p MR (b + 1) _ (mkVCfg c p MR (some (.inl .cmpKB))
          ((false, false, false), .inl (0, none, none))
          { st with
            kRem := List.replicate (b + d + 1) true, uTmp := List.replicate (t + 1) true,
            uOut1 := List.replicate b true } (empMR MR))]
      · rw [ih d (t + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  set d := k - B - 1
  have hkeq : k = B + d + 1 := by omega
  have s1 := hCmp B d 0; simp only [List.replicate_zero, add_zero] at s1
  set stEnd : VPreStks :=
    { st with kRem := List.replicate (d + 1) true, uTmp := List.replicate B true, uOut1 := [] }
  have hd := run_drainAll c p MR true stEnd hout
  have c1 := vStepIter_add c p MR (B + 1) (stEnd.totalLen + 15) _ _ s1; rw [hd] at c1
  refine ⟨B + 1 + (stEnd.totalLen + 15), ?_, ?_⟩
  · simp only [stEnd, VPreStks.totalLen, List.length_replicate, List.length_nil]
    omega
  · rw [hkeq]; exact c1

/- =========================================================================
   Phase 4: Unary Horner evaluation of `p.eval n` onto `pStk`
   ========================================================================= -/

private lemma run_hMul (st : VPreStks) (n : ℕ) (j : Fin p.natDegree) (a : ℕ) :
    vStepIter c p MR (a * (2 * n + 4) + 2)
      (mkVCfg c p MR (some (.inl (.hMulMove j))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, pStk := List.replicate a true,
          uRem := [], uTmp := [] } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩)))
      ((false, false, false), .inl (0, none, none))
      { st with
        nStk := List.replicate n true, pStk := List.replicate (a * n) true,
        uRem := [], uTmp := [] } (empMR MR)) := by
  have hMove : ∀ k r,
      vStepIter c p MR (k + 1)
        (mkVCfg c p MR (some (.inl (.hMulMove j))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate k true,
            uRem := List.replicate r true, uTmp := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hMulOuter j))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, pStk := [],
          uRem := List.replicate (k + r) true, uTmp := [] } (empMR MR)) := by
    intro k; induction k with
    | zero =>
      intro r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ k ih =>
      intro r
      rw [vStepIter_succ c p MR (k + 1) _ (mkVCfg c p MR (some (.inl (.hMulMove j)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate k true,
            uRem := List.replicate (r + 1) true, uTmp := [] } (empMR MR))]
      · rw [ih (r + 1)]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hCopy : ∀ m b t r,
      vStepIter c p MR (m + 1)
        (mkVCfg c p MR (some (.inl (.hMulCopy j))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate m true, pStk := List.replicate b true,
            uRem := List.replicate r true, uTmp := List.replicate t true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hMulRest j))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := [], pStk := List.replicate (m + b) true,
          uRem := List.replicate r true, uTmp := List.replicate (m + t) true } (empMR MR)) := by
    intro m; induction m with
    | zero =>
      intro b t r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ m ih =>
      intro b t r
      rw [vStepIter_succ c p MR (m + 1) _ (mkVCfg c p MR (some (.inl (.hMulCopy j)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate m true, pStk := List.replicate (b + 1) true,
            uRem := List.replicate r true, uTmp := List.replicate (t + 1) true } (empMR MR))]
      · rw [ih (b + 1) (t + 1) r]; congr 2; congr 1 <;> (congr 1; omega)
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hRest : ∀ t m b r,
      vStepIter c p MR (t + 1)
        (mkVCfg c p MR (some (.inl (.hMulRest j))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate m true, pStk := List.replicate b true,
            uRem := List.replicate r true, uTmp := List.replicate t true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hMulOuter j))) ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate (t + m) true, pStk := List.replicate b true,
          uRem := List.replicate r true, uTmp := [] } (empMR MR)) := by
    intro t; induction t with
    | zero =>
      intro m b r; rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ t ih =>
      intro m b r
      rw [vStepIter_succ c p MR (t + 1) _ (mkVCfg c p MR (some (.inl (.hMulRest j)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate (m + 1) true, pStk := List.replicate b true,
            uRem := List.replicate r true, uTmp := List.replicate t true } (empMR MR))]
      · rw [ih (m + 1) b r]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
  have hOuter : ∀ r b,
      vStepIter c p MR (r * (2 * n + 3) + 1)
        (mkVCfg c p MR (some (.inl (.hMulOuter j))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate b true,
            uRem := List.replicate r true, uTmp := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hAdd ⟨j.val + 1, by omega⟩)))
        ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, pStk := List.replicate (r * n + b) true,
          uRem := [], uTmp := [] } (empMR MR)) := by
    intro r; induction r with
    | zero =>
      intro b; simp only [Nat.zero_mul, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | succ r ih =>
      intro b
      have hst0 : TM2.step (verProg c p MR)
          (mkVCfg c p MR (some (.inl (.hMulOuter j))) ((false, false, false), .inl (0, none, none))
            { st with
              nStk := List.replicate n true, pStk := List.replicate b true,
              uRem := List.replicate (r + 1) true, uTmp := [] } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.hMulCopy j))) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate b true,
            uRem := List.replicate r true, uTmp := [] } (empMR MR)) := by
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]
      have sc := hCopy n b 0 r; simp only [List.replicate_zero, add_zero] at sc
      have sr := hRest n 0 (n + b) r; simp only [List.replicate_zero, add_zero] at sr
      have s1 := vStepIter_succ c p MR (n + 1) _ _ hst0; rw [sc] at s1
      have s2 := vStepIter_add c p MR (n + 2) (n + 1) _ _ s1; rw [sr] at s2
      have s3 := vStepIter_add c p MR _ (r * (2 * n + 3) + 1) _ _ s2; rw [ih (n + b)] at s3
      rw [show (r + 1) * (2 * n + 3) + 1 = n + 2 + (n + 1) + (r * (2 * n + 3) + 1) by ring]
      rw [show (r + 1) * n + b = r * n + (n + b) by ring]
      exact s3
  have s1 := hMove a 0; simp only [List.replicate_zero, add_zero] at s1
  have s2 := hOuter a 0; simp only [List.replicate_zero, add_zero] at s2
  have s := vStepIter_add c p MR (a + 1) (a * (2 * n + 3) + 1) _ _ s1; rw [s2] at s
  rw [show a * (2 * n + 4) + 2 = a + 1 + (a * (2 * n + 3) + 1) by ring]; exact s

private lemma run_hornerFrom (st : VPreStks) (n : ℕ) :
    ∀ rem, rem ≤ p.natDegree →
      let j := p.natDegree - rem
      ∃ t ≤ (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3),
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl (.hAdd ⟨j, by omega⟩)))
            ((false, false, false), .inl (0, none, none))
            { st with
              nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n j * n) true,
              uRem := [], uTmp := [] } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .initLoop)) ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate (p.eval n) true,
            uRem := [], uTmp := [] } (empMR MR)) := by
  intro rem
  induction rem with
  | zero =>
    intro _
    simp only [Nat.sub_zero, zero_add, one_mul]
    refine ⟨1, by omega, ?_⟩
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp only [TM2.step, verProg]
    rw [stepAux_pushTruesV]
    simp only [Nat.lt_irrefl, ↓reduceDIte, TM2.stepAux, VPreStks.get, VPreStks.set,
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
    have hstep0 : TM2.step (verProg c p MR)
        (mkVCfg c p MR (some (.inl (.hAdd ⟨j, by omega⟩)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n j * n) true,
            uRem := [], uTmp := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hMulMove ⟨j, hlt⟩)))
        ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n (j + 1)) true,
          uRem := [], uTmp := [] } (empMR MR)) := by
      simp only [TM2.step, verProg]
      rw [stepAux_pushTruesV]
      simp only [hlt, ↓reduceDIte, TM2.stepAux, VPreStks.get, VPreStks.set, ← List.replicate_add]
      have heq : p.coeff (p.natDegree - j) + hornerAcc p n j * n = hornerAcc p n (j + 1) := by
        rw [hornerAcc]; omega
      rw [heq]
    have hmul := run_hMul c p MR st n ⟨j, hlt⟩ (hornerAcc p n (j + 1))
    obtain ⟨trest, htrest, hrec⟩ := ih (by omega)
    have hmul' : vStepIter c p MR (hornerAcc p n (j + 1) * (2 * n + 4) + 2)
        (mkVCfg c p MR (some (.inl (.hMulMove ⟨j, hlt⟩)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n true, pStk := List.replicate (hornerAcc p n (j + 1)) true,
            uRem := [], uTmp := [] } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl (.hAdd ⟨p.natDegree - rem, by omega⟩)))
        ((false, false, false), .inl (0, none, none))
        { st with
          nStk := List.replicate n true,
          pStk := List.replicate (hornerAcc p n (p.natDegree - rem) * n) true,
          uRem := [], uTmp := [] } (empMR MR)) := by
      simpa only [hj1] using hmul
    have s1 := vStepIter_succ c p MR (hornerAcc p n (j + 1) * (2 * n + 4) + 2) _ _ hstep0; rw [hmul'] at s1
    have s2 := vStepIter_add c p MR _ trest _ _ s1; rw [hrec] at s2
    have hacc_le : hornerAcc p n (j + 1) ≤ p.eval (n + 1) :=
      hornerAcc_le_eval_succ p n (j + 1) (by omega)
    have hmul_le : hornerAcc p n (j + 1) * (2 * n + 4) ≤ p.eval (n + 1) * (2 * n + 4) :=
      Nat.mul_le_mul_right _ hacc_le
    refine ⟨hornerAcc p n (j + 1) * (2 * n + 4) + 2 + 1 + trest, ?_, s2⟩
    have hring : (rem + 1 + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) =
        (rem + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) + (p.eval (n + 1) * (2 * n + 4) + 3) := by ring
    omega

/- =========================================================================
   Phase 5: Helper lemmas for `loopHead`
   ========================================================================= -/

private lemma run_parseCurX_some (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (w x rest acc : List Bool),
      undelimit w = some (x, rest) →
      vStepIter c p MR (x.length + 1)
        (mkVCfg c p MR (some (.inl .parseCurX)) (flags, .inl (0, none, none))
          { st with inp := w, curX := acc } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .parseCurW)) (flags, .inl (0, none, none))
        { st with inp := rest, curX := x.reverse ++ acc } (empMR MR)) := by
  intro w
  generalize hlen : w.length = L
  induction L using Nat.strong_induction_on generalizing w with
  | h L ih =>
    intro x rest acc hu
    match w with
    | [] => simp [undelimit] at hu
    | [true] => simp [undelimit] at hu
    | false :: w' =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | true :: b :: w' =>
      simp only [undelimit, Option.map_eq_some_iff] at hu
      rcases hu with ⟨⟨x', rest'⟩, hu', hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hlt : w'.length < L := by simp at hlen; omega
      have hrec := ih w'.length hlt w' rfl x' rest' (b :: acc) hu'
      rw [List.length_cons, show x'.length + 1 + 1 = (x'.length + 1) + 1 from rfl]
      rw [vStepIter_succ c p MR (x'.length + 1) _ (mkVCfg c p MR (some (.inl .parseCurX))
          (flags, .inl (0, none, none)) { st with inp := w', curX := b :: acc } (empMR MR))]
      · rw [hrec]; simp [List.reverse_cons, List.append_assoc]
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma run_parseCurX_none (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (w acc : List Bool),
      undelimit w = none →
      ∃ t ≤ w.length + 1, ∃ inp' curX',
        inp'.length + curX'.length ≤ w.length + acc.length ∧
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .parseCurX)) (flags, .inl (0, none, none))
            { st with inp := w, curX := acc } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
          ((false, false, false), .inl (0, none, none))
          { st with inp := inp', curX := curX' } (empMR MR)) := by
  intro w
  generalize hlen : w.length = L
  induction L using Nat.strong_induction_on generalizing w with
  | h L ih =>
    intro acc hu
    match w with
    | [] =>
      refine ⟨1, by omega, [], acc, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | [true] =>
      refine ⟨1, by omega, [], acc, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | false :: _ => simp [undelimit] at hu
    | true :: b :: w' =>
      simp only [undelimit, Option.map_eq_none_iff] at hu
      have hlt : w'.length < L := by simp at hlen; omega
      obtain ⟨t', ht', inp', curX', hsz, hrec⟩ := ih w'.length hlt w' rfl (b :: acc) hu
      refine ⟨t' + 1, by simp; omega, inp', curX', by simp at hsz ⊢; omega, ?_⟩
      rw [vStepIter_succ c p MR t' _ (mkVCfg c p MR (some (.inl .parseCurX))
          (flags, .inl (0, none, none)) { st with inp := w', curX := b :: acc } (empMR MR))]
      · exact hrec
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma run_parseCurW_some (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (w x rest acc : List Bool),
      undelimit w = some (x, rest) →
      vStepIter c p MR (x.length + 1)
        (mkVCfg c p MR (some (.inl .parseCurW)) (flags, .inl (0, none, none))
          { st with inp := w, curW := acc } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .checkXLen)) (flags, .inl (0, none, none))
        { st with inp := rest, curW := x.reverse ++ acc } (empMR MR)) := by
  intro w
  generalize hlen : w.length = L
  induction L using Nat.strong_induction_on generalizing w with
  | h L ih =>
    intro x rest acc hu
    match w with
    | [] => simp [undelimit] at hu
    | [true] => simp [undelimit] at hu
    | false :: w' =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | true :: b :: w' =>
      simp only [undelimit, Option.map_eq_some_iff] at hu
      rcases hu with ⟨⟨x', rest'⟩, hu', hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hlt : w'.length < L := by simp at hlen; omega
      have hrec := ih w'.length hlt w' rfl x' rest' (b :: acc) hu'
      rw [List.length_cons, show x'.length + 1 + 1 = (x'.length + 1) + 1 from rfl]
      rw [vStepIter_succ c p MR (x'.length + 1) _ (mkVCfg c p MR (some (.inl .parseCurW))
          (flags, .inl (0, none, none)) { st with inp := w', curW := b :: acc } (empMR MR))]
      · rw [hrec]; simp [List.reverse_cons, List.append_assoc]
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma run_parseCurW_none (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (w acc : List Bool),
      undelimit w = none →
      ∃ t ≤ w.length + 1, ∃ inp' curW',
        inp'.length + curW'.length ≤ w.length + acc.length ∧
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .parseCurW)) (flags, .inl (0, none, none))
            { st with inp := w, curW := acc } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
          ((false, false, false), .inl (0, none, none))
          { st with inp := inp', curW := curW' } (empMR MR)) := by
  intro w
  generalize hlen : w.length = L
  induction L using Nat.strong_induction_on generalizing w with
  | h L ih =>
    intro acc hu
    match w with
    | [] =>
      refine ⟨1, by omega, [], acc, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | [true] =>
      refine ⟨1, by omega, [], acc, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | false :: _ => simp [undelimit] at hu
    | true :: b :: w' =>
      simp only [undelimit, Option.map_eq_none_iff] at hu
      have hlt : w'.length < L := by simp at hlen; omega
      obtain ⟨t', ht', inp', curW', hsz, hrec⟩ := ih w'.length hlt w' rfl (b :: acc) hu
      refine ⟨t' + 1, by simp; omega, inp', curW', by simp at hsz ⊢; omega, ?_⟩
      rw [vStepIter_succ c p MR t' _ (mkVCfg c p MR (some (.inl .parseCurW))
          (flags, .inl (0, none, none)) { st with inp := w', curW := b :: acc } (empMR MR))]
      · exact hrec
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma undelimit_length_le :
    ∀ (w x rest : List Bool), undelimit w = some (x, rest) →
      2 * x.length + 1 + rest.length = w.length := by
  intro w
  generalize hlen : w.length = L
  induction L using Nat.strong_induction_on generalizing w with
  | h L ih =>
    intro x rest hu
    match w with
    | [] => simp [undelimit] at hu
    | [true] => simp [undelimit] at hu
    | false :: w' =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩; simp only [List.length_nil]; simp at hlen; omega
    | true :: b :: w' =>
      simp only [undelimit, Option.map_eq_some_iff] at hu
      rcases hu with ⟨⟨x', rest'⟩, hu', hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have := ih w'.length (by simp at hlen; omega) w' rfl x' rest' hu'
      simp at hlen ⊢; omega

/- Length checks `checkXLen` + `restN`, `checkWLen` + `restP` + `revWForMR` -/

private lemma run_checkXLen_eq (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (xs us : List Bool) (odd : ℕ),
      vStepIter c p MR (xs.length + 1)
        (mkVCfg c p MR (some (.inl .checkXLen)) (flags, .inl (0, none, none))
          { st with
            nStk := List.replicate xs.length true, curX := xs,
            uOdd := List.replicate odd true, uS := us } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .restN)) (flags, .inl (0, none, none))
        { st with
          nStk := [], curX := [],
          uOdd := List.replicate (xs.length + odd) true, uS := xs.reverse ++ us } (empMR MR)) := by
  intro xs
  induction xs with
  | nil =>
    intro us odd
    simp only [List.length_nil, zero_add, List.replicate_zero, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2, VPreStks.get, VPreStks.set]
  | cons b t ih =>
    intro us odd
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .checkXLen))
        (flags, .inl (0, none, none))
        { st with
          nStk := List.replicate t.length true, curX := t,
          uOdd := List.replicate (odd + 1) true, uS := b :: us } (empMR MR))]
    · rw [ih (b :: us) (odd + 1)]
      congr 2; congr 1
      · congr 1; omega
      · simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_checkXLen_ne (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (xs us : List Bool) (n odd : ℕ), xs.length ≠ n →
      ∃ t ≤ xs.length + 1, ∃ n' odd' curX' us',
        n' + odd' + curX'.length + us'.length ≤ n + odd + xs.length + us.length ∧
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .checkXLen)) (flags, .inl (0, none, none))
            { st with
              nStk := List.replicate n true, curX := xs,
              uOdd := List.replicate odd true, uS := us } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
          ((false, false, false), .inl (0, none, none))
          { st with
            nStk := List.replicate n' true, curX := curX',
            uOdd := List.replicate odd' true, uS := us' } (empMR MR)) := by
  intro xs
  induction xs with
  | nil =>
    intro us n odd hne
    cases n with
    | zero => exact absurd rfl hne
    | succ n =>
      refine ⟨1, by simp, n + 1, odd, [], us, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
        VPreStks.get, VPreStks.set, List.replicate_succ]
  | cons b t ih =>
    intro us n odd hne
    cases n with
    | zero =>
      refine ⟨1, by simp, 0, odd, t, us, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
        VPreStks.get, VPreStks.set]
    | succ n =>
      have hne' : t.length ≠ n := by simp at hne; omega
      obtain ⟨t', ht', n', odd', curX', us', hsz, hrec⟩ := ih (b :: us) n (odd + 1) hne'
      refine ⟨t' + 1, by simp; omega, n', odd', curX', us', by simp at hsz ⊢; omega, ?_⟩
      rw [vStepIter_succ c p MR t' _ (mkVCfg c p MR (some (.inl .checkXLen))
          (flags, .inl (0, none, none))
          { st with
            nStk := List.replicate n true, curX := t,
            uOdd := List.replicate (odd + 1) true, uS := b :: us } (empMR MR))]
      · exact hrec
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
          VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_restN (flags : Bool × Bool × Bool) (st : VPreStks) (odd n : ℕ) :
    vStepIter c p MR (odd + 1)
      (mkVCfg c p MR (some (.inl .restN)) (flags, .inl (0, none, none))
        { st with nStk := List.replicate n true, uOdd := List.replicate odd true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .checkWLen)) (flags, .inl (0, none, none))
      { st with nStk := List.replicate (odd + n) true, uOdd := [] } (empMR MR)) := by
  induction odd generalizing n with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | succ odd ih =>
    rw [vStepIter_succ c p MR (odd + 1) _ (mkVCfg c p MR (some (.inl .restN))
        (flags, .inl (0, none, none))
        { st with nStk := List.replicate (n + 1) true, uOdd := List.replicate odd true } (empMR MR))]
    · rw [ih (n + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_checkWLen_le (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (ws tmp : List Bool) (d odd : ℕ),
      vStepIter c p MR (ws.length + 1)
        (mkVCfg c p MR (some (.inl .checkWLen)) (flags, .inl (0, none, none))
          { st with
            pStk := List.replicate (ws.length + d) true, curW := ws,
            uOdd := List.replicate odd true, uTmp := tmp } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .restP)) (flags, .inl (0, none, none))
        { st with
          pStk := List.replicate d true, curW := [],
          uOdd := List.replicate (ws.length + odd) true, uTmp := ws.reverse ++ tmp } (empMR MR)) := by
  intro ws
  induction ws with
  | nil =>
    intro tmp d odd
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2, VPreStks.get, VPreStks.set]
  | cons b t ih =>
    intro tmp d odd
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl,
      show t.length + 1 + d = (t.length + d) + 1 by omega]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .checkWLen))
        (flags, .inl (0, none, none))
        { st with
          pStk := List.replicate (t.length + d) true, curW := t,
          uOdd := List.replicate (odd + 1) true, uTmp := b :: tmp } (empMR MR))]
    · rw [ih (b :: tmp) d (odd + 1)]
      congr 2; congr 1
      · congr 1; omega
      · simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_checkWLen_gt (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (ws tmp : List Bool) (pn odd : ℕ), pn < ws.length →
      ∃ t ≤ ws.length + 1, ∃ odd' curW' tmp',
        odd' + curW'.length + tmp'.length ≤ pn + odd + ws.length + tmp.length ∧
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .checkWLen)) (flags, .inl (0, none, none))
            { st with
              pStk := List.replicate pn true, curW := ws,
              uOdd := List.replicate odd true, uTmp := tmp } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
          ((false, false, false), .inl (0, none, none))
          { st with
            pStk := [], curW := curW',
            uOdd := List.replicate odd' true, uTmp := tmp' } (empMR MR)) := by
  intro ws
  induction ws with
  | nil => intro _ _ _ hgt; simp at hgt
  | cons b t ih =>
    intro tmp pn odd hgt
    cases pn with
    | zero =>
      refine ⟨1, by simp, odd, t, tmp, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
        VPreStks.get, VPreStks.set]
    | succ pn =>
      have hgt' : pn < t.length := by simp at hgt; omega
      obtain ⟨t', ht', odd', curW', tmp', hsz, hrec⟩ := ih (b :: tmp) pn (odd + 1) hgt'
      refine ⟨t' + 1, by simp; omega, odd', curW', tmp', by simp at hsz ⊢; omega, ?_⟩
      rw [vStepIter_succ c p MR t' _ (mkVCfg c p MR (some (.inl .checkWLen))
          (flags, .inl (0, none, none))
          { st with
            pStk := List.replicate pn true, curW := t,
            uOdd := List.replicate (odd + 1) true, uTmp := b :: tmp } (empMR MR))]
      · exact hrec
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
          VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_restP (flags : Bool × Bool × Bool) (st : VPreStks) (odd pn : ℕ) :
    vStepIter c p MR (odd + 1)
      (mkVCfg c p MR (some (.inl .restP)) (flags, .inl (0, none, none))
        { st with pStk := List.replicate pn true, uOdd := List.replicate odd true } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .revWForMR)) (flags, .inl (0, none, none))
      { st with pStk := List.replicate (odd + pn) true, uOdd := [] } (empMR MR)) := by
  induction odd generalizing pn with
  | zero =>
    rw [show (0 : ℕ) + 1 = 1 from rfl, zero_add]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | succ odd ih =>
    rw [vStepIter_succ c p MR (odd + 1) _ (mkVCfg c p MR (some (.inl .restP))
        (flags, .inl (0, none, none))
        { st with pStk := List.replicate (pn + 1) true, uOdd := List.replicate odd true } (empMR MR))]
    · rw [ih (pn + 1)]; congr 2; congr 1; congr 1; omega
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
        VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_revWForMR (hasPrev bitOk : Bool) (st : VPreStks) (tmp cw : List Bool) :
    vStepIter c p MR (tmp.length + 1)
      (mkVCfg c p MR (some (.inl .revWForMR)) ((hasPrev, bitOk, false), .inl (0, none, none))
        { st with curW := cw, uTmp := tmp } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl (if hasPrev then .cmpPrev else .moveUStoCurX)))
      ((hasPrev, bitOk, false), .inl (0, none, none))
      { st with curW := tmp.reverse ++ cw, uTmp := [] } (empMR MR)) := by
  induction tmp generalizing cw with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    cases hasPrev <;>
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .revWForMR))
        ((hasPrev, bitOk, false), .inl (0, none, none))
        { st with curW := b :: cw, uTmp := t } (empMR MR))]
    · rw [ih (b :: cw)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

/- Comparison `cmpPrev`, `moveUStoCurX`, and emitting `bitEncode (curX, curW)` to `MR.tm` -/

private lemma run_cmpPrev (bitOk : Bool) (st : VPreStks) :
    ∀ (px cx acc : List Bool) (lt : Bool), px.length = cx.length →
      vStepIter c p MR (px.length + 1)
        (mkVCfg c p MR (some (.inl .cmpPrev)) ((true, bitOk, lt), .inl (0, none, none))
          { st with prevX := px, curX := acc, uS := cx } (empMR MR)) =
      some (if ltValAux px cx lt then
          mkVCfg c p MR (some (.inl .emitMRW)) ((true, bitOk, false), .inl (0, none, none))
            { st with prevX := [], curX := cx.reverse ++ acc, uS := [] } (empMR MR)
        else
          mkVCfg c p MR (some (.inl (.drainAll true 0)))
            ((false, false, false), .inl (0, none, none))
            { st with prevX := [], curX := cx.reverse ++ acc, uS := [] } (empMR MR)) := by
  intro px
  induction px with
  | nil =>
    intro cx acc lt hlen
    cases cx with
    | cons _ _ => simp at hlen
    | nil =>
      simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append, ltValAux]
      refine vStepIter_succ c p MR 0 _ _ ?_
      cases lt <;>
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
          VPreStks.get, VPreStks.set]
  | cons a ta ih =>
    intro cx acc lt hlen
    cases cx with
    | nil => simp at hlen
    | cons b tb =>
      simp only [List.length_cons, Nat.succ.injEq] at hlen
      rw [List.length_cons, show ta.length + 1 + 1 = (ta.length + 1) + 1 from rfl]
      rw [vStepIter_succ c p MR (ta.length + 1) _ (mkVCfg c p MR (some (.inl .cmpPrev))
          ((true, bitOk, if a == b then lt else !a), .inl (0, none, none))
          { st with prevX := ta, curX := b :: acc, uS := tb } (empMR MR))]
      · rw [ih tb (b :: acc) (if a == b then lt else !a) hlen]
        simp only [ltValAux, List.reverse_cons, List.append_assoc, List.singleton_append]
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
          VPreStks.get, VPreStks.set]

private lemma run_moveUStoCurX (bitOk : Bool) (st : VPreStks) (cx acc : List Bool) :
    vStepIter c p MR (cx.length + 1)
      (mkVCfg c p MR (some (.inl .moveUStoCurX)) ((false, bitOk, false), .inl (0, none, none))
        { st with curX := acc, uS := cx } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .emitMRW)) ((false, bitOk, false), .inl (0, none, none))
      { st with curX := cx.reverse ++ acc, uS := [] } (empMR MR)) := by
  induction cx generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .moveUStoCurX))
        ((false, bitOk, false), .inl (0, none, none))
        { st with curX := b :: acc, uS := t } (empMR MR))]
    · rw [ih (b :: acc)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma run_emitMRW (flags : Bool × Bool × Bool) (st : VPreStks) :
    ∀ (wr acc : List Bool),
      vStepIter c p MR (wr.length + 1)
        (mkVCfg c p MR (some (.inl .emitMRW)) (flags, .inl (0, none, none))
          { st with curW := wr }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode acc)))) =
      some (mkVCfg c p MR (some (.inl .emitMRX)) (flags, .inl (0, none, none))
        { st with curW := [] }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (List.map MR.inputAlphabet.invFun (delimit (bitEncode ([] : List Bool)) ++ bitEncode (wr.reverse ++ acc))))) := by
  intro wr
  induction wr with
  | nil =>
    intro acc
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inl, VPreStks.get,
      List.head?_nil, Option.isSome_none, cond_false, update_mkVStk_inl, VPreStks.set,
      List.tail_nil, mkVStk_inr, update_mkVStk_inr]
    congr 2; funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkVStk]
      by_cases h : j = MR.tm.k₀
      · subst h
        simp only [Function.update, ↓reduceDIte, delimit_bitEncode_nil, List.singleton_append,
          List.map_cons]
      · simp only [Function.update, dif_neg h]
  | cons b t ih =>
    intro acc
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .emitMRW))
        (flags, .inl (0, none, none)) { st with curW := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode (b :: acc)))))]
    · rw [ih (b :: acc)]; simp [List.reverse_cons, List.append_assoc]
    · simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inl, VPreStks.get,
        List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, update_mkVStk_inl,
        VPreStks.set, List.tail_cons, mkVStk_inr, update_mkVStk_inr]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkVStk]
        by_cases h : j = MR.tm.k₀
        · subst h
          simp only [Function.update, ↓reduceDIte, bitEncode_list_cons, List.map_cons]
        · simp only [Function.update, dif_neg h]

private lemma run_emitMRX (flags : Bool × Bool × Bool) (st : VPreStks) (cw : List Bool) :
    ∀ (xr acc : List Bool),
      vStepIter c p MR (xr.length + 1)
        (mkVCfg c p MR (some (.inl .emitMRX)) (flags, .inl (0, none, none))
          { st with prevX := acc, curX := xr }
          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
            (empMR MR) MR.tm.k₀
            (List.map MR.inputAlphabet.invFun (delimit (bitEncode acc) ++ bitEncode cw)))) =
      some (liftMRCfg c p MR flags
        { st with prevX := xr.reverse ++ acc, curX := [] }
        (initList MR.tm (List.map MR.inputAlphabet.invFun (bitEncode (xr.reverse ++ acc, cw))))) := by
  intro xr
  induction xr with
  | nil =>
    intro acc
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inl, VPreStks.get,
      List.head?_nil, Option.isSome_none, cond_false, update_mkVStk_inl, VPreStks.set,
      List.tail_nil]
    congr 1; dsimp only [liftMRCfg, initList, bitEncode_pair]; congr 1
    funext j; rcases j with j | j
    · cases j <;> rfl
    · dsimp only [mkVStk, Function.update, empMR]; split_ifs with h
      · subst h; rfl
      · rfl
  | cons b t ih =>
    intro acc
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .emitMRX))
        (flags, .inl (0, none, none)) { st with prevX := b :: acc, curX := t }
        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
          (empMR MR) MR.tm.k₀
          (List.map MR.inputAlphabet.invFun (delimit (bitEncode (b :: acc)) ++ bitEncode cw))))]
    · rw [ih (b :: acc)]; simp [List.reverse_cons, List.append_assoc]
    · simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inl, VPreStks.get,
        List.head?_cons, Option.isSome_some, cond_true, Option.getD_some, update_mkVStk_inl,
        VPreStks.set, List.tail_cons, mkVStk_inr, update_mkVStk_inr]
      congr 2; funext j; rcases j with j | j
      · cases j <;> rfl
      · dsimp only [mkVStk]
        by_cases h : j = MR.tm.k₀
        · subst h
          simp only [Function.update, ↓reduceDIte, delimit_bitEncode_cons, List.cons_append,
            List.map_cons]
        · simp only [Function.update, dif_neg h]

/- Checking bit `i` of `prevX` when `rRem` reaches `0` -/

private lemma run_restPrevAfterBit (bitOk : Bool) (st : VPreStks) (cx px : List Bool) :
    vStepIter c p MR (cx.length + 1)
      (mkVCfg c p MR (some (.inl .restPrevAfterBit)) ((true, bitOk, false), .inl (0, none, none))
        { st with prevX := px, curX := cx } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .loopHead)) ((true, bitOk, false), .inl (0, none, none))
      { st with prevX := cx.reverse ++ px, curX := [] } (empMR MR)) := by
  induction cx generalizing px with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .restPrevAfterBit))
        ((true, bitOk, false), .inl (0, none, none))
        { st with prevX := b :: px, curX := t } (empMR MR))]
    · rw [ih (b :: px)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma run_checkBitI (bitOk : Bool) (st : VPreStks) :
    ∀ (px acc : List Bool) (i : ℕ),
      ∃ t ≤ 2 * px.length + acc.length + 2, ∃ iRem ≤ i,
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .checkBitI)) ((true, bitOk, false), .inl (0, none, none))
            { st with iStk := List.replicate i true, prevX := px, curX := acc } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .loopHead))
          ((true, px[i]?.getD false, false), .inl (0, none, none))
          { st with
            iStk := List.replicate iRem true,
            prevX := acc.reverse ++ px, curX := [] } (empMR MR)) := by
  intro px
  induction px with
  | nil =>
    intro acc i
    have hstep0 : TM2.step (verProg c p MR)
        (mkVCfg c p MR (some (.inl .checkBitI)) ((true, bitOk, false), .inl (0, none, none))
          { st with iStk := List.replicate i true, prevX := [], curX := acc } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .restPrevAfterBit)) ((true, false, false), .inl (0, none, none))
        { st with iStk := List.replicate i true, prevX := [], curX := acc } (empMR MR)) := by
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    have hrest := run_restPrevAfterBit c p MR false { st with iStk := List.replicate i true } acc []
    have s1 := vStepIter_succ c p MR (acc.length + 1) _ _ hstep0; rw [hrest] at s1
    exact ⟨acc.length + 2, by simp, i, le_refl i, by simpa using s1⟩
  | cons b t ih =>
    intro acc i
    cases i with
    | zero =>
      have hstep0 : TM2.step (verProg c p MR)
          (mkVCfg c p MR (some (.inl .checkBitI)) ((true, bitOk, false), .inl (0, none, none))
            { st with iStk := [], prevX := b :: t, curX := acc } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .restPrevAfterBit)) ((true, b, false), .inl (0, none, none))
          { st with iStk := [], prevX := t, curX := b :: acc } (empMR MR)) := by
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
          VPreStks.get, VPreStks.set]
      have hrest := run_restPrevAfterBit c p MR b { st with iStk := [] } (b :: acc) t
      have s1 := vStepIter_succ c p MR ((b :: acc).length + 1) _ _ hstep0; rw [hrest] at s1
      refine ⟨(b :: acc).length + 2, by simp only [List.length_cons]; omega, 0, le_refl 0, ?_⟩
      simpa only [List.getElem?_cons_zero, Option.getD_some, List.replicate_zero,
        List.reverse_cons, List.append_assoc, List.singleton_append] using s1
    | succ i =>
      have hstep0 : TM2.step (verProg c p MR)
          (mkVCfg c p MR (some (.inl .checkBitI)) ((true, bitOk, false), .inl (0, none, none))
            { st with iStk := List.replicate (i + 1) true, prevX := b :: t, curX := acc } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl .checkBitI)) ((true, bitOk, false), .inl (0, none, none))
          { st with iStk := List.replicate i true, prevX := t, curX := b :: acc } (empMR MR)) := by
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, vS2, setS1, setS2,
          VPreStks.get, VPreStks.set, List.replicate_succ]
      obtain ⟨t', ht', iRem, hiRem, hrec⟩ := ih (b :: acc) i
      have s1 := vStepIter_succ c p MR t' _ _ hstep0; rw [hrec] at s1
      refine ⟨t' + 1, by simp only [List.length_cons] at ht' ⊢; omega, iRem, by omega, ?_⟩
      simpa only [List.getElem?_cons_succ, List.reverse_cons, List.append_assoc,
        List.singleton_append] using s1

/- Master loop lemma: `loopHead` simulates `!checkPairs` in polynomial time -/

private lemma run_loopHead (n i L : ℕ) (hni : n ≤ L ∧ i ≤ L) :
    let Pn := p.eval n
    let stepCost := 12 * L + 30 + MR.time.eval (9 * L + 1)
    ∀ (kRem rRem iCur : ℕ) (prev : Option (List Bool)) (bitOk : Bool) (w : List Bool),
      kRem ≤ L → rRem ≤ L → iCur ≤ i → w.length ≤ L →
      (∀ px, prev = some px → px.length = n) →
      (rRem > 0 → iCur = i) →
      ∃ t ≤ kRem * stepCost + 15 * L + 2 * Pn + 30,
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .loopHead))
            ((prev.isSome, bitOk, false), .inl (0, none, none))
            { inp := w, nStk := List.replicate n true, kRem := List.replicate kRem true,
              rRem := List.replicate rRem true, iStk := List.replicate iCur true,
              pStk := List.replicate Pn true, prevX := prev.getD [] } (empMR MR)) =
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun
          [!(checkPairs R n Pn i kRem rRem prev bitOk w)])) := by
  intro Pn stepCost kRem
  induction kRem with
  | zero =>
    intro rRem iCur prev bitOk w _ hrL hiCur hwL hprev _
    have hpxL : (prev.getD []).length ≤ L := by
      cases prev with
      | none => simp
      | some px => simp [hprev px rfl, hni.1]
    have hres_eq : ∀ b1 b2 : Bool, b1 = b2 →
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [b1])) =
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [b2])) :=
      fun _ _ h => congrArg (fun b : Bool =>
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [b]))) h
    cases w with
    | cons wb wt =>
      set st0 : VPreStks :=
        { inp := wb :: wt, nStk := List.replicate n true, kRem := [],
          rRem := List.replicate rRem true, iStk := List.replicate iCur true,
          pStk := List.replicate Pn true, prevX := prev.getD [] }
      have hstep0 : TM2.step (verProg c p MR)
          (mkVCfg c p MR (some (.inl .loopHead))
            ((prev.isSome, bitOk, false), .inl (0, none, none)) st0 (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
          ((false, false, false), .inl (0, none, none)) st0 (empMR MR)) := by
        simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set, st0]
      have hd := run_drainAll c p MR true st0 rfl
      have s1 := vStepIter_succ c p MR (st0.totalLen + 15) _ _ hstep0; rw [hd] at s1
      refine ⟨st0.totalLen + 16, ?_, ?_⟩
      · simp only [st0, VPreStks.totalLen, List.length_nil, List.length_replicate]; omega
      · exact s1.trans (hres_eq _ _ (by simp [checkPairs]))
    | nil =>
      set st0 : VPreStks :=
        { inp := [], nStk := List.replicate n true, kRem := [],
          rRem := List.replicate rRem true, iStk := List.replicate iCur true,
          pStk := List.replicate Pn true, prevX := prev.getD [] }
      cases bitOk with
      | true =>
        have hstep0 : TM2.step (verProg c p MR)
            (mkVCfg c p MR (some (.inl .loopHead))
              ((prev.isSome, true, false), .inl (0, none, none)) st0 (empMR MR)) =
          some (mkVCfg c p MR (some (.inl (.drainAll false 0)))
            ((false, false, false), .inl (0, none, none)) st0 (empMR MR)) := by
          simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set, st0]
        have hd := run_drainAll c p MR false st0 rfl
        have s1 := vStepIter_succ c p MR (st0.totalLen + 15) _ _ hstep0; rw [hd] at s1
        refine ⟨st0.totalLen + 16, ?_, ?_⟩
        · simp only [st0, VPreStks.totalLen, List.length_nil, List.length_replicate]; omega
        · exact s1.trans (hres_eq _ _ (by simp [checkPairs]))
      | false =>
        have hstep0 : TM2.step (verProg c p MR)
            (mkVCfg c p MR (some (.inl .loopHead))
              ((prev.isSome, false, false), .inl (0, none, none)) st0 (empMR MR)) =
          some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
            ((false, false, false), .inl (0, none, none)) st0 (empMR MR)) := by
          simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set, st0]
        have hd := run_drainAll c p MR true st0 rfl
        have s1 := vStepIter_succ c p MR (st0.totalLen + 15) _ _ hstep0; rw [hd] at s1
        refine ⟨st0.totalLen + 16, ?_, ?_⟩
        · simp only [st0, VPreStks.totalLen, List.length_nil, List.length_replicate]; omega
        · exact s1.trans (hres_eq _ _ (by simp [checkPairs]))
  | succ kRem ih =>
    intro rRem iCur prev bitOk w hkL hrL hiCur hwL hprev hiEq
    have hpxL : (prev.getD []).length ≤ L := by
      cases prev with
      | none => simp
      | some px => simp [hprev px rfl, hni.1]
    set stBase : VPreStks :=
      { inp := w, nStk := List.replicate n true, kRem := List.replicate kRem true,
        rRem := List.replicate rRem true, iStk := List.replicate iCur true,
        pStk := List.replicate Pn true, prevX := prev.getD [] }
    have hstep0 : TM2.step (verProg c p MR)
        (mkVCfg c p MR (some (.inl .loopHead))
          ((prev.isSome, bitOk, false), .inl (0, none, none))
          { stBase with kRem := List.replicate (kRem + 1) true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .parseCurX))
        ((prev.isSome, bitOk, false), .inl (0, none, none)) stBase (empMR MR)) := by
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set,
        List.replicate_succ, stBase]
    have hmul_step : (kRem + 1) * stepCost = kRem * stepCost + stepCost := by ring
    have hres_eq : ∀ b1 b2 : Bool, b1 = b2 →
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [b1])) =
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [b2])) :=
      fun _ _ h => congrArg (fun b : Bool =>
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [b]))) h
    cases hu1 : undelimit w with
    | none =>
      obtain ⟨tp1, htp1, inp', curX', hsz, hp1⟩ :=
        run_parseCurX_none c p MR (prev.isSome, bitOk, false) stBase w [] hu1
      set stD : VPreStks := { stBase with inp := inp', curX := curX' }
      have hd := run_drainAll c p MR true stD rfl
      have s1 := vStepIter_succ c p MR tp1 _ _ hstep0; rw [hp1] at s1
      have s2 := vStepIter_add c p MR (tp1 + 1) (stD.totalLen + 15) _ _ s1; rw [hd] at s2
      refine ⟨tp1 + 1 + (stD.totalLen + 15), ?_, ?_⟩
      · simp only [stD, stBase, VPreStks.totalLen, List.length_nil, List.length_replicate] at hsz ⊢
        omega
      · exact s2.trans (hres_eq _ _ (by simp [checkPairs, hu1]))
    | some p1 =>
      rcases p1 with ⟨curX, w1⟩
      have hlen1 := undelimit_length_le w curX w1 hu1
      have hp1 := run_parseCurX_some c p MR (prev.isSome, bitOk, false) stBase w curX w1 [] hu1
      simp only [List.append_nil] at hp1
      have s1 := vStepIter_succ c p MR (curX.length + 1) _ _ hstep0; rw [hp1] at s1
      cases hu2 : undelimit w1 with
      | none =>
        obtain ⟨tp2, htp2, inp', curW', hsz, hp2⟩ :=
          run_parseCurW_none c p MR (prev.isSome, bitOk, false)
            { stBase with inp := w1, curX := curX.reverse } w1 [] hu2
        set stD : VPreStks := { stBase with inp := inp', curX := curX.reverse, curW := curW' }
        have hd := run_drainAll c p MR true stD rfl
        have s2 := vStepIter_add c p MR (curX.length + 2) tp2 _ _ s1; rw [hp2] at s2
        have s3 := vStepIter_add c p MR _ (stD.totalLen + 15) _ _ s2; rw [hd] at s3
        refine ⟨curX.length + 2 + tp2 + (stD.totalLen + 15), ?_, ?_⟩
        · simp only [stD, stBase, VPreStks.totalLen, List.length_nil, List.length_replicate,
            List.length_reverse] at hsz ⊢
          omega
        · exact s3.trans (hres_eq _ _ (by simp [checkPairs, hu1, hu2]))
      | some p2 =>
        rcases p2 with ⟨curW, w2⟩
        have hlen2 := undelimit_length_le w1 curW w2 hu2
        have hp2 := run_parseCurW_some c p MR (prev.isSome, bitOk, false)
          { stBase with inp := w1, curX := curX.reverse } w1 curW w2 [] hu2
        simp only [List.append_nil] at hp2
        have s2 := vStepIter_add c p MR (curX.length + 2) (curW.length + 1) _ _ s1; rw [hp2] at s2
        set st2 : VPreStks := { stBase with inp := w2, curX := curX.reverse, curW := curW.reverse }
        by_cases hxlen : curX.length = n
        · -- `curX.length = n`
          have hcx := run_checkXLen_eq c p MR (prev.isSome, bitOk, false) st2 curX.reverse [] 0
          simp only [List.length_reverse, List.replicate_zero, add_zero, List.reverse_reverse,
            List.append_nil, hxlen] at hcx
          have hrn := run_restN c p MR (prev.isSome, bitOk, false)
            { st2 with curX := [], uS := curX } n 0
          simp only [List.replicate_zero, add_zero] at hrn
          have s3 := vStepIter_add c p MR _ (n + 1) _ _ s2; rw [hcx] at s3
          have s4 := vStepIter_add c p MR _ (n + 1) _ _ s3; rw [hrn] at s4
          set st3 : VPreStks := { stBase with inp := w2, curW := curW.reverse, uS := curX }
          by_cases hwlen : curW.length ≤ Pn
          · -- `curW.length ≤ Pn`
            set dP := Pn - curW.length
            have hPeq : Pn = curW.length + dP := by omega
            have hcw := run_checkWLen_le c p MR (prev.isSome, bitOk, false) st3 curW.reverse [] dP 0
            simp only [List.length_reverse, List.replicate_zero, add_zero, List.reverse_reverse,
              List.append_nil] at hcw
            rw [← hPeq] at hcw
            have hrp := run_restP c p MR (prev.isSome, bitOk, false)
              { st3 with curW := [], uTmp := curW } curW.length dP
            rw [← hPeq] at hrp
            have hrw := run_revWForMR c p MR prev.isSome bitOk
              { st3 with curW := [] } curW []
            simp only [List.append_nil] at hrw
            have s5 := vStepIter_add c p MR _ (curW.length + 1) _ _ s4; rw [hcw] at s5
            have s6 := vStepIter_add c p MR _ (curW.length + 1) _ _ s5; rw [hrp] at s6
            have s7 := vStepIter_add c p MR _ (curW.length + 1) _ _ s6; rw [hrw] at s7
            dsimp only [st3] at s7
            -- Branch on `prev` (`cmpPrev` vs `moveUStoCurX`)
            have hlt_ok_or_fail :
                checkPrev prev curX = true ∨ checkPrev prev curX = false :=
              Bool.eq_false_or_eq_true _
            rcases hlt_ok_or_fail with hlt_true | hlt_false
            · -- Previous comparison passed! Reach `emitMRW`
              have s8 : vStepIter c p MR (curX.length + 2 + (curW.length + 1) + (n + 1) + (n + 1) +
                  (curW.length + 1) + (curW.length + 1) + (curW.length + 1) + (n + 1))
                  (mkVCfg c p MR (some (.inl .loopHead))
                    ((prev.isSome, bitOk, false), .inl (0, none, none))
                    { stBase with kRem := List.replicate (kRem + 1) true } (empMR MR)) =
                some (mkVCfg c p MR (some (.inl .emitMRW))
                  ((prev.isSome, bitOk, false), .inl (0, none, none))
                  { stBase with
                    inp := w2, prevX := [], curX := curX.reverse, curW := curW.reverse } (empMR MR)) := by
                cases prev with
                | none =>
                  dsimp only [stBase] at s7 ⊢
                  simp only [Option.isSome_none, Option.getD_none, Bool.false_eq_true, ↓reduceIte] at s7 ⊢
                  have hmv := run_moveUStoCurX c p MR bitOk
                    { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                      rRem := List.replicate rRem true, iStk := List.replicate iCur true,
                      pStk := List.replicate Pn true, prevX := [], curW := curW.reverse } curX []
                  simp only [List.append_nil, hxlen] at hmv
                  have s := vStepIter_add c p MR _ (n + 1) _ _ s7; rw [hmv] at s; exact s
                | some px =>
                  dsimp only [stBase] at s7 ⊢
                  simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, checkPrev] at s7 hlt_true ⊢
                  have hpxn : px.length = n := hprev px rfl
                  have hcmp := run_cmpPrev c p MR bitOk
                    { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                      rRem := List.replicate rRem true, iStk := List.replicate iCur true,
                      pStk := List.replicate Pn true, curW := curW.reverse } px curX [] false (by omega)
                  simp only [hpxn, hlt_true, ↓reduceIte, List.append_nil] at hcmp
                  have s := vStepIter_add c p MR _ (n + 1) _ _ s7; rw [hcmp] at s; exact s
              -- Emit `bitEncode (curX, curW)` onto `MR.tm.k₀` and run `MR.tm`
              set stMR : VPreStks :=
                { stBase with inp := w2, prevX := curX, curX := [], curW := [] }
              have hemp_upd : @Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                  (empMR MR) MR.tm.k₀ (List.map MR.inputAlphabet.invFun (bitEncode ([] : List Bool))) =
                  empMR MR := by
                funext k; dsimp only [Function.update, empMR, bitEncode_list_nil, List.map_nil]
                split_ifs with h
                · subst h; rfl
                · rfl
              have hew := run_emitMRW c p MR (prev.isSome, bitOk, false)
                { stBase with inp := w2, prevX := [], curX := curX.reverse } curW.reverse []
              simp only [List.length_reverse, List.reverse_reverse, List.append_nil, hemp_upd] at hew
              have hex := run_emitMRX c p MR (prev.isSome, bitOk, false)
                { stBase with inp := w2, curW := [] } curW curX.reverse []
              simp only [List.length_reverse, List.reverse_reverse, List.append_nil, hxlen] at hex
              have s9 := vStepIter_add c p MR _ (curW.length + 1) _ _ s8; rw [hew] at s9
              have s10 := vStepIter_add c p MR _ (n + 1) _ _ s9; rw [hex] at s10
              have hmr := MR.outputsFun (curX, curW)
              have hmrRun : vStepIter c p MR hmr.steps
                  (liftMRCfg c p MR (prev.isSome, bitOk, false) stMR
                    (initList MR.tm (List.map MR.inputAlphabet.invFun (bitEncode (curX, curW))))) =
                some (liftMRCfg c p MR (prev.isSome, bitOk, false) stMR
                  (haltList MR.tm (List.map MR.outputAlphabet.invFun (bitEncode (R (curX, curW)))))) :=
                run_MR_iter c p MR (prev.isSome, bitOk, false) stMR hmr.steps _ _ hmr.evals_in_steps
              have hmr_halt : liftMRCfg c p MR (prev.isSome, bitOk, false) stMR
                  (haltList MR.tm (List.map MR.outputAlphabet.invFun (bitEncode (R (curX, curW))))) =
                mkVCfg c p MR (some (.inl .afterMR)) ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                  (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                    (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun (R (curX, curW))]) := by
                dsimp only [liftMRCfg, haltList, mkVCfg, bitEncode_bool, List.map_cons, List.map_nil]
                congr 1; funext j; rcases j with j | j
                · rfl
                · dsimp only [mkVStk, Function.update, empMR]; split_ifs with h
                  · subst h; rfl
                  · rfl
              rw [hmr_halt] at hmrRun
              have s11 := vStepIter_add c p MR _ hmr.steps _ _ s10; rw [hmrRun] at s11
              have hmr_le : hmr.steps ≤ MR.time.eval (9 * L + 1) := by
                have h0 := hmr.steps_le_m
                have hl : ((BitstringEncoding.toEncoding : Encoding (List Bool × List Bool) Bool).encode
                    (curX, curW)).length = 6 * curX.length + 1 + 3 * curW.length :=
                  bitEncode_pair_len curX curW
                exact (le_trans h0 (le_of_eq (congrArg MR.time.eval hl))).trans
                  (eval_mono_nat MR.time (by omega))
              cases hR : R (curX, curW) with
              | false =>
                have s11' := s11.trans (congrArg (fun b : Bool =>
                  some (mkVCfg c p MR (some (.inl .afterMR)) ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                    (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                      (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b]))) hR)
                have hafter : TM2.step (verProg c p MR)
                    (mkVCfg c p MR (some (.inl .afterMR))
                      ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                      (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                        (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun false])) =
                  some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
                    ((false, false, false), .inl (0, none, none)) stMR (empMR MR)) := by
                  simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inr,
                    Function.update_self, List.head?_cons, Option.map_some, update_mkVStk_inr,
                    List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv false, cond_false]
                  congr 2; funext j; rcases j with j | j
                  · cases j <;> rfl
                  · dsimp only [mkVStk]
                    by_cases h : j = MR.tm.k₁
                    · subst h; simp [Function.update, empMR]
                    · simp [Function.update, h, empMR]
                have hd := run_drainAll c p MR true stMR rfl
                have s12 := vStepIter_add c p MR _ (stMR.totalLen + 16) _ _ s11'
                rw [show stMR.totalLen + 16 = (stMR.totalLen + 15) + 1 from rfl,
                  vStepIter_succ c p MR (stMR.totalLen + 15) _ _ hafter, hd] at s12
                refine ⟨_, ?_, s12.trans (hres_eq _ _ (by simp [checkPairs, hu1, hu2, hR]))⟩
                simp only [stMR, stBase, VPreStks.totalLen, List.length_nil, List.length_replicate]
                omega
              | true =>
                have s11' := s11.trans (congrArg (fun b : Bool =>
                  some (mkVCfg c p MR (some (.inl .afterMR)) ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                    (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                      (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun b]))) hR)
                have hcond_t : (curX.length == n && decide (curW.length ≤ Pn) &&
                    checkPrev prev curX && R (curX, curW)) = true := by
                  rw [hlt_true]; simp [hxlen, hwlen, hR]
                -- Dispatch on `rRem`: `0`, `1`, or `r' + 2`
                cases hr_eq : rRem with
                | zero =>
                  have hafter : TM2.step (verProg c p MR)
                      (mkVCfg c p MR (some (.inl .afterMR))
                        ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                        (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                          (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun true])) =
                    some (mkVCfg c p MR (some (.inl .loopHead))
                      ((true, bitOk, false), .inl (0, none, none))
                      { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                        rRem := [], iStk := List.replicate iCur true,
                        pStk := List.replicate Pn true, prevX := curX } (empMR MR)) := by
                    simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inr,
                      Function.update_self, List.head?_cons, Option.map_some, update_mkVStk_inr,
                      List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv true, cond_true,
                      mkVStk_inl, VPreStks.get, stMR, stBase, hr_eq, List.replicate_zero,
                      List.head?_nil, Option.isSome_none, cond_false, update_mkVStk_inl,
                      VPreStks.set, List.tail_nil]
                    congr 2; funext j; rcases j with j | j
                    · cases j <;> rfl
                    · dsimp only [mkVStk]
                      by_cases h : j = MR.tm.k₁
                      · subst h; simp [Function.update, empMR]
                      · simp [Function.update, h, empMR]
                  obtain ⟨trec, htrec, hrecRun⟩ := ih 0 iCur (some curX) bitOk w2
                    (by omega) (Nat.zero_le L) hiCur (by omega)
                    (fun px hpx => by injection hpx with hpx; subst hpx; exact hxlen)
                    (fun h => by omega)
                  simp only [Option.isSome_some, Option.getD_some, List.replicate_zero] at hrecRun
                  have s12 := vStepIter_add c p MR _ (trec + 1) _ _ s11'
                  rw [vStepIter_succ c p MR trec _ _ hafter, hrecRun] at s12
                  dsimp only [stBase] at s12; rw [hr_eq] at s12
                  refine ⟨_, ?_, s12.trans (hres_eq _ _ ?_)⟩
                  · omega
                  · simp only [checkPairs, hu1, hu2, hcond_t, ↓reduceIte, Nat.zero_sub,
                      show ((0 : ℕ) == 1) = false from rfl, Bool.false_eq_true]
                | succ r1 =>
                  cases r1 with
                  | zero =>
                    have hiCur_eq : iCur = i := hiEq (by omega)
                    have hafter : TM2.step (verProg c p MR)
                        (mkVCfg c p MR (some (.inl .afterMR))
                          ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                            (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun true])) =
                      some (mkVCfg c p MR (some (.inl .checkBitI))
                        ((true, bitOk, false), .inl (0, none, none))
                        { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                          rRem := [], iStk := List.replicate iCur true,
                          pStk := List.replicate Pn true, prevX := curX } (empMR MR)) := by
                      simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inr,
                        Function.update_self, List.head?_cons, Option.map_some, update_mkVStk_inr,
                        List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv true, cond_true,
                        mkVStk_inl, VPreStks.get, stMR, stBase, hr_eq, List.replicate_succ,
                        List.replicate_zero, List.head?_nil, List.head?_cons, Option.isSome_some,
                        Option.isSome_none, cond_false, update_mkVStk_inl, VPreStks.set,
                        List.tail_cons]
                      congr 2; funext j; rcases j with j | j
                      · cases j <;> rfl
                      · dsimp only [mkVStk]
                        by_cases h : j = MR.tm.k₁
                        · subst h; simp [Function.update, empMR]
                        · simp [Function.update, h, empMR]
                    obtain ⟨tbit, htbit, iRem, hiRem, hbitRun⟩ :=
                      run_checkBitI c p MR bitOk
                        { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                          rRem := [], pStk := List.replicate Pn true } curX [] i
                    simp only [List.length_nil, add_zero, List.reverse_nil, List.nil_append] at htbit hbitRun
                    have hbitRun' : vStepIter c p MR tbit
                        (mkVCfg c p MR (some (.inl .checkBitI)) ((true, bitOk, false), .inl (0, none, none))
                          { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                            rRem := [], iStk := List.replicate iCur true,
                            pStk := List.replicate Pn true, prevX := curX } (empMR MR)) =
                      some (mkVCfg c p MR (some (.inl .loopHead))
                        ((true, curX[i]?.getD false, false), .inl (0, none, none))
                        { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                          rRem := [], iStk := List.replicate iRem true,
                          pStk := List.replicate Pn true, prevX := curX } (empMR MR)) := by
                      rw [hiCur_eq]; exact hbitRun
                    obtain ⟨trec, htrec, hrecRun⟩ := ih 0 iRem (some curX) (curX[i]?.getD false) w2
                      (by omega) (Nat.zero_le L) hiRem (by omega)
                      (fun px hpx => by injection hpx with hpx; subst hpx; exact hxlen)
                      (fun h => by omega)
                    simp only [Option.isSome_some, Option.getD_some, List.replicate_zero] at hrecRun
                    have s12 := vStepIter_add c p MR _ (tbit + 1) _ _ s11'
                    rw [vStepIter_succ c p MR tbit _ _ hafter, hbitRun'] at s12
                    have s13 := vStepIter_add c p MR _ trec _ _ s12; rw [hrecRun] at s13
                    dsimp only [stBase] at s13; rw [hr_eq] at s13
                    refine ⟨_, ?_, s13.trans (hres_eq _ _ ?_)⟩
                    · omega
                    · simp only [checkPairs, hu1, hu2, hcond_t, ↓reduceIte, Nat.sub_self,
                        beq_self_eq_true]
                  | succ r' =>
                    have hafter : TM2.step (verProg c p MR)
                        (mkVCfg c p MR (some (.inl .afterMR))
                          ((prev.isSome, bitOk, false), .inl (0, none, none)) stMR
                          (@Function.update MR.tm.K (fun k => List (MR.tm.Γ k)) MR.tm.kDecidableEq
                            (empMR MR) MR.tm.k₁ [MR.outputAlphabet.invFun true])) =
                      some (mkVCfg c p MR (some (.inl .loopHead))
                        ((true, bitOk, false), .inl (0, none, none))
                        { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                          rRem := List.replicate (r' + 1) true, iStk := List.replicate iCur true,
                          pStk := List.replicate Pn true, prevX := curX } (empMR MR)) := by
                      simp only [TM2.step, verProg, TM2.stepAux, vS1, setS1, mkVStk_inr,
                        Function.update_self, List.head?_cons, Option.map_some, update_mkVStk_inr,
                        List.tail_cons, Option.getD_some, MR.outputAlphabet.right_inv true, cond_true,
                        mkVStk_inl, VPreStks.get, stMR, stBase, hr_eq, List.replicate_succ,
                        Option.isSome_some, update_mkVStk_inl, VPreStks.set]
                      congr 2; funext j; rcases j with j | j
                      · cases j <;> rfl
                      · dsimp only [mkVStk]
                        by_cases h : j = MR.tm.k₁
                        · subst h; simp [Function.update, empMR]
                        · simp [Function.update, h, empMR]
                    obtain ⟨trec, htrec, hrecRun⟩ := ih (r' + 1) iCur (some curX) bitOk w2
                      (by omega) (by omega) hiCur (by omega)
                      (fun px hpx => by injection hpx with hpx; subst hpx; exact hxlen)
                      (fun _ => hiEq (by omega))
                    simp only [Option.isSome_some, Option.getD_some] at hrecRun
                    have s12 := vStepIter_add c p MR _ (trec + 1) _ _ s11'
                    rw [vStepIter_succ c p MR trec _ _ hafter, hrecRun] at s12
                    dsimp only [stBase] at s12; rw [hr_eq] at s12
                    refine ⟨_, ?_, s12.trans (hres_eq _ _ ?_)⟩
                    · omega
                    · have hne1 : ((r' + 1 + 1 : ℕ) == 1) = false := beq_false_of_ne (by omega)
                      simp only [checkPairs, hu1, hu2, hcond_t, ↓reduceIte, Nat.add_sub_cancel,
                        hne1, Bool.false_eq_true]
            · -- Previous comparison failed! (`prev = some px` and `ltValAux px curX false = false`)
              have hcond_f : (curX.length == n && decide (curW.length ≤ Pn) &&
                  checkPrev prev curX && R (curX, curW)) = false := by rw [hlt_false]; simp
              cases prev with
              | none => simp [checkPrev] at hlt_false
              | some px =>
                dsimp only [stBase] at s7 ⊢
                simp only [Option.isSome_some, Option.getD_some, ↓reduceIte, checkPrev] at s7 hlt_false ⊢
                have hpxn : px.length = n := hprev px rfl
                have hcmp := run_cmpPrev c p MR bitOk
                  { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                    rRem := List.replicate rRem true, iStk := List.replicate iCur true,
                    pStk := List.replicate Pn true, curW := curW.reverse } px curX [] false (by omega)
                simp only [hpxn, hlt_false, Bool.false_eq_true, ↓reduceIte, List.append_nil] at hcmp
                set stD : VPreStks :=
                  { inp := w2, nStk := List.replicate n true, kRem := List.replicate kRem true,
                    rRem := List.replicate rRem true, iStk := List.replicate iCur true,
                    pStk := List.replicate Pn true, prevX := [], curX := curX.reverse,
                    curW := curW.reverse }
                have hd := run_drainAll c p MR true stD rfl
                have s8 := vStepIter_add c p MR _ (n + 1) _ _ s7; rw [hcmp] at s8
                have s9 := vStepIter_add c p MR _ (stD.totalLen + 15) _ _ s8; rw [hd] at s9
                refine ⟨_, ?_, s9.trans (hres_eq _ _ (by simp [checkPairs, hu1, hu2, hcond_f]))⟩
                simp only [stD, VPreStks.totalLen, List.length_nil, List.length_replicate,
                  List.length_reverse]
                omega
          · -- `curW.length > Pn`
            have hcond_f : (curX.length == n && decide (curW.length ≤ Pn) &&
                checkPrev prev curX && R (curX, curW)) = false := by
              have : decide (curW.length ≤ Pn) = false := decide_eq_false hwlen
              simp [this]
            obtain ⟨tw, htw, odd', curW', tmp', hsz, hcw⟩ :=
              run_checkWLen_gt c p MR (prev.isSome, bitOk, false) st3 curW.reverse [] Pn 0 (by simp; omega)
            simp only [List.length_reverse, List.replicate_zero, List.length_nil, add_zero] at htw hsz hcw
            set stD : VPreStks :=
              { st3 with pStk := [], curW := curW', uOdd := List.replicate odd' true, uTmp := tmp' }
            have hd := run_drainAll c p MR true stD rfl
            have s5 := vStepIter_add c p MR _ tw _ _ s4; rw [hcw] at s5
            have s6 := vStepIter_add c p MR _ (stD.totalLen + 15) _ _ s5; rw [hd] at s6
            refine ⟨_, ?_, s6.trans (hres_eq _ _ (by simp [checkPairs, hu1, hu2, hcond_f]))⟩
            simp only [stD, st3, stBase, VPreStks.totalLen, List.length_nil, List.length_replicate]
            omega
        · -- `curX.length ≠ n`
          have hcond_f : (curX.length == n && decide (curW.length ≤ Pn) &&
              checkPrev prev curX && R (curX, curW)) = false := by
            have : (curX.length == n) = false := beq_false_of_ne hxlen
            simp [this]
          obtain ⟨tx, htx, n', odd', curX', us', hsz, hcx⟩ :=
            run_checkXLen_ne c p MR (prev.isSome, bitOk, false) st2 curX.reverse [] n 0 (by simp [hxlen])
          simp only [List.length_reverse, List.replicate_zero, List.length_nil, add_zero] at htx hsz hcx
          set stD : VPreStks :=
            { st2 with
              nStk := List.replicate n' true, curX := curX',
              uOdd := List.replicate odd' true, uS := us' }
          have hd := run_drainAll c p MR true stD rfl
          have s3 := vStepIter_add c p MR _ tx _ _ s2; rw [hcx] at s3
          have s4 := vStepIter_add c p MR _ (stD.totalLen + 15) _ _ s3; rw [hd] at s4
          refine ⟨_, ?_, s4.trans (hres_eq _ _ (by simp [checkPairs, hu1, hu2, hcond_f]))⟩
          simp only [stD, st2, stBase, VPreStks.totalLen, List.length_nil, List.length_replicate,
            List.length_reverse]
          omega

/- =========================================================================
   Phase 0 & 1: `decodeU`, `revU`, `parseY`, and overall polynomial time bound
   ========================================================================= -/

private lemma run_decodeU (u acc : List Bool) :
    vStepIter c p MR (u.length + 1)
      (mkVCfg c p MR (some (.inl .decodeU)) ((false, false, false), .inl (0, none, none))
        { inp := bitEncode u, uTmp := acc } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .revU)) ((false, false, false), .inl (0, none, none))
      { inp := [], uTmp := u.reverse ++ acc } (empMR MR)) := by
  induction u generalizing acc with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set,
      bitEncode_list_nil]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .decodeU))
        ((false, false, false), .inl (0, none, none))
        { inp := bitEncode t, uTmp := b :: acc } (empMR MR))]
    · rw [ih (b :: acc)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set,
        bitEncode_list_cons]

private lemma run_revU (acc ur : List Bool) :
    vStepIter c p MR (acc.length + 1)
      (mkVCfg c p MR (some (.inl .revU)) ((false, false, false), .inl (0, none, none))
        { inp := ur, uTmp := acc } (empMR MR)) =
    some (mkVCfg c p MR (some (.inl .parseY)) ((false, false, false), .inl (0, none, none))
      { inp := acc.reverse ++ ur, uTmp := [] } (empMR MR)) := by
  induction acc generalizing ur with
  | nil =>
    simp only [List.length_nil, zero_add, List.reverse_nil, List.nil_append]
    refine vStepIter_succ c p MR 0 _ _ ?_
    simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
  | cons b t ih =>
    rw [List.length_cons, show t.length + 1 + 1 = (t.length + 1) + 1 from rfl]
    rw [vStepIter_succ c p MR (t.length + 1) _ (mkVCfg c p MR (some (.inl .revU))
        ((false, false, false), .inl (0, none, none))
        { inp := b :: ur, uTmp := t } (empMR MR))]
    · rw [ih (b :: ur)]; simp [List.reverse_cons, List.append_assoc]
    · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]

private lemma run_parseY_ok :
    ∀ (u y w : List Bool) (m : ℕ),
      undelimit u = some (y, w) → y.all id = true →
      vStepIter c p MR (y.length + 1)
        (mkVCfg c p MR (some (.inl .parseY)) ((false, false, false), .inl (0, none, none))
          { inp := u, uRem := List.replicate m true } (empMR MR)) =
      some (mkVCfg c p MR (some (.inl .unpairCmp)) ((false, false, false), .inl (0, none, none))
        { inp := w, uRem := List.replicate (y.length + m) true, uOdd := [true] } (empMR MR)) := by
  intro u
  generalize hlen : u.length = L
  induction L using Nat.strong_induction_on generalizing u with
  | h L ih =>
    intro y w m hu hall
    match u with
    | [] => simp [undelimit] at hu
    | [true] => simp [undelimit] at hu
    | false :: u' =>
      simp only [undelimit, Option.some.injEq, Prod.mk.injEq] at hu
      rcases hu with ⟨rfl, rfl⟩
      simp only [List.length_nil, zero_add]
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | true :: false :: u' =>
      simp only [undelimit, Option.map_eq_some_iff] at hu
      rcases hu with ⟨⟨y', w'⟩, _, hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      simp at hall
    | true :: true :: u' =>
      simp only [undelimit, Option.map_eq_some_iff] at hu
      rcases hu with ⟨⟨y', w'⟩, hu', hpair⟩
      simp only [Prod.mk.injEq] at hpair
      rcases hpair with ⟨rfl, rfl⟩
      have hall' : y'.all id = true := by simpa using hall
      have hrec := ih u'.length (by simp at hlen; omega) u' rfl y' w' (m + 1) hu' hall'
      rw [List.length_cons, show y'.length + 1 + 1 = (y'.length + 1) + 1 from rfl]
      rw [vStepIter_succ c p MR (y'.length + 1) _ (mkVCfg c p MR (some (.inl .parseY))
          ((false, false, false), .inl (0, none, none))
          { inp := u', uRem := List.replicate (m + 1) true } (empMR MR))]
      · rw [hrec]; congr 2; congr 1; congr 1; omega
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma run_parseY_fail :
    ∀ (u : List Bool) (m : ℕ),
      (match undelimit u with | none => true | some (y, _) => !(y.all id)) = true →
      ∃ t ≤ u.length + 1, ∃ inp' m',
        inp'.length + m' ≤ u.length + m ∧
        vStepIter c p MR t
          (mkVCfg c p MR (some (.inl .parseY)) ((false, false, false), .inl (0, none, none))
            { inp := u, uRem := List.replicate m true } (empMR MR)) =
        some (mkVCfg c p MR (some (.inl (.drainAll true 0)))
          ((false, false, false), .inl (0, none, none))
          { inp := inp', uRem := List.replicate m' true } (empMR MR)) := by
  intro u
  generalize hlen : u.length = L
  induction L using Nat.strong_induction_on generalizing u with
  | h L ih =>
    intro m hfail
    match u with
    | [] =>
      refine ⟨1, by simp, [], m, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | [true] =>
      refine ⟨1, by simp, [], m, by simp, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | false :: _ =>
      simp [undelimit] at hfail
    | true :: false :: u' =>
      refine ⟨1, by omega, u', m, by simp at hlen; omega, ?_⟩
      refine vStepIter_succ c p MR 0 _ _ ?_
      simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get, VPreStks.set]
    | true :: true :: u' =>
      have hfail' : (match undelimit u' with | none => true | some (y, _) => !(y.all id)) = true := by
        cases hu' : undelimit u' with
        | none => rfl
        | some pr =>
          simp only [undelimit, hu', Option.map_some] at hfail
          simpa using hfail
      obtain ⟨t', ht', inp', m', hsz, hrec⟩ := ih u'.length (by simp at hlen; omega) u' rfl (m + 1) hfail'
      refine ⟨t' + 1, by simp at hlen; omega, inp', m', by simp at hlen; omega, ?_⟩
      rw [vStepIter_succ c p MR t' _ (mkVCfg c p MR (some (.inl .parseY))
          ((false, false, false), .inl (0, none, none))
          { inp := u', uRem := List.replicate (m + 1) true } (empMR MR))]
      · exact hrec
      · simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1,
          VPreStks.get, VPreStks.set, List.replicate_succ]

private lemma ver_initList (u : List Bool) :
    initList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode u)) =
    mkVCfg c p MR (some (.inl .decodeU)) ((false, false, false), .inl (0, none, none))
      { inp := bitEncode u } (empMR MR) := by
  dsimp only [initList, verTM, mkVCfg]
  congr 1; funext k; rcases k with k | k
  · cases k <;> simp [mkVStk, VPreStks.get]
  · simp [mkVStk, empMR]

private noncomputable def verTimePoly : Polynomial ℕ :=
  let d := p.natDegree
  let P1 := p.comp (Polynomial.X + 1)
  let Bpoly := Polynomial.X ^ c + Polynomial.C c
  let iterCost := Polynomial.C 12 * Polynomial.X + Polynomial.C 30 +
    MR.time.comp (Polynomial.C 9 * Polynomial.X + 1)
  Polynomial.C 70 * Polynomial.X +
  Polynomial.C c * ((Polynomial.X + 1) ^ c * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) + Polynomial.C 2) +
  Polynomial.C 3 * Bpoly +
  Polynomial.C (d + 1) * (P1 * (Polynomial.C 2 * Polynomial.X + Polynomial.C 4) + Polynomial.C 3) +
  Polynomial.C 3 * P1 +
  Polynomial.X * iterCost +
  Polynomial.C 120

private lemma ver_exists_steps (u : List Bool) :
    ∃ t : ℕ,
      (fun o => Option.bind o (verTM c p MR).step)^[t]
        (some (initList (verTM c p MR) (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u)))) =
      (Option.map (haltList (verTM c p MR)))
        (some (List.map (Equiv.refl Bool).invFun
          ((BitstringEncoding.toEncoding : Encoding Bool Bool).encode (!(verifySpec c p R u))))) ∧
      t ≤ (verTimePoly c p MR).eval
        ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u).length := by
  set L := u.length
  set P1 := p.eval (L + 1)
  set BL := L ^ c + c
  set iterCost := 12 * L + 30 + MR.time.eval (9 * L + 1)
  have heval : (verTimePoly c p MR).eval L =
      70 * L + c * ((L + 1) ^ c * (2 * L + 4) + 2) + 3 * BL +
      (p.natDegree + 1) * (P1 * (2 * L + 4) + 3) + 3 * P1 + L * iterCost + 120 := by
    simp only [verTimePoly, Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_one, Polynomial.eval_comp]
    rfl
  have hmono : (verTimePoly c p MR).eval L ≤
      (verTimePoly c p MR).eval ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u).length := by
    have hl : ((BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode u).length = 3 * L :=
      bitEncode_list_len u
    rw [hl]
    exact eval_mono_nat (verTimePoly c p MR) (by omega)
  -- Phase 0: decodeU + revU
  have hdec := run_decodeU c p MR u []
  simp only [List.append_nil] at hdec
  have hrev := run_revU c p MR u.reverse []
  simp only [List.length_reverse, List.reverse_reverse, List.append_nil] at hrev
  have s0 := vStepIter_add c p MR (L + 1) (L + 1) _ _ hdec; rw [hrev] at s0
  -- Phase 1: parseY
  cases hparse : undelimit u with
  | none =>
    obtain ⟨tp, htp, inp', m', hsz, hpf⟩ := run_parseY_fail c p MR u 0 (by simp [hparse])
    simp only [List.replicate_zero, add_zero] at hsz hpf
    set stD : VPreStks := { inp := inp', uRem := List.replicate m' true }
    have hd := run_drainAll c p MR true stD rfl
    have s1 := vStepIter_add c p MR _ tp _ _ s0; rw [hpf] at s1
    have s2 := vStepIter_add c p MR _ (stD.totalLen + 15) _ _ s1; rw [hd] at s2
    refine ⟨L + 1 + (L + 1) + tp + (stD.totalLen + 15), ?_, ?_⟩
    · simp only [Option.map_some, verifySpec, hparse, Bool.not_false]
      change vStepIter c p MR _ (initList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
        some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode true)))
      rw [ver_initList, bitEncode_bool]; exact s2
    · have htot : stD.totalLen ≤ L := by
        simp only [stD, VPreStks.totalLen, List.length_nil, List.length_replicate]; omega
      omega
  | some pr =>
    rcases pr with ⟨y, w⟩
    have hlen_yw := undelimit_length_le u y w hparse
    cases hyall : y.all id with
    | false =>
      obtain ⟨tp, htp, inp', m', hsz, hpf⟩ := run_parseY_fail c p MR u 0 (by simp [hparse, hyall])
      simp only [List.replicate_zero, add_zero] at hsz hpf
      set stD : VPreStks := { inp := inp', uRem := List.replicate m' true }
      have hd := run_drainAll c p MR true stD rfl
      have s1 := vStepIter_add c p MR _ tp _ _ s0; rw [hpf] at s1
      have s2 := vStepIter_add c p MR _ (stD.totalLen + 15) _ _ s1; rw [hd] at s2
      refine ⟨L + 1 + (L + 1) + tp + (stD.totalLen + 15), ?_, ?_⟩
      · simp only [Option.map_some, verifySpec, hparse, hyall, Bool.false_eq_true, ↓reduceIte,
          Bool.not_false]
        change vStepIter c p MR _ (initList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
          some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode true)))
        rw [ver_initList, bitEncode_bool]; exact s2
      · have htot : stD.totalLen ≤ L := by
          simp only [stD, VPreStks.totalLen, List.length_nil, List.length_replicate]; omega
        omega
    | true =>
      set m := y.length
      set p1 := Nat.unpair m
      set nk := Nat.unpair p1.1
      set ri := Nat.unpair p1.2
      set n := nk.1
      set k := nk.2
      set r := ri.1
      set i := ri.2
      have hmL : m ≤ L := by omega
      have hp1_le : p1.1 ≤ m ∧ p1.2 ≤ m := by
        have heq : Nat.pair p1.1 p1.2 = m := Nat.pair_unpair m
        exact ⟨heq ▸ Nat.left_le_pair p1.1 p1.2, heq ▸ Nat.right_le_pair p1.1 p1.2⟩
      have hnk_le : n ≤ L ∧ k ≤ L := by
        have heq : Nat.pair n k = p1.1 := Nat.pair_unpair p1.1
        exact ⟨((heq ▸ Nat.left_le_pair n k).trans hp1_le.1).trans hmL,
          ((heq ▸ Nat.right_le_pair n k).trans hp1_le.1).trans hmL⟩
      have hri_le : r ≤ L ∧ i ≤ L := by
        have heq : Nat.pair r i = p1.2 := Nat.pair_unpair p1.2
        exact ⟨((heq ▸ Nat.left_le_pair r i).trans hp1_le.2).trans hmL,
          ((heq ▸ Nat.right_le_pair r i).trans hp1_le.2).trans hmL⟩
      -- Parse `y`
      have hpy := run_parseY_ok c p MR u y w 0 hparse hyall
      simp only [List.replicate_zero, add_zero] at hpy
      have s1 := vStepIter_add c p MR _ (m + 1) _ _ s0; rw [hpy] at s1
      -- Unpair × 3
      obtain ⟨tunp, htunp, hunpRun⟩ := run_unpairAll c p MR w m
      have s2 := vStepIter_add c p MR _ tunp _ _ s1; rw [hunpRun] at s2
      -- Compute `B = n^c + c`
      set stPow : VPreStks :=
        { inp := w, nStk := List.replicate n true, kRem := List.replicate k true,
          rRem := List.replicate r true, iStk := List.replicate i true }
      obtain ⟨tpow, htpow, hpowRun⟩ := run_powFrom c p MR stPow n c (le_refl c)
      simp only [Nat.sub_self, pow_zero] at hpowRun
      have hpow_le_L : c * ((n + 1) ^ c * (2 * n + 4) + 2) + 1 ≤
          c * ((L + 1) ^ c * (2 * L + 4) + 2) + 1 := by
        have h1 : (n + 1) ^ c ≤ (L + 1) ^ c := Nat.pow_le_pow_left (by omega) c
        have h2 : (n + 1) ^ c * (2 * n + 4) ≤ (L + 1) ^ c * (2 * L + 4) :=
          Nat.mul_le_mul h1 (by omega)
        have h3 : c * ((n + 1) ^ c * (2 * n + 4) + 2) ≤ c * ((L + 1) ^ c * (2 * L + 4) + 2) :=
          Nat.mul_le_mul_left c (by omega)
        omega
      have hB_le : n ^ c + c ≤ BL := by
        have : n ^ c ≤ L ^ c := Nat.pow_le_pow_left hnk_le.1 c
        omega
      have hpow_match :
          (mkVCfg c p MR (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
            ((false, false, false), .inl (0, none, none))
            { inp := w, nStk := List.replicate n true, kRem := List.replicate k true,
              rRem := List.replicate r true, iStk := List.replicate i true, uOut1 := [true] } (empMR MR)) =
          (mkVCfg c p MR (some (.inl (if h : 0 < c then .powMove ⟨0, h⟩ else .powAddC)))
            ((false, false, false), .inl (0, none, none))
            { stPow with
              nStk := List.replicate n true, uRem := [], uTmp := [],
              uOut1 := List.replicate 1 true } (empMR MR)) := rfl
      rw [hpow_match] at s2
      have s3 := vStepIter_add c p MR _ tpow _ _ s2; rw [hpowRun] at s3
      -- Branch on `k ≤ n^c + c`
      by_cases hkB : k ≤ n ^ c + c
      · obtain ⟨tcmp, htcmp, hcmpRun⟩ := run_cmpKB_le c p MR stPow k (n ^ c + c) hkB
        have s4 := vStepIter_add c p MR _ tcmp _ _ s3; rw [hcmpRun] at s4
        -- Horner evaluation of `p.eval n`
        obtain ⟨thorn, hthorn, hhornRun⟩ := run_hornerFrom c p MR stPow n p.natDegree (le_refl _)
        simp only [Nat.sub_self, hornerAcc, Nat.zero_mul, List.replicate_zero] at hhornRun
        have hhorn_le_L : (p.natDegree + 1) * (p.eval (n + 1) * (2 * n + 4) + 3) ≤
            (p.natDegree + 1) * (P1 * (2 * L + 4) + 3) := by
          have hp_le : p.eval (n + 1) ≤ P1 := eval_mono_nat p (by omega)
          have h1 : p.eval (n + 1) * (2 * n + 4) ≤ P1 * (2 * L + 4) := Nat.mul_le_mul hp_le (by omega)
          exact Nat.mul_le_mul_left _ (by omega)
        have hPn_le : p.eval n ≤ P1 := eval_mono_nat p (by omega)
        have s5 := vStepIter_add c p MR _ thorn _ _ s4; rw [hhornRun] at s5
        -- `initLoop`: 1 step setting `bitOk := (r == 0)`
        have hinit : TM2.step (verProg c p MR)
            (mkVCfg c p MR (some (.inl .initLoop)) ((false, false, false), .inl (0, none, none))
              { stPow with
                nStk := List.replicate n true, pStk := List.replicate (p.eval n) true,
                uRem := [], uTmp := [] } (empMR MR)) =
          some (mkVCfg c p MR (some (.inl .loopHead))
            ((false, r == 0, false), .inl (0, none, none))
            { inp := w, nStk := List.replicate n true, kRem := List.replicate k true,
              rRem := List.replicate r true, iStk := List.replicate i true,
              pStk := List.replicate (p.eval n) true, prevX := [] } (empMR MR)) := by
          dsimp only [stPow]
          cases r with
          | zero =>
            simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get]
          | succ r' =>
            simp [TM2.step, verProg, TM2.stepAux, mkVCfg, vS1, setS1, VPreStks.get,
              List.replicate_succ, show ((r' + 1 : ℕ) == 0) = false from rfl]
        -- Main loop
        obtain ⟨tloop, htloop, hloopRun⟩ :=
          run_loopHead c p MR n i L ⟨hnk_le.1, hri_le.2⟩ k r i none (r == 0) w
            hnk_le.2 hri_le.1 (le_refl i) (by omega) (by simp) (fun _ => rfl)
        simp only [Option.isSome_none, Option.getD_none] at hloopRun
        have htloop' : tloop ≤ k * iterCost + 15 * L + 2 * p.eval n + 30 := htloop
        have hk_iter : k * iterCost ≤ L * iterCost := Nat.mul_le_mul_right _ hnk_le.2
        have s6 := vStepIter_add c p MR _ (tloop + 1) _ _ s5
        rw [vStepIter_succ c p MR tloop _ _ hinit, hloopRun] at s6
        refine ⟨L + 1 + (L + 1) + (m + 1) + tunp + tpow + tcmp + thorn + (tloop + 1), ?_, ?_⟩
        · dsimp only [Option.map_some, verifySpec]
          rw [hparse]; dsimp only; rw [if_pos hyall]
          have hspec : (if k ≤ n ^ c + c then
              checkPairs R n (p.eval n) i k r none (r == 0) w else false) =
              checkPairs R n (p.eval n) i k r none (r == 0) w := if_pos hkB
          change vStepIter c p MR _ (initList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
            some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun
              (bitEncode (!(if k ≤ n ^ c + c then checkPairs R n (p.eval n) i k r none (r == 0) w else false)))))
          rw [ver_initList, bitEncode_bool]
          exact s6.trans (congrArg (fun b : Bool =>
            some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [!b]))) hspec.symm)
        · omega
      · -- `k > n^c + c`
        have hgt : n ^ c + c < k := by omega
        obtain ⟨tcmp, htcmp, hcmpRun⟩ := run_cmpKB_gt c p MR stPow k (n ^ c + c) hgt rfl
        have s4 := vStepIter_add c p MR _ tcmp _ _ s3; rw [hcmpRun] at s4
        have htot : stPow.totalLen ≤ 5 * L := by
          simp only [stPow, VPreStks.totalLen, List.length_nil, List.length_replicate]; omega
        refine ⟨L + 1 + (L + 1) + (m + 1) + tunp + tpow + tcmp, ?_, ?_⟩
        · dsimp only [Option.map_some, verifySpec]
          rw [hparse]; dsimp only; rw [if_pos hyall]
          have hspec : (if k ≤ n ^ c + c then
              checkPairs R n (p.eval n) i k r none (r == 0) w else false) = false := if_neg hkB
          change vStepIter c p MR _ (initList (verTM c p MR) (List.map (Equiv.refl Bool).invFun (bitEncode u))) =
            some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun
              (bitEncode (!(if k ≤ n ^ c + c then checkPairs R n (p.eval n) i k r none (r == 0) w else false)))))
          rw [ver_initList, bitEncode_bool]
          exact s4.trans (congrArg (fun b : Bool =>
            some (haltList (verTM c p MR) (List.map (Equiv.refl Bool).invFun [!b]))) hspec.symm)
        · omega

private noncomputable def verComputable :
    TM2ComputableInPolyTime
      (BitstringEncoding.toEncoding : Encoding (List Bool) Bool).encode
      (BitstringEncoding.toEncoding : Encoding Bool Bool).encode
      (fun u : List Bool => !(verifySpec c p R u)) where
  tm := verTM c p MR
  inputAlphabet := Equiv.refl Bool
  outputAlphabet := Equiv.refl Bool
  time := verTimePoly c p MR
  outputsFun u :=
    { steps := (ver_exists_steps c p MR u).choose
      evals_in_steps := (ver_exists_steps c p MR u).choose_spec.1
      steps_le_m := (ver_exists_steps c p MR u).choose_spec.2 }

end VerMachine

end OMA.PneNPR16H3R1H4R1H1

open ComplexityTheory BitstringEncoding OMA.PneNPR16H3R1H4R1H1 in
theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1_H4_R1.H1 := by
  intro c p R T hR hTspec
  obtain ⟨MR⟩ := hR
  let q : Polynomial ℕ :=
    (Polynomial.X ^ c + Polynomial.C c) *
      (Polynomial.C 2 * Polynomial.X + Polynomial.C 2 * p + Polynomial.C 2)
  let M : DecisionProblem := verifySpec c p R
  refine ⟨q, M, ?_, fun y => ?_⟩
  · -- `Mᶜ ∈ P`
    have hMc : Mᶜ = fun u : List Bool => !(verifySpec c p R u) := by
      funext u; rfl
    rw [hMc]
    exact ⟨verComputable c p MR⟩
  · rw [hTspec y]
    set m := y.length
    set p1 := Nat.unpair m
    set nk := Nat.unpair p1.1
    set ri := Nat.unpair p1.2
    have hm_n : nk.1 ≤ m := by
      have h1 : Nat.pair nk.1 nk.2 = p1.1 := Nat.pair_unpair p1.1
      have h2 : Nat.pair p1.1 p1.2 = m := Nat.pair_unpair m
      exact (h1 ▸ Nat.left_le_pair nk.1 nk.2).trans (h2 ▸ Nat.left_le_pair p1.1 p1.2)
    constructor
    · rintro ⟨hy, hkB, xs, ws, hxsl, hwsl, hxlen, hpw, hws, hbit⟩
      refine ⟨encodeWitness xs ws, ?_, ?_⟩
      · have hlen := encodeWitness_length_le xs ws nk.1 (p.eval nk.1) (by omega) hxlen
          (fun j hj => (hws j (by omega)).1)
        have hq_eval : q.eval m = (m ^ c + c) * (2 * m + 2 * p.eval m + 2) := by
          simp only [q, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_pow,
            Polynomial.eval_X, Polynomial.eval_C]
        rw [hq_eval]
        rw [hxsl] at hlen
        have h1 : nk.2 ≤ m ^ c + c := hkB.trans (Nat.add_le_add_right (Nat.pow_le_pow_left hm_n c) c)
        have h2 : 2 * nk.1 + 2 * p.eval nk.1 + 2 ≤ 2 * m + 2 * p.eval m + 2 := by
          have := OMA.R_ComplexityTheory_P_ne_NP_R16_H3_R1.eval_mono_nat p hm_n
          omega
        exact hlen.trans (Nat.mul_le_mul h1 h2)
      · have hyall : y.all id = true := by
          rw [List.all_eq_true]
          intro b hb
          exact hy b hb
        dsimp only [M, verifySpec]
        rw [undelimit_delimit]; dsimp only
        rw [if_pos hyall]
        change (if nk.2 ≤ nk.1 ^ c + c then
          checkPairs R nk.1 (p.eval nk.1) ri.2 nk.2 ri.1 none (ri.1 == 0) (encodeWitness xs ws)
          else false) = true
        rw [if_pos hkB, ← hxsl]
        refine checkPairs_complete R nk.1 (p.eval nk.1) ri.2 xs ws ri.1 none (ri.1 == 0)
          (by omega) hxlen hpw (by simp) (fun j hj => hws j (by omega)) ?_
        have hri1 : ri.1 = (Nat.unpair p1.2).1 := rfl
        by_cases hr0 : ri.1 = 0
        · left; simp [hr0]
        · rcases hbit with hr0' | ⟨hlt, hget⟩
          · exact absurd hr0' hr0
          · right; exact ⟨by omega, by omega, hget⟩
    · rintro ⟨w, _, hMw⟩
      dsimp only [M, verifySpec] at hMw
      rw [undelimit_delimit] at hMw; dsimp only at hMw
      by_cases hyall : y.all id = true
      · rw [if_pos hyall] at hMw
        change (if nk.2 ≤ nk.1 ^ c + c then
          checkPairs R nk.1 (p.eval nk.1) ri.2 nk.2 ri.1 none (ri.1 == 0) w
          else false) = true at hMw
        by_cases hkB : nk.2 ≤ nk.1 ^ c + c
        · rw [if_pos hkB] at hMw
          have hy : ∀ b ∈ y, b = true := by
            intro b hb
            have := (List.all_eq_true.1 hyall) b hb
            simpa using this
          have hrb : (ri.1 = 0 ∧ (ri.1 == 0) = true) ∨ (1 ≤ ri.1 ∧ (ri.1 == 0) = false) := by
            cases hr : ri.1 with
            | zero => left; exact ⟨rfl, rfl⟩
            | succ r' => right; exact ⟨Nat.succ_pos _, rfl⟩
          obtain ⟨xs, ws, hxsl, hwsl, hxlen, hpw, _, hws, hbit⟩ :=
            checkPairs_sound R nk.1 (p.eval nk.1) ri.2 nk.2 ri.1 none (ri.1 == 0) w
              (by simp) hrb hMw
          exact ⟨hy, hkB, xs, ws, hxsl, hwsl, hxlen, hpw, hws, hbit⟩
        · rw [if_neg hkB] at hMw; exact absurd hMw (by decide)
      · rw [if_neg hyall] at hMw; exact absurd hMw (by decide)
