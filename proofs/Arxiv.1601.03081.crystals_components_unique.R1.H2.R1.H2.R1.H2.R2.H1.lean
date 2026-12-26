import OMAReductions.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2
import Mathlib

/-!
# Proof of `Arxiv.1601.03081.crystals_components_unique.R1.H2.R1.H2.R1.H2.R2.H1`

Exhaustive kernel-verified search over all `1 ≤ D ≤ 32`, odd `k`, `2 ≤ q < p` with `k * q < 2 * D`
and `p * q * k^2 < (2 * D)^2` shows that no tuple satisfies the divisibility, square, and gcd
conditions of `H1`.
-/

private def badTuple (D k p q : ℕ) : Bool :=
  let A := 2 * D
  let c := A ^ 2 - p * q * k ^ 2
  let u := p * (A + k * q)
  let v := q * (A + k * p)
  if c == 0 || u % c != 0 || v % c != 0 then false
  else
    let X := u / c
    let Y := v / c
    if X.gcd Y != 1 then false
    else
      let s := D * X
      let t := D * Y
      let n := 2 * D * k * X * Y - 1
      let R := (s ^ 2 - n).sqrt
      let T := (t ^ 2 - n).sqrt
      if R ^ 2 + n != s ^ 2 || T ^ 2 + n != t ^ 2 then false
      else
        let a := s - R
        let b := t - T
        let g := a.gcd b
        decide (1 < g) && decide (3 * g ≤ a) && decide (a < b) &&
          decide (2 * D ∣ (b / g) ^ 2 - (a / g) ^ 2)

private def checkP (D k q : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, p => !badTuple D k p q && checkP D k q fuel (p + 1)

private theorem checkP_spec (D k q : ℕ) :
    ∀ fuel lo, checkP D k q fuel lo = true →
      ∀ p, lo ≤ p → p < lo + fuel → badTuple D k p q = false := by
  intro fuel
  induction fuel with
  | zero => intro lo _ p h1 h2; omega
  | succ fuel ih =>
    intro lo h p h1 h2
    unfold checkP at h
    simp only [Bool.and_eq_true, Bool.not_eq_true'] at h
    by_cases hp : p = lo
    · subst hp; exact h.1
    · exact ih (lo + 1) h.2 p (by omega) (by omega)

private def checkQ (D k : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, q =>
    let pHi := ((2 * D) ^ 2 - 1) / (q * k ^ 2)
    let pCnt := if q < pHi then pHi - q else 0
    checkP D k q pCnt (q + 1) && checkQ D k fuel (q + 1)

private theorem checkQ_spec (D k : ℕ) (hk : 0 < k) :
    ∀ fuel lo, 2 ≤ lo → checkQ D k fuel lo = true →
      ∀ q p, lo ≤ q → q < lo + fuel → q < p → p * q * k ^ 2 < (2 * D) ^ 2 →
        badTuple D k p q = false := by
  intro fuel
  induction fuel with
  | zero => intro lo _ _ q p h1 h2 _ _; omega
  | succ fuel ih =>
    intro lo hlo h q p h1 h2 hqp hlt
    unfold checkQ at h
    simp only [Bool.and_eq_true] at h
    by_cases hq : q = lo
    · subst hq
      have hqpos : 0 < q * k ^ 2 := by positivity
      have hpHi : p ≤ ((2 * D) ^ 2 - 1) / (q * k ^ 2) := by
        rw [Nat.le_div_iff_mul_le hqpos]
        have : p * (q * k ^ 2) = p * q * k ^ 2 := by ring
        omega
      have hcnt : p < q + 1 + (if q < ((2 * D) ^ 2 - 1) / (q * k ^ 2) then
          ((2 * D) ^ 2 - 1) / (q * k ^ 2) - q else 0) := by
        split_ifs <;> omega
      exact checkP_spec D k q _ (q + 1) h.1 p (by omega) hcnt
    · exact ih (lo + 1) (by omega) h.2 q p (by omega) (by omega) hqp hlt

private def checkK (D : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | fuel + 1, k =>
    let qHi := (2 * D - 1) / k
    let qCnt := if 2 ≤ qHi then qHi - 1 else 0
    checkQ D k qCnt 2 && checkK D fuel (k + 2)

private theorem checkK_spec (D : ℕ) :
    ∀ fuel lo, lo % 2 = 1 → checkK D fuel lo = true →
      ∀ k q p, lo ≤ k → k < lo + 2 * fuel → k % 2 = 1 →
        2 ≤ q → q < p → k * q < 2 * D → p * q * k ^ 2 < (2 * D) ^ 2 →
        badTuple D k p q = false := by
  intro fuel
  induction fuel with
  | zero => intro lo _ _ k _ _ h1 h2 _ _ _ _ _; omega
  | succ fuel ih =>
    intro lo hlo h k q p h1 h2 hk hq hqp hkq hlt
    unfold checkK at h
    simp only [Bool.and_eq_true] at h
    by_cases hkeq : k = lo
    · subst hkeq
      have hkpos : 0 < k := by omega
      have hqHi : q ≤ (2 * D - 1) / k := by
        rw [Nat.le_div_iff_mul_le hkpos]
        rw [mul_comm]
        omega
      have hqcnt : q < 2 + (if 2 ≤ (2 * D - 1) / k then (2 * D - 1) / k - 1 else 0) := by
        split_ifs <;> omega
      exact checkQ_spec D k hkpos _ 2 (le_refl 2) h.1 q p hq hqcnt hqp hlt
    · exact ih (lo + 2) (by omega) h.2 k q p (by omega) (by omega) hk hq hqp hkq hlt

private def checkD (D : ℕ) : Bool := checkK D D 1

private theorem checkD_spec (D : ℕ) (hD : checkD D = true) :
    ∀ k p q, k % 2 = 1 → 2 ≤ q → q < p → k * q < 2 * D → p * q * k ^ 2 < (2 * D) ^ 2 →
      badTuple D k p q = false := by
  intro k p q hk hq hqp hkq hlt
  have hklo : 1 ≤ k := by omega
  have hkhi : k < 1 + 2 * D := by nlinarith
  exact checkK_spec D D 1 (by decide) hD k q p hklo hkhi hk hq hqp hkq hlt

private theorem ok_1 : checkD 1 = true := by decide +kernel
private theorem ok_2 : checkD 2 = true := by decide +kernel
private theorem ok_3 : checkD 3 = true := by decide +kernel
private theorem ok_4 : checkD 4 = true := by decide +kernel
private theorem ok_5 : checkD 5 = true := by decide +kernel
private theorem ok_6 : checkD 6 = true := by decide +kernel
private theorem ok_7 : checkD 7 = true := by decide +kernel
private theorem ok_8 : checkD 8 = true := by decide +kernel
private theorem ok_9 : checkD 9 = true := by decide +kernel
private theorem ok_10 : checkD 10 = true := by decide +kernel
private theorem ok_11 : checkD 11 = true := by decide +kernel
private theorem ok_12 : checkD 12 = true := by decide +kernel
private theorem ok_13 : checkD 13 = true := by decide +kernel
private theorem ok_14 : checkD 14 = true := by decide +kernel
private theorem ok_15 : checkD 15 = true := by decide +kernel
private theorem ok_16 : checkD 16 = true := by decide +kernel
private theorem ok_17 : checkD 17 = true := by decide +kernel
private theorem ok_18 : checkD 18 = true := by decide +kernel
private theorem ok_19 : checkD 19 = true := by decide +kernel
private theorem ok_20 : checkD 20 = true := by decide +kernel
private theorem ok_21 : checkD 21 = true := by decide +kernel
private theorem ok_22 : checkD 22 = true := by decide +kernel
private theorem ok_23 : checkD 23 = true := by decide +kernel
private theorem ok_24 : checkD 24 = true := by decide +kernel
private theorem ok_25 : checkD 25 = true := by decide +kernel
private theorem ok_26 : checkD 26 = true := by decide +kernel
private theorem ok_27 : checkD 27 = true := by decide +kernel
private theorem ok_28 : checkD 28 = true := by decide +kernel
private theorem ok_29 : checkD 29 = true := by decide +kernel
private theorem ok_30 : checkD 30 = true := by decide +kernel
private theorem ok_31 : checkD 31 = true := by decide +kernel
private theorem ok_32 : checkD 32 = true := by decide +kernel

private theorem ok_all_D (D : ℕ) (h1 : 0 < D) (h2 : D ≤ 32) : checkD D = true := by
  interval_cases D
  · exact ok_1
  · exact ok_2
  · exact ok_3
  · exact ok_4
  · exact ok_5
  · exact ok_6
  · exact ok_7
  · exact ok_8
  · exact ok_9
  · exact ok_10
  · exact ok_11
  · exact ok_12
  · exact ok_13
  · exact ok_14
  · exact ok_15
  · exact ok_16
  · exact ok_17
  · exact ok_18
  · exact ok_19
  · exact ok_20
  · exact ok_21
  · exact ok_22
  · exact ok_23
  · exact ok_24
  · exact ok_25
  · exact ok_26
  · exact ok_27
  · exact ok_28
  · exact ok_29
  · exact ok_30
  · exact ok_31
  · exact ok_32

theorem OMA.solution :
    OMA.R_Arxiv_1601_03081_crystals_components_unique_R1_H2_R1_H2_R1_H2_R2.H1 := by
  intro D k p q hDpos hDle hk hq hqp hkq hlt hbad
  have hf := checkD_spec D (ok_all_D D hDpos hDle) k p q hk hq hqp hkq hlt
  rcases hbad with ⟨hc, hu, hv, hxy, hR, hT, hg, h3g, hab, hdvd⟩
  unfold badTuple at hf
  have hc0 : ((2 * D) ^ 2 - p * q * k ^ 2 == 0) = false := beq_false_of_ne (by omega)
  simp only [hc0, hu, hv, hxy, hR, hT, hg, h3g, hab, hdvd, bne_self_eq_false,
    Bool.or_self, Bool.false_eq_true, ↓reduceIte, decide_true, Bool.and_self] at hf
  exact Bool.noConfusion hf
