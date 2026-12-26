import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Sieve count of the removed integers: one prime interval at a time, then a union bound.

* H1 (upper-bound sieve, one interval): for 2 <= P <= Q <= exp (sqrt (log X)), the number
  of n in [ceil X, floor (2X)] with no prime factor in [P, Q] is at most C X log P / log Q.
  This is the Brun or Selberg upper-bound sieve: the main term is X prod (1 - 1/p), which
  Mertens bounds by log P / log Q, and the remainder is small because Q <= X^(o(1)).
* H2 (elementary): sum over 1 <= j <= J of 1 / j^2 is at most 2.

For the j-th interval, log P_j / log Q_j = 480 log log h / (j^2 log h), and only
j <= sqrt (log X) can satisfy Q_j <= exp (sqrt (log X)). An interval with P_j > Q_j
removes every n, but then log P_j / log Q_j > 1 and the trivial count X + 1 <= 2X is enough.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical

noncomputable section

/-- Upper-bound sieve for one prime interval. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X P Q : ℝ, X₀ ≤ X → 2 ≤ P → P ≤ Q →
    Q ≤ Real.exp (Real.sqrt (Real.log X)) →
    ((((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ =>
      ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ p ∧ (p : ℝ) ≤ Q)).card : ℕ) : ℝ) ≤
      C * X * (Real.log P / Real.log Q)

/-- Partial sums of 1 / j^2. -/
def H2 : Prop :=
  ∀ J : ℕ, ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 2

set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C, hC, X₀, hsv⟩ hzeta
  refine ⟨960 * (C + 2), by positivity, max X₀ 3, ?_⟩
  intro X h hX hh hhX
  have hX0' : X₀ ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hL1 : 2 ≤ Real.log h := by
    rw [← Real.log_exp 2]
    apply Real.log_le_log (Real.exp_pos 2)
    have h1 := Real.exp_one_lt_d9
    have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
    nlinarith [Real.exp_pos 1]
  have hL2 : 1 / 2 ≤ Real.log (Real.log h) := by
    have h1 : Real.log 2 ≤ Real.log (Real.log h) := Real.log_le_log (by norm_num) hL1
    have h2 := Real.log_two_gt_d9
    linarith
  have hL1pos : 0 < Real.log h := by linarith
  let Pj : ℕ → ℝ := fun j => (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) * Real.log (Real.log h ^ (480 : ℕ))))
  let Qj : ℕ → ℝ := fun j => (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j))
  let S : ℕ → Finset ℕ := fun j => if Qj j ≤ Real.exp (Real.sqrt (Real.log X)) then
    (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ =>
      ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j) else ∅
  set J := ⌊Real.sqrt (Real.log X)⌋₊ + 1 with hJ
  -- logarithms of the interval ends
  have hlogQ : ∀ j : ℕ, 1 ≤ j → 0 < Real.log (Qj j) := by
    intro j hj
    by_cases hj1 : j = 1
    · simp only [Qj, hj1, if_true]; exact hL1pos
    · simp only [Qj, hj1, if_false, Real.log_exp]
      have : (0 : ℝ) < (j : ℝ) := by exact_mod_cast hj
      positivity
  have hratio : ∀ j : ℕ, 1 ≤ j → Real.log (Pj j) / Real.log (Qj j) =
      480 * (Real.log (Real.log h) / Real.log h) * (1 / (j : ℝ) ^ 2) := by
    intro j hj
    by_cases hj1 : j = 1
    · simp only [Pj, Qj, hj1, if_true, Real.log_pow]
      push_cast
      field_simp
    · simp only [Pj, Qj, hj1, if_false, Real.log_exp, Real.log_pow]
      have hj0 : (j : ℝ) ≠ 0 := by exact_mod_cast (show j ≠ 0 by omega)
      have hpow : Real.log h ^ j = Real.log h ^ (j - 1) * Real.log h := by
        rw [← pow_succ]; congr 1; omega
      have hpj : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := pow_add _ _ _
      rw [hpow, hpj]
      have hl0 : Real.log h ≠ 0 := hL1pos.ne'
      have hlp : Real.log h ^ (j - 1) ≠ 0 := pow_ne_zero _ hl0
      have hjp : (j : ℝ) ^ (4 * j) ≠ 0 := pow_ne_zero _ hj0
      push_cast
      field_simp
  have hP2 : ∀ j : ℕ, 1 ≤ j → 2 ≤ Pj j := by
    intro j hj
    by_cases hj1 : j = 1
    · simp only [Pj, hj1, if_true]
      exact hL1.trans (le_self_pow₀ (by linarith) (by norm_num))
    · simp only [Pj, hj1, if_false]
      have h1 : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ (by exact_mod_cast hj)
      have h2 : (1 : ℝ) ≤ Real.log h ^ (j - 1) := one_le_pow₀ (by linarith)
      have h3 : 1 ≤ Real.log (Real.log h ^ (480 : ℕ)) := by
        rw [Real.log_pow]; push_cast; linarith
      have h4 : 1 ≤ (j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) * Real.log (Real.log h ^ (480 : ℕ)) := by
        have h5 : 1 ≤ (j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) := one_le_mul_of_one_le_of_one_le h1 h2
        exact one_le_mul_of_one_le_of_one_le h5 h3
      have h6 := Real.add_one_le_exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) * Real.log (Real.log h ^ (480 : ℕ)))
      linarith
  have hQpos : ∀ j : ℕ, 1 ≤ j → 0 < Qj j := by
    intro j hj
    by_cases hj1 : j = 1
    · simp only [Qj, hj1, if_true]; linarith
    · simp only [Qj, hj1, if_false]; exact Real.exp_pos _
  -- trivial count
  have htriv : ∀ T : Finset ℕ, T ⊆ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊ → (T.card : ℝ) ≤ 2 * X := by
    intro T hT
    have h1 := Finset.card_le_card hT
    rw [Nat.card_Icc] at h1
    have hb : (⌊2 * X⌋₊ : ℝ) ≤ 2 * X := Nat.floor_le (by linarith)
    have ha : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
    have h2 : (T.card : ℝ) ≤ ((⌊2 * X⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) := by exact_mod_cast h1
    rcases le_or_gt ⌈X⌉₊ (⌊2 * X⌋₊ + 1) with hab | hab
    · rw [Nat.cast_sub hab] at h2; push_cast at h2; linarith
    · have h0 : ((⌊2 * X⌋₊ + 1 - ⌈X⌉₊ : ℕ) : ℝ) = 0 := by
        rw [Nat.sub_eq_zero_of_le hab.le]; simp
      linarith
  -- per-interval bound
  have hper : ∀ j ∈ Finset.Icc 1 J, ((S j).card : ℝ) ≤
      (C + 2) * X * (480 * (Real.log (Real.log h) / Real.log h)) * (1 / (j : ℝ) ^ 2) := by
    intro j hjJ
    have hj : 1 ≤ j := (Finset.mem_Icc.mp hjJ).1
    have hr := hratio j hj
    have hr0 : 0 ≤ 480 * (Real.log (Real.log h) / Real.log h) * (1 / (j : ℝ) ^ 2) := by
      have : 0 < Real.log (Real.log h) := by linarith
      positivity
    have hgoal : (C + 2) * X * (480 * (Real.log (Real.log h) / Real.log h)) * (1 / (j : ℝ) ^ 2) =
        (C + 2) * X * (Real.log (Pj j) / Real.log (Qj j)) := by rw [hr]; ring
    rw [hgoal]
    by_cases hQE : Qj j ≤ Real.exp (Real.sqrt (Real.log X))
    · have hSj : S j = (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ =>
          ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j) := if_pos hQE
      rw [hSj]
      have hrat0 : 0 ≤ Real.log (Pj j) / Real.log (Qj j) := by rw [hr]; exact hr0
      by_cases hPQ : Pj j ≤ Qj j
      · have h1 := hsv X (Pj j) (Qj j) hX0' (hP2 j hj) hPQ hQE
        have h2 : C * X * (Real.log (Pj j) / Real.log (Qj j)) ≤
            (C + 2) * X * (Real.log (Pj j) / Real.log (Qj j)) := by
          have : 0 ≤ X * (Real.log (Pj j) / Real.log (Qj j)) := by positivity
          nlinarith
        exact h1.trans h2
      · push Not at hPQ
        have hlt : Real.log (Qj j) < Real.log (Pj j) := Real.log_lt_log (hQpos j hj) hPQ
        have hgt : 1 ≤ Real.log (Pj j) / Real.log (Qj j) := by
          rw [le_div_iff₀ (hlogQ j hj)]; linarith
        have h1 := htriv ((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ =>
          ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j)) (Finset.filter_subset _ _)
        have h2 : 2 * X ≤ (C + 2) * X * (Real.log (Pj j) / Real.log (Qj j)) := by
          have h3 : 2 * X ≤ (C + 2) * X := by nlinarith
          have h4 : 0 ≤ (C + 2) * X := by positivity
          nlinarith
        exact h1.trans h2
    · have hSj : S j = ∅ := if_neg hQE
      rw [hSj, Finset.card_empty, Nat.cast_zero]
      have : 0 ≤ Real.log (Pj j) / Real.log (Qj j) := by rw [hr]; exact hr0
      positivity
  -- covering
  have hcover : (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => ¬ (∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) * Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))) ⊆ (Finset.Icc 1 J).biUnion S := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hncond⟩ := hn
    push Not at hncond
    obtain ⟨j, hj, hQE, hnone⟩ := hncond
    rw [Finset.mem_biUnion]
    have hjJ : j ≤ J := by
      by_cases hj1 : j = 1
      · rw [hj1, hJ]; omega
      · have hQE' : Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j) ≤
            Real.exp (Real.sqrt (Real.log X)) := by
          have := hQE; simp only [hj1, if_false] at this; exact this
        rw [Real.exp_le_exp] at hQE'
        have hj1r : (1 : ℝ) ≤ (j : ℝ) := by exact_mod_cast hj
        have ha : (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) := by
          calc (j : ℝ) = (j : ℝ) ^ 1 := (pow_one _).symm
            _ ≤ (j : ℝ) ^ (4 * j + 2) := pow_le_pow_right₀ hj1r (by omega)
        have hb : (1 : ℝ) ≤ Real.log h ^ j := one_le_pow₀ (by linarith)
        have hc : (j : ℝ) ≤ Real.sqrt (Real.log X) := by
          have : (j : ℝ) ^ (4 * j + 2) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log h ^ j := by
            have h0 : 0 ≤ (j : ℝ) ^ (4 * j + 2) := by positivity
            nlinarith
          linarith
        have := Nat.le_floor hc
        rw [hJ]; omega
    refine ⟨j, Finset.mem_Icc.mpr ⟨hj, hjJ⟩, ?_⟩
    have hSj : S j = (Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ =>
        ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ Pj j ≤ p ∧ (p : ℝ) ≤ Qj j) := if_pos hQE
    rw [hSj, Finset.mem_filter]
    refine ⟨hnI, ?_⟩
    rintro ⟨p, hp, hpn, hPp, hpQ⟩
    have := hnone p hp hpn hPp
    linarith
  calc ((((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => ¬ (∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) * Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j))))).card : ℕ) : ℝ)
      ≤ (((Finset.Icc 1 J).biUnion S).card : ℝ) := by exact_mod_cast Finset.card_le_card hcover
    _ ≤ ∑ j ∈ Finset.Icc 1 J, ((S j).card : ℝ) := by exact_mod_cast Finset.card_biUnion_le
    _ ≤ ∑ j ∈ Finset.Icc 1 J, (C + 2) * X * (480 * (Real.log (Real.log h) / Real.log h)) *
          (1 / (j : ℝ) ^ 2) := Finset.sum_le_sum hper
    _ = (C + 2) * X * (480 * (Real.log (Real.log h) / Real.log h)) *
          ∑ j ∈ Finset.Icc 1 J, (1 : ℝ) / (j : ℝ) ^ 2 := by rw [Finset.mul_sum]
    _ ≤ (C + 2) * X * (480 * (Real.log (Real.log h) / Real.log h)) * 2 := by
        have : 0 ≤ (C + 2) * X * (480 * (Real.log (Real.log h) / Real.log h)) := by
          have : 0 < Real.log (Real.log h) := by linarith
          positivity
        exact mul_le_mul_of_nonneg_left (hzeta J) this
    _ = 960 * (C + 2) * X * (Real.log (Real.log h) / Real.log h) := by ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
