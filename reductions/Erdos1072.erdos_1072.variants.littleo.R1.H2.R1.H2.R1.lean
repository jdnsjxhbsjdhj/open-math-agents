import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1

namespace OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1_H2_R1

open Finset Nat Filter
open scoped Classical

/-- The elementary growth estimate for the contribution below the square root. -/
def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    2 * (m : ℝ) * Real.log x ≤ Real.sqrt x

/-- Sublinear Chebyshev mass of the exceptional primes. -/
def H2 : Prop :=
  ∀ a : ℕ, 1 ≤ a → ∃ N : ℕ, ∀ x : ℕ, N ≤ x →
    (a : ℝ) * (∑ p ∈ (range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
      ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
        (k ! : ZMod p) ≠ (-1) ^ k), Real.log p) ≤ x

theorem growth : H1 := by
  intro m hm
  have hm' : (0 : ℝ) < 2 * m := by positivity
  have h := (isLittleO_log_rpow_atTop (show (0 : ℝ) < 1 / 2 by norm_num)).bound
    (inv_pos.mpr hm')
  obtain ⟨N, hN⟩ := eventually_atTop.1 (tendsto_natCast_atTop_atTop.eventually h)
  refine ⟨N, fun x hx => ?_⟩
  have hb := hN x hx
  simp only [Real.norm_eq_abs, ← Real.sqrt_eq_rpow, abs_of_nonneg (Real.sqrt_nonneg _)] at hb
  exact (le_inv_mul_iff₀ hm').mp ((le_abs_self _).trans hb)

theorem main : H1 → H2 → OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  obtain ⟨A, hA⟩ := h1 m hm
  obtain ⟨B, hB⟩ := h2 (4 * m) (by omega)
  refine ⟨max 2 (max A B), by omega, fun x hx => ?_⟩
  let S := (range (x + 1)).filter (fun p : ℕ => p.Prime ∧ p % 4 = 3 ∧
      ∀ k : ℕ, 0 < k → 2 * k ≤ p - 1 → (k ! : ZMod p) ≠ -1 ∧
        (k ! : ZMod p) ≠ (-1) ^ k)
  change (m : ℝ) * S.card * Real.log x ≤ x
  have mass : ((4 * m : ℕ) : ℝ) * (∑ p ∈ S, Real.log p) ≤ x := hB x (by omega)
  push_cast at mass
  let T := S.filter (fun p => p ≤ Nat.sqrt x)
  have small : (T.card : ℝ) ≤ Real.sqrt x := by
    have sub : T ⊆ Icc 1 (Nat.sqrt x) := by
      intro p hp
      obtain ⟨hs, hl⟩ := mem_filter.mp hp
      exact mem_Icc.mpr ⟨(mem_filter.mp hs).2.1.pos, hl⟩
    have hc : T.card ≤ Nat.sqrt x := by simpa using card_le_card sub
    apply Real.le_sqrt (by positivity) (by positivity) |>.mpr
    exact_mod_cast (Nat.pow_le_pow_left hc 2).trans (by rw [sq]; exact Nat.sqrt_le x : Nat.sqrt x ^ 2 ≤ x)
  have low := mul_le_mul_of_nonneg_left (hA x (by omega)) (Nat.cast_nonneg (α := ℝ) T.card)
  have hs := mul_le_mul_of_nonneg_right small (Real.sqrt_nonneg (x : ℝ))
  rw [← sq, Real.sq_sqrt (by positivity)] at hs
  have bound : (S.card : ℝ) * Real.log x ≤
      (T.card : ℝ) * Real.log x + 2 * (∑ p ∈ S, Real.log p) := by
    calc
      _ = ∑ _p ∈ S, Real.log x := by simp
      _ ≤ ∑ p ∈ S, ((if p ≤ Nat.sqrt x then Real.log x else 0) + 2 * Real.log p) := by
        apply sum_le_sum
        intro p hp
        have hpos : (1 : ℝ) ≤ p := by exact_mod_cast (mem_filter.mp hp).2.1.pos
        split
        · linarith [Real.log_nonneg hpos]
        · have hpx : x ≤ p ^ 2 := by
            by_contra! h
            exact ‹¬ p ≤ Nat.sqrt x› (Nat.le_sqrt.mpr (by nlinarith))
          have hl := Real.log_le_log (show (0 : ℝ) < x by exact_mod_cast (show 0 < x by omega))
            (show (x : ℝ) ≤ (p : ℝ) ^ 2 by exact_mod_cast hpx)
          rw [Real.log_pow] at hl
          norm_num at hl ⊢
          exact hl
      _ = _ := by rw [sum_add_distrib, ← sum_filter, ← mul_sum]; simp [T]
  linarith only [mul_le_mul_of_nonneg_left bound (Nat.cast_nonneg (α := ℝ) m), low, hs, mass]

end OMA.R_Erdos1072_erdos_1072_variants_littleo_R1_H2_R1_H2_R1
