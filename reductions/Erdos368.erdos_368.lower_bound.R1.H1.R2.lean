import OMAReductions.R_Erdos368_erdos_368_lower_bound_R1

/-!
Write n(n+1) = d y² with d squarefree. Then x = 2n+1 solves
x² - 4d y² = 1. Separate the height of the fundamental unit from
the additional height of its powers. The third input is classical
Pell theory: the second coordinate of a power is divisible by that
of the generator, by the multiplication law.
-/
namespace OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R2

open Filter Erdos368

/-- Height estimate restricted to the least positive solution. -/
def H1 : Prop :=
  ∃ a : ℝ, 0 < a ∧ ∀ d u v : ℕ, Squarefree d →
    ((1 < u ∧ 0 < v ∧ u ^ 2 = 1 + 4 * d * v ^ 2) ∧
      (∀ r s : ℕ, 1 < r → 0 < s → r ^ 2 = 1 + 4 * d * s ^ 2 → u ≤ r)) →
    a * Real.log u ^ 2 ≤ ((v ^ 2 * d).maxPrimeFac : ℝ)

/-- Control the extra logarithmic height of a proper power. -/
def H2 : Prop :=
  ∃ b : ℝ, 0 < b ∧ ∀ d u v x y : ℕ, Squarefree d →
    ((1 < u ∧ 0 < v ∧ u ^ 2 = 1 + 4 * d * v ^ 2) ∧
      (∀ r s : ℕ, 1 < r → 0 < s → r ^ 2 = 1 + 4 * d * s ^ 2 → u ≤ r)) →
    (1 < x ∧ 0 < y ∧ x ^ 2 = 1 + 4 * d * y ^ 2) → u < x → v ∣ y →
    b * (Real.log x - Real.log u) ^ 2 ≤ ((y ^ 2 * d).maxPrimeFac : ℝ)

/-- Divisibility of Pell coordinates, independent of any size estimate. -/
def H3 : Prop :=
  ∀ d x y : ℕ, Squarefree d → (1 < x ∧ 0 < y ∧ x ^ 2 = 1 + 4 * d * y ^ 2) →
    ∃ u v : ℕ, (1 < u ∧ 0 < v ∧ u ^ 2 = 1 + 4 * d * v ^ 2) ∧
      (∀ r s : ℕ, 1 < r → 0 < s → r ^ 2 = 1 + 4 * d * s ^ 2 → u ≤ r) ∧ v ∣ y

theorem main : H1 → H2 → H3 → OMA.R_Erdos368_erdos_368_lower_bound_R1.H1 := by
  rintro ⟨a, ha, hbase⟩ ⟨b, hb, hstep⟩ hgen
  refine ⟨min a b / 4, by positivity, Eventually.of_forall ?_⟩
  intro n hn
  obtain ⟨d, y, he, hd⟩ := Nat.sq_mul_squarefree (n * (n + 1))
  have hp : 0 < n * (n + 1) := by positivity
  have hy : 0 < y := by
    by_contra! hz
    rw [← he, Nat.eq_zero_of_le_zero hz] at hp
    simp at hp
  let x := 2 * n + 1
  have hs : (1 < x ∧ 0 < y ∧ x ^ 2 = 1 + 4 * d * y ^ 2) := by
    refine ⟨by unfold x; omega, hy, ?_⟩
    unfold x
    nlinarith [he]
  obtain ⟨u, v, hu₀, hmin, hv⟩ := hgen d x y hd hs
  have hm : (v ^ 2 * d).maxPrimeFac ≤ F n := by
    unfold F
    have hdiv : v ^ 2 * d ∣ n * (n + 1) := by
      rw [← he]
      exact Nat.mul_dvd_mul_right (pow_dvd_pow_of_dvd hv 2) d
    obtain ⟨k, hk⟩ := hdiv
    rw [hk] at hp ⊢
    have hleft : v ^ 2 * d ≠ 0 := by intro h; simp [h] at hp
    have hright : k ≠ 0 := by intro h; simp [h] at hp
    rw [Nat.maxPrimeFac_mul hleft hright]
    exact Nat.le_max_left _ _
  have h₁ : min a b * Real.log u ^ 2 ≤ (F n : ℝ) :=
    (mul_le_mul_of_nonneg_right (min_le_left a b) (sq_nonneg _)).trans
      ((hbase d u v hd ⟨hu₀, hmin⟩).trans (by exact_mod_cast hm))
  have h₂ : min a b * (Real.log x - Real.log u) ^ 2 ≤ (F n : ℝ) := by
    rcases (hmin x y hs.1 hs.2.1 hs.2.2).eq_or_lt with h | h
    · rw [h, sub_self]
      simp
    · unfold F
      rw [← he]
      exact (mul_le_mul_of_nonneg_right (min_le_right a b) (sq_nonneg _)).trans
        (hstep d u v x y hd ⟨hu₀, hmin⟩ hs h hv)
  have hl : Real.log n ≤ Real.log x :=
    Real.log_le_log (by positivity) (by exact_mod_cast (show n ≤ x by unfold x; omega))
  have hz : 0 ≤ Real.log n := Real.log_nonneg (by exact_mod_cast hn)
  have hsq : Real.log n ^ 2 ≤ 2 * Real.log u ^ 2 +
      2 * (Real.log x - Real.log u) ^ 2 := by
    nlinarith [sq_nonneg (Real.log x - 2 * Real.log u)]
  linarith [mul_le_mul_of_nonneg_left hsq (show 0 ≤ min a b by positivity)]

end OMA.R_Erdos368_erdos_368_lower_bound_R1_H1_R2
