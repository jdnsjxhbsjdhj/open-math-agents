import FormalConjectures.ErdosProblems.«1109»

/-!
Unconditionally discharges `1 ≤ ε` using the trivial cardinality bound `f N ≤ N ≤ N ^ ε`
for `N ≥ 1`, and splits `0 < ε < 1` into `0 < ε ≤ 1 / 2` (`H1`) and `1 / 2 < ε < 1` (`H2`).
-/

namespace OMA.R_Erdos1109_erdos_1109_R4

open Filter Asymptotics Erdos1109

/-- Sub-square-root exponents `0 < ε ≤ 1 / 2`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 / 2 →
    (fun N : ℕ => (f N : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε

/-- Intermediate exponents `1 / 2 < ε < 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 1 / 2 < ε → ε < 1 →
    (fun N : ℕ => (f N : ℝ)) =O[atTop] fun N : ℕ => (N : ℝ) ^ ε

theorem main : H1 → H2 → type_of% @Erdos1109.erdos_1109 := by
  intro h1 h2 ε hε
  by_cases hhalf : ε ≤ 1 / 2
  · exact h1 ε hε hhalf
  · by_cases hlt1 : ε < 1
    · exact h2 ε (lt_of_not_ge hhalf) hlt1
    · have hge1 : 1 ≤ ε := le_of_not_gt hlt1
      refine Asymptotics.IsBigO.of_bound 1 ?_
      refine Filter.eventually_atTop.mpr ⟨1, fun N hN => ?_⟩
      have hfN : f N ≤ N := by
        unfold f
        apply csSup_le'
        rintro k ⟨A, hAsub, -, rfl⟩
        calc A.card ≤ (Finset.Icc 1 N).card := Finset.card_le_card hAsub
          _ = N := by simp
      have hNR : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      have hpow : (N : ℝ) ≤ (N : ℝ) ^ ε := by
        calc (N : ℝ) = (N : ℝ) ^ (1 : ℝ) := (Real.rpow_one _).symm
          _ ≤ (N : ℝ) ^ ε := Real.rpow_le_rpow_of_exponent_le hNR hge1
      have hpow_nn : 0 ≤ (N : ℝ) ^ ε := Real.rpow_nonneg (Nat.cast_nonneg N) _
      rw [one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _), Real.norm_of_nonneg hpow_nn]
      exact le_trans (by exact_mod_cast hfN) hpow

end OMA.R_Erdos1109_erdos_1109_R4
