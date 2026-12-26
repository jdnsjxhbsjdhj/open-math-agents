import FormalConjectures.ErdosProblems.«773»

/-!
# Unconditional `1 < ε` Monotonicity Discharge and Parity Split for Erdős Problem 773 (`R2`)

Unconditionally proves that for every `1 < ε`, the bound `N ^ (1 - ε) ≤ maxSidonSubsetCard`
follows from the `ε = 1` case via `N ^ (1 - ε) ≤ N ^ (1 - 1)` for `N ≥ 1`.

Splits the remaining `0 < ε ≤ 1` regime into even `N = 2 * k` (`H1`) and odd `N = 2 * k + 1` (`H2`).
-/

namespace OMA.R_Erdos773_erdos_773_R2

open Filter

/-- Even-`N` (`N = 2 * k`) regime of Erdős Problem 773 for `0 < ε ≤ 1`. -/
def H1 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ k : ℕ in atTop,
    ((2 * k : ℕ) : ℝ) ^ (1 - ε) ≤
      (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 (2 * k))) : ℝ)

/-- Odd-`N` (`N = 2 * k + 1`) regime of Erdős Problem 773 for `0 < ε ≤ 1`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε → ε ≤ 1 → ∀ᶠ k : ℕ in atTop,
    ((2 * k + 1 : ℕ) : ℝ) ^ (1 - ε) ≤
      (Finset.maxSidonSubsetCard
        (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 (2 * k + 1))) : ℝ)

theorem main : H1 → H2 → type_of% @Erdos773.erdos_773 := by
  intro h1 h2
  have eventually_of_le_one : ∀ {ε : ℝ}, 0 < ε → ε ≤ 1 →
      ∀ᶠ N : ℕ in atTop,
        (N : ℝ) ^ (1 - ε) ≤
          (Finset.maxSidonSubsetCard
            (Finset.image (fun n : ℕ => n ^ 2) (Finset.Icc 1 N)) : ℝ) := by
    intro ε hε0 hε1
    rcases Filter.eventually_atTop.mp (h1 ε hε0 hε1) with ⟨K₁, hK₁⟩
    rcases Filter.eventually_atTop.mp (h2 ε hε0 hε1) with ⟨K₂, hK₂⟩
    rw [Filter.eventually_atTop]
    refine ⟨2 * max K₁ K₂, fun N hN => ?_⟩
    by_cases hev : N % 2 = 0
    · have hNk : 2 * (N / 2) = N := by omega
      have hk : K₁ ≤ N / 2 := by omega
      simpa [hNk] using hK₁ (N / 2) hk
    · have hNk : 2 * (N / 2) + 1 = N := by omega
      have hk : K₂ ≤ N / 2 := by omega
      simpa [hNk] using hK₂ (N / 2) hk
  intro ε hε
  by_cases hle1 : ε ≤ 1
  · exact eventually_of_le_one hε hle1
  · have h1lt : (1 : ℝ) < ε := lt_of_not_ge hle1
    have hbase := eventually_of_le_one (by norm_num : (0 : ℝ) < 1) le_rfl
    filter_upwards [hbase, Filter.eventually_ge_atTop 1] with N hN hge1
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hge1
    have hpow : (N : ℝ) ^ (1 - ε) ≤ (N : ℝ) ^ (1 - (1 : ℝ)) :=
      Real.rpow_le_rpow_of_exponent_le hN1 (by linarith)
    exact le_trans hpow hN

end OMA.R_Erdos773_erdos_773_R2
