import OMAReductions.R_mo_291908_R1
import Mathlib

-- Credit: @bigdegenenergy
/-!
Sub-reduction of `mo-291908.R1.H3`:
Splits `OMA.R_mo_291908_R1.H3` into three components:
- `H1`: The sieved set of integers in `[1, k]` not divisible by `p^2` for any prime `p <= w`
  grows without bound as `k` grows.
- `H2`: Chebyshev and Stirling asymptotic bound showing
  `M0 + Q(w) * (prod_{i < s} q_i^2) / (s!)^(1 - eta) <= exp ((1 + delta) * s * log s)`
  for all sufficiently large `s`.
- `H3`: Existence of a covering translate `n >= M0` divisible by `Q(w)` bounded by
  `M0 + Q(w) * (prod_{i < s} q_i^2) / (s!)^(1 - eta)`.
-/

namespace OMA.R_mo_291908_R1_H3_R1

def H1 : Prop :=
  ∀ w S₀ : ℕ, 2 ≤ w → ∃ K₁ : ℕ, ∀ k : ℕ, K₁ ≤ k →
    S₀ ≤ ((Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)).card

def H2 : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ w M₀ : ℕ, 2 ≤ w →
    ∃ S₀ : ℕ, 2 ≤ S₀ ∧ ∀ s : ℕ, S₀ ≤ s →
      (M₀ : ℝ) +
        (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
          ∏ i ∈ Finset.range s, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
        ((Nat.factorial s : ℝ) ^ (1 - min (δ / 4) (1 / 2))) ≤
        Real.exp ((1 + δ) * (s : ℝ) * Real.log (s : ℝ))

def H3 : Prop :=
  ∀ η : ℝ, 0 < η → ∀ w M₀ K₀ : ℕ, 2 ≤ w →
    ∃ k n : ℕ, K₀ ≤ k ∧ M₀ ≤ n ∧
      (∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) ∣ n ∧
      let U := (Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)
      (∀ m ∈ U, ¬ Squarefree (n + m)) ∧
      (n : ℝ) ≤ (M₀ : ℝ) +
        (((∏ p ∈ (Finset.range (w + 1)).filter Nat.Prime, p ^ 2) *
          ∏ i ∈ Finset.range U.card, (Nat.nth Nat.Prime (Nat.primeCounting w + i)) ^ 2 : ℕ) : ℝ) /
        ((Nat.factorial U.card : ℝ) ^ (1 - min η (1 / 2)))

theorem main : H1 → H2 → H3 → OMA.R_mo_291908_R1.H3 := by
  intro h1 h2 h3 δ hδ w M₀ K₀ hw
  obtain ⟨S₀, _, hS₀⟩ := h2 δ hδ w M₀ hw
  obtain ⟨K₁, hK₁⟩ := h1 w S₀ hw
  have hη : 0 < δ / 4 := by linarith
  obtain ⟨k, n, hk_ge, hn_ge, hQ_dvd, hnsqf, hn_le⟩ :=
    h3 (δ / 4) hη w M₀ (max K₀ K₁) hw
  have hk0 : K₀ ≤ k := le_trans (le_max_left _ _) hk_ge
  have hk1 : K₁ ≤ k := le_trans (le_max_right _ _) hk_ge
  have hs_ge : S₀ ≤ ((Finset.Icc 1 k).filter (fun m => ∀ p ≤ w, p.Prime → ¬ p ^ 2 ∣ m)).card :=
    hK₁ k hk1
  have hbound := hS₀ _ hs_ge
  exact ⟨k, n, hk0, hn_ge, hQ_dvd, hnsqf, le_trans hn_le hbound⟩

end OMA.R_mo_291908_R1_H3_R1
