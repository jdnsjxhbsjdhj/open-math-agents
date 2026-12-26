import OMAReductions.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1

-- Reduction minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.H3.R1 of step minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1.H3
-- Credit: @nlhoahiep

/-!
# Paired advice shrinks the open core

The step `R1.H2.R1.H3` asks for `c * √(T K log (N / K)) ≤ regret` when `1000 < N / K` and
`(N / K) ^ 9 < (20 log K) ^ 10`. This file splits it in two, and drops these bounds, which neither part needs.

* `H1`: `(log K (log (N / K) + 2) ^ 2) ^ 100 ≤ 100 ^ 100 (N / K) ^ 99`, that is `N / K` at least about
  `log K (log log K) ^ 2`. Change Ito's instance so that the experts of a batch come in pairs that always advise
  opposite arms (fresh fair bit per pair). The signed advice sum of a batch is then a Rademacher sum with variance
  `D = ∑ (a_j - b_j) ^ 2` over the pairs, which is `0` at the start. In the potential of the step `R1.H1` the
  chi-square term `S (ρ ^ j - 1)` becomes `S (ρ ^ j + θ ^ j - 2) + D (1 - θ ^ j)` with `θ = 1 - 4 ε ^ 2`; it still
  falls by `4 ε ^ 2 D` per play, and starts at `n (ρ ^ m + θ ^ m - 2) ≤ n (4 ε ^ 2 m) ^ 2 ρ ^ m`, quadratic
  instead of linear in `4 ε ^ 2 m = log (N / K) / 100`. So batch selection costs only
  `log K · (log (N / K)) ^ 2 / n`.
* `H2`: the rest, `N / K` between `1000` and about `log K (log log K) ^ 2`. This is the open core.
-/

namespace OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1_H3_R1

open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary

/-- The lower bound when `N / K` is at least about `log K (log log K) ^ 2`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T →
    (Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2) ^ 100 ≤ 100 ^ 100 * ((N : ℝ) / K) ^ 99 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

/-- The open core: `1000 < N / K` and `N / K` below about `log K (log log K) ^ 2`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → 1000 < (N : ℝ) / K →
    100 ^ 100 * ((N : ℝ) / K) ^ 99 < (Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2) ^ 100 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

theorem main : H1 → H2 → OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1.H3 := by
  rintro ⟨c₁, h₁, H₁⟩ ⟨c₂, h₂, H₂⟩
  refine ⟨min c₁ c₂, lt_min h₁ h₂, fun K N T hK hN hT ha _ π hπ => ?_⟩
  have hs := Real.sqrt_nonneg (T * K * Real.log ((N : ℝ) / K))
  rcases le_or_gt ((Real.log K * (Real.log ((N : ℝ) / K) + 2) ^ 2) ^ 100) (100 ^ 100 * ((N : ℝ) / K) ^ 99)
    with hb | hb
  · obtain ⟨e, l, he⟩ := H₁ K N T hK hN hT hb π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans he⟩
  · obtain ⟨e, l, he⟩ := H₂ K N T hK hN hT ha hb π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right (min_le_right _ _) hs).trans he⟩

end OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1_H3_R1
