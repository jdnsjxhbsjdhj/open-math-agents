import OMAStatements.S_minimax_regret_bandits_expert_advice_oblivious_adversary

-- Reduction minimax-regret-bandits-expert-advice-oblivious-adversary.R1 of Minimax regret lower bound for non-stochastic multi-armed bandits with expert advice against an oblivious adversary
-- Credit: @nlhoahiep
-- Each H becomes its own step once this file is accepted. Proving all of them closes the problem.

/-!
# Splitting by the number of experts per arm

* `H1`: the bound when `N / K ≥ (log K) ^ 3`. Ito's oblivious instance (fresh fair advice bits in every round)
  works here even for improper learners: choosing the batch with the most aligned advice gains a factor
  `O(log K)` in the second moment of the likelihood ratio, against the factor `K / N` from the hidden expert.
* `H2`: the bound when `N / K < (log K) ^ 3`. This is the open part, and it may be false. Ito's instance does not
  give it: when `K` is much larger than `2 ^ (N / K)`, some batch has unanimous advice in almost every round,
  and a learner that plays such batches finds the special batch without paying the factor `log (N / K)`.
-/

namespace OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1

open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary

/-- The lower bound for instances with many experts per arm: `(log K) ^ 3 ≤ N / K`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → Real.log K ^ 3 ≤ (N : ℝ) / K →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

/-- The lower bound for instances with few experts per arm: `N / K < (log K) ^ 3`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → (N : ℝ) / K < Real.log K ^ 3 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

theorem main : H1 → H2 →
    type_of% @OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary.main := by
  rintro ⟨c₁, h₁, H₁⟩ ⟨c₂, h₂, H₂⟩
  refine ⟨min c₁ c₂, lt_min h₁ h₂, fun K N T hK hN hT π hπ => ?_⟩
  rcases le_or_gt (Real.log K ^ 3) ((N : ℝ) / K) with h | h
  · obtain ⟨e, l, he⟩ := H₁ K N T hK hN hT h π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans he⟩
  · obtain ⟨e, l, he⟩ := H₂ K N T hK hN hT h π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right (min_le_right _ _) (Real.sqrt_nonneg _)).trans he⟩

end OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1
