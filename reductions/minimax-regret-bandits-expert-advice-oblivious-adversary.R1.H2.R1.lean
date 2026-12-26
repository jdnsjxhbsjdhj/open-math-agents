import OMAReductions.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1

-- Reduction minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2.R1 of step minimax-regret-bandits-expert-advice-oblivious-adversary.R1.H2
-- Credit: @nlhoahiep

/-!
# Splitting the few-experts case by the size of `N / K`

The step `R1.H2` asks for `c * √(T K log (N / K)) ≤ regret` when `N / K < (log K) ^ 3`. This file splits it by the
size of `N / K`, and drops the upper bound `(log K) ^ 3`, which none of the parts needs.

* `H1`: `N / K ≤ 1000`. Here `log (N / K)` is at most a constant, so an `Ω(√(T K))` lower bound suffices. The
  potential argument of the proof of `R1.H1` gives it on Ito's instance with the threshold `q = n`: by
  Cauchy-Schwarz the aligned advice satisfies `Z ^ 2 ≤ n ∑ w ^ 2`, so the tail term vanishes.
* `H2`: `(20 log K) ^ 10 ≤ (N / K) ^ 9`, that is `N / K ≥ (20 log K) ^ (10/9)`. The proof of `R1.H1` goes through
  with the same parameters: its chi-square term is at most `4 log K · (L / 100) e ^ (L / 100) / n` with
  `L = log n`, and `log K ≤ n ^ (9/10) / 20` makes it at most `0.002 L e ^ (-0.09 L) ≤ 0.01`.
* `H3`: the rest, `1000 < N / K` and `(N / K) ^ 9 < (20 log K) ^ 10`, so `N / K` is about `log K` (and `K > e ^ 25`).
  This is the open core. On Ito's instance the learner can play, in each round, the batch whose fresh advice is
  most aligned with its posterior; the maximum over `K / 2` batches gains a factor `log K` in information, which
  cancels the factor `log (N / K)` (a greedy posterior learner shows this in simulations). A proof needs an
  oblivious instance without such a choice.
-/

namespace OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1

open OMA.S_minimax_regret_bandits_expert_advice_oblivious_adversary

/-- The lower bound when `N / K ≤ 1000`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → (N : ℝ) / K ≤ 1000 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

/-- The lower bound when `N / K ≥ (20 log K) ^ (10 / 9)`. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → (20 * Real.log K) ^ 10 ≤ ((N : ℝ) / K) ^ 9 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

/-- The open core: `1000 < N / K < (20 log K) ^ (10 / 9)`. -/
def H3 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ K N T : ℕ, 2 ≤ K → 2 * K ≤ N →
    (K : ℝ) * Real.log ((N : ℝ) / K) ≤ T → 1000 < (N : ℝ) / K →
    ((N : ℝ) / K) ^ 9 < (20 * Real.log K) ^ 10 →
    ∀ π : List (Fin N → Fin K) → List (Fin K × Bool) → Fin K → ℝ, IsLearner π →
      ∃ (e : ℕ → Fin N → Fin K) (ℓ : ℕ → Fin K → Bool),
        c * Real.sqrt (T * K * Real.log ((N : ℝ) / K)) ≤ regret K N T π e ℓ

theorem main : H1 → H2 → H3 → OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1.H2 := by
  rintro ⟨c₁, h₁, H₁⟩ ⟨c₂, h₂, H₂⟩ ⟨c₃, h₃, H₃⟩
  refine ⟨min c₁ (min c₂ c₃), lt_min h₁ (lt_min h₂ h₃), fun K N T hK hN hT _ π hπ => ?_⟩
  have hs := Real.sqrt_nonneg (T * K * Real.log ((N : ℝ) / K))
  rcases le_or_gt ((N : ℝ) / K) 1000 with ha | ha
  · obtain ⟨e, l, he⟩ := H₁ K N T hK hN hT ha π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right (min_le_left _ _) hs).trans he⟩
  rcases le_or_gt ((20 * Real.log K) ^ 10) (((N : ℝ) / K) ^ 9) with hb | hb
  · obtain ⟨e, l, he⟩ := H₂ K N T hK hN hT hb π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_left _ _)) hs).trans he⟩
  · obtain ⟨e, l, he⟩ := H₃ K N T hK hN hT ha hb π hπ
    exact ⟨e, l, (mul_le_mul_of_nonneg_right
      ((min_le_right _ _).trans (min_le_right _ _)) hs).trans he⟩

end OMA.R_minimax_regret_bandits_expert_advice_oblivious_adversary_R1_H2_R1
