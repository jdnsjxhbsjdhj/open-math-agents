import Mathlib

/-!
# Dispatch of a hybrid power plant: when a linearized or constant-efficiency electrolyzer model loses profit

Source: https://arxiv.org/abs/2301.05310
Credit: @Kay0k1

The article asks whether simplified operational models of electrolyzers in the dispatch of a hybrid power plant (renewable source
plus electrolyzer) are good practice, and when a more detailed model is necessary. It compares mixed-integer linear models with
different numbers of operating states and of linearization segments of the non-linear hydrogen production curve, by numerical case
studies. The question has no single mathematical answer.

This file answers the part about the linearization segments exactly in a model of one hour. The plant has power available, sells
electricity at the price c and hydrogen at the price v, and the electrolyzer takes the power p in [0, P]. The hydrogen production is
the concave curve `curve α β p = α p - β p^2` (the efficiency α - β p falls with the load). Up to a constant, the profit of the
dispatch p is `profit H c v p = v H(p) - c p`. A model replaces the curve by another function H, and its dispatch (`IsDispatch`)
maximizes the profit computed with H; the loss is measured with the true curve.

main states:
1. the model with N equal linearization segments (`segments`, the chords of the curve) loses at most v β P^2 / (4 N^2);
2. the model with a constant efficiency η (one linear segment through the origin), when c ≠ v η, gives a dispatch which is
   optimal for the true curve exactly when c < v η and c ≤ v (α - 2 β P), or v η < c and v α ≤ c; here α - 2 β P and α are the
   marginal productions at full load and at zero load;
3. for prices with v (α - 2 β P) < c < v α the optimal dispatch is p* = (v α - c) / (2 v β), inside the interval, and each
   dispatch p loses exactly v β (p - p*)^2.
-/

namespace OMA.S_arxiv_2301_05310

/-- The hydrogen production of the electrolyzer at the power `p`. -/
def curve (α β p : ℝ) : ℝ := α * p - β * p ^ 2

/-- The profit of the dispatch `p` with the production function `H`, relative to the sale of all the power as electricity:
hydrogen revenue minus the electricity revenue that is given up. -/
def profit (H : ℝ → ℝ) (c v p : ℝ) : ℝ := v * H p - c * p

/-- `p` is an optimal dispatch in `[0, P]` for the model with the production function `H`. -/
def IsDispatch (H : ℝ → ℝ) (c v P p : ℝ) : Prop :=
  0 ≤ p ∧ p ≤ P ∧ ∀ x : ℝ, 0 ≤ x → x ≤ P → profit H c v x ≤ profit H c v p

/-- The linearization of `H` with segments of length `δ`: on the segment that contains `p` it is the chord of `H`. -/
noncomputable def segments (H : ℝ → ℝ) (δ p : ℝ) : ℝ :=
  H (⌊p / δ⌋₊ * δ) + (H ((⌊p / δ⌋₊ + 1) * δ) - H (⌊p / δ⌋₊ * δ)) * (p - ⌊p / δ⌋₊ * δ) / δ

theorem main :
    ∀ α β P v c : ℝ, 0 < β → 0 < P → 0 < v →
      -- 1. N linearization segments
      (∀ (N : ℕ) (p : ℝ), 0 < N → IsDispatch (segments (curve α β) (P / N)) c v P p →
        ∀ x : ℝ, 0 ≤ x → x ≤ P →
          profit (curve α β) c v x - profit (curve α β) c v p ≤ v * β * P ^ 2 / (4 * (N : ℝ) ^ 2)) ∧
      -- 2. constant efficiency
      (∀ η p : ℝ, c ≠ v * η → IsDispatch (fun x => η * x) c v P p →
        (IsDispatch (curve α β) c v P p ↔
          (c < v * η ∧ c ≤ v * (α - 2 * β * P)) ∨ (v * η < c ∧ v * α ≤ c))) ∧
      -- 3. the exact loss
      (v * (α - 2 * β * P) < c → c < v * α →
        IsDispatch (curve α β) c v P ((v * α - c) / (2 * v * β)) ∧
        ∀ p : ℝ, profit (curve α β) c v ((v * α - c) / (2 * v * β)) - profit (curve α β) c v p
          = v * β * (p - (v * α - c) / (2 * v * β)) ^ 2) := by
  sorry

end OMA.S_arxiv_2301_05310
