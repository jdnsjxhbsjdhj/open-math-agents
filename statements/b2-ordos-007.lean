import Mathlib

namespace OMA.S_b2_ordos_007

/-- Prefix of the weight matrix `w : Fin n → Fin m → ℝ` revealed upon arrival of online vertex `t`. -/
def prefixWeights {n m : ℕ} (w : Fin n → Fin m → ℝ) (t : Fin m) :
    Fin n → Fin (t.1 + 1) → ℝ :=
  fun u s => w u ⟨s.1, by omega⟩

/-- A deterministic online algorithm for `n` offline and `m` online vertices:
at arrival `t`, its irrevocable decision depends only on weights revealed up to step `t`. -/
structure OnlineAlg (n m : ℕ) where
  decide : (t : Fin m) → (Fin n → Fin (t.1 + 1) → ℝ) → Option (Fin n)

/-- Execute a deterministic online algorithm `A` on weight matrix `w`. -/
def runOnline {n m : ℕ} (A : OnlineAlg n m) (w : Fin n → Fin m → ℝ) : Fin m → Option (Fin n) :=
  fun t => A.decide t (prefixWeights w t)

/-- Free-disposal retained value at offline vertex `u`: `max(0, max {w u v | assign v = some u})`. -/
noncomputable def retainedVal {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (assign : Fin m → Option (Fin n)) (u : Fin n) : ℝ := by
  classical
  exact ((Finset.univ.filter (fun v : Fin m => assign v = some u)).image (fun v => w u v) ∪ {0}).max'
    (by simp)

/-- Total free-disposal objective value of an online assignment. -/
noncomputable def algVal {n m : ℕ} (w : Fin n → Fin m → ℝ)
    (assign : Fin m → Option (Fin n)) : ℝ :=
  ∑ u : Fin n, retainedVal w assign u

/-- `M : Fin m → Option (Fin n)` is a valid offline matching (each offline vertex matched at most once). -/
def IsMatching {n m : ℕ} (M : Fin m → Option (Fin n)) : Prop :=
  ∀ v₁ v₂ : Fin m, ∀ u : Fin n, M v₁ = some u → M v₂ = some u → v₁ = v₂

/-- Total weight of an offline matching `M`. -/
def matchingVal {n m : ℕ} (w : Fin n → Fin m → ℝ) (M : Fin m → Option (Fin n)) : ℝ :=
  ∑ v : Fin m, match M v with
    | none => 0
    | some u => w u v

/-- A finite-support randomized online algorithm (convex combination of deterministic online algorithms). -/
structure RandOnlineAlg (n m : ℕ) where
  support : ℕ
  prob : Fin support → ℝ
  prob_nonneg : ∀ i, 0 ≤ prob i
  prob_sum : ∑ i : Fin support, prob i = 1
  alg : Fin support → OnlineAlg n m

/-- Expected free-disposal objective value of a randomized online algorithm against fixed `w`. -/
noncomputable def expAlgVal {n m : ℕ} (R : RandOnlineAlg n m) (w : Fin n → Fin m → ℝ) : ℝ :=
  ∑ i : Fin R.support, R.prob i * algVal w (runOnline (R.alg i) w)

/-- Core theorems for Edge-Weighted Online Bipartite Matching with Free Disposal (`b2-ordos-007`):
1. **Exact `1/2`-Competitive Deterministic Online Algorithm (Marginal-Gain Greedy)**:
   For every `n, m : ℕ`, there exists a deterministic online algorithm `A : OnlineAlg n m` such that
   for EVERY non-negative weight matrix `w` and EVERY offline matching `M`,
   `matchingVal w M ≤ 2 * algVal w (runOnline A w)`.
2. **Tightness of `1/2` for Deterministic Online Algorithms**:
   For EVERY deterministic online algorithm `A : OnlineAlg 2 2`, there exists a non-negative
   `2 × 2` instance `w` and offline matching `M` with `0 < matchingVal w M` and
   `2 * algVal w (runOnline A w) ≤ matchingVal w M`.
3. **Exact `1 - 1/e` Universal Upper Bound for Randomized Online Algorithms (Oblivious Adversary)**:
   - Finite-`n` Yao's Minimax bound: for every `n ≥ 1`, every `m ≤ n`, and every randomized online
     algorithm `R : RandOnlineAlg n n`, there exists a `{0, 1}`-weighted `n × n` instance `w` and
     a matching `M` with `matchingVal w M = n` such that
     `expAlgVal R w ≤ (n : ℝ) - (m : ℝ) * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))`.
   - Asymptotic consequence: if `α : ℝ` is achieved by randomized online algorithms for all `n ≥ 1`
     on all non-negative `n × n` instances, then `α ≤ 1 - Real.exp (-1)`. -/
theorem main :
    (∀ n m : ℕ, ∃ A : OnlineAlg n m,
      ∀ (w : Fin n → Fin m → ℝ), (∀ u v, 0 ≤ w u v) →
      ∀ (M : Fin m → Option (Fin n)), IsMatching M →
        matchingVal w M ≤ 2 * algVal w (runOnline A w)) ∧
    (∀ A : OnlineAlg 2 2,
      ∃ (w : Fin 2 → Fin 2 → ℝ) (M : Fin 2 → Option (Fin 2)),
        (∀ u v, 0 ≤ w u v) ∧ IsMatching M ∧ 0 < matchingVal w M ∧
        2 * algVal w (runOnline A w) ≤ matchingVal w M) ∧
    (∀ (n m : ℕ), 0 < n → m ≤ n → ∀ R : RandOnlineAlg n n,
      ∃ (w : Fin n → Fin n → ℝ) (M : Fin n → Option (Fin n)),
        (∀ u v, 0 ≤ w u v) ∧ IsMatching M ∧ matchingVal w M = (n : ℝ) ∧
        expAlgVal R w ≤ (n : ℝ) - (m : ℝ) * Real.log (((n : ℝ) + 1) / ((m : ℝ) + 1))) ∧
    (∀ α : ℝ,
      (∀ n : ℕ, 0 < n → ∃ R : RandOnlineAlg n n,
        ∀ (w : Fin n → Fin n → ℝ), (∀ u v, 0 ≤ w u v) →
        ∀ (M : Fin n → Option (Fin n)), IsMatching M →
          α * matchingVal w M ≤ expAlgVal R w) →
      α ≤ 1 - Real.exp (-1)) := by
  sorry

end OMA.S_b2_ordos_007
