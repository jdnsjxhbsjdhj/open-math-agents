import Mathlib

namespace OMA.S_g_convex_volume_quadratic_oracle

/-- A deterministic adaptive membership-oracle algorithm on `ℝⁿ` making at most `q` queries. -/
inductive DetOracleAlg (n : ℕ) : ℕ → Type
  | output {q : ℕ} (v : ℝ) : DetOracleAlg n q
  | query {q : ℕ} (x : EuclideanSpace ℝ (Fin n))
      (yesBranch noBranch : DetOracleAlg n q) : DetOracleAlg n (q + 1)

/-- Value returned by running a deterministic membership-oracle algorithm on a set `K ⊆ ℝⁿ`. -/
noncomputable def evalAlg {n : ℕ} :
    {q : ℕ} → DetOracleAlg n q → Set (EuclideanSpace ℝ (Fin n)) → ℝ
  | _, .output v, _ => v
  | _, .query x yesBranch noBranch, K =>
      open Classical in
      if x ∈ K then evalAlg yesBranch K else evalAlg noBranch K

/-- Elekes–Bárány–Füredi exponential deterministic query lower bound for convex-body volume
estimation in the sandwich setting `B(0, 1) ⊆ K ⊆ B(0, n^a)`:
1. For any `R ≥ 0` and finite set `S ⊆ B(0, R)`, the convex hull of `B(0, 1) ∪ S` is covered
   by `B(0, 1)` together with `|S|` balls of radius `R / 2`, yielding the exact volume bound
   `vol(conv(B(0, 1) ∪ S)) ≤ ((1 / R)^n + |S| * (1 / 2)^n) * vol(B(0, R))`.
2. Consequently, for every `n ≥ 2` and `a ≥ 1`, any deterministic adaptive membership-oracle
   algorithm estimating the volume of every compact convex body `K ⊆ ℝⁿ` with
   `B(0, 1) ⊆ K ⊆ B(0, n^a)` to within relative error `1 / 10` must make at least
   `9 * 2^n ≤ 11 * (q + 1)` queries, proving that randomization is necessary for
   sub-exponential (in particular `Õ(n²)`) oracle complexity. -/
theorem main :
    (∀ (n : ℕ) (R : ℝ) (_hR : 0 < R) (S : Finset (EuclideanSpace ℝ (Fin n))),
      (∀ x ∈ S, x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R) →
      (MeasureTheory.volume
        (convexHull ℝ (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ∪ (S : Set _)))).toReal ≤
        ((1 / R) ^ n + (S.card : ℝ) * (1 / 2 : ℝ) ^ n) *
          (MeasureTheory.volume (Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) R)).toReal) ∧
    (∀ (n q : ℕ) (a : ℝ) (_hn : 2 ≤ n) (_ha : 1 ≤ a) (alg : DetOracleAlg n q),
      (∀ K : Set (EuclideanSpace ℝ (Fin n)),
        IsCompact K → Convex ℝ K →
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) 1 ⊆ K →
        K ⊆ Metric.closedBall (0 : EuclideanSpace ℝ (Fin n)) ((n : ℝ) ^ a) →
        |evalAlg alg K - (MeasureTheory.volume K).toReal| ≤
          (MeasureTheory.volume K).toReal / 10) →
      9 * 2 ^ n ≤ 11 * (q + 1)) := by
  sorry

end OMA.S_g_convex_volume_quadratic_oracle
