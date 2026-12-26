import Mathlib

namespace OMA.S_g_truthful_auction_submodular_constant

/-- A combinatorial valuation assigning a real value to each subset of `m` items. -/
abbrev Valuation (m : ℕ) := Finset (Fin m) → ℝ

/-- A valuation is normalized (`v ∅ = 0`), monotone, and submodular. -/
def IsNormalizedMonotoneSubmodular {m : ℕ} (v : Valuation m) : Prop :=
  v ∅ = 0 ∧
  (∀ S T : Finset (Fin m), S ⊆ T → v S ≤ v T) ∧
  (∀ S T : Finset (Fin m), v (S ∪ T) + v (S ∩ T) ≤ v S + v T)

/-- A feasible allocation assigns pairwise disjoint item bundles to `n` bidders. -/
structure Allocation (n m : ℕ) where
  bundle : Fin n → Finset (Fin m)
  disjoint : ∀ i j : Fin n, i ≠ j → Disjoint (bundle i) (bundle j)

/-- Social welfare of an allocation under a valuation profile. -/
def welfare {n m : ℕ} (v : Fin n → Valuation m) (a : Allocation n m) : ℝ :=
  ∑ i : Fin n, v i (a.bundle i)

/-- A deterministic combinatorial auction mechanism. -/
structure DeterministicMechanism (n m : ℕ) where
  alloc : (Fin n → Valuation m) → Allocation n m
  pay : (Fin n → Valuation m) → Fin n → ℝ

/-- Dominant-strategy incentive compatibility (truthfulness) for normalized valuations. -/
def IsDSIC {n m : ℕ} (M : DeterministicMechanism n m) : Prop :=
  ∀ (v : Fin n → Valuation m), (∀ i, v i ∅ = 0) →
    ∀ (i : Fin n) (v' : Valuation m),
      v i ((M.alloc (Function.update v i v')).bundle i) - M.pay (Function.update v i v') i ≤
      v i ((M.alloc v).bundle i) - M.pay v i

/-- Individual rationality and non-negative payments for normalized valuations. -/
def IsIndividuallyRational {n m : ℕ} (M : DeterministicMechanism n m) : Prop :=
  ∀ (v : Fin n → Valuation m), (∀ i, v i ∅ = 0) →
    ∀ i : Fin n, 0 ≤ v i ((M.alloc v).bundle i) - M.pay v i ∧ 0 ≤ M.pay v i

/-- A deterministic mechanism makes at most `q` non-adaptive value queries per bidder. -/
def ValueQueryBounded {n m : ℕ} (M : DeterministicMechanism n m) (q : ℕ) : Prop :=
  ∃ Q : Finset (Finset (Fin m)),
    Q.card ≤ q ∧
    ∀ v₁ v₂ : Fin n → Valuation m,
      (∀ i : Fin n, ∀ B ∈ Q, v₁ i B = v₂ i B) →
      M.alloc v₁ = M.alloc v₂ ∧ M.pay v₁ = M.pay v₂

/-- A finitely supported randomized mechanism (distribution over deterministic mechanisms). -/
structure RandomizedMechanism (n m : ℕ) where
  k : ℕ
  weight : Fin k → ℝ
  mech : Fin k → DeterministicMechanism n m
  weight_nonneg : ∀ r : Fin k, 0 ≤ weight r
  weight_sum : ∑ r : Fin k, weight r = 1

/-- Universal truthfulness: every deterministic mechanism in the support is DSIC and IR. -/
def IsUniversallyTruthful {n m : ℕ} (R : RandomizedMechanism n m) : Prop :=
  ∀ r : Fin R.k, IsDSIC (R.mech r) ∧ IsIndividuallyRational (R.mech r)

/-- Expected social welfare of a randomized mechanism. -/
def expWelfare {n m : ℕ} (R : RandomizedMechanism n m) (v : Fin n → Valuation m) : ℝ :=
  ∑ r : Fin R.k, R.weight r * welfare v ((R.mech r).alloc v)

/-- A sequential posted-price outcome under anonymous item prices `p`. -/
def IsPostedPriceOutcome {n m : ℕ} (p : Fin m → ℝ) (v : Fin n → Valuation m)
    (A : Allocation n m) : Prop :=
  ∀ (i : Fin n) (B : Finset (Fin m)),
    (∀ k : Fin n, k < i → Disjoint B (A.bundle k)) →
    v i B - ∑ j ∈ B, p j ≤ v i (A.bundle i) - ∑ j ∈ A.bundle i, p j

/--
Two fundamental welfare guarantees for truthful combinatorial auctions with submodular bidders:
1. Prior-free universally truthful randomized mechanism using at most 1 non-adaptive value query
   per bidder achieving expected welfare at least `((1 / n + 1 / m) / 2) * OPT` for all `n, m > 0`.
2. Balanced static posted-price theorem (Feldman-Gravin-Lucier): for every submodular instance and
   allocation `opt`, there exist static non-negative anonymous item prices `p` and a DSIC, IR
   sequential posted-price mechanism `M` implementing `p` that achieves at least `(1 / 2) * OPT`.
-/
theorem main :
    (∀ n m : ℕ, 0 < n → 0 < m →
      ∃ R : RandomizedMechanism n m,
        IsUniversallyTruthful R ∧
        (∀ r, ValueQueryBounded (R.mech r) 1) ∧
        ∀ (v : Fin n → Valuation m),
          (∀ i, IsNormalizedMonotoneSubmodular (v i)) →
          ∀ (opt : Allocation n m),
            ((1 / (n : ℝ) + 1 / (m : ℝ)) / 2) * welfare v opt ≤ expWelfare R v) ∧
    (∀ (n m : ℕ) (v : Fin n → Valuation m),
      (∀ i, IsNormalizedMonotoneSubmodular (v i)) →
      ∀ (opt : Allocation n m),
        ∃ (p : Fin m → ℝ) (M : DeterministicMechanism n m),
          (∀ j, 0 ≤ p j) ∧
          IsDSIC M ∧
          IsIndividuallyRational M ∧
          (∀ u, IsPostedPriceOutcome p u (M.alloc u)) ∧
          (∀ u i, M.pay u i = ∑ j ∈ (M.alloc u).bundle i, p j) ∧
          welfare v opt ≤ 2 * welfare v (M.alloc v)) := by
  sorry

end OMA.S_g_truthful_auction_submodular_constant
