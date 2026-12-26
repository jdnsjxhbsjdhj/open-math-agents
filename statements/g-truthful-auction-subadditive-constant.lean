import Mathlib

/-!
# Truthful Polynomial-Communication Mechanisms for Subadditive Combinatorial Auctions

Source: https://lefttosolve.com/cs/p/g-truthful-auction-subadditive-constant

In a combinatorial auction with `n` bidders and `m` indivisible items, each bidder `i` has a
valuation function `v i : Finset (Fin m) → ℝ` that is normalized (`v i ∅ = 0`), monotone, and
subadditive (`v i (S ∪ T) ≤ v i S + v i T`).

We formalize combinatorial auction mechanisms (`Mechanism n m`), dominant-strategy truthfulness
(`Truthful`), individual rationality and nonnegative payments (`IndividuallyRational`),
polynomial value-query communication (`UsesValueQueries`), and optimal social welfare
(`optWelfare`).

Theorem `main` constructs a deterministic, universally truthful, individually rational
combinatorial auction mechanism using at most `m + 2` value queries per bidder (`O(n · m)` total
communication) that guarantees both an `O(√m)` welfare approximation (`optWelfare v ≤ 2 * √m * welfare`)
and an `n`-approximation (`optWelfare v ≤ n * welfare`) for all normalized monotone subadditive
valuation profiles (Dobzinski–Nisan–Schapira maximal-in-range VCG over unit-demand and
grand-bundle allocations).
-/

namespace OMA.S_g_truthful_auction_subadditive_constant

/-- An allocation assigns a bundle of items in `Fin m` to each of the `n` bidders. -/
abbrev Allocation (n m : ℕ) := Fin n → Finset (Fin m)

/-- A valuation profile assigns a bundle valuation to each bidder. -/
abbrev ValProfile (n m : ℕ) := Fin n → Finset (Fin m) → ℝ

/-- An allocation is valid if distinct bidders receive disjoint bundles. -/
def ValidAlloc {n m : ℕ} (A : Allocation n m) : Prop :=
  ∀ i j : Fin n, i ≠ j → Disjoint (A i) (A j)

/-- A single bidder's valuation is normalized, monotone, and subadditive. -/
def IsSubadditive {m : ℕ} (u : Finset (Fin m) → ℝ) : Prop :=
  u ∅ = 0 ∧
  (∀ S T : Finset (Fin m), S ⊆ T → u S ≤ u T) ∧
  (∀ S T : Finset (Fin m), u (S ∪ T) ≤ u S + u T)

/-- Every bidder in the profile has a normalized, monotone, subadditive valuation. -/
def AllSubadditive {n m : ℕ} (v : ValProfile n m) : Prop :=
  ∀ i : Fin n, IsSubadditive (v i)

/-- Social welfare achieved by allocation `A` under valuation profile `v`. -/
def welfare {n m : ℕ} (v : ValProfile n m) (A : Allocation n m) : ℝ :=
  ∑ i : Fin n, v i (A i)

/-- Optimal social welfare over all valid allocations. -/
noncomputable def optWelfare {n m : ℕ} (v : ValProfile n m) : ℝ :=
  letI : DecidablePred (ValidAlloc (n := n) (m := m)) := Classical.decPred _
  Finset.univ.sup'
    ⟨⟨fun _ => ∅, fun _ _ _ => Finset.disjoint_empty_left _⟩, Finset.mem_univ _⟩
    (fun A : {A : Allocation n m // ValidAlloc A} => welfare v A.1)

/-- A deterministic combinatorial auction mechanism maps a reported valuation profile to a valid
allocation and a payment vector. -/
structure Mechanism (n m : ℕ) where
  alloc : ValProfile n m → Allocation n m
  pay : ValProfile n m → Fin n → ℝ
  valid : ∀ v, ValidAlloc (alloc v)

/-- Dominant-strategy incentive compatibility (universal truthfulness): no bidder can increase
quasi-linear utility by misreporting their valuation. -/
def Truthful {n m : ℕ} (M : Mechanism n m) : Prop :=
  ∀ (v : ValProfile n m) (i : Fin n) (u' : Finset (Fin m) → ℝ),
    v i (M.alloc (Function.update v i u') i) - M.pay (Function.update v i u') i ≤
      v i (M.alloc v i) - M.pay v i

/-- Individual rationality and nonnegative payments on all subadditive profiles. -/
def IndividuallyRational {n m : ℕ} (M : Mechanism n m) : Prop :=
  ∀ (v : ValProfile n m), AllSubadditive v → ∀ i : Fin n,
    0 ≤ M.pay v i ∧ M.pay v i ≤ v i (M.alloc v i)

/-- A mechanism uses at most `q` non-adaptive value queries per bidder if its outcome depends
only on the bidders' valuations on a fixed family `Q` of at most `q` bundles. -/
def UsesValueQueries {n m : ℕ} (M : Mechanism n m) (q : ℕ) : Prop :=
  ∃ Q : Finset (Finset (Fin m)), Q.card ≤ q ∧
    ∀ v v' : ValProfile n m,
      (∀ i : Fin n, ∀ S ∈ Q, v i S = v' i S) →
        M.alloc v = M.alloc v' ∧ M.pay v = M.pay v'

/-- For every `n` and `m`, there exists a deterministic, universally truthful, individually
rational combinatorial auction mechanism using at most `m + 2` value queries per bidder that
achieves both a `2 * √m` and an `n` welfare approximation for all subadditive valuation profiles. -/
theorem main :
    ∀ n m : ℕ, ∃ M : Mechanism n m,
      Truthful M ∧
      IndividuallyRational M ∧
      UsesValueQueries M (m + 2) ∧
      ∀ v : ValProfile n m, AllSubadditive v →
        optWelfare v ≤ 2 * Real.sqrt (m : ℝ) * welfare v (M.alloc v) ∧
        optWelfare v ≤ (n : ℝ) * welfare v (M.alloc v) := by
  sorry

end OMA.S_g_truthful_auction_subadditive_constant
