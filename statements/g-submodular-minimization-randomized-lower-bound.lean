import Mathlib

namespace OMA.S_g_submodular_minimization_randomized_lower_bound

/-- A set function `f : Finset (Fin n) → ℤ` is submodular if
`f (A ∪ B) + f (A ∩ B) ≤ f A + f B` for all subsets `A, B`. -/
def IsSubmodular {n : ℕ} (f : Finset (Fin n) → ℤ) : Prop :=
  ∀ A B : Finset (Fin n), f (A ∪ B) + f (A ∩ B) ≤ f A + f B

/-- `S` is a global minimizer of `f : Finset (Fin n) → ℤ`. -/
def IsMinimizer {n : ℕ} (f : Finset (Fin n) → ℤ) (S : Finset (Fin n)) : Prop :=
  ∀ T : Finset (Fin n), f S ≤ f T

/-- An adaptive deterministic value-query decision tree for submodular function minimization on `Fin n`. -/
inductive DecisionTree (n : ℕ) where
  | leaf : Finset (Fin n) → DecisionTree n
  | query : Finset (Fin n) → (ℤ → DecisionTree n) → DecisionTree n

/-- Bounded-depth predicate for a decision tree: every root-to-leaf path performs at most `q` value queries. -/
def DecisionTree.DepthLe {n : ℕ} : DecisionTree n → ℕ → Prop
  | .leaf _, _ => True
  | .query _ _, 0 => False
  | .query _ next, q + 1 => ∀ v : ℤ, (next v).DepthLe q

/-- Execution of an adaptive deterministic value-query decision tree against an oracle `f`. -/
def evalTree {n : ℕ} : DecisionTree n → (Finset (Fin n) → ℤ) → Finset (Fin n)
  | .leaf out, _ => out
  | .query S next, f => evalTree (next (f S)) f

/-- A randomized value-query algorithm of query budget `q` on ground set `Fin n`, represented
as a finite probability distribution over deterministic adaptive decision trees of depth `≤ q`. -/
structure RandAlg (n q : ℕ) where
  numBranches : ℕ
  weight : Fin numBranches → ℝ
  tree : Fin numBranches → DecisionTree n
  weight_nonneg : ∀ i, 0 ≤ weight i
  weight_sum : ∑ i, weight i = 1
  depth_le : ∀ i, (tree i).DepthLe q

/-- Probability that randomized algorithm `A` outputs a global minimizer of `f`. -/
noncomputable def successProb {n q : ℕ} (A : RandAlg n q) (f : Finset (Fin n) → ℤ) : ℝ :=
  ∑ i : Fin A.numBranches,
    @ite ℝ (IsMinimizer f (evalTree (A.tree i) f)) (Classical.propDecidable _) (A.weight i) 0

/-- Information-theoretic randomized value-query lower bounds for submodular function
minimization on `Fin n` via Yao's minimax principle and the submodular set-hiding family
`f_T(S) = 1_{[S ⊈ T]} + 1_{[T ⊈ S]}`:
any randomized `q`-query algorithm succeeding with probability `≥ p` on every submodular
function satisfies `p * C(n, k) ≤ 2^q` for all `k`, `p * 2^n ≤ (n + 1) * 2^q`, and
`p * 2^n ≤ 3^q` (yielding an `n - O(log n)` randomized query lower bound). -/
theorem main :
    ∀ (n q : ℕ) (p : ℝ) (A : RandAlg n q),
      (∀ f : Finset (Fin n) → ℤ, IsSubmodular f → p ≤ successProb A f) →
      (∀ k : ℕ, p * (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ q) ∧
      p * (2 : ℝ) ^ n ≤ ((n : ℝ) + 1) * (2 : ℝ) ^ q ∧
      p * (2 : ℝ) ^ n ≤ (3 : ℝ) ^ q := by
  sorry

end OMA.S_g_submodular_minimization_randomized_lower_bound
