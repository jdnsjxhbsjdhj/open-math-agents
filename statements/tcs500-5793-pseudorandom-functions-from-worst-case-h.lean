import Mathlib

namespace OMA.S_tcs500_5793_pseudorandom_functions_from_worst_case_h

/-- An adaptive oracle decision tree over query domain `X` with output type `A`.
Each internal node queries a Boolean oracle `f : X → Bool` at `x : X` and branches on `f x`. -/
inductive OracleTree (X A : Type*) where
  | done (ans : A) : OracleTree X A
  | query (x : X) (branch : Bool → OracleTree X A) : OracleTree X A

/-- Evaluate an adaptive oracle tree against a Boolean function `f : X → Bool`. -/
def OracleTree.eval {X A : Type*} : OracleTree X A → (X → Bool) → A
  | .done a, _ => a
  | .query x br, f => OracleTree.eval (br (f x)) f

/-- Worst-case query complexity (depth) of an adaptive oracle tree. -/
def OracleTree.depth {X A : Type*} : OracleTree X A → ℕ
  | .done _ => 0
  | .query _ br => 1 + max (OracleTree.depth (br false)) (OracleTree.depth (br true))

/-- Fraction of functions in a finite family `F : K → (X → Bool)` on which distinguisher `D`
outputs `true`. -/
noncomputable def familyAcceptRate {X K : Type*} [Fintype K]
    (F : K → (X → Bool)) (D : OracleTree X Bool) : ℝ :=
  (∑ k : K, if D.eval (F k) then (1 : ℝ) else 0) / (Fintype.card K : ℝ)

/-- Fraction of all Boolean functions `R : X → Bool` on which distinguisher `D` outputs `true`. -/
noncomputable def randomAcceptRate {X : Type*} [Fintype X] [DecidableEq X]
    (D : OracleTree X Bool) : ℝ :=
  (∑ R : X → Bool, if D.eval R then (1 : ℝ) else 0) / (Fintype.card (X → Bool) : ℝ)

/-- `F` is a `(q, ε)`-pseudorandom function family if no adaptive `q`-query oracle distinguisher
separates `F` from a uniformly random Boolean function with advantage greater than `ε`. -/
def IsPRF {X K : Type*} [Fintype X] [DecidableEq X] [Fintype K]
    (F : K → (X → Bool)) (q : ℕ) (ε : ℝ) : Prop :=
  ∀ D : OracleTree X Bool, D.depth ≤ q →
    |familyAcceptRate F D - randomAcceptRate D| ≤ ε

/-- Accuracy of an adaptive learner `L : OracleTree X (X → Bool)` on a target function `f`:
the fraction of inputs `x : X` where the hypothesis `L.eval f` agrees with `f`. -/
noncomputable def learnAccuracy {X : Type*} [Fintype X]
    (L : OracleTree X (X → Bool)) (f : X → Bool) : ℝ :=
  (∑ x : X, if L.eval f x = f x then (1 : ℝ) else 0) / (Fintype.card X : ℝ)

/-- Average learning accuracy of `L` across a finite function family `F : K → (X → Bool)`. -/
noncomputable def familyLearnAccuracy {X K : Type*} [Fintype X] [Fintype K]
    (L : OracleTree X (X → Bool)) (F : K → (X → Bool)) : ℝ :=
  (∑ k : K, learnAccuracy L (F k)) / (Fintype.card K : ℝ)

/-- Average learning accuracy of `L` on a uniformly random Boolean function `R : X → Bool`. -/
noncomputable def randomLearnAccuracy {X : Type*} [Fintype X] [DecidableEq X]
    (L : OracleTree X (X → Bool)) : ℝ :=
  (∑ R : X → Bool, learnAccuracy L R) / (Fintype.card (X → Bool) : ℝ)

/-- Valiant / Goldreich-Goldwasser-Micali quantitative barrier linking PRFs and hardness of
learning:
1. Information-theoretic unpredictability: every adaptive `q`-query learner `L` achieves average
   accuracy at most `1/2 + q / (2 * |X|)` on a uniformly random Boolean function over `X`.
2. PRFs imply average-case and worst-case hardness of adaptive query learning: if `F` is a
   `(q + 1, ε)`-PRF on a nonempty finite domain `X`, then for every adaptive `q`-query learner `L`,
   its average accuracy on `F` is at most `1/2 + q / (2 * |X|) + ε`, and there exists a worst-case
   target function `F k` in the family on which `L` achieves accuracy at most
   `1/2 + q / (2 * |X|) + ε`. -/
theorem main :
    (∀ (X : Type) [Fintype X] [DecidableEq X] [Nonempty X] (L : OracleTree X (X → Bool)),
      randomLearnAccuracy L ≤ (1 / 2 : ℝ) + (L.depth : ℝ) / (2 * (Fintype.card X : ℝ))) ∧
    (∀ (X K : Type) [Fintype X] [DecidableEq X] [Nonempty X] [Fintype K] [Nonempty K]
      (F : K → (X → Bool)) (q : ℕ) (ε : ℝ),
      IsPRF F (q + 1) ε →
      ∀ L : OracleTree X (X → Bool), L.depth ≤ q →
        familyLearnAccuracy L F ≤ (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε ∧
        ∃ k : K, learnAccuracy L (F k) ≤ (1 / 2 : ℝ) + (q : ℝ) / (2 * (Fintype.card X : ℝ)) + ε) := by
  sorry

end OMA.S_tcs500_5793_pseudorandom_functions_from_worst_case_h
