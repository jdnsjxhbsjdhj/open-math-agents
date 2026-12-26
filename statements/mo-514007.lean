import Mathlib

/-!
# The tree coding of hereditarily countable sets behind set theoretic counterparts

Source: https://mathoverflow.net/questions/514007
Credit: @Kay0k1

The post codes hereditarily countable sets by well founded trees of finite sequences,
T ↦ set of the codes of the subtrees T_a, and compares transitive models with the coded
ω-models.

1. Letting a range over all of N, as literally written, admits no solution at all
   (the empty subtree would have to be a member of itself).
2. Letting a range over the immediate successors of the root, the coding exists and is unique.
3. Its values are exactly the hereditarily countable sets.
4. Two trees code the same set exactly when they are bisimilar.
5. A family of trees closed under immediate subtrees codes a transitive set.
-/

namespace OMA.S_mo_514007

/-- No infinite branch. -/
def NoBranch (T : Set (List ℕ)) : Prop := ¬ ∃ f : ℕ → ℕ, ∀ n, (List.range n).map f ∈ T

/-- A well founded tree: has a root, closed under initial segments, no infinite branch. -/
def IsWfTree (T : Set (List ℕ)) : Prop :=
  [] ∈ T ∧ (∀ σ a, σ ++ [a] ∈ T → σ ∈ T) ∧ NoBranch T

/-- The subtree below the immediate successor a of the root. -/
def child (T : Set (List ℕ)) (a : ℕ) : Set (List ℕ) := {σ | a :: σ ∈ T}

/-- v is the set coding of the well founded trees. -/
def IsCoding (v : Set (List ℕ) → ZFSet.{0}) : Prop :=
  ∀ T, IsWfTree T → ∀ y, y ∈ v T ↔ ∃ a, [a] ∈ T ∧ v (child T a) = y

/-- Every set in the reflexive transitive membership closure of x is countable. -/
def HereditarilyCountable (x : ZFSet.{0}) : Prop :=
  ∀ y : ZFSet.{0}, Relation.ReflTransGen (fun a b : ZFSet.{0} => a ∈ b) y x →
    {z : ZFSet.{0} | z ∈ y}.Countable

/-- A bisimulation between two trees relating their roots. -/
def Bisimilar (T S : Set (List ℕ)) : Prop :=
  ∃ R : List ℕ → List ℕ → Prop, R [] [] ∧ ∀ σ τ, R σ τ →
    (∀ a, σ ++ [a] ∈ T → ∃ b, τ ++ [b] ∈ S ∧ R (σ ++ [a]) (τ ++ [b])) ∧
    (∀ b, τ ++ [b] ∈ S → ∃ a, σ ++ [a] ∈ T ∧ R (σ ++ [a]) (τ ++ [b]))

theorem main :
    (¬ ∃ v : Set (List ℕ) → ZFSet.{0},
        ∀ T, NoBranch T → v T = ZFSet.range (fun a : ℕ => v (child T a))) ∧
    (∃ v, IsCoding v) ∧
    (∀ v w, IsCoding v → IsCoding w → ∀ T, IsWfTree T → v T = w T) ∧
    (∀ v, IsCoding v →
      (∀ x, HereditarilyCountable x ↔ ∃ T, IsWfTree T ∧ v T = x) ∧
      (∀ T S, IsWfTree T → IsWfTree S → (v T = v S ↔ Bisimilar T S)) ∧
      (∀ A : Set (Set (List ℕ)), (∀ T ∈ A, IsWfTree T) →
        (∀ T ∈ A, ∀ a, [a] ∈ T → child T a ∈ A) →
        ∀ x ∈ v '' A, ∀ y ∈ x, y ∈ v '' A)) := by
  sorry

end OMA.S_mo_514007
