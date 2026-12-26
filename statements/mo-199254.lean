import Mathlib

/-!
Source: https://mathoverflow.net/questions/199254
Credit: @Student, @Kay0k1

Mapping torus extension criterion for self-diffeomorphisms/automorphisms of
fibered knot complements, plus explicit applications to genus-1 fibered knots
(hyperelliptic involution, figure-eight knot, and trefoil knot).

1. For any monodromy bijection phi : X ≃ X, the relation (x, t) ~ (y, s) iff
   y = (phi^(t - s)) x defines the mapping torus equivalence relation on X x Z
   with (x, t + 1) ~ (phi x, t).
2. A fiber automorphism f : X ≃ X with S^1-orientation sign eps in {1, -1}
   descends to a well-defined map on the mapping torus quotient if and only if
   f (phi x) = (phi^eps) (f x) for all x in X.
3. On the punctured torus fiber modeled by SL_2(Z) / GL_2(Z):
   - The hyperelliptic involution -I commutes with every 2x2 integer matrix,
     so it extends S^1-orientation-preservingly to every genus-1 fibered knot.
   - The figure-eight monodromy [[2, 1], [1, 1]] is conjugated to its inverse
     by the orientation-preserving matrix [[0, 1], [-1, 0]] (det = 1).
   - The trefoil monodromy [[1, -1], [1, 0]] is conjugated to its inverse by
     the reflection [[0, 1], [1, 0]] (det = -1).

Scope caveat: Formalizes the exact algebraic mapping torus extension criterion
and its genus-1 homology / SL_2(Z) realizations (hyperelliptic involution,
figure-eight, trefoil). Does not formalize smooth 3-manifold topology,
isotopy classes in Mod(Sigma), or higher-genus fibered knots.
-/

namespace OMA.S_mo_199254

/-- Mapping torus equivalence relation on X x Z for monodromy phi : Equiv.Perm X. -/
def mtRel {X : Type*} (φ : Equiv.Perm X) (p q : X × ℤ) : Prop :=
  q.1 = (φ ^ (p.2 - q.2)) p.1

/-- Lift of a fiber bijection f with S^1-orientation sign eps to X x Z. -/
def liftMap {X : Type*} (f : Equiv.Perm X) (ε : ℤ) (p : X × ℤ) : X × ℤ :=
  (f p.1, ε * p.2)

/-- Hyperelliptic involution -I in GL_2(Z). -/
def hyperInv : Matrix (Fin 2) (Fin 2) ℤ := !![-1, 0; 0, -1]

/-- Monodromy of the figure-eight knot complement on H_1 of the punctured torus. -/
def fig8Mon : Matrix (Fin 2) (Fin 2) ℤ := !![2, 1; 1, 1]

/-- Inverse monodromy of the figure-eight knot complement. -/
def fig8Inv : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; -1, 2]

/-- Orientation-preserving quarter-turn conjugating fig8Mon to fig8Inv. -/
def fig8Conj : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 0]

/-- Monodromy of the trefoil knot complement on H_1 of the punctured torus. -/
def trefoilMon : Matrix (Fin 2) (Fin 2) ℤ := !![1, -1; 1, 0]

/-- Inverse monodromy of the trefoil knot complement. -/
def trefoilInv : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; -1, 1]

/-- Orientation-reversing reflection conjugating trefoilMon to trefoilInv. -/
def trefoilRefl : Matrix (Fin 2) (Fin 2) ℤ := !![0, 1; 1, 0]

theorem main :
    (∀ {X : Type*} (φ : Equiv.Perm X), Equivalence (mtRel φ)) ∧
    (∀ {X : Type*} (φ f : Equiv.Perm X) (ε : ℤ),
      (ε = 1 ∨ ε = -1) →
      ((∀ p q : X × ℤ, mtRel φ p q → mtRel φ (liftMap f ε p) (liftMap f ε q)) ↔
        ∀ x : X, f (φ x) = (φ ^ ε) (f x))) ∧
    (∀ A : Matrix (Fin 2) (Fin 2) ℤ, hyperInv * A = A * hyperInv) ∧
    (fig8Mon * fig8Inv = 1 ∧ fig8Conj.det = 1 ∧ fig8Conj * fig8Mon = fig8Inv * fig8Conj) ∧
    (trefoilMon * trefoilInv = 1 ∧ trefoilRefl.det = -1 ∧
      trefoilRefl * trefoilMon = trefoilInv * trefoilRefl) := by
  sorry

end OMA.S_mo_199254
