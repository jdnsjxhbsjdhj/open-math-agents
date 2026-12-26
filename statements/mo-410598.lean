import Mathlib

/-!
# Secant varieties and the cosimplicial powers of a coordinate ring

Source: https://mathoverflow.net/questions/410598

The cone of a projective variety X over an algebraically closed field k is the zero locus of a homogeneous radical
ideal I and A = k[x_1, ..., x_n] / I is its coordinate ring. The r fold join of X is Proj of the r-th tensor power
of A, and X → J(X, ..., X) → P^{n-1} corresponds to the ring map `coadd` that sends x_i to the sum of the r copies
of x_i.

* The kernel of `coadd` is the homogeneous vanishing ideal of the cone over the secant variety σ_r(X), the set of sums
  of r points of the cone of X.
* The degeneracies (insertion of the vertex of the cone in one factor) are compatible with `coadd`, which gives
  σ_r(X) ⊆ σ_{r+1}(X).
* The tensor powers form the cosimplicial object of k → A of the Stacks project tag 023F. Its alternating coboundary
  complex, augmented by k in degree zero, is exact for every X. So the cohomology of that object does not
  depend on X: the secant varieties are seen by `coadd` and not by the cohomology of the cosimplicial module.
-/

namespace OMA.S_mo_410598

open MvPolynomial PiTensorProduct
open scoped TensorProduct

variable {k : Type} [Field k] {n : ℕ}

/-- A homogeneous ideal: it contains the homogeneous components of its elements. -/
def Homog (I : Ideal (MvPolynomial (Fin n) k)) : Prop := ∀ f ∈ I, ∀ d, homogeneousComponent d f ∈ I

/-- The coordinate ring of the cone. -/
abbrev Coord (I : Ideal (MvPolynomial (Fin n) k)) := MvPolynomial (Fin n) k ⧸ I

/-- The coordinate ring of the `r` fold join. -/
abbrev TPow (I : Ideal (MvPolynomial (Fin n) k)) (r : ℕ) := ⨂[k] _ : Fin r, Coord I

/-- The comorphism of the addition map from the `r` fold product of the cone. -/
noncomputable def coadd (I : Ideal (MvPolynomial (Fin n) k)) (r : ℕ) :
    MvPolynomial (Fin n) k →ₐ[k] TPow I r :=
  aeval fun i => ∑ j : Fin r, singleAlgHom (R := k) (A := fun _ : Fin r => Coord I) j (Ideal.Quotient.mk I (X i))

/-- The cone over the `r`-th secant variety before closure: sums of `r` points of the cone. -/
def secantCone (I : Ideal (MvPolynomial (Fin n) k)) (r : ℕ) : Set (Fin n → k) :=
  {v | ∃ p : Fin r → Fin n → k, (∀ j, p j ∈ zeroLocus k I) ∧ v = ∑ j, p j}

/-- The coface `a_1 ⊗ ... ⊗ a_r ↦ a_1 ⊗ ... ⊗ 1 ⊗ ... ⊗ a_r`, with `1` at the position `i`. -/
noncomputable def coface (I : Ideal (MvPolynomial (Fin n) k)) (r : ℕ) (i : Fin (r + 1)) :
    TPow I r →ₗ[k] TPow I (r + 1) :=
  lift
    { toFun := fun a => tprod k (i.insertNth (1 : Coord I) a : Fin (r + 1) → Coord I)
      map_update_add' := by
        intro inst a j x y
        obtain rfl : inst = instDecidableEqFin r := Subsingleton.elim _ _
        have h : ∀ z, (i.insertNth (1 : Coord I) (Function.update a j z) : Fin (r + 1) → Coord I) =
            Function.update (i.insertNth (1 : Coord I) a : Fin (r + 1) → Coord I) (i.succAbove j) z := by
          intro z
          exact Fin.insertNth_update (α := fun _ => Coord I) i 1 j z a
        simp only [h, MultilinearMap.map_update_add]
      map_update_smul' := by
        intro inst a j c x
        obtain rfl : inst = instDecidableEqFin r := Subsingleton.elim _ _
        have h : ∀ z, (i.insertNth (1 : Coord I) (Function.update a j z) : Fin (r + 1) → Coord I) =
            Function.update (i.insertNth (1 : Coord I) a : Fin (r + 1) → Coord I) (i.succAbove j) z := by
          intro z
          exact Fin.insertNth_update (α := fun _ => Coord I) i 1 j z a
        simp only [h, MultilinearMap.map_update_smul] }

noncomputable def coboundary (I : Ideal (MvPolynomial (Fin n) k)) (r : ℕ) : TPow I r →ₗ[k] TPow I (r + 1) :=
  ∑ i : Fin (r + 1), (-1 : k) ^ (i : ℕ) • coface I r i

theorem main : ∀ (k : Type) [Field k] [IsAlgClosed k] (n : ℕ) (I : Ideal (MvPolynomial (Fin n) k)),
    I.IsRadical → Homog I → I ≠ ⊤ →
    (∀ r, RingHom.ker (coadd I r) = vanishingIdeal k (secantCone I r)) ∧
    (∀ r, Homog (RingHom.ker (coadd I r))) ∧
    (∀ r, secantCone I r ⊆ secantCone I (r + 1) ∧ RingHom.ker (coadd I (r + 1)) ≤ RingHom.ker (coadd I r)) ∧
    (Function.Injective (coboundary I 0) ∧
      ∀ r, Function.Exact (coboundary I r) (coboundary I (r + 1))) := by
  sorry

end OMA.S_mo_410598
