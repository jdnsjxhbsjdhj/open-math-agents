import Mathlib

/-!
# The HKR tower never stabilises after finitely many steps, unless A is etale

Source: https://mathoverflow.net/questions/432638

Question 1 of the post: the cotangent complex L_A is the colimit of the augmentation ideals of Omega^n Sigma^n (A ⊗ A). Can the colimit stabilise after a finite
number of steps greater than one, and what does this say about A?

In characteristic zero Sigma^n (A ⊗ A) is the free graded commutative algebra Sym_A(L_A[n]) for n >= 1, so the comparison map from stage n to L_A is an
isomorphism iff the free algebra on L_A[n] has no part in symmetric degree two or more. This identification is quoted; the rest is proved. For L_A with homotopy given by finitely generated modules E
(sum over even degrees) and O (sum over odd degrees), as for A quasi-smooth over k with split cotangent complex, or for the fibre of L_A at a point,
the free algebra on L_A[n] is Sym(E) ⊗ Ext(O) for n even and Sym(O) ⊗ Ext(E) for n odd. `Stage n` says that this algebra is spanned by 1 and its generators.

1. Over a field, stage n is exact iff the graded space is zero or a line which is odd after the shift by n.

2. Hence the tower is stable from some finite stage on, or just exact at two consecutive stages, only if L_A = 0, and then it is exact at every stage. So the answer to Question 1 is no.

3. For A smooth over k (E is the module of differentials, O = 0) the tower stabilises after finitely many steps iff A is etale over k.

4. For the affine line exactly the odd stages are exact: stage one is exact (this is the HKR phenomenon of the post) but stage two is not. For a derived
self-intersection with L_A a line in degree one (E = 0, O = A) exactly the even stages are exact, so stage two can be exact when stage one is not.
-/

open TensorProduct

namespace OMA.S_mo_432638

/-- The free graded commutative algebra on E (even) and O (odd), as an A-module: Sym(E) ⊗ Ext(O). -/
abbrev Free (A E O : Type) [CommRing A] [AddCommGroup E] [Module A E] [AddCommGroup O] [Module A O] : Type :=
  SymmetricAlgebra A E ⊗[A] ExteriorAlgebra A O

/-- The free algebra is spanned by 1 and its generators: the augmentation ideal is E ⊕ O. -/
def Exact (A E O : Type) [CommRing A] [AddCommGroup E] [Module A E] [AddCommGroup O] [Module A O] : Prop :=
  Submodule.span A ({1 ⊗ₜ[A] 1} ∪ Set.range (fun e : E => SymmetricAlgebra.ι A E e ⊗ₜ[A] 1) ∪
    Set.range (fun o : O => 1 ⊗ₜ[A] ExteriorAlgebra.ι A o) : Set (Free A E O)) = ⊤

/-- The comparison map from stage n to the cotangent complex is an isomorphism. The shift by an odd n exchanges the parities. -/
def Stage (A E O : Type) [CommRing A] [AddCommGroup E] [Module A E] [AddCommGroup O] [Module A O] (n : ℕ) : Prop :=
  if Even n then Exact A E O else Exact A O E

theorem main :
    (∀ (K E O : Type) [Field K] [CharZero K] [AddCommGroup E] [Module K E] [Module.Finite K E] [AddCommGroup O] [Module K O] [Module.Finite K O] (n : ℕ),
      Stage K E O n ↔ (Even n ∧ Subsingleton E ∧ Module.finrank K O ≤ 1) ∨ (Odd n ∧ Subsingleton O ∧ Module.finrank K E ≤ 1)) ∧
    (∀ (A E O : Type) [CommRing A] [Algebra ℚ A] [AddCommGroup E] [Module A E] [Module.Finite A E] [AddCommGroup O] [Module A O] [Module.Finite A O],
      ((∃ N, ∀ n ≥ N, Stage A E O n) ↔ Subsingleton E ∧ Subsingleton O) ∧
      ((∃ n, Stage A E O n ∧ Stage A E O (n + 1)) ↔ Subsingleton E ∧ Subsingleton O) ∧
      (Subsingleton E ∧ Subsingleton O → ∀ n, Stage A E O n)) ∧
    (∀ (k A : Type) [Field k] [CharZero k] [CommRing A] [Algebra k A] [Algebra.Smooth k A],
      (∃ N, ∀ n ≥ N, Stage A (Ω[A⁄k]) PUnit n) ↔ Algebra.Etale k A) ∧
    (∀ (k : Type) [Field k] [CharZero k] (n : ℕ), Stage (Polynomial k) (Ω[(Polynomial k)⁄k]) PUnit n ↔ Odd n) ∧
    ∀ (A : Type) [CommRing A] [Nontrivial A] [Algebra ℚ A] (n : ℕ), Stage A PUnit A n ↔ Even n := by
  sorry

end OMA.S_mo_432638
