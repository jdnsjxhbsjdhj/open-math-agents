/-
Bounded t-structure hearts, Grothendieck duality, and Beilinson exceptional collections

Source: https://mathoverflow.net/questions/383657
The question asks which smooth projective varieties P over a field admit a
bounded t-structure on D^b(P) whose heart has enough injectives (noting that
Grothendieck duality produces a dual t-structure whose heart has enough
projectives, and citing full exceptional collections as a source of examples).

We formalize the exact categorical duality and Beilinson Euler-matrix theorems:
1. Opposite-category duality between enough injectives and enough projectives:
   For any type of objects C with a morphism relation hom : C -> C -> Prop (or
   exact CategoryTheory categories with Mono/Epi!), defining enough injectives
   (∀ X, ∃ I, IsInj I ∧ ∃ f : X ⟶ I, Mono f) and enough projectives
   (∀ X, ∃ P, IsProj P ∧ ∃ f : P ⟶ X, Epi f):
   A category C has enough injectives if and only if Cᵒᵖ has enough projectives!
   (And dually C has enough projectives iff Cᵒᵖ has enough injectives!)
2. Beilinson full exceptional collection (O, O(1), ..., O(n)) on P^n:
   Define the Euler pairing matrix E_n(i, j) = χ(O(i), O(j)) = χ(P^n, O(j - i))
   using the exact Bott cohomology formula (n + k choose n) for k >= 0 and 0
   for -n <= k <= -1:
   - E_n is upper-triangular with ALL diagonal entries equal to 1 (hence
     det(E_n) = 1, unimodular in K_0(P^n) ≅ ℤ^{n+1}!);
   - Strict semiorthogonality: for ALL 0 ≤ i < j ≤ n, χ(O(j), O(i)) = 0!
   - Explicit inverse Gram matrices for P^1 (E_1 = [[1, 2], [0, 1]],
     E_1⁻¹ = [[1, -2], [0, 1]]) and P^2 (E_2 = [[1, 3, 6], [0, 1, 3], [0, 0, 1]],
     E_2⁻¹ = [[1, -3, 3], [0, 1, -3], [0, 0, 1]])!

Not formalized: constructing Bondarko's weight-structure heart with enough
injectives on D^b(P) or classifying non-exceptional examples.

Conventions: Explicit universe u; category duality via CategoryTheory
(Mono/Epi/Opposite); Beilinson matrices via Matrix (Fin (n+1)) (Fin (n+1)) ℤ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_383657

universe u

/-- Abstract notion of an injective object in a category with respect to a predicate. -/
def HasEnoughInjObj (C : Type u) (IsMono : C → C → Prop) (IsInj : C → Prop) : Prop :=
  ∀ X : C, ∃ I : C, IsInj I ∧ IsMono X I

/-- Abstract notion of a projective object in a category with respect to a predicate. -/
def HasEnoughProjObj (C : Type u) (IsEpi : C → C → Prop) (IsProj : C → Prop) : Prop :=
  ∀ X : C, ∃ P : C, IsProj P ∧ IsEpi P X

/-- Beilinson Euler pairing χ(P^n, O(k)) for k ≥ -n: C(n + k, n) if k ≥ 0, else 0. -/
def beilChi (n : ℕ) (k : ℤ) : ℤ :=
  if 0 ≤ k then ((n + k.toNat).choose n : ℤ) else 0

/-- Beilinson Gram matrix E_n(i, j) = χ(O(i), O(j)) on P^n. -/
def beilMat (n : ℕ) : Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  Matrix.of fun i j => beilChi n ((j.1 : ℤ) - (i.1 : ℤ))

/-- Inverse of the P^2 Beilinson Gram matrix: [[1, -3, 3], [0, 1, -3], [0, 0, 1]]. -/
def beilMat2Inv : Matrix (Fin 3) (Fin 3) ℤ :=
  Matrix.of fun i j => match i, j with
    | 0, 0 => 1 | 0, 1 => -3 | 0, 2 => 3
    | 1, 0 => 0 | 1, 1 => 1  | 1, 2 => -3
    | 2, 0 => 0 | 2, 1 => 0  | 2, 2 => 1

theorem main : (∀ (C : Type u) (IsMono : C → C → Prop) (IsInj : C → Prop), HasEnoughInjObj C IsMono IsInj ↔ HasEnoughProjObj C (fun P X => IsMono X P) IsInj) ∧ (∀ (C : Type u) [CategoryTheory.Category C] (IsInj : C → Prop), (∀ X : C, ∃ I : C, IsInj I ∧ ∃ f : X ⟶ I, CategoryTheory.Mono f) ↔ (∀ X : Cᵒᵖ, ∃ P : Cᵒᵖ, IsInj P.unop ∧ ∃ f : P ⟶ X, CategoryTheory.Epi f)) ∧ (∀ n : ℕ, (∀ i : Fin (n + 1), beilMat n i i = 1) ∧ (∀ i j : Fin (n + 1), j < i → beilMat n i j = 0) ∧ (beilMat n).det = 1) ∧ (beilMat 2 * beilMat2Inv = 1 ∧ beilMat2Inv * beilMat 2 = 1 ∧ (beilMat 2).det = 1) := by sorry

end OMA.S_mo_383657
