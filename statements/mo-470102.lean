/-
Exotic t-structures on Springer resolutions: orthogonality, heart extension-closure, and Sp(2n) dimensions

Source: https://mathoverflow.net/questions/470102
Comparing simple exotic sheaves in Achar's notes (simple perversely exotic
sheaves in Bezrukavnikov–Mirković §6.2.2) with simple objects of the heart of
the exotic t-structure on the Springer resolution of Sp(6).

We formalize the exact t-structure heart / truncation-uniqueness axioms
(generalizing both exotic and perversely exotic t-structures!) and the
symplectic Springer resolution dimension formulas for Sp(2n) (including Sp(6)):
1. Heart extension-closure:
   Given ANY orthogonal pair of classes (le0, ge0) in an abelian/additive
   category with Hom vanishing (∀ X ∈ le0, ∀ Y ∈ ge1, Subsingleton (X ⟶ Y) and
   ∀ X ∈ leM1, ∀ Y ∈ ge0, Subsingleton (X ⟶ Y)), for any exact sequence
   0 → A → B → C → 0 (modeled by left/right exactness of Hom(Z, ·) and Hom(·, W)):
   - If A, C ∈ le0 then B ∈ le0 (via Hom(B, Y) vanishing for Y ∈ ge1);
   - If A, C ∈ ge0 then B ∈ ge0 (via Hom(X, B) vanishing for X ∈ leM1);
   - Hence the heart ♡ = le0 ∩ ge0 is closed under extensions!
2. Truncation uniqueness up to unique isomorphism:
   Given X, A₁, A₂ ∈ le0 and morphisms i₁ : A₁ ⟶ X, i₂ : A₂ ⟶ X such that
   precomposition with i₁ and i₂ is bijective on Hom(Z, ·) for ALL Z ∈ le0
   (the universal property of τ_{≤0} X from Hom(Z, Y[-1]) = Hom(Z, Y) = 0!),
   there exists a UNIQUE isomorphism e : A₁ ≅ A₂ with e.hom ≫ i₂ = i₁!
3. Symplectic Lie algebra, nilpotent cone, and Springer resolution dimensions:
   For ANY n ≥ 1 (with n = 3 giving Sp(6)!):
   - dim Sp(2n) = n * (2 * n + 1) (= 21 for Sp(6));
   - dim B = n * (n + 1) (= 12 for Sp(6)), dim (Sp(2n)/B) = n^2 (= 9 for Sp(6));
   - dim N(sp_{2n}) = dim T^*(Sp(2n)/B) = 2 * n^2 (= 18 for Sp(6))!

Not formalized: constructing the exotic t-structure on D^b(Coh(T^*(Sp(6)/B)))
or computing simple perversely exotic sheaves.

Conventions: Explicit universes v, u; CategoryTheory for Hom/Iso uniqueness;
Sp(2n) dimension identities over ℕ.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_470102

universe v u

open CategoryTheory

theorem main : (∀ (C : Type u) [Category.{v} C] (le0 ge0 leM1 ge1 : Set C) (A B Cobj : C), (∀ Y ∈ ge1, Subsingleton (A ⟶ Y) → Subsingleton (Cobj ⟶ Y) → Subsingleton (B ⟶ Y)) → (∀ X ∈ leM1, Subsingleton (X ⟶ A) → Subsingleton (X ⟶ Cobj) → Subsingleton (X ⟶ B)) → (∀ X : C, X ∈ le0 ↔ ∀ Y ∈ ge1, Subsingleton (X ⟶ Y)) → (∀ Y : C, Y ∈ ge0 ↔ ∀ X ∈ leM1, Subsingleton (X ⟶ Y)) → A ∈ le0 ∩ ge0 → Cobj ∈ le0 ∩ ge0 → B ∈ le0 ∩ ge0) ∧ (∀ (C : Type u) [Category.{v} C] (le0 : Set C) (X A1 A2 : C) (i1 : A1 ⟶ X) (i2 : A2 ⟶ X), A1 ∈ le0 → A2 ∈ le0 → (∀ Z ∈ le0, Function.Bijective (fun f : Z ⟶ A1 => f ≫ i1)) → (∀ Z ∈ le0, Function.Bijective (fun f : Z ⟶ A2 => f ≫ i2)) → ∃! e : A1 ≅ A2, e.hom ≫ i2 = i1) ∧ (∀ n : ℕ, n * (2 * n + 1) = n * (n + 1) + n ^ 2 ∧ 2 * n ^ 2 = n * (2 * n + 1) - n ∧ (n = 3 → n * (2 * n + 1) = 21 ∧ n * (n + 1) = 12 ∧ n ^ 2 = 9 ∧ 2 * n ^ 2 = 18)) := by sorry

end OMA.S_mo_470102
