/-
Normalization and reduction of quotient stacks: G-equivariance of integralClosure and nilradical

Source: https://mathoverflow.net/questions/137216
Given a Deligne–Mumford quotient stack [X / G] of a (not necessarily reduced
or irreducible) scheme X by an algebraic group G, the question asks whether its
normalization is the quotient stack [X' / G], where X' → X is the normalization
of X. A comment notes that formation of normalization (for the underlying
reduced structure) commutes with smooth base change.

We formalize the exact commutative-algebraic equivariance and functoriality
theorems behind [X' / G] and [X_red / G]:
1. G-equivariance of the reduced structure A_red = A / nilradical(A):
   For ANY commutative ring R, R-algebra A, and group action ρ : G →* (A ≃ₐ[R] A):
   - Every g : G preserves nilradical A (x ∈ nilradical A ↔ ρ g x ∈ nilradical A);
   - ρ induces a canonical group homomorphism ρ_red : G →* ((A ⧸ nilradical A) ≃ₐ[R] (A ⧸ nilradical A))
     commuting with the quotient map Ideal.Quotient.mkₐ R (nilradical A)!
   - Moreover, A ⧸ nilradical A is reduced (IsReduced (A ⧸ nilradical A)).
2. G-equivariance and functoriality of the integral closure (affine normalization):
   For ANY commutative ring R, R-algebra A, and group action ρ : G →* (A ≃ₐ[R] A):
   - Every g : G preserves integralClosure R A (x ∈ integralClosure R A ↔ ρ g x ∈ integralClosure R A);
   - ρ induces a canonical group homomorphism ρ_norm : G →* (integralClosure R A ≃ₐ[R] integralClosure R A)
     commuting with the normalization inclusion (integralClosure R A).val!
   - If A is reduced (IsReduced A), then integralClosure R A is reduced;
   - Functoriality along any R-algebra map f : A →ₐ[R] B: x ∈ integralClosure R A → f x ∈ integralClosure R B.

Not formalized: descending normalization along smooth atlases of arbitrary
Deligne–Mumford quotient stacks [X / G] or algebraic spaces.

Conventions: Explicit universes u, v, w; normalization via integralClosure;
reduction via nilradical.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_137216

universe u v w

theorem main : (∀ (R : Type u) [CommRing R] (A : Type v) [CommRing A] [Algebra R A] (G : Type w) [Group G] (ρ : G →* (A ≃ₐ[R] A)), (∀ (g : G) (x : A), x ∈ nilradical A ↔ ρ g x ∈ nilradical A) ∧ IsReduced (A ⧸ nilradical A) ∧ ∃ ρred : G →* ((A ⧸ nilradical A) ≃ₐ[R] (A ⧸ nilradical A)), ∀ (g : G) (x : A), ρred g (Ideal.Quotient.mk (nilradical A) x) = Ideal.Quotient.mk (nilradical A) (ρ g x)) ∧ (∀ (R : Type u) [CommRing R] (A : Type v) [CommRing A] [Algebra R A] (G : Type w) [Group G] (ρ : G →* (A ≃ₐ[R] A)), (∀ (g : G) (x : A), x ∈ integralClosure R A ↔ ρ g x ∈ integralClosure R A) ∧ (IsReduced A → IsReduced (integralClosure R A)) ∧ ∃ ρnorm : G →* ((integralClosure R A) ≃ₐ[R] (integralClosure R A)), ∀ (g : G) (x : integralClosure R A), (ρnorm g x).val = ρ g x.val) ∧ (∀ (R : Type u) [CommRing R] (A B : Type v) [CommRing A] [Algebra R A] [CommRing B] [Algebra R B] (f : A →ₐ[R] B) (x : A), x ∈ integralClosure R A → f x ∈ integralClosure R B) := by sorry

end OMA.S_mo_137216
