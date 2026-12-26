import Mathlib

/-!
# Free algebras separate Hochschild from cyclic homology in degree one

Source: https://mathoverflow.net/questions/319053

Hochschild and cyclic homology of an algebra A agree in degree zero, both being A/[A,A]. The
first question of the post is how one should have known that the left derived functor of
abelianization on algebras in characteristic zero is cyclic and not Hochschild homology. A left
derived functor vanishes in positive degrees on free algebras, which are cofibrant, so this is
the test to apply.

HH1 is the first homology of the Hochschild complex, and HC1 is the first homology of the
Connes complex of cyclic coinvariants. main: over a field of characteristic zero HC1 vanishes for
every free algebra, while HH1 is nonzero for every free algebra on a nonempty set. Over a field
of positive characteristic HC1 is nonzero for the free algebra on one generator, so the
assumption on the characteristic is needed.

Scope: degree one only. The derived functor itself and the later questions are not formalized.
-/

namespace OMA.S_mo_319053

open TensorProduct

section
variable (k A : Type) [Field k] [Ring A] [Algebra k A]

/-- The differential `a ⊗ b ↦ ab - ba`. -/
noncomputable def b1 : A ⊗[k] A →ₗ[k] A :=
  LinearMap.mul' k A - LinearMap.mul' k A ∘ₗ (TensorProduct.comm k A A).toLinearMap

/-- Hochschild boundaries, spanned by `ab ⊗ c - a ⊗ bc + ca ⊗ b`. -/
def hochB : Submodule k (A ⊗[k] A) :=
  Submodule.span k {t | ∃ a b c : A, t = (a * b) ⊗ₜ c - a ⊗ₜ (b * c) + (c * a) ⊗ₜ b}

/-- The kernel of the projection to cyclic coinvariants, spanned by `a ⊗ b + b ⊗ a`. -/
def cyc : Submodule k (A ⊗[k] A) :=
  Submodule.span k {t | ∃ a b : A, t = a ⊗ₜ b + b ⊗ₜ a}

/-- First Hochschild homology. -/
abbrev HH1 : Type :=
  LinearMap.ker (b1 k A) ⧸ (hochB k A).comap (LinearMap.ker (b1 k A)).subtype

/-- First cyclic homology, from the Connes complex. -/
abbrev HC1 : Type :=
  LinearMap.ker (b1 k A) ⧸ (hochB k A ⊔ cyc k A).comap (LinearMap.ker (b1 k A)).subtype

end

theorem main :
    (∀ (k A : Type) [Field k] [Ring A] [Algebra k A],
      hochB k A ⊔ cyc k A ≤ LinearMap.ker (b1 k A)) ∧
    (∀ (k X : Type) [Field k] [CharZero k], Subsingleton (HC1 k (FreeAlgebra k X))) ∧
    (∀ (k X : Type) [Field k] [Nonempty X], Nontrivial (HH1 k (FreeAlgebra k X))) ∧
    (∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k] [CharP k p],
      Nontrivial (HC1 k (FreeAlgebra k Unit))) := by
  sorry

end OMA.S_mo_319053
