import Mathlib

/-!
# Connected sums in dimension 4: the relation X # (S² × S²) = X # CP² # (-CP²) seen on intersection forms

Source: https://mathoverflow.net/questions/93512
Credit: @Kay0k1

The post asks what is known about the commutative monoid of closed connected oriented smooth n-manifolds under connected
sum for n at least 4, which relations hold in it, and what its group completion looks like.  For n = 4 the intersection
form sends this monoid to the monoid of integral symmetric bilinear forms under orthogonal direct sum, and main works
with these forms.

* A form is an integer valued function B of two arguments on an abelian group.  IsoForm B C says that the two forms are
  isomorphic, and osum B C is the orthogonal direct sum.
* hyp is the form of S² × S², pm is the form of CP² # (-CP²), and pos is the form of CP².

main states: for a symmetric bilinear form B, the sums of B with hyp and of B with pm are isomorphic if and only if B is
odd; so the forms of CP² # (S² × S²) and of CP² # CP² # (-CP²) are isomorphic, while hyp and pm are not.  The last part
is about any commutative monoid with a + c = b + c and a different from b: it is not free, and a and b have the same
image under every additive map to an abelian group, so also in the group completion.
-/

namespace OMA.S_mo_93512

/-- The forms B and C are isomorphic. -/
def IsoForm {M N : Type} [AddCommGroup M] [AddCommGroup N] (B : M → M → ℤ) (C : N → N → ℤ) : Prop :=
  ∃ e : M ≃+ N, ∀ x y, C (e x) (e y) = B x y

/-- The orthogonal direct sum of two forms. -/
def osum {M N : Type} (B : M → M → ℤ) (C : N → N → ℤ) : M × N → M × N → ℤ :=
  fun x y => B x.1 y.1 + C x.2 y.2

/-- The hyperbolic plane, the intersection form of S² × S². -/
def hyp : ℤ × ℤ → ℤ × ℤ → ℤ := fun x y => x.1 * y.2 + x.2 * y.1

/-- The form with diagonal 1, -1, the intersection form of CP² # (-CP²). -/
def pm : ℤ × ℤ → ℤ × ℤ → ℤ := fun x y => x.1 * y.1 - x.2 * y.2

/-- The form of rank one with value 1, the intersection form of CP². -/
def pos : ℤ → ℤ → ℤ := fun x y => x * y

theorem main :
    -- for a symmetric bilinear form B: B + hyp and B + pm are isomorphic exactly if B is odd
    (∀ (M : Type) [AddCommGroup M] (B : M →+ M →+ ℤ), (∀ x y, B x y = B y x) →
      (IsoForm (osum (fun x y => B x y) hyp) (osum (fun x y => B x y) pm) ↔ ∃ v, Odd (B v v))) ∧
    -- the forms of CP² # (S² × S²) and of CP² # CP² # (-CP²) are isomorphic
    IsoForm (osum pos hyp) (osum pos pm) ∧
    -- the forms of S² × S² and of CP² # (-CP²) are not isomorphic
    ¬ IsoForm hyp pm ∧
    -- a commutative monoid with such a relation is not free and does not embed into a group
    (∀ (S : Type) [AddCommMonoid S] (a b c : S), a + c = b + c → a ≠ b →
      (∀ ι : Type, IsEmpty (S ≃+ (ι →₀ ℕ))) ∧
      ∀ (G : Type) [AddCommGroup G] (f : S →+ G), f a = f b) := by
  sorry

end OMA.S_mo_93512
