import Mathlib

/-!
# The Grothendieck-Witt ring for some fields, or the stable motivic stem of degree zero

Source: https://mathoverflow.net/questions/364165
Credit: @Kay0k1

The post asks for concrete computational results of stable motivic homotopy theory, with an interest in results of arithmetical
nature.  A basic one is the theorem of Morel: over a perfect field k the endomorphism ring of the motivic sphere spectrum is
the Grothendieck-Witt ring GW(k).  It has generators ⟨a⟩ for a in kˣ, with ⟨a⟩⟨b⟩ = ⟨ab⟩, and the relations

* ⟨a b²⟩ = ⟨a⟩,
* ⟨a⟩ + ⟨-a⟩ = ⟨1⟩ + ⟨-1⟩,
* ⟨a⟩ + ⟨b⟩ = ⟨a + b⟩ + ⟨(a + b) a b⟩ if a + b is not zero.

main starts with this presentation and computes the ring for three kinds of fields.

(1) If each element of kˣ is a square, for example if k is algebraically closed, then GW(k) is the ring of integers.
(2) If k is an ordered field in which each positive element is a square, for example the real numbers, then the rank and the
    signature embed GW(k) in ℤ × ℤ, and the image consists of the pairs of integers of equal parity.
(3) If k is a finite field of odd characteristic, then the rank and the map that takes ⟨a⟩ to 1 if a is a square and
    to -1 if not embed GW(k) in ℤ × ℤ/4, and the image consists of the pairs (r, r + 2 n).  So GW(k) has the additive group
    ℤ × ℤ/2.

The theorem of Morel is not part of the statement.
-/

namespace OMA.S_mo_364165

/-- The relations of the Grothendieck-Witt ring, in the group ring of kˣ. -/
def relations (k : Type) [Field k] : Set (MonoidAlgebra ℤ kˣ) :=
  {x | ∃ a b : kˣ, x = MonoidAlgebra.of ℤ kˣ (a * b ^ 2) - MonoidAlgebra.of ℤ kˣ a} ∪
  {x | ∃ a : kˣ, x = MonoidAlgebra.of ℤ kˣ a + MonoidAlgebra.of ℤ kˣ (-a) -
    (MonoidAlgebra.of ℤ kˣ 1 + MonoidAlgebra.of ℤ kˣ (-1))} ∪
  {x | ∃ a b c : kˣ, (c : k) = a + b ∧ x = MonoidAlgebra.of ℤ kˣ a + MonoidAlgebra.of ℤ kˣ b -
    (MonoidAlgebra.of ℤ kˣ c + MonoidAlgebra.of ℤ kˣ (c * a * b))}

/-- The Grothendieck-Witt ring of a field. -/
def GW (k : Type) [Field k] : Type :=
  MonoidAlgebra ℤ kˣ ⧸ Ideal.span (relations k)

noncomputable instance (k : Type) [Field k] : CommRing (GW k) :=
  inferInstanceAs (CommRing (MonoidAlgebra ℤ kˣ ⧸ Ideal.span (relations k)))

/-- The class ⟨a⟩ of the form a x². -/
noncomputable def form {k : Type} [Field k] (a : kˣ) : GW k :=
  Ideal.Quotient.mk (Ideal.span (relations k)) (MonoidAlgebra.of ℤ kˣ a)

theorem main :
    -- (1)
    (∀ (k : Type) [Field k], (∀ a : kˣ, IsSquare a) →
      ∃ e : GW k ≃+* ℤ, ∀ a : kˣ, e (form a) = 1) ∧
    -- (2)
    (∀ (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k], (∀ a : k, 0 < a → IsSquare a) →
      ∃ f : GW k →+* ℤ × ℤ, Function.Injective f ∧
        (∀ a : kˣ, (0 < (a : k) → f (form a) = (1, 1)) ∧ ((a : k) < 0 → f (form a) = (1, -1))) ∧
        ∀ x : ℤ × ℤ, x ∈ Set.range f ↔ ∃ n : ℤ, x.2 = x.1 + 2 * n) ∧
    -- (3)
    (∀ (k : Type) [Field k] [Finite k], ringChar k ≠ 2 →
      (∃ f : GW k →+* ℤ × ZMod 4, Function.Injective f ∧
        (∀ a : kˣ, (IsSquare a → f (form a) = (1, 1)) ∧ (¬ IsSquare a → f (form a) = (1, -1))) ∧
        ∀ x : ℤ × ZMod 4, x ∈ Set.range f ↔ ∃ n : ZMod 4, x.2 = x.1 + 2 * n) ∧
      Nonempty (GW k ≃+ ℤ × ZMod 2)) := by
  sorry

end OMA.S_mo_364165
