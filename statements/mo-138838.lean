import Mathlib

/-!
# The B-field as a class in H^2 with coefficients in R/Z: the torus case

Source: https://mathoverflow.net/questions/138838
Credit: @Kay0k1

For a torus T^d, which is a classifying space of the lattice Z^d, a B-field class is a group
2-cocycle on Z^d with values in R/Z modulo coboundaries.
-/

namespace OMA.S_mo_138838

abbrev Lattice (d : ℕ) := Fin d → ℤ

/-- The group 2-cocycle condition with trivial coefficients. -/
def IsCocycle {d : ℕ} (c : Lattice d → Lattice d → UnitAddCircle) : Prop :=
  ∀ x y z, c x y + c (x + y) z = c y z + c x (y + z)

/-- The B-field c is gauge trivial. -/
def IsCoboundary {d : ℕ} (c : Lattice d → Lattice d → UnitAddCircle) : Prop :=
  ∃ f : Lattice d → UnitAddCircle, ∀ x y, c x y = f x + f y - f (x + y)

/-- Translation operator twisted by the B-field. -/
noncomputable def U {d : ℕ} (c : Lattice d → Lattice d → UnitAddCircle) (a : Lattice d)
    (ψ : Lattice d → ℂ) : Lattice d → ℂ :=
  fun x => (AddCircle.toCircle (c x a) : ℂ) * ψ (x + a)

theorem main :
    ∀ d : ℕ,
    -- (1) the commutator phase of a cocycle is an alternating biadditive form
    (∀ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c →
      (∀ x, c x x - c x x = 0) ∧
      (∀ x y z, c (x + y) z - c z (x + y) = (c x z - c z x) + (c y z - c z y)) ∧
      (∀ x y z, c x (y + z) - c (y + z) x = (c x y - c y x) + (c x z - c z x))) ∧
    -- (2) the class of the B-field is zero exactly when this form vanishes
    (∀ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c →
      (IsCoboundary c ↔ ∀ x y, c x y - c y x = 0)) ∧
    -- (3) every alternating biadditive form comes from a B-field
    (∀ β : Lattice d →+ Lattice d →+ UnitAddCircle, (∀ x, β x x = 0) →
      ∃ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c ∧
        ∀ x y, c x y - c y x = β x y) ∧
    -- (4) the B-field makes translations noncommutative
    (∀ c : Lattice d → Lattice d → UnitAddCircle, IsCocycle c →
      (∀ a b ψ x, U c a (U c b ψ) x =
        (AddCircle.toCircle (c a b) : ℂ) * U c (a + b) ψ x) ∧
      (∀ a b ψ x, U c a (U c b ψ) x =
        (AddCircle.toCircle (c a b - c b a) : ℂ) * U c b (U c a ψ) x) ∧
      (IsCoboundary c ↔ ∀ a b ψ, U c a (U c b ψ) = U c b (U c a ψ))) := by
  sorry

end OMA.S_mo_138838
