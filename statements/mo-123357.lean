import Mathlib

/- Explicit localization of a noncommutative dg algebra at an Ore set of closed elements. The dg structure is a square-zero additive map d with the signed Leibniz rule d(ab) = da b + e(a) db, where e is the parity automorphism. It extends to the Ore localization by d(s^-1 a) = s^-1 da, and cohomology of the localization is computed by fractions of cycles modulo the Ore torsion. -/
namespace OMA.S_mo_123357

open OreLocalization in
theorem main : ∀ (A : Type) [Ring A] (S : Submonoid A) [OreSet S] (d : A →+ A) (e : A →+* A),
    (∀ a, d (d a) = 0) → (∀ a b, d (a * b) = d a * b + e a * d b) →
    (∀ s ∈ S, e s = s) → (∀ s ∈ S, d s = 0) →
    ∃ (D : OreLocalization S A →+ OreLocalization S A)
      (E : OreLocalization S A →+* OreLocalization S A),
      (∀ (a : A) (s : S), D (a /ₒ s) = d a /ₒ s) ∧
      (∀ (a : A) (s : S), E (a /ₒ s) = e a /ₒ s) ∧
      (∀ x, D (D x) = 0) ∧
      (∀ x y, D (x * y) = D x * y + E x * D y) ∧
      (∀ x, D x = 0 ↔ ∃ (z : A) (s : S), d z = 0 ∧ x = z /ₒ s) ∧
      (∀ (z : A) (s : S), d z = 0 →
        ((∃ w, D w = z /ₒ s) ↔ ∃ t c : A, t * (s : A) ∈ S ∧ t * z = d c)) := by
  sorry

end OMA.S_mo_123357
