import Mathlib

/-!
Source: https://mathoverflow.net/questions/495507
Credit: @Kay0k1

The twisting class attached to a B-field. The post proposes alpha = exp(B^(0,2)) in
H^2(X, O^*) as the twist. We work with Cech cochains for a cover with index set iota, whose
nonempty triple intersections are recorded by a predicate F, with coefficients the constant
sheaves C and C^* (locally constant model of the exponential sequence 0 -> 2 pi i Z -> C -> C^*).
cobd is the Cech differential on additive 1-cochains and mcobd on multiplicative ones.
The second half computes the model of the two sphere: the nerve of the boundary of a tetrahedron
(index set Fin 4, faces i < j < k), where phi is the evaluation of a 2-cochain on the
fundamental class.
-/

namespace OMA.S_mo_495507

/-- Cech differential of an additive 1-cochain. -/
def cobd {ι : Type} (a : ι → ι → ℂ) (i j k : ι) : ℂ := a j k - a i k + a i j

/-- Cech differential of a multiplicative 1-cochain with values in nonzero complex numbers. -/
def mcobd {ι : Type} (b : ι → ι → ℂˣ) (i j k : ι) : ℂˣ := b j k * (b i k)⁻¹ * b i j

/-- Pairing of a 2-cochain on the boundary of the tetrahedron with the fundamental class. -/
def phi (c : Fin 4 → Fin 4 → Fin 4 → ℂ) : ℂ := c 0 1 2 - c 0 1 3 + c 0 2 3 - c 1 2 3

theorem main :
    (∀ (ι : Type) (F : ι → ι → ι → Prop) (c : ι → ι → ι → ℂ),
      (∃ b : ι → ι → ℂˣ, ∀ i j k, F i j k → Complex.exp (c i j k) = (mcobd b i j k : ℂ)) ↔
      (∃ (a : ι → ι → ℂ) (n : ι → ι → ι → ℤ), ∀ i j k, F i j k →
        c i j k = cobd a i j k + 2 * Real.pi * Complex.I * n i j k)) ∧
    (∀ (ι : Type) (a : ι → ι → ℂ) (i j k : ι),
      Complex.exp (cobd a i j k) =
        Complex.exp (a j k) * (Complex.exp (a i k))⁻¹ * Complex.exp (a i j)) ∧
    (∀ c : Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∃ a : Fin 4 → Fin 4 → ℂ, ∀ i j k : Fin 4, i < j → j < k → c i j k = cobd a i j k) ↔
        phi c = 0) ∧
    (∀ c : Fin 4 → Fin 4 → Fin 4 → ℂ,
      (∃ b : Fin 4 → Fin 4 → ℂˣ, ∀ i j k : Fin 4, i < j → j < k →
        Complex.exp (c i j k) = (mcobd b i j k : ℂ)) ↔
        ∃ n : ℤ, phi c = 2 * Real.pi * Complex.I * n) := by
  sorry

end OMA.S_mo_495507
