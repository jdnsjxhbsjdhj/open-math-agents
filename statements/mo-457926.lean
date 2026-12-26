import Mathlib

namespace OMA.S_mo_457926

variable {K : Type*} [Field K]

/-- Factor of the chi y genus attached to a tangent weight w, written with t equal to exp w. -/
noncomputable def h (y t : K) : K := (t + y) / (t - 1)

/-- Fixed point formula for the chi y genus of the twisted projective bundle fibre of A plus B,
where the torus characters of A are p and those of B are r. These are the fibres which span
the differences of classical flops. -/
noncomputable def flopGenus {m n : ℕ} (y : K) (p : Fin m → K) (r : Fin n → K) : K :=
  (∑ i, (∏ j ∈ Finset.univ.erase i, h y (p j / p i)) * ∏ k, h y (r k * p i)) -
    ∑ k, (∏ l ∈ Finset.univ.erase k, h y (r l / r k)) * ∏ i, h y (p i * r k)

/-- Fixed point formula for the signature of the quaternionic projective plane, with t i the
hyperbolic tangent of half of the i th torus weight. -/
noncomputable def hpSignature (t : Fin 3 → K) : K :=
  ∑ i, ∏ j ∈ Finset.univ.erase i,
    ((1 - t i * t j) / (t j - t i)) * ((1 + t i * t j) / (t j + t i))

theorem main :
    ∀ (K : Type) [Field K],
      (∀ (m n : ℕ) (y : K) (p : Fin m → K) (r : Fin n → K),
        (∀ i, p i ≠ 0) → Function.Injective p → (∀ k, r k ≠ 0) → Function.Injective r →
        (∀ i k, p i * r k ≠ 1) →
          (1 + y) * flopGenus y p r = (-y) ^ n - (-y) ^ m ∧
          (m = n → y ≠ -1 → flopGenus y p r = 0)) ∧
      (∀ t : Fin 3 → K, (∀ i j, i ≠ j → t i ^ 2 ≠ t j ^ 2) → hpSignature t = 1) := by
  sorry

end OMA.S_mo_457926
