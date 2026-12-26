import Mathlib

/-!
# Picard-Fuchs equations: Griffiths-Dwork reduction for the Hesse pencil and the Appell F1
system for the trigonal curves y^3 = x (x-1) (x-a) (x-b)

Source: https://mathoverflow.net/questions/272323
Credit: @Kay0k1
-/

namespace OMA.S_mo_272323

theorem main :
    (∀ (R : Type) [CommRing R] (l : R),
      let x : MvPolynomial (Fin 3) R := MvPolynomial.X 0
      let y : MvPolynomial (Fin 3) R := MvPolynomial.X 1
      let z : MvPolynomial (Fin 3) R := MvPolynomial.X 2
      let L : MvPolynomial (Fin 3) R := MvPolynomial.C l
      let F := x ^ 3 + y ^ 3 + z ^ 3 - L * x * y * z
      let A0 := 9 * y ^ 2 * z ^ 2
      let A1 := 3 * L * y * z ^ 3
      let A2 := L ^ 2 * x * y * z ^ 2
      (27 - L ^ 3) * (x * y * z) ^ 2 =
          A0 * MvPolynomial.pderiv 0 F + A1 * MvPolynomial.pderiv 1 F
            + A2 * MvPolynomial.pderiv 2 F ∧
      MvPolynomial.pderiv 0 A0 + MvPolynomial.pderiv 1 A1 + MvPolynomial.pderiv 2 A2 =
          3 * L ^ 2 * (x * y * z) + L * z * MvPolynomial.pderiv 2 F ∧
      MvPolynomial.pderiv 2 (L * z) = L) ∧
    (∀ c : ℕ → ℤ, (∀ n, c n * (n.factorial : ℤ) ^ 3 = ((3 * n).factorial : ℤ)) →
      -(1 * 2) * c 0 + 3 * 1 * c 0 - c 0 = 0 ∧
      ∀ n : ℕ,
        27 * (3 * (n : ℤ) + 1) * (3 * n + 2) * c n
          - (3 * (n : ℤ) + 4) * (3 * n + 5) * c (n + 1)
          + 3 * (3 * (n : ℤ) + 4) * c (n + 1) - c (n + 1) = 0) ∧
    (∀ p q r s a b x : ℝ, 0 < x → 1 < x → a < x → b < x →
      let f : ℝ → ℝ → ℝ → ℝ := fun a b x =>
        x ^ (-p) * (x - 1) ^ (-q) * (x - a) ^ (-r) * (x - b) ^ (-s)
      let Fa := r / (x - a) * f a b x
      let Fb := s / (x - b) * f a b x
      let Faa := r * (r + 1) / (x - a) ^ 2 * f a b x
      let Fab := r * s / ((x - a) * (x - b)) * f a b x
      let al := p + q + r + s - 1
      let ga := p + r + s
      HasDerivAt (fun t => f t b x) Fa a ∧
      HasDerivAt (fun t => f a t x) Fb b ∧
      HasDerivAt (fun t => r / (x - t) * f t b x) Faa a ∧
      HasDerivAt (fun t => r / (x - a) * f a t x) Fab b ∧
      (a - b) * Fab = s * Fa - r * Fb ∧
      ∃ h : ℝ, HasDerivAt (fun t => t * (t - 1) / (t - a) * f a b t) h x ∧
        a * (1 - a) * Faa + b * (1 - a) * Fab + (ga - (al + r + 1) * a) * Fa
          - r * b * Fb - al * r * f a b x = r * h) := by
  sorry

end OMA.S_mo_272323
