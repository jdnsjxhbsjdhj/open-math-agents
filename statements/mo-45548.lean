import Mathlib

/-!
# Fourier modes along the fibres of the universal elliptic curve: the SL(2, Z)-orbit structure

Source: https://mathoverflow.net/questions/45548

The post asks for the spectral decomposition of L^2(S) for S = (Z^2 semidirect SL(2, Z)) acting on R^2 x H,
the universal elliptic curve over the modular curve. Expanding a function in Fourier series along the torus
fibres R^2 / Z^2 gives coefficients indexed by frequencies in Z^2, and SL(2, Z) permutes the frequencies
linearly. So L^2(S) splits as an orthogonal sum over the SL(2, Z)-orbits on Z^2, and each orbit contributes
functions on H invariant under the stabilizer of one frequency. This file proves the orbit structure.
1. Two frequencies lie in the same SL(2, Z)-orbit if and only if their coordinates have the same gcd; every
   frequency v lies in the orbit of (gcd v, 0). So the orbits are {0} and one orbit for each d >= 1.
2. For d nonzero the stabilizer of (d, 0) is the unipotent group of the matrices (1, n; 0, 1), n in Z.
So L^2(S) is L^2 of the modular curve (frequency 0) plus, for each d >= 1, a space of functions on the strip
(unipotent group) \ H; the second kind is where the continuous spectrum of the nonzero modes lives.
-/

namespace OMA.S_mo_45548

theorem main :
    (∀ v w : Fin 2 → ℤ,
      (∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
        (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec v = w) ↔ Int.gcd (v 0) (v 1) = Int.gcd (w 0) (w 1)) ∧
    (∀ v : Fin 2 → ℤ, ∃ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![(Int.gcd (v 0) (v 1) : ℤ), 0] = v) ∧
    (∀ d : ℤ, d ≠ 0 → ∀ g : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      (g : Matrix (Fin 2) (Fin 2) ℤ).mulVec ![d, 0] = ![d, 0] ↔
        ∃ n : ℤ, (g : Matrix (Fin 2) (Fin 2) ℤ) = !![1, n; 0, 1]) := by
  sorry

end OMA.S_mo_45548
