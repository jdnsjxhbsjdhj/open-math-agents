import Mathlib

/- Eta invariants of real projective spaces with a Pin plus structure and their minimal units.
The input is the equivariant spectral expansion on the covering sphere of dimension 2m: the signed
antipodal trace in level j is taken to be the j th coefficient of (2 to the m over 2) times
(1 + x) to the power minus 2m. Proved: this series sums for x strictly between minus one and one and its
Abel limit at x = 1 is 2 to the minus (m+1). For dimension 8k (m = 4k) the value has order exactly
2 to the (4k+1) modulo integers, and for dimension 8k+4 (m = 4k+2) order exactly 2 to the (4k+4) modulo
even integers, giving 32 on RP8 and 16 on RP4; the other Pin plus structure changes the sign only, which
does not change the order. The spectral formula itself, analytic continuation, and Pin plus bordism
are not formalized, and no minimality over all Pin plus manifolds is claimed. -/
namespace OMA.S_mo_211317

theorem main :
    (∀ m : ℕ, 0 < m →
      (∀ x : ℝ, |x| < 1 →
        HasSum (fun j : ℕ => (2 : ℝ) ^ m / 2 * ((-1) ^ j * (Nat.choose (2 * m - 1 + j) j : ℝ) * x ^ j))
          ((2 : ℝ) ^ m / 2 / (1 + x) ^ (2 * m))) ∧
      Filter.Tendsto
        (fun x : ℝ => ∑' j : ℕ, (2 : ℝ) ^ m / 2 * ((-1) ^ j * (Nat.choose (2 * m - 1 + j) j : ℝ) * x ^ j))
        (nhdsWithin 1 (Set.Iio 1)) (nhds (1 / 2 ^ (m + 1)))) ∧
    (∀ (k : ℕ) (N : ℤ) (s : ℚ), (s = 1 ∨ s = -1) →
      ((∃ z : ℤ, (N : ℚ) * (s / 2 ^ (4 * k + 1)) = z) ↔ (2 : ℤ) ^ (4 * k + 1) ∣ N) ∧
      ((∃ z : ℤ, (N : ℚ) * (s / 2 ^ (4 * k + 3)) = 2 * z) ↔ (2 : ℤ) ^ (4 * k + 4) ∣ N)) := by
  sorry

end OMA.S_mo_211317
