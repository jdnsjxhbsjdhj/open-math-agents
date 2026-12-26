import Mathlib

/- Rank two intersection model for ruled surfaces. The integral forms with square 2xy + n y² and tangent first Chern vector (2-n,2) are isomorphic preserving that vector exactly for equal parity. This tests the cohomological condition only, with no geometric realization or deformation conclusion. -/
namespace OMA.S_mo_369973

def square (n : ℤ) (z : ℤ × ℤ) : ℤ := 2*z.1*z.2+n*z.2^2

theorem main : ∀ (m n : ℤ),
    (∃ e : (ℤ × ℤ) ≃+ (ℤ × ℤ),
      e (2-m,2) = (2-n,2) ∧ ∀ z, square n (e z) = square m z) ↔
    ∃ k : ℤ, m-n = 2*k := by
  sorry

end OMA.S_mo_369973
