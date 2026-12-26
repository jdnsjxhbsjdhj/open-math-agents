import Mathlib

/- Function field special order calculation for a rational L function in T at T = 1/q. Two cross equivalent presentations with extracted linear factors give the same signed order, even with cancellation. This addresses well definedness of the analytic quantity only, without identifying it with any Chow rank or claiming evidence for the conjecture. -/
namespace OMA.S_mo_470234

theorem main : ∀ (q : ℕ) (u v w z : Polynomial ℚ) (a b c d : ℕ),
    let t : ℚ := 1 / (q : ℚ)
    let L := Polynomial.X - Polynomial.C t
    u.eval t ≠ 0 → v.eval t ≠ 0 → w.eval t ≠ 0 → z.eval t ≠ 0 →
    (L ^ a * u) * (L ^ d * z) = (L ^ c * w) * (L ^ b * v) →
    (a : ℤ) - b = (c : ℤ) - d := by
  sorry

end OMA.S_mo_470234
