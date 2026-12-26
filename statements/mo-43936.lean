import Mathlib

/- Relative canonical divisors on a Q Gorenstein, Cohen Macaulay variety. Here H zero of the
   upper shriek of the structure sheaf is Hom from the pullback of omega_X to omega_Y. Along a
   prime divisor E of Y with valuation v, let k be the coefficient of K_Y, let h generate the
   invertible sheaf O_X(n K_X) and let L be the local sections of O_X(K_X).
   First part: the sheaf of the round up of K_Y - (1/n) pullback (n K_X) is always contained in
   that Hom sheaf. Second part: the inclusion can be strict, so the two differ in general. The
   example is the cone over the twisted cubic (the toric surface with rays (0,1) and (3,-1)) and
   the divisor over the vertex given by the primitive ray (3,1). -/
namespace OMA.S_mo_43936

/-- Exponents of monomial sections of O_X(d K_X) on the cone over the twisted cubic. -/
def Sec (d : ℤ) : Set (ℤ × ℤ) := {m | d ≤ m.2 ∧ d ≤ 3 * m.1 - m.2}

/-- Valuation of a monomial along the divisor with ray (3,1). -/
def val (m : ℤ × ℤ) : ℤ := 3 * m.1 + m.2

theorem main :
    (∀ (F : Type) [Field F] (v : F → ℤ), (∀ a b : F, a ≠ 0 → b ≠ 0 → v (a * b) = v a + v b) →
      ∀ (n : ℕ), 0 < n → ∀ (L : Set F) (h : F), (∀ f ∈ L, f ≠ 0 → v h ≤ n * v f) →
      ∀ (k : ℤ) (g : F), g ≠ 0 → -⌈(k : ℚ) + (v h : ℚ) / n⌉ ≤ v g →
        ∀ f ∈ L, f ≠ 0 → -k ≤ v (g * f)) ∧
    (∃ h : ℤ × ℤ, Sec 3 = {m | m - h ∈ Sec 0} ∧
      ∀ k : ℤ, ∃ g : ℤ × ℤ,
        (∀ f ∈ Sec 1, -k ≤ val (g + f)) ∧
        ¬ (-⌈(k : ℚ) + (val h : ℚ) / 3⌉ ≤ val g) ∧
        ¬ (-⌊(k : ℚ) + (val h : ℚ) / 3⌋ ≤ val g)) := by
  sorry

end OMA.S_mo_43936
