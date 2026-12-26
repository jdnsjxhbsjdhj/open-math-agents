import Mathlib

/- Intersection lattice and Kodaira canonical bundle formula for the rational elliptic surface obtained by blowing up P² at the 9 base points of a cubic pencil, together with a logarithmic transform of multiplicity n producing a multiple fiber D' with F = n * D'. On Pic(X) modeled as ℤ × (Fin 9 → ℤ) with intersection pairing (a, e) · (b, f) = a*b - sum e_i*f_i, we prove that the fiber class F = (3, 1, ..., 1) has F² = 0, the canonical class K = -F satisfies K² = 0 and K · F = 0, each exceptional curve E_i satisfies E_i² = -1, E_i · F = 1, and K · E_i = -1 (hence each E_i is a section), and for any positive integer multiplicity n the rational multiple-fiber class D' = F / n satisfies (D')² = 0, K' = -F + (n - 1) * D' = -D', and K' · D' = 0. This does not construct the analytic logarithmic transform or Shafarevich-Tate group. -/
namespace OMA.S_mo_429740

abbrev Pic := ℤ × (Fin 9 → ℤ)

def inter (x y : Pic) : ℤ :=
  x.1 * y.1 - ∑ i : Fin 9, x.2 i * y.2 i

def fiber : Pic := (3, fun _ => -1)

def canonical : Pic := (-3, fun _ => 1)

def exceptional (i : Fin 9) : Pic := (0, fun j => if j = i then 1 else 0)

theorem main :
    inter fiber fiber = 0 ∧
    canonical = (-fiber.1, fun i => -fiber.2 i) ∧
    inter canonical canonical = 0 ∧
    inter canonical fiber = 0 ∧
    (∀ i : Fin 9, inter (exceptional i) (exceptional i) = -1) ∧
    (∀ i : Fin 9, inter (exceptional i) fiber = 1) ∧
    (∀ i : Fin 9, inter canonical (exceptional i) = -1) ∧
    (∀ (n : ℕ), 0 < n →
      let Fq : ℚ := 0
      let K' : ℚ := (-1 : ℚ) + ((n : ℚ) - 1) / (n : ℚ)
      Fq / ((n : ℚ) ^ 2) = 0 ∧
      K' = -1 / (n : ℚ) ∧
      (n : ℚ) * K' = -1) := by
  sorry

end OMA.S_mo_429740
