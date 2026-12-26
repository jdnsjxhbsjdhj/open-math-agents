import Mathlib

/-! Genus one model of the Atiyah Bott construction. The universal cover of the degree one circle
bundle over the torus is R^3 with coordinates (x, y, s). The group Gam, triples (t, m, k) with t real and
m, k integers, is the central extension of the deck group Z^2 by R, and acts on it by
(x, y, s) to (x + m, y + k, s + t + m y), preserving the connection form ds minus x dy. -/

namespace OMA.S_mo_69922

abbrev Gam : Type := ℝ × ℤ × ℤ

def mul (g h : Gam) : Gam := (g.1 + h.1 + g.2.1 * h.2.2, g.2.1 + h.2.1, g.2.2 + h.2.2)

def act (g : Gam) (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (p.1 + g.2.1, p.2.1 + g.2.2, p.2.2 + g.1 + g.2.1 * p.2.1)

/-- The fibre of R^3 over a point of the torus, described as an orbit. -/
def Orbit (p : ℝ × ℝ × ℝ) : Set (ℝ × ℝ × ℝ) := {q | ∃ g, act g p = q}

theorem main :
    (∀ g h p, act (mul g h) p = act g (act h p)) ∧
    (∀ p, act (0, 0, 0) p = p) ∧
    (∀ g p, act g p = p → g = (0, 0, 0)) ∧
    (∀ p q, q ∈ Orbit p ↔ (∃ m : ℤ, q.1 = p.1 + m) ∧ (∃ k : ℤ, q.2.1 = p.2.1 + k)) ∧
    (∀ t t' : ℝ, mul (t, 1, 0) (t', 0, 1) = mul (1, 0, 0) (mul (t', 0, 1) (t, 1, 0))) ∧
    (∀ (E : Type) [AddCommGroup E] [Module ℂ E] (ρ : Gam → E →ₗ[ℂ] E),
      ρ (0, 0, 0) = LinearMap.id → (∀ g h, ρ (mul g h) = ρ g ∘ₗ ρ h) →
      ∀ (p : ℝ × ℝ × ℝ),
        (∀ v : E, ∃! f : Orbit p → E,
          (∀ q : Orbit p, q.1 = p → f q = v) ∧
          (∀ g (q q' : Orbit p), act g q.1 = q'.1 → f q' = ρ g (f q))) ∧
        (∀ B : E → E → ℂ, (∀ g v w, B (ρ g v) (ρ g w) = B v w) →
          ∀ f f' : Orbit p → E,
            (∀ g (q q' : Orbit p), act g q.1 = q'.1 → f q' = ρ g (f q)) →
            (∀ g (q q' : Orbit p), act g q.1 = q'.1 → f' q' = ρ g (f' q)) →
            ∀ q q' : Orbit p, B (f q) (f' q) = B (f q') (f' q'))) ∧
    (∀ (n : ℕ) [NeZero n] (d : ℤ), ∃ ρ : Gam → (ZMod n → ℂ) →ₗ[ℂ] (ZMod n → ℂ),
      ρ (0, 0, 0) = LinearMap.id ∧ (∀ g h, ρ (mul g h) = ρ g ∘ₗ ρ h) ∧
      (∀ g v w, ∑ j, starRingEnd ℂ (ρ g v j) * ρ g w j = ∑ j, starRingEnd ℂ (v j) * w j) ∧
      (∀ t : ℝ, ρ (t, 0, 0) =
        Complex.exp (2 * Real.pi * Complex.I * (d * t / n)) • LinearMap.id)) := by
  sorry

end OMA.S_mo_69922
