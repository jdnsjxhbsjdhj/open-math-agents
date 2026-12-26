import OMAStatements.S_mo_235802
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_235802

lemma comm_aux (η ζ : ℂ) (r s p q : ℂ → ℂ)
    (hr : ∀ z, r (z + ζ) = r z) (hs : ∀ z, s (z + ζ) = s z)
    (hp : ∀ z, p (z + η) = p z) (hq : ∀ z, q (z + η) = q z) (f : ℂ → ℂ) :
    twoTerm η r s (twoTerm ζ p q f) = twoTerm ζ p q (twoTerm η r s f) := by
  have sub : ∀ (g : ℂ → ℂ) (t : ℂ), (∀ z, g (z + t) = g z) → ∀ z, g (z - t) = g z := by
    intro g t h z
    have := h (z - t)
    rw [sub_add_cancel] at this
    exact this.symm
  funext z
  simp only [twoTerm, hr, hs, hp, hq, sub r ζ hr, sub s ζ hs, sub p η hp, sub q η hq]
  rw [show z + ζ + η = z + η + ζ by ring, show z + ζ - η = z - η + ζ by ring,
    show z - ζ + η = z + η - ζ by ring, show z - ζ - η = z - η - ζ by ring]
  ring

lemma ell_aux (α β a b c d : ℂ) (hα : α ≠ 0) (h : a + b = c + d) :
    DoublyPeriodic α β (ellRatio α β a b c d) := by
  intro z
  have h1 : ∀ x : ℂ, (z + α + x) / α = (z + x) / α + 1 := by
    intro x; field_simp; ring
  have h2 : ∀ x : ℂ, (z + β + x) / α = (z + x) / α + β / α := by
    intro x; field_simp; ring
  constructor
  · simp only [ellRatio, h1, jacobiTheta₂_add_left]
  · simp only [ellRatio, h2, jacobiTheta₂_add_left']
    rw [mul_mul_mul_comm, mul_mul_mul_comm (Complex.exp _) _ (Complex.exp _) _,
      ← Complex.exp_add, ← Complex.exp_add]
    have e : ∀ x y : ℂ, -(Real.pi : ℂ) * Complex.I * (β / α + 2 * ((z + x) / α)) +
        -(Real.pi : ℂ) * Complex.I * (β / α + 2 * ((z + y) / α)) =
        -(Real.pi : ℂ) * Complex.I * (2 * (β / α) + 2 * ((2 * z + (x + y)) / α)) := by
      intro x y; ring
    rw [e, e, h]
    exact mul_div_mul_left _ _ (Complex.exp_ne_zero _)

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_235802.main := by
  refine ⟨fun α β a b c d hα h => OMA_Helpers.ell_aux α β a b c d hα h, ?_⟩
  intro ω₁ ω₂ ω₃ r₁ s₁ r₂ s₂ r₃ s₃ hr₁ hs₁ hr₂ hs₂ hr₃ hs₃ f
  exact ⟨OMA_Helpers.comm_aux _ _ _ _ _ _ (fun z => (hr₁ z).1) (fun z => (hs₁ z).1)
      (fun z => (hr₂ z).1) (fun z => (hs₂ z).1) f,
    OMA_Helpers.comm_aux _ _ _ _ _ _ (fun z => (hr₁ z).2) (fun z => (hs₁ z).2)
      (fun z => (hr₃ z).1) (fun z => (hs₃ z).1) f,
    OMA_Helpers.comm_aux _ _ _ _ _ _ (fun z => (hr₂ z).2) (fun z => (hs₂ z).2)
      (fun z => (hr₃ z).2) (fun z => (hs₃ z).2) f⟩
