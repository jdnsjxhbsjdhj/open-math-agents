import Mathlib

/- Split-prime case for both degrees. For the regular coinduced module of functions G → A with right translation, every inhomogeneous 1- and 2-cocycle has an explicit primitive. No identification of the local arithmetic module or nonsplit calculation is assumed proved. -/
namespace OMA.S_mo_321475

theorem main : ∀ (G A : Type) [Group G] [AddCommGroup A],
    (∀ f : G → G → A,
      (∀ g h x, f (g * h) x = f h (x * g) + f g x) →
      ∃ b : G → A, ∀ g x, f g x = b (x * g) - b x) ∧
    (∀ c : G → G → G → A,
      (∀ g h k x, c h k (x * g) - c (g * h) k x + c g (h * k) x - c g h x = 0) →
      ∃ b : G → G → A, ∀ g h x, c g h x = b h (x * g) - b (g * h) x + b g x) := by
  sorry

end OMA.S_mo_321475
