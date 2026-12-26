import Mathlib

/- Group model of the fundamental group segment for a surjective extension, as in a fibration of classifying spaces. The fibre maps injectively with image the kernel, and the quotient recovers the base. No geometric fibration comparison is assumed proved. -/
namespace OMA.S_mo_248893

theorem main :
    ∀ (F G B : Type) [Group F] [Group G] [Group B]
    (i : F →* G) (p : G →* B), Function.Injective i →
    Function.Surjective p → (∀ x, p (i x) = 1) →
    (∀ g, p g = 1 → ∃ x, i x = g) →
    ∃ e : F ≃* p.ker, (∀ x, (e x).val = i x) ∧
      ∃ q : (G ⧸ p.ker) ≃* B, ∀ g, q (QuotientGroup.mk g) = p g := by
  sorry

end OMA.S_mo_248893
