import Mathlib

/- Abstract exponential-sequence construction of the intersection cohomology class. Given surjective logarithms, exactness at logarithmic cochains and a comparison map on integral coboundaries killing changes of lift, construct the additive class uniquely. The analytic sheaves and comparison morphism are inputs. -/
namespace OMA.S_mo_343618

theorem main :
    ∀ (Z L G I : Type) [AddCommGroup Z] [AddCommGroup L]
      [AddCommGroup G] [AddCommGroup I]
      (inc : Z →+ L) (exp : L →+ G) (δ : L →+ I),
      Function.Surjective exp →
      (∀ l, exp l = 0 ↔ ∃ z, inc z = l) →
      (∀ z, δ (inc z) = 0) →
      ∃! c : G →+ I, ∀ l, c (exp l) = δ l := by
  sorry

end OMA.S_mo_343618
