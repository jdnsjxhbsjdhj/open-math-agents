import Mathlib

namespace OMA.S_mo_450829

/- Finite quotient extension in the split case of the second question. Given the crossed retraction of a split group extension, each finite quotient of the fibre group with finitely many homomorphisms to its target is dominated by a finite representation of the total group. This supplies the induced profinite topology criterion in that case. No splitting follows here from a zero boundary alone, and no geometric example is asserted. -/
theorem main : ∀ (F X D : Type) [Group F] [Group X] [Group D] [Finite D]
    [Finite (F →* D)] (i : F →* X) (a : X →* MulAut F) (c : X → F),
    c 1 = 1 → (∀ x y, c (x*y) = c x * a x (c y)) →
    (∀ f, c (i f) = f) →
    ∃ r : X →* Function.End ((F →* D) × D),
      ∀ f, r (i f) = 1 → ∀ h : F →* D, h f = 1 := by
  sorry

end OMA.S_mo_450829
