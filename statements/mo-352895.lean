import Mathlib

namespace OMA.S_mo_352895

/- Local coefficient obstruction calculation on a simplex with arbitrary additive transport. For a one-cochain the twisted second coboundary equals the transport defect, so vanishing for all cochains characterizes flatness. This is the cochain mechanism only, without a topological realization or an extension claim. -/
theorem main :
    ∀ (M : Type) [AddCommGroup M] (t01 t12 t02 : M →+ M),
      (∀ a b c d e f : M,
        t01 (t12 f - e + d) - (t02 f - c + b) +
          (t01 e - c + a) - (t01 d - b + a) = 0) ↔
      t01.comp t12 = t02 := by
  sorry

end OMA.S_mo_352895
