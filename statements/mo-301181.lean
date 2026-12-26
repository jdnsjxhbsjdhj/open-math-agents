import Mathlib

namespace OMA.S_mo_301181

open Polynomial

/- Canonical normalisation for integral Weierstrass models of elliptic surfaces over the
   t-line, the shape of every Jacobian elliptic K3 surface over the rationals with a model over
   Z[t]. Any change of Weierstrass coordinates defined over Z[t] has scaling factor u equal to
   plus or minus one, so it fixes the discriminant and the invariants c4 and c6, and it rescales
   the invariant differential dx over (2 y + a1 x + a3), hence the top form dt dx over
   (2 y + a1 x + a3), only by a sign. The rescaling formula for the differential, minimality,
   automorphisms of the t-line and any relation to L-functions are not formalised. -/
theorem main : ∀ (W : WeierstrassCurve ℤ[X]) (C : WeierstrassCurve.VariableChange ℤ[X]),
    ((C.u : ℤ[X]) = 1 ∨ (C.u : ℤ[X]) = -1) ∧
      (C • W).Δ = W.Δ ∧ (C • W).c₄ = W.c₄ ∧ (C • W).c₆ = W.c₆ := by
  sorry

end OMA.S_mo_301181
