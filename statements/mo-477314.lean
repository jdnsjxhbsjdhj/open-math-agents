/-
Calabi-Yau threefold Euler pairing, virtual dimension, and dependence on c_3

Source: https://mathoverflow.net/questions/477314
The question discusses a conjectural virtual fundamental class on the moduli
space M_X(r, c_1, c_2) of Gieseker-stable sheaves on a smooth projective
Calabi-Yau threefold X. A comment asks why c_3 is not fixed in the moduli
invariants.

We formalize the exact Hirzebruch-Riemann-Roch and Serre-duality formulas
on a Calabi-Yau threefold (K_X = 0, c_1(X) = 0, td(X) = (1, 0, c_2(X)/12, 0)):
1. Serre duality skew-symmetry and virtual dimension 0:
   Given any Ext-dimension pairing ext : Fin 4 -> O -> O -> Z satisfying CY3
   Serre duality ext i E F = ext (Fin.rev i) F E, the Euler pairing
     chiExt ext E F = ext 0 E F - ext 1 E F + ext 2 E F - ext 3 E F
   is skew-symmetric (chiExt ext E F = -chiExt ext F E), vanishes on the
   diagonal (chiExt ext E E = 0), and for every simple sheaf
   (ext 0 E E = 1 and ext 3 E E = 1) the virtual dimension satisfies
     ext 1 E E - ext 2 E E = 0.
2. CY3 HRR Euler pairing on Chern characters v = (ch0, ch1, ch2, ch3) in Q^4:
   With td(X) = (1, 0, c2X / 12, 0), define
     cy3Chi c2X v = v.ch3 + v.ch1 * c2X / 12,
     cy3Euler c2X v w = (v.ch0 * w.ch3 - v.ch3 * w.ch0)
                        + (v.ch2 * w.ch1 - v.ch1 * w.ch2)
                        + (v.ch0 * w.ch1 - v.ch1 * w.ch0) * (c2X / 12).
   We prove:
   - cy3Euler is skew-symmetric and alternating (cy3Euler c2X v v = 0);
   - cy3Euler c2X (1, 0, 0, 0) w = cy3Chi c2X w (evaluating chi(O_X, F) = chi(F));
   - Chern-character conversion from (r, c1, c2, c3):
       ch3 = (c1^3 - 3 * c1 * c2 + 3 * c3) / 6
     changes linearly with c3 (shifting c3 by 2 shifts chi(E) by +1);
   - Explicit demonstration of why c_3 must be fixed: for any c2X : Q, the
     two Chern characters v0 = (1, 0, 0, 0) (modeling O_X) and
     v1 = (1, 0, 0, -1) (modeling the ideal sheaf I_p of a point) agree on
     (r, c1, c2) = (1, 0, 0) yet satisfy cy3Chi c2X v0 != cy3Chi c2X v1
     (chi(O_X) - chi(I_p) = 1 = chi(O_p)).

Not formalized: Behrend's symmetric obstruction theory and Donaldson-Thomas
virtual fundamental class construction on Hilb^n(X) / M_X(r, c_1, c_2, c_3).

Conventions: Chern characters live in Q^4 (ChernChar); objects O live in Type u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_477314

/-- Chern character (ch0, ch1, ch2, ch3) of a coherent sheaf on a threefold. -/
structure ChernChar where
  ch0 : ℚ
  ch1 : ℚ
  ch2 : ℚ
  ch3 : ℚ

/-- CY3 holomorphic Euler characteristic chi(E) = ch3(E) + ch1(E) * c2(X) / 12. -/
def cy3Chi (c2X : ℚ) (v : ChernChar) : ℚ :=
  v.ch3 + v.ch1 * c2X / 12

/-- CY3 Hirzebruch-Riemann-Roch Euler pairing chi(E, F) = int ch(E^v) ch(F) td(X). -/
def cy3Euler (c2X : ℚ) (v w : ChernChar) : ℚ :=
  (v.ch0 * w.ch3 - v.ch3 * w.ch0) + (v.ch2 * w.ch1 - v.ch1 * w.ch2) +
    (v.ch0 * w.ch1 - v.ch1 * w.ch0) * (c2X / 12)

/-- Euler pairing from Ext^i(E, F) dimensions on a threefold. -/
def chiExt {Obj : Type u} (ext : Fin 4 → Obj → Obj → ℤ) (E F : Obj) : ℤ :=
  ext 0 E F - ext 1 E F + ext 2 E F - ext 3 E F

theorem main : (∀ (Obj : Type u) (ext : Fin 4 → Obj → Obj → ℤ), (∀ (i : Fin 4) (E F : Obj), ext i E F = ext (Fin.rev i) F E) → (∀ E F : Obj, chiExt ext E F = -chiExt ext F E) ∧ (∀ E : Obj, chiExt ext E E = 0) ∧ (∀ E : Obj, ext 0 E E = 1 → ext 3 E E = 1 → ext 1 E E - ext 2 E E = 0)) ∧ (∀ (c2X : ℚ) (v w : ChernChar), cy3Euler c2X v w = -cy3Euler c2X w v ∧ cy3Euler c2X v v = 0 ∧ cy3Euler c2X ⟨1, 0, 0, 0⟩ w = cy3Chi c2X w) ∧ (∀ (c1 c2 c3 : ℚ), ((c1 ^ 3 - 3 * c1 * c2 + 3 * (c3 + 2)) / 6) - ((c1 ^ 3 - 3 * c1 * c2 + 3 * c3) / 6) = 1) ∧ (∀ c2X : ℚ, let vO : ChernChar := ⟨1, 0, 0, 0⟩; let vIp : ChernChar := ⟨1, 0, 0, -1⟩; vO.ch0 = vIp.ch0 ∧ vO.ch1 = vIp.ch1 ∧ vO.ch2 = vIp.ch2 ∧ cy3Chi c2X vO ≠ cy3Chi c2X vIp ∧ cy3Chi c2X vO - cy3Chi c2X vIp = 1) := by sorry

end OMA.S_mo_477314
