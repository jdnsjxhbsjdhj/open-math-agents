import Mathlib

/-!
# Both angular edge weights for a spanning tree in a disk

Source: https://mathoverflow.net/questions/296153 (CC BY-SA).
Formalization: @manolosake. The larger weight is the visual angle metric;
see Fujimura, Kargar and Vuorinen, https://doi.org/10.1007/s12220-025-02150-w.
Here both one-sided maxima are ranked by explicit cotangents, including the
smaller local maximum in the question. Its angle fails the triangle inequality.

Normalize the disk to radius one. A boundary viewpoint z yields a positive
real multiple w of (z−p)/(z−q). Its argument is the signed angle between
the two sight lines. In either open half-plane the unsigned angle is
π/2 − arctan(Re(w)/|Im(w)|), a strictly decreasing function of the recorded
cotangent. The formulas therefore determine either spanning tree by ordinary
edge sorting. The collinear boundary viewpoints give angle zero.
-/

namespace OMA.S_mo_296153

open Set
open scoped ComplexConjugate

noncomputable def center (p q : ℂ) := 1 - p * conj q
noncomputable def radiusSq (p q : ℂ) := Complex.normSq (p-q)

def visible (p q w : ℂ) : Prop := ∃ z : ℂ, Complex.normSq z=1 ∧
  w*(z-q) = ((1-Complex.normSq q : ℝ) : ℂ)*(z-p)

noncomputable def edgeCot (A B D : ℝ) :=
  (Real.sqrt (D*(A^2+B^2-D))-A*B)/(D-B^2)

def sideCots (p q : ℂ) (s : ℝ) : Set ℝ :=
  {c | ∃ w : ℂ, visible p q w ∧ 0<s*w.im ∧ c=w.re/(s*w.im)}

noncomputable def weakTan (p q : ℂ) : ℝ :=
  let A := (center p q).re
  let B := (center p q).im
  let D := radiusSq p q
  (D-B^2)/(Real.sqrt (D*(A^2+B^2-D))+A*|B|)

noncomputable def weakAngle (p q : ℂ) := Real.arctan (weakTan p q)

noncomputable def corner : ℂ := ⟨1/2,1/4⟩

theorem main :
    (∀ p q : ℂ, Complex.normSq p<1 → Complex.normSq q<1 → p≠q →
      (∀ w, visible p q w ↔ Complex.normSq (w-center p q) = radiusSq p q) ∧
      (∀ z w : ℂ, Complex.normSq z=1 → w*(z-q)=((1-Complex.normSq q : ℝ) : ℂ)*(z-p) →
        w.im≠0 → InnerProductGeometry.angle (p-z) (q-z) =
          Real.pi/2-Real.arctan (w.re/|w.im|)) ∧
      (∀ s : ℝ, s=1 ∨ s= -1 → IsLeast (sideCots p q s)
        (edgeCot (center p q).re (s*(center p q).im) (radiusSq p q))) ∧
      0 < weakTan p q ∧
      weakAngle p q = min
        (Real.pi/2-Real.arctan (edgeCot (center p q).re (center p q).im (radiusSq p q)))
        (Real.pi/2-Real.arctan (edgeCot (center p q).re (-(center p q).im) (radiusSq p q)))) ∧
    Complex.normSq (1/4 : ℂ)<1 ∧ Complex.normSq corner<1 ∧ Complex.normSq (3/4 : ℂ)<1 ∧
    weakAngle (1/4) corner + weakAngle corner (3/4) < weakAngle (1/4) (3/4) := by
  sorry

end OMA.S_mo_296153
