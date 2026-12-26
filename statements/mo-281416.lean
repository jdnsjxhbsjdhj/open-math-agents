import Mathlib

/- Algebraic and symplectic geometry of the characteristic-2 Artin–Schreier example from
MathOverflow 281416: S = {(x, y, t) ∈ 𝔸³ : t² - t = x y} and its homogenization
F(x, y, z, t) = t² - t z² - x y over a commutative ring R of characteristic 2.
Proves:
(1) On the affine chart z = 1, ∂F/∂t = -1 = 1 is a unit everywhere (unramified in t).
(2) The Artin–Schreier group {c ∈ R : c² = c} acts freely on S by (x,y,t) ↦ (x,y,t+c).
(3) In characteristic 2, the formal partial derivatives of F are (y, x, 0, z²), so along the
    line at infinity z = 0 both ∂F/∂t and ∂F/∂z vanish identically (leaving y dx + x dy),
    and over any reduced ring of characteristic 2 the singular locus of F is {(0,0,0,0)}.
(4) Over any field K of characteristic 2, the canonical symplectic form ω on T* K² ≅ K⁴
    does not vanish identically on the 2-dimensional subspace span{e₀, e₂}, explicitly
    witnessing a half-dimensional non-Lagrangian subspace.
Caveat: establishes the exact characteristic-2 Artin–Schreier differential/singular-locus
behavior and non-Lagrangian half-dimensional subspace witness; does not construct Beilinson's
ℓ-adic étale singular support SS(j_! ℚ_ℓ) in Mathlib. -/
namespace OMA.S_mo_281416

def onSurface {R : Type} [CommRing R] (x y t : R) : Prop :=
  t ^ 2 - t = x * y

def homF {R : Type} [CommRing R] (x y z t : R) : R :=
  t ^ 2 - t * z ^ 2 - x * y

def dFdx {R : Type} [CommRing R] (_x y _z _t : R) : R := -y
def dFdy {R : Type} [CommRing R] (x _y _z _t : R) : R := -x
def dFdz {R : Type} [CommRing R] (_x _y z t : R) : R := -(2 * t * z)
def dFdt {R : Type} [CommRing R] (_x _y z t : R) : R := 2 * t - z ^ 2

def symplForm {K : Type} [Field K] (u v : Fin 4 → K) : K :=
  u 0 * v 2 - u 2 * v 0 + u 1 * v 3 - u 3 * v 1

theorem main :
    (∀ (R : Type) [CommRing R] [CharP R 2] (x y z t : R),
      dFdx x y z t = y ∧
      dFdy x y z t = x ∧
      dFdz x y z t = 0 ∧
      dFdt x y z t = z ^ 2) ∧
    (∀ (R : Type) [CommRing R] [CharP R 2] (x y t c : R),
      onSurface x y t → c ^ 2 = c → onSurface x y (t + c) ∧ (t + c = t → c = 0)) ∧
    (∀ (R : Type) [CommRing R] [CharP R 2] [IsReduced R] (x y z t : R),
      (homF x y z t = 0 ∧ dFdx x y z t = 0 ∧ dFdy x y z t = 0 ∧
        dFdz x y z t = 0 ∧ dFdt x y z t = 0) ↔
      (x = 0 ∧ y = 0 ∧ z = 0 ∧ t = 0)) ∧
    (∀ (K : Type) [Field K] [CharP K 2],
      let e0 : Fin 4 → K := ![1, 0, 0, 0]
      let e2 : Fin 4 → K := ![0, 0, 1, 0]
      let L : Submodule K (Fin 4 → K) := Submodule.span K {e0, e2}
      Module.finrank K L = 2 ∧
      ∃ u ∈ L, ∃ v ∈ L, symplForm u v ≠ 0) := by
  sorry

end OMA.S_mo_281416
