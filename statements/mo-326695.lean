import Mathlib

/- Weil homotopy theory. A Weil cohomology theory with coefficients in a field K of characteristic zero gives a supersingular elliptic curve E a two dimensional H^1 on which the automorphism [-1] acts as -1. The theorem says that no functorial homotopy type can have these cohomology groups: for the supersingular curve y^2 + y = x^3 in characteristic two, already the group of automorphisms of E cannot act on a topological space Y whose first homology becomes two dimensional over K with [-1] acting as -1. Over a characteristic zero field homology with coefficients in K is the scalar extension of rational homology, which is how the condition is written. So a formal construction valid for every Weil cohomology theory has to leave spaces with rational homology (as the l-adic pro homotopy type does). -/
namespace OMA.S_mo_326695

open CategoryTheory

/-- The supersingular curve y^2 + y = x^3. -/
def curve (k : Type) [CommRing k] : WeierstrassCurve k := ⟨0, 0, 1, 0, 0⟩

/-- Automorphisms of the curve: admissible changes of variables fixing its equation. -/
abbrev AutE (k : Type) [CommRing k] : Type :=
  MulAction.stabilizer (WeierstrassCurve.VariableChange k) (curve k)

/-- Rational singular homology of a space. -/
noncomputable abbrev HQ (n : ℕ) : TopCat.{0} ⥤ ModuleCat.{0} ℚ :=
  (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)

theorem main : ∀ (k : Type) [Field k] [CharP k 2] (w : k), w ^ 2 + w + 1 = 0 →
    (∃ _ : (curve k).IsElliptic, (curve k).j = 0) ∧
    ∃ neg : AutE k,
      (∀ x y : k, (curve k).toAffine.negY x y =
        (neg.1.u : k) ^ 3 * y + (neg.1.u : k) ^ 2 * neg.1.s * x + neg.1.t ∧
        x = (neg.1.u : k) ^ 2 * x + neg.1.r) ∧
      ∀ (K : Type) [Field K] [CharZero K] (n : ℕ) (Y : SingleObj (AutE k) ⥤ TopCat.{0}),
        ¬ (Module.finrank K (TensorProduct ℚ K ((HQ n).obj (Y.obj (SingleObj.star _)))) = 2 ∧
           LinearMap.baseChange K ((HQ n).map (Y.map
              (show SingleObj.star (AutE k) ⟶ SingleObj.star (AutE k) from neg))).hom
            = -LinearMap.id) := by
  sorry

end OMA.S_mo_326695
