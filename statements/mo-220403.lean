import Mathlib

/-!
Source: https://mathoverflow.net/questions/220403
Credit: @Kay0k1

Middle intersection form criterion for the inverse images. If the
pullback maps from the two submanifolds are linear isomorphisms
scaling their forms by positive factors and the original forms are
isometric, the signatures agree. This covers degree-one restrictions
with middle cohomology isomorphisms and oriented diffeomorphic bases.
Neither property of the restrictions follows here from the ambient
homotopy equivalence. Signature uses maximal definite frame dimensions.
-/

namespace OMA.S_mo_220403

def indexSet (V : Type) [AddCommGroup V] [Module ℝ V] (q : V → ℝ) : Set ℕ :=
  {k | ∃ f : (Fin k → ℝ) →ₗ[ℝ] V, ∀ x, x ≠ 0 → 0 < q (f x)}

noncomputable def signature (V : Type) [AddCommGroup V] [Module ℝ V] (q : V → ℝ) : ℤ :=
  Int.ofNat (sSup (indexSet V q)) - Int.ofNat (sSup (indexSet V (fun v => -q v)))

theorem main :
    ∀ (X Y A B : Type) [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
      [AddCommGroup A] [Module ℝ A] [AddCommGroup B] [Module ℝ B]
      (qx : X → ℝ) (qy : Y → ℝ) (qa : A → ℝ) (qb : B → ℝ)
      (d : X ≃ₗ[ℝ] Y) (p : X ≃ₗ[ℝ] A) (r : Y ≃ₗ[ℝ] B)
      (c e : ℝ), 0 < c → 0 < e →
      (∀ x, qy (d x) = qx x) → (∀ x, qa (p x) = c * qx x) →
      (∀ y, qb (r y) = e * qy y) → signature A qa = signature B qb := by
  sorry

end OMA.S_mo_220403
