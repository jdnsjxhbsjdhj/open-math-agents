import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Proof of HasseWeil.exists_hasAnalyticContinuation_rat.R1.H2.R2.H2.R1.H2.R1.H3.R1.H1.R1.H1.R1.H2.R1.H2.R1.H1.R1.H1
-- Credit: @drdedge

/-!
Coordinate reduction is well defined: a residue of a coordinate is unique because
the denominators lie outside the kernel of the residue map. Define the map by choice
on points with a smooth residue, and send everything else to the origin.
-/

open scoped Classical
open WeierstrassCurve IsDedekindDomain NumberField Rat.HeightOneSpectrum

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R2_H2_R1_H2_R1_H3_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
  intro v Q ψ hQ W D hW k cres _ _ _ _ _ res X Y
  have hne : ∀ b, b ∉ Q → ψ b ≠ 0 := fun b hb h => hb (hQ ▸ RingHom.mem_ker.2 h)
  have uniq : ∀ z u u', res z u → res z u' → u = u' := by
    rintro z u u' ⟨a, b, hb, hz, ha⟩ ⟨a', b', hb', hz', ha'⟩
    have e : b' * a = b * a' := Subtype.ext (by
      show b'.val * a.val = b.val * a'.val
      rw [← hz, ← hz']; ring)
    have e2 := congrArg ψ e
    rw [map_mul, map_mul, ha, ha'] at e2
    have h0 : ψ b * ψ b' * (u - u') = 0 := by linear_combination e2
    rcases mul_eq_zero.1 h0 with h | h
    · exact absurd h (mul_ne_zero (hne b hb) (hne b' hb'))
    · exact sub_eq_zero.1 h
  let r : X → Y := fun P => match P with
    | .zero => 0
    | .some x y _ =>
      if hh : ∃ u w, res x u ∧ res y w ∧
          (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w then
        .some _ _ hh.choose_spec.choose_spec.2.2
      else 0
  refine ⟨r, rfl, ?_⟩
  rintro P x y h rfl
  constructor
  · intro u w hu hw hn
    have hh : ∃ u w, res x u ∧ res y w ∧
        (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular u w := ⟨u, w, hu, hw, hn⟩
    have e1 := uniq _ _ _ hh.choose_spec.choose_spec.1 hu
    have e2 := uniq _ _ _ hh.choose_spec.choose_spec.2.1 hw
    refine ⟨hn, ?_⟩
    dsimp only [r]
    rw [dif_pos hh]
    have key : ∀ a b, a = u → b = w → ∀ hab : (D.toAffine.baseChange (AlgebraicClosure k)).Nonsingular a b,
        (Affine.Point.some a b hab : Y) = Affine.Point.some u w hn := by
      rintro a b rfl rfl _; rfl
    exact key _ _ e1 e2 _
  · intro hno
    dsimp only [r]
    rw [dif_neg]
    rintro ⟨u, w, hu, hw, _⟩
    exact hno u w ⟨hu, hw⟩
