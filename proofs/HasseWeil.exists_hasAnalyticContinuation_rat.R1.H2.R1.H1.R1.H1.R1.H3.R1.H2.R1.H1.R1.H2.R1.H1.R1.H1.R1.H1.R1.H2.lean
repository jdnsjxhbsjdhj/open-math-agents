import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @drdedge

/-!
# The cyclic field of a character

The kernel is normal in the subgroup, so the action restricts to its
fixed field. The Galois correspondence identifies the kernel of this
restricted action. Descent gives a faithful action of the image.
-/

namespace CyclicDescent

noncomputable section

open NumberField UniqueFactorizationMonoid
open scoped Classical

private def art_restrict {L : Subfield ℂ} (A : Subgroup (L ≃ₐ[ℚ] L))
    (K : IntermediateField ℚ L) (hst : ∀ (a : A) (x : K), a.1 (x : L) ∈ K) :
    A →* (K ≃ₐ[ℚ] K) where
  toFun a := {
    toFun x := ⟨a.1 (x : L), hst a x⟩
    invFun x := ⟨(a⁻¹).1 (x : L), hst a⁻¹ x⟩
    left_inv x := by
      apply Subtype.ext
      exact a.1.symm_apply_apply (x : L)
    right_inv x := by
      apply Subtype.ext
      exact a.1.apply_symm_apply (x : L)
    map_mul' x y := by
      apply Subtype.ext
      exact map_mul a.1 (x : L) (y : L)
    map_add' x y := by
      apply Subtype.ext
      exact map_add a.1 (x : L) (y : L)
    commutes' r := by
      apply Subtype.ext
      exact a.1.commutes r
  }
  map_one' := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rfl
  map_mul' a b := by
    apply AlgEquiv.ext
    intro x
    apply Subtype.ext
    rfl

lemma art_quot (L : Subfield ℂ) [NumberField L] [IsGalois ℚ L]
    (A : Subgroup (L ≃ₐ[ℚ] L)) (ρ : A →* ℂˣ) :
    ∃ (K : IntermediateField ℚ L) (θ : ρ.range →* (K ≃ₐ[ℚ] K)),
      IntermediateField.fixedField A ≤ K ∧ Function.Injective θ ∧ ∀ (a : A) (x : K),
        (θ (ρ.rangeRestrict a) x : L) = a.1 (x : L) := by
  let N := ρ.ker.map A.subtype
  let K := IntermediateField.fixedField N
  have hNA : N ≤ A := by
    rintro σ ⟨a, _, rfl⟩
    exact a.2
  have hst : ∀ (a : A) (x : K), a.1 (x : L) ∈ K := by
    intro a x
    apply (IntermediateField.mem_fixedField_iff N _).mpr
    rintro σ ⟨b, hb, rfl⟩
    have hc : a⁻¹ * b * a ∈ ρ.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, MonoidHom.mem_ker.mp hb,
        mul_one, inv_mul_cancel]
    have he := (IntermediateField.mem_fixedField_iff N (x : L)).mp x.2
      (a⁻¹ * b * a).1 ⟨a⁻¹ * b * a, hc, rfl⟩
    change a.1.symm (b.1 (a.1 (x : L))) = (x : L) at he
    have he' := congrArg a.1 he
    rw [AlgEquiv.apply_symm_apply] at he'
    exact he'
  let R := art_restrict A K hst
  let φ := ρ.rangeRestrict
  have hk (a : A) : φ a = 1 ↔ R a = 1 := by
    constructor
    · intro h
      have hρ : ρ a = 1 := congrArg (fun z : ρ.range => z.1) h
      have hN : a.1 ∈ N := ⟨a, MonoidHom.mem_ker.mpr hρ, rfl⟩
      apply AlgEquiv.ext
      intro x
      apply Subtype.ext
      exact (IntermediateField.mem_fixedField_iff N (x : L)).mp x.2 a.1 hN
    · intro h
      have hfix : a.1 ∈ K.fixingSubgroup := by
        apply (IntermediateField.mem_fixingSubgroup_iff K _).mpr
        intro x hx
        have hg : R a ⟨x, hx⟩ = ⟨x, hx⟩ := by rw [h] <;> rfl
        exact congrArg (fun z : K => (z : L)) hg
      have hn : a.1 ∈ N := by
        rw [← IntermediateField.fixingSubgroup_fixedField N]
        exact hfix
      obtain ⟨b, hb, heq⟩ := hn
      have hba : b = a := Subtype.ext heq
      rw [← hba]
      apply Subtype.ext
      exact MonoidHom.mem_ker.mp hb
  have hker : φ.ker ≤ R.ker := by
    intro a ha
    exact MonoidHom.mem_ker.mpr ((hk a).mp (MonoidHom.mem_ker.mp ha))
  have hs : Function.Surjective φ := ρ.rangeRestrict_surjective
  let θ : ρ.range →* (K ≃ₐ[ℚ] K) := φ.liftOfSurjective hs ⟨R, hker⟩
  have hθ (a : A) : θ (φ a) = R a := by
    exact φ.liftOfRightInverse_comp_apply (Function.surjInv hs)
      (Function.rightInverse_surjInv hs) ⟨R, hker⟩ a
  refine ⟨K, θ, IntermediateField.fixedField_le hNA, ?_, ?_⟩
  · intro x y hxy
    apply inv_mul_eq_one.mp
    obtain ⟨a, ha⟩ := hs (x⁻¹ * y)
    rw [← ha]
    apply (hk a).mpr
    rw [← hθ, ha, map_mul, map_inv, hxy, inv_mul_cancel]
  · intro a x
    change (θ (φ a) x : L) = _
    rw [hθ] <;> rfl

end

end CyclicDescent

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := CyclicDescent.art_quot
