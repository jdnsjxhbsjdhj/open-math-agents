import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1

open Polynomial NumberField
open scoped nonZeroDivisors

set_option maxHeartbeats 800000 in
private def conjugateIdeal {F : Type} [Field F] [NumberField F] (σ : F ≃ₐ[ℚ] F)
    (I : (Ideal (RingOfIntegers F))⁰) : (Ideal (RingOfIntegers F))⁰ := by
  let e : RingOfIntegers F ≃+* RingOfIntegers F := RingOfIntegers.mapRingEquiv σ.toRingEquiv
  have hI : I.val ≠ 0 := mem_nonZeroDivisors_iff_ne_zero.mp I.prop
  have he : Function.Injective e.toRingHom := e.injective
  refine ⟨I.val.map e.toRingHom, mem_nonZeroDivisors_iff_ne_zero.mpr ?_⟩
  intro h
  exact hI ((Ideal.map_eq_bot_iff_of_injective (I := I.val) he).mp h)

private theorem card_of_ker_eq_cube_range {A G : Type} [CommGroup A] [Group G]
    [Finite A] (f : A →* G) (hs : Function.Surjective f)
    (hk : f.ker = (powMonoidHom 3 : A →* A).range) :
    Nat.card G = Nat.card {x : A // x ^ 3 = 1} := by
  let p : A →* A := powMonoidHom 3
  have hr := p.ker.card_mul_index
  rw [Subgroup.index_ker] at hr
  have hf := f.ker.card_mul_index
  rw [Subgroup.index_ker, hk] at hf
  have hg : Nat.card f.range = Nat.card G :=
    Nat.card_congr (MulEquiv.ofBijective f.range.subtype
      ⟨Subtype.val_injective, fun g => by obtain ⟨a, rfl⟩ := hs g; exact ⟨⟨f a, ⟨a, rfl⟩⟩, rfl⟩⟩).toEquiv
  rw [hg] at hf
  have hpos : 0 < Nat.card p.range := Nat.card_pos
  have hc : Nat.card p.ker = Nat.card G := by
    apply Nat.eq_of_mul_eq_mul_right hpos
    rw [hr, mul_comm, hf]
  exact hc.symm

private theorem quadratic_flip (m : ℤ) [Fact (Irreducible (X ^ 2 - C (m : ℚ)))] :
    let F := AdjoinRoot (X ^ 2 - C (m : ℚ))
    ∃ σ : F ≃ₐ[ℚ] F, σ ≠ 1 ∧ σ (AdjoinRoot.root (X ^ 2 - C (m : ℚ))) =
      -AdjoinRoot.root (X ^ 2 - C (m : ℚ)) := by
  let p : ℚ[X] := X ^ 2 - C (m : ℚ)
  let F := AdjoinRoot p
  let r : F := AdjoinRoot.root p
  have hr : r ^ 2 = algebraMap ℚ F (m : ℚ) := by
    change r ^ 2 = AdjoinRoot.of p (m : ℚ)
    have h := AdjoinRoot.eval₂_root p
    change (X ^ 2 - C (m : ℚ)).eval₂ (AdjoinRoot.of p) r = 0 at h
    simpa only [eval₂_sub, eval₂_X_pow, eval₂_C, sub_eq_zero] using h
  let s : F →ₐ[ℚ] F := AdjoinRoot.liftAlgHom p (Algebra.ofId ℚ F) (-r) (by
    change (X ^ 2 - C (m : ℚ)).eval₂ (algebraMap ℚ F) (-r) = 0
    rw [eval₂_sub, eval₂_X_pow, eval₂_C]
    simp [hr])
  have hs : s r = -r := AdjoinRoot.liftAlgHom_root _ _ _ _
  have hinv : s.comp s = AlgHom.id ℚ F := by
    apply AdjoinRoot.algHom_ext
    change s (s r) = r
    rw [hs, map_neg, hs, neg_neg]
  let σ : F ≃ₐ[ℚ] F := AlgEquiv.ofAlgHom s s hinv hinv
  refine ⟨σ, ?_, hs⟩
  intro heq
  have hself : σ r = r := by rw [heq]; rfl
  have hneg : r = -r := hself.symm.trans hs
  have hr0 : r = 0 := by linear_combination hneg / 2
  rw [hr0, zero_pow (by decide : 2 ≠ 0)] at hr
  have hm0 : m = 0 := Int.cast_eq_zero.mp
    ((algebraMap ℚ F).injective (hr.symm.trans (map_zero (algebraMap ℚ F)).symm))
  exact not_irreducible_pow (x := (X : ℚ[X])) (by decide : 2 ≠ 1)
    (by simpa [hm0] using (Fact.out : Irreducible (X ^ 2 - C (m : ℚ))))

/-- Existence and equivariance of Artin reciprocity for the exponent-three Hilbert class field. -/
def H1 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F],
    ∃ (L : Type) (_ : Field L) (_ : NumberField L) (_ : Algebra F L)
      (_ : IsScalarTower ℚ F L) (_ : IsGalois F L)
      (artin : ClassGroup (RingOfIntegers F) →* (L ≃ₐ[F] L)),
      Function.Surjective artin ∧
      artin.ker = (powMonoidHom 3 : ClassGroup (RingOfIntegers F) →*
        ClassGroup (RingOfIntegers F)).range ∧
      (∀ (p : Ideal (RingOfIntegers F)), p.IsPrime → p ≠ ⊥ →
        ∀ (P : Ideal (RingOfIntegers L)), P.IsPrime → P.LiesOver p →
          P.ramificationIdx (RingOfIntegers F) = 1) ∧
      ∀ σ : F ≃ₐ[ℚ] F, ∃ ρ : L ≃ₐ[ℚ] L,
        (∀ x : F, ρ (algebraMap F L x) = algebraMap F L (σ x)) ∧
        ∀ (I : (Ideal (RingOfIntegers F))⁰) (y : L),
          ρ (artin (ClassGroup.mk0 I) y) =
            artin (ClassGroup.mk0 (conjugateIdeal σ I)) (ρ y)

/-- In a quadratic number field, the product of an ideal and its conjugate is principal. -/
def H2 : Prop :=
  ∀ (F : Type) [Field F] [NumberField F], Module.finrank ℚ F = 2 →
    ∀ (σ : F ≃ₐ[ℚ] F), σ ≠ 1 →
      ∀ I : (Ideal (RingOfIntegers F))⁰,
        ((conjugateIdeal σ I : Ideal (RingOfIntegers F)) * I).IsPrincipal

section

set_option maxHeartbeats 800000 in
theorem main : H1 → H2 →
    OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1.H4 := by
  intro h₁ h₂ m _ hm
  letI : Fact (Irreducible (X ^ 2 - C (m : ℚ))) := ⟨hm⟩
  let F := AdjoinRoot (X ^ 2 - C (m : ℚ))
  letI : NumberField F := by
    haveI : FiniteDimensional ℚ F :=
      (AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (by norm_num) (m : ℚ))).finite
    exact ⟨⟩
  have hdeg : Module.finrank ℚ F = 2 := by
    let b := AdjoinRoot.powerBasis (X_pow_sub_C_ne_zero (n := 2) (by decide) (m : ℚ))
    rw [b.finrank, AdjoinRoot.powerBasis_dim, natDegree_X_pow_sub_C]
  obtain ⟨σ, hσ1, hσ⟩ := quadratic_flip m
  obtain ⟨L, fL, nL, aL, tL, gL, artin, hsurj, hker, hram, hlift⟩ := h₁ F
  letI := fL
  letI := nL
  letI := aL
  letI := tL
  letI := gL
  obtain ⟨ρ, hρ, hequiv⟩ := hlift σ
  refine ⟨L, fL, nL, aL, tL, gL, ?_, ?_, card_of_ker_eq_cube_range artin hsurj hker,
    hram, ρ, ?_, ?_⟩
  · rintro g h
    obtain ⟨a, rfl⟩ := hsurj g
    obtain ⟨b, rfl⟩ := hsurj h
    rw [← map_mul, ← map_mul, mul_comm a b]
  · intro g
    obtain ⟨a, rfl⟩ := hsurj g
    rw [← map_pow]
    apply MonoidHom.mem_ker.mp
    rw [hker]
    exact ⟨a, rfl⟩
  · rw [hρ, hσ, map_neg]
  · intro g y
    obtain ⟨c, rfl⟩ := hsurj g
    obtain ⟨I, rfl⟩ := ClassGroup.mk0_surjective c
    have hi := h₂ F hdeg σ hσ1 I
    have hc : ClassGroup.mk0 (conjugateIdeal σ I) = (ClassGroup.mk0 I)⁻¹ := by
      rw [eq_inv_iff_mul_eq_one, ← map_mul, ClassGroup.mk0_eq_one_iff]
      exact hi
    simpa only [hc, map_inv] using hequiv I y

end

end OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H4_R1_H4_R1
