import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @drdedge
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Module_free_of_isWeaklyRegular_of_isRegular_ofList_eq_maximalIdeal.lean
-- Source: https://github.com/anthropics/fermats-last-theorem/blob/6e837e75355538c7f80bab5b956861e86c4eacc2/P2M/Sol/S_Algebra_PatchingLevel_free_and_ker_eq_span.lean
-- Adapted from Fermat's Last Theorem in Lean 4, Copyright 2026 Anthropic, PBC.
-- Apache-2.0. Specialised to small modules and generalised the ideal descent step.

/-!
Over a local ring with regular parameters, every finite-length module has
projective dimension bounded by the number of parameters. Cutting a finite
module by a weakly regular sequence of the same length therefore forces
projective dimension zero. A basis coordinate then detects ideal containment.
-/

namespace PatchedModuleDescent

open CategoryTheory RingTheory.Sequence

private lemma finite_length_bound {B : Type} [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] (xs : List B) (hxs : RingTheory.Sequence.IsRegular B xs)
    (hspan : Ideal.ofList xs = IsLocalRing.maximalIdeal B)
    {V : Type} [AddCommGroup V] [Module B V] (hV : IsFiniteLength B V) :
    HasProjectiveDimensionLT (ModuleCat.of B V) (xs.length + 1) := by
  induction hV with
  | @of_subsingleton V _ _ _ =>
    haveI : HasProjectiveDimensionLT (ModuleCat.of B V) 0 :=
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of B V)).hasProjectiveDimensionLT_zero
    exact hasProjectiveDimensionLT_of_ge (ModuleCat.of B V) 0 _ (Nat.zero_le _)
  | @of_simple_quotient V _ _ P hsimple _ ih =>
    obtain ⟨I, hmax, ⟨e⟩⟩ := isSimpleModule_iff_quot_maximal.mp hsimple
    have hI : I = Ideal.ofList xs := (IsLocalRing.eq_maximalIdeal hmax).trans hspan.symm
    have hk : HasProjectiveDimensionLT (ModuleCat.of B (Shrink.{0} (B ⧸ Ideal.ofList xs)))
        (xs.length + 1) :=
      (projectiveDimension_le_iff _ _).mp
        (ModuleCat.projectiveDimension_quotient_eq_length.{0} xs hxs).le
    let E : Shrink.{0} (B ⧸ Ideal.ofList xs) ≃ₗ[B] V ⧸ P :=
      ((e.trans (Submodule.quotEquivOfEq I (Ideal.ofList xs) hI)).trans
        (Shrink.linearEquiv B _).symm).symm
    have hQ : HasProjectiveDimensionLT (ModuleCat.of B (V ⧸ P)) (xs.length + 1) :=
      hasProjectiveDimensionLT_of_iso E.toModuleIso _
    have hS := LinearMap.shortExact_shortComplexKer (Submodule.mkQ_surjective P)
    have hP : HasProjectiveDimensionLT (ModuleCat.of B (LinearMap.ker P.mkQ)) (xs.length + 1) :=
      hasProjectiveDimensionLT_of_iso (LinearEquiv.ofEq _ _ (Submodule.ker_mkQ P).symm).toModuleIso _
    exact hS.hasProjectiveDimensionLT_X₂ (xs.length + 1) hP hQ

private lemma free_of_parameters {B U : Type} [CommRing B] [IsNoetherianRing B]
    [IsLocalRing B] [AddCommGroup U] [Module B U] [Module.Finite B U] [Nontrivial U]
    (xs s : List B) (hxs : RingTheory.Sequence.IsRegular B xs)
    (hspan : Ideal.ofList xs = IsLocalRing.maximalIdeal B) (hlen : s.length = xs.length)
    (hs : ∀ x ∈ s, x ∈ IsLocalRing.maximalIdeal B) (hreg : IsWeaklyRegular U s)
    (hfl : IsFiniteLength B (U ⧸ (Ideal.ofList s • ⊤ : Submodule B U))) :
    Module.Free B U := by
  have hbound := finite_length_bound xs hxs hspan hfl
  have hpd := ModuleCat.projectiveDimension_quotient_eq_add_length_of_isWeaklyRegular
    (ModuleCat.of B U) s hreg hs
  have hle : projectiveDimension (ModuleCat.of B U) + (s.length : WithBot ℕ∞) ≤
      0 + (s.length : WithBot ℕ∞) := by
    rw [zero_add, ← hpd, hlen]
    exact (projectiveDimension_le_iff _ _).mpr hbound
  have h0 : HasProjectiveDimensionLT (ModuleCat.of B U) 1 :=
    (projectiveDimension_le_iff _ 0).mp (by
      simpa only [Nat.cast_zero] using ENat.WithBot.add_le_add_natCast_right_iff.mp hle)
  have hproj := projective_iff_hasProjectiveDimensionLT_one.mpr h0
  haveI : Module.Projective B U := (IsProjective.iff_projective (R := B) U).mpr hproj
  exact Module.free_of_flat_of_isLocalRing

private lemma detect_ideal {B U : Type} [CommRing B] [AddCommGroup U] [Module B U]
    [Nontrivial U] [Module.Free B U] (K J : Ideal B)
    (hle : K • (⊤ : Submodule B U) ≤ J • ⊤) : K ≤ J := by
  let e := Module.Free.chooseBasis B U
  obtain ⟨i⟩ := e.index_nonempty
  intro x hx
  have hmem : x • e i ∈ J • (⊤ : Submodule B U) :=
    hle (Submodule.smul_mem_smul hx Submodule.mem_top)
  have hcoord : e.coord i (x • e i) ∈ J := by
    refine Submodule.smul_induction_on (p := fun v => e.coord i v ∈ J) hmem ?_ ?_
    · intro y hy v _
      rw [map_smul, smul_eq_mul]
      exact J.mul_mem_right _ hy
    · intro v w hv hw
      rw [map_add]
      exact J.add_mem hv hw
  simpa only [map_smul, Module.Basis.coord_apply, Module.Basis.repr_self,
    Finsupp.single_eq_same, smul_eq_mul, mul_one] using hcoord

end PatchedModuleDescent

theorem OMA.solution :
    OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H2_R1_H4_R1_H4_R1.H2 := by
  intro B U bR bN bL uA uM uF uN xs s hxs hspan hlen hs hreg hfl K J hle
  haveI : Module.Free B U :=
    PatchedModuleDescent.free_of_parameters xs s hxs hspan hlen hs hreg hfl
  exact PatchedModuleDescent.detect_ideal (U := U) K J hle
