import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @drdedge

namespace ExtendRing

/-- Adjoin all prime-indexed integral values at once and lift the chosen
maximal ideal, preserving every congruence from the original ring. -/
theorem extend (b : ℕ → ℂ) (R : Subring ℂ) (I : Ideal R) (hm : I.IsMaximal)
    (h3 : (3 : R) ∈ I) (hi : ∀ p : ℕ, p.Prime → IsIntegral ℤ (b p)) :
    ∃ (R' : Subring ℂ) (J : Ideal R'), J.IsMaximal ∧ (3 : R') ∈ J ∧
      (∀ p : ℕ, p.Prime → b p ∈ R') ∧
      ∀ z : R, z ∈ I → ∃ h : (z : ℂ) ∈ R', (⟨(z : ℂ), h⟩ : R') ∈ J := by
  let T : Set ℂ := {z | ∃ p : ℕ, p.Prime ∧ b p = z}
  let S : Subalgebra R ℂ := Algebra.adjoin R T
  haveI : Algebra.IsIntegral R S := by
    change Algebra.IsIntegral R (Algebra.adjoin R T)
    apply Algebra.IsIntegral.adjoin
    rintro z ⟨p, hp, rfl⟩
    exact (hi p hp).tower_top
  have hker : RingHom.ker (algebraMap R S) ≤ I := by
    intro z hz
    have hz' : algebraMap R S z = 0 := RingHom.mem_ker.mp hz
    have he : z = 0 := Subtype.ext (congrArg (fun x : S => (x : ℂ)) hz')
    rw [he]
    exact I.zero_mem
  haveI : I.IsMaximal := hm
  obtain ⟨J, hJ, hcom⟩ := Ideal.exists_ideal_over_maximal_of_isIntegral (S := S) I hker
  have lift (z : R) (hz : z ∈ I) : algebraMap R S z ∈ J := by
    change z ∈ J.comap (algebraMap R S)
    rwa [hcom]
  refine ⟨S.toSubring, J, hJ, ?_, ?_, ?_⟩
  · have h := lift 3 h3
    rw [map_ofNat] at h
    exact h
  · intro p hp
    change b p ∈ Algebra.adjoin R T
    exact Algebra.subset_adjoin (show b p ∈ T from ⟨p, hp, rfl⟩)
  · intro z hz
    exact ⟨S.algebraMap_mem z, lift z hz⟩

end ExtendRing

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R1_H1_R1_H3_R1_H2_R1_H4_R1_H2_R1_H2_R1.H2 :=
  ExtendRing.extend
