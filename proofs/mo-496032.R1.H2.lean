import OMAReductions.R_mo_496032_R1
import Mathlib

-- Credit: @bigdegenenergy
open scoped Manifold ContDiff
open OMA.S_mo_496032 OMA.R_mo_496032_R1 Set

namespace OMA.P_mo_496032_R1_H2

private lemma blend_ne_zero {u v : E3} (h : ∃ w : E3, 0 < inner ℝ w u ∧ 0 < inner ℝ w v)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : (1 - t) • u + t • v ≠ 0 := by
  obtain ⟨w, hu, hv⟩ := h
  have pos : 0 < inner ℝ w ((1 - t) • u + t • v) := by
    simp only [inner_add_right, real_inner_smul_right]
    by_cases ht0 : t = 0
    · simpa [ht0] using hu
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hu.le)
        (mul_pos (lt_of_le_of_ne ht.1 (Ne.symm ht0)) hv)
  intro hz
  simp [hz] at pos

theorem solve : H2 := by
  dsimp only [H2]
  intro S _ _ _ f g h
  obtain ⟨hf, hg, hsec, htan⟩ := h
  let L (t : ℝ) (x : S) := (1 - t) • f x + t • g x
  have hs : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, E3)) ∞
      (fun p : ℝ × S => L p.1 p.2) := by
    have ht : ContMDiff ((𝓘(ℝ, ℝ)).prod (𝓘(ℝ, E2))) (𝓘(ℝ, ℝ)) ∞
        (Prod.fst : ℝ × S → ℝ) := contMDiff_fst
    exact ((contMDiff_const.sub ht).smul (hf.comp contMDiff_snd)).add
      (ht.smul (hg.comp contMDiff_snd))
  refine ⟨L, hs.contMDiffOn, funext (fun x => by simp [L]),
    funext (fun x => by simp [L]), ?_⟩
  intro t ht
  have constant (c : ℝ) :
      ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, ℝ)) ∞ (fun _ : S => c) := contMDiff_const
  have hslice : ContMDiff (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ∞ (L t) :=
    ((constant (1 - t)).smul hf).add ((constant t).smul hg)
  have hinj : Function.Injective (L t) := by
    intro x y hxy
    by_contra hne
    apply blend_ne_zero (hsec x y hne) ht
    simpa only [L, smul_sub, add_sub_add_comm] using sub_eq_zero.mpr hxy
  refine ⟨⟨hslice, ?_⟩, (hslice.continuous.isClosedEmbedding hinj).isEmbedding⟩
  intro x
  have hdf : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x :=
    hf.mdifferentiableAt (by simp)
  have hdg : MDifferentiableAt (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x :=
    hg.mdifferentiableAt (by simp)
  change Function.Injective
    (mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) ((1 - t) • f + t • g) x)
  rw [mfderiv_add (hdf.const_smul (1 - t)) (hdg.const_smul t),
    const_smul_mfderiv hdf, const_smul_mfderiv hdg]
  intro v w hvw
  by_contra hne
  apply blend_ne_zero (htan x (v - w) (sub_ne_zero.mpr hne)) ht
  let df : TangentSpace (𝓘(ℝ, E2)) x →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) f x
  let dg : TangentSpace (𝓘(ℝ, E2)) x →L[ℝ] E3 := mfderiv (𝓘(ℝ, E2)) (𝓘(ℝ, E3)) g x
  let D : TangentSpace (𝓘(ℝ, E2)) x →L[ℝ] E3 := (1 - t) • df + t • dg
  change D v = D w at hvw
  change D (v - w) = 0
  rw [map_sub, hvw, sub_self]

end OMA.P_mo_496032_R1_H2

theorem OMA.solution : OMA.R_mo_496032_R1.H2 := OMA.P_mo_496032_R1_H2.solve
