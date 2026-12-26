import OMAStatements.S_mo_273396
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_273396

lemma hess_eq (t : ℝ) (v : ℝ × ℝ) : hess t v =
    2 * (Real.cos (Real.pi * t) * v.1 + Real.sin (Real.pi * t) * v.2) ^ 2
      - (v.1 ^ 2 + v.2 ^ 2) := by
  have h := Real.sin_sq_add_cos_sq (Real.pi * t)
  have e : 2 * Real.pi * t = 2 * (Real.pi * t) := by ring
  unfold hess
  rw [e, Real.cos_two_mul, Real.sin_two_mul]
  linear_combination (-2 * v.2 ^ 2) * h

lemma flip (v : ℝ → ℝ × ℝ) (hv : IsFrame v) : v 1 = -v 0 := by
  obtain ⟨hc, h⟩ := hv
  have hz : ∀ t, Real.cos (Real.pi * t) * (v t).1 + Real.sin (Real.pi * t) * (v t).2 = 0 := by
    intro t
    obtain ⟨h1, h2⟩ := h t
    rw [hess_eq, h1] at h2
    exact pow_eq_zero_iff (two_ne_zero) |>.mp (by linarith)
  let s : ℝ → ℝ := fun t => Real.cos (Real.pi * t) * (v t).2 - Real.sin (Real.pi * t) * (v t).1
  have hs : Continuous s := by
    have h1 := hc.fst
    have h2 := hc.snd
    fun_prop
  have hsq : Set.EqOn (s ^ 2) 1 Set.univ := by
    intro t _
    have h3 := Real.sin_sq_add_cos_sq (Real.pi * t)
    have h4 := hz t
    have h1 := (h t).1
    simp only [Pi.pow_apply, Pi.one_apply, s]
    linear_combination ((v t).1 ^ 2 + (v t).2 ^ 2) * h3 + h1 -
      (Real.cos (Real.pi * t) * (v t).1 + Real.sin (Real.pi * t) * (v t).2) * h4
  have a0 := hz 0
  have a1 := hz 1
  have key : s 1 = s 0 := by
    rcases isPreconnected_univ.eq_one_or_eq_neg_one_of_sq_eq hs.continuousOn hsq with k | k
    · rw [k (Set.mem_univ 1), k (Set.mem_univ 0)]; rfl
    · rw [k (Set.mem_univ 1), k (Set.mem_univ 0)]; rfl
  simp [s] at a0 a1 key
  ext
  · simp [a0, a1]
  · simp only [Prod.snd_neg]; linarith

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_273396.main := by
  refine ⟨fun p => ?_, ⟨fun t => (-Real.sin (Real.pi * t), Real.cos (Real.pi * t)), ?_, ?_⟩,
    OMA_Helpers.flip, ?_⟩
  · simp [OMA.S_mo_273396.hess]
  · fun_prop
  · intro t
    have h := Real.sin_sq_add_cos_sq (Real.pi * t)
    refine ⟨by simp, ?_⟩
    rw [OMA_Helpers.hess_eq]
    dsimp only
    linear_combination -h
  · rintro ⟨v, hv, he⟩
    have hf := OMA_Helpers.flip v hv
    have h1 := (hv.2 0).1
    rw [he] at hf
    have a := congrArg Prod.fst hf
    have b := congrArg Prod.snd hf
    simp only [Prod.fst_neg, Prod.snd_neg] at a b
    have a' : (v 0).1 = 0 := by linarith
    have b' : (v 0).2 = 0 := by linarith
    rw [a', b'] at h1
    norm_num at h1
