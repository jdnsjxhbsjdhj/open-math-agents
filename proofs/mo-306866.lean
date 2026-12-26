import OMAStatements.S_mo_306866
import Mathlib

namespace OMA_Helpers
open Polynomial OMA.S_mo_306866

lemma two (c : ℂ) : aeval c (2 : ℤ[X]) = 2 := map_ofNat _ 2

lemma ev (n : ℕ) (c : ℂ) : aeval c (mandelbrotPoly n) = (quadMap c)^[n] 0 := by
  induction n with
  | zero => simp [mandelbrotPoly]
  | succ n ih => rw [Function.iterate_succ_apply', ← ih]; simp [mandelbrotPoly, quadMap]

lemma newton (n : ℕ) (c : ℂ) : (newtonStep c)^[n] (0, 0) =
    ((quadMap c)^[n] 0, aeval c (derivative (mandelbrotPoly n))) := by
  induction n with
  | zero => simp [mandelbrotPoly]
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply', ← ev]
    simp [mandelbrotPoly, quadMap, newtonStep, derivative_pow, two]

lemma perturb (n : ℕ) (C δ : ℂ) : (perturbStep C δ)^[n] (0, 0) =
    ((quadMap C)^[n] 0, (quadMap (C + δ))^[n] 0 - (quadMap C)^[n] 0) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih, Function.iterate_succ_apply',
      Function.iterate_succ_apply']
    simp only [quadMap, perturbStep, Prod.mk.injEq, true_and]
    ring

lemma monic_deg (n : ℕ) : (mandelbrotPoly (n + 1)).Monic ∧
    (mandelbrotPoly (n + 1)).natDegree = 2 ^ n := by
  induction n with
  | zero => simp [mandelbrotPoly, monic_X]
  | succ n ih =>
    obtain ⟨hm, hd⟩ := ih
    have h2 : ((mandelbrotPoly (n + 1)) ^ 2).natDegree = 2 ^ (n + 1) := by
      rw [hm.natDegree_pow, hd]; ring
    have hlt : (X : ℤ[X]).natDegree < ((mandelbrotPoly (n + 1)) ^ 2).natDegree := by
      rw [h2, natDegree_X]; exact Nat.one_lt_two_pow (by omega)
    rw [mandelbrotPoly]
    exact ⟨(hm.pow 2).add_of_left (degree_lt_degree hlt),
      (natDegree_add_eq_left_of_natDegree_lt hlt).trans h2⟩

lemma simple (n : ℕ) (c : ℂ) (h : aeval c (mandelbrotPoly (n + 1)) = 0) :
    aeval c (derivative (mandelbrotPoly (n + 1))) ≠ 0 := by
  intro h'
  have hc : IsIntegral ℤ c := ⟨_, (monic_deg n).1, h⟩
  have hq : IsIntegral ℤ
      (aeval c (-(mandelbrotPoly n * derivative (mandelbrotPoly n)))) := by
    apply IsIntegral.of_mem_of_fg _ hc.fg_adjoin_singleton
    exact aeval_mem_adjoin_singleton ℤ c
  have he : aeval c (-(mandelbrotPoly n * derivative (mandelbrotPoly n))) =
      algebraMap ℚ ℂ (1 / 2) := by
    simp [mandelbrotPoly, derivative_pow, two] at h' ⊢
    linear_combination (-1 / 2) * h'
  rw [he, isIntegral_algebraMap_iff (algebraMap ℚ ℂ).injective,
    IsIntegrallyClosed.isIntegral_iff] at hq
  obtain ⟨y, hy⟩ := hq
  have h3 : ((2 * y : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by
    simp at hy; push_cast; rw [hy]; norm_num
  have := Int.cast_injective h3
  omega

lemma escape (n : ℕ) (c : ℂ) (h : 2 < ‖c‖) : ‖c‖ ≤ ‖(quadMap c)^[n + 1] 0‖ := by
  induction n with
  | zero => simp [quadMap]
  | succ n ih =>
    rw [Function.iterate_succ_apply']
    generalize (quadMap c)^[n + 1] 0 = z at *
    have := norm_sub_le (z ^ 2 + c) c
    rw [add_sub_cancel_right, norm_pow] at this
    unfold quadMap
    nlinarith

end OMA_Helpers

open Polynomial OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_306866.main := by
  refine ⟨newton, fun n C δ => by rw [perturb], fun n hn => ?_⟩
  obtain ⟨n, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨hm, hd⟩ := monic_deg n
  refine ⟨hm, hd, fun c hc => ⟨simple n c hc, ?_⟩, ?_⟩
  · by_contra h
    push Not at h
    have := escape n c h
    rw [← ev, hc, norm_zero] at this
    linarith
  · have hM := hm.map (Int.castRingHom ℂ)
    rw [Multiset.toFinset_card_of_nodup, IsAlgClosed.card_roots_eq_natDegree,
      hm.natDegree_map, hd]
    · rfl
    · rw [Multiset.nodup_iff_count_le_one]
      intro c
      rw [count_roots]
      by_contra h
      push Not at h
      obtain ⟨h1, h2⟩ := (one_lt_rootMultiplicity_iff_isRoot hM.ne_zero).1 h
      rw [derivative_map] at h2
      rw [IsRoot.def, eval_map] at h1 h2
      exact simple n c h1 h2
