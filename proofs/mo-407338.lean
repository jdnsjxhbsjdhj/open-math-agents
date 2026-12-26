import OMAStatements.S_mo_407338
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_407338

lemma tang (p q : Fin 3 → ℝ) (c : ℝ) (hp : dot3 p p = 1) (hq : dot3 q q = 1)
    (hc : dot3 p q = c) (h1 : 0 < 1 - c ^ 2) : isUnitTangent p (outwardTangent p q) := by
  have hs := Real.mul_self_sqrt h1.le
  have hs0 : Real.sqrt (1 - c ^ 2) ≠ 0 := (Real.sqrt_pos.mpr h1).ne'
  unfold isUnitTangent outwardTangent
  simp only [hc]
  generalize Real.sqrt (1 - c ^ 2) = s at hs hs0
  simp only [dot3, Fin.sum_univ_three] at *
  constructor
  · field_simp
    linear_combination hc - c * hp
  · field_simp
    linear_combination hq - 2 * c * hc + c ^ 2 * hp - hs

lemma tetSelf (a : Fin 4) : dot3 (tetVert a) (tetVert a) = 1 := by
  have h := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  fin_cases a <;> simp [dot3, tetVert, Fin.sum_univ_three, div_mul_div_comm] <;> norm_num

lemma tetDot (a b : Fin 4) (hab : a ≠ b) : dot3 (tetVert a) (tetVert b) = -1 / 3 := by
  fin_cases a <;> fin_cases b <;>
    first
    | exact absurd rfl hab
    | (simp [dot3, tetVert, Fin.sum_univ_three, div_mul_div_comm] <;> norm_num)

lemma cubeSelf (v : Fin 3 → Bool) : dot3 (cubeVert v) (cubeVert v) = 1 := by
  simp only [dot3, cubeVert, Fin.sum_univ_three, div_mul_div_comm,
    Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  cases v 0 <;> cases v 1 <;> cases v 2 <;> norm_num

lemma cubeDot (v : Fin 3 → Bool) (c : Fin 3) :
    dot3 (cubeVert v) (cubeVert (cubeNeighbor v c)) = 1 / 3 := by
  simp only [dot3, cubeVert, cubeNeighbor, Fin.sum_univ_three, div_mul_div_comm,
    Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)]
  by_cases h0 : v 0 = true <;> by_cases h1 : v 1 = true <;> by_cases h2 : v 2 = true <;>
    fin_cases c <;> simp [h0, h1, h2] <;> norm_num

lemma tetSum (a : Fin 4) :
    (∑ b ∈ Finset.univ.erase a, outwardTangent (tetVert a) (tetVert b)) = 0 := by
  have h : ∀ b ∈ Finset.univ.erase a, outwardTangent (tetVert a) (tetVert b) =
      fun k => (tetVert b k - (-1/3) * tetVert a k) / Real.sqrt (1 - (-1/3 : ℝ) ^ 2) := by
    intro b hb
    simp only [outwardTangent, tetDot a b (Finset.ne_of_mem_erase hb).symm]
  rw [Finset.sum_congr rfl h, Finset.sum_erase_eq_sub (Finset.mem_univ a)]
  funext k
  simp only [Pi.sub_apply, Finset.sum_apply, Fin.sum_univ_four, Pi.zero_apply]
  generalize Real.sqrt (1 - (-1/3 : ℝ) ^ 2) = s
  fin_cases a <;> fin_cases k <;> simp [tetVert] <;> ring

lemma cubeSum (v : Fin 3 → Bool) :
    (∑ c : Fin 3, outwardTangent (cubeVert v) (cubeVert (cubeNeighbor v c))) = 0 := by
  funext k
  simp only [Finset.sum_apply, outwardTangent, cubeDot, Fin.sum_univ_three, Pi.zero_apply]
  generalize Real.sqrt (1 - (1/3 : ℝ) ^ 2) = s
  by_cases h0 : v 0 = true <;> by_cases h1 : v 1 = true <;> by_cases h2 : v 2 = true <;>
    fin_cases k <;> simp [cubeVert, cubeNeighbor, h0, h1, h2] <;> ring

lemma poles : geoDist northPole southPole = Real.pi := by
  simp [geoDist, dot3, northPole, southPole, Fin.sum_univ_three]

lemma eqBal (p : Fin 3 → ℝ) (h : p = northPole ∨ p = southPole) : isBalanced p eqTangents := by
  refine ⟨?_, ?_, ?_⟩
  · rcases h with rfl | rfl <;> simp [onSphere, dot3, northPole, southPole, Fin.sum_univ_three]
  · intro i
    rcases h with rfl | rfl <;> fin_cases i <;>
      simp [isUnitTangent, dot3, northPole, southPole, eqTangents, Fin.sum_univ_three]
  · funext k
    fin_cases k <;> simp [eqTangents, Fin.sum_univ_two]

lemma thBal (p : Fin 3 → ℝ) (h : p = northPole ∨ p = southPole) :
    isBalanced p thetaTangents := by
  have hs := Real.mul_self_sqrt (show (0:ℝ) ≤ 3 by norm_num)
  refine ⟨(eqBal p h).1, ?_, ?_⟩
  · intro i
    rcases h with rfl | rfl <;> fin_cases i <;>
      simp [isUnitTangent, dot3, northPole, southPole, thetaTangents, Fin.sum_univ_three] <;>
      nlinarith
  · funext k
    fin_cases k <;> simp [thetaTangents, Fin.sum_univ_three] <;> ring

lemma arcLt : Real.pi / 3 < Real.arccos (1 / 3) := by
  have h : Real.arccos (1 / 2) = Real.pi / 3 := by
    rw [← Real.cos_pi_div_three]
    exact Real.arccos_cos (by positivity) (by linarith [Real.pi_pos])
  rw [← h]
  exact Real.arccos_lt_arccos (by norm_num) (by norm_num) (by norm_num)

lemma arcNeg : Real.arccos (-1 / 3) = Real.pi - Real.arccos (1 / 3) := by
  rw [← Real.arccos_neg]; norm_num

end OMA_Helpers

open OMA.S_mo_407338 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_407338.main := by
  have h1 := arcLt
  have h2 : Real.arccos (1 / 3) < Real.pi / 2 := Real.arccos_lt_pi_div_two.mpr (by norm_num)
  have h3 := arcNeg
  refine ⟨?_, ?_, ?_, ⟨eqBal _ (.inl rfl), eqBal _ (.inr rfl), by rw [poles]⟩,
    ⟨thBal _ (.inl rfl), thBal _ (.inr rfl), by rw [poles]⟩,
    ⟨tetSelf, fun a b h => by rw [geoDist, tetDot a b h], fun a => ⟨fun b hb =>
      tang _ _ _ (tetSelf a) (tetSelf b) (tetDot a b hb.symm) (by norm_num), tetSum a⟩,
      by linarith, by linarith⟩,
    ⟨cubeSelf, fun v c => by rw [geoDist, cubeDot], fun v => ⟨cubeSelf v, fun c =>
      tang _ _ _ (cubeSelf v) (cubeSelf _) (cubeDot v c) (by norm_num), cubeSum v⟩,
      by linarith, by linarith, by linarith⟩, ?_⟩
  · rintro p u ⟨-, h, hs⟩
    have := (h 0).2
    simp at hs
    simp [hs, dot3] at this
  · rintro p u ⟨-, h, hs⟩
    have a0 := (h 0).2
    have e := fun k => congrFun hs k
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.zero_apply] at e
    simp only [dot3, Fin.sum_univ_three] at *
    linear_combination u 0 0 * e 0 + u 0 1 * e 1 + u 0 2 * e 2 - a0
  · rintro p u ⟨-, h, hs⟩
    have a0 := (h 0).2
    have a1 := (h 1).2
    have a2 := (h 2).2
    have e := fun k => congrFun hs k
    simp only [Fin.sum_univ_three, Pi.add_apply, Pi.zero_apply] at e
    simp only [dot3, Fin.sum_univ_three] at a0 a1 a2 ⊢
    have b0 : ∀ k, u 2 k = - u 0 k - u 1 k := fun k => by linarith [e k]
    simp only [b0] at a2 ⊢
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · intro V E F₂ F₃ F₄ F₅ F g1 g2 g3
    have k : 4 * F₂ + 3 * F₃ + 2 * F₄ + F₅ = 12 := by omega
    refine ⟨k, ?_, by omega, by omega, by omega⟩
    have k' : (4 * F₂ + 3 * F₃ + 2 * F₄ + F₅ : ℝ) = 12 := by exact_mod_cast k
    linear_combination Real.pi / 3 * k'
