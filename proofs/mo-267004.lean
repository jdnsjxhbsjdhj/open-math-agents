import OMAStatements.S_mo_267004
import Mathlib

namespace OMA.P_mo_267004

open OMA.S_mo_267004

end OMA.P_mo_267004

open OMA.P_mo_267004 OMA.S_mo_267004 in
theorem OMA.solution : type_of% @OMA.S_mo_267004.main := by
  intro a b c x y
  have hdet_ray : vorRayMat.det = 1 := by decide
  have hdet_S : glS.det = -1 := by decide
  have hdet_T : glT.det = -1 := by decide
  have hdet_ST : (glS * glT).det = 1 := by decide
  have hdet_TS : (glT * glS).det = 1 := by decide
  have hST : glS * glT = !![0, -1; 1, -1] := by decide
  have hTS : glT * glS = !![-1, 1; -1, 0] := by decide
  refine ⟨⟨hdet_ray, by rw [hdet_ray]; exact isUnit_one⟩, ?_, ?_,
    ⟨hdet_S, hdet_T, by decide, by decide, by decide⟩,
    ⟨by unfold vorQ; ring, by unfold vorQ; ring, by unfold vorQ; ring⟩,
    ⟨by unfold vorQ; ring, by unfold vorQ; ring, by unfold vorQ; ring⟩,
    ⟨by unfold vorQ; ring, by unfold vorQ; ring⟩,
    ?_,
    ⟨⟨by unfold vorQ; ring, by unfold vorQ; ring, by unfold vorQ; ring⟩,
     ⟨by unfold vorQ; ring, by unfold vorQ; ring, by unfold vorQ; ring⟩⟩⟩
  · intro ha hb hc; unfold vorQ; positivity
  · intro ha hb hc
    constructor
    · intro hpd
      by_contra hle
      push Not at hle
      have hab : a * b = 0 := by nlinarith
      have hac : a * c = 0 := by nlinarith
      have hbc : b * c = 0 := by nlinarith
      rcases mul_eq_zero.mp hab with ha0 | hb0
      · subst ha0
        rcases mul_eq_zero.mp hbc with hb0 | hc0
        · subst hb0
          have := hpd 1 1 (Or.inl one_ne_zero)
          unfold vorQ at this; norm_num at this
        · subst hc0
          have := hpd 1 0 (Or.inl one_ne_zero)
          unfold vorQ at this; norm_num at this
      · subst hb0
        rcases mul_eq_zero.mp hac with ha0 | hc0
        · subst ha0
          have := hpd 1 1 (Or.inl one_ne_zero)
          unfold vorQ at this; norm_num at this
        · subst hc0
          have := hpd 0 1 (Or.inr one_ne_zero)
          unfold vorQ at this; norm_num at this
    · intro hpos u v huv
      unfold vorQ
      have h1 : 0 ≤ a * u ^ 2 := by positivity
      have h2 : 0 ≤ b * v ^ 2 := by positivity
      have h3 : 0 ≤ c * (u - v) ^ 2 := by positivity
      by_contra hle
      push Not at hle
      have hz1 : a * u ^ 2 = 0 := by linarith
      have hz2 : b * v ^ 2 = 0 := by linarith
      have hz3 : c * (u - v) ^ 2 = 0 := by linarith
      have hcase : a * b = 0 ∧ a * c = 0 ∧ b * c = 0 := by
        refine ⟨?_, ?_, ?_⟩
        · by_contra h
          have ha' : a ≠ 0 := left_ne_zero_of_mul h
          have hb' : b ≠ 0 := right_ne_zero_of_mul h
          have hu : u = 0 := by nlinarith [(mul_eq_zero.mp hz1).resolve_left ha']
          have hv : v = 0 := by nlinarith [(mul_eq_zero.mp hz2).resolve_left hb']
          rcases huv with h0 | h0 <;> exact h0 (by assumption)
        · by_contra h
          have ha' : a ≠ 0 := left_ne_zero_of_mul h
          have hc' : c ≠ 0 := right_ne_zero_of_mul h
          have hu : u = 0 := by nlinarith [(mul_eq_zero.mp hz1).resolve_left ha']
          have huv0 : u - v = 0 := by nlinarith [(mul_eq_zero.mp hz3).resolve_left hc']
          have hv : v = 0 := by linarith
          rcases huv with h0 | h0 <;> exact h0 (by assumption)
        · by_contra h
          have hb' : b ≠ 0 := left_ne_zero_of_mul h
          have hc' : c ≠ 0 := right_ne_zero_of_mul h
          have hv : v = 0 := by nlinarith [(mul_eq_zero.mp hz2).resolve_left hb']
          have huv0 : u - v = 0 := by nlinarith [(mul_eq_zero.mp hz3).resolve_left hc']
          have hu : u = 0 := by linarith
          rcases huv with h0 | h0 <;> exact h0 (by assumption)
      linarith
  · intro i j
    fin_cases i <;> fin_cases j
    · exact ⟨1, by simp, fun u v => by simp [vorRay]⟩
    · exact ⟨glS, by rw [hdet_S]; exact isUnit_neg_one, fun u v => by simp [vorRay, glS]⟩
    · exact ⟨glT, by rw [hdet_T]; exact isUnit_neg_one, fun u v => by simp [vorRay, glT]; ring⟩
    · exact ⟨glS, by rw [hdet_S]; exact isUnit_neg_one, fun u v => by simp [vorRay, glS]⟩
    · exact ⟨1, by simp, fun u v => by simp [vorRay]⟩
    · exact ⟨glS * glT, by rw [hdet_ST]; exact isUnit_one, fun u v => by rw [hST]; simp [vorRay]; ring⟩
    · exact ⟨glT, by rw [hdet_T]; exact isUnit_neg_one, fun u v => by simp [vorRay, glT]⟩
    · exact ⟨glT * glS, by rw [hdet_TS]; exact isUnit_one, fun u v => by rw [hTS]; simp [vorRay]⟩
    · exact ⟨1, by simp, fun u v => by simp [vorRay]⟩
