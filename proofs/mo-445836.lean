import OMAStatements.S_mo_445836
import Mathlib

section
open OMA.S_mo_445836

lemma parRankPosQ {m} (E : ParBundle m) : (0 : ℚ) < E.rank := by exact_mod_cast E.rank_pos

theorem OMA.solution : type_of% @OMA.S_mo_445836.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro m E1 E2 E hr hd ha1 ha2 hm
    have h : parDeg E = parDeg E1 + parDeg E2 := by
      simp [parDeg, hd, hm, ← ha1, ← ha2, add_mul, Finset.sum_add_distrib]; ring
    have := parRankPosQ E1
    have := parRankPosQ E2
    have : (parSlope E - parSlope E1) * E1.rank = (parSlope E2 - parSlope E) * E2.rank := by
      simp only [parSlope, h, hr, Nat.cast_add]; field_simp; ring
    refine ⟨h, ?_, ?_, ?_⟩ <;> constructor <;> intro <;> nlinarith
  · intro m E d
    have := parRankPosQ E
    simp [parSlope, parDeg, twist]; field_simp; ring
  · intro m p E c hsum
    have := parRankPosQ E
    simp only [parSlope, parDeg, shiftWt, mul_add, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Nat.cast_sum, hsum, Nat.cast_mul]
    field_simp; ring
  · intro m; norm_num [moduliDim]; omega
  · intro g r m hr hm
    have : 2 ≤ (r : ℤ) * (r - 1) := by nlinarith
    simp [moduliDim]
    apply mul_pos <;> omega

end
