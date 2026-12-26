import OMAStatements.S_mo_491924
import Mathlib

section
open OMA.S_mo_491924 Finset

theorem OMA.solution : type_of% @OMA.S_mo_491924.main := by
  have e : ∀ α β x y : ℝ, (α * x + β * y) ^ 2 = α ^ 2 * x ^ 2 + 2 * α * β * (x * y) + β ^ 2 * y ^ 2 := by intros; ring
  suffices H : _ from ⟨H, fun r K L a b hK hL ha hb => by
    have hS := (H r K L hK hL).1
    simp only [posCone, hodgeQ, ← sq, e, sum_add_distrib, ← mul_sum] at *
    constructor <;> nlinarith [mul_pos ha ha, mul_pos ha hb, mul_pos hb hb, hK.1, hL.1, hK.2, hL.2],
    fun r Y => by simp [hodgeQ, posCone], fun m I d hm _ => mul_pos_iff_of_pos_left (by positivity)⟩
  intro r K L ⟨hP, hk⟩ ⟨hR, hl⟩
  have key : ∑ i, (-L.1 * K.2 i + K.1 * L.2 i) ^ 2 = 2 * K.1 * L.1 * hodgeQ r K L - K.1 ^ 2 * hodgeQ r L L - L.1 ^ 2 * hodgeQ r K K := by
    simp only [hodgeQ, ← sq, e, sum_add_distrib, ← mul_sum]; ring
  have hG : (0:ℝ) ≤ _ := key.le.trans' (by positivity)
  have := sq_nonneg (L.1 * hodgeQ r K K - K.1 * hodgeQ r K L)
  have := mul_pos hk hk
  refine ⟨by nlinarith [mul_pos hl hl, mul_pos hk hl], by nlinarith, fun h => ⟨_, div_pos hl hk, ?_⟩, ?_⟩
  · have : _ ≤ (0:ℝ) := key.le.trans (by nlinarith)
    ext i <;> field_simp
    nlinarith [single_le_sum (fun j _ => sq_nonneg (-L.1 * K.2 j + K.1 * L.2 j)) (mem_univ i)]
  · rintro ⟨c, -, rfl⟩
    simp only [hodgeQ, mul_assoc, mul_left_comm (K.2 _) c, ← mul_sum]
    ring

end
