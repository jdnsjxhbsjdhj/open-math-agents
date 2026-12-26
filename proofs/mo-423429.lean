import OMAStatements.S_mo_423429
import Mathlib

namespace OMA.P_mo_423429

open OMA.S_mo_423429

lemma T {m : ℕ} (h : 2 ≤ m) : 0 < (m : ℚ)⁻¹ ∧ (m : ℚ)⁻¹ ≤ 2⁻¹ :=
  ⟨by positivity, inv_anti₀ two_pos (mod_cast h)⟩

lemma W {m : ℕ} (h : 2 ≤ m) (h' : (2 : ℚ)⁻¹ ≤ (m : ℚ)⁻¹) : m = 2 :=
  le_antisymm (by exact_mod_cast (inv_le_inv₀ two_pos (by positivity)).1 h') h

lemma L (ms : List ℕ) (h : ∀ m ∈ ms, 2 ≤ m) : (ms.length : ℚ) ≤ 2 * defectSum ms := by
  induction ms with
  | nil => simp [defectSum]
  | cons a t ih =>
    have := ih (h · ∘ .tail _)
    simp [defectSum] at this ⊢
    linarith [T (h a (.head _))]

end OMA.P_mo_423429

open OMA.P_mo_423429 OMA.S_mo_423429 in
theorem OMA.solution : type_of% @OMA.S_mo_423429.main := by
  refine ⟨fun χ ms _ hpos => ?_, fun ms h => ⟨fun h0 => ?_, ?_⟩, fun _ ms _ hms hF => ?_,
    fun ms h => ⟨fun h0 => ?_, ?_⟩, fun ms hs h => ⟨fun h0 => ?_, ?_⟩, fun χ ms hχ _ => ?_⟩
  any_goals rintro (rfl | rfl | rfl | rfl) <;> norm_num [kodairaDeg, defectSum]
  · simp [kodairaDeg, hpos.ne']
    constructor <;> intro <;> linarith
  · norm_num [kodairaDeg] at h0
    simpa [h0] using L ms h
  · simp [(hF _).ne', Nat.sub_eq_iff_eq_add, hms]
  · have := L ms h
    rcases ms with _ | ⟨a, _ | ⟨b, _ | ⟨c, t⟩⟩⟩ <;> simp [kodairaDeg, defectSum, sub_eq_zero] at h0 h this ⊢
    · linarith [T h]
    · refine ⟨W h.1 ?_, W h.2 ?_⟩ <;> linarith [T h.1, T h.2]
    · linarith
  · have := L ms h
    rcases ms with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, t⟩⟩⟩⟩⟩ <;>
      simp [kodairaDeg, defectSum, isSorted] at h0 h hs this ⊢
    · linarith [T h]
    · linarith [T h.1, T h.2]
    · obtain ⟨ha, hb, hc⟩ := h
      have E : (a * b * c : ℚ) = a * b + b * c + c * a := by
        field_simp at h0
        linarith
      norm_cast at E
      have : a ≤ 3 := by nlinarith [Nat.zero_le (b * c)]
      interval_cases a <;> (have : b ≤ 4 := by nlinarith) <;> interval_cases b <;> omega
    · have := W h.2.2.2 (by linarith [T h.1, T h.2.1, T h.2.2.1])
      omega
    · linarith
  · exact add_pos_of_pos_of_nonneg (sub_pos.2 (by norm_cast))
      (List.sum_nonneg (by simp [Nat.cast_inv_le_one]))
