import OMAStatements.S_mo_259278
import Mathlib

open OMA.S_mo_259278 Real Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_259278.main := by
  intro q h₀ h₁
  obtain ⟨c, hc⟩ : ∃ c, c = q / exp q := ⟨_, rfl⟩
  have he := exp_pos q
  have hcE : c * exp q = q := by rw [hc]; exact div_mul_cancel₀ q he.ne'
  have hcpos : 0 < c := hc ▸ div_pos h₀ he
  have hT n : tower q (n + 1) = exp (c * tower q n) := by rw [hc]; exact (exp_mul _ _).symm
  have hlt n : tower q n < exp q := by
    induction n with
    | zero => exact one_lt_exp_iff.2 h₀
    | succ n ih =>
      rw [hT]
      exact (exp_lt_exp.2 (mul_lt_mul_of_pos_left ih hcpos)).trans_eq (by rw [hcE])
  have hmono n : tower q n < tower q (n + 1) := by
    induction n with
    | zero => rw [hT]; simpa [tower] using hcpos
    | succ n ih =>
      exact (hT n).trans_lt ((exp_lt_exp.2 (mul_lt_mul_of_pos_left ih hcpos)).trans_eq (hT _).symm)
  have key t : exp q - exp (c * t) ≤ q * (exp q - t) := by
    have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp (c * t - q)) he.le
    rw [← exp_add, add_sub_cancel] at h1
    linarith [(by rw [hcE] : c * exp q * t = q * t)]
  have herr n : exp q - tower q n ≤ q ^ n * (exp q - 1) := by
    induction n with
    | zero => simp [tower]
    | succ n ih =>
      rw [hT, pow_succ]
      linarith [key (tower q n), mul_le_mul_of_nonneg_left ih h₀.le]
  refine ⟨strictMono_nat_of_lt_succ hmono, fun n => ⟨(sub_pos.2 (hlt n)).le, herr n⟩, ?_⟩
  have hl := (tendsto_const_nhds (x := exp q)).sub
    ((tendsto_pow_atTop_nhds_zero_of_lt_one h₀.le h₁).mul_const (exp q - 1))
  rw [zero_mul, sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le hl tendsto_const_nhds
    (fun n => sub_le_comm.1 (herr n)) fun n => (hlt n).le
