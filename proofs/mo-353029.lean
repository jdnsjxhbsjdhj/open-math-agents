import OMAStatements.S_mo_353029
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_353029.main := by
  intro p hp
  have h1 : (1 : ℝ) < p := by exact_mod_cast hp.out.one_lt
  have h0 : (0 : ℝ) < p := by linarith
  refine ⟨fun k => ⟨k + 1, ?_⟩, fun ι _ x => ?_⟩
  · rw [norm_mul, norm_inv, norm_pow, norm_pow, Padic.norm_p, inv_pow, inv_pow, inv_inv,
      pow_succ, ← mul_assoc, inv_mul_cancel₀ (pow_pos h0 k).ne', one_mul]
    exact h1
  · obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (∑ i, ‖x i‖) h1
    refine ⟨k, fun i => ?_⟩
    have hi : ‖x i‖ ≤ ∑ i, ‖x i‖ :=
      Finset.single_le_sum (f := fun i => ‖x i‖) (fun j _ => norm_nonneg _) (Finset.mem_univ i)
    rw [norm_mul, norm_pow, Padic.norm_p, inv_pow, inv_mul_le_iff₀ (pow_pos h0 k), mul_one]
    exact hi.trans hk.le
