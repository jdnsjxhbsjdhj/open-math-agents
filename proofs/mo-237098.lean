import OMAStatements.S_mo_237098

open OMA.S_mo_237098 in
theorem OMA.solution : type_of% @OMA.S_mo_237098.main := by
  have hm : StrictMono ratio := strictMono_nat_of_lt_succ fun n => by
    unfold ratio
    rw [div_lt_div_iff₀ (by positivity) (by positivity)]
    push_cast
    nlinarith [(n.cast_nonneg : (0 : ℚ) ≤ n)]
  exact ⟨fun t => by ring, fun n => (by norm_num [ratio] : 1 < ratio 0).trans_le (hm.monotone n.zero_le), hm,
    Set.infinite_range_of_injective hm.injective⟩
