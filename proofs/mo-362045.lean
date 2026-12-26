import OMAStatements.S_mo_362045

theorem OMA.solution : type_of% @OMA.S_mo_362045.main := by
  constructor
  · intros
    simp [Fintype.sum_sum_type]
  intro p m l v n₀ e hp he
  have step : ∀ n ≥ n₀, e (n+1) - e n = m * (p-1) * p^n + l := by
    intro n hn
    apply Nat.sub_eq_of_eq_add
    rw [he _ (by omega), he _ hn, pow_succ]
    calc
      _ = m * ((p-1)+1) * p^n + l * (n+1) + v := by
        rw [Nat.sub_add_cancel (show 1 ≤ p by omega)]
        ring
      _ = _ := by ring
  refine ⟨step, ?_, ?_⟩
  · have hr : 1 < (p : ℝ) := by exact_mod_cast (show 1 < p by omega)
    have a := (tendsto_pow_const_div_const_pow_of_one_lt 1 hr).const_mul (l : ℝ)
    have b := (tendsto_pow_const_div_const_pow_of_one_lt 0 hr).const_mul (v : ℝ)
    have c := ((tendsto_const_nhds (x := (m : ℝ))).add a).add b
    simp only [pow_one, pow_zero, mul_zero, add_zero] at c
    apply c.congr'
    filter_upwards [Filter.eventually_ge_atTop n₀] with n hn
    rw [he n hn]
    push_cast
    have hp' : 0 < (p : ℝ) := by linarith
    field_simp
  · constructor
    · rintro ⟨rfl,rfl⟩ n hn
      simp [he n hn]
    · intro h
      have eq := step n₀ le_rfl
      rw [h _ (by omega), h _ le_rfl, Nat.sub_self] at eq
      have z : m * (p-1) * p^n₀ = 0 := by omega
      have hn : 0 < p := by omega
      have hm : m = 0 := by
        by_contra hne
        have hb : 0 < p - 1 := by omega
        have hx : 0 < m * (p-1) * p^n₀ := by positivity
        omega
      exact ⟨hm,by omega⟩
