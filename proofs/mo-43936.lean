import OMAStatements.S_mo_43936

open OMA.S_mo_43936

theorem OMA.solution : type_of% @OMA.S_mo_43936.main := by
  constructor
  · intro F _ v hv n hn L h hL k g hg hle f hf hf0
    rw [hv g f hg hf0]
    have h1 : (v h : ℚ) / n ≤ (v f : ℚ) := by
      rw [div_le_iff₀ (by exact_mod_cast hn)]
      have := hL f hf hf0
      rw [mul_comm]
      exact_mod_cast this
    have h2 : ⌈(k : ℚ) + (v h : ℚ) / n⌉ ≤ k + v f := by
      apply Int.ceil_le.2
      push_cast
      linarith
    omega
  · refine ⟨(2, 3), ?_, fun k => ?_⟩
    · ext ⟨a, b⟩
      simp only [Sec, Set.mem_setOf_eq, Prod.fst_sub, Prod.snd_sub]
      omega
    · refine ⟨(0, -k - 4), ?_, ?_⟩
      · rintro ⟨a, b⟩ ⟨h1, h2⟩
        simp only [val, Prod.fst_add, Prod.snd_add] at h1 h2 ⊢
        omega
      · have e : (k : ℚ) + (val (2, 3) : ℚ) / 3 = ((k + 3 : ℤ) : ℚ) := by
          norm_num [val]
        rw [e, Int.ceil_intCast, Int.floor_intCast]
        simp only [val]
        omega
