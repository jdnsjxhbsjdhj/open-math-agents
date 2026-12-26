import OMAReductions.R_Erdos141_erdos_141_variants_eleven_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos141_erdos_141_variants_eleven_R2_H2_R1.H1 := by
  intro m r hadm z
  let a (q : ℕ) := if h : q.Prime then (hadm q h).choose else 0
  let S := (Finset.range (z + 1)).filter Nat.Prime
  have prime_mem (q : ℕ) (hq : q ∈ S) : q.Prime := (Finset.mem_filter.mp hq).2
  obtain ⟨t, ht⟩ := Nat.chineseRemainderOfFinset a id S
    (fun q hq => (prime_mem q hq).ne_zero)
    (fun p hp q hq hne => (Nat.coprime_primes (prime_mem p hp) (prime_mem q hq)).mpr hne)
  refine ⟨t, ?_⟩
  intro q hq hle i hi hd
  have hmem : q ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le hle), hq⟩
  have he : Nat.ModEq q t (a q) := ht q hmem
  simp only [a, dif_pos hq] at he
  have hf := ((he.mul_left m).add_right r).add_right (i * 2310)
  exact (hadm q hq).choose_spec i hi ((hf.dvd_iff (dvd_refl q)).mp hd)
