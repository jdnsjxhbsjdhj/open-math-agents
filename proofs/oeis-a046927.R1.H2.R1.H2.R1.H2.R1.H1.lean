import OMAReductions.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1

private def trial (p : ℕ) : Bool :=
  decide (1 < p ∧ p < 51^2) && (List.range' 2 49).all fun d => d == p || p % d != 0

private theorem prime {p : ℕ} (h : trial p = true) : p.Prime := by
  simp only [trial, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨hl,hu⟩,ht⟩ := h
  by_contra hnp
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hnp
  have hp := Nat.minFac_prime hl.ne'
  have hmin := hp.two_le
  have hmax : p.minFac < 51 := by nlinarith
  have hd := List.all_eq_true.mp ht p.minFac (by rw [List.mem_range'_1]; omega)
  rcases Bool.or_eq_true_iff.mp hd with he | he
  · exact hnp ((beq_iff_eq.mp he) ▸ hp)
  · exact (bne_iff_ne.mp he) (Nat.mod_eq_zero_of_dvd (Nat.minFac_dvd p))

private def check (n : ℕ) : Bool :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,59,61,67,79,89,97,101,109,149,199,227,241].any
    fun q =>
      let p := n - 2*q
      decide (n = p + 2*q) && trial p && trial q && (trial (n + 2*p) || trial (n + 2*q))

set_option maxRecDepth 4096 in
private theorem checked : (List.range 150).all (fun i => check (551 + 2*i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a046927_R1_H2_R1_H2_R1_H2_R1.H1 := by
  intro n hlo hhi ho hall
  rw [Nat.odd_iff] at ho
  obtain ⟨i, hi, rfl⟩ : ∃ i : ℕ, i < 150 ∧ n = 551 + 2*i := by
    exact ⟨(n-551)/2, by omega, by omega⟩
  have h := List.all_eq_true.mp checked i (List.mem_range.mpr hi)
  unfold check at h
  obtain ⟨q, _, hq⟩ := List.any_eq_true.mp h
  simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
  obtain ⟨⟨⟨he, hp⟩, hq⟩, hsum⟩ := hq
  obtain ⟨h1, h2⟩ := hall _ _ (prime hp) (prime hq) he
  exact hsum.elim (fun h => h1 (prime h)) (fun h => h2 (prime h))
