import OMAReductions.R_Erdos365_erdos_365_parts_ii_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos365_erdos_365_parts_ii_R1_H2_R1.H1 := by
  intro n hn h₀ h₁
  obtain ⟨d, b, e, hd⟩ := Nat.sq_mul_squarefree (n * (n + 1))
  have hb : b ≠ 0 := by
    intro h
    rw [h, zero_pow (by decide : 2 ≠ 0), zero_mul] at e
    exact (Nat.mul_pos hn (Nat.succ_pos n)).ne' e.symm
  -- Every prime of the squarefree part must also divide the square root.
  have hdb : d ∣ b := by
    rw [← Nat.prod_primeFactors_of_squarefree hd, Nat.prod_primeFactors_dvd_iff hb]
    intro p hp
    obtain ⟨pp, pd, _⟩ := Nat.mem_primeFactors.mp hp
    have pn : p ∣ n * (n + 1) := e ▸ dvd_mul_of_dvd_right pd (b ^ 2)
    have ps : p ^ 2 ∣ n * (n + 1) := by
      rcases pp.dvd_mul.mp pn with h | h
      · exact dvd_mul_of_dvd_left (h₀ p (Nat.mem_primeFactors.mpr ⟨pp, h, hn.ne'⟩)) _
      · exact dvd_mul_of_dvd_right (h₁ p (Nat.mem_primeFactors.mpr ⟨pp, h, Nat.succ_ne_zero n⟩)) _
    rw [← e, pow_two p] at ps
    exact Nat.mem_primeFactors.mpr
      ⟨pp, pp.dvd_of_dvd_pow (hd.dvd_of_squarefree_of_mul_dvd_mul_left ps), hb⟩
  obtain ⟨y, rfl⟩ := hdb
  exact ⟨d, y, hd, e.symm.trans (by ring)⟩
