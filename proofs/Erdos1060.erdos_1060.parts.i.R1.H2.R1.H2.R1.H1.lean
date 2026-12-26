import OMAReductions.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos1060_erdos_1060_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro k n hk he
  induction k using Nat.strong_induction_on generalizing n with
  | h k ih =>
    by_cases core : ∀ p : ℕ, p.Prime → p ∣ k → p = 2 ∨ p ^ 2 ∣ k
    · exact ⟨k, ⟨hk, core⟩, ∅, by simp, by simpa using he, by simp⟩
    push Not at core
    obtain ⟨p, hp, ⟨m, rfl⟩, hn2, hsq⟩ := core
    have hnp : ¬ p ∣ m := fun h => hsq (by rw [sq]; exact mul_dvd_mul_left p h)
    have hcop := hp.coprime_iff_not_dvd.mpr hnp
    have hn := (Nat.mem_divisors.mp hk).2
    have hm : 0 < m := Nat.pos_of_ne_zero fun h => hn (by simp [← he, h])
    have hlt : m < p * m := by
      simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt hm
    let b := m * (∑ d ∈ m.divisors, d)
    have hb : b * (p * (p + 1)) = n := by
      rw [← he, hcop.sum_divisors_mul, hp.divisors]
      simp only [sum_insert (show 1 ∉ ({p} : Finset ℕ) by simp [Ne.symm hp.ne_one]),
        sum_singleton]
      unfold b
      ring
    have hb0 : b ≠ 0 := fun h => hn (by rw [← hb, h, zero_mul])
    obtain ⟨a, ⟨ha, hc⟩, s, hs, es, em⟩ :=
      ih m hlt b (Nat.mem_divisors.mpr ⟨dvd_mul_right _ _, hb0⟩) rfl
    have hpa : ¬ p ∣ a := fun h => hnp (em ▸ (h.trans (dvd_mul_right a _)))
    have hps : p ∉ s := by
      intro h
      apply hnp
      rw [em]
      exact dvd_mul_of_dvd_right (dvd_prod_of_mem id h) _
    refine ⟨a, ⟨Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp ha).1.trans
      (dvd_of_mul_right_eq _ hb), hn⟩, hc⟩, insert p s, ?_, ?_, ?_⟩
    · intro q hq
      rcases mem_insert.mp hq with rfl | hq
      · exact ⟨hp, lt_of_le_of_ne hp.two_le (Ne.symm hn2), hpa⟩
      exact hs q hq
    · rw [prod_insert hps, mul_comm (p * (p + 1)), ← mul_assoc, es, hb]
    · rw [prod_insert hps, em]
      ring
