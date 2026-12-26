import OMAReductions.R_oeis_a357082_R1

-- Step oeis-a357082.R1.H1: hypothesis H1 of reduction oeis-a357082.R1
-- Credit: @derek1403
-- A large power of two is always admissible: it is new, and the binary string of the sum is
-- longer than the whole concatenation, so it cannot appear in it. Hence the infimum is positive.

open OMA.S_oeis_a357082

theorem OMA.solution : OMA.R_oeis_a357082_R1.H1 := by
  unfold OMA.R_oeis_a357082_R1.H1
  intro n
  have hne : pre (n + 1) ≠ [] := by simp [pre]
  show 0 < next (pre (n + 1))
  generalize pre (n + 1) = l at hne
  unfold next
  rw [if_neg hne]
  set K := (l.flatMap bin).length + l.sum + 1 with hK
  have hmem : 2 ^ K ∈ {m | 0 < m ∧ m ∉ l ∧
      ¬ (bin (l.getLastD 0 + m)).IsInfix (l.flatMap bin)} := by
    refine ⟨by positivity, ?_, ?_⟩
    · intro h
      have h1 : 2 ^ K ≤ l.sum := List.le_sum_of_mem h
      have h2 : K < 2 ^ K := Nat.lt_two_pow_self
      omega
    · intro h
      have hlen := h.length_le
      have hpos : l.getLastD 0 + 2 ^ K ≠ 0 := by positivity
      simp only [bin, if_neg hpos, List.length_reverse] at hlen
      have hbig : K < (Nat.digits 2 (l.getLastD 0 + 2 ^ K)).length := by
        by_contra hc
        push_neg at hc
        have h3 := Nat.lt_base_pow_length_digits (b := 2) (m := l.getLastD 0 + 2 ^ K) (by norm_num)
        have h4 : 2 ^ (Nat.digits 2 (l.getLastD 0 + 2 ^ K)).length ≤ 2 ^ K :=
          Nat.pow_le_pow_right (by norm_num) hc
        omega
      omega
  exact (Nat.sInf_mem ⟨_, hmem⟩).1
