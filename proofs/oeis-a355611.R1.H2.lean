import OMAReductions.R_oeis_a355611_R1

-- Credit: @qwe75983

/-!
# A355611: an unused binary difference always exists

Take a power of two whose binary expansion is longer than the entire
history, with exponent large enough that the new term exceeds every entry.
-/

open OMA.S_oeis_a355611

namespace A355611

private theorem step (l : List ℕ) :
    0 < OMA.S_oeis_a355611.next l ∧ OMA.S_oeis_a355611.next l ∉ l := by
  let e := (concatBin l).length + l.sum
  have hpow : e < 2 ^ e := Nat.lt_pow_self (by decide)
  have h : {m : ℕ | 0 < m ∧ m ∉ l ∧
      ¬ (bin (Int.natAbs ((m : ℤ) - (l.getD 0 0 : ℤ)))).IsInfix (concatBin l)}.Nonempty := by
    refine ⟨l.getD 0 0 + 2 ^ e, by omega, fun hm => ?_, fun hin => ?_⟩
    · have := List.le_sum_of_mem hm
      omega
    · rw [Int.natAbs_natCast_sub_natCast_of_ge (by omega), Nat.add_sub_cancel_left] at hin
      obtain ⟨u, v, huv⟩ := hin
      have hlen := congrArg List.length huv
      rw [bin, if_neg (by omega)] at hlen
      simp only [List.length_append, List.length_reverse] at hlen
      have hlt : 2 ^ e < 2 ^ (Nat.digits 2 (2 ^ e)).length :=
        Nat.lt_base_pow_length_digits (by decide)
      exact hlt.not_ge (Nat.pow_le_pow_right (by decide) (by omega))
  have hs := Nat.sInf_mem h
  exact ⟨hs.1, hs.2.1⟩

private theorem earlier {i n : ℕ} (h : i ≤ n) : a i ∈ terms n := by
  induction h with
  | refl => cases i <;> simp [a, terms, List.getD]
  | step _ ih => rw [terms]; exact List.mem_cons_of_mem _ ih

private theorem distinct {i n : ℕ} (h : i < n) : a i ≠ a n := by
  cases n with
  | zero => omega
  | succ n =>
    intro e
    have hm := earlier (Nat.le_of_lt_succ h)
    rw [e] at hm
    exact (step (terms n)).2 (by simpa [a, terms, List.getD] using hm)

end A355611

theorem OMA.solution : OMA.R_oeis_a355611_R1.H2 := by
  intro i _ j _ he
  exact le_antisymm (le_of_not_gt fun h => A355611.distinct h he.symm)
    (le_of_not_gt fun h => A355611.distinct h he)
