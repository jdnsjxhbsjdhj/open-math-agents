import OMAReductions.R_Erdos10_erdos_10_R1_H2_R1

namespace OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R1

/-- Carry one additional binary digit through a finite support. -/
def H1 : Prop :=
  ∀ (S : Finset ℕ) (a : ℕ), ∃ T : Finset ℕ, T.card ≤ S.card + 1 ∧
    (∑ e ∈ T, 2 ^ e : ℕ) = 2 ^ a + ∑ e ∈ S, 2 ^ e

/-- Bounded gaps in the set of odd prime plus sparse binary sums.
Only one hit per interval of some fixed length is required. -/
def H2 : Prop :=
  ∃ k D M : ℕ, ∀ n : ℕ, M ≤ n →
    ∃ j : ℕ, n ≤ j ∧ j ≤ n + D ∧
      ∃ p : ℕ, p.Prime ∧ 3 ≤ p ∧ ∃ S : Finset ℕ, S.card ≤ k ∧
        2 * j + 1 = p + 2 * ∑ e ∈ S, 2 ^ e

theorem carry : H1 := by
  intro S
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    intro a
    by_cases ha : a ∈ S
    · obtain ⟨T, hT, ht⟩ := ih (S.erase a) (Finset.erase_ssubset ha) (a + 1)
      refine ⟨T, hT.trans (Nat.add_le_add_right (Finset.card_le_card
        (Finset.erase_subset a S)) 1), ?_⟩
      rw [ht, pow_succ]
      have he := Finset.add_sum_erase S (fun e : ℕ => (2 : ℕ) ^ e) ha
      omega
    · exact ⟨insert a S, (Finset.card_insert_of_notMem ha).le, Finset.sum_insert ha⟩

lemma fill (hc : H1) (S : Finset ℕ) (d : ℕ) :
    ∃ T : Finset ℕ, T.card ≤ S.card + d ∧
      (∑ e ∈ T, 2 ^ e : ℕ) = d + ∑ e ∈ S, 2 ^ e := by
  induction d with
  | zero => exact ⟨S, by simp, by simp⟩
  | succ d ih =>
    obtain ⟨U, hu, eu⟩ := ih
    obtain ⟨T, ht, et⟩ := hc U 0
    rw [pow_zero] at et
    exact ⟨T, by omega, by omega⟩

theorem main : H1 → H2 → OMA.R_Erdos10_erdos_10_R1_H2_R1.H2 := by
  rintro hc ⟨k, D, M, h⟩
  refine ⟨k + D, M + D, ?_⟩
  intro m hm
  obtain ⟨j, hj, hj', p, hp, hp3, S, hs, he⟩ := h (m - D) (by omega)
  obtain ⟨T, ht, et⟩ := fill hc S (m - j)
  have eq : 2 * m + 1 = p + 2 * ∑ e ∈ T, 2 ^ e := by omega
  refine ⟨p, hp, hp3, T, ?_, by omega, eq⟩
  intro e heT
  have hb : (2 : ℕ) ^ e ≤ ∑ i ∈ T, 2 ^ i :=
    Finset.single_le_sum (f := fun i : ℕ => (2 : ℕ) ^ i) (fun _ _ => Nat.zero_le _) heT
  exact Finset.mem_range.mpr (Nat.lt_succ_of_le
    (Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)))

end OMA.R_Erdos10_erdos_10_R1_H2_R1_H2_R1
