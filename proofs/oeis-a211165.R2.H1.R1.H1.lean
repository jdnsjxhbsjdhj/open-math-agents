import OMAReductions.R_oeis_a211165_R2_H1_R1

-- Witnesses use p in {3,5,7,17,19,29,31} and ten small practical numbers.
open OMA.S_oeis_a211165

private theorem bounded {s : Set (ℕ × ℕ × ℕ)} (n : ℕ)
    (h : ∀ x ∈ s, x.1 + x.2.1 + x.2.2 = n) : s.Finite := by
  apply (((Set.finite_Iic n).prod ((Set.finite_Iic n).prod (Set.finite_Iic n)))).subset
  intro x hx
  have e := h x hx
  exact ⟨show x.1 ≤ n by omega, show x.2.1 ≤ n by omega, show x.2.2 ≤ n by omega⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical_of_table (m : ℕ) (hm : 0 < m)
    (h : ∀ k : Fin ((∑ d ∈ m.divisors, d) + 1),
      ∃ s ∈ m.divisors.powerset, ∑ d ∈ s, d = k.val) : Practical m := by
  refine ⟨hm, ?_⟩
  intro k hk
  obtain ⟨s, hs, he⟩ := h ⟨k, Nat.lt_succ_of_le hk⟩
  exact ⟨s, Finset.mem_powerset.mp hs, he⟩

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical2 : Practical 2 :=
  practical_of_table 2 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical4 : Practical 4 :=
  practical_of_table 4 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical6 : Practical 6 :=
  practical_of_table 6 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical8 : Practical 8 :=
  practical_of_table 8 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical16 : Practical 16 :=
  practical_of_table 16 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical18 : Practical 18 :=
  practical_of_table 18 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical20 : Practical 20 :=
  practical_of_table 20 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical28 : Practical 28 :=
  practical_of_table 28 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical30 : Practical 30 :=
  practical_of_table 30 (by decide) (by decide +kernel)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
private theorem practical32 : Practical 32 :=
  practical_of_table 32 (by decide) (by decide +kernel)

private abbrev Row (i : ℕ) : Prop :=
  ∃ x : ℕ × ℕ × ℕ, P (2*i) x.1 x.2.1 x.2.2

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases3 (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 17) : Row i := by
  interval_cases i
  · exact ⟨(3, 3, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 5, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 5, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 5, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 11, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 11, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 11, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 17, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 17, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 17, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(7, 17, 2), by decide, by decide, practical6, practical8, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 17, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 17, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 29, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 29, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases18 (i : ℕ) (lo : 18 ≤ i) (hi : i ≤ 32) : Row i := by
  interval_cases i
  · exact ⟨(5, 29, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(7, 29, 2), by decide, by decide, practical6, practical8, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 29, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 5, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 41, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 41, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 11, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 11, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 41, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 17, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 17, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(7, 17, 34), by decide, by decide, practical6, practical8, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(17, 41, 2), by decide, by decide, practical16, practical18, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 59, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 59, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases33 (i : ℕ) (lo : 33 ≤ i) (hi : i ≤ 47) : Row i := by
  interval_cases i
  · exact ⟨(3, 29, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 29, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 59, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 59, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 71, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 71, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 41, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 41, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 71, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 71, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(7, 71, 8), by decide, by decide, practical6, practical8, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(17, 71, 0), by decide, by decide, practical16, practical18, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(17, 71, 2), by decide, by decide, practical16, practical18, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(17, 41, 34), by decide, by decide, practical16, practical18, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(19, 41, 34), by decide, by decide, practical18, practical20, by decide, by decide, 9, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases48 (i : ℕ) (lo : 48 ≤ i) (hi : i ≤ 62) : Row i := by
  interval_cases i
  · exact ⟨(3, 59, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 59, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(7, 59, 34), by decide, by decide, practical6, practical8, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(29, 71, 2), by decide, by decide, practical28, practical30, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 101, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 101, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 71, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 107, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 107, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 107, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(7, 107, 2), by decide, by decide, practical6, practical8, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 107, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 107, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(7, 107, 8), by decide, by decide, practical6, practical8, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(17, 107, 0), by decide, by decide, practical16, practical18, by decide, by decide, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases63 (i : ℕ) (lo : 63 ≤ i) (hi : i ≤ 77) : Row i := by
  interval_cases i
  · exact ⟨(17, 107, 2), by decide, by decide, practical16, practical18, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(19, 107, 2), by decide, by decide, practical18, practical20, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(29, 101, 0), by decide, by decide, practical28, practical30, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(17, 107, 8), by decide, by decide, practical16, practical18, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(19, 107, 8), by decide, by decide, practical18, practical20, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(29, 107, 0), by decide, by decide, practical28, practical30, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 101, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 137, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 137, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 107, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 107, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 137, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 3, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 149, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 149, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases78 (i : ℕ) (lo : 78 ≤ i) (hi : i ≤ 92) : Row i := by
  interval_cases i
  · exact ⟨(5, 149, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 11, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 149, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 149, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 17, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(5, 17, 144), by decide, by decide, practical4, practical6, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(7, 17, 144), by decide, by decide, practical6, practical8, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(19, 149, 2), by decide, by decide, practical18, practical20, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(17, 11, 144), by decide, by decide, practical16, practical18, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 137, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 29, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(5, 29, 144), by decide, by decide, practical4, practical6, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(7, 29, 144), by decide, by decide, practical6, practical8, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 179, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 179, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases93 (i : ℕ) (lo : 93 ≤ i) (hi : i ≤ 107) : Row i := by
  interval_cases i
  · exact ⟨(3, 149, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 41, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 179, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 179, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 191, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 191, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 191, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 197, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 197, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 197, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 59, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 197, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 197, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(7, 197, 8), by decide, by decide, practical6, practical8, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(17, 197, 0), by decide, by decide, practical16, practical18, by decide, by decide, 0, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases108 (i : ℕ) (lo : 108 ≤ i) (hi : i ≤ 122) : Row i := by
  interval_cases i
  · exact ⟨(3, 179, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 71, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(5, 71, 144), by decide, by decide, practical4, practical6, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(7, 71, 144), by decide, by decide, practical6, practical8, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(19, 197, 8), by decide, by decide, practical18, practical20, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(29, 197, 0), by decide, by decide, practical28, practical30, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 191, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 227, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 227, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 197, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 197, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 227, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 227, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 239, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 239, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases123 (i : ℕ) (lo : 123 ≤ i) (hi : i ≤ 137) : Row i := by
  interval_cases i
  · exact ⟨(5, 239, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 101, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 239, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 239, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 107, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(5, 107, 144), by decide, by decide, practical4, practical6, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(7, 107, 144), by decide, by decide, practical6, practical8, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(19, 239, 2), by decide, by decide, practical18, practical20, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(17, 101, 144), by decide, by decide, practical16, practical18, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 227, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 227, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(7, 227, 34), by decide, by decide, practical6, practical8, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(19, 107, 144), by decide, by decide, practical18, practical20, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(3, 269, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 269, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
private theorem cases138 (i : ℕ) (lo : 138 ≤ i) (hi : i ≤ 152) : Row i := by
  interval_cases i
  · exact ⟨(3, 239, 34), by decide, by decide, practical2, practical4, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(5, 239, 34), by decide, by decide, practical4, practical6, by decide, by decide, 9, by norm_num⟩
  · exact ⟨(3, 269, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 269, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 281, 0), by decide, by decide, practical2, practical4, by decide, by decide, 0, by norm_num⟩
  · exact ⟨(3, 281, 2), by decide, by decide, practical2, practical4, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(5, 281, 2), by decide, by decide, practical4, practical6, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(7, 281, 2), by decide, by decide, practical6, practical8, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(3, 281, 8), by decide, by decide, practical2, practical4, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(5, 281, 8), by decide, by decide, practical4, practical6, by decide, by decide, 6, by norm_num⟩
  · exact ⟨(3, 149, 144), by decide, by decide, practical2, practical4, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(5, 149, 144), by decide, by decide, practical4, practical6, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(7, 149, 144), by decide, by decide, practical6, practical8, by decide, by decide, 12, by norm_num⟩
  · exact ⟨(19, 281, 2), by decide, by decide, practical18, practical20, by decide, by decide, 3, by norm_num⟩
  · exact ⟨(31, 239, 34), by decide, by decide, practical30, practical32, by decide, by decide, 9, by norm_num⟩

set_option maxHeartbeats 1500000 in
private theorem allCases (i : ℕ) (lo : 3 ≤ i) (hi : i ≤ 152) : Row i := by
  by_cases hb3 : i ≤ 17
  · exact cases3 i (by omega) hb3
  by_cases hb18 : i ≤ 32
  · exact cases18 i (by omega) hb18
  by_cases hb33 : i ≤ 47
  · exact cases33 i (by omega) hb33
  by_cases hb48 : i ≤ 62
  · exact cases48 i (by omega) hb48
  by_cases hb63 : i ≤ 77
  · exact cases63 i (by omega) hb63
  by_cases hb78 : i ≤ 92
  · exact cases78 i (by omega) hb78
  by_cases hb93 : i ≤ 107
  · exact cases93 i (by omega) hb93
  by_cases hb108 : i ≤ 122
  · exact cases108 i (by omega) hb108
  by_cases hb123 : i ≤ 137
  · exact cases123 i (by omega) hb123
  exact cases138 i (by omega) hi

theorem OMA.solution : OMA.R_oeis_a211165_R2_H1_R1.H1 := by
  intro n hl hu he
  obtain ⟨i, hi⟩ := he
  unfold a
  apply (Set.ncard_pos (bounded n (fun _ h => h.1))).2
  have : n = 2 * i := by omega
  subst this
  exact allCases i (by omega) (by omega)
