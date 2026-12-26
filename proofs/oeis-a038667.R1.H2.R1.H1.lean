import OMAReductions.R_oeis_a038667_R1_H2_R1
import Mathlib

open OMA.S_oeis_a038667

private lemma prod_Icc_eq_factorial : ∀ n : ℕ, (∏ i ∈ Finset.Icc 1 n, i) = n.factorial
  | 0 => rfl
  | n + 1 => by
      have hEq : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_insert]
        omega
      have hnot : n + 1 ∉ Finset.Icc 1 n := by
        simp only [Finset.mem_Icc]
        omega
      rw [hEq, Finset.prod_insert hnot, prod_Icc_eq_factorial n, Nat.factorial_succ]

private lemma central_gap_le {n x y : ℕ} (hxy : x * y = n.factorial) (hle : x ≤ y) :
    b n ≤ y - x := by
  have hF_pos : 0 < n.factorial := Nat.factorial_pos n
  have hx_pos : 0 < x := by
    by_contra hx0
    have h0 : x = 0 := by omega
    subst h0
    simp at hxy
    omega
  have hx_dvd : x ∣ n.factorial := ⟨y, hxy.symm⟩
  have hx_sq : x * x ≤ n.factorial := (Nat.mul_le_mul_left x hle).trans_eq hxy
  have hx_le_F : x ≤ n.factorial := Nat.le_of_dvd hF_pos hx_dvd
  have hx_le_c : x ≤ central n :=
    Nat.le_findGreatest hx_le_F ⟨hx_dvd, hx_sq⟩
  have hc_pos : 0 < central n := lt_of_lt_of_le hx_pos hx_le_c
  have hdiv : n.factorial / central n ≤ y := by
    have h1 : n.factorial / central n ≤ n.factorial / x :=
      Nat.div_le_div_left hx_le_c hx_pos
    have h2 : n.factorial / x = y := by
      rw [← hxy, Nat.mul_comm, Nat.mul_div_left y hx_pos]
    exact h1.trans_eq h2
  unfold b
  omega

theorem OMA.solution : OMA.R_oeis_a038667_R1_H2_R1.H1 := by
  intro n _
  unfold a
  let S : Set ℕ := {d : ℕ | ∃ A ⊆ Finset.Icc 1 n,
    d = Int.natAbs ((∏ i ∈ A, (i : ℤ)) - ∏ i ∈ Finset.Icc 1 n \ A, (i : ℤ))}
  have hne : S.Nonempty := ⟨_, ∅, Finset.empty_subset _, rfl⟩
  apply le_csInf hne
  rintro d ⟨A, hA, rfl⟩
  let pA : ℕ := ∏ i ∈ A, i
  let pB : ℕ := ∏ i ∈ Finset.Icc 1 n \ A, i
  have hprod : pA * pB = n.factorial := by
    rw [Nat.mul_comm]
    exact (Finset.prod_sdiff hA).trans (prod_Icc_eq_factorial n)
  have hcastA : (∏ i ∈ A, (i : ℤ)) = (pA : ℤ) := (Nat.cast_prod _ _).symm
  have hcastB : (∏ i ∈ Finset.Icc 1 n \ A, (i : ℤ)) = (pB : ℤ) := (Nat.cast_prod _ _).symm
  rw [hcastA, hcastB]
  rcases le_total pA pB with hab | hba
  · have hnat : Int.natAbs ((pA : ℤ) - (pB : ℤ)) = pB - pA := by omega
    rw [hnat]
    exact central_gap_le hprod hab
  · have hnat : Int.natAbs ((pA : ℤ) - (pB : ℤ)) = pA - pB := by omega
    rw [hnat]
    exact central_gap_le ((Nat.mul_comm pB pA).trans hprod) hba
