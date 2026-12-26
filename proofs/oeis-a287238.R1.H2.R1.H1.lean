import OMAReductions.R_oeis_a287238_R1_H2_R1
import Mathlib

open OMA.S_oeis_a287238

theorem OMA.solution : OMA.R_oeis_a287238_R1_H2_R1.H1 := by
  intro n hn2
  let F : Finset ℕ :=
    (Finset.Icc 4 ((n - 1) ^ 2)).filter
      (fun m => ¬ m.Prime ∧ ∑ i ∈ Nat.properDivisors m, i = n)
  have hsub : {m : ℕ | 0 < m ∧ ∑ i ∈ Nat.properDivisors m, i = n} ⊆ (F : Set ℕ) := by
    rintro m ⟨hm0, hsum⟩
    have hm_ne1 : m ≠ 1 := by
      rintro rfl
      simp at hsum
      omega
    have hnotp : ¬ m.Prime := by
      intro hp
      rw [Nat.Prime.properDivisors hp] at hsum
      simp at hsum
      omega
    have hm4 : 4 ≤ m := by
      by_contra! hlt
      interval_cases m
      · omega
      · exact hnotp (by decide)
      · exact hnotp (by decide)
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime hm_ne1
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hpsq : p ^ 2 ≤ m := Nat.minFac_sq_le_self hm0 hnotp
    let q := m / p
    have hpq : p * q = m := Nat.mul_div_cancel' hpdvd
    have hp2 : 2 ≤ p := hp.two_le
    have hqp : p ≤ q := by nlinarith
    have hqm : q < m := by nlinarith
    have h1_mem : 1 ∈ m.properDivisors := Nat.mem_properDivisors.mpr ⟨one_dvd m, by omega⟩
    have hq_mem : q ∈ m.properDivisors :=
      Nat.mem_properDivisors.mpr ⟨⟨p, by rw [mul_comm, hpq]⟩, hqm⟩
    have hpair_sub : ({1, q} : Finset ℕ) ⊆ m.properDivisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx'
      · exact h1_mem
      · rw [Finset.mem_singleton.mp hx']
        exact hq_mem
    have h1q_le : 1 + q ≤ n := by
      have hle := Finset.sum_le_sum_of_subset_of_nonneg (f := fun i : ℕ => i) hpair_sub (fun _ _ _ => Nat.zero_le _)
      rw [Finset.sum_pair (by omega : (1 : ℕ) ≠ q), hsum] at hle
      exact hle
    have hq_bound : q ≤ n - 1 := by omega
    have hm_bound : m ≤ (n - 1) ^ 2 := by
      calc
        m = p * q := hpq.symm
        _ ≤ q * q := Nat.mul_le_mul_right q hqp
        _ = q ^ 2 := (sq q).symm
        _ ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left hq_bound 2
    exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm4, hm_bound⟩, hnotp, hsum⟩)
  unfold preimageCount
  calc
    Set.ncard {m : ℕ | 0 < m ∧ ∑ i ∈ Nat.properDivisors m, i = n}
      ≤ Set.ncard (F : Set ℕ) := Set.ncard_le_ncard hsub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
