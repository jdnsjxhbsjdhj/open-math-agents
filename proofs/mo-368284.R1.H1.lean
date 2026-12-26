import OMAReductions.R_mo_368284_R1

open scoped BigOperators
open ArithmeticFunction

private lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : sigma 1 p = p + 1 := by
  rw [sigma_apply, hp.divisors, Finset.sum_pair hp.one_lt.ne]
  ring

theorem OMA.solution : OMA.R_mo_368284_R1.H1 := by
  refine ⟨fun p hp hodd => ?_, fun n hn1 hodd hnp => ?_⟩
  · have hsp : sigma 1 p = p + 1 := sigma_one_prime hp
    rw [hsp]
    have hsub : p + 1 - p = 1 := by omega
    rw [hsub]
    have hs1 : sigma 1 1 = 1 := by simp
    rw [hs1]
    have hp3 : 3 ≤ p := by
      have := hp.two_le
      rcases hodd with ⟨k, rfl⟩
      omega
    have hdvd2 : 2 ∣ p + 1 := by
      rcases hodd with ⟨k, rfl⟩
      exact ⟨k + 1, by ring⟩
    let S : Finset ℕ := {1, 2, p + 1}
    have hsub_div : S ⊆ (p + 1).divisors := by
      intro d hd
      simp only [S, Finset.mem_insert, Finset.mem_singleton] at hd
      rcases hd with rfl | rfl | rfl
      · exact Nat.mem_divisors.mpr ⟨one_dvd _, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨hdvd2, by omega⟩
      · exact Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hsum_le : ∑ d ∈ S, d ^ 1 ≤ sigma 1 (p + 1) := by
      rw [sigma_apply]
      exact Finset.sum_le_sum_of_subset hsub_div
    have hS_val : ∑ d ∈ S, d ^ 1 = p + 4 := by
      have h12 : (1 : ℕ) ∉ ({2, p + 1} : Finset ℕ) := by simp; omega
      have h2p : (2 : ℕ) ∉ ({p + 1} : Finset ℕ) := by simp; omega
      simp only [S, pow_one]
      rw [Finset.sum_insert h12, Finset.sum_insert h2p, Finset.sum_singleton]
      omega
    omega
  · by_contra hlt
    rcases hodd with ⟨k, rfl⟩
    have hk : k = 1 ∨ k = 2 ∨ k = 3 := by omega
    rcases hk with rfl | rfl | rfl
    · exact hnp (by norm_num)
    · exact hnp (by norm_num)
    · exact hnp (by norm_num)
