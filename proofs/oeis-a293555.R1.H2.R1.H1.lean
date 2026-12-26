import OMAReductions.R_oeis_a293555_R1_H2_R1
import Mathlib

open OMA.S_oeis_a293555

private lemma A243822_prime_zero {p : ℕ} (hp : p.Prime) : A243822 p = 0 := by
  unfold A243822
  apply Finset.card_eq_zero.mpr
  ext k
  simp only [Finset.mem_filter, Finset.mem_Ico, Finset.notMem_empty, iff_false, not_and]
  intro hk hrad hndvd
  by_cases hk1 : k = 1
  · subst hk1; exact hndvd (one_dvd p)
  · obtain ⟨q, hqp, hqk⟩ := Nat.exists_prime_and_dvd hk1
    have hq_mem : q ∈ k.primeFactors := Nat.mem_primeFactors.mpr ⟨hqp, hqk, by omega⟩
    have hq_rad : q ∣ rad k := Finset.dvd_prod_of_mem _ hq_mem
    have hq_p : q ∣ p := dvd_trans hq_rad hrad
    have hqe : q = p := ((Nat.dvd_prime hp).mp hq_p).resolve_left hqp.ne_one
    have hle : p ≤ k := hqe ▸ Nat.le_of_dvd (by omega) hqk
    omega

private lemma A243822_six_pos : 0 < A243822 6 := by
  unfold A243822
  apply Finset.card_pos.mpr
  refine ⟨4, Finset.mem_filter.mpr ⟨by decide, ?_, by decide⟩⟩
  unfold rad
  have hpf4 : (4 : ℕ).primeFactors = {2} := by
    rw [show (4 : ℕ) = 2 ^ 2 by rfl, Nat.primeFactors_pow 2 (by decide : 2 ≠ 0),
      Nat.Prime.primeFactors Nat.prime_two]
  rw [hpf4, Finset.prod_singleton]
  decide

theorem OMA.solution : OMA.R_oeis_a293555_R1_H2_R1.H1 := by
  intro m hm hr k hk1 hkm hcase
  have hrec : A243822 k < A243822 m := hr.2 k hk1 hkm
  rcases hcase with hdvd | hkp
  · have hdiv_le : k.divisors.card ≤ m.divisors.card :=
      Finset.card_le_card (Nat.divisors_subset_of_dvd (by omega : m ≠ 0) hdvd)
    omega
  · have hm_pos : 0 < A243822 m := lt_trans A243822_six_pos (hr.2 6 (by omega) (by omega))
    have hm_notp : ¬ m.Prime := fun hmp => by rw [A243822_prime_zero hmp] at hm_pos; omega
    let p := m.minFac
    have hp : p.Prime := Nat.minFac_prime (by omega : m ≠ 1)
    have hpdvd : p ∣ m := Nat.minFac_dvd m
    have hp_lt_m : p < m := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hpdvd) (fun e => hm_notp (e ▸ hp))
    have h3 : ({1, p, m} : Finset ℕ) ⊆ m.divisors := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx1
      · exact Nat.mem_divisors.mpr ⟨one_dvd m, by omega⟩
      · rcases Finset.mem_insert.mp hx1 with rfl | hx2
        · exact Nat.mem_divisors.mpr ⟨hpdvd, by omega⟩
        · rw [Finset.mem_singleton.mp hx2]
          exact Nat.mem_divisors.mpr ⟨dvd_rfl, by omega⟩
    have hcard3 : ({1, p, m} : Finset ℕ).card = 3 := by
      have hp1 : 1 < p := hp.one_lt
      rw [Finset.card_insert_of_notMem (by simp; omega),
        Finset.card_pair (by omega : p ≠ m)]
    have hm_div3 : 3 ≤ m.divisors.card := hcard3 ▸ Finset.card_le_card h3
    have hk_div2 : k.divisors.card = 2 := by
      rw [Nat.Prime.divisors hkp, Finset.card_pair hkp.ne_one.symm]
    omega
