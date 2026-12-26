import OMAReductions.R_oeis_a347228_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a347228_R1_H2_R1_H2_R1.H1 := by
  intro n hn1 hlt hcard hpow _hm
  exfalso
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hcard
  have hS_prime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hS_sub hp)
  have hS_dvd : ∀ p ∈ S, p ^ 2 ∣ n := fun p hp =>
    hpow p (hS_prime p hp) (Nat.dvd_of_mem_primeFactors (hS_sub hp))
  have hex5 : ∃ r ∈ S, 5 ≤ r := by
    by_contra hall
    have hsub23 : S ⊆ ({2, 3} : Finset ℕ) := by
      intro p hp
      have hp_pr := hS_prime p hp
      have hp2 := hp_pr.two_le
      have hlt5 : p < 5 := by
        by_contra hge
        exact hall ⟨p, hp, by omega⟩
      have hne4 : p ≠ 4 := by
        rintro rfl
        exact absurd hp_pr (by norm_num)
      simp only [Finset.mem_insert, Finset.mem_singleton]
      omega
    have hle2 : S.card ≤ ({2, 3} : Finset ℕ).card := Finset.card_le_card hsub23
    have hc2 : ({2, 3} : Finset ℕ).card = 2 := by decide
    omega
  obtain ⟨r, hr, hr5⟩ := hex5
  set S₁ := S.erase r
  have hcard1 : S₁.card = 2 := by
    rw [Finset.card_erase_of_mem hr, hS_card]
  have hex3 : ∃ q ∈ S₁, 3 ≤ q := by
    by_contra hall
    have hsub2 : S₁ ⊆ ({2} : Finset ℕ) := by
      intro p hp
      have hp_pr := hS_prime p (Finset.mem_of_mem_erase hp)
      have hp2 := hp_pr.two_le
      have hlt3 : p < 3 := by
        by_contra hge
        exact hall ⟨p, hp, by omega⟩
      simp only [Finset.mem_singleton]
      omega
    have hle1 : S₁.card ≤ ({2} : Finset ℕ).card := Finset.card_le_card hsub2
    have hc1 : ({2} : Finset ℕ).card = 1 := by decide
    omega
  obtain ⟨q, hq, hq3⟩ := hex3
  set S₂ := S₁.erase q
  have hcard2 : S₂.card = 1 := by
    rw [Finset.card_erase_of_mem hq, hcard1]
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hcard2
  have hu_S2 : u ∈ S₂ := hu_eq ▸ Finset.mem_singleton_self u
  have hu_S1 : u ∈ S₁ := Finset.mem_of_mem_erase hu_S2
  have hu_mem : u ∈ S := Finset.mem_of_mem_erase hu_S1
  have hq_mem : q ∈ S := Finset.mem_of_mem_erase hq
  have huq : u ≠ q := Finset.ne_of_mem_erase hu_S2
  have hur : u ≠ r := Finset.ne_of_mem_erase hu_S1
  have hqr : q ≠ r := Finset.ne_of_mem_erase hq
  have hu2 : 2 ≤ u := (hS_prime u hu_mem).two_le
  have hc_uq : Nat.Coprime (u ^ 2) (q ^ 2) :=
    ((Nat.coprime_primes (hS_prime u hu_mem) (hS_prime q hq_mem)).mpr huq).pow 2 2
  have hc_ur : Nat.Coprime (u ^ 2) (r ^ 2) :=
    ((Nat.coprime_primes (hS_prime u hu_mem) (hS_prime r hr)).mpr hur).pow 2 2
  have hc_qr : Nat.Coprime (q ^ 2) (r ^ 2) :=
    ((Nat.coprime_primes (hS_prime q hq_mem) (hS_prime r hr)).mpr hqr).pow 2 2
  have hdvd_uq : u ^ 2 * q ^ 2 ∣ n :=
    hc_uq.mul_dvd_of_dvd_of_dvd (hS_dvd u hu_mem) (hS_dvd q hq_mem)
  have hdvd_uqr : u ^ 2 * q ^ 2 * r ^ 2 ∣ n :=
    (hc_ur.mul_left hc_qr).mul_dvd_of_dvd_of_dvd hdvd_uq (hS_dvd r hr)
  have hprod_le : u ^ 2 * q ^ 2 * r ^ 2 ≤ n := Nat.le_of_dvd (by omega) hdvd_uqr
  have hr25 : 25 ≤ r ^ 2 := by nlinarith
  have hq9 : 9 ≤ q ^ 2 := by nlinarith
  have hu4 : 4 ≤ u ^ 2 := by nlinarith
  have h36 : 36 ≤ u ^ 2 * q ^ 2 := Nat.mul_le_mul hu4 hq9
  have h900 : 900 ≤ u ^ 2 * q ^ 2 * r ^ 2 := Nat.mul_le_mul h36 hr25
  omega
