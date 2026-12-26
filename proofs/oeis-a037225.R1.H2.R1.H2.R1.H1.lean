import OMAReductions.R_oeis_a037225_R1_H2_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a037225_R1_H2_R1_H2_R1.H1 := by
  intro n hn _ _ hcard _
  exfalso
  set S := (2 * n + 1).primeFactors
  have hodd : ∀ p ∈ S, p.Prime ∧ p ≠ 2 := by
    intro p hp
    have hp' : p.Prime := Nat.prime_of_mem_primeFactors hp
    have hdvd : p ∣ 2 * n + 1 := Nat.dvd_of_mem_primeFactors hp
    refine ⟨hp', ?_⟩
    rintro rfl
    omega
  have h1 : (S \ {3, 5, 7}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S ⊆ {3, 5, 7} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    have h3 : ({3, 5, 7} : Finset ℕ).card ≤ 3 := by decide
    omega
  obtain ⟨a, ha⟩ := h1
  have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
  have ha_ge : 11 ≤ a := by
    have ⟨hp, h2⟩ := hodd a haS
    have hnot : a ∉ ({3, 5, 7} : Finset ℕ) := (Finset.mem_sdiff.mp ha).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_contra hlt
    have hlt' : a < 11 := by omega
    interval_cases a <;> (try omega) <;> (revert hp; decide)
  have h2 : ((S.erase a) \ {3, 5}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : S.erase a ⊆ {3, 5} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    have hcard_e : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
    have h2c : ({3, 5} : Finset ℕ).card ≤ 2 := by decide
    omega
  obtain ⟨b, hb⟩ := h2
  have hbE : b ∈ S.erase a := (Finset.mem_sdiff.mp hb).1
  have hbS : b ∈ S := Finset.mem_of_mem_erase hbE
  have hba : b ≠ a := Finset.ne_of_mem_erase hbE
  have hb_ge : 7 ≤ b := by
    have ⟨hp, h2⟩ := hodd b hbS
    have hnot : b ∉ ({3, 5} : Finset ℕ) := (Finset.mem_sdiff.mp hb).2
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hnot
    by_contra hlt
    have hlt' : b < 7 := by omega
    interval_cases b <;> (try omega) <;> (revert hp; decide)
  have h3 : (((S.erase a).erase b) \ {3}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hsub : (S.erase a).erase b ⊆ {3} := Finset.sdiff_eq_empty_iff_subset.mp hemp
    have hle := Finset.card_le_card hsub
    have hcard_e1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
    have hcard_e2 : ((S.erase a).erase b).card = (S.erase a).card - 1 := Finset.card_erase_of_mem hbE
    have h1c : ({3} : Finset ℕ).card ≤ 1 := by decide
    omega
  obtain ⟨c, hc⟩ := h3
  have hcE : c ∈ (S.erase a).erase b := (Finset.mem_sdiff.mp hc).1
  have hcEa : c ∈ S.erase a := Finset.mem_of_mem_erase hcE
  have hcS : c ∈ S := Finset.mem_of_mem_erase hcEa
  have hcb : c ≠ b := Finset.ne_of_mem_erase hcE
  have hca : c ≠ a := Finset.ne_of_mem_erase hcEa
  have hc_ge : 5 ≤ c := by
    have ⟨hp, h2⟩ := hodd c hcS
    have hnot : c ∉ ({3} : Finset ℕ) := (Finset.mem_sdiff.mp hc).2
    simp only [Finset.mem_singleton] at hnot
    by_contra hlt
    have hlt' : c < 5 := by omega
    interval_cases c <;> (try omega) <;> (revert hp; decide)
  have h4 : (((S.erase a).erase b).erase c).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have hcard_e1 : (S.erase a).card = S.card - 1 := Finset.card_erase_of_mem haS
    have hcard_e2 : ((S.erase a).erase b).card = (S.erase a).card - 1 := Finset.card_erase_of_mem hbE
    have hcard_e3 : (((S.erase a).erase b).erase c).card = ((S.erase a).erase b).card - 1 :=
      Finset.card_erase_of_mem hcE
    rw [hemp, Finset.card_empty] at hcard_e3
    omega
  obtain ⟨d, hd⟩ := h4
  have hdE2 : d ∈ (S.erase a).erase b := Finset.mem_of_mem_erase hd
  have hdE1 : d ∈ S.erase a := Finset.mem_of_mem_erase hdE2
  have hdS : d ∈ S := Finset.mem_of_mem_erase hdE1
  have hdc : d ≠ c := Finset.ne_of_mem_erase hd
  have hdb : d ≠ b := Finset.ne_of_mem_erase hdE2
  have hda : d ≠ a := Finset.ne_of_mem_erase hdE1
  have hd_ge : 3 ≤ d := by
    have ⟨hp, h2⟩ := hodd d hdS
    have := hp.two_le
    omega
  have hsub : ({a, b, c, d} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl <;> assumption
  have hprod_le : ∏ p ∈ ({a, b, c, d} : Finset ℕ), p ≤ ∏ p ∈ S, p := by
    apply Finset.prod_le_prod_of_subset_of_one_le' hsub
    intro p hp _
    exact (hodd p hp).1.one_le
  have hprod_eq : ∏ p ∈ ({a, b, c, d} : Finset ℕ), p = a * (b * (c * d)) := by
    simp [Finset.prod_insert, hba.symm, hca.symm, hda.symm, hcb.symm, hdb.symm, hdc.symm]
  have hS_le : ∏ p ∈ S, p ≤ 2 * n + 1 :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd (2 * n + 1))
  have hmul : 11 * (7 * (5 * 3)) ≤ a * (b * (c * d)) := by
    gcongr
  omega
