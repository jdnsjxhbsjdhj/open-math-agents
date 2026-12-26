import OMAReductions.R_oeis_a338790_R1_H2_R2_H2_R2_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a338790_R1_H2_R2_H2_R2_H1_R1.H1 := by
  intro n hn hn300 _ hcard
  exfalso
  set S := n.primeFactors
  have hprod : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hn (Nat.prod_primeFactors_dvd n)
  have hprime : ∀ p ∈ S, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors hp
  have h1 : 1 < (S \ {2, 3, 5}).card := by
    have := Finset.le_card_sdiff ({2, 3, 5} : Finset ℕ) S
    have hc : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at ha hb
  have ha7 : 7 ≤ a := by
    have hp := hprime a ha.1
    by_contra h; interval_cases a <;> norm_num at hp <;> simp_all
  have hb7 : 7 ≤ b := by
    have hp := hprime b hb.1
    by_contra h; interval_cases b <;> norm_num at hp <;> simp_all
  have hc_ne : (S \ {a, b, 2, 3}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff ({a, b, 2, 3} : Finset ℕ) S
    have h4 : ({a, b, 2, 3} : Finset ℕ).card ≤ 4 := by
      calc ({a, b, 2, 3} : Finset ℕ).card
          ≤ ({b, 2, 3} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({2, 3} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({3} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    omega
  obtain ⟨c, hc⟩ := hc_ne
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hc
  have hc5 : 5 ≤ c := by
    have hp := hprime c hc.1
    by_contra h; interval_cases c <;> norm_num at hp <;> simp_all
  have hd_ne : (S \ {a, b, c, 2}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff ({a, b, c, 2} : Finset ℕ) S
    have h4 : ({a, b, c, 2} : Finset ℕ).card ≤ 4 := by
      calc ({a, b, c, 2} : Finset ℕ).card
          ≤ ({b, c, 2} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, 2} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({2} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    omega
  obtain ⟨d, hd⟩ := hd_ne
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  have hd3 : 3 ≤ d := by
    have hp := hprime d hd.1
    by_contra h; interval_cases d <;> norm_num at hp; simp_all
  have he_ne : (S \ {a, b, c, d}).Nonempty := by
    rw [← Finset.card_pos]
    have := Finset.le_card_sdiff ({a, b, c, d} : Finset ℕ) S
    have h4 : ({a, b, c, d} : Finset ℕ).card ≤ 4 := by
      calc ({a, b, c, d} : Finset ℕ).card
          ≤ ({b, c, d} : Finset ℕ).card + 1 := Finset.card_insert_le _ _
        _ ≤ ({c, d} : Finset ℕ).card + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ ≤ ({d} : Finset ℕ).card + 1 + 1 + 1 := by gcongr; exact Finset.card_insert_le _ _
        _ = 4 := by simp
    omega
  obtain ⟨e, he⟩ := he_ne
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at he
  have he2 : 2 ≤ e := (hprime e he.1).two_le
  have hsub : ({e, d, c, b, a} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact he.1
    · exact hd.1
    · exact hc.1
    · exact hb.1
    · exact ha.1
  have hle : ∏ p ∈ ({e, d, c, b, a} : Finset ℕ), p ≤ ∏ p ∈ S, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub fun p hp _ => (hprime p hp).one_lt.le
  have heq : ∏ p ∈ ({e, d, c, b, a} : Finset ℕ), p = e * (d * (c * (b * a))) := by
    rw [Finset.prod_insert, Finset.prod_insert, Finset.prod_insert, Finset.prod_insert,
      Finset.prod_singleton]
    · simp [hab.symm]
    · simp [hc.2.1, hc.2.2.1]
    · simp [hd.2.1, hd.2.2.1, hd.2.2.2.1]
    · simp [he.2.1, he.2.2.1, he.2.2.2.1, he.2.2.2.2]
  rw [heq] at hle
  have hbig : 2 * (3 * (5 * (7 * 7))) ≤ e * (d * (c * (b * a))) := by gcongr
  omega
