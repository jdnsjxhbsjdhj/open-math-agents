import OMAReductions.R_oeis_a400171_R2_H2_R1_H2_R1_H1_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a400171_R2_H2_R1_H2_R1_H1_R1.H1 := by
  intro k hk1 hk301 _ _ _ hcard _ _
  exfalso
  set S := k.primeFactors
  have hprime : ∀ p ∈ S, p.Prime := fun _ hp => Nat.prime_of_mem_primeFactors hp
  have hcard4 : ∀ w x y z : ℕ, ({w, x, y, z} : Finset ℕ).card ≤ 4 := fun w x y z =>
    le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
      (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ
        (le_trans (Finset.card_insert_le _ _) (Nat.succ_le_succ (by simp))))))
  have h1 : 1 < (S \ {2, 3, 5}).card := by
    have hT : ({2, 3, 5} : Finset ℕ).card = 3 := by decide
    have := Finset.le_card_sdiff {2, 3, 5} S
    omega
  obtain ⟨a, ha, b, hb, hab⟩ := Finset.one_lt_card.mp h1
  rw [Finset.mem_sdiff] at ha hb
  have ha7 : 7 ≤ a := by
    have hp := hprime a ha.1
    by_contra hlt
    have : a < 7 := by omega
    interval_cases a <;> norm_num at hp <;> simp_all
  have hb7 : 7 ≤ b := by
    have hp := hprime b hb.1
    by_contra hlt
    have : b < 7 := by omega
    interval_cases b <;> norm_num at hp <;> simp_all
  have hc_ex : (S \ {a, b, 2, 3}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (S \ {a, b, 2, 3}).card = 0 := by simp [hemp]
    have hT := hcard4 a b 2 3
    have := Finset.le_card_sdiff {a, b, 2, 3} S
    omega
  obtain ⟨c, hc⟩ := hc_ex
  rw [Finset.mem_sdiff] at hc
  have hc5 : 5 ≤ c := by
    have hp := hprime c hc.1
    by_contra hlt
    have : c < 5 := by omega
    interval_cases c <;> norm_num at hp <;> simp_all
  have hd_ex : (S \ {a, b, c, 2}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (S \ {a, b, c, 2}).card = 0 := by simp [hemp]
    have hT := hcard4 a b c 2
    have := Finset.le_card_sdiff {a, b, c, 2} S
    omega
  obtain ⟨d, hd⟩ := hd_ex
  rw [Finset.mem_sdiff] at hd
  have hd3 : 3 ≤ d := by
    have hp := (hprime d hd.1).two_le
    by_contra hlt
    have : d = 2 := by omega
    simp_all
  have he_ex : (S \ {a, b, c, d}).Nonempty := by
    rw [Finset.nonempty_iff_ne_empty]
    intro hemp
    have h0 : (S \ {a, b, c, d}).card = 0 := by simp [hemp]
    have hT := hcard4 a b c d
    have := Finset.le_card_sdiff {a, b, c, d} S
    omega
  obtain ⟨e, he⟩ := he_ex
  rw [Finset.mem_sdiff] at he
  have he2 : 2 ≤ e := (hprime e he.1).two_le
  have hsub : ({a, b, c, d, e} : Finset ℕ) ⊆ S := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl
    · exact ha.1
    · exact hb.1
    · exact hc.1
    · exact hd.1
    · exact he.1
  have hprod_le : ∏ p ∈ ({a, b, c, d, e} : Finset ℕ), p ≤ ∏ p ∈ S, p :=
    Finset.prod_le_prod_of_subset_of_one_le' hsub (fun p hp _ => (hprime p hp).one_le)
  have hprod_eq : ∏ p ∈ ({a, b, c, d, e} : Finset ℕ), p = a * (b * (c * (d * e))) := by
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc hd he
    rw [Finset.prod_insert (by simp [hab, Ne.symm hc.2.1, Ne.symm hd.2.1, Ne.symm he.2.1])]
    rw [Finset.prod_insert (by simp [Ne.symm hc.2.2.1, Ne.symm hd.2.2.1, Ne.symm he.2.2.1])]
    rw [Finset.prod_insert (by simp [Ne.symm hd.2.2.2.1, Ne.symm he.2.2.2.1])]
    rw [Finset.prod_insert (by simp [Ne.symm he.2.2.2.2])]
    simp
  have hprod_dvd : ∏ p ∈ S, p ≤ k :=
    Nat.le_of_dvd (by omega) (Nat.prod_primeFactors_dvd k)
  rw [hprod_eq] at hprod_le
  have hmul : 7 * (7 * (5 * (3 * 2))) ≤ a * (b * (c * (d * e))) := by gcongr
  omega
