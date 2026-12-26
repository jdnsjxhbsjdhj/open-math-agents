import OMAReductions.R_Erdos1108_erdos_1108_parts_ii_R1

namespace OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H3_R2

/-- In the upper half interval only the factor p itself contributes a p. -/
def H1 : Prop :=
  ∀ m p : ℕ, p.Prime → p ≤ m → m < 2 * p → ¬ p ^ 2 ∣ m.factorial

/-- Uniform bound on the possible starting indices. -/
def H2 : Prop :=
  ∃ B : ℕ, ∀ m : ℕ, 4 ≤ m → ({b : ℕ | (∃ T : Finset ℕ, (∀ n ∈ T, m < n) ∧
    b = 1 + ∑ n ∈ T, (m + 1).ascFactorial (n - m)) ∧
    (∀ p : ℕ, p.Prime → p ≤ m → m < 2 * p → p ∣ b) ∧
    (∀ p : ℕ, p.Prime → m < p → p ∣ b → p ^ 2 ∣ b)}).Nonempty → m ≤ B

/-- Finiteness in a single fixed rising factorial expansion. -/
def H3 : Prop :=
  ∀ m : ℕ, 4 ≤ m → ({b : ℕ | (∃ T : Finset ℕ, (∀ n ∈ T, m < n) ∧
    b = 1 + ∑ n ∈ T, (m + 1).ascFactorial (n - m)) ∧
    (∀ p : ℕ, p.Prime → p ≤ m → m < 2 * p → p ∣ b) ∧
    (∀ p : ℕ, p.Prime → m < p → p ∣ b → p ^ 2 ∣ b)}).Finite

theorem main : H1 → H2 → H3 → OMA.R_Erdos1108_erdos_1108_parts_ii_R1.H3 := by
  rintro h1 ⟨B, hB⟩ h3
  let tails : ℕ → Set ℕ := fun m =>
    {b : ℕ | (∃ T : Finset ℕ, (∀ n ∈ T, m < n) ∧
    b = 1 + ∑ n ∈ T, (m + 1).ascFactorial (n - m)) ∧
    (∀ p : ℕ, p.Prime → p ≤ m → m < 2 * p → p ∣ b) ∧
    (∀ p : ℕ, p.Prime → m < p → p ∣ b → p ^ 2 ∣ b)}
  have hfin : (⋃ m ∈ Set.Icc 4 B, (fun b : ℕ => m.factorial * b) '' tails m).Finite :=
    (Set.finite_Icc 4 B).biUnion fun m hm => (h3 m hm.1).image _
  refine (hfin.insert 0).subset ?_
  rintro a ⟨S, hs, rfl, hp⟩
  rcases S.eq_empty_or_nonempty with h | h
  · simp [h]
  let m := S.min' h
  have hm : m ∈ S := S.min'_mem h
  have h4 := hs m hm
  let T := S.erase m
  have ht : ∀ n ∈ T, m < n := by
    intro n hn
    obtain ⟨hne, hn'⟩ := Finset.mem_erase.mp hn
    exact lt_of_le_of_ne (S.min'_le n hn') (Ne.symm hne)
  let b := 1 + ∑ n ∈ T, (m + 1).ascFactorial (n - m)
  have he : (∑ n ∈ S, n.factorial) = m.factorial * b := by
    unfold b
    rw [mul_add, mul_one, Finset.mul_sum, ← Finset.add_sum_erase S Nat.factorial hm]
    congr 1
    apply Finset.sum_congr rfl
    intro n hn
    rw [Nat.factorial_mul_ascFactorial, Nat.add_sub_of_le (ht n hn).le]
  rw [he] at hp ⊢
  have hb : 0 < b := Nat.add_pos_left Nat.one_pos _
  have sq : ∀ p : ℕ, p.Prime → p ∣ m.factorial * b → p ^ 2 ∣ m.factorial * b := by
    intro p hpr hd
    exact hp p (Nat.mem_primeFactors.mpr ⟨hpr, hd, (Nat.mul_pos (Nat.factorial_pos _) hb).ne'⟩)
  have hmem : b ∈ tails m := by
    refine ⟨⟨T, ht, rfl⟩, ?_, ?_⟩
    · intro p hpr hle hlt
      have hd := Nat.dvd_factorial hpr.pos hle
      have hd2 := sq p hpr (dvd_mul_of_dvd_left hd b)
      obtain ⟨k, hk⟩ := hd
      rw [hk, mul_assoc, pow_two] at hd2
      rcases hpr.dvd_mul.mp (Nat.dvd_of_mul_dvd_mul_left hpr.pos hd2) with hk' | hb'
      · exact False.elim (h1 m p hpr hle hlt (by
          rw [hk, pow_two]
          exact Nat.mul_dvd_mul_left p hk'))
      · exact hb'
    · intro p hpr hlt hd
      have hc := hpr.coprime_iff_not_dvd.mpr (mt hpr.dvd_factorial.mp (not_le.mpr hlt))
      exact (hc.pow_left 2).dvd_of_dvd_mul_left (sq p hpr (dvd_mul_of_dvd_right hd _))
  exact Set.mem_insert_of_mem _ (Set.mem_biUnion ⟨h4, hB m h4 ⟨b, hmem⟩⟩ ⟨b, hmem, rfl⟩)

end OMA.R_Erdos1108_erdos_1108_parts_ii_R1_H3_R2
