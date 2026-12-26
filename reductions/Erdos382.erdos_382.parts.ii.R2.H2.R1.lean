import OMAReductions.R_Erdos382_erdos_382_parts_ii_R2

namespace OMA.R_Erdos382_erdos_382_parts_ii_R2_H2_R1

/-- Square offsets split because a + 1 divides p + a. -/
def H1 : Prop :=
  ∀ p a : ℕ, a < p → a + 1 ∣ p - 1 →
    ∃ x y z : ℕ, x ≤ p ∧ y ≤ p ∧ z ≤ p ∧ p ^ 2 - a ^ 2 = x * y * z

/-- Simultaneous bounded factorizations for the irreducible quadratics
X² - i along primes congruent to one modulo (k + 1)!. -/
def H2 : Prop :=
  ∀ k : ℕ, ∃ p : ℕ, p.Prime ∧ k < p ∧ Nat.factorial (k + 1) ∣ p - 1 ∧
    ∀ i : ℕ, i ≤ k → (∀ a : ℕ, i ≠ a ^ 2) →
      ∃ x y z : ℕ, x ≤ p ∧ y ≤ p ∧ z ≤ p ∧ p ^ 2 - i = x * y * z

theorem square_split : H1 := by
  intro p a ha hd
  obtain ⟨t, ht⟩ := hd
  have h : p = (a + 1) * t + 1 := by omega
  refine ⟨p - a, a + 1, t + 1, by omega, ha, by nlinarith, ?_⟩
  have he : (a + 1) * (t + 1) = p + a := by linarith
  rw [Nat.mul_assoc, he, Nat.sub_mul, Nat.mul_add, Nat.mul_add, pow_two, pow_two]
  rw [Nat.mul_comm a p]
  omega

theorem main : H1 → H2 → OMA.R_Erdos382_erdos_382_parts_ii_R2.H2 := by
  intro h₁ h₂ k
  obtain ⟨p, hp, hk, hf, hs⟩ := h₂ k
  have hp2 := hp.two_le
  have hsq : p ≤ p ^ 2 := by nlinarith
  refine ⟨p ^ 2 - k, p ^ 2, p, by omega, by omega, by omega, by omega, hp, ?_,
    Or.inl ⟨p ^ 2, Finset.mem_Icc.mpr ⟨by omega, le_rfl⟩, dvd_refl _⟩⟩
  intro m hm q hq hd
  obtain ⟨hl, hu⟩ := Finset.mem_Icc.mp hm
  let i := p ^ 2 - m
  have hi : i ≤ k := by unfold i; omega
  have fac : ∃ x y z : ℕ, x ≤ p ∧ y ≤ p ∧ z ≤ p ∧ p ^ 2 - i = x * y * z := by
    by_cases h : ∃ a : ℕ, i = a ^ 2
    · obtain ⟨a, ha⟩ := h
      have hak : a ≤ k := by nlinarith
      rw [ha]
      exact h₁ p a (by omega) (dvd_trans (Nat.dvd_factorial (by omega) (by omega)) hf)
    · exact hs i hi (fun a he => h ⟨a, he⟩)
  obtain ⟨x, y, z, hx, hy, hz, he⟩ := fac
  have hm' : m = x * y * z := by unfold i at he; omega
  have hpos : 0 < x * y * z := by omega
  have hx' : 0 < x := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  have hy' : 0 < y := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  have hz' : 0 < z := Nat.pos_of_ne_zero (by intro h; simp [h] at hpos)
  rw [hm'] at hd
  rcases hq.dvd_mul.mp hd with h | h
  · rcases hq.dvd_mul.mp h with d | d
    · exact (Nat.le_of_dvd hx' d).trans hx
    · exact (Nat.le_of_dvd hy' d).trans hy
  · exact (Nat.le_of_dvd hz' h).trans hz

end OMA.R_Erdos382_erdos_382_parts_ii_R2_H2_R1
