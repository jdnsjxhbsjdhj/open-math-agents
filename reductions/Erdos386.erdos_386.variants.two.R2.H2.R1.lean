import OMAReductions.R_Erdos386_erdos_386_variants_two_R2

namespace OMA.R_Erdos386_erdos_386_variants_two_R2_H2_R1

/-- Elementary CRT step: combine local roots and identify the prime support.
The extra factor at 2 supplies the full 2-part even for blocks containing 2. -/
def H1 : Prop :=
  ∀ a b x : ℕ, 8 ∣ x^2 - 1 →
    (∀ p : ℕ, p.Prime → a ≤ p → p ≤ b → 8*p ∣ x^2 - 1) →
    8 * (∏ p ∈ (Finset.Icc a b).filter Nat.Prime, p) ∣ x^2 - 1 ∧ Squarefree ((∏ p ∈ (Finset.Icc a b).filter Nat.Prime, p)) ∧
    ∀ r : ℕ, r.Prime → (r ∣ (∏ p ∈ (Finset.Icc a b).filter Nat.Prime, p) ↔ a ≤ r ∧ r ≤ b)

/-- Seek small simultaneous roots using independent signs at odd primes.
For odd x the congruence modulo 8 is automatic. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ a b x : ℕ, N ≤ x ∧ Odd x ∧ x^2 < 16 * (∏ p ∈ (Finset.Icc a b).filter Nat.Prime, p) ∧
    ∀ p : ℕ, p.Prime → a ≤ p → p ≤ b → 8*p ∣ x^2 - 1

theorem main : H1 → H2 → OMA.R_Erdos386_erdos_386_variants_two_R2.H2 := by
  intro hcrt hroot N
  obtain ⟨a,b,x,hx,⟨k,hk⟩,hs,hl⟩ := hroot (2 * max N 4)
  have he : x^2 - 1 = 8 * ((k+1)*k/2) := by
    have hd : 2 ∣ (k+1)*k := by
      rcases Nat.even_or_odd k with ⟨t,ht⟩ | ⟨t,ht⟩
      · exact ⟨(k+1)*t, by rw [ht]; ring⟩
      · exact ⟨(t+1)*k, by rw [ht]; ring⟩
    have hm := Nat.mul_div_cancel' hd
    have ht : x^2 = 4*((k+1)*k)+1 := by rw [hk]; ring
    omega
  obtain ⟨⟨d,hd⟩,hsq,hpr⟩ := hcrt a b x (by rw [he]; exact dvd_mul_right _ _) hl
  have hpos : 1 < x^2 := by nlinarith [show 8 ≤ x by omega]
  have hone : d = 1 := by
    by_contra hn
    have hd0 : d ≠ 0 := by intro hz; rw [hz, mul_zero] at hd; omega
    have := Nat.mul_le_mul_left (8 * (∏ p ∈ (Finset.Icc a b).filter Nat.Prime, p)) (show 2 ≤ d by omega)
    omega
  rw [hone, mul_one] at hd
  have eq : (k+1) * (k+1-1) / 2 = (∏ p ∈ (Finset.Icc a b).filter Nat.Prime, p) := by
    rw [Nat.add_sub_cancel]
    omega
  refine ⟨k+1, by omega, ?_⟩
  rw [eq]
  exact ⟨hsq,a,b,hpr⟩

end OMA.R_Erdos386_erdos_386_variants_two_R2_H2_R1
