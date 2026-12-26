import OMAReductions.R_Erdos366_erdos_366_variants_weaker_R2

namespace OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R3

/-- Search the roots of X(X+1) modulo m³. At each prime power dividing
the modulus the only choices are 0 and -1. The quotient must divide m². -/
def H1 : Prop :=
  ∃ m n : ℕ, 0 < n ∧ n < m^3 ∧ m^3 ∣ n*(n+1) ∧ n*(n+1) / m^3 ∣ m^2

/-- A coprime factor inherits the lower exponent bound when the product
is sandwiched in divisibility between the third and fifth powers. -/
def H2 : Prop :=
  ∀ x y m : ℕ, Nat.Coprime x y → m^3 ∣ x*y → x*y ∣ m^5 → Nat.Full 3 x

theorem transfer : H2 := by
  intro x y m hxy hlo hhi p hp
  obtain ⟨hprime,hd,-⟩ := Nat.mem_primeFactors.mp hp
  have hm : p ∣ m := hprime.dvd_of_dvd_pow
    ((hd.trans (dvd_mul_right x y)).trans hhi)
  exact ((hxy.coprime_dvd_left hd).pow_left 3).dvd_of_dvd_mul_right
    ((pow_dvd_pow_of_dvd hm 3).trans hlo)

theorem main : H1 → H2 → OMA.R_Erdos366_erdos_366_variants_weaker_R2.H1 := by
  rintro ⟨m,n,hn,_,hlo,hq⟩ h
  have hhi : n*(n+1) ∣ m^5 := by
    have hd := Nat.mul_dvd_mul_left (m^3) hq
    rw [Nat.mul_div_cancel' hlo, ← pow_add] at hd
    exact hd
  have hc : Nat.Coprime n (n+1) := by simp
  apply OMA.R_Erdos366_erdos_366_variants_weaker_R2.specialized_witness
  refine ⟨n,hn,h n (n+1) m hc hlo hhi,?_⟩
  rw [mul_comm n] at hlo hhi
  exact h (n+1) n m hc.symm hlo hhi

end OMA.R_Erdos366_erdos_366_variants_weaker_R2_H1_R3
