import OMAReductions.R_Erdos830_erdos_830_parts_i_R1

namespace OMA.R_Erdos830_erdos_830_parts_i_R1_H2_R1

/-- Multiplicativity of the divisor sum when adjoining one new prime,
with the full product separated from its proper divisors. -/
def H1 : Prop :=
  ∀ m p : ℕ, 0 < m → Nat.Prime p → Nat.Coprime m p →
    m*p + (∑ d ∈ (m*p).properDivisors, d) =
      (∑ d ∈ m.divisors, d) * (p+1)

/-- Search over bases u,v. Their divisor sums A,B determine the positive
excess D = uB + vA - AB and hence both candidate primes by exact division.
For example u = 20 and v = 4 give A = 42, B = 7, D = 14 and primes 11,71. -/
def H2 : Prop :=
  ∀ N : ℕ, ∃ u v D p q : ℕ,
    N ≤ u ∧ 0 < u ∧ 0 < v ∧ 0 < D ∧
    Nat.Prime p ∧ Nat.Prime q ∧ Nat.Coprime u p ∧ Nat.Coprime v q ∧
    u*p < v*q ∧
    let A := ∑ d ∈ u.divisors, d
    let B := ∑ d ∈ v.divisors, d
    D + A*B = u*B + v*A ∧
    D*(p+1) = B*(u+v) ∧ D*(q+1) = A*(u+v)

theorem main : H1 → H2 → OMA.R_Erdos830_erdos_830_parts_i_R1.H2 := by
  intro hsum search N
  obtain ⟨u,v,D,p,q,hu,hu0,hv0,hD,hp,hq,hup,hvq,hlt,he,hp',hq'⟩ := search N
  let A := ∑ d ∈ u.divisors, d
  let B := ∑ d ∈ v.divisors, d
  change D + A*B = u*B + v*A at he
  change D*(p+1) = B*(u+v) at hp'
  change D*(q+1) = A*(u+v) at hq'
  have balance : D*(u*p + v*q) = A*B*(u+v) := by
    apply Nat.add_right_cancel (m := D*(u+v))
    calc
      _ = u*(D*(p+1)) + v*(D*(q+1)) := by ring
      _ = (u*B + v*A)*(u+v) := by rw [hp', hq']; ring
      _ = _ := by rw [← he]; ring
  have left : u*p + (∑ d ∈ (u*p).properDivisors, d) = u*p + v*q := by
    rw [hsum u p hu0 hp hup]
    change A*(p+1) = u*p + v*q
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [balance, ← mul_assoc, mul_comm D, mul_assoc A D, hp', mul_assoc]
  have right : v*q + (∑ d ∈ (v*q).properDivisors, d) = v*q + u*p := by
    rw [hsum v q hv0 hq hvq, add_comm (v*q)]
    change B*(q+1) = u*p + v*q
    apply Nat.eq_of_mul_eq_mul_left hD
    rw [balance, ← mul_assoc, mul_comm D, mul_assoc B D, hq', mul_comm A B, mul_assoc]
  have hs := Nat.add_left_cancel left
  refine ⟨u*p, hu.trans (Nat.le_mul_of_pos_right u hp.pos),
    Nat.mul_pos hu0 hp.pos, ?_, ?_⟩
  · rw [hs]
    exact hlt.ne
  · rw [hs]
    exact Nat.add_left_cancel right

end OMA.R_Erdos830_erdos_830_parts_i_R1_H2_R1
