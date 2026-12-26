import OMAReductions.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1

/-!
Split H1 at z = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1_H1_R1

def H1 : Prop :=
  ∀ z e a : ℕ, z ≤ 300 → ∀ S : Finset ℕ, z.Prime → 5≤z → z<1577 → 3≤e → e%4=2 → 5≤a →
    (∀ p∈S,p.Prime ∧ p≠2) → (∀ p∈S,¬p∣2^a*z^e) →
    (2^a+1)*(z^e+1)*∏ p∈S,(p+1)=2^(a+1)*z^e*∏ p∈S,p →
    z=5 ∨ z=11 ∨ z=181

def H2 : Prop :=
  ∀ z e a : ℕ, 300 < z → ∀ S : Finset ℕ, z.Prime → 5≤z → z<1577 → 3≤e → e%4=2 → 5≤a →
    (∀ p∈S,p.Prime ∧ p≠2) → (∀ p∈S,¬p∣2^a*z^e) →
    (2^a+1)*(z^e+1)*∏ p∈S,(p+1)=2^(a+1)*z^e*∏ p∈S,p →
    z=5 ∨ z=11 ∨ z=181

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1.H1 := by
  intro h1 h2 z e a
  by_cases h : z ≤ 300
  · exact h1 z e a h
  · exact h2 z e a (Nat.lt_of_not_ge h)

end OMA.R_Erdos1052_erdos_1052_R2_H2_R1_H2_R2_H2_R1_H2_R1_H2_R2_H4_R1_H1_R1
