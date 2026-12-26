import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ E ∈ ({∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}} : Finset (Finset ℕ)),
    E ≠ ({73,127} : Finset ℕ) → E ≠ ({107} : Finset ℕ) → E ≠ ({107,127} : Finset ℕ) →
    T.filter (· ≤ 127) ≠ {5,11,19,23,31,37,43} ∪ E

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 400 < p → p % 3 = 2 → 2^128 < p →
    ∀ T : Finset ℕ, (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ E ∈ ({∅, {47}, {53}, {61}, {71}, {73}, {107}, {127},
    {53,127}, {61,107}, {61,127}, {71,127}, {73,107}, {73,127}, {107,127}} : Finset (Finset ℕ)),
    E ≠ ({73,127} : Finset ℕ) → E ≠ ({107} : Finset ℕ) → E ≠ ({107,127} : Finset ℕ) →
    T.filter (· ≤ 127) ≠ {5,11,19,23,31,37,43} ∪ E

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
