import OMAReductions.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1_H1_R1

open Finset Real
open OMA.R_Erdos1052_erdos_1052_R3_H2_R2 (ucnt1052_formula)

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card=4 →
    n.factorization 2 % 4=2 → n=87360

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Erdos1052.IsUnitaryPerfect n →
    ((n.primeFactors.erase 2).filter (fun p => n.factorization p=1)).card=4 →
    n.factorization 2 % 4=2 → n=87360

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_Erdos1052_erdos_1052_R3_H2_R2_H2_R3_H3_R2_H3_R1_H1_R1_H1_R1
