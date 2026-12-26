import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1

open Finset
open scoped BigOperators
open private TernarySupport.weight TernarySound.Inv from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1
open Finset
open scoped BigOperators
open private TernarySound.Inv TernarySupport.weight from OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(137, insert 137 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (487, insert 487 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (563, insert 563 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (607, insert 607 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (683, insert 683 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (751, insert 751 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (761, insert 761 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (773, insert 773 ({5,11,19,23,31,43,47,61,127} : Finset ℕ))} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 400 < p → p % 3 = 2 → 2^128 < p → ∀ T : Finset ℕ,
    (∀ r ∈ T, r.Prime ∧ 3 < r ∧ r ∉ ({7,17,67,83,331,661} : Finset ℕ)) →
    (2^p+1)*(∏ r ∈ T,(r+1)) = 2^(p-3*4)*9^4*(∏ r ∈ T,r) →
    ∀ W ∈ ({(137, insert 137 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (487, insert 487 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (563, insert 563 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (607, insert 607 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (683, insert 683 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (751, insert 751 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (761, insert 761 ({5,11,19,23,31,43,47,61,127} : Finset ℕ)),
      (773, insert 773 ({5,11,19,23,31,43,47,61,127} : Finset ℕ))} : Finset (ℕ × Finset ℕ)), T.filter (· ≤ W.1) ≠ W.2

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1.H1 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R2_H2_R1_H1_R1_H2_R1_H2_R2_H3_R1_H3_R1_H4_R1_H3_R1_H1_R1
