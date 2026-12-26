import OMAReductions.R_oeis_a297475_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a297475_R1_H2_R1

open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475
open OMA.S_oeis_a297475

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ 5∣k) → 5∣sInf (S k) → (S k).ncard≠2 → (S k).ncard%4=1

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → InSeq k → 3*k < 2*sInf (S k) → 4∣k →
    (3∣k ∨ 5∣k) → 5∣sInf (S k) → (S k).ncard≠2 → (S k).ncard%4=1

theorem main : H1 → H2 → OMA.R_oeis_a297475_R1.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_oeis_a297475_R1_H2_R1
