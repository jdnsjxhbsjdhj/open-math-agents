import OMAReductions.R_Erdos677_erdos_677_R1

-- Reduction Erdos677.erdos_677.R1.H4.R3 of step Erdos677.erdos_677.R1.H4
-- Credit: @PythonProgrammer77

/-! In two disjoint blocks at displacement `d`, a prime power of one site divides
an entry of the opposite block exactly when it divides their difference.
This gives divisibility tests against short intervals depending only on `d`,
the common length, and the site. The lower block's last entry is a divisor
of one fixed LCM, making the test finite for any given displacement and length.
The transport principle is due to Danesh and Bianchetti (2026), DOI
10.14445/22315373/IJMTT-V72I9P101. The endpoint bound is also in the team notes. -/

namespace OMA.R_Erdos677_erdos_677_R1_H4_R3

open Finset

def H1 : Prop :=
  ∀ n k d : ℕ, 0 < k → k ≤ d →
    (lcmInterval (n+d) k = lcmInterval n k ↔
      n+k ∈ (lcmInterval (d-k) k).divisors ∧ ∀ i ∈ Icc 1 k,
        n+i ∣ lcmInterval (d-i) k ∧ n+d+i ∣ lcmInterval (d+i-k-1) k)

def H2 : Prop :=
  ∀ k d : ℕ, 5 ≤ k → k ≤ d → ∀ x ∈ (lcmInterval (d-k) k).divisors, k ≤ x →
    ∃ i ∈ Icc 1 k, ¬ (x-k+i ∣ lcmInterval (d-i) k) ∨ ¬ (x-k+d+i ∣ lcmInterval (d+i-k-1) k)

theorem main : H1 → H2 → OMA.R_Erdos677_erdos_677_R1.H4 := by
  intro characterization failed m n k hk hmn eq
  let d := m-n
  have hkd : k ≤ d := by dsimp [d]; omega
  have identity : n+d=m := by dsimp [d]; omega
  obtain ⟨hd,rows⟩ := (characterization n k d (by omega) hkd).mp (by simpa only [identity] using eq)
  obtain ⟨i,hi,bad⟩ := failed k d hk hkd (n+k) hd (by omega)
  rw [Nat.add_sub_cancel] at bad
  exact bad.elim (fun no => no (rows i hi).1) (fun no => no (rows i hi).2)

end OMA.R_Erdos677_erdos_677_R1_H4_R3
