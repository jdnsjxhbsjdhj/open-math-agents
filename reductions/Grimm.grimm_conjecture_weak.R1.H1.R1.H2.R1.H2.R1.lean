import OMAReductions.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 21 ≤ k → k < 2 ^ 38 → k < n →
    ∀ (j : Fin k) (q : ℕ), 2 ≤ q → (n + j.val) * q = (Finset.Ico 1 k).lcm id →
      k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
      (∀ i : Fin k, (n + i).Composite) →
      (Finset.univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k + 1))).card ≤
        Nat.primeCounting k

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 21 ≤ k → k < 2 ^ 38 → k < n →
    ∀ (j : Fin k) (q : ℕ), 2 ≤ q → (n + j.val) * q = (Finset.Ico 1 k).lcm id →
      k ^ 2 ≤ (Nat.log 2 n) ^ 5 →
      (∀ i : Fin k, (n + i).Composite) →
      (Finset.univ.filter (fun i : Fin k => (n + i) ∈ Nat.smoothNumbers (k + 1))).card ≤
        Nat.primeCounting k

theorem main : H1 → H2 → OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_Grimm_grimm_conjecture_weak_R1_H1_R1_H2_R1_H2_R1
