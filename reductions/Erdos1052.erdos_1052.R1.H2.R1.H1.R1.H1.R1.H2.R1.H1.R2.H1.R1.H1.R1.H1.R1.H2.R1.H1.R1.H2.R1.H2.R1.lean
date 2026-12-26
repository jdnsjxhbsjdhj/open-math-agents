import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1

/-!
Split H2 at H = 300.
-/

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ H L : ℕ, H ≤ 300 → 3 ≤ H → ∃ J : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000 ^ 6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3 * S = 2 ^ a + 1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬ t * t ∣ S ∧ 2 * a ∣ t - 1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s * t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r + 1) / 4) → q.Prime → q ∣ (r + 1) / 4 →
    ¬ q ∣ S → q ∣ n → q + 1 ∣ 2 * n → q % 3 = 1 →
    ∀ m : ℕ, ∀ p h : ℕ → ℕ,
      p 0 ≤ L → 1 ≤ ((Finset.range m).filter (fun i => 3 ≤ h i)).card →
      Relation.ReflTransGen (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q (p m) →
      (∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 ∧ p (i + 1) % 3 = 1 ∧
        0 < h i ∧ h i ≤ H ∧ Odd (h i) ∧ p (i + 1) + 1 = 2 ^ (h i) * p i) →
      (∀ i ≤ m, p i ∣ n ∧ p i + 1 ∣ 2 * n) →
      (∑ i ∈ Finset.range m, h i) ≤ a + 1 →
      ((Finset.range m).filter (fun i => 3 ≤ h i)).card ≤ J

def H2 : Prop :=
  ∀ H L : ℕ, 300 < H → 3 ≤ H → ∃ J : ℕ, ∀ n a S r q : ℕ,
    a = padicValNat 2 n → a.Prime → 1000 ^ 6 < a →
    Erdos1052.IsUnitaryPerfect n →
    (∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 11 → 5 ∣ n → 3 * S = 2 ^ a + 1 →
    (∀ t : ℕ, t.Prime → t ∣ S → t % 3 = 1) →
    (∀ t : ℕ, t.Prime → t ∣ S → t ∣ n ∧ ¬ t * t ∣ S ∧ 2 * a ∣ t - 1) →
    (∃ s t : ℕ, s.Prime ∧ t.Prime ∧ s ≠ t ∧ s * t ∣ S) →
    r.Prime → r ∣ S → r % 24 = 19 →
    Squarefree ((r + 1) / 4) → q.Prime → q ∣ (r + 1) / 4 →
    ¬ q ∣ S → q ∣ n → q + 1 ∣ 2 * n → q % 3 = 1 →
    ∀ m : ℕ, ∀ p h : ℕ → ℕ,
      p 0 ≤ L → 1 ≤ ((Finset.range m).filter (fun i => 3 ≤ h i)).card →
      Relation.ReflTransGen (fun u v : ℕ => v ∈ (u + 1).primeFactors.filter (3 < ·)) q (p m) →
      (∀ i < m, (p i).Prime ∧ (p (i + 1)).Prime ∧ p i % 3 = 1 ∧ p (i + 1) % 3 = 1 ∧
        0 < h i ∧ h i ≤ H ∧ Odd (h i) ∧ p (i + 1) + 1 = 2 ^ (h i) * p i) →
      (∀ i ≤ m, p i ∣ n ∧ p i + 1 ∣ 2 * n) →
      (∑ i ∈ Finset.range m, h i) ≤ a + 1 →
      ((Finset.range m).filter (fun i => 3 ≤ h i)).card ≤ J

theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 H L
  by_cases hle : H ≤ 300
  · exact h1 H L hle
  · exact h2 H L (by omega)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R2_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
