import OMAReductions.R_oeis_a233592_R2_H2_R1_H2_R1

/-!
Split tail 4 ≤ n at n = 304.
-/

namespace OMA.R_oeis_a233592_R2_H2_R1_H2_R1_H2_R1

open OMA.S_oeis_a233592

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → ∀ d A B C D : ℕ → ℕ,
    Monotone d → 0 < d 0 →
    (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) →
    (∀ i < n, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) →
    C n + 2*D n < A n →
    (∃ h : ℕ, d (n-1) < 2*h ∧
      h*(A n*D n+B n*C n+2*B n*D n)=A n*C n) →
    ∀ m : ℕ, 0 < m → m ≤ d 0 →
      ¬ C n*(C n+2*D n) ∣ m^2*(A n*(A n+2*B n))

set_option maxHeartbeats 1800000 in

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∀ d A B C D : ℕ → ℕ,
    Monotone d → 0 < d 0 →
    (A 0=1 ∧ B 0=0 ∧ C 0=0 ∧ D 0=1) →
    (∀ i < n, A (i+1)=(A i+B i)*d i ∧ B (i+1)=A i ∧
      C (i+1)=(C i+D i)*d i ∧ D (i+1)=C i) →
    C n + 2*D n < A n →
    (∃ h : ℕ, d (n-1) < 2*h ∧
      h*(A n*D n+B n*C n+2*B n*D n)=A n*C n) →
    ∀ m : ℕ, 0 < m → m ≤ d 0 →
      ¬ C n*(C n+2*D n) ∣ m^2*(A n*(A n+2*B n))

set_option maxHeartbeats 1800000 in

theorem main : H1 → H2 → OMA.R_oeis_a233592_R2_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a233592_R2_H2_R1_H2_R1_H2_R1
