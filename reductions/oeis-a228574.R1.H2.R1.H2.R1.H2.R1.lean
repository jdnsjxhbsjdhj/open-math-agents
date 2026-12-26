import OMAReductions.R_oeis_a228574_R1_H2_R1_H2_R1

/-!
Split tail 13 ≤ n at n = 313.
-/

namespace OMA.R_oeis_a228574_R1_H2_R1_H2_R1_H2_R1

open Matrix

def H1 : Prop :=
  ∀ n : ℕ, 13 ≤ n → n ≤ 313 → (Matrix.of fun i j : Fin n => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 →
    ∃ c : Fin (n+1) → ℤ,
      (∀ i : Fin n, (c ᵥ* (Matrix.of fun i j : Fin (n+1) => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0)) i.castSucc = 0) ∧
      ¬ c (Fin.last n) ∣ ∑ i : Fin n, c i.castSucc *
        (if Nat.Prime (4*(i.val+n)+5) then (1:ℤ) else 0)

def H2 : Prop :=
  ∀ n : ℕ, 313 < n → (Matrix.of fun i j : Fin n => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0).det ≠ 0 →
    ∃ c : Fin (n+1) → ℤ,
      (∀ i : Fin n, (c ᵥ* (Matrix.of fun i j : Fin (n+1) => if Nat.Prime (4*(i.val+j.val)+5) then (1:ℤ) else 0)) i.castSucc = 0) ∧
      ¬ c (Fin.last n) ∣ ∑ i : Fin n, c i.castSucc *
        (if Nat.Prime (4*(i.val+n)+5) then (1:ℤ) else 0)

theorem main : H1 → H2 → OMA.R_oeis_a228574_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 313
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a228574_R1_H2_R1_H2_R1_H2_R1
