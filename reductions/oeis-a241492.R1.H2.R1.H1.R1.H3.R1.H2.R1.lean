import OMAReductions.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → 23256 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^((p-1)/q) = 1) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → 23256 < p → p.Prime → q.Prime → 2 < q → q^2 ∣ p-1 →
    (∀ r : ℕ, r.Prime → r ∣ p-1 → r=2 ∨ r=q) →
    (∀ x : ℕ, 0 < x → (∀ r : ℕ, r.Prime → r ∣ x → r ≤ 19) → (x : ZMod p)^((p-1)/q) = 1) →
    ∃ k : ℕ, 0<k ∧ k*(k+1)<p ∧ ((k*(k+1):ℕ):ZMod p)^((p-1)/2) ≠ 1 ∧
        ((k*(k+1):ℕ):ZMod p)^((p-1)/q) ≠ 1

theorem main : H1 → H2 → OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_oeis_a241492_R1_H2_R1_H1_R1_H3_R1_H2_R1
