import OMAReductions.R_oeis_a027699_R1

namespace OMA.R_oeis_a027699_R1_H2_R1

open OMA.S_oeis_a027699

/-- Finite verification on `32 ≤ m < 64` and collapse of `max 1 (Nat.log 2 (m + 1))` for `m ≥ 64`. -/
def H1 : Prop :=
  (∀ m : ℕ, 32 ≤ m → m < 64 →
    (∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if s2 n % 2 = 1 then (1 : ℤ) else -1) ≤
    (max 1 (Nat.log 2 (m + 1)) : ℕ) * ((piOdious m : ℤ) - (piEvil m : ℤ))) ∧
  (∀ m : ℕ, 64 ≤ m → max 1 (Nat.log 2 (m + 1)) = Nat.log 2 (m + 1))

/-- Simplified prime-sampling bound for `m ≥ 64` without the `max 1` floor. -/
def H2 : Prop :=
  ∀ m : ℕ, 64 ≤ m →
    (∑ n ∈ (Finset.range (m + 1)).filter (fun n => n % 6 = 1 ∨ n % 6 = 5),
      if s2 n % 2 = 1 then (1 : ℤ) else -1) ≤
    (Nat.log 2 (m + 1) : ℤ) * ((piOdious m : ℤ) - (piEvil m : ℤ))

theorem main : H1 → H2 → OMA.R_oeis_a027699_R1.H2 := by
  intro h1 h2 m hm
  by_cases hlt : m < 64
  · exact h1.1 m hm hlt
  · have hge : 64 ≤ m := by omega
    rw [h1.2 m hge]
    exact h2 m hge

end OMA.R_oeis_a027699_R1_H2_R1
