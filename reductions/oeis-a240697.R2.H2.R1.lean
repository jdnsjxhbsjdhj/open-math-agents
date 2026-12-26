import OMAReductions.R_oeis_a240697_R2

/-!
Split tail 1000 < n at n = 2000.
-/

namespace OMA.R_oeis_a240697_R2_H2_R1

open OMA.S_oeis_a240697

def H1 : Prop :=
  ∀ n : ℕ, 1000 < n → n ≤ 2000 → ¬ 3 ∣ n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

/-- Every achievable gap is even: `p2 - p1 = p4 - p3` and `p3, p4 ≥ 3` are both odd. -/

def H2 : Prop :=
  ∀ n : ℕ, 2000 < n → ¬ 3 ∣ n → n ∉ listed → a n = 2 ∨ a n = 4 ∨ a n = 6

/-- Every achievable gap is even: `p2 - p1 = p4 - p3` and `p3, p4 ≥ 3` are both odd. -/

theorem main : H1 → H2 → OMA.R_oeis_a240697_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a240697_R2_H2_R1
