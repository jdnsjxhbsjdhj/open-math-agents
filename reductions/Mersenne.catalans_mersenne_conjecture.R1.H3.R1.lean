import OMAReductions.R_Mersenne_catalans_mersenne_conjecture_R1

/-!
Split H3 interval 4 ≤ n at n = 304.
-/

namespace OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 4 ≤ n → n ≤ 304 → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → Nat.Prime (Mersenne.catalanMersenne n) →
    (fun x : ZMod (2 ^ Mersenne.catalanMersenne n - 1) => x ^ 2 - 2)^[Mersenne.catalanMersenne n - 2] 4 = 0

theorem main : H1 → H2 → OMA.R_Mersenne_catalans_mersenne_conjecture_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Mersenne_catalans_mersenne_conjecture_R1_H3_R1
