import OMAReductions.R_oeis_a224241_R1_H2_R1
import Mathlib

namespace OMA.R_oeis_a224241_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ B : ℕ, 2 < B → B < 130456 → ∃ k : ℕ, B < k ∧ (k % 8 = 0 ∨ k % 32 = 3 ∨ k % 32 = 27) ∧
    let M := 2 ^ ((Nat.log 2 ((k + 2) ^ 2)) + 1)
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 1) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M ∧
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 2) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M

def H2 : Prop :=
  ∀ B : ℕ, 130456 ≤ B → ∃ k : ℕ, B < k ∧ (k % 8 = 0 ∨ k % 32 = 3 ∨ k % 32 = 27) ∧
    let M := 2 ^ ((Nat.log 2 ((k + 2) ^ 2)) + 1)
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 1) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M ∧
    (sInf {y : ℕ | (k ^ 2 ^^^ (k + 2) ^ 2) ≡ y ^ 2 [MOD M]}) ^ 2 < M

theorem H1_holds : H1 := by
  intro B hlo hhi
  refine ⟨130456, hhi, Or.inl (by norm_num), ?_⟩
  dsimp only
  have hlog : Nat.log 2 ((130456 + 2) ^ 2) = 33 := by
    have h1 : 33 ≤ Nat.log 2 ((130456 + 2) ^ 2) := Nat.le_log_of_pow_le (by norm_num) (by norm_num)
    have h2 : Nat.log 2 ((130456 + 2) ^ 2) < 34 := Nat.log_lt_of_lt_pow (by norm_num) (by norm_num)
    omega
  rw [hlog]
  have hM : (2 : ℕ) ^ (33 + 1) = 17179869184 := by norm_num
  rw [hM]
  constructor
  · have hle : sInf {y : ℕ | (130456 ^ 2 ^^^ (130456 + 1) ^ 2) ≡ y ^ 2 [MOD 17179869184]} ≤ 889 :=
      Nat.sInf_le (by decide : (130456 ^ 2 ^^^ (130456 + 1) ^ 2) ≡ 889 ^ 2 [MOD 17179869184])
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) (by norm_num)
  · have hle : sInf {y : ℕ | (130456 ^ 2 ^^^ (130456 + 2) ^ 2) ≡ y ^ 2 [MOD 17179869184]} ≤ 726 :=
      Nat.sInf_le (by decide : (130456 ^ 2 ^^^ (130456 + 2) ^ 2) ≡ 726 ^ 2 [MOD 17179869184])
    exact lt_of_le_of_lt (Nat.pow_le_pow_left hle 2) (by norm_num)

theorem main : H1 → H2 → OMA.R_oeis_a224241_R1_H2_R1.H2 := by
  intro h1 h2 B hB
  by_cases hlt : B < 130456
  · exact h1 B hB hlt
  · exact h2 B (by omega)

end OMA.R_oeis_a224241_R1_H2_R1_H2_R1
