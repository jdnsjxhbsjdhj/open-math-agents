import OMAReductions.R_Erdos950_erdos_950_parts_iii_R1_H2_R1

/-!
Split tail 1 ≤ m at m = 10.
-/

namespace OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ m : ℕ, 1 ≤ m → m ≤ 10 → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)); m * (∑ d ∈ S, (∏ e ∈ S, e) / d) ≤ Nat.log 2 (Nat.log 2 n) * (∏ d ∈ S, d)

def H2 : Prop :=
  ∀ m : ℕ, 10 < m → ∃ N₀ : ℕ, ∀ n : ℕ, N₀ ≤ n → let S : Finset ℕ := (Finset.Icc 1 n).filter (fun d => Nat.Prime (n - d)); m * (∑ d ∈ S, (∏ e ∈ S, e) / d) ≤ Nat.log 2 (Nat.log 2 n) * (∏ d ∈ S, d)

theorem main : H1 → H2 → OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1.H2 := by
  intro h1 h2 m hm
  by_cases hle : m ≤ 10
  · exact h1 m hm hle
  · exact h2 m (by omega)

end OMA.R_Erdos950_erdos_950_parts_iii_R1_H2_R1_H2_R1
