import OMAReductions.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Function OMA.S_opg_strange_series

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ((n % 1024 = 47 ∧ (0x41416111002171114141611120317111410120112031711100416111201141 : ℕ).testBit ((n % 262144) / 1024) = true) ∨
      (n % 1024 = 207 ∧ (0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c : ℕ).testBit ((n % 262144) / 1024) = true)) →
    (∀ m : ℕ,
      let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
      ¬ (T^[m] (n % 2 ^ m) < n % 2 ^ m ∧
        3 ^ ((Finset.range m).filter (fun i => T^[i] (n % 2 ^ m) % 2 = 1)).card ≤ 2 ^ m)) →
    ∃ k : ℕ, f^[k] n < n

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ((n % 1024 = 47 ∧ (0x41416111002171114141611120317111410120112031711100416111201141 : ℕ).testBit ((n % 262144) / 1024) = true) ∨
      (n % 1024 = 207 ∧ (0x4450505844480c5c4450404804480c5c4440105844480450401050584440085c : ℕ).testBit ((n % 262144) / 1024) = true)) →
    (∀ m : ℕ,
      let T : ℕ → ℕ := fun v => if v % 2 = 0 then v / 2 else (3 * v + 1) / 2
      ¬ (T^[m] (n % 2 ^ m) < n % 2 ^ m ∧
        3 ^ ((Finset.range m).filter (fun i => T^[i] (n % 2 ^ m) % 2 = 1)).card ≤ 2 ^ m)) →
    ∃ k : ℕ, f^[k] n < n

theorem main : H1 → H2 → OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_opg_strange_series_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
