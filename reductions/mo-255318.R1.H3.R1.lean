import OMAReductions.R_mo_255318_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_mo_255318_R1_H3_R1

open Computability
open OMA.S_mo_255318 (Word relations wordValue)

def H1 : Prop :=
  ∀ n r : ℕ, n ≤ 300 → 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

def H2 : Prop :=
  ∀ n r : ℕ, 300 < n → 3 ≤ n → 2 ≤ r →
    ∃ test : Word n → Bool,
      Nonempty (Turing.TM2ComputableInPolyTime id encodeBool test) ∧
      ∀ w, test w = true ↔ wordValue r w = 1

theorem main : H1 → H2 → OMA.R_mo_255318_R1.H3 := by
  intro h1 h2 n r
  by_cases hle : n ≤ 300
  · exact h1 n r hle
  · exact h2 n r (by omega)

end OMA.R_mo_255318_R1_H3_R1
