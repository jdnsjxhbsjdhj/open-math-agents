import OMAReductions.R_oeis_a103469_R1_H2_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a103469_R1_H2_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∀ hn : 3 < n,
    ∀ c : (OMA.S_oeis_a103469.graph n).ConnectedComponent,
      c ≠ (OMA.S_oeis_a103469.graph n).connectedComponentMk ⟨0, by omega⟩ →
        ∃ v : Fin n,
          (OMA.S_oeis_a103469.graph n).connectedComponentMk v = c ∧
          n < OMA.S_oeis_a103469.step (v.val + 1)

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∀ hn : 3 < n,
    ∀ c : (OMA.S_oeis_a103469.graph n).ConnectedComponent,
      c ≠ (OMA.S_oeis_a103469.graph n).connectedComponentMk ⟨0, by omega⟩ →
        ∃ v : Fin n,
          (OMA.S_oeis_a103469.graph n).connectedComponentMk v = c ∧
          n < OMA.S_oeis_a103469.step (v.val + 1)

theorem main : H1 → H2 → OMA.R_oeis_a103469_R1_H2_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a103469_R1_H2_R2_H2_R1
