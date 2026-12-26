import OMAReductions.R_wpc_jones_unknot_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_wpc_jones_unknot_R1_H2_R1_H2_R1

open OMA.S_wpc_jones_unknot
open scoped BigOperators

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 4 ≤ n →
    ∀ w : Word n, n + 2 ≤ w.length → Even (w.length - n) →
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (n : ℤ) % 2 →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 4 ≤ n →
    ∀ w : Word n, n + 2 ≤ w.length → Even (w.length - n) →
      (∑ k : Fin w.length, if (w.get k).2 then (1 : ℤ) else -1) % 2 = (n : ℤ) % 2 →
      (∀ i : Fin n, ∃ c ∈ w, c.1 = i) →
      closesToKnot w → jones w = 1 →
      Relation.EqvGen MarkovMove ⟨n, w⟩ ⟨0, []⟩

theorem main : H1 → H2 → OMA.R_wpc_jones_unknot_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_wpc_jones_unknot_R1_H2_R1_H2_R1
