import OMAReductions.R_opg_adams_conjecture_R3_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R1

open Classical
open OMA.S_opg_adams_conjecture (cycles reverse)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 9 ≤ n → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ v : Fin n, 4 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
      4 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard = 4) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 9 ≤ n → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ v : Fin n, 4 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
      4 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      4 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    (∃ S : Finset (Fin n), S.Nonempty ∧ S ≠ Finset.univ ∧
      {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard = 4) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_opg_adams_conjecture_R3_H2_R1_H1_R1
