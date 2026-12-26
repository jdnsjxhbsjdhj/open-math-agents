import OMAReductions.R_opg_adams_conjecture_R3_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_opg_adams_conjecture_R3_H2_R1_H2_R1

open Classical
open OMA.S_opg_adams_conjecture (cycles reverse)

def H1 : Prop :=
  ∀ (n : ℕ), n ≤ 300 → 11 ≤ n → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ v : Fin n, 5 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
      5 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      5 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

def H2 : Prop :=
  ∀ (n : ℕ), 300 < n → 11 ≤ n → ∀ (adj : Fin n → Fin n → Prop), (∀ i, ¬ adj i i) →
    (∀ i j, i ≠ j → (adj i j ↔ ¬ adj j i)) →
    ¬ (∀ x y z, adj x y → adj y z → adj x z) →
    (∀ v : Fin n, 5 ≤ (Finset.univ.filter (fun w => adj v w)).card ∧
      5 ≤ (Finset.univ.filter (fun u => adj u v)).card) →
    (∀ S : Finset (Fin n), S.Nonempty → S ≠ Finset.univ →
      5 ≤ {p : Fin n × Fin n | p.1 ∈ S ∧ p.2 ∉ S ∧ adj p.1 p.2}.ncard) →
    ∃ a b, adj a b ∧ (cycles (reverse adj a b)).ncard < (cycles adj).ncard

theorem main : H1 → H2 → OMA.R_opg_adams_conjecture_R3_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_opg_adams_conjecture_R3_H2_R1_H2_R1
