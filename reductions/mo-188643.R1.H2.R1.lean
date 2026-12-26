import OMAReductions.R_mo_188643_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_mo_188643_R1_H2_R1

open OMA.S_mo_188643
open Filter Set Topology
open scoped Pointwise

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → p ≠ 2 → ∃ k : ℕ,
    ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
        ∃ _ : ∀ j, Finite (P j),
        (∀ j, IsPGroup p (P j) ∧ ∀ K : Subgroup (P j),
          ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
        ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → p ≠ 2 → ∃ k : ℕ,
    ∀ (Q : Type) [Group Q] [Finite Q], IsPGroup p Q →
      ∃ (m : ℕ) (P : Fin m → Type) (_groups : ∀ j, Group (P j)),
        ∃ _ : ∀ j, Finite (P j),
        (∀ j, IsPGroup p (P j) ∧ ∀ K : Subgroup (P j),
          ∃ s : Finset K, s.card ≤ k ∧ Subgroup.closure (s : Set K) = ⊤) ∧
        ∃ (L : Subgroup (∀ j, P j)) (q : L →* Q), Function.Surjective q

theorem main : H1 → H2 → OMA.R_mo_188643_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_mo_188643_R1_H2_R1
