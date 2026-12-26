import OMAReductions.R_mo_512119_R1

/-!
Split tail 4 ≤ M at M = 304.
-/

namespace OMA.R_mo_512119_R1_H2_R1

def H1 : Prop :=
  ∀ M : ℕ, 4 ≤ M → M ≤ 304 → M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

def H2 : Prop :=
  ∀ M : ℕ, 304 < M → M.Prime → M.primeCounting <
    (Finset.univ.filter fun b : Fin (M + 1) × (Fin M → Fin (M + 1)) ↦
      ∀ x : Fin (M + 1), 2 ≤ x.val →
        (b.1.val + ∑ i, (b.2 i).val * x.val ^ (i.val + 1)).Prime).card

theorem main : H1 → H2 → OMA.R_mo_512119_R1.H2 := by
  intro h1 h2 M hlo
  by_cases hle : M ≤ 304
  · exact h1 M hlo hle
  · exact h2 M (by omega)

end OMA.R_mo_512119_R1_H2_R1
