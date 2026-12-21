import OMAStatements.S_mo_120381


theorem OMA.solution : type_of% @OMA.S_mo_120381.main := by
  intro N M
  simp [Fintype.card_sum, pow_mul]

namespace NORSubset
open Finset OMA.S_mo_120381.NORSubset

theorem count (N M : ℕ) :
    Fintype.card (Diagram N M) =
      ∑ k ∈ range N, N.choose (k+1) * (M + (k+1)) ^ (2*(k+1)) := by
  unfold Diagram
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_sigma]
  have h : ∀ s : Gates N (i.val+1),
      Fintype.card (↥s.val → Fin 2 → (Fin M ⊕ ↥s.val)) =
      (M + (i.val+1)) ^ (2*(i.val+1)) := by
    intro s
    rw [Fintype.card_fun, Fintype.card_fun, Fintype.card_sum, Fintype.card_fin,
      Fintype.card_fin, Fintype.card_coe, s.property, pow_mul]
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ]
  simp [Gates]

theorem countUnordered (N M : ℕ) :
    Fintype.card (Unordered N M) =
      ∑ k ∈ range N, N.choose (k+1) * (M + (k+1) + 1).choose 2 ^ (k+1) := by
  unfold Unordered
  rw [Fintype.card_sigma, ← Fin.sum_univ_eq_sum_range]
  apply sum_congr rfl
  intro i _
  rw [Fintype.card_sigma]
  have h : ∀ s : Gates N (i.val+1),
      Fintype.card (↥s.val → Sym2 (Fin M ⊕ ↥s.val)) =
      (M + (i.val+1) + 1).choose 2 ^ (i.val+1) := by
    intro s
    rw [Fintype.card_fun, Sym2.card, Fintype.card_sum,
      Fintype.card_fin, Fintype.card_coe, s.property]
  simp_rw [h]
  rw [sum_const, nsmul_eq_mul, card_univ]
  simp [Gates]

end NORSubset
