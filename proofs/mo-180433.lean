import OMAStatements.S_mo_180433
import Mathlib

open OMA.S_mo_180433

theorem OMA.solution : type_of% @OMA.S_mo_180433.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Alternating, skew-symmetric, nondegenerate
    intro g u v
    refine ⟨?_, ?_, ?_⟩
    · unfold intForm
      exact Finset.sum_eq_zero fun i _ => by ring
    · unfold intForm
      rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    · intro h
      ext x
      cases x with
      | inl i =>
        have h0 := h (fun y => if y = Sum.inr i then 1 else 0)
        unfold intForm at h0
        rw [Finset.sum_eq_single i] at h0
        · simpa using h0
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
      | inr i =>
        have h0 := h (fun y => if y = Sum.inl i then 1 else 0)
        unfold intForm at h0
        rw [Finset.sum_eq_single i] at h0
        · simpa using h0
        · intro j _ hj; simp [hj]
        · intro hi; exact absurd (Finset.mem_univ i) hi
  · -- (2) Bilinearity
    intro g u v w
    constructor
    · unfold intForm
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.add_apply]; ring
    · unfold intForm
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by
        simp only [Pi.add_apply]; ring
  · -- (3) Triply periodic boundary α + β + γ = 0
    intro g α β γ x hsum
    have hγ : γ = -(α + β) := eq_neg_of_add_eq_zero_right hsum
    have haddL : ∀ u v w : Fin g ⊕ Fin g → ℤ, intForm (u + v) w = intForm u w + intForm v w := by
      intro u v w; unfold intForm; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    have haddR : ∀ u v w : Fin g ⊕ Fin g → ℤ, intForm u (v + w) = intForm u v + intForm u w := by
      intro u v w; unfold intForm; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    have hnegL : ∀ u v : Fin g ⊕ Fin g → ℤ, intForm (-u) v = -intForm u v := by
      intro u v; unfold intForm; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
    have hnegR : ∀ u v : Fin g ⊕ Fin g → ℤ, intForm u (-v) = -intForm u v := by
      intro u v; unfold intForm; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.neg_apply]; ring
    have halt : ∀ u : Fin g ⊕ Fin g → ℤ, intForm u u = 0 :=
      fun u => Finset.sum_eq_zero fun i _ => by ring
    have hskew : ∀ u v : Fin g ⊕ Fin g → ℤ, intForm v u = -intForm u v := by
      intro u v; unfold intForm; rw [← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨?_, ?_, ?_⟩
    · rw [hγ, hnegR, haddR, halt β, add_zero]
      exact hskew β α
    · rw [hγ, hnegR, hnegL, haddR, haddL, halt α, halt β, add_zero, zero_add]
    · rw [hsum]; unfold intForm; simp
  · -- (4) Homology invariance of intersection counts
    intro g α β γ x b hα hβ hγ
    have haddR : ∀ u v w : Fin g ⊕ Fin g → ℤ, intForm u (v + w) = intForm u v + intForm u w := by
      intro u v w; unfold intForm; rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ => by simp only [Pi.add_apply]; ring
    exact ⟨by rw [haddR, hα, add_zero], by rw [haddR, hβ, add_zero], by rw [haddR, hγ, add_zero]⟩
  · -- (5) Explicit genus-1 torus triple
    dsimp only
    refine ⟨?_, ?_, ?_, ?_⟩
    · ext x; cases x <;> simp
    · unfold intForm; simp
    · unfold intForm; simp
    · unfold intForm; simp
