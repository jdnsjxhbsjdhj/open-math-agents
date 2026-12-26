import OMAReductions.R_Erdos1083_erdos_1083_R2

open scoped EuclideanGeometry
open Finset

namespace OMA.R_Erdos1083_erdos_1083_R2_H2_R2

/-- The second moment bound for a finite set of labelled objects. -/
def H1 : Prop :=
  ∀ (X : Type) (E : Finset X) (f : X → ℝ) (S : Finset ℝ),
    (∀ e ∈ E, f e ∈ S) →
    E.card ^ 2 ≤ S.card * ∑ r ∈ S, (E.filter fun e => f e = r).card ^ 2

theorem moment_bound : H1 := by
  intro X E f S hf
  have he : (E.filter fun e => f e ∈ S) = E := filter_true_of_mem hf
  calc
    _ = (∑ r ∈ S, (E.filter fun e => f e = r).card) ^ 2 := by
      rw [sum_card_fiberwise_eq_card_filter, he]
    _ ≤ _ := by
      simpa using sum_mul_sq_le_sq_mul_sq (R := ℕ) S 1
        (fun r => (E.filter fun e => f e = r).card)

/-- Find a positive density family of ordered edges with controlled
equal-length quadruple count. The selection allows discarding exceptional
radii that would dominate the second moment of the complete graph. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ a C : ℝ, 0 < a ∧ 0 < C ∧
    ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →
    (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧
      (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧
      (P.card : ℝ) ^ ((d : ℝ) / ((d + 1 : ℕ) : ℝ)) ≤ (Q.card : ℝ)) →
    ∃ E ⊆ P.offDiag, a * (P.card : ℝ) ^ 2 ≤ E.card ∧
      (∑ r ∈ distanceSet P, ((E.filter fun e => dist e.1 e.2 = r).card : ℝ) ^ 2) ≤
        C * (P.card : ℝ) ^ (4 - (2 : ℝ) / ((d + 1 : ℕ) : ℝ))

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R2.H2 := by
  intro hm hg d hd
  obtain ⟨a, C, ha, hC, h⟩ := hg d hd
  refine ⟨a ^ 2 / C, by positivity, ?_⟩
  intro P hp hs
  obtain ⟨E, hE, he, hb⟩ := h P hp hs
  have hn : 0 < (P.card : ℝ) := by exact_mod_cast (show 0 < P.card by omega)
  let t : ℝ := 2 / ((d + 1 : ℕ) : ℝ)
  have hm' := hm _ E (fun e => dist e.1 e.2) (distanceSet P)
    (fun e hmem => mem_image.mpr ⟨e, hE hmem, rfl⟩)
  have hmR : (E.card : ℝ) ^ 2 ≤ (distinctDistances P : ℝ) *
      ∑ r ∈ distanceSet P, ((E.filter fun e => dist e.1 e.2 = r).card : ℝ) ^ 2 := by
    unfold distinctDistances
    exact_mod_cast hm'
  apply le_of_mul_le_mul_right _ (show 0 < C * (P.card : ℝ) ^ (4 - t) by positivity)
  calc
    _ = (a * (P.card : ℝ) ^ 2) ^ 2 := by
      change a ^ 2 / C * (P.card : ℝ) ^ t * (C * (P.card : ℝ) ^ (4 - t)) = _
      rw [Real.rpow_sub hn, show (4 : ℝ) = ↑(4 : ℕ) by norm_num, Real.rpow_natCast]
      have ht := Real.rpow_pos_of_pos hn t
      field_simp
      <;> ring
    _ ≤ (E.card : ℝ) ^ 2 := by gcongr
    _ ≤ _ := hmR.trans (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg _))

end OMA.R_Erdos1083_erdos_1083_R2_H2_R2
