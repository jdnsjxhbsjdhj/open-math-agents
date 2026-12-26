import OMAReductions.R_Erdos1083_erdos_1083_R2_H2_R1

namespace OMA.R_Erdos1083_erdos_1083_R2_H2_R1_H2_R1

open scoped EuclideanGeometry

open scoped Classical

/-- Pinned Cauchy-Schwarz with the repeated endpoints removed.
For each pin the shell sizes sum to n-1, and the sum of their squares
counts ordered collisions including n-1 repeated endpoints. -/
def H1 : Prop :=
  ∀ (X : Type) [MetricSpace X] (A : Finset X) (m : ℕ),
    1 ≤ m → distinctDistances A ≤ m → 4 * m ≤ A.card →
    A.card ^ 3 ≤ 4 * m * ∑ b ∈ A.offDiag, (A.filter fun x => dist x b.1 = dist x b.2).card

/-- The geometric problem restricted to configurations with persistent
rich bisectors. Only the distances on the full set enter the conclusion. -/
def H2 : Prop :=
  ∀ d : ℕ, 3 ≤ d → ∃ K : ℕ, 1 ≤ K ∧ ∀ P : Finset (ℝ^(d + 1)), 2 ≤ P.card →
    (¬ ∃ (Q : Finset (ℝ^d)) (f : (ℝ^d) → (ℝ^(d + 1))), Isometry f ∧
      (∀ x ∈ Q, f x ∈ P) ∧ 2 ≤ Q.card ∧ P.card ^ d ≤ Q.card ^ (d + 1)) →
    (let m := distinctDistances P
     ∀ A ⊆ P, P.card ≤ 2 * A.card →
       A.card ^ 3 ≤ 8 * m *
         ∑ b ∈ A.offDiag, if P.card ≤ 16 * m * (A.filter fun x => dist x b.1 = dist x b.2).card then (A.filter fun x => dist x b.1 = dist x b.2).card else 0) →
    P.card ^ 2 ≤ (K * distinctDistances P) ^ (d + 1)

lemma extract_rich (h : H1) {X : Type} [MetricSpace X] (P : Finset X)
    (m : ℕ) (hm : 1 ≤ m) (hd : distinctDistances P ≤ m) (hn : 8 * m ≤ P.card) :
    ∀ A ⊆ P, P.card ≤ 2 * A.card →
    A.card ^ 3 ≤ 8 * m *
      ∑ b ∈ A.offDiag, if P.card ≤ 16 * m * (A.filter fun x => dist x b.1 = dist x b.2).card then (A.filter fun x => dist x b.1 = dist x b.2).card else 0 := by
  classical
  intro A hA ha
  have hsub : distinctDistances A ≤ m := by
    apply le_trans _ hd
    apply Finset.card_le_card
    intro r hr
    obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hr
    obtain ⟨hx, hy, he⟩ := Finset.mem_offDiag.mp hb
    exact Finset.mem_image.mpr ⟨b, Finset.mem_offDiag.mpr ⟨hA hx, hA hy, he⟩, rfl⟩
  have lower := h X A m hm hsub (by omega)
  let w := fun b : X × X => if P.card ≤ 16 * m * (A.filter fun x => dist x b.1 = dist x b.2).card then (A.filter fun x => dist x b.1 = dist x b.2).card else 0
  have upper : 8 * m * (∑ b ∈ A.offDiag, (A.filter fun x => dist x b.1 = dist x b.2).card) ≤
      8 * m * (∑ b ∈ A.offDiag, w b) + A.card ^ 3 := by
    have hc : A.offDiag.card * A.card ≤ A.card ^ 3 := by
      rw [Finset.offDiag_card, pow_succ, sq]
      exact Nat.mul_le_mul_right _ (Nat.sub_le _ _)
    refine le_trans ?_ (Nat.add_le_add_left hc _)
    rw [Finset.mul_sum, Finset.mul_sum, ← smul_eq_mul A.offDiag.card A.card, ← Finset.sum_const,
      ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro b _
    dsimp [w]
    split
    · omega
    · simp only [mul_zero]
      linarith
  change A.card ^ 3 ≤ 8 * m * ∑ b ∈ A.offDiag, w b
  linarith

theorem main : H1 → H2 → OMA.R_Erdos1083_erdos_1083_R2_H2_R1.H2 := by
  intro h1 h2 d hd
  obtain ⟨K, hk, h⟩ := h2 d hd
  refine ⟨max K 8, by omega, ?_⟩
  intro P hp hs
  by_cases hn : 8 * distinctDistances P ≤ P.card
  · have hm : 1 ≤ distinctDistances P := by
      classical
      obtain ⟨x, hx, y, hy, hxy⟩ := Finset.one_lt_card.mp hp
      exact Finset.card_pos.mpr ⟨dist x y, Finset.mem_image.mpr
        ⟨(x,y), Finset.mem_offDiag.mpr ⟨hx,hy,hxy⟩, rfl⟩⟩
    exact (h P hp hs (extract_rich h1 P _ hm le_rfl hn)).trans
      (Nat.pow_le_pow_left (Nat.mul_le_mul_right _ (le_max_left _ _)) _)
  · have hb := (le_of_not_ge hn).trans (Nat.mul_le_mul_right _ (le_max_right K 8))
    exact (Nat.pow_le_pow_right (by omega : 0 < P.card) (by omega : 2 ≤ d + 1)).trans
      (Nat.pow_le_pow_left hb _)

end OMA.R_Erdos1083_erdos_1083_R2_H2_R1_H2_R1
