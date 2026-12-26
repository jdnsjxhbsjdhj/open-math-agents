import OMAReductions.R_Erdos660_erdos_660_R1

namespace OMA.R_Erdos660_erdos_660_R1_H2_R1

open scoped EuclideanGeometry Classical

/-- The part of a multiplicity above the cap is charged separately. -/
def H1 : Prop :=
  ∀ (S : Finset ℝ) (m : ℝ → ℕ) (c : ℕ),
    (∑ r ∈ S, m r) ≤ c * S.card + ∑ r ∈ S, (m r - c)

/-- Only radii with more than 2n ordered incidences contribute.
The geometric task is to show that their total excess is subquadratic. -/
def H2 : Prop :=
  ∀ L : ℕ, 1 ≤ L → ∃ N : ℕ, ∀ P : Finset ℝ³, N ≤ P.card →
    Erdos660.IsPolyhedronVertices P →
    L * (∑ r ∈ distanceSet P,
      ((P.offDiag.filter (fun p => dist p.1 p.2 = r)).card - 2 * P.card)) ≤
      P.card * P.card

theorem counting : H1 := by
  intro S m c
  calc
    _ ≤ ∑ r ∈ S, (c + (m r - c)) := Finset.sum_le_sum fun r _ => by omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]

theorem main : H1 → H2 → OMA.R_Erdos660_erdos_660_R1.H2 := by
  intro hcount hex K hK
  obtain ⟨N, hN⟩ := hex (2 * K) (by omega)
  refine ⟨max N (2 * K), ?_⟩
  intro n hn P hp hP
  subst n
  obtain ⟨hsize, hlarge⟩ := max_le_iff.mp hn
  let m : ℝ → ℕ := fun r => (P.offDiag.filter (fun p => dist p.1 p.2 = r)).card
  have total : P.offDiag.card = ∑ r ∈ distanceSet P, m r := by
    apply Finset.card_eq_sum_card_fiberwise (f := fun p : ℝ³ × ℝ³ => dist p.1 p.2)
    intro p h
    exact Finset.mem_image_of_mem _ h
  have hc := hcount (distanceSet P) m (2 * P.card)
  rw [← total, Finset.offDiag_card] at hc
  have he := hN P hsize hP
  change 2 * K * (∑ r ∈ distanceSet P, (m r - 2 * P.card)) ≤ _ at he
  unfold distinctDistances
  apply le_of_mul_le_mul_left _ (show 0 < 2 * P.card by omega)
  rw [Nat.sub_mul, one_mul]
  have hpos : 1 ≤ P.card := by omega
  have hs := Nat.mul_le_mul_left P.card hpos
  rw [Nat.mul_one] at hs
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add]
  have hb := Nat.mul_le_mul_left (2 * K) hc
  rw [Nat.mul_sub, Nat.sub_le_iff_le_add] at hb
  nlinarith only [hb, he, Nat.mul_le_mul_right P.card hlarge]

end OMA.R_Erdos660_erdos_660_R1_H2_R1
