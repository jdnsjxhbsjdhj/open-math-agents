import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1

open Filter
open scoped EuclideanGeometry Finset
namespace OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1

open Classical in
/-- A circle cuts a line in at most two points. -/
def H1 : Prop := ∀ T : Finset ℝ², Collinear ℝ (T : Set ℝ²) →
  ∀ (x : ℝ²) (r : ℝ), (T.filter (fun y => dist y x = r)).card ≤ 2

open Classical in
/-- The remaining estimate only concerns sets with fewer than
n / sqrt(1 + floor(log₂ n)) points on every line. -/
def H2 : Prop := ∃ A : ℕ, 0 < A ∧ ∀ᶠ n : ℕ in atTop, ∀ B : Finset ℝ², B.card = n →
  (∀ b ∈ B, ∀ i : Fin 2, IsIntegral ℤ (b i)) →
  (∀ x ∈ B, 2 * ((B.erase x).filter (fun y =>
    2 * ((B.erase x).filter (fun z => dist z x = dist y x)).card ^ 2 ≤ Nat.log 2 n)).card ≤ n) →
  (∀ T ⊆ B, Collinear ℝ (T : Set ℝ²) → (Nat.log 2 n + 1) * T.card ^ 2 < n ^ 2) →
  n ^ 4 ≤ A * (Nat.log 2 n + 1) * (∑ x ∈ B, ((B.erase x).image (fun y => dist y x)).card)^2

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1.H2 := by
  classical
  rintro hline ⟨A, hA, h⟩
  refine ⟨A + 16, by omega, ?_⟩
  filter_upwards [h, eventually_ge_atTop 2] with n hn hn2
  intro B hc hi hm
  let D := fun x : ℝ² => (B.erase x).image (fun y => dist y x)
  by_cases hs : ∀ T ⊆ B, Collinear ℝ (T : Set ℝ²) →
      (Nat.log 2 n + 1) * T.card ^ 2 < n ^ 2
  · exact (hn B hc hi hm hs).trans (by gcongr <;> omega)
  push Not at hs
  obtain ⟨T, ht, hl, hr⟩ := hs
  have hp : ∀ x ∈ B, T.card ≤ 4 * (D x).card := by
    intro x hx
    have hmap : ∀ y ∈ T.erase x, dist y x ∈ D x := by
      intro y hy
      exact Finset.mem_image_of_mem (fun z => dist z x)
        (Finset.erase_subset_erase x ht hy)
    have hb : (T.erase x).card ≤ (D x).card * 2 := by
      calc
        _ = ∑ d ∈ D x, ∑ _y ∈ (T.erase x).filter (fun z => dist z x = d), (1 : ℕ) := by
          simpa using (Finset.sum_fiberwise_of_maps_to' hmap (fun _ => (1 : ℕ))).symm
        _ ≤ ∑ _d ∈ D x, 2 := by
          apply Finset.sum_le_sum
          intro d _
          simp only [Finset.sum_const, smul_eq_mul, mul_one]
          exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.erase_subset x T))).trans
            (hline T hl x d)
        _ = _ := by simp
    have hd : 0 < (D x).card := by
      apply Finset.card_pos.mpr
      apply Finset.Nonempty.image
      rw [← Finset.card_pos, Finset.card_erase_of_mem hx, hc]
      omega
    have he : T.card - 1 ≤ (T.erase x).card := Finset.pred_card_le_card_erase
    omega
  have hall : n * T.card ≤ 4 * ∑ x ∈ B, (D x).card := by
    simpa only [Finset.sum_const, smul_eq_mul, hc, ← Finset.mul_sum] using
      (Finset.sum_le_sum hp)
  calc
    n ^ 4 = n ^ 2 * n ^ 2 := by ring
    _ ≤ n ^ 2 * ((Nat.log 2 n + 1) * T.card ^ 2) := Nat.mul_le_mul_left _ hr
    _ = (Nat.log 2 n + 1) * (n * T.card) ^ 2 := by ring
    _ ≤ (Nat.log 2 n + 1) * (4 * ∑ x ∈ B, (D x).card) ^ 2 := by gcongr
    _ = 16 * (Nat.log 2 n + 1) * (∑ x ∈ B, (D x).card) ^ 2 := by ring
    _ ≤ (A + 16) * (Nat.log 2 n + 1) * (∑ x ∈ B, (D x).card) ^ 2 := by gcongr <;> omega

end OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1
