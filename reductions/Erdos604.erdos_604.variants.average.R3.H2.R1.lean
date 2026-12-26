import OMAReductions.R_Erdos604_erdos_604_variants_average_R3

/-!
Select the pins with small degree. If these form at least half the set, it suffices
to find a single good pin using only distances internal to this subset.
A rich line or circle already supplies such a pin by the two-intersection bound.
Keeping the original scale n preserves the general-position cutoff under deletion.
-/

open Filter
open scoped EuclideanGeometry Finset

namespace OMA.R_Erdos604_erdos_604_variants_average_R3_H2_R1

/-- Each nonzero radius from a point of the support occurs at most twice.
For three or more points this gives the stated factor of three. -/
def H1 : Prop :=
  ∀ B : Finset ℝ², 3 ≤ #B → (Collinear ℝ (B : Set ℝ²) ∨ ∃ o : ℝ², ∃ r : ℝ, ∀ y ∈ B, dist o y = r) →
    ∃ x ∈ B, #B ≤ 3 * distinctDistancesFrom B x

/-- A single pin in sets without rich lines, rich circles or large
general-position subsets, at any ambient scale within a factor of two. -/
def H2 : Prop :=
  ∃ c : ℝ, 0 < c ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℝ², #S ≤ n → n ≤ 2 * #S →
    (∀ B ⊆ S, EuclideanGeometry.NonTrilinear (B : Set ℝ²) →
      (#B : ℝ) ^ 2 * (n : ℝ).log.sqrt < (n : ℝ) ^ 2) →
    (∀ B ⊆ S, (Collinear ℝ (B : Set ℝ²) ∨ ∃ o : ℝ², ∃ r : ℝ, ∀ y ∈ B, dist o y = r) → (#B : ℝ) * (n : ℝ).log.sqrt < 2 * n) →
    ∃ x ∈ S, c * n ≤ (distinctDistancesFrom S x : ℝ) * (n : ℝ).log.sqrt

theorem main : H1 → H2 → OMA.R_Erdos604_erdos_604_variants_average_R3.H2 := by
  classical
  rintro hgeom ⟨c, hc, hpin⟩
  let k := min c (1 / 3 : ℝ)
  have hk : 0 < k := lt_min hc (by norm_num)
  refine ⟨k / 2, by positivity, ?_⟩
  filter_upwards [hpin, eventually_ge_atTop (3 : ℕ)] with n hp hn A ha hgp
  let L := (n : ℝ).log.sqrt
  have hn' : (3 : ℝ) ≤ n := by exact_mod_cast hn
  have hL : 0 < L := Real.sqrt_pos.2 (Real.log_pos (by linarith))
  have hLn : L < (n : ℝ) := by
    have he : L ^ 2 = (n : ℝ).log := Real.sq_sqrt (Real.log_nonneg (by linarith))
    nlinarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < n by linarith)]
  let P := fun x : ℝ² => (distinctDistancesFrom A x : ℝ) * L < k * n
  let S := A.filter P
  have hs : S ⊆ A := Finset.filter_subset _ _
  have small : ∀ B ⊆ S, ∀ x ∈ B, (distinctDistancesFrom B x : ℝ) * L < k * n := by
    intro B hb x hx
    have hm := OMA.R_Erdos604_erdos_604_variants_average_R3.distinctDistancesFrom_mono
      (Finset.Subset.trans hb hs) x
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hm) hL.le)
      (Finset.mem_filter.mp (hb hx)).2
  have hhalf : 2 * #S < n := by
    by_contra! hbig
    have sparse : ∀ B ⊆ S, (Collinear ℝ (B : Set ℝ²) ∨ ∃ o : ℝ², ∃ r : ℝ, ∀ y ∈ B, dist o y = r) → (#B : ℝ) * L < 2 * n := by
      intro B hb hsup
      by_cases h3 : 3 ≤ #B
      · obtain ⟨x, hx, hd⟩ := hgeom B h3 hsup
        have hd' : (#B : ℝ) ≤ 3 * (distinctDistancesFrom B x : ℝ) := by exact_mod_cast hd
        have hk' : k ≤ 1 / 3 := min_le_right _ _
        linarith [mul_le_mul_of_nonneg_right hd' hL.le, small B hb x hx,
          mul_le_mul_of_nonneg_right hk' (Nat.cast_nonneg n)]
      · have hb' : (#B : ℝ) ≤ 2 := by exact_mod_cast (show #B ≤ 2 by omega)
        linarith [mul_le_mul_of_nonneg_right hb' hL.le]
    obtain ⟨x, hx, hd⟩ := hp S ((Finset.card_le_card hs).trans_eq ha) hbig
      (fun B hb => hgp B (Finset.Subset.trans hb hs)) sparse
    exact (small S (Finset.Subset.refl _) x hx).not_ge
      ((mul_le_mul_of_nonneg_right (show k ≤ c from min_le_left _ _) (Nat.cast_nonneg n)).trans hd)
  let T := A \ S
  have ht : n ≤ 2 * #T := by
    dsimp [T]
    rw [Finset.card_sdiff_of_subset hs]
    omega
  have ht' : (n : ℝ) ≤ 2 * (#T : ℝ) := by exact_mod_cast ht
  apply (div_le_iff₀ hL).2
  push_cast
  calc
    k / 2 * (n : ℝ) ^ 2 ≤ (#T : ℝ) * (k * n) := by
      nlinarith only [mul_le_mul_of_nonneg_right ht' (show 0 ≤ k * n by positivity)]
    _ = ∑ _x ∈ T, k * (n : ℝ) := by simp
    _ ≤ ∑ x ∈ T, (distinctDistancesFrom A x : ℝ) * L := by
      apply Finset.sum_le_sum
      intro x hx
      obtain ⟨hxa, hxs⟩ := Finset.mem_sdiff.mp hx
      exact le_of_not_gt fun h => hxs (Finset.mem_filter.mpr ⟨hxa, h⟩)
    _ ≤ ∑ x ∈ A, (distinctDistancesFrom A x : ℝ) * L :=
      Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset (by intros; positivity)
    _ = _ := by rw [Finset.sum_mul]

end OMA.R_Erdos604_erdos_604_variants_average_R3_H2_R1
