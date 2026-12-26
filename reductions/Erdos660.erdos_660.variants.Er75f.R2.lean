import FormalConjectures.ErdosProblems.«660»

/-!
# Distinct distances in coordinatewise chains

Credit: @bigdegenenergy.

The chain case includes arbitrarily large full-dimensional vertex sets: take distinct
nonnegative parameters on the moment curve `(t, t², t³)`. The functional `y - 2t x`
is uniquely minimized at the point of parameter `t`, and any four distinct parameters
give affinely independent points by the Vandermonde determinant.
-/

open scoped EuclideanGeometry BigOperators
open Erdos660

namespace OMA.R_Erdos660_erdos_660_variants_Er75f_R2

/-- The stronger distance bound for coordinatewise chains of vertices. -/
def H1 : Prop :=
  ∀ P : Finset ℝ³, IsPolyhedronVertices P →
    (∀ x ∈ P, ∀ y ∈ P, (∀ i : Fin 3, x i ≤ y i) ∨ (∀ i : Fin 3, y i ≤ x i)) →
    P.card - 1 ≤ distinctDistances P

/-- The linear bound for the complementary class of vertex sets. -/
def H2 : Prop :=
  ∃ c > (0 : ℝ), ∀ᶠ n in Filter.atTop, ∀ P : Finset ℝ³,
    P.card = n → IsPolyhedronVertices P →
    ¬ (∀ x ∈ P, ∀ y ∈ P, (∀ i : Fin 3, x i ≤ y i) ∨ (∀ i : Fin 3, y i ≤ x i)) →
    c * n ≤ (distinctDistances P : ℝ)

section CoordinateLemmas

private lemma coordinate_strict {x y : ℝ³} (h : ∀ i : Fin 3, x i ≤ y i)
    (hne : x ≠ y) : ∃ i : Fin 3, x i < y i := by
  classical
  by_contra! hn
  apply hne
  ext i
  exact le_antisymm (h i) (hn i)

private lemma dist_strict {a x y : ℝ³} (ha : ∀ i : Fin 3, a i ≤ x i)
    (hxy : ∀ i : Fin 3, x i ≤ y i) (hne : x ≠ y) : dist x a < dist y a := by
  have hx (i : Fin 3) : 0 ≤ x i - a i := sub_nonneg.mpr (ha i)
  have hy (i : Fin 3) : 0 ≤ y i - a i := sub_nonneg.mpr ((ha i).trans (hxy i))
  rw [EuclideanSpace.dist_eq, EuclideanSpace.dist_eq]
  apply Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦ sq_nonneg _)
  have hx' (i : Fin 3) : |x i - a i| = x i - a i := abs_of_nonneg (hx i)
  have hy' (i : Fin 3) : |y i - a i| = y i - a i := abs_of_nonneg (hy i)
  simp only [Real.dist_eq, hx', hy']
  apply Finset.sum_lt_sum
  · intro i _
    exact pow_le_pow_left₀ (hx i) (sub_le_sub_right (hxy i) _) _
  · obtain ⟨i, hi⟩ := coordinate_strict hxy hne
    exact ⟨i, Finset.mem_univ _, (sq_lt_sq₀ (hx i) (hy i)).mpr (sub_lt_sub_right hi _)⟩

end CoordinateLemmas

/-- Distances from a least element distinguish all the other points of a chain.
Neither convex independence nor affine spanning is needed for this argument. -/
theorem chain_bound : H1 := by
  classical
  intro P _ hchain
  by_cases hP : P.Nonempty
  · obtain ⟨a, ha, hmin⟩ := P.exists_min_image (fun x : ℝ³ ↦ ∑ i : Fin 3, x i) hP
    have hleast : ∀ x ∈ P, ∀ i : Fin 3, a i ≤ x i := by
      intro x hx
      rcases hchain a ha x hx with hax | hxa
      · exact hax
      · by_cases he : x = a
        · subst x
          exact fun _ ↦ le_rfl
        · obtain ⟨i, hi⟩ := coordinate_strict hxa he
          have hlt : (∑ j : Fin 3, x j) < ∑ j : Fin 3, a j :=
            Finset.sum_lt_sum (fun j _ ↦ hxa j) ⟨i, Finset.mem_univ _, hi⟩
          exact ((not_lt_of_ge (hmin x hx)) hlt).elim
    have hinj : Set.InjOn (fun x : ℝ³ ↦ dist x a) (↑(P.erase a) : Set ℝ³) := by
      intro x hx y hy heq
      have hxP := Finset.mem_of_mem_erase (Finset.mem_coe.mp hx)
      have hyP := Finset.mem_of_mem_erase (Finset.mem_coe.mp hy)
      by_contra hne
      rcases hchain x hxP y hyP with hxy | hyx
      · exact (dist_strict (hleast x hxP) hxy hne).ne heq
      · exact (dist_strict (hleast y hyP) hyx (Ne.symm hne)).ne heq.symm
    have hsub : (P.erase a).image (fun x ↦ dist x a) ⊆ distanceSet P := by
      intro d hd
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hd
      obtain ⟨hne, hxP⟩ := Finset.mem_erase.mp hx
      exact Finset.mem_image.mpr ⟨(x, a), Finset.mem_offDiag.mpr ⟨hxP, ha, hne⟩, rfl⟩
    simpa only [distinctDistances, Finset.card_image_of_injOn hinj, Finset.card_erase_of_mem ha]
      using Finset.card_le_card hsub
  · simp [Finset.not_nonempty_iff_eq_empty.mp hP]

theorem main : H1 → H2 → type_of% @Erdos660.erdos_660.variants.Er75f := by
  intro h1 h2
  obtain ⟨c, hc, hlarge⟩ := h2
  refine ⟨min c (1 / 2), lt_min hc (by norm_num), ?_⟩
  filter_upwards [hlarge, Filter.eventually_ge_atTop (2 : ℕ)] with n hn hn2
  intro P hcard hpoly
  by_cases hchain : ∀ x ∈ P, ∀ y ∈ P,
      (∀ i : Fin 3, x i ≤ y i) ∨ (∀ i : Fin 3, y i ≤ x i)
  · have hd := h1 P hpoly hchain
    rw [hcard] at hd
    have hdR : ((n - 1 : ℕ) : ℝ) ≤ (distinctDistances P : ℝ) := by exact_mod_cast hd
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one] at hdR
    have hnR : (2 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn2
    calc
      min c (1 / 2) * (n : ℝ) ≤ (1 / 2 : ℝ) * n :=
        mul_le_mul_of_nonneg_right (min_le_right _ _) (by positivity)
      _ ≤ (distinctDistances P : ℝ) := by linarith
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) (Nat.cast_nonneg n)).trans
      (hn P hcard hpoly hchain)

end OMA.R_Erdos660_erdos_660_variants_Er75f_R2
