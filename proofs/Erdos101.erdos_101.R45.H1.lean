import OMAReductions.R_Erdos101_erdos_101_R45
import Mathlib

/-!
# Erdos101.erdos_101.R45.H1: secant power of a point and the radical center

The first conjunct is a polynomial identity. For the second, equal power with respect to two
circles with distinct centres is one linear equation, so each line of `B` through two distinct
points of a radical axis is exactly that axis. Two of the axes have independent normals (the
centres are not collinear), so they meet in exactly one point, which also lies on the third axis
because the three linear equations sum to zero.
-/

namespace OMA.R45H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma mkpt (x y : ℝ) : ∃ R : EuclideanSpace ℝ (Fin 2), R 0 = x ∧ R 1 = y :=
  ⟨!₂[x, y], by simp, by simp⟩

lemma axis {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {U V : EuclideanSpace ℝ (Fin 2)} (hUV : U ≠ V) (hU : U ∈ L) (hV : V ∈ L) {n0 n1 c : ℝ}
    (hn : n0 ≠ 0 ∨ n1 ≠ 0) (eU : n0 * U 0 + n1 * U 1 = c) (eV : n0 * V 0 + n1 * V 1 = c)
    (X : EuclideanSpace ℝ (Fin 2)) : X ∈ L ↔ n0 * X 0 + n1 * X 1 = c := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [← affineSpan_pair_eq_of_mem_of_mem_of_ne hU hV hUV, mem_affineSpan_pair_iff_exists_lineMap_eq]
  constructor
  · rintro ⟨t, rfl⟩
    rw [lm, lm]
    linear_combination (1 - t) * eU + t * eV
  · intro eX
    have cross : (X 0 - U 0) * (V 1 - U 1) - (X 1 - U 1) * (V 0 - U 0) = 0 := by
      rcases hn with hn | hn
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (V 1 - U 1) * (eX - eU) - (X 1 - U 1) * (eV - eU)
      · refine (mul_eq_zero.mp ?_).resolve_left hn
        linear_combination (X 0 - U 0) * (eV - eU) - (V 0 - U 0) * (eX - eU)
    have hw : (V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2 ≠ 0 := by
      intro h
      apply hUV
      have h0 : (V 0 - U 0) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h1 : (V 1 - U 1) ^ 2 = 0 := by linarith [sq_nonneg (V 0 - U 0), sq_nonneg (V 1 - U 1)]
      have h0' := (pow_eq_zero_iff two_ne_zero).mp h0
      have h1' := (pow_eq_zero_iff two_ne_zero).mp h1
      exact pt_eq (by linarith) (by linarith)
    have hinv := mul_inv_cancel₀ hw
    refine ⟨((X 0 - U 0) * (V 0 - U 0) + (X 1 - U 1) * (V 1 - U 1)) *
      ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹, pt_eq ?_ ?_⟩
    · rw [lm]
      linear_combination (X 0 - U 0) * hinv - ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 1 - U 1) * cross
    · rw [lm]
      linear_combination (X 1 - U 1) * hinv + ((V 0 - U 0) ^ 2 + (V 1 - U 1) ^ 2)⁻¹ *
        (V 0 - U 0) * cross

lemma rad (O O' X : EuclideanSpace ℝ (Fin 2)) (ρ ρ' : ℝ)
    (h : (X 0 - O 0) ^ 2 + (X 1 - O 1) ^ 2 - ρ = (X 0 - O' 0) ^ 2 + (X 1 - O' 1) ^ 2 - ρ') :
    (2 * (O' 0 - O 0)) * X 0 + (2 * (O' 1 - O 1)) * X 1 =
      (O' 0 ^ 2 + O' 1 ^ 2) - (O 0 ^ 2 + O 1 ^ 2) + ρ - ρ' := by
  linear_combination h

lemma nz {O O' : EuclideanSpace ℝ (Fin 2)} (h : O ≠ O') :
    2 * (O' 0 - O 0) ≠ 0 ∨ 2 * (O' 1 - O 1) ≠ 0 := by
  by_contra hc
  push_neg at hc
  exact h (pt_eq (by linarith [hc.1]) (by linarith [hc.2]))

lemma solve2 (a0 a1 b0 b1 c d : ℝ) (h : a0 * b1 - a1 * b0 ≠ 0) :
    ∃ x y : ℝ, a0 * x + a1 * y = c ∧ b0 * x + b1 * y = d :=
  ⟨(c * b1 - a1 * d) * (a0 * b1 - a1 * b0)⁻¹, (a0 * d - c * b0) * (a0 * b1 - a1 * b0)⁻¹,
    by linear_combination c * mul_inv_cancel₀ h, by linear_combination d * mul_inv_cancel₀ h⟩

lemma uniq2 {a0 a1 b0 b1 c d x y x' y' : ℝ} (h : a0 * b1 - a1 * b0 ≠ 0)
    (e1 : a0 * x + a1 * y = c) (e2 : b0 * x + b1 * y = d)
    (e1' : a0 * x' + a1 * y' = c) (e2' : b0 * x' + b1 * y' = d) : x' = x ∧ y' = y := by
  have k1 : (x' - x) * (a0 * b1 - a1 * b0) = 0 := by
    linear_combination b1 * (e1' - e1) - a1 * (e2' - e2)
  have k2 : (y' - y) * (a0 * b1 - a1 * b0) = 0 := by
    linear_combination a0 * (e2' - e2) - b0 * (e1' - e1)
  have := (mul_eq_zero.mp k1).resolve_right h
  have := (mul_eq_zero.mp k2).resolve_right h
  constructor <;> linarith

end OMA.R45H1Proof

open OMA.R45H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R45.H1 := by
  intro S B hB
  constructor
  · intro O P Q ρ t hP hQ
    rw [lm, lm]
    linear_combination (1 - t) * hP + t * hQ
  · intro A C D a b c h L i M j N k U V W X Y Z
      p u v e f q w x g l r y z m n
    have d : A ≠ C := by rintro rfl; apply h; ring
    have d' : C ≠ D := by rintro rfl; apply h; ring
    have d'' : D ≠ A := by rintro rfl; apply h; ring
    have F := axis (hB _ i) p u v (nz d) (rad _ _ _ _ _ e) (rad _ _ _ _ _ f)
    have G := axis (hB _ j) q w x (nz d') (rad _ _ _ _ _ g) (rad _ _ _ _ _ l)
    have H := axis (hB _ k) r y z (nz d'') (rad _ _ _ _ _ m) (rad _ _ _ _ _ n)
    have T : 2 * (C 0 - A 0) * (2 * (D 1 - C 1)) -
        2 * (C 1 - A 1) * (2 * (D 0 - C 0)) ≠ 0 := by
      intro t
      apply h
      linear_combination t / 4
    obtain ⟨s, t, E, I⟩ := solve2 _ _ _ _
      (C 0 ^ 2 + C 1 ^ 2 - (A 0 ^ 2 + A 1 ^ 2) + a - b)
      (D 0 ^ 2 + D 1 ^ 2 - (C 0 ^ 2 + C 1 ^ 2) + b - c) T
    obtain ⟨R, h₀, h₁⟩ := mkpt s t
    subst s t
    refine ⟨R, (F R).mpr E, (G R).mpr I, (H R).mpr ?_, ?_⟩
    · linear_combination -E - I
    · intro P h₁ h₂
      obtain ⟨u₀, u₁⟩ := uniq2 T E I ((F P).mp h₁) ((G P).mp h₂)
      exact pt_eq u₀ u₁
