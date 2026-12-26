import OMAReductions.R_Erdos101_erdos_101_R44
import Mathlib

/-!
# Erdos101.erdos_101.R44.H1: Ceva concurrency and the fourth harmonic point

Write `P - A = β (B - A) + γ (C - A)` (Cramer, the triangle is nondegenerate). Each line of `B`
through two of the named points is the line through them, so every third point on it is a
`lineMap` of the two. Comparing coefficients in the independent pair `(B - A, C - A)` gives
`r₁ = s₁ γ`, `1 - r₁ = s₁ β`, `r₂ = s₂ α`, `1 - r₂ = s₂ γ`, `r₃ = s₃ β`, `1 - r₃ = s₃ α`, which
yields Ceva, and a similar comparison for the fourth line gives the harmonic relation.
-/

namespace OMA.R44H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma coef (x0 x1 y0 y1 a b c d : ℝ) (hdet : x0 * y1 - x1 * y0 ≠ 0)
    (h0 : a * x0 + b * y0 = c * x0 + d * y0) (h1 : a * x1 + b * y1 = c * x1 + d * y1) :
    a = c ∧ b = d := by
  have e1 : (a - c) * (x0 * y1 - x1 * y0) = 0 := by linear_combination y1 * h0 - y0 * h1
  have e2 : (b - d) * (x0 * y1 - x1 * y0) = 0 := by linear_combination x0 * h1 - x1 * h0
  constructor
  · have := (mul_eq_zero.mp e1).resolve_right hdet; linarith
  · have := (mul_eq_zero.mp e2).resolve_right hdet; linarith

lemma pt_eq {X Y : EuclideanSpace ℝ (Fin 2)} (h0 : X 0 = Y 0) (h1 : X 1 = Y 1) : X = Y := by
  ext i
  fin_cases i
  · exact h0
  · exact h1

lemma col {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) (hXY : X ≠ Y) :
    ∃ s : ℝ, AffineMap.lineMap X Y s = Z := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  have e := affineSpan_pair_eq_of_mem_of_mem_of_ne hX hY hXY
  rw [← e] at hZ
  exact mem_affineSpan_pair_iff_exists_lineMap_eq.mp hZ

end OMA.R44H1Proof

open OMA.R44H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R44.H1 := by
  intro S B hB A D C P hd hab hbc hca L₁ l₁ L₂ l₂ L₃ l₃ x y z
    a p d b q e c r f
  have ha : A ≠ P := fun h => hab (h ▸ left_mem_affineSpan_pair ℝ A D)
  have hb : D ≠ P := fun h => hbc (h ▸ left_mem_affineSpan_pair ℝ D C)
  have hc : C ≠ P := fun h => hca (h ▸ left_mem_affineSpan_pair ℝ C A)
  obtain ⟨β, γ, hp0, hp1⟩ : ∃ β γ : ℝ,
      P 0 = A 0 + β * (D 0 - A 0) + γ * (C 0 - A 0) ∧
      P 1 = A 1 + β * (D 1 - A 1) + γ * (C 1 - A 1) := by
    have hi := mul_inv_cancel₀ hd
    refine ⟨((P 0 - A 0) * (C 1 - A 1) - (P 1 - A 1) * (C 0 - A 0)) /
        ((D 0 - A 0) * (C 1 - A 1) - (D 1 - A 1) * (C 0 - A 0)),
      ((D 0 - A 0) * (P 1 - A 1) - (D 1 - A 1) * (P 0 - A 0)) /
        ((D 0 - A 0) * (C 1 - A 1) - (D 1 - A 1) * (C 0 - A 0)), ?_, ?_⟩
    · simp only [div_eq_mul_inv]
      linear_combination -(P 0 - A 0) * hi
    · simp only [div_eq_mul_inv]
      linear_combination -(P 1 - A 1) * hi
  have hg : γ ≠ 0 := by
    rintro rfl
    apply hab
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨β, pt_eq ?_ ?_⟩
    · rw [lm, hp0]; ring
    · rw [lm, hp1]; ring
  have hn : 1 - β - γ ≠ 0 := by
    intro h
    apply hbc
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq]
    refine ⟨γ, pt_eq ?_ ?_⟩
    · rw [lm, hp0]; linear_combination (D 0 - A 0) * h
    · rw [lm, hp1]; linear_combination (D 1 - A 1) * h
  obtain ⟨u, U⟩ := col (hB L₁ l₁) a p d ha
  obtain ⟨v, V⟩ := col (hB L₂ l₂) b q e hb
  obtain ⟨w, W⟩ := col (hB L₃ l₃) c r f hc
  have k := fun i j m n : ℝ => coef _ _ _ _ i j m n hd
  have u0 := congrArg (· 0) U
  have u1 := congrArg (· 1) U
  have v0 := congrArg (· 0) V
  have v1 := congrArg (· 1) V
  have w0 := congrArg (· 0) W
  have w1 := congrArg (· 1) W
  simp only [lm] at u0 u1 v0 v1 w0 w1
  obtain ⟨X, hx⟩ := k (u * β) (u * γ) (1 - x) x
    (by linear_combination u0 - u * hp0) (by linear_combination u1 - u * hp1)
  obtain ⟨hv, Y⟩ := k (1 + v * (β - 1)) (v * γ) 0 (1 - y)
    (by linear_combination v0 - v * hp0) (by linear_combination v1 - v * hp1)
  obtain ⟨hz, hw⟩ := k (w * β) (1 + w * (γ - 1)) z 0
    (by linear_combination w0 - w * hp0) (by linear_combination w1 - w * hp1)
  have hy : y = v * (1 - β - γ) := by linear_combination Y + hv
  have Z : 1 - z = w * (1 - β - γ) := by linear_combination hz + hw
  constructor
  · rw [← X, ← Y, Z, ← hx, hy, ← hz]
    ring
  intro L l t i j m
  have hv' : v ≠ 0 := by
    rintro rfl
    norm_num at hv
  have hne : AffineMap.lineMap C A y ≠ AffineMap.lineMap A D z := by
    intro h
    have h0 := congrArg (· 0) h
    have h1 := congrArg (· 1) h
    simp only [lm] at h0 h1
    obtain ⟨_, h'⟩ := k 0 (1 - y) z 0
      (by linear_combination h0) (by linear_combination h1)
    exact mul_ne_zero hv' hg (Y.trans h')
  obtain ⟨s, H⟩ := col (hB L l) i j m hne
  have h0 := congrArg (· 0) H
  have h1 := congrArg (· 1) H
  simp only [lm] at h0 h1
  obtain ⟨T, ht⟩ := k (s * z) ((1 - s) * (1 - y)) (1 - t) t
    (by linear_combination h0) (by linear_combination h1)
  have key : (1 - β - γ) * (s * w + (1 - s) * v) = 0 := by
    linear_combination -T - ht - s * Z - (1 - s) * hy
  have h := (mul_eq_zero.mp key).resolve_left hn
  rw [← hz] at T
  rw [← Y] at ht
  linear_combination -x * T - s * w * β * hx - (1 - x) * ht - (1 - s) * v * γ * X
    + u * β * γ * h
