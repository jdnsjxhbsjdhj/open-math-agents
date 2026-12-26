import OMAReductions.R_Erdos101_erdos_101_R46
import Mathlib

-- Step Erdos101.erdos_101.R46.H1: the collinear Ptolemy (Cayley) syzygy for four points of a
-- line, and the product of the Menelaus relations of two transversals.
-- Credit: @faddat

/-!
Four points of a line are `a + x_i (b - a)`; with `u = (x0 - x1)(x2 - x3)`, `v = (x0 - x2)(x1 - x3)`
and Euler's identity `(x0 - x3)(x1 - x2) = v - u`, the syzygy is `(u^2 + v^2 - (v - u)^2)^2 = 4 u^2 v^2`
times `|b - a|^8`, a ring identity. For a transversal meeting the side lines at parameters `r, s, t`,
the collinearity determinant equals `Δ (r s t + (1 - r)(1 - s)(1 - t))` (Menelaus), and `Δ ≠ 0`.
-/

namespace OMA.R46H1Proof

open EuclideanGeometry

lemma lm (P Q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) (i : Fin 2) :
    (AffineMap.lineMap P Q t) i = P i + t * (Q i - P i) := by
  rw [AffineMap.lineMap_apply_module]
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  ring

lemma cz {S : Finset (EuclideanSpace ℝ (Fin 2))} {L : AffineSubspace ℝ (EuclideanSpace ℝ (Fin 2))}
    (hL : L ∈ linesWithPointsFor 4 (S : Set (EuclideanSpace ℝ (Fin 2))))
    {X Y Z : EuclideanSpace ℝ (Fin 2)} (hX : X ∈ L) (hY : Y ∈ L) (hZ : Z ∈ L) :
    (Y 0 - X 0) * (Z 1 - X 1) - (Y 1 - X 1) * (Z 0 - X 0) = 0 := by
  obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := hL
  rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hX hY hZ
  obtain ⟨x, rfl⟩ := hX
  obtain ⟨y, rfl⟩ := hY
  obtain ⟨z, rfl⟩ := hZ
  simp only [lm]
  ring

lemma dist_line (a b : EuclideanSpace ℝ (Fin 2)) (x y : ℝ) :
    ((AffineMap.lineMap a b x) 0 - (AffineMap.lineMap a b y) 0) ^ 2 +
      ((AffineMap.lineMap a b x) 1 - (AffineMap.lineMap a b y) 1) ^ 2 =
      (x - y) ^ 2 * ((b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2) := by
  simp only [lm]
  ring

lemma menelaus (a0 a1 b0 b1 c0 c1 r s t : ℝ)
    (hΔ : (b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0) ≠ 0)
    (h : ((c0 + s * (a0 - c0)) - (b0 + r * (c0 - b0))) * ((a1 + t * (b1 - a1)) - (b1 + r * (c1 - b1))) -
      ((c1 + s * (a1 - c1)) - (b1 + r * (c1 - b1))) * ((a0 + t * (b0 - a0)) - (b0 + r * (c0 - b0)))
      = 0) :
    r * s * t = -((1 - r) * (1 - s) * (1 - t)) := by
  have k : ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) *
      (r * s * t + (1 - r) * (1 - s) * (1 - t)) = 0 := by
    linear_combination h
  rcases mul_eq_zero.mp k with k | k
  · exact absurd k hΔ
  · linarith

end OMA.R46H1Proof

open OMA.R46H1Proof in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R46.H1 := by
  intro S B h
  constructor
  · intro L H p q r s i j k l
    obtain ⟨⟨a, _, b, _, _, rfl⟩, _⟩ := h L H
    rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at i j k l
    obtain ⟨x, rfl⟩ := i
    obtain ⟨y, rfl⟩ := j
    obtain ⟨z, rfl⟩ := k
    obtain ⟨w, rfl⟩ := l
    simp only [dist_line]
    generalize (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = D
    ring
  · intro A P C d L i M j r s t u v w a b c e f g
    have m := cz (h _ i) a b c
    have n := cz (h _ j) e f g
    simp only [lm] at m n
    have E := congrArg₂ (· * ·) (menelaus _ _ _ _ _ _ _ _ _ d m)
      (menelaus _ _ _ _ _ _ _ _ _ d n)
    rw [neg_mul_neg] at E
    linear_combination E
