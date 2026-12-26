import OMAReductions.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1
import Mathlib

-- Cartan-Munzner reduction of the open core of the 16-dimensional Osserman conjecture.
--
-- For an algebraic curvature tensor R on R^16 whose Jacobi operators M(u) are rank-7 orthogonal
-- projections on the unit sphere, the quartic F(x, y) = (|x|^2 + |y|^2)^2 - 8 <M(x) y, y> on R^32
-- satisfies the Cartan-Munzner equations |grad F|^2 = 16 |z|^6 and Laplacian F = 24 |z|^2
-- (multiplicity pair (m1, m2) = (6, 9) on S^31).
--
-- Proved here:
-- * Construction of the completely symmetric 4-tensor T on R^32 representing F, and proof of both
--   Cartan-Munzner equations from M(u)^2 = M(u) and tr(M(u)) = 7.
-- * Recovery of an algebraic curvature tensor from its sectional form K(x, y) = <M(x) y, y>.
-- * Extraction of the 7-Clifford structure in the positive FKM branch (7 symmetric involutions).
--
-- Remaining hypotheses:
-- * H1: Cartan-Munzner (6, 9) classification on R^32 (Chi 2013/2020): every solution is FKM-type
--   (7 involutions with positive sign, or 10 involutions with negative sign).
-- * H2: Block extraction in the negative FKM branch (10 involutions on R^32 yield either the
--   complement of an 8-Clifford structure or the Cayley projective plane tensor).
--
-- Credit: @bigdegenenergy

namespace OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1

open scoped BigOperators

/-- Cartan-Munzner classification on R^32 for g = 4 and (m1, m2) = (6, 9): every completely
symmetric 4-tensor on R^32 whose quartic satisfies |grad F|^2 = 16 |z|^6 and Delta F = 24 |z|^2
is of FKM-type with either 7 or 10 anticommuting symmetric involutions. -/
def H1 : Prop :=
  ∀ T : Fin 32 → Fin 32 → Fin 32 → Fin 32 → ℝ,
    (∀ a b c d, T a b c d = T b a c d) →
    (∀ a b c d, T a b c d = T a c b d) →
    (∀ a b c d, T a b c d = T a b d c) →
    (∀ z : Fin 32 → ℝ,
      ∑ a, (∑ b, ∑ c, ∑ d, T a b c d * z b * z c * z d) ^ 2 = (∑ a, z a * z a) ^ 3) →
    (∀ z : Fin 32 → ℝ,
      ∑ a, ∑ c, ∑ d, T a a c d * z c * z d = 2 * ∑ a, z a * z a) →
    (∃ P : Fin 7 → Matrix (Fin 32) (Fin 32) ℝ,
      (∀ s, (P s).transpose = P s) ∧
      (∀ s, P s * P s = 1) ∧
      (∀ s t, s ≠ t → P s * P t = -(P t * P s)) ∧
      ∀ z : Fin 32 → ℝ,
        ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * z a * z b * z c * z d =
          (∑ a, z a * z a) ^ 2 - 2 * ∑ s, (∑ a, ∑ b, P s a b * z a * z b) ^ 2) ∨
    (∃ P : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ,
      (∀ s, (P s).transpose = P s) ∧
      (∀ s, P s * P s = 1) ∧
      (∀ s t, s ≠ t → P s * P t = -(P t * P s)) ∧
      ∀ z : Fin 32 → ℝ,
        ∑ a, ∑ b, ∑ c, ∑ d, T a b c d * z a * z b * z c * z d =
          -(∑ a, z a * z a) ^ 2 + 2 * ∑ s, (∑ a, ∑ b, P s a b * z a * z b) ^ 2)

/-- Negative FKM branch extraction: if an algebraic curvature tensor R on R^16 has biquadratic
form (|x|^2 + |y|^2)^2 - 4 K(x, y) equal to the sum of squares of 10 anticommuting symmetric
involutions on R^32, then R is either the complement of an 8-Clifford tensor or the normalized
Cayley projective plane tensor. -/
def H2 : Prop :=
  ∀ (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (P : Fin 10 → Matrix (Fin 32) (Fin 32) ℝ),
    (∀ i j k l, R i j k l = -R j i k l) →
    (∀ i j k l, R i j k l = -R i j l k) →
    (∀ i j k l, R i j k l + R j k i l + R k i j l = 0) →
    (∀ s, (P s).transpose = P s) →
    (∀ s, P s * P s = 1) →
    (∀ s t, s ≠ t → P s * P t = -(P t * P s)) →
    (∀ x y : Fin 16 → ℝ,
      (∑ i, x i * x i + ∑ i, y i * y i) ^ 2 -
        4 * ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * R i j k l =
        ∑ s, (∑ a : Fin 32, ∑ b : Fin 32, P s a b *
          (if h : a.val < 16 then x ⟨a.val, h⟩ else y ⟨a.val - 16, by omega⟩) *
          (if h : b.val < 16 then x ⟨b.val, h⟩ else y ⟨b.val - 16, by omega⟩)) ^ 2) →
    (∃ J : Fin 8 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l =
        ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) -
        1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) ∨
    (∃ S : Fin 9 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (S s).transpose = S s) ∧
      (∀ s, S s * S s = 1) ∧
      (∀ s t, s ≠ t → S s * S t = -(S t * S s)) ∧
      ∀ i j k l, R i j k l =
        2 / 3 * ((if i = l then 1 else 0) * (if j = k then 1 else 0) -
          (if j = l then 1 else 0) * (if i = k then 1 else 0)) +
        1 / 3 * ∑ s, (S s i l * S s j k - S s j l * S s i k))

section Helpers

private def join (x y : Fin 16 → ℝ) : Fin 32 → ℝ :=
  fun a => if h : a.val < 16 then x ⟨a.val, h⟩ else y ⟨a.val - 16, by omega⟩

private def left16 (z : Fin 32 → ℝ) : Fin 16 → ℝ :=
  fun i => z (Fin.castAdd 16 i)

private def right16 (z : Fin 32 → ℝ) : Fin 16 → ℝ :=
  fun i => z (Fin.natAdd 16 i)

private lemma join_castAdd (x y : Fin 16 → ℝ) (i : Fin 16) :
    join x y (Fin.castAdd 16 i) = x i := by
  simp only [join, Fin.val_castAdd, i.isLt, dite_true, Fin.eta]

private lemma join_natAdd (x y : Fin 16 → ℝ) (i : Fin 16) :
    join x y (Fin.natAdd 16 i) = y i := by
  have h : ¬ (16 + i.val < 16) := by omega
  simp only [join, Fin.val_natAdd, h, dite_false]
  congr 1; ext; simp

private lemma join_left_right (z : Fin 32 → ℝ) :
    join (left16 z) (right16 z) = z := by
  funext a
  by_cases h : a.val < 16
  · simp only [join, h, dite_true, left16]
    congr 1
  · simp only [join, h, dite_false, right16]
    congr 1; ext; dsimp; omega

private lemma sum_fin32 (f : Fin 32 → ℝ) :
    ∑ a : Fin 32, f a = ∑ i : Fin 16, f (Fin.castAdd 16 i) + ∑ i : Fin 16, f (Fin.natAdd 16 i) :=
  Fin.sum_univ_add (a := 16) (b := 16) f

private lemma pair_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R k l i j := by
  linarith [h3 i j k l, h3 j k l i, h3 k l i j, h3 l i j k, h1 i j k l, h1 j k i l, h1 k i j l,
    h1 j k l i, h1 k l j i, h1 l j k i, h1 k l i j, h1 l i k j, h1 i k l j, h1 l i j k,
    h1 i j l k, h1 j l i k, h2 i j k l, h2 j k i l, h2 k i j l, h2 j k l i, h2 k l j i,
    h2 l j k i, h2 k l i j, h2 l i k j, h2 i k l j, h2 l i j k, h2 i j l k, h2 j l i k,
    h2 k i l j, h2 l j i k, h2 i k j l, h2 j l k i, h2 k j i l, h2 i l j k]

private lemma rev_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    R i j k l = R l k j i := by
  have ps := pair_symm h1 h2 h3
  rw [ps i j k l, h1 k l i j, h2 l k i j]; ring

private def Kform (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x y : Fin 16 → ℝ) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * R i j k l

private lemma Kform_symm {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (x y : Fin 16 → ℝ) :
    Kform R x y = Kform R y x := by
  simp only [Kform]
  rw [Finset.sum_comm]
  conv_lhs =>
    arg 2; ext j; arg 2; ext i; rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ =>
    Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
  rw [h1 i j k l, h2 j i k l]; ring

private lemma Kform_diag {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (x : Fin 16 → ℝ) :
    Kform R x x = 0 := by
  have hs : Kform R x x = -Kform R x x := by
    simp only [Kform]
    conv_lhs => rw [Finset.sum_comm]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    rw [h1 j i k l]; ring
  linarith

private lemma polar_B {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (x u v : Fin 16 → ℝ) :
    (Kform R x (u + v) - Kform R x (u - v)) / 4 =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * x j * x k * v l * R i j k l := by
  have hrs := rev_symm h1 h2 h3
  have hswap : ∑ i, ∑ j, ∑ k, ∑ l, v i * x j * x k * u l * R i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * x j * x k * v l * R i j k l := by
    conv_lhs => arg 2; ext i; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext i; rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; arg 2; ext j; rw [Finset.sum_comm]
    conv_lhs => arg 2; ext l; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => ?_
    rw [hrs i j k l]; ring
  have hexp : Kform R x (u + v) - Kform R x (u - v) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, u i * x j * x k * v l * R i j k l) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, v i * x j * x k * u l * R i j k l) := by
    simp only [Kform, Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hswap]; ring

private lemma polar_A {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (w z u v : Fin 16 → ℝ) :
    ((Kform R (w + z) (u + v) - Kform R (w + z) (u - v)) / 4 -
      (Kform R (w - z) (u + v) - Kform R (w - z) (u - v)) / 4) / 4 =
      (1 / 2) * ∑ i, ∑ j, ∑ k, ∑ l, u i * w j * z k * v l * (R i j k l + R i k j l) := by
  rw [polar_B h1 h2 h3, polar_B h1 h2 h3]
  have hswap : ∑ i, ∑ j, ∑ k, ∑ l, u i * z j * w k * v l * R i j k l =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * w j * z k * v l * R i k j l := by
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have hexp : (∑ i, ∑ j, ∑ k, ∑ l, u i * (w + z) j * (w + z) k * v l * R i j k l) -
      (∑ i, ∑ j, ∑ k, ∑ l, u i * (w - z) j * (w - z) k * v l * R i j k l) =
      2 * (∑ i, ∑ j, ∑ k, ∑ l, u i * w j * z k * v l * R i j k l) +
      2 * (∑ i, ∑ j, ∑ k, ∑ l, u i * z j * w k * v l * R i j k l) := by
    simp only [Pi.add_apply, Pi.sub_apply, Finset.mul_sum, ← Finset.sum_sub_distrib,
      ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
      Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [hexp, hswap]
  simp only [Finset.sum_div, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
    Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring

private lemma polar_eval {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (i j k l : Fin 16) :
    ((Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) + (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) + (Pi.single l (1 : ℝ) : Fin 16 → ℝ)) -
        Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) + (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) - (Pi.single l (1 : ℝ) : Fin 16 → ℝ))) / 4 -
      (Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) - (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) + (Pi.single l (1 : ℝ) : Fin 16 → ℝ)) -
        Kform R ((Pi.single j (1 : ℝ) : Fin 16 → ℝ) - (Pi.single k (1 : ℝ) : Fin 16 → ℝ))
          ((Pi.single i (1 : ℝ) : Fin 16 → ℝ) - (Pi.single l (1 : ℝ) : Fin 16 → ℝ))) / 4) / 4 =
      (R i j k l + R i k j l) / 2 := by
  rw [polar_A h1 h2 h3]
  have hsum : ∑ i', ∑ j', ∑ k', ∑ l',
      (Pi.single i (1 : ℝ) : Fin 16 → ℝ) i' * (Pi.single j (1 : ℝ) : Fin 16 → ℝ) j' *
        (Pi.single k (1 : ℝ) : Fin 16 → ℝ) k' * (Pi.single l (1 : ℝ) : Fin 16 → ℝ) l' *
        (R i' j' k' l' + R i' k' j' l') =
      R i j k l + R i k j l := by
    rw [Finset.sum_eq_single i (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single j (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single k (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    rw [Finset.sum_eq_single l (fun a _ ha => by simp [Pi.single_eq_of_ne ha]) (by simp)]
    simp
  rw [hsum]; ring

private lemma curv_eq_of_K_eq {R1 R2 : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (a1 : ∀ i j k l, R1 i j k l = -R1 j i k l) (a2 : ∀ i j k l, R1 i j k l = -R1 i j l k)
    (a3 : ∀ i j k l, R1 i j k l + R1 j k i l + R1 k i j l = 0)
    (b1 : ∀ i j k l, R2 i j k l = -R2 j i k l) (b2 : ∀ i j k l, R2 i j k l = -R2 i j l k)
    (b3 : ∀ i j k l, R2 i j k l + R2 j k i l + R2 k i j l = 0)
    (hK : ∀ x y, Kform R1 x y = Kform R2 x y) (i j k l : Fin 16) :
    R1 i j k l = R2 i j k l := by
  have e1 : (R1 i j k l + R1 i k j l) / 2 = (R2 i j k l + R2 i k j l) / 2 := by
    rw [← polar_eval a1 a2 a3 i j k l, ← polar_eval b1 b2 b3 i j k l]
    simp only [hK]
  have e2 : (R1 j i k l + R1 j k i l) / 2 = (R2 j i k l + R2 j k i l) / 2 := by
    rw [← polar_eval a1 a2 a3 j i k l, ← polar_eval b1 b2 b3 j i k l]
    simp only [hK]
  linarith [a1 i j k l, a1 k i j l, a3 i j k l, b1 i j k l, b1 k i j l, b3 i j k l]

private noncomputable def Ssym (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (p q r s : Fin 16) : ℝ :=
  (R r p q s + R r q p s) / 2

private lemma Ssym_pq (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (p q r s : Fin 16) :
    Ssym R p q r s = Ssym R q p r s := by
  simp only [Ssym]; ring

private lemma Ssym_rs {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (p q r s : Fin 16) :
    Ssym R p q r s = Ssym R p q s r := by
  have hrs := rev_symm h1 h2 h3
  simp only [Ssym]
  rw [hrs r p q s, hrs r q p s]; ring

private lemma Ssym_swap {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (p q r s : Fin 16) :
    Ssym R p q r s = Ssym R r s p q := by
  have ps := pair_symm h1 h2 h3
  simp only [Ssym]
  have e1 : R r p q s = R p r s q := by rw [h1 r p q s, h2 p r q s]; ring
  have e2 : R r q p s = R p s r q := by
    rw [h1 r q p s, h2 q r p s, ps q r s p, h1 s p q r, h2 p s q r]; ring
  rw [e1, e2]

private noncomputable def TK (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 32) : ℝ :=
  if ha : a.val < 16 then
    if hb : b.val < 16 then
      if hc : c.val < 16 then 0
      else if hd : d.val < 16 then 0
      else Ssym R ⟨a.val, ha⟩ ⟨b.val, hb⟩ ⟨c.val - 16, by omega⟩ ⟨d.val - 16, by omega⟩
    else
      if hc : c.val < 16 then
        if hd : d.val < 16 then 0
        else Ssym R ⟨a.val, ha⟩ ⟨c.val, hc⟩ ⟨b.val - 16, by omega⟩ ⟨d.val - 16, by omega⟩
      else
        if hd : d.val < 16 then
          Ssym R ⟨a.val, ha⟩ ⟨d.val, hd⟩ ⟨b.val - 16, by omega⟩ ⟨c.val - 16, by omega⟩
        else 0
  else
    if hb : b.val < 16 then
      if hc : c.val < 16 then
        if hd : d.val < 16 then 0
        else Ssym R ⟨b.val, hb⟩ ⟨c.val, hc⟩ ⟨a.val - 16, by omega⟩ ⟨d.val - 16, by omega⟩
      else
        if hd : d.val < 16 then
          Ssym R ⟨b.val, hb⟩ ⟨d.val, hd⟩ ⟨a.val - 16, by omega⟩ ⟨c.val - 16, by omega⟩
        else 0
    else
      if hc : c.val < 16 then
        if hd : d.val < 16 then
          Ssym R ⟨c.val, hc⟩ ⟨d.val, hd⟩ ⟨a.val - 16, by omega⟩ ⟨b.val - 16, by omega⟩
        else 0
      else 0

private noncomputable def cmTensor (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (a b c d : Fin 32) : ℝ :=
  ((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
   (if a = c then 1 else 0) * (if b = d then 1 else 0) +
   (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3 -
  (4 / 3) * TK R a b c d

private lemma TK_symm1 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (a b c d : Fin 32) :
    TK R a b c d = TK R b a c d := by
  simp only [TK]
  split_ifs <;> first | rfl | exact Ssym_pq R _ _ _ _ | exact Ssym_rs h1 h2 h3 _ _ _ _

private lemma TK_symm2 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (a b c d : Fin 32) :
    TK R a b c d = TK R a c b d := by
  simp only [TK]
  split_ifs <;> first | rfl | exact Ssym_pq R _ _ _ _ | exact Ssym_rs h1 h2 h3 _ _ _ _

private lemma TK_symm3 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (a b c d : Fin 32) :
    TK R a b c d = TK R a b d c := by
  simp only [TK]
  split_ifs <;> first | rfl | exact Ssym_pq R _ _ _ _ | exact Ssym_rs h1 h2 h3 _ _ _ _

private lemma cmTensor_symm1 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (a b c d : Fin 32) :
    cmTensor R a b c d = cmTensor R b a c d := by
  simp only [cmTensor, TK_symm1 h1 h2 h3 a b c d, eq_comm (a := a) (b := b)]; ring

private lemma cmTensor_symm2 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (a b c d : Fin 32) :
    cmTensor R a b c d = cmTensor R a c b d := by
  simp only [cmTensor, TK_symm2 h1 h2 h3 a b c d, eq_comm (a := b) (b := c)]; ring

private lemma cmTensor_symm3 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (a b c d : Fin 32) :
    cmTensor R a b c d = cmTensor R a b d c := by
  simp only [cmTensor, TK_symm3 h1 h2 h3 a b c d, eq_comm (a := c) (b := d)]; ring

private lemma TK_cast_cast_nat_nat (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (i j k l : Fin 16) :
    TK R (Fin.castAdd 16 i) (Fin.castAdd 16 j) (Fin.natAdd 16 k) (Fin.natAdd 16 l) =
      Ssym R i j k l := by
  have hk : ¬ (16 + k.val < 16) := by omega
  have hl : ¬ (16 + l.val < 16) := by omega
  simp only [TK, Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt, hk, hl, dite_true, dite_false]
  congr 1 <;> ext <;> simp

private lemma TK_cast_nat_cast_nat (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (i k j l : Fin 16) :
    TK R (Fin.castAdd 16 i) (Fin.natAdd 16 k) (Fin.castAdd 16 j) (Fin.natAdd 16 l) =
      Ssym R i j k l := by
  have hk : ¬ (16 + k.val < 16) := by omega
  have hl : ¬ (16 + l.val < 16) := by omega
  simp only [TK, Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt, hk, hl, dite_true, dite_false]
  congr 1 <;> ext <;> simp

private lemma TK_cast_nat_nat_cast (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (i k l j : Fin 16) :
    TK R (Fin.castAdd 16 i) (Fin.natAdd 16 k) (Fin.natAdd 16 l) (Fin.castAdd 16 j) =
      Ssym R i j k l := by
  have hk : ¬ (16 + k.val < 16) := by omega
  have hl : ¬ (16 + l.val < 16) := by omega
  simp only [TK, Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt, hk, hl, dite_true, dite_false]
  congr 1 <;> ext <;> simp

private lemma TK_nat_cast_cast_nat (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (k i j l : Fin 16) :
    TK R (Fin.natAdd 16 k) (Fin.castAdd 16 i) (Fin.castAdd 16 j) (Fin.natAdd 16 l) =
      Ssym R i j k l := by
  have hk : ¬ (16 + k.val < 16) := by omega
  have hl : ¬ (16 + l.val < 16) := by omega
  simp only [TK, Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt, hk, hl, dite_true, dite_false]
  congr 1 <;> ext <;> simp

private lemma TK_nat_cast_nat_cast (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (k i l j : Fin 16) :
    TK R (Fin.natAdd 16 k) (Fin.castAdd 16 i) (Fin.natAdd 16 l) (Fin.castAdd 16 j) =
      Ssym R i j k l := by
  have hk : ¬ (16 + k.val < 16) := by omega
  have hl : ¬ (16 + l.val < 16) := by omega
  simp only [TK, Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt, hk, hl, dite_true, dite_false]
  congr 1 <;> ext <;> simp

private lemma TK_nat_nat_cast_cast (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (k l i j : Fin 16) :
    TK R (Fin.natAdd 16 k) (Fin.natAdd 16 l) (Fin.castAdd 16 i) (Fin.castAdd 16 j) =
      Ssym R i j k l := by
  have hk : ¬ (16 + k.val < 16) := by omega
  have hl : ¬ (16 + l.val < 16) := by omega
  simp only [TK, Fin.val_castAdd, Fin.val_natAdd, i.isLt, j.isLt, hk, hl, dite_true, dite_false]
  congr 1 <;> ext <;> simp

private lemma TK_zero_cases (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (i j k l : Fin 16) :
    TK R (Fin.castAdd 16 i) (Fin.castAdd 16 j) (Fin.castAdd 16 k) (Fin.castAdd 16 l) = 0 ∧
    TK R (Fin.castAdd 16 i) (Fin.castAdd 16 j) (Fin.castAdd 16 k) (Fin.natAdd 16 l) = 0 ∧
    TK R (Fin.castAdd 16 i) (Fin.castAdd 16 j) (Fin.natAdd 16 k) (Fin.castAdd 16 l) = 0 ∧
    TK R (Fin.castAdd 16 i) (Fin.natAdd 16 j) (Fin.castAdd 16 k) (Fin.castAdd 16 l) = 0 ∧
    TK R (Fin.natAdd 16 i) (Fin.castAdd 16 j) (Fin.castAdd 16 k) (Fin.castAdd 16 l) = 0 ∧
    TK R (Fin.castAdd 16 i) (Fin.natAdd 16 j) (Fin.natAdd 16 k) (Fin.natAdd 16 l) = 0 ∧
    TK R (Fin.natAdd 16 i) (Fin.castAdd 16 j) (Fin.natAdd 16 k) (Fin.natAdd 16 l) = 0 ∧
    TK R (Fin.natAdd 16 i) (Fin.natAdd 16 j) (Fin.castAdd 16 k) (Fin.natAdd 16 l) = 0 ∧
    TK R (Fin.natAdd 16 i) (Fin.natAdd 16 j) (Fin.natAdd 16 k) (Fin.castAdd 16 l) = 0 ∧
    TK R (Fin.natAdd 16 i) (Fin.natAdd 16 j) (Fin.natAdd 16 k) (Fin.natAdd 16 l) = 0 := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
    (simp only [TK, Fin.val_castAdd, Fin.val_natAdd]; split_ifs <;> first | rfl | omega)

private lemma sum_Ssym_eq_K (R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ) (x y : Fin 16 → ℝ) :
    ∑ p, ∑ q, ∑ r, ∑ s, Ssym R p q r s * x p * x q * y r * y s = Kform R x y := by
  simp only [Ssym, Kform]
  have hswap : ∑ p, ∑ q, ∑ r, ∑ s, (R r q p s / 2) * x p * x q * y r * y s =
      ∑ p, ∑ q, ∑ r, ∑ s, (R r p q s / 2) * x p * x q * y r * y s := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  have h1 : ∑ p, ∑ q, ∑ r, ∑ s, ((R r p q s + R r q p s) / 2) * x p * x q * y r * y s =
      (∑ p, ∑ q, ∑ r, ∑ s, (R r p q s / 2) * x p * x q * y r * y s) +
      (∑ p, ∑ q, ∑ r, ∑ s, (R r q p s / 2) * x p * x q * y r * y s) := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [h1, hswap]
  have h2 : (∑ p, ∑ q, ∑ r, ∑ s, (R r p q s / 2) * x p * x q * y r * y s) +
      (∑ p, ∑ q, ∑ r, ∑ s, (R r p q s / 2) * x p * x q * y r * y s) =
      ∑ p, ∑ q, ∑ r, ∑ s, y r * x p * x q * y s * R r p q s := by
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ =>
      Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
  rw [h2]
  conv_lhs =>
    arg 2; ext p
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

private lemma grad_TK_left {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (x y : Fin 16 → ℝ) (i : Fin 16) :
    ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      TK R (Fin.castAdd 16 i) b c d * join x y b * join x y c * join x y d =
      3 * ∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i := by
  have hz := TK_zero_cases R
  have hpart : ∀ j k l : Fin 16,
      Ssym R i j k l = (R k i j l + R k j i l) / 2 := fun _ _ _ => rfl
  have hterm : ∑ j, ∑ k, ∑ l, Ssym R i j k l * x j * y k * y l =
      ∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i := by
    have hsw : ∑ j, ∑ k, ∑ l, Ssym R i j k l * x j * y k * y l =
        ∑ j, ∑ k, ∑ l, Ssym R k l i j * x j * y k * y l := by
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [Ssym_swap h1 h2 h3]
    rw [hsw]
    simp only [Ssym]
    have hkl : ∑ j, ∑ k, ∑ l, (R i l k j / 2) * x j * y k * y l =
        ∑ j, ∑ k, ∑ l, (R i k l j / 2) * x j * y k * y l := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
    have hadd : ∑ j, ∑ k, ∑ l, ((R i k l j + R i l k j) / 2) * x j * y k * y l =
        (∑ j, ∑ k, ∑ l, (R i k l j / 2) * x j * y k * y l) +
        (∑ j, ∑ k, ∑ l, (R i l k j / 2) * x j * y k * y l) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [hadd, hkl]
    simp only [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    have hr := rev_symm h1 h2 h3 j k l i
    rw [hr]; ring
  simp only [sum_fin32, join_castAdd, join_natAdd, TK_cast_cast_nat_nat, TK_cast_nat_cast_nat,
    TK_cast_nat_nat_cast, (hz _ _ _ _).1, (hz _ _ _ _).2.1, (hz _ _ _ _).2.2.1,
    (hz _ _ _ _).2.2.2.1, (hz _ _ _ _).2.2.2.2.2.1, zero_mul, Finset.sum_const_zero, add_zero,
    zero_add, Finset.sum_add_distrib]
  have s2 : ∑ k, ∑ j, ∑ l, Ssym R i j k l * y k * x j * y l =
      ∑ j, ∑ k, ∑ l, Ssym R i j k l * x j * y k * y l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  have s3 : ∑ k, ∑ l, ∑ j, Ssym R i j k l * y k * y l * x j =
      ∑ j, ∑ k, ∑ l, Ssym R i j k l * x j * y k * y l := by
    conv_lhs =>
      arg 2; ext k
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
      Finset.sum_congr rfl fun l _ => by ring
  rw [s2, s3, hterm]; ring

private lemma grad_TK_right {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (x y : Fin 16 → ℝ) (i : Fin 16) :
    ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      TK R (Fin.natAdd 16 i) b c d * join x y b * join x y c * join x y d =
      3 * ∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i := by
  have hz := TK_zero_cases R
  have hterm : ∑ j, ∑ k, ∑ l, Ssym R j k i l * x j * x k * y l =
      ∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i := by
    simp only [Ssym]
    have hjk : ∑ j, ∑ k, ∑ l, (R i k j l / 2) * x j * x k * y l =
        ∑ j, ∑ k, ∑ l, (R i j k l / 2) * x j * x k * y l := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    have hadd : ∑ j, ∑ k, ∑ l, ((R i j k l + R i k j l) / 2) * x j * x k * y l =
        (∑ j, ∑ k, ∑ l, (R i j k l / 2) * x j * x k * y l) +
        (∑ j, ∑ k, ∑ l, (R i k j l / 2) * x j * x k * y l) := by
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [hadd, hjk]
    conv_lhs =>
      rw [← Finset.sum_add_distrib]
      arg 2; ext j
      rw [← Finset.sum_add_distrib]
      arg 2; ext k
      rw [← Finset.sum_add_distrib]
    conv_lhs =>
      arg 2; ext j
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun l _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
    have hr := rev_symm h1 h2 h3 l j k i
    rw [hr]; ring
  simp only [sum_fin32, join_castAdd, join_natAdd, TK_nat_cast_cast_nat, TK_nat_cast_nat_cast,
    TK_nat_nat_cast_cast, (hz _ _ _ _).2.2.2.2.1, (hz _ _ _ _).2.2.2.2.2.2.1,
    (hz _ _ _ _).2.2.2.2.2.2.2.1, (hz _ _ _ _).2.2.2.2.2.2.2.2.1,
    (hz _ _ _ _).2.2.2.2.2.2.2.2.2, zero_mul, Finset.sum_const_zero, add_zero, zero_add,
    Finset.sum_add_distrib]
  have s2 : ∑ j, ∑ l, ∑ k, Ssym R j k i l * x j * y l * x k =
      ∑ j, ∑ k, ∑ l, Ssym R j k i l * x j * x k * y l := by
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  have s3 : ∑ l, ∑ j, ∑ k, Ssym R j k i l * y l * x j * x k =
      ∑ j, ∑ k, ∑ l, Ssym R j k i l * x j * x k * y l := by
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
  rw [s2, s3, hterm]; ring

private lemma cmTensor_eval {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0) (x y : Fin 16 → ℝ) :
    ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      cmTensor R a b c d * join x y a * join x y b * join x y c * join x y d =
      (∑ i, x i * x i + ∑ i, y i * y i) ^ 2 - 8 * Kform R x y := by
  have hr4 : ∀ z : Fin 32 → ℝ,
      ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3) *
        z a * z b * z c * z d = (∑ a, z a * z a) ^ 2 := by
    intro z
    have e1 : ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) * z a * z b * z c * z d =
        (∑ a, z a * z a) ^ 2 := by
      have inner : ∀ a b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
          (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) * z a * z b * z c * z d =
          (if a = b then (1 : ℝ) else 0) * z a * z b * (∑ c, z c * z c) := by
        intro a b
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c (fun d _ hd => by rw [if_neg (Ne.symm hd)]; ring) (by simp)]
        rw [if_pos rfl]; ring
      simp only [inner, ← Finset.sum_mul]
      have outer : ∑ a : Fin 32, ∑ b : Fin 32, (if a = b then (1 : ℝ) else 0) * z a * z b =
          ∑ a, z a * z a := by
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.sum_eq_single a (fun b _ hb => by rw [if_neg (Ne.symm hb)]; ring) (by simp)]
        rw [if_pos rfl]; ring
      rw [outer]; ring
    have e2 : ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) * z a * z b * z c * z d =
        (∑ a, z a * z a) ^ 2 := by
      rw [← e1]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have e3 : ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) * z a * z b * z c * z d =
        (∑ a, z a * z a) ^ 2 := by
      rw [← e1]
      refine Finset.sum_congr rfl fun a _ => ?_
      conv_lhs =>
        arg 2; ext b
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
        simp only [eq_comm (a := b) (b := c)]; ring
    have hsplit : ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3) *
        z a * z b * z c * z d =
        ((∑ a, ∑ b, ∑ c, ∑ d, (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) * z a * z b * z c * z d) +
         (∑ a, ∑ b, ∑ c, ∑ d, (if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) * z a * z b * z c * z d) +
         (∑ a, ∑ b, ∑ c, ∑ d, (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) * z a * z b * z c * z d)) / 3 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
    rw [hsplit, e1, e2, e3]; ring
  have hTK : ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      TK R a b c d * join x y a * join x y b * join x y c * join x y d = 6 * Kform R x y := by
    have hstep : ∀ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        TK R a b c d * join x y a * join x y b * join x y c * join x y d =
        join x y a * ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
          TK R a b c d * join x y b * join x y c * join x y d := by
      intro a
      simp only [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    rw [Finset.sum_congr rfl fun a _ => hstep a, sum_fin32]
    simp only [join_castAdd, join_natAdd, grad_TK_left h1 h2 h3, grad_TK_right h1 h2 h3]
    have hL : ∑ i, x i * (3 * ∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i) = 3 * Kform R y x := by
      simp only [Kform, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext q
        rw [Finset.sum_comm]
        arg 2; ext r
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
    have hR : ∑ i, y i * (3 * ∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i) = 3 * Kform R x y := by
      simp only [Kform, Finset.mul_sum]
      rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext q
        rw [Finset.sum_comm]
        arg 2; ext r
        rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
        Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
    rw [hL, hR, Kform_symm h1 h2 h3]; ring
  have hnorm : ∑ a : Fin 32, join x y a * join x y a = ∑ i, x i * x i + ∑ i, y i * y i := by
    simp only [sum_fin32, join_castAdd, join_natAdd]
  have hcm : ∑ a : Fin 32, ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      cmTensor R a b c d * join x y a * join x y b * join x y c * join x y d =
      (∑ a, ∑ b, ∑ c, ∑ d, (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3) *
        join x y a * join x y b * join x y c * join x y d) -
      (4 / 3) * (∑ a, ∑ b, ∑ c, ∑ d,
        TK R a b c d * join x y a * join x y b * join x y c * join x y d) := by
    simp only [cmTensor, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ =>
      Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
  rw [hcm, hr4 (join x y), hTK, hnorm]; ring

private lemma jac_proj_homog {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (hF : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7)
    (u : Fin 16 → ℝ) :
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
      (∑ i, u i * u i) • (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
    (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7 * ∑ i, u i * u i := by
  set r2 := ∑ i, u i * u i with hr2
  have hr2_nn : 0 ≤ r2 := Finset.sum_nonneg fun i _ => mul_self_nonneg (u i)
  by_cases h0 : r2 = 0
  · have hu : ∀ i, u i = 0 := fun i =>
      mul_self_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg fun j _ =>
        mul_self_nonneg (u j)).1 h0 i (Finset.mem_univ i))
    have hM : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) = 0 := by
      ext l i; simp [hu]
    rw [hM, h0]; simp
  · have hr2_pos : 0 < r2 := lt_of_le_of_ne hr2_nn (Ne.symm h0)
    set r := Real.sqrt r2 with hr
    have hr_pos : 0 < r := Real.sqrt_pos.2 hr2_pos
    have hr_sq : r * r = r2 := Real.mul_self_sqrt hr2_nn
    set v : Fin 16 → ℝ := fun i => u i / r
    have hv : ∑ i, v i * v i = 1 := by
      have : ∑ i, (u i / r) * (u i / r) = r2 / (r * r) := by
        rw [hr2, Finset.sum_div]
        exact Finset.sum_congr rfl fun i _ => by ring
      rw [this, hr_sq, div_self h0]
    have hM : (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        r2 • (Matrix.of fun l i => ∑ j, ∑ k, v j * v k * R i j k l) := by
      ext l i
      simp only [Matrix.of_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
      simp only [v]
      rw [← hr_sq]
      field_simp [hr_pos.ne']
    obtain ⟨h1, h2⟩ := hF v hv
    rw [hM]
    refine ⟨?_, ?_⟩
    · rw [Matrix.smul_mul, Matrix.mul_smul, h1, smul_smul]
    · rw [Matrix.trace_smul, smul_eq_mul, h2]; ring

private lemma cmTensor_pde1 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hF : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7)
    (z : Fin 32 → ℝ) :
    ∑ a : Fin 32, (∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      cmTensor R a b c d * z b * z c * z d) ^ 2 = (∑ a, z a * z a) ^ 3 := by
  set x := left16 z
  set y := right16 z
  have hz : z = join x y := (join_left_right z).symm
  rw [hz]
  have hnorm : ∑ a : Fin 32, join x y a * join x y a = ∑ i, x i * x i + ∑ i, y i * y i := by
    simp only [sum_fin32, join_castAdd, join_natAdd]
  have hr4_grad : ∀ (w : Fin 32 → ℝ) (a : Fin 32),
      ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3) *
        w b * w c * w d = (∑ b, w b * w b) * w a := by
    intro w a
    have g1 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) * w b * w c * w d =
        (∑ c, w c * w c) * w a := by
      rw [Finset.sum_eq_single a (fun b _ hb => by simp [Ne.symm hb]) (by simp)]
      rw [if_pos rfl, Finset.sum_mul]
      refine Finset.sum_congr rfl fun c _ => ?_
      rw [Finset.sum_eq_single c (fun d _ hd => by rw [if_neg (Ne.symm hd)]; ring) (by simp)]
      rw [if_pos rfl]; ring
    have g2 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) * w b * w c * w d =
        (∑ c, w c * w c) * w a := by
      rw [← g1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ =>
        Finset.sum_congr rfl fun d _ => by ring
    have g3 : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) * w b * w c * w d =
        (∑ c, w c * w c) * w a := by
      rw [← g1]
      conv_lhs => arg 2; ext b; rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun b _ => by
        simp only [eq_comm (a := b) (b := c)]; ring
    have hsp : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if b = d then 1 else 0) +
          (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3) *
        w b * w c * w d =
        ((∑ b, ∑ c, ∑ d, (if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) * w b * w c * w d) +
         (∑ b, ∑ c, ∑ d, (if a = c then (1 : ℝ) else 0) * (if b = d then 1 else 0) * w b * w c * w d) +
         (∑ b, ∑ c, ∑ d, (if a = d then (1 : ℝ) else 0) * (if b = c then 1 else 0) * w b * w c * w d)) / 3 := by
      simp only [Finset.sum_div, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    rw [hsp, g1, g2, g3]; ring
  have hgrad_split : ∀ a : Fin 32,
      ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32, cmTensor R a b c d * join x y b * join x y c * join x y d =
      (∑ i, x i * x i + ∑ i, y i * y i) * join x y a -
      (4 / 3) * ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        TK R a b c d * join x y b * join x y c * join x y d := by
    intro a
    have hcm : ∑ b : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        cmTensor R a b c d * join x y b * join x y c * join x y d =
        (∑ b, ∑ c, ∑ d, (((if a = b then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
            (if a = c then 1 else 0) * (if b = d then 1 else 0) +
            (if a = d then 1 else 0) * (if b = c then 1 else 0)) / 3) *
          join x y b * join x y c * join x y d) -
        (4 / 3) * (∑ b, ∑ c, ∑ d, TK R a b c d * join x y b * join x y c * join x y d) := by
      simp only [cmTensor, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun c _ =>
        Finset.sum_congr rfl fun d _ => by ring
    rw [hcm, hr4_grad (join x y) a, hnorm]
  have hMsq : ∀ u v : Fin 16 → ℝ,
      ∑ i, (∑ q, ∑ r, ∑ s, u r * u s * v q * R q r s i) ^ 2 =
        (∑ j, u j * u j) * Kform R u v := by
    intro u v
    set M : Matrix (Fin 16) (Fin 16) ℝ := Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l
    have hMsymm : ∀ i j, M i j = M j i := by
      intro i j
      simp only [M, Matrix.of_apply]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => ?_
      rw [rev_symm h1 h2 h3 j s r i]; ring
    have hM2 := (jac_proj_homog hF u).1
    have hMv : ∀ i, ∑ q, ∑ r, ∑ s, u r * u s * v q * R q r s i = ∑ q, M i q * v q := by
      intro i
      refine Finset.sum_congr rfl fun q _ => ?_
      simp only [M, Matrix.of_apply, Finset.sum_mul]
      refine Finset.sum_congr rfl fun r _ => Finset.sum_congr rfl fun s _ => by ring
    simp only [hMv]
    have hlhs : ∑ i, (∑ q, M i q * v q) ^ 2 = ∑ q, ∑ p, v q * v p * ((M * M) q p) := by
      have e1 : ∀ i, (∑ q, M i q * v q) ^ 2 = ∑ q, ∑ p, v q * v p * (M q i * M i p) := by
        intro i
        rw [sq, Finset.sum_mul]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun p _ => by rw [hMsymm i q]; ring
      simp only [e1]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun q _ => ?_
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun p _ => ?_
      simp only [Matrix.mul_apply, Finset.mul_sum]
    rw [hlhs, hM2]
    simp only [Matrix.smul_apply, smul_eq_mul, Matrix.of_apply, Kform, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => ?_
    conv_rhs =>
      arg 2; ext r
      rw [Finset.sum_comm]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => by ring
  have hMdot : ∀ u v : Fin 16 → ℝ,
      ∑ i, v i * (∑ q, ∑ r, ∑ s, u r * u s * v q * R q r s i) = Kform R u v := by
    intro u v
    simp only [Kform, Finset.mul_sum]
    rw [Finset.sum_comm]
    conv_lhs =>
      arg 2; ext q
      rw [Finset.sum_comm]
      arg 2; ext r
      rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun q _ => Finset.sum_congr rfl fun r _ =>
      Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ => by ring
  set rx := ∑ i, x i * x i
  set ry := ∑ i, y i * y i
  set r2 := rx + ry
  rw [sum_fin32]
  simp only [hgrad_split, join_castAdd, join_natAdd, grad_TK_left h1 h2 h3, grad_TK_right h1 h2 h3]
  have hL : ∑ i, (r2 * x i - 4 / 3 * (3 * ∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i)) ^ 2 =
      r2 ^ 2 * rx - 8 * r2 * Kform R y x + 16 * ry * Kform R y x := by
    have hexp : ∑ i, (r2 * x i - 4 / 3 * (3 * ∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i)) ^ 2 =
        r2 ^ 2 * (∑ i, x i * x i) -
        8 * r2 * (∑ i, x i * ∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i) +
        16 * (∑ i, (∑ q, ∑ r, ∑ s, y r * y s * x q * R q r s i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hMdot y x, hMsq y x]; ring
  have hR : ∑ i, (r2 * y i - 4 / 3 * (3 * ∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i)) ^ 2 =
      r2 ^ 2 * ry - 8 * r2 * Kform R x y + 16 * rx * Kform R x y := by
    have hexp : ∑ i, (r2 * y i - 4 / 3 * (3 * ∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i)) ^ 2 =
        r2 ^ 2 * (∑ i, y i * y i) -
        8 * r2 * (∑ i, y i * ∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i) +
        16 * (∑ i, (∑ q, ∑ r, ∑ s, x r * x s * y q * R q r s i) ^ 2) := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib,
        ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [hexp, hMdot x y, hMsq x y]; ring
  rw [hL, hR, hnorm, Kform_symm h1 h2 h3 y x]
  ring

private lemma cmTensor_pde2 {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (hF : ∀ u : Fin 16 → ℝ, ∑ i, u i * u i = 1 →
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) *
          (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) =
        (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l) ∧
      (Matrix.of fun l i => ∑ j, ∑ k, u j * u k * R i j k l).trace = 7)
    (z : Fin 32 → ℝ) :
    ∑ a : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32, cmTensor R a a c d * z c * z d =
      2 * ∑ a, z a * z a := by
  set x := left16 z
  set y := right16 z
  have hz : z = join x y := (join_left_right z).symm
  rw [hz]
  have hnorm : ∑ a : Fin 32, join x y a * join x y a = ∑ i, x i * x i + ∑ i, y i * y i := by
    simp only [sum_fin32, join_castAdd, join_natAdd]
  have hr4_lap : ∀ w : Fin 32 → ℝ,
      ∑ a : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = a then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if a = d then 1 else 0) +
          (if a = d then 1 else 0) * (if a = c then 1 else 0)) / 3) *
        w c * w d = (34 / 3) * ∑ a, w a * w a := by
    intro w
    have hinner : ∀ a : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = a then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if a = d then 1 else 0) +
          (if a = d then 1 else 0) * (if a = c then 1 else 0)) / 3) *
        w c * w d = ((∑ c, w c * w c) + 2 * (w a * w a)) / 3 := by
      intro a
      have t1 : ∑ c : Fin 32, ∑ d : Fin 32, (if c = d then (1 : ℝ) else 0) * w c * w d =
          ∑ c, w c * w c := by
        refine Finset.sum_congr rfl fun c _ => ?_
        rw [Finset.sum_eq_single c (fun d _ hd => by rw [if_neg (Ne.symm hd)]; ring) (by simp)]
        rw [if_pos rfl]; ring
      have t2 : ∑ c : Fin 32, ∑ d : Fin 32,
          (if a = c then (1 : ℝ) else 0) * (if a = d then 1 else 0) * w c * w d = w a * w a := by
        rw [Finset.sum_eq_single a (fun c _ hc => by simp [Ne.symm hc]) (by simp)]
        rw [Finset.sum_eq_single a (fun d _ hd => by simp [Ne.symm hd]) (by simp)]
        simp
      have hsp : ∑ c : Fin 32, ∑ d : Fin 32,
          (((if a = a then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
            (if a = c then 1 else 0) * (if a = d then 1 else 0) +
            (if a = d then 1 else 0) * (if a = c then 1 else 0)) / 3) *
          w c * w d =
          ((∑ c, ∑ d, (if c = d then (1 : ℝ) else 0) * w c * w d) +
           2 * (∑ c, ∑ d, (if a = c then (1 : ℝ) else 0) * (if a = d then 1 else 0) * w c * w d)) / 3 := by
        simp only [if_true, one_mul, Finset.mul_sum, Finset.sum_div, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun d _ => by ring
      rw [hsp, t1, t2]
    have hsum : ∑ a : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
        (((if a = a then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if a = d then 1 else 0) +
          (if a = d then 1 else 0) * (if a = c then 1 else 0)) / 3) *
        w c * w d = ∑ a : Fin 32, ((∑ c, w c * w c) + 2 * (w a * w a)) / 3 :=
      Finset.sum_congr rfl fun a _ => hinner a
    rw [hsum]
    simp only [← Finset.sum_div, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
    norm_num; ring
  have htr : ∀ u : Fin 16 → ℝ,
      ∑ i, ∑ k, ∑ l, Ssym R i i k l * u k * u l = 7 * ∑ i, u i * u i := by
    intro u
    have htr' := (jac_proj_homog hF u).2
    simp only [Matrix.trace, Matrix.diag, Matrix.of_apply] at htr'
    rw [← htr']
    refine Finset.sum_congr rfl fun i _ => ?_
    refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => ?_
    simp only [Ssym]
    have e : R k i i l = R i k l i := by rw [h1 k i i l, h2 i k i l]; ring
    rw [e]; ring
  have hTK_lap : ∑ a : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      TK R a a c d * join x y c * join x y d = 7 * (∑ i, x i * x i + ∑ i, y i * y i) := by
    have hz0 := TK_zero_cases R
    simp only [sum_fin32, join_castAdd, join_natAdd, TK_cast_cast_nat_nat, TK_nat_nat_cast_cast,
      (hz0 _ _ _ _).1, (hz0 _ _ _ _).2.1, (hz0 _ _ _ _).2.2.1,
      (hz0 _ _ _ _).2.2.2.2.2.2.2.1, (hz0 _ _ _ _).2.2.2.2.2.2.2.2.1,
      (hz0 _ _ _ _).2.2.2.2.2.2.2.2.2, zero_mul, Finset.sum_const_zero, add_zero, zero_add]
    have hswap : ∑ i, ∑ k, ∑ l, Ssym R k l i i * x k * x l =
        ∑ i, ∑ k, ∑ l, Ssym R i i k l * x k * x l :=
      Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by rw [Ssym_swap h1 h2 h3]
    rw [hswap, htr y, htr x]; ring
  have hcm : ∑ a : Fin 32, ∑ c : Fin 32, ∑ d : Fin 32,
      cmTensor R a a c d * join x y c * join x y d =
      (∑ a, ∑ c, ∑ d, (((if a = a then (1 : ℝ) else 0) * (if c = d then 1 else 0) +
          (if a = c then 1 else 0) * (if a = d then 1 else 0) +
          (if a = d then 1 else 0) * (if a = c then 1 else 0)) / 3) *
        join x y c * join x y d) -
      (4 / 3) * (∑ a, ∑ c, ∑ d, TK R a a c d * join x y c * join x y d) := by
    simp only [cmTensor, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun c _ =>
      Finset.sum_congr rfl fun d _ => by ring
  rw [hcm, hr4_lap (join x y), hTK_lap, hnorm]; ring

private lemma symm_zero_of_quad_zero {M : Matrix (Fin 16) (Fin 16) ℝ}
    (hs : M.transpose = M) (hq : ∀ x : Fin 16 → ℝ, ∑ i, ∑ j, M i j * x i * x j = 0)
    (i j : Fin 16) : M i j = 0 := by
  have hsym : M j i = M i j := congrFun (congrFun hs i) j
  let ei : Fin 16 → ℝ := Pi.single i 1
  let ej : Fin 16 → ℝ := Pi.single j 1
  have h1 := hq (ei + ej)
  have h2 := hq ei
  have h3 := hq ej
  have e : ∀ a b : Fin 16,
      ∑ p, ∑ q, M p q * (Pi.single a (1 : ℝ) : Fin 16 → ℝ) p * (Pi.single b (1 : ℝ) : Fin 16 → ℝ) q = M a b := by
    intro a b
    rw [Finset.sum_eq_single a (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
    rw [Finset.sum_eq_single b (fun q _ hq' => by simp [Pi.single_eq_of_ne hq']) (by simp)]
    simp
  have eval2 : ∑ p, ∑ q, M p q * (ei + ej) p * (ei + ej) q = M i i + M i j + M j i + M j j := by
    have hsp : ∑ p, ∑ q, M p q * (ei + ej) p * (ei + ej) q =
        (∑ p, ∑ q, M p q * ei p * ei q) +
        (∑ p, ∑ q, M p q * ei p * ej q) +
        (∑ p, ∑ q, M p q * ej p * ei q) +
        (∑ p, ∑ q, M p q * ej p * ej q) := by
      simp only [Pi.add_apply, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
    rw [hsp, e i i, e i j, e j i, e j j]
  rw [e i i] at h2
  rw [e j j] at h3
  rw [eval2] at h1
  linarith

private lemma skew_of_quad_zero {M : Matrix (Fin 16) (Fin 16) ℝ}
    (hq : ∀ x : Fin 16 → ℝ, ∑ i, ∑ j, M i j * x i * x j = 0) :
    M.transpose = -M := by
  ext i j
  simp only [Matrix.transpose_apply, Matrix.neg_apply]
  let ei : Fin 16 → ℝ := Pi.single i 1
  let ej : Fin 16 → ℝ := Pi.single j 1
  have h1 := hq (ei + ej)
  have h2 := hq ei
  have h3 := hq ej
  have eval : ∀ a b : Fin 16,
      ∑ p, ∑ q, M p q * (Pi.single a (1 : ℝ) : Fin 16 → ℝ) p * (Pi.single b (1 : ℝ) : Fin 16 → ℝ) q = M a b := by
    intro a b
    rw [Finset.sum_eq_single a (fun p _ hp => by simp [Pi.single_eq_of_ne hp]) (by simp)]
    rw [Finset.sum_eq_single b (fun q _ hq' => by simp [Pi.single_eq_of_ne hq']) (by simp)]
    simp
  have hsp : ∑ p, ∑ q, M p q * (ei + ej) p * (ei + ej) q =
      (∑ p, ∑ q, M p q * ei p * ei q) +
      (∑ p, ∑ q, M p q * ei p * ej q) +
      (∑ p, ∑ q, M p q * ej p * ei q) +
      (∑ p, ∑ q, M p q * ej p * ej q) := by
    simp only [Pi.add_apply, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by ring
  rw [eval i i] at h2
  rw [eval j j] at h3
  rw [hsp, eval i i, eval i j, eval j i, eval j j] at h1
  linarith

private lemma case_A_extract {R : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ}
    (h1 : ∀ i j k l, R i j k l = -R j i k l) (h2 : ∀ i j k l, R i j k l = -R i j l k)
    (h3 : ∀ i j k l, R i j k l + R j k i l + R k i j l = 0)
    (P : Fin 7 → Matrix (Fin 32) (Fin 32) ℝ)
    (p1 : ∀ s, (P s).transpose = P s) (p2 : ∀ s, P s * P s = 1)
    (p3 : ∀ s t, s ≠ t → P s * P t = -(P t * P s))
    (hK : ∀ x y : Fin 16 → ℝ, 4 * Kform R x y =
      ∑ s, (∑ a : Fin 32, ∑ b : Fin 32, P s a b * join x y a * join x y b) ^ 2) :
    ∃ J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ,
      (∀ s, (J s).transpose = -J s) ∧
      (∀ s, J s * J s = -1) ∧
      (∀ s t, s ≠ t → J s * J t = -(J t * J s)) ∧
      ∀ i j k l, R i j k l = 1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
  have hK0l : ∀ x : Fin 16 → ℝ, Kform R x 0 = 0 := fun x => by simp [Kform]
  have hK0r : ∀ y : Fin 16 → ℝ, Kform R 0 y = 0 := fun y => by simp [Kform]
  have hA0 : ∀ (s : Fin 7) (i j : Fin 16), P s (Fin.castAdd 16 i) (Fin.castAdd 16 j) = 0 := by
    intro s
    refine symm_zero_of_quad_zero (M := Matrix.of fun i j => P s (Fin.castAdd 16 i) (Fin.castAdd 16 j)) ?_ ?_
    · ext i j; exact congrFun (congrFun (p1 s) (Fin.castAdd 16 i)) (Fin.castAdd 16 j)
    · intro x
      have hx := hK x 0
      rw [hK0l x, mul_zero] at hx
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hx.symm s (Finset.mem_univ s)
      have hz := sq_eq_zero_iff.1 hsq
      simp only [sum_fin32, join_castAdd, join_natAdd, Pi.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, add_zero] at hz
      simpa only [Matrix.of_apply] using hz
  have hD0 : ∀ (s : Fin 7) (i j : Fin 16), P s (Fin.natAdd 16 i) (Fin.natAdd 16 j) = 0 := by
    intro s
    refine symm_zero_of_quad_zero (M := Matrix.of fun i j => P s (Fin.natAdd 16 i) (Fin.natAdd 16 j)) ?_ ?_
    · ext i j; exact congrFun (congrFun (p1 s) (Fin.natAdd 16 i)) (Fin.natAdd 16 j)
    · intro y
      have hy := hK 0 y
      rw [hK0r y, mul_zero] at hy
      have hsq := (Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hy.symm s (Finset.mem_univ s)
      have hz := sq_eq_zero_iff.1 hsq
      simp only [sum_fin32, join_castAdd, join_natAdd, Pi.zero_apply, mul_zero, zero_mul,
        Finset.sum_const_zero, zero_add] at hz
      simpa only [Matrix.of_apply] using hz
  let J : Fin 7 → Matrix (Fin 16) (Fin 16) ℝ :=
    fun s => Matrix.of fun i j => P s (Fin.natAdd 16 i) (Fin.castAdd 16 j)
  have hPcn : ∀ s i j, P s (Fin.castAdd 16 j) (Fin.natAdd 16 i) = J s i j := fun s i j =>
    congrFun (congrFun (p1 s) (Fin.natAdd 16 i)) (Fin.castAdd 16 j)
  have hPnc : ∀ s i j, P s (Fin.natAdd 16 i) (Fin.castAdd 16 j) = J s i j := fun _ _ _ => rfl
  have hPquad : ∀ s (x y : Fin 16 → ℝ),
      ∑ a : Fin 32, ∑ b : Fin 32, P s a b * join x y a * join x y b =
        2 * ∑ i, ∑ j, J s i j * y i * x j := by
    intro s x y
    simp only [sum_fin32, join_castAdd, join_natAdd, hA0, hD0, zero_mul, Finset.sum_const_zero,
      add_zero, zero_add, hPcn, hPnc]
    have hsw : ∑ j, ∑ i, J s i j * x j * y i = ∑ i, ∑ j, J s i j * y i * x j := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    rw [hsw]; ring
  have hKeq : ∀ x y : Fin 16 → ℝ, Kform R x y = ∑ s, (∑ i, ∑ j, J s i j * y i * x j) ^ 2 := by
    intro x y
    have h := hK x y
    simp only [hPquad] at h
    have h4 : ∑ s, (2 * ∑ i, ∑ j, J s i j * y i * x j) ^ 2 =
        4 * ∑ s, (∑ i, ∑ j, J s i j * y i * x j) ^ 2 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s _ => by ring
    linarith
  have hJskew : ∀ s, (J s).transpose = -J s := by
    intro s
    refine skew_of_quad_zero fun x => ?_
    have hx := hKeq x x
    rw [Kform_diag h1 x] at hx
    exact sq_eq_zero_iff.1 ((Finset.sum_eq_zero_iff_of_nonneg fun t _ => sq_nonneg _).1 hx.symm s (Finset.mem_univ s))
  have hJsq : ∀ s, J s * J s = -1 := by
    intro s
    ext i j
    have e := congrFun (congrFun (p2 s) (Fin.castAdd 16 i)) (Fin.castAdd 16 j)
    simp only [Matrix.mul_apply, sum_fin32, hA0, zero_mul, Finset.sum_const_zero, zero_add,
      hPcn, hPnc, Matrix.one_apply, Matrix.neg_apply] at e ⊢
    have hcast : (Fin.castAdd 16 i = Fin.castAdd 16 j) ↔ (i = j) := Fin.castAdd_inj
    simp only [hcast] at e
    rw [← e]
    simp only [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun k _ => ?_
    have hk : J s k i = -J s i k := congrFun (congrFun (hJskew s) i) k
    rw [hk]; ring
  have hJanti : ∀ s t, s ≠ t → J s * J t = -(J t * J s) := by
    intro s t hst
    ext i j
    have e := congrFun (congrFun (p3 s t hst) (Fin.castAdd 16 i)) (Fin.castAdd 16 j)
    simp only [Matrix.mul_apply, sum_fin32, hA0, zero_mul, Finset.sum_const_zero, zero_add,
      hPcn, hPnc, Matrix.neg_apply] at e ⊢
    have hL : ∑ k, J s k i * J t k j = -∑ k, J s i k * J t k j := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : J s k i = -J s i k := congrFun (congrFun (hJskew s) i) k
      rw [hk]; ring
    have hR : ∑ k, J t k i * J s k j = -∑ k, J t i k * J s k j := by
      simp only [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun k _ => ?_
      have hk : J t k i = -J t i k := congrFun (congrFun (hJskew t) i) k
      rw [hk]; ring
    linarith
  let RJ : Fin 16 → Fin 16 → Fin 16 → Fin 16 → ℝ := fun i j k l =>
    1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))
  have hJsk : ∀ s i j, J s j i = -J s i j := fun s i j => congrFun (congrFun (hJskew s) i) j
  have r1 : ∀ i j k l, RJ i j k l = -RJ j i k l := by
    intro i j k l
    simp only [RJ, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hJsk s i j]; ring
  have r2 : ∀ i j k l, RJ i j k l = -RJ i j l k := by
    intro i j k l
    simp only [RJ, ← Finset.sum_neg_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [hJsk s k l]; ring
  have r3 : ∀ i j k l, RJ i j k l + RJ j k i l + RJ k i j l = 0 := by
    intro i j k l
    simp only [RJ, ← mul_add, ← Finset.sum_add_distrib]
    suffices ∑ s, ((J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) +
        (J s j l * J s k i - J s k l * J s j i - 2 * (J s j k * J s i l)) +
        (J s k l * J s i j - J s i l * J s k j - 2 * (J s k i * J s j l))) = 0 by
      rw [this, mul_zero]
    refine Finset.sum_eq_zero fun s _ => ?_
    rw [hJsk s i k, hJsk s i j, hJsk s j k]; ring
  have hKRJ : ∀ x y : Fin 16 → ℝ, Kform RJ x y = ∑ s, (∑ i, ∑ j, J s i j * y i * x j) ^ 2 := by
    intro x y
    simp only [Kform, RJ]
    have hsw : ∀ s, ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
        (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
        3 * (∑ i, ∑ j, J s i j * y i * x j) ^ 2 := by
      intro s
      have h0 : ∑ j, ∑ k, x j * x k * J s j k = 0 := by
        have hs : ∑ j, ∑ k, x j * x k * J s j k = -∑ j, ∑ k, x j * x k * J s j k := by
          conv_lhs => rw [Finset.sum_comm]
          simp only [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hJsk s j k]; ring
        linarith
      have t1 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i l * J s j k) = 0 := by
        have : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i l * J s j k) =
            (∑ i, ∑ l, y i * y l * J s i l) * (∑ j, ∑ k, x j * x k * J s j k) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun j _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
        rw [this, h0, mul_zero]
      have t2 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s j l * J s i k) =
          -(∑ i, ∑ j, J s i j * y i * x j) ^ 2 := by
        rw [sq]
        have : (∑ i, ∑ k, J s i k * y i * x k) * (∑ l, ∑ j, J s l j * y l * x j) =
            -∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s j l * J s i k) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          simp only [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => ?_
          conv_rhs =>
            rw [Finset.sum_comm]
            arg 2; ext k
            rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ =>
            Finset.sum_congr rfl fun j _ => ?_
          rw [hJsk s l j]; ring
        linarith
      have t3 : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i j * J s k l) =
          -(∑ i, ∑ j, J s i j * y i * x j) ^ 2 := by
        rw [sq]
        have : (∑ i, ∑ j, J s i j * y i * x j) * (∑ l, ∑ k, J s l k * y l * x k) =
            -∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i j * J s k l) := by
          rw [Finset.sum_mul]
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          simp only [← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          conv_rhs => rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun l _ => Finset.sum_congr rfl fun k _ => ?_
          rw [hJsk s l k]; ring
        linarith
      have hsp : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) =
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i l * J s j k)) -
          (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s j l * J s i k)) -
          2 * (∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l * (J s i j * J s k l)) := by
        simp only [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
          Finset.sum_congr rfl fun k _ => Finset.sum_congr rfl fun l _ => by ring
      rw [hsp, t1, t2, t3]; ring
    have hpull : ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
        (1 / 3 * ∑ s, (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l))) =
        1 / 3 * ∑ s, ∑ i, ∑ j, ∑ k, ∑ l, y i * x j * x k * y l *
          (J s i l * J s j k - J s j l * J s i k - 2 * (J s i j * J s k l)) := by
      simp only [Finset.mul_sum]
      conv_lhs =>
        arg 2; ext i; arg 2; ext j; arg 2; ext k
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i; arg 2; ext j
        rw [Finset.sum_comm]
      conv_lhs =>
        arg 2; ext i
        rw [Finset.sum_comm]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => Finset.sum_congr rfl fun i _ =>
        Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun k _ =>
        Finset.sum_congr rfl fun l _ => by ring
    rw [hpull]
    simp only [hsw, ← Finset.mul_sum]
    ring
  refine ⟨J, hJskew, hJsq, hJanti, fun i j k l => ?_⟩
  exact curv_eq_of_K_eq h1 h2 h3 r1 r2 r3 (fun x y => by rw [hKeq x y, hKRJ x y]) i j k l

end Helpers

theorem main : H1 → H2 → OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1.H1 := by
  intro hCM hNeg R h1 h2 h3 hF
  rcases hCM (cmTensor R) (cmTensor_symm1 h1 h2 h3) (cmTensor_symm2 h1 h2 h3)
      (cmTensor_symm3 h1 h2 h3) (cmTensor_pde1 h1 h2 h3 hF) (cmTensor_pde2 h1 h2 h3 hF) with
    ⟨P, p1, p2, p3, p4⟩ | ⟨P, p1, p2, p3, p4⟩
  · refine Or.inl (case_A_extract h1 h2 h3 P p1 p2 p3 fun x y => ?_)
    have hev := p4 (join x y)
    rw [cmTensor_eval h1 h2 h3 x y] at hev
    have hnorm : ∑ a : Fin 32, join x y a * join x y a = ∑ i, x i * x i + ∑ i, y i * y i := by
      simp only [sum_fin32, join_castAdd, join_natAdd]
    rw [hnorm] at hev
    linarith
  · refine Or.inr (hNeg R P h1 h2 h3 p1 p2 p3 fun x y => ?_)
    have hev := p4 (join x y)
    rw [cmTensor_eval h1 h2 h3 x y] at hev
    have hnorm : ∑ a : Fin 32, join x y a * join x y a = ∑ i, x i * x i + ∑ i, y i * y i := by
      simp only [sum_fin32, join_castAdd, join_natAdd]
    rw [hnorm] at hev
    simp only [join, Kform] at hev
    linarith

end OMA.R_wp_osserman_conjecture_R2_H3_R1_H1_R1_H1_R1_H1_R1
