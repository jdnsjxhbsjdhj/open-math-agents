import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1
import Mathlib
-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R2.H2.R1.H2.R1.H2)
-- Credit: @Stratkoss
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
namespace OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
lemma dist_sq (p q : ℝ²) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
lemma inner_coord (x y : ℝ²) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring
lemma coreE_aux (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (hP1 : 1 / 2 ≤ P1) (hP1D : P1 ≤ D) (hQ1 : Q1 ≤ 1 / 2) (hQ1D : 1 - Q1 ≤ D)
    (hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2))
    (hP2 : P2 < 0) (hQ2 : Q2 < 0) (hy : 0 ≤ y)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    False := by
  have e1 : 2 * (y * (-P2)) + 1 ≤ 2 * (x * P1) := by nlinarith
  have e2 : 2 * (y * (-Q2)) + 1 ≤ 2 * ((1 - x) * (1 - Q1)) := by nlinarith
  have a0 : 0 ≤ y * (-P2) := mul_nonneg hy (by linarith)
  have g0 : 0 ≤ y * (-Q2) := mul_nonneg hy (by linarith)
  have hx0 : 0 < x := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (neg_nonneg.mpr h) (by linarith : (0 : ℝ) ≤ P1)]
  have hx1 : x < 1 := by
    by_contra h
    push Not at h
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ x - 1) (by linarith : (0 : ℝ) ≤ 1 - Q1)]
  have hy2 : 3 / 4 ≤ y ^ 2 := by
    rcases le_total x (1 / 2) with h | h
    · nlinarith [mul_nonneg hx0.le (sub_nonneg.mpr h)]
    · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - x) (sub_nonneg.mpr h)]
  have hxx : x * (1 - x) ≤ 1 / 4 := by nlinarith [sq_nonneg (x - 1 / 2)]
  have hpq : 0 < P2 * Q2 := mul_pos_of_neg_of_neg hP2 hQ2
  have hprod2 : (y * (-P2)) * (y * (-Q2)) ≤ (x * P1) * ((1 - x) * (1 - Q1)) :=
    mul_le_mul (by linarith) (by linarith) g0 (by linarith)
  have hu : 0 < P1 * (1 - Q1) := mul_pos (by linarith) (by linarith)
  have k1 : 3 / 4 * (P2 * Q2) ≤ y ^ 2 * (P2 * Q2) := mul_le_mul_of_nonneg_right hy2 hpq.le
  have k2 : x * (1 - x) * (P1 * (1 - Q1)) ≤ 1 / 4 * (P1 * (1 - Q1)) :=
    mul_le_mul_of_nonneg_right hxx hu.le
  have k3 : 3 * (P2 * Q2) ≤ P1 * (1 - Q1) := by nlinarith
  have hDD : 0 ≤ (D - 2) * D := mul_nonneg (by linarith) (by linarith)
  rcases le_total 6 (4 * P1) with h | h
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 - Q1 - 1 / 2)
      (by linarith : (0 : ℝ) ≤ 4 * P1 - 6)]
  · nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ D - (1 - Q1))
      (by linarith : (0 : ℝ) ≤ 6 - 4 * P1),
      mul_nonneg (by linarith : (0 : ℝ) ≤ P1 - 1 / 2) (by linarith : (0 : ℝ) ≤ 4 * D - 6)]
lemma coreE (D P1 P2 Q1 Q2 x y : ℝ) (hD : 2 ≤ D)
    (h1 : P1 ^ 2 + P2 ^ 2 = D ^ 2) (h2 : (Q1 - 1) ^ 2 + Q2 ^ 2 = D ^ 2)
    (h3 : (P1 - 1) ^ 2 + P2 ^ 2 ≤ D ^ 2) (h4 : Q1 ^ 2 + Q2 ^ 2 ≤ D ^ 2)
    (h5 : (P1 - Q1) ^ 2 + (P2 - Q2) ^ 2 ≤ D ^ 2)
    (r1 : 1 ≤ x ^ 2 + y ^ 2) (r2 : 1 ≤ (x - 1) ^ 2 + y ^ 2)
    (r3 : (x - P1) ^ 2 + (y - P2) ^ 2 ≤ D ^ 2) (r4 : (x - Q1) ^ 2 + (y - Q2) ^ 2 ≤ D ^ 2) :
    0 < y * P2 := by
  have hP1 : 1 / 2 ≤ P1 := by nlinarith
  have hQ1 : Q1 ≤ 1 / 2 := by nlinarith
  have hP1D : P1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg P2, mul_pos (by linarith : (0 : ℝ) < P1 - D)
      (by linarith : (0 : ℝ) < P1 + D)]
  have hQ1D : 1 - Q1 ≤ D := by
    by_contra h
    push Not at h
    nlinarith [sq_nonneg Q2, mul_pos (by linarith : (0 : ℝ) < 1 - Q1 - D)
      (by linarith : (0 : ℝ) < 1 - Q1 + D)]
  have hprod : D ^ 2 - 1 + 2 * Q1 - 2 * P1 * Q1 ≤ 2 * (P2 * Q2) := by nlinarith
  have hpq : 0 < P2 * Q2 := by
    nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ 1 / 2 - Q1) (by linarith : (0 : ℝ) ≤ P1 - 1 / 2),
      mul_nonneg (by linarith : (0 : ℝ) ≤ D - 2) (by linarith : (0 : ℝ) ≤ D)]
  by_contra hn
  push Not at hn
  rcases lt_trichotomy P2 0 with hP2 | hP2 | hP2
  · have hQ2 : Q2 < 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg (by linarith : (0 : ℝ) ≤ -P2) h]
    have hy : 0 ≤ y := by
      by_contra h
      push Not at h
      nlinarith [mul_pos_of_neg_of_neg h hP2]
    exact coreE_aux D P1 P2 Q1 Q2 x y hD h1 h2 hP1 hP1D hQ1 hQ1D hprod hP2 hQ2 hy r1 r2 r3 r4
  · rw [hP2] at hpq
    simp at hpq
  · have hQ2 : 0 < Q2 := by
      by_contra h
      push Not at h
      nlinarith [mul_nonneg hP2.le (by linarith : (0 : ℝ) ≤ -Q2)]
    have hy : y ≤ 0 := by
      by_contra h
      push Not at h
      nlinarith [mul_pos h hP2]
    exact coreE_aux D P1 (-P2) Q1 (-Q2) x (-y) hD (by linarith) (by linarith) hP1 hP1D hQ1 hQ1D
      (by linarith) (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
      (by linarith) (by linarith)
lemma side (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r r' : ℝ²) (hr : r ∈ A) (hr' : r' ∈ A)
    (hrp : r ≠ p) (hrq : r ≠ q) (hr'p : r' ≠ p) (hr'q : r' ≠ q) :
    0 < ((q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0)) *
        ((q 0 - p 0) * (r' 1 - p 1) - (q 1 - p 1) * (r' 0 - p 0)) := by
  obtain ⟨p', hp'A, hpp'⟩ := hp'
  obtain ⟨q', hq'A, hqq'⟩ := hq'
  have hle : ∀ x ∈ A, ∀ y ∈ A, dist x y ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := fun x hx y hy =>
    pow_le_pow_left₀ dist_nonneg (dist_le_diam_of_mem A.finite_toSet.isBounded hx hy) 2
  have hge : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y ^ 2 := fun x hx y hy hne =>
    one_le_pow₀ (hsep x hx y hy hne)
  have he : (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 = 1 := by
    have h := dist_sq q p
    rw [dist_comm, hpq] at h
    linarith
  obtain ⟨X, hX⟩ : ∃ X : ℝ² → ℝ, ∀ z, X z =
      (z 0 - p 0) * (q 0 - p 0) + (z 1 - p 1) * (q 1 - p 1) := ⟨_, fun _ => rfl⟩
  obtain ⟨Y, hY⟩ : ∃ Y : ℝ² → ℝ, ∀ z, Y z =
      (q 0 - p 0) * (z 1 - p 1) - (q 1 - p 1) * (z 0 - p 0) := ⟨_, fun _ => rfl⟩
  have hXY : ∀ z w : ℝ², (X z - X w) ^ 2 + (Y z - Y w) ^ 2 = dist z w ^ 2 := by
    intro z w
    rw [dist_sq, hX, hX, hY, hY]
    linear_combination ((z 0 - w 0) ^ 2 + (z 1 - w 1) ^ 2) * he
  have hXp : X p = 0 := by
    rw [hX]
    ring
  have hYp : Y p = 0 := by
    rw [hY]
    ring
  have hXq : X q = 1 := by
    rw [hX]
    linear_combination he
  have hYq : Y q = 0 := by
    rw [hY]
    ring
  have h1 : X p' ^ 2 + Y p' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' p
    rw [hXp, hYp, sub_zero, sub_zero, dist_comm, hpp'] at h
    exact h
  have h2 : (X q' - 1) ^ 2 + Y q' ^ 2 = diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' q
    rw [hXq, hYq, sub_zero, dist_comm, hqq'] at h
    exact h
  have h3 : (X p' - 1) ^ 2 + Y p' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY p' q
    rw [hXq, hYq, sub_zero] at h
    rw [h]
    exact hle p' hp'A q hq
  have h4 : X q' ^ 2 + Y q' ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    have h := hXY q' p
    rw [hXp, hYp, sub_zero, sub_zero] at h
    rw [h]
    exact hle q' hq'A p hp
  have h5 : (X p' - X q') ^ 2 + (Y p' - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
    rw [hXY]
    exact hle p' hp'A q' hq'A
  have key : ∀ z ∈ A, z ≠ p → z ≠ q → 0 < Y z * Y p' := by
    intro z hz hzp hzq
    have r1 : 1 ≤ X z ^ 2 + Y z ^ 2 := by
      have h := hXY z p
      rw [hXp, hYp, sub_zero, sub_zero] at h
      rw [h]
      exact hge z hz p hp hzp
    have r2 : 1 ≤ (X z - 1) ^ 2 + Y z ^ 2 := by
      have h := hXY z q
      rw [hXq, hYq, sub_zero] at h
      rw [h]
      exact hge z hz q hq hzq
    have r3 : (X z - X p') ^ 2 + (Y z - Y p') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz p' hp'A
    have r4 : (X z - X q') ^ 2 + (Y z - Y q') ^ 2 ≤ diam (A : Set ℝ²) ^ 2 := by
      rw [hXY]
      exact hle z hz q' hq'A
    exact coreE _ _ _ _ _ _ _ hD h1 h2 h3 h4 h5 r1 r2 r3 r4
  have k1 := key r hr hrp hrq
  have k2 := key r' hr' hr'p hr'q
  rw [← hY r, ← hY r']
  by_contra hn
  push Not at hn
  nlinarith [mul_pos k1 k2, mul_nonneg (neg_nonneg.mpr hn) (sq_nonneg (Y p'))]
lemma diam_ge_two (A : Finset ℝ²) (hcard : 65 ≤ A.card)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) : 2 ≤ diam (A : Set ℝ²) := by
  classical
  by_contra hlt
  push Not at hlt
  have hne : A.Nonempty := Finset.card_pos.mp (by omega)
  obtain ⟨a, ha⟩ := hne
  let g : ℝ² → ℤ × ℤ := fun p => (⌊2 * (p 0 - a 0)⌋, ⌊2 * (p 1 - a 1)⌋)
  have hcoord : ∀ p ∈ A, (p 0 - a 0) ^ 2 < 4 ∧ (p 1 - a 1) ^ 2 < 4 := by
    intro p hp
    have hd : dist p a < 2 :=
      (dist_le_diam_of_mem A.finite_toSet.isBounded hp ha).trans_lt hlt
    have h := dist_sq p a
    have h4 : dist p a ^ 2 < 4 := by nlinarith [dist_nonneg (x := p) (y := a)]
    constructor <;> nlinarith [sq_nonneg (p 0 - a 0), sq_nonneg (p 1 - a 1)]
  have hrange : ∀ x : ℝ, x ^ 2 < 4 → (-4 : ℤ) ≤ ⌊2 * x⌋ ∧ ⌊2 * x⌋ ≤ 3 := by
    intro x hx
    have h1 : -2 < x := by nlinarith
    have h2 : x < 2 := by nlinarith
    constructor
    · exact Int.le_floor.mpr (by push_cast; linarith)
    · exact Int.lt_add_one_iff.mp (Int.floor_lt.mpr (by push_cast; linarith))
  have hmaps : ∀ p ∈ A, g p ∈ Finset.Icc (-4 : ℤ) 3 ×ˢ Finset.Icc (-4 : ℤ) 3 := by
    intro p hp
    obtain ⟨c0, c1⟩ := hcoord p hp
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (hrange _ c0), Finset.mem_Icc.mpr (hrange _ c1)⟩
  have hinj : Set.InjOn g (A : Set ℝ²) := by
    intro p hp q hq hg
    by_contra hpq
    have hd := hsep p hp q hq hpq
    have e0 : ⌊2 * (p 0 - a 0)⌋ = ⌊2 * (q 0 - a 0)⌋ := congrArg Prod.fst hg
    have e1 : ⌊2 * (p 1 - a 1)⌋ = ⌊2 * (q 1 - a 1)⌋ := congrArg Prod.snd hg
    have a0 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e0)
    have a1 := abs_lt.mp (Int.abs_sub_lt_one_of_floor_eq_floor e1)
    have h := dist_sq p q
    have hd2 : 1 ≤ dist p q ^ 2 := one_le_pow₀ hd
    nlinarith [a0.1, a0.2, a1.1, a1.2]
  have hc := Finset.card_le_card_of_injOn g hmaps hinj
  simp at hc
  omega
lemma expose (s s' x : ℝ²) (D : ℝ) (h1 : dist s s' = D) (h2 : dist x s' ≤ D) (hx : x ≠ s) :
    (s 0 - s' 0) * (x 0 - s 0) + (s 1 - s' 1) * (x 1 - s 1) < 0 := by
  have a := dist_sq s s'
  have b := dist_sq x s'
  have c := dist_sq x s
  have hpos : 0 < dist x s := dist_pos.mpr hx
  have h3 : dist x s' ^ 2 ≤ D ^ 2 := pow_le_pow_left₀ dist_nonneg h2 2
  rw [h1] at a
  nlinarith [mul_pos hpos hpos]
lemma cone_core (a0 a1 b0 b1 z0 z1 c0 c1 : ℝ)
    (h1 : 0 < (a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0))
    (h2 : 0 < (b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0))
    (ha : c0 * a0 + c1 * a1 ≤ 0) (hb : c0 * b0 + c1 * b1 ≤ 0) :
    c0 * z0 + c1 * z1 ≤ 0 := by
  by_contra h
  push Not at h
  have hne : a0 * b1 - a1 * b0 ≠ 0 := by
    intro h0
    rw [h0, zero_mul] at h1
    exact lt_irrefl _ h1
  have hΔ : 0 < (a0 * b1 - a1 * b0) ^ 2 := by positivity
  have key : (a0 * b1 - a1 * b0) ^ 2 * (c0 * z0 + c1 * z1) =
      ((b0 * a1 - b1 * a0) * (b0 * z1 - b1 * z0)) * (c0 * a0 + c1 * a1) +
      ((a0 * b1 - a1 * b0) * (a0 * z1 - a1 * z0)) * (c0 * b0 + c1 * b1) := by ring
  have hpos := mul_pos hΔ h
  nlinarith [mul_nonneg h2.le (neg_nonneg.mpr ha), mul_nonneg h1.le (neg_nonneg.mpr hb)]
lemma expose_all (A : Finset ℝ²) (s s' : ℝ²) (hs' : s' ∈ A)
    (h : dist s s' = diam (A : Set ℝ²)) :
    ∀ x ∈ A, x ≠ s → (s 0 - s' 0) * x 0 + (s 1 - s' 1) * x 1 <
      (s 0 - s' 0) * s 0 + (s 1 - s' 1) * s 1 := by
  intro x hx hne
  have h2 := expose s s' x _ h (dist_le_diam_of_mem A.finite_toSet.isBounded hx hs') hne
  linarith
lemma left_all (A : Finset ℝ²)
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (p q : ℝ²) (hp : p ∈ A) (hq : q ∈ A) (hpq : dist p q = 1)
    (hp' : ∃ p' ∈ A, dist p p' = diam (A : Set ℝ²))
    (hq' : ∃ q' ∈ A, dist q q' = diam (A : Set ℝ²))
    (r0 : ℝ²) (hr0 : r0 ∈ A) (h0p : r0 ≠ p) (h0q : r0 ≠ q)
    (h0 : 0 < (q 0 - p 0) * (r0 1 - p 1) - (q 1 - p 1) * (r0 0 - p 0)) :
    ∀ r ∈ A, r ≠ p → r ≠ q →
      0 < (q 0 - p 0) * (r 1 - p 1) - (q 1 - p 1) * (r 0 - p 0) := by
  intro r hr hrp hrq
  have s := side A hsep hD p q hp hq hpq hp' hq' r r0 hr hr0 hrp hrq h0p h0q
  exact (pos_iff_pos_of_mul_pos s).mpr h0
lemma pred_unique (A : Finset ℝ²) (v a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A)
    (hav : a ≠ v) (hbv : b ≠ v)
    (Pa : ∀ r ∈ A, r ≠ a → r ≠ v →
      0 < (v 0 - a 0) * (r 1 - a 1) - (v 1 - a 1) * (r 0 - a 0))
    (Pb : ∀ r ∈ A, r ≠ b → r ≠ v →
      0 < (v 0 - b 0) * (r 1 - b 1) - (v 1 - b 1) * (r 0 - b 0)) : a = b := by
  by_contra hne
  have h1 := Pa b hb (Ne.symm hne) hbv
  have h2 := Pb a ha hne hav
  linarith
lemma closed_all (A O : Finset ℝ²) (hOA : O ⊆ A) (hOne : O.Nonempty)
    (hO : ∀ w ∈ O, ∃ a ∈ O, ∃ b ∈ O, a ≠ w ∧ b ≠ w ∧
      (∀ r ∈ A, r ≠ w → r ≠ a →
        0 < (a 0 - w 0) * (r 1 - w 1) - (a 1 - w 1) * (r 0 - w 0)) ∧
      (∀ r ∈ A, r ≠ b → r ≠ w →
        0 < (w 0 - b 0) * (r 1 - b 1) - (w 1 - b 1) * (r 0 - b 0)))
    (x : ℝ²) (hx : x ∈ A) (c0 c1 : ℝ)
    (hexp : ∀ y ∈ A, y ≠ x → c0 * y 0 + c1 * y 1 < c0 * x 0 + c1 * x 1) : x ∈ O := by
  by_contra hxO
  obtain ⟨w, hwO, hmax⟩ :=
    Finset.exists_max_image O (fun y : ℝ² => c0 * y 0 + c1 * y 1) hOne
  obtain ⟨a, haO, b, hbO, haw, hbw, Pa, Pb⟩ := hO w hwO
  have hxw : x ≠ w := fun h => hxO (h ▸ hwO)
  have hxa : x ≠ a := fun h => hxO (h ▸ haO)
  have hxb : x ≠ b := fun h => hxO (h ▸ hbO)
  have h1 := Pa x hx hxw hxa
  have h2 := Pb x hx hxb hxw
  have la : c0 * a 0 + c1 * a 1 ≤ c0 * w 0 + c1 * w 1 := hmax a haO
  have lb : c0 * b 0 + c1 * b 1 ≤ c0 * w 0 + c1 * w 1 := hmax b hbO
  have lw := hexp w (hOA hwO) (Ne.symm hxw)
  by_cases hab : a = b
  · rw [hab] at h1
    linarith
  · have h3 := Pa b (hOA hbO) hbw (Ne.symm hab)
    have hc := cone_core _ _ _ _ _ _ c0 c1 (mul_pos h3 h1)
      (mul_pos_of_neg_of_neg (by linarith) (by linarith)) (by linarith) (by linarith)
    linarith
lemma cycle_enum {α : Type*} (V : Finset α) (f : α → α)
    (hfV : ∀ v ∈ V, f v ∈ V) (hinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w)
    (v0 : α) (hv0 : v0 ∈ V) :
    ∃ p, 0 < p ∧ (∀ n, f^[n + p] v0 = f^[n] v0) ∧
      ∀ i < p, ∀ j < p, f^[i] v0 = f^[j] v0 → i = j := by
  classical
  have hcV : ∀ n, f^[n] v0 ∈ V := by
    intro n
    induction n with
    | zero => exact hv0
    | succ n ih =>
      rw [Function.iterate_succ_apply']
      exact hfV _ ih
  have hcancel : ∀ i k, f^[i + k] v0 = f^[i] v0 → f^[k] v0 = v0 := by
    intro i
    induction i with
    | zero =>
      intro k h
      simpa using h
    | succ i ih =>
      intro k h
      apply ih
      rw [show i + 1 + k = (i + k) + 1 by omega, Function.iterate_succ_apply',
        Function.iterate_succ_apply'] at h
      exact hinj _ (hcV _) _ (hcV _) h
  have hex : ∃ k, 0 < k ∧ f^[k] v0 = v0 := by
    obtain ⟨i, _, j, _, hne, hij⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
      (s := Finset.range (V.card + 1)) (t := V) (f := fun n => f^[n] v0) (by simp)
      (fun n _ => hcV n)
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · refine ⟨j - i, by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact hij.symm
    · refine ⟨i - j, by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact hij
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, ?_, ?_⟩
  · intro n
    rw [Function.iterate_add_apply, (Nat.find_spec hex).2]
  · intro i hi j hj h
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h' | h'
    · refine Nat.find_min hex (m := j - i) (by omega) ⟨by omega, hcancel i (j - i) ?_⟩
      rw [show i + (j - i) = j by omega]
      exact h.symm
    · refine Nat.find_min hex (m := i - j) (by omega) ⟨by omega, hcancel j (i - j) ?_⟩
      rw [show j + (i - j) = i by omega]
      exact h
lemma succ_exists_V (A V : Finset ℝ²)
    (hVA : V ⊆ A)
    (hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (v u1 u2 : ℝ²) (hv : v ∈ V) (hu1 : u1 ∈ V) (hu2 : u2 ∈ V)
    (d1 : dist v u1 = 1) (d2 : dist v u2 = 1) (hne : u1 ≠ u2) :
    ∃ a, (a = u1 ∨ a = u2) ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
  have hu1v : u1 ≠ v := by intro h; rw [h, dist_self] at d1; norm_num at d1
  have hu2v : u2 ≠ v := by intro h; rw [h, dist_self] at d2; norm_num at d2
  have s := side A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 u2
    (hVA hu2) (hVA hu2) hu2v (Ne.symm hne) hu2v (Ne.symm hne)
  rcases lt_trichotomy ((u1 0 - v 0) * (u2 1 - v 1) - (u1 1 - v 1) * (u2 0 - v 0)) 0 with
    h | h | h
  · exact ⟨u2, Or.inr rfl,
      left_all A hsep hD v u2 (hVA hv) (hVA hu2) d2 (hWV v hv) (hWV u2 hu2) u1 (hVA hu1) hu1v hne
        (by linarith)⟩
  · rw [h] at s; simp at s
  · exact ⟨u1, Or.inl rfl,
      left_all A hsep hD v u1 (hVA hv) (hVA hu1) d1 (hWV v hv) (hWV u1 hu1) u2 (hVA hu2) hu2v
        (Ne.symm hne) h⟩
lemma rim_cycle_V (A V : Finset ℝ²)
    (hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²))
    (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (hD : 2 ≤ diam (A : Set ℝ²))
    (hVne : V.Nonempty)
    (htwo : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card) :
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (Finset.range V.card).image c = V ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < (c (i + 1) 0 - c i 0) * (r 1 - c i 1) - (c (i + 1) 1 - c i 1) * (r 0 - c i 0) := by
  classical
  have hVA : V ⊆ A := fun x hx => ((hV x).mp hx).1
  have hWV : ∀ v ∈ V, ∃ v' ∈ A, dist v v' = diam (A : Set ℝ²) := fun v hv => ((hV v).mp hv).2
  have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
    intro x y h e; rw [e, dist_self] at h; norm_num at h
  have hsp : ∀ v ∈ V, ∃ a ∈ V, dist v a = 1 ∧ ∀ r ∈ A, r ≠ v → r ≠ a →
      0 < (a 0 - v 0) * (r 1 - v 1) - (a 1 - v 1) * (r 0 - v 0) := by
    intro v hv
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v hv))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    obtain ⟨a, ha, Pa⟩ := succ_exists_V A V hVA hWV hsep hD v u1 u2 hv hu1V hu2V d1 d2 hne
    rcases ha with rfl | rfl
    · exact ⟨a, hu1V, d1, Pa⟩
    · exact ⟨a, hu2V, d2, Pa⟩
  choose! f hfV hf1 hfP using hsp
  have hfinj : ∀ v ∈ V, ∀ w ∈ V, f v = f w → v = w := by
    intro v hv w hw e
    have Pw := hfP w hw; have dw := hf1 w hw
    rw [← e] at Pw dw
    exact pred_unique A (f v) v w (hVA hv) (hVA hw) (hne1 _ _ (hf1 v hv)) (hne1 _ _ dw)
      (hfP v hv) Pw
  obtain ⟨v0, hv0⟩ := hVne
  have hV3 : 3 ≤ V.card := by
    obtain ⟨u1, hu1, u2, hu2, hne⟩ := Finset.one_lt_card.mp (lt_of_lt_of_le (by omega) (htwo v0 hv0))
    obtain ⟨hu1V, d1⟩ := Finset.mem_filter.mp hu1
    obtain ⟨hu2V, d2⟩ := Finset.mem_filter.mp hu2
    have hsub : ({v0, u1, u2} : Finset ℝ²) ⊆ V := by
      intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl | rfl <;> assumption
    have hc : ({v0, u1, u2} : Finset ℝ²).card = 3 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hne]
      · simp [hne1 _ _ d1, hne1 _ _ d2]
    exact hc ▸ Finset.card_le_card hsub
  obtain ⟨p, hp0, hper, hinj⟩ := cycle_enum V f hfV hfinj v0 hv0
  let c : ℕ → ℝ² := fun n => f^[n] v0
  have hcper : ∀ n, c (n + p) = c n := fun n => hper n
  have hcs : ∀ n, c (n + 1) = f (c n) := fun n => Function.iterate_succ_apply' f n v0
  have hcV : ∀ n, c n ∈ V := by
    intro n; induction n with
    | zero => exact hv0
    | succ n ih => rw [hcs]; exact hfV _ ih
  have hcmod : ∀ n, c n = c (n % p) := by
    have key : ∀ t m, c (m + t * p) = c m := by
      intro t; induction t with
      | zero => intro m; simp
      | succ t ih => intro m; rw [show m + (t + 1) * p = (m + t * p) + p by ring, hcper, ih]
    intro n; have h := key (n / p) (n % p); rw [Nat.mod_add_div'] at h; exact h
  have hcO : ∀ n, c n ∈ (Finset.range p).image c := fun n => by
    rw [hcmod n]; exact Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt _ hp0))
  have hOV : (Finset.range p).image c ⊆ V := by
    intro x hx; obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx; exact hcV i
  have hprev : ∀ i, f (c (i + (p - 1))) = c i := fun i => by
    rw [← hcs, show i + (p - 1) + 1 = i + p by omega, hcper]
  have hVO : V ⊆ (Finset.range p).image c := by
    intro v hv
    obtain ⟨v', hv'A, hvv'⟩ := hWV v hv
    refine closed_all A _ (hOV.trans hVA) ⟨c 0, hcO 0⟩ ?_ v (hVA hv) _ _
      (expose_all A v v' hv'A hvv')
    intro w hw
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
    refine ⟨c (i + 1), hcO _, c (i + (p - 1)), hcO _, ?_, ?_, ?_, ?_⟩
    · rw [hcs]; exact Ne.symm (hne1 _ _ (hf1 _ (hcV i)))
    · have h := hf1 _ (hcV (i + (p - 1))); rw [hprev] at h; exact hne1 _ _ h
    · rw [hcs]; exact hfP _ (hcV i)
    · have h := hfP _ (hcV (i + (p - 1))); rw [hprev] at h; exact h
  have hOeq : (Finset.range p).image c = V := Finset.Subset.antisymm hOV hVO
  have hcard : V.card = p := by
    rw [← hOeq, Finset.card_image_of_injOn, Finset.card_range]
    exact fun i hi j hj h => hinj i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj) h
  refine ⟨hV3, c, ?_, ?_, ?_, ?_⟩
  · intro i; rw [hcard]; exact hper i
  · intro i hi j hj h; rw [hcard] at hi hj; exact hinj i hi j hj h
  · rw [hcard]; exact hOeq
  · intro i; rw [hcs]; exact ⟨hf1 _ (hcV i), hfP _ (hcV i)⟩
end OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds rawStar mem_rawStar sigma_val
  rawStar_wrap_iff det2 asComplex asComplex_norm
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V succ_exists_V diam_ge_two)
namespace Most
abbrev Sep (C : Finset ℝ²) : Prop := ∀ p ∈ C, ∀ q ∈ C, p ≠ q → 1 ≤ dist p q
noncomputable abbrev mapa (C : Finset ℝ²) (h : Sep C) : CombMap C (contactDarts C) :=
  NonCrossing.toCombMap (H1Planar.contactDarts_nonCrossing h)
theorem reach_V (A V I : Finset ℝ²)
    (hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1)
    (s : ℝ² → ℝ² → ℝ) (h0 : ∀ p q, 0 ≤ s p q ∧ s p q = s q p)
    (h1 : ∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V))
    (h2 : ∀ p ∈ I, ∑ q ∈ A, s p q • (p - q) = 0) (p0 : ℝ²) (hp0 : p0 ∈ I) :
    ∃ v ∈ V, Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0 v := by
  classical
  by_contra hno
  push Not at hno
  let W := A.filter (Relation.ReflTransGen (fun x y => x ∈ A ∧ y ∈ A ∧ dist x y = 1) p0)
  have hWI : ∀ p ∈ W, p ∈ I := by
    intro p hp
    obtain ⟨hpA, hr⟩ := Finset.mem_filter.mp hp
    refine (hI p).mpr ⟨hpA, fun h => hno p h hr, ?_⟩
    rcases Relation.ReflTransGen.cases_tail hr with h | ⟨b, _, hb, _, hd⟩
    · rw [h]; exact ((hI p0).mp hp0).2.2
    · exact ⟨b, hb, by rwa [dist_comm]⟩
  have hcl : ∀ p ∈ W, ∀ q ∈ A, s p q ≠ 0 → q ∈ W := by
    intro p hp q hq hs
    obtain ⟨hpA, hr⟩ := Finset.mem_filter.mp hp
    exact Finset.mem_filter.mpr ⟨hq, hr.tail ⟨hpA, hq, ((h1 p hpA q hq).mp hs).1⟩⟩
  have e1 : ∑ p ∈ W, ∑ q ∈ W, s p q * ⟪p, p - q⟫_ℝ = 0 := by
    refine Finset.sum_eq_zero fun p hp => ?_
    have h := congrArg (fun x => ⟪p, x⟫_ℝ) (h2 p (hWI p hp))
    simp only [inner_sum, inner_smul_right, inner_zero_right] at h
    rw [← h]
    refine Finset.sum_subset (Finset.filter_subset _ _) fun q hq hqW => ?_
    have : s p q = 0 := by by_contra hs; exact hqW (hcl p hp q hq hs)
    rw [this, zero_mul]
  have e2 : ∑ p ∈ W, ∑ q ∈ W, s p q * ⟪q, q - p⟫_ℝ = 0 := by
    rw [Finset.sum_comm, ← e1]
    exact Finset.sum_congr rfl fun p _ => Finset.sum_congr rfl fun q _ => by rw [(h0 q p).2]
  have e3 : ∑ p ∈ W, ∑ q ∈ W, s p q * ‖p - q‖ ^ 2 = 0 := by
    rw [← add_zero (0 : ℝ)]
    nth_rw 1 [← e1]
    rw [← e2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun p _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [← mul_add, ← real_inner_self_eq_norm_sq, inner_sub_left]
    congr 1
    rw [← neg_sub p q, inner_neg_right]
    ring
  obtain ⟨hA, hnV, q, hq, hd⟩ := (hI p0).mp hp0
  have hs : s p0 q ≠ 0 := (h1 p0 hA q hq).mpr ⟨hd, Or.inl hnV⟩
  have hW0 : p0 ∈ W := Finset.mem_filter.mpr ⟨hA, .refl⟩
  have hnn : ∀ p q, 0 ≤ s p q * ‖p - q‖ ^ 2 := fun p q => mul_nonneg (h0 p q).1 (sq_nonneg _)
  have h := (Finset.sum_eq_zero_iff_of_nonneg fun p _ => Finset.sum_nonneg fun q _ => hnn p q).mp
    e3 p0 hW0
  have h' := (Finset.sum_eq_zero_iff_of_nonneg fun q _ => hnn p0 q).mp h q (hcl p0 hW0 q hq hs)
  rw [← dist_eq_norm, hd] at h'
  exact hs (by simpa using h')
structure Sit (A V I C : Finset ℝ²) : Prop where
  hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²)
  hI : ∀ x, x ∈ I ↔ x ∈ A ∧ x ∉ V ∧ ∃ q ∈ A, dist x q = 1
  hC : ∀ x, x ∈ C ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = 1
  sep : Sep A
  two_le : 2 ≤ diam (A : Set ℝ²)
  ne : V.Nonempty
  deg : ∀ v ∈ V, 2 ≤ (V.filter (fun u => dist v u = 1)).card
  napeti : ∃ s : ℝ² → ℝ² → ℝ, (∀ p q, 0 ≤ s p q ∧ s p q = s q p) ∧
    (∀ p ∈ A, ∀ q ∈ A, s p q ≠ 0 ↔ dist p q = 1 ∧ (p ∉ V ∨ q ∉ V)) ∧
    ∀ p ∈ I, ∑ q ∈ A, s p q • (p - q) = 0
variable {A V I C : Finset ℝ²}
theorem Sit.sepC (h : Sit A V I C) : Sep C :=
  fun p hp q hq => h.sep p ((h.hC p).mp hp).1 q ((h.hC q).mp hq).1
theorem Sit.mem_darts (h : Sit A V I C) (z : ℝ² × ℝ²) :
    z ∈ contactDarts C ↔ z.1 ∈ A ∧ z.2 ∈ A ∧ dist z.1 z.2 = 1 := by
  obtain ⟨p, q⟩ := z
  rw [H1Planar.mem_contactDarts, h.hC, h.hC]
  exact ⟨fun ⟨a, b, c⟩ => ⟨a.1, b.1, c⟩,
    fun ⟨a, b, c⟩ => ⟨⟨a, q, b, c⟩, ⟨b, p, a, by rwa [dist_comm]⟩, c⟩⟩
theorem Sit.VC (h : Sit A V I C) (v : ℝ²) (hv : v ∈ V) : v ∈ C := by
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (lt_of_lt_of_le two_pos (h.deg v hv))
  obtain ⟨hu, hd⟩ := Finset.mem_filter.mp hu
  exact (h.hC v).mpr ⟨((h.hV v).mp hv).1, u, ((h.hV u).mp hu).1, hd⟩
theorem Sit.connected (h : Sit A V I C) : GraphConnected C (contactDarts C) := by
  obtain ⟨-, c, -, -, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hcV : ∀ n < V.card, c n ∈ V := fun n hn => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr hn)
    rwa [himg] at this
  have sym : ∀ x y, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) x y →
      Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) y x := by
    intro x y hxy
    induction hxy with
    | refl => exact .refl
    | tail _ hab ih =>
      rw [h.mem_darts] at hab
      exact .head ((h.mem_darts _).mpr ⟨hab.2.1, hab.1, by rw [dist_comm]; exact hab.2.2⟩) ih
  have hcr : ∀ n < V.card, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) (c 0) (c n) := by
    intro n
    induction n with
    | zero => exact fun _ => .refl
    | succ n ih =>
      intro hn
      refine (ih (by omega)).tail ((h.mem_darts _).mpr ⟨?_, ?_, (hstep n).1⟩)
      · exact ((h.hV _).mp (hcV n (by omega))).1
      · exact ((h.hV _).mp (hcV _ hn)).1
  have hVr : ∀ v ∈ V, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) (c 0) v := by
    intro v hv
    rw [← himg] at hv
    obtain ⟨n, hn, rfl⟩ := Finset.mem_image.mp hv
    exact hcr n (Finset.mem_range.mp hn)
  have hall : ∀ x ∈ C, Relation.ReflTransGen (fun x y => (x, y) ∈ contactDarts C) x (c 0) := by
    intro x hx
    by_cases hxV : x ∈ V
    · exact sym _ _ (hVr x hxV)
    · obtain ⟨s, h0, h1, h2⟩ := h.napeti
      have hx' := (h.hC x).mp hx
      obtain ⟨v, hv, hr⟩ := reach_V A V I h.hI s h0 h1 h2 x ((h.hI x).mpr ⟨hx'.1, hxV, hx'.2⟩)
      exact (Relation.ReflTransGen.mono (fun a b hab => (h.mem_darts (a, b)).mpr hab) _ _ hr).trans (sym _ _ (hVr v hv))
  exact fun u hu v hv => (hall u hu).trans (sym _ _ (hall v hv))
theorem Sit.card_C (h : Sit A V I C) : C.card = V.card + I.card := by
  classical
  have hd : Disjoint V I := Finset.disjoint_left.mpr fun x hx hi => ((h.hI x).mp hi).2.1 hx
  rw [← Finset.card_union_of_disjoint hd]
  congr 1
  ext x
  rw [Finset.mem_union, h.hI]
  refine ⟨fun hx => ?_, fun hx => ?_⟩
  · by_cases hxV : x ∈ V
    · exact .inl hxV
    · have := (h.hC x).mp hx
      exact .inr ⟨this.1, hxV, this.2⟩
  · rcases hx with hx | hx
    · exact h.VC x hx
    · exact (h.hC x).mpr ⟨hx.1, hx.2.2⟩
section Uhly
variable {E : Finset (ℝ² × ℝ²)} (hE : NonCrossing C E)
noncomputable def uhel (d : {z // z ∈ E}) : ℝ :=
  dartGap d.1 (CombMap.sigma (NonCrossing.toCombMap hE) d).1
theorem uhel_pos (d : {z // z ∈ E}) : 0 < uhel hE d := (dartGap_bounds _ _).1
end Uhly
theorem souradnice {p q : ℝ²} (h : dist p q = 1) :
    q 0 - p 0 = cos (dartArg (p, q)) ∧ q 1 - p 1 = sin (dartArg (p, q)) := by
  have hn : ‖asComplex (q - p)‖ = 1 := by rw [asComplex_norm, ← dist_eq_norm, dist_comm, h]
  have hc := Complex.norm_mul_cos_arg (asComplex (q - p))
  have hs := Complex.norm_mul_sin_arg (asComplex (q - p))
  rw [hn, one_mul] at hc hs
  exact ⟨hc.symm, hs.symm⟩
theorem cos_gap (a b : ℝ² × ℝ²) : cos (dartGap a b) = cos (dartArg b - dartArg a) ∧
    sin (dartGap a b) = sin (dartArg b - dartArg a) := by
  unfold dartGap
  split_ifs <;> simp
section Sten
variable (hsep : Sep C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
noncomputable abbrev uh (d : {z // z ∈ contactDarts C}) : ℝ :=
  uhel (H1Planar.contactDarts_nonCrossing hsep) d
end Sten
end Most
end
section
open EuclideanGeometry
open scoped InnerProductSpace
namespace Pasy
section obecne
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
theorem posun {p : ℕ → F} {n : F} {k : ℕ} (h : ∀ i < k, √3 / 2 < ⟪p (i + 1) - p i, n⟫_ℝ)
    {i j : ℕ} (hij : i < j) (hj : j ≤ k) : ((j - i : ℕ) : ℝ) * (√3 / 2) < ⟪p j - p i, n⟫_ℝ := by
  induction j, hij using Nat.le_induction with
  | base => simpa using h i (by omega)
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    rw [← sub_add_sub_cancel (p (j + 1)) (p j) (p i), inner_add_left,
      show j + 1 - i = (j - i) + 1 by omega]
    push_cast; linarith
omit [InnerProductSpace ℝ F] in
theorem delka {p : ℕ → F} {k : ℕ} (h : ∀ i < k, ‖p (i + 1) - p i‖ = 1)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : ‖p j - p i‖ ≤ ((j - i : ℕ) : ℝ) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := h j (by omega)
    have h3 := norm_add_le (p (j + 1) - p j) (p j - p i)
    rw [sub_add_sub_cancel] at h3
    rw [show j + 1 - i = (j - i) + 1 by omega]
    push_cast; linarith
theorem kuzel {p : ℕ → F} {n : F} {k : ℕ} (h1 : ∀ i < k, ‖p (i + 1) - p i‖ = 1)
    (h : ∀ i < k, √3 / 2 < ⟪p (i + 1) - p i, n⟫_ℝ) {i j : ℕ} (hij : i < j) (hj : j ≤ k) :
    √3 / 2 * ‖p j - p i‖ < ⟪p j - p i, n⟫_ℝ := by
  have := mul_le_mul_of_nonneg_right (delka h1 hij.le hj) (by positivity : 0 ≤ √3 / 2)
  linarith [posun h hij hj]
theorem kuzely_disjunktni {n n' v : F} (hn : ‖n‖ = 1) (hn' : ‖n'‖ = 1)
    (h : |⟪n, n'⟫_ℝ| ≤ 1 / 2) (h1 : √3 / 2 * ‖v‖ < |⟪v, n⟫_ℝ|) (h2 : √3 / 2 * ‖v‖ < |⟪v, n'⟫_ℝ|) :
    False := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  set V := ‖v‖ ^ 2 with hV
  have vv : ⟪v, v⟫_ℝ = V := real_inner_self_eq_norm_sq v
  have sq : ∀ m : F, √3 / 2 * ‖v‖ < |⟪v, m⟫_ℝ| → 3 / 4 * V < ⟪v, m⟫_ℝ ^ 2 := by
    intro m hm
    have := pow_lt_pow_left₀ hm (by positivity) two_ne_zero
    rw [sq_abs, mul_pow, div_pow, h3] at this
    linarith
  have a1 := sq n h1
  have b1 := sq n' h2
  have le : ∀ m : F, ‖m‖ = 1 → ⟪v, m⟫_ℝ ^ 2 ≤ V := by
    intro m hm
    have := abs_real_inner_le_norm v m
    rw [hm, mul_one] at this
    rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) this 2
  have a2 := le n hn
  have b2 := le n' hn'
  have hV0 : 0 < V := by nlinarith [sq_nonneg ‖v‖]
  have cs := real_inner_mul_inner_self_le (V • n - ⟪v, n⟫_ℝ • v) (V • n' - ⟪v, n'⟫_ℝ • v)
  have e : ∀ m m' : F, ⟪V • m - ⟪v, m⟫_ℝ • v, V • m' - ⟪v, m'⟫_ℝ • v⟫_ℝ =
      V * (V * ⟪m, m'⟫_ℝ - ⟪v, m⟫_ℝ * ⟪v, m'⟫_ℝ) := by
    intro m m'
    simp only [inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right, vv,
      real_inner_comm v m]
    ring
  rw [e, e, e, real_inner_self_eq_norm_sq n, real_inner_self_eq_norm_sq n', hn, hn'] at cs
  generalize ⟪v, n⟫_ℝ = a at *
  generalize ⟪v, n'⟫_ℝ = b at *
  generalize ⟪n, n'⟫_ℝ = t at *
  have c1 : (V * t - a * b) ^ 2 ≤ (V - a ^ 2) * (V - b ^ 2) := by
    have : V ^ 2 * (V * t - a * b) ^ 2 ≤ V ^ 2 * ((V - a ^ 2) * (V - b ^ 2)) := by nlinarith
    exact le_of_mul_le_mul_left this (by positivity)
  have c2 : (V - a ^ 2) * (V - b ^ 2) < (V / 4) ^ 2 := by nlinarith
  have c3 : |V * t - a * b| < V / 4 := by
    rw [← abs_of_pos (by positivity : 0 < V / 4)]; exact sq_lt_sq.mp (c1.trans_lt c2)
  have c4 : 3 / 4 * V < |a * b| := by
    rw [← abs_of_pos (by positivity : 0 < 3 / 4 * V)]; exact sq_lt_sq.mp (by nlinarith)
  have c5 : |V * t| ≤ V / 2 := by
    rw [abs_mul, abs_of_pos hV0]; nlinarith
  have := abs_sub_abs_le_abs_sub (a * b) (V * t)
  rw [abs_sub_comm] at this
  linarith
end obecne
structure JePas (p : ℕ → ℝ²) (e n : ℝ²) (k : ℕ) : Prop where
  e1 : ‖e‖ = 1
  n1 : ‖n‖ = 1
  en : ⟪e, n⟫_ℝ = 0
  krok : ∀ i < k, ‖p (i + 1) - p i‖ = 1
  uhel : ∀ i < k, |⟪p (i + 1) - p i, e⟫_ℝ| < 1 / 2
  vpred : ∀ i < k, 0 < ⟪p (i + 1) - p i, n⟫_ℝ
theorem ic (v w : ℝ²) : ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
theorem nc (v : ℝ²) : ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
  rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
theorem rozklad {e n : ℝ²} (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫_ℝ = 0) (v w : ℝ²) :
    ⟪v, w⟫_ℝ = ⟪v, e⟫_ℝ * ⟪w, e⟫_ℝ + ⟪v, n⟫_ℝ * ⟪w, n⟫_ℝ := by
  rw [nc] at he hn
  simp only [ic] at *
  have h0 : n 0 ^ 2 = e 1 ^ 2 := by
    linear_combination (e 0 * n 0 - e 1 * n 1) * hen - (n 0 ^ 2) * he + (e 1 ^ 2) * hn
  have h1 : n 1 ^ 2 = e 0 ^ 2 := by linarith
  have h2 : e 0 * e 1 + n 0 * n 1 = 0 := by
    linear_combination (e 0 * n 1 + e 1 * n 0) * hen - (n 0 * n 1) * he - (e 0 * e 1) * hn
  linear_combination (-(v 0 * w 0)) * (he + h0) - (v 1 * w 1) * (he + h1) - (v 0 * w 1 + v 1 * w 0) * h2
variable {p p' : ℕ → ℝ²} {e n e' n' : ℝ²} {k k' : ℕ}
theorem JePas.slozka (h : JePas p e n k) {i : ℕ} (hi : i < k) :
    √3 / 2 < ⟪p (i + 1) - p i, n⟫_ℝ := by
  have r := rozklad h.e1 h.n1 h.en (p (i + 1) - p i) (p (i + 1) - p i)
  rw [real_inner_self_eq_norm_sq, h.krok i hi] at r
  have hu := sq_lt_sq' (by linarith [(abs_lt.mp (h.uhel i hi)).1]) (abs_lt.mp (h.uhel i hi)).2
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  refine lt_of_pow_lt_pow_left₀ 2 (h.vpred i hi).le ?_
  rw [div_pow, h3]; nlinarith
theorem JePas.injektivni (h : JePas p e n k) {i j : ℕ} (hi : i ≤ k) (hj : j ≤ k)
    (hij : p i = p j) : i = j := by
  rcases lt_trichotomy i j with l | l | l
  · have := posun (fun _ => h.slozka) l hj
    rw [hij, sub_self, inner_zero_left] at this
    exact absurd this (not_lt.mpr (by positivity))
  · exact l
  · have := posun (fun _ => h.slozka) l hi
    rw [hij, sub_self, inner_zero_left] at this
    exact absurd this (not_lt.mpr (by positivity))
theorem JePas.pocet_le (h : JePas p e n k) {D : ℝ} (hD : dist (p k) (p 0) ≤ D) :
    (k : ℝ) ≤ 2 * D / √3 := by
  have h3 : 0 < √3 := by positivity
  rw [le_div_iff₀ h3]
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have := dist_nonneg.trans hD; norm_num; exact this
  have h1 := posun (fun _ => h.slozka) hk le_rfl
  have h2 := real_inner_le_norm (p k - p 0) n
  rw [h.n1, mul_one, ← dist_eq_norm] at h2
  rw [Nat.sub_zero] at h1
  linarith
structure Spolecny (p : ℕ → ℝ²) (e : ℝ²) (p' : ℕ → ℝ²) (e' : ℝ²) (i i' : ℕ) : Prop where
  s1 : p (i + 1) - p i = e' ∨ p (i + 1) - p i = -e'
  s2 : p' (i' + 1) - p' i' = e ∨ p' (i' + 1) - p' i' = -e
  stred : p i + p (i + 1) + e = p' i' + p' (i' + 1) + e'
theorem JePas.stejny (h : JePas p e n k) {i j : ℕ} (hi : i < k) (hj : j < k)
    (h1 : p (i + 1) - p i = e' ∨ p (i + 1) - p i = -e')
    (h2 : p (j + 1) - p j = e' ∨ p (j + 1) - p j = -e') : p (i + 1) - p i = p (j + 1) - p j := by
  have a := h.vpred i hi
  have b := h.vpred j hj
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1] at a ⊢ <;> rw [h2] at b ⊢ <;>
    rw [inner_neg_left] at * <;> linarith
theorem nejvys_jeden (h : JePas p e n k) (h' : JePas p' e' n' k') {i j i' j' : ℕ}
    (hi : i < k) (hj : j < k) (hi' : i' < k') (hj' : j' < k')
    (R : Spolecny p e p' e' i i') (Q : Spolecny p e p' e' j j') : i = j ∧ i' = j' := by
  have e1 := h.stejny hi hj R.s1 Q.s1
  have e2 := h'.stejny hi' hj' R.s2 Q.s2
  have hv : p j - p i = p' j' - p' i' := by
    have a := R.stred
    have b := Q.stred
    ext t
    have a := congrArg (fun v : ℝ² => v t) a
    have b := congrArg (fun v : ℝ² => v t) b
    have e1 := congrArg (fun v : ℝ² => v t) e1
    have e2 := congrArg (fun v : ℝ² => v t) e2
    simp only [PiLp.add_apply, PiLp.sub_apply] at *
    linarith
  have hee : |⟪e, e'⟫_ℝ| < 1 / 2 := by
    have := h.uhel i hi
    rcases R.s1 with s | s <;> rw [s] at this
    · rwa [real_inner_comm]
    · rwa [inner_neg_left, abs_neg, real_inner_comm] at this
  have hnn : |⟪n, n'⟫_ℝ| ≤ 1 / 2 := by
    have r1 := rozklad h.e1 h.n1 h.en e' n'
    have r2 := rozklad h.e1 h.n1 h.en e' e'
    have r3 := rozklad h.e1 h.n1 h.en n' n'
    rw [h'.en] at r1
    rw [real_inner_self_eq_norm_sq, h'.e1] at r2
    rw [real_inner_self_eq_norm_sq, h'.n1] at r3
    rw [real_inner_comm] at hee ⊢
    have : ⟪n', n⟫_ℝ ^ 2 = ⟪e', e⟫_ℝ ^ 2 := by
      generalize ⟪e', e⟫_ℝ = a at *
      generalize ⟪n', n⟫_ℝ = d at *
      generalize ⟪e', n⟫_ℝ = b at *
      generalize ⟪n', e⟫_ℝ = c at *
      linear_combination (d ^ 2) * r2 - (a ^ 2) * r3 + (a * c - b * d) * r1
    exact (sq_eq_sq_iff_abs_eq_abs _ _ |>.mp this).trans_le hee.le
  have kon : ∀ {q : ℕ → ℝ²} {f m : ℝ²} {l a b : ℕ}, JePas q f m l → a < l → b < l → a ≠ b →
      √3 / 2 * ‖q b - q a‖ < |⟪q b - q a, m⟫_ℝ| := by
    intro q f m l a b hq ha hb hab
    rcases lt_or_gt_of_ne hab with c | c
    · exact (kuzel hq.krok (fun _ => hq.slozka) c hb.le).trans_le (le_abs_self _)
    · rw [norm_sub_rev, ← abs_neg, ← inner_neg_left, neg_sub]
      exact (kuzel hq.krok (fun _ => hq.slozka) c ha.le).trans_le (le_abs_self _)
  by_cases hij : i = j
  · subst hij
    rw [sub_self, eq_comm, sub_eq_zero] at hv
    exact ⟨rfl, (h'.injektivni hj'.le hi'.le hv).symm⟩
  by_cases hij' : i' = j'
  · subst hij'
    rw [sub_self, sub_eq_zero] at hv
    exact ⟨(h.injektivni hj.le hi.le hv).symm, rfl⟩
  have c1 := kon h hi hj hij
  have c2 := kon h' hi' hj' hij'
  rw [← hv] at c2
  exact (kuzely_disjunktni h.n1 h'.n1 hnn c1 c2).elim
end Pasy
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {C : Finset ℝ²}
theorem kosoctverec (hsep : Sep C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {a b c d : ℝ²} (ha : a ∈ C) (hb : b ∈ C) (hc : c ∈ C) (hd : d ∈ C) (h1 : dist a b = 1)
    (h2 : dist b c = 1) (h3 : dist c d = 1) (h4 : dist d a = 1) (hac : a ≠ c) (hbd : b ≠ d) :
    d - c = -(b - a) ∧ |⟪b - a, c - b⟫_ℝ| < 1 / 2 := by
  have far : ∀ {p q r : ℝ²}, p ∈ C → q ∈ C → r ∈ C → dist p q = 1 → dist q r = 1 → p ≠ r →
      1 < dist p r ^ 2 := by
    intro p q r hp hq hr e1 e2 hne
    have := lt_of_le_of_ne (hsep p hp r hr hne) fun h => htri ⟨p, hp, q, hq, r, hr, e1, e2, h.symm⟩
    nlinarith
  have f1 := far ha hb hc h1 h2 hac
  have f2 := far hb hc hd h2 h3 hbd
  have sq : ∀ p q : ℝ², dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
    intro p q
    rw [EuclideanSpace.dist_eq, sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
      Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  have g1 := sq a b; have g2 := sq b c; have g3 := sq c d; have g4 := sq d a
  rw [h1] at g1; rw [h2] at g2; rw [h3] at g3; rw [h4] at g4
  rw [sq] at f1 f2
  have o1 : (b 0 + d 0 - a 0 - c 0) * (c 0 - a 0) + (b 1 + d 1 - a 1 - c 1) * (c 1 - a 1) = 0 := by
    linear_combination -(g1 - g2 - g3 + g4) / 2
  have o2 : (b 0 + d 0 - a 0 - c 0) * (d 0 - b 0) + (b 1 + d 1 - a 1 - c 1) * (d 1 - b 1) = 0 := by
    linear_combination (g1 + g2 - g3 - g4) / 2
  have o3 : (c 0 - a 0) * (d 0 - b 0) + (c 1 - a 1) * (d 1 - b 1) = 0 := by
    linear_combination (g1 - g2 + g3 - g4) / 2
  have D : (c 0 - a 0) * (d 1 - b 1) - (c 1 - a 1) * (d 0 - b 0) ≠ 0 := by
    intro h0
    have : ((a 0 - c 0) ^ 2 + (a 1 - c 1) ^ 2) * ((b 0 - d 0) ^ 2 + (b 1 - d 1) ^ 2) = 0 := by
      linear_combination ((c 0 - a 0) * (d 0 - b 0) + (c 1 - a 1) * (d 1 - b 1)) * o3 +
        ((c 0 - a 0) * (d 1 - b 1) - (c 1 - a 1) * (d 0 - b 0)) * h0
    nlinarith
  have w0 : b 0 + d 0 - a 0 - c 0 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right D
    linear_combination (d 1 - b 1) * o1 - (c 1 - a 1) * o2
  have w1 : b 1 + d 1 - a 1 - c 1 = 0 := by
    refine (mul_eq_zero.mp ?_).resolve_right D
    linear_combination (c 0 - a 0) * o2 - (d 0 - b 0) * o1
  constructor
  · ext i; fin_cases i <;> simp <;> linarith
  · rw [Pasy.ic, abs_lt]
    simp only [PiLp.sub_apply]
    have e0 : d 0 = a 0 + c 0 - b 0 := by linarith
    have e1 : d 1 = a 1 + c 1 - b 1 := by linarith
    rw [e0, e1] at f2
    constructor <;> nlinarith
theorem orbita4 {α : Type*} [Fintype α] (f : Equiv.Perm α) (x : α) (h : (orbitOf f x).card = 4) :
    f (f (f (f x))) = x ∧
      ∀ y, f.SameCycle x y → y = x ∨ y = f x ∨ y = f (f x) ∨ x = f y := by
  classical
  have hx : f x ≠ x := by
    intro hf
    have : orbitOf f x ⊆ {x} := fun y hy => by
      rw [H1Planar.mem_orbitOf_iff] at hy
      exact Finset.mem_singleton.mpr (hy.eq_of_left hf).symm
    have := Finset.card_le_card this
    rw [h, Finset.card_singleton] at this
    omega
  have hs : (f.cycleOf x).support.card = 4 := by
    rw [← h]
    refine congrArg _ (Finset.ext fun y => ?_)
    rw [Equiv.Perm.mem_support_cycleOf_iff' hx, H1Planar.mem_orbitOf_iff]
  have h4 : f (f (f (f x))) = x := by
    have := Equiv.Perm.pow_mod_card_support_cycleOf_self_apply f 4 x
    rw [hs] at this
    exact this.symm
  refine ⟨h4, fun y hy => ?_⟩
  obtain ⟨i, hi, rfl⟩ := hy.exists_pow_eq_of_mem_support (Equiv.Perm.mem_support.mpr hx)
  rw [hs] at hi
  interval_cases i
  exacts [.inl rfl, .inr (.inl rfl), .inr (.inr (.inl rfl)), .inr (.inr (.inr h4.symm))]
section Mapa
variable (hsep : Sep C)
def vek (d : {z // z ∈ contactDarts C}) : ℝ² := d.1.2 - d.1.1
def A3h (O : Finset {z // z ∈ contactDarts C}) : Prop :=
  ∀ d, CombMap.sigma (mapa C hsep) d ∉ O → uh hsep d ≤ π
def Kosy (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) : Prop :=
  d ∉ O ∧ (orbitOf (CombMap.phi (mapa C hsep)) d).card = 4
theorem phi1 (d : {z // z ∈ contactDarts C}) : (CombMap.phi (mapa C hsep) d).1.1 = d.1.2 :=
  CombMap.sigma_fst (mapa C hsep) (CombMap.alpha (mapa C hsep) d)
theorem vek_alpha (d : {z // z ∈ contactDarts C}) :
    vek (CombMap.alpha (mapa C hsep) d) = -vek d := (neg_sub _ _).symm
variable {hsep} {O : Finset {z // z ∈ contactDarts C}}
theorem phi_mem (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (d : {z // z ∈ contactDarts C}) :
    CombMap.phi (mapa C hsep) d ∈ O ↔ d ∈ O := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO
  rw [H1Planar.mem_orbitOf_iff, H1Planar.mem_orbitOf_iff, Equiv.Perm.sameCycle_apply_right]
theorem phi4 {d : {z // z ∈ contactDarts C}}
    (h : (orbitOf (CombMap.phi (mapa C hsep)) d).card = 4) :
    CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep)
      (CombMap.phi (mapa C hsep) d))) = d := (orbita4 _ d h).1
theorem sousedni {x y : {z // z ∈ contactDarts C}}
    (h : (orbitOf (CombMap.phi (mapa C hsep)) x).card = 4)
    (hxy : (CombMap.phi (mapa C hsep)).SameCycle x y) :
    y = x ∨ y = CombMap.phi (mapa C hsep) x ∨
      y = CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) x) ∨
      x = CombMap.phi (mapa C hsep) y := (orbita4 _ x h).2 y hxy
theorem A4 (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
    {d : {z // z ∈ contactDarts C}} (hd : Kosy hsep O d) :
    vek (CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) d)) = -vek d ∧
      |⟪vek d, vek (CombMap.phi (mapa C hsep) d)⟫_ℝ| < 1 / 2 ∧
      det2 (vek d) (vek (CombMap.phi (mapa C hsep) d)) < 0 := by
  have roh : ∀ x, x ∉ O → uh hsep (CombMap.alpha (mapa C hsep) x) ≤ π := fun x hx =>
    h3 _ (fun h => hx ((phi_mem hO x).mp h))
  have ruz : ∀ x, x ∉ O → x.1.1 ≠ (CombMap.phi (mapa C hsep) x).1.2 := by
    intro x hx h
    have e : CombMap.phi (mapa C hsep) x = CombMap.alpha (mapa C hsep) x :=
      Subtype.ext (Prod.ext (phi1 hsep x) h.symm)
    have r := roh x hx
    change dartGap (CombMap.alpha (mapa C hsep) x).1 (CombMap.phi (mapa C hsep) x).1 ≤ π at r
    rw [e] at r
    simp only [dartGap, le_refl, if_true, sub_self, zero_add] at r
    linarith [pi_pos]
  have h4 := phi4 hd.2
  have ne1 := ruz d hd.1
  have ne2 := ruz _ (fun h => hd.1 ((phi_mem hO d).mp h))
  have r1 := roh d hd.1
  change dartGap (CombMap.alpha (mapa C hsep) d).1 (CombMap.phi (mapa C hsep) d).1 ≤ π at r1
  have p1 := phi1 hsep d
  set d1 := CombMap.phi (mapa C hsep) d
  have p2 := phi1 hsep d1
  set d2 := CombMap.phi (mapa C hsep) d1
  have p3 := phi1 hsep d2
  set d3 := CombMap.phi (mapa C hsep) d2
  have p4 := phi1 hsep d3
  rw [h4] at p4
  obtain ⟨m0, m1, e0⟩ := H1Planar.mem_contactDarts.mp d.2
  obtain ⟨-, m2, e1⟩ := H1Planar.mem_contactDarts.mp d1.2
  obtain ⟨-, m3, e2⟩ := H1Planar.mem_contactDarts.mp d2.2
  obtain ⟨-, -, e3⟩ := H1Planar.mem_contactDarts.mp d3.2
  rw [p1] at e1 ne2
  rw [p2] at e2
  rw [p3, ← p4] at e3
  obtain ⟨k1, k2⟩ := kosoctverec hsep htri m0 m1 m2 m3 e0 e1 e2 e3 ne1 ne2
  have v1 : vek d1 = d1.1.2 - d.1.2 := by rw [vek, p1]
  have v2 : vek d2 = d2.1.2 - d1.1.2 := by rw [vek, p2]
  refine ⟨by rw [v2]; exact k1, by rw [v1]; exact k2, ?_⟩
  have t1 : (CombMap.alpha (mapa C hsep) d).1 = (d.1.2, d.1.1) := rfl
  have t2 : d1.1 = (d.1.2, d1.1.2) := Prod.ext p1 rfl
  have hs := sin_nonneg_of_nonneg_of_le_pi (dartGap_bounds _ _).1.le r1
  rw [(cos_gap _ _).2, sin_sub, t1, t2] at hs
  obtain ⟨a1, a2⟩ := souradnice ((dist_comm _ _).trans e0)
  obtain ⟨b1, b2⟩ := souradnice e1
  rw [← a1, ← a2, ← b1, ← b2] at hs
  rw [v1]
  have n1 := (Pasy.nc (d.1.2 - d.1.1)).mp (by rw [← dist_eq_norm, dist_comm]; exact e0)
  have n2 := (Pasy.nc (d1.1.2 - d.1.2)).mp (by rw [← dist_eq_norm, dist_comm]; exact e1)
  rw [Pasy.ic] at k2
  have k3 := sq_lt_sq' (abs_lt.mp k2).1 (abs_lt.mp k2).2
  simp only [vek, det2, PiLp.sub_apply] at *
  refine lt_of_le_of_ne (by linarith) fun h0 => ?_
  nlinarith
noncomputable def tau (hsep : Sep C) (d : {z // z ∈ contactDarts C}) : {z // z ∈ contactDarts C} :=
  CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) d))
def Pas (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C})
    (k : ℕ) : Prop :=
  ∀ i < k, Kosy hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem krok_tau {t : {z // z ∈ contactDarts C}}
    (h : Kosy hsep O (CombMap.alpha (mapa C hsep) t)) :
    vek (tau hsep t) = vek t ∧ (tau hsep t).1.2 - t.1.2 =
      vek (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) t)) := by
  have a := (A4 htri hO h3 h).1
  rw [vek_alpha, neg_neg] at a
  refine ⟨a, ?_⟩
  have p1 := phi1 hsep (CombMap.alpha (mapa C hsep) t)
  have p2 := phi1 hsep (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) t))
  have q1 : (CombMap.alpha (mapa C hsep) t).1.2 = t.1.1 := rfl
  have e : (tau hsep t).1.2 = (tau hsep t).1.1 + vek (tau hsep t) := by simp [vek]
  rw [e]
  unfold tau
  rw [a, p2]
  simp only [vek, p1, q1]
  abel
variable {d d' : {z // z ∈ contactDarts C}} {k k' : ℕ}
theorem vek_tau (h : Pas hsep O d k) {i : ℕ} (hi : i ≤ k) : vek ((tau hsep)^[i] d) = vek d := by
  induction i with
  | zero => rfl
  | succ i ih =>
    rw [Function.iterate_succ_apply', (krok_tau htri hO h3 (h i (by omega))).1, ih (by omega)]
theorem jePas (h : Pas hsep O d k) :
    Pasy.JePas (fun i => ((tau hsep)^[i] d).1.2) (-vek d) !₂[-(vek d 1), vek d 0] k := by
  have n1 : vek d 0 ^ 2 + vek d 1 ^ 2 = 1 := (Pasy.nc _).mp (by
    rw [vek, ← dist_eq_norm, dist_comm]; exact (H1Planar.mem_contactDarts.mp d.2).2.2)
  have key : ∀ i < k, ((tau hsep)^[i + 1] d).1.2 - ((tau hsep)^[i] d).1.2 =
      vek (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))) := by
    intro i hi
    rw [Function.iterate_succ_apply', (krok_tau htri hO h3 (h i hi)).2]
  have a4 : ∀ i < k, _ := fun i hi => (A4 htri hO h3 (h i hi)).2
  refine ⟨?_, ?_, ?_, fun i hi => ?_, fun i hi => ?_, fun i hi => ?_⟩
  · rw [norm_neg, Pasy.nc]; exact n1
  · rw [Pasy.nc]; simp; linarith
  · rw [Pasy.ic]; simp; ring
  · rw [key i hi, vek, ← dist_eq_norm, dist_comm]
    exact (H1Planar.mem_contactDarts.mp (Subtype.property _)).2.2
  · have := (a4 i hi).1
    rwa [vek_alpha, vek_tau htri hO h3 h hi.le, real_inner_comm, ← key i hi] at this
  · have := (a4 i hi).2
    rw [vek_alpha, vek_tau htri hO h3 h hi.le, ← key i hi] at this
    rw [Pasy.ic]
    simp [det2] at this ⊢
    linarith
theorem pas_delka (h : Pas hsep O d k) : (k : ℝ) ≤ 2 * diam (C : Set ℝ²) / √3 :=
  (jePas htri hO h3 h).pocet_le (dist_le_diam_of_mem C.finite_toSet.isBounded
    (H1Planar.mem_contactDarts.mp (Subtype.property _)).2.1
    (H1Planar.mem_contactDarts.mp (Subtype.property _)).2.1)
end Mapa
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
def Konec (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) :
    Prop := ¬ Kosy hsep O d
theorem Sit.konec_iff {A V I : Finset ℝ²} (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (d : {z // z ∈ contactDarts C}) :
    Konec h.sepC O d ↔ d ∈ O ∨ 5 ≤ (orbitOf (CombMap.phi (mapa C h.sepC)) d).card := by
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  have h4 := H1Planar.contact_face_card_ge_four (mapa C h.sepC) (by omega) h.connected htri
    ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
  unfold Konec Kosy
  by_cases hd : d ∈ O
  · simp [hd]
  · simp only [hd, not_false_eq_true, true_and, false_or]
    omega
noncomputable def pocetK (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
    (d : {z // z ∈ contactDarts C}) : ℕ :=
  sInf {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))}
noncomputable def druhy (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
    (d : {z // z ∈ contactDarts C}) : {z // z ∈ contactDarts C} :=
  CombMap.alpha (mapa C hsep) ((tau hsep)^[pocetK hsep O d] d)
theorem pas_pocetK (d : {z // z ∈ contactDarts C}) : Pas hsep O d (pocetK hsep O d) :=
  fun _ hi => not_not.mp (Nat.notMem_of_lt_sInf hi)
theorem druhy_unique {d : {z // z ∈ contactDarts C}} {k : ℕ} (h : Pas hsep O d k)
    (hk : Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))) :
    pocetK hsep O d = k ∧ druhy hsep O d = CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d) := by
  have e : pocetK hsep O d = k := by
    refine le_antisymm (Nat.sInf_le hk) (not_lt.mp fun hlt => ?_)
    exact Nat.sInf_mem (s := {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))})
      ⟨k, hk⟩ (h _ hlt)
  exact ⟨e, by rw [druhy, e]⟩
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem druhy_konec (d : {z // z ∈ contactDarts C}) : Konec hsep O (druhy hsep O d) := by
  refine Nat.sInf_mem (s := {k | Konec hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d))}) ?_
  by_contra hno
  obtain ⟨k, hk⟩ := exists_nat_gt (2 * diam (C : Set ℝ²) / √3)
  exact absurd (pas_delka htri hO h3 (d := d) (k := k) fun i _ =>
    not_not.mp fun hi => hno ⟨i, hi⟩) (not_le.mpr hk)
theorem vek_druhy (d : {z // z ∈ contactDarts C}) : vek (druhy hsep O d) = -vek d := by
  rw [druhy, vek_alpha, vek_tau htri hO h3 (pas_pocetK d) le_rfl]
omit htri hO h3 in
theorem zpet {d : {z // z ∈ contactDarts C}} {k : ℕ} (h : Pas hsep O d k) {j : ℕ} (hj : j ≤ k) :
    (tau hsep)^[j] (CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d)) =
      CombMap.alpha (mapa C hsep) ((tau hsep)^[k - j] d) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Function.iterate_succ_apply', ih (by omega), show k - j = (k - (j + 1)) + 1 by omega,
      Function.iterate_succ_apply']
    exact phi4 (h (k - (j + 1)) (by omega)).2
omit htri h3 in
theorem druhy_druhy {d : {z // z ∈ contactDarts C}} (hd : Konec hsep O d) :
    druhy hsep O (druhy hsep O d) = d ∧ pocetK hsep O (druhy hsep O d) = pocetK hsep O d := by
  have hp := pas_pocetK (hsep := hsep) (O := O) d
  set k := pocetK hsep O d with hk
  have hz := fun {j : ℕ} (hj : j ≤ k) => zpet hp hj
  have e : druhy hsep O d = CombMap.alpha (mapa C hsep) ((tau hsep)^[k] d) := rfl
  have hP : Pas hsep O (druhy hsep O d) k := by
    intro j hj
    rw [e, hz hj.le]
    change Kosy hsep O ((tau hsep)^[k - j] d)
    rw [show k - j = (k - (j + 1)) + 1 by omega, Function.iterate_succ_apply']
    obtain ⟨a, b⟩ := hp (k - (j + 1)) (by omega)
    refine ⟨fun h => a ((phi_mem hO _).mp ((phi_mem hO _).mp h)), ?_⟩
    rw [← b]
    refine congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr ?_)
    exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
  have hend : CombMap.alpha (mapa C hsep) ((tau hsep)^[k] (druhy hsep O d)) = d := by
    rw [e, hz le_rfl, Nat.sub_self]; rfl
  obtain ⟨a, b⟩ := druhy_unique hP (by rw [hend]; exact hd)
  exact ⟨b.trans hend, a⟩
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds dartGap_lt_pi_iff_det dartArg_eq_of_gap_eq
  CombMap.phi_two_ne det2 asComplex asComplex_norm
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
def Vnejsi (V : Finset ℝ²) (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) : Prop :=
  O ∈ orbitsOf (CombMap.phi (mapa C hsep)) ∧ O.image (fun d => d.1.1) = V ∧
    ∀ d ∈ O, d.1.2 ∈ V ∧ ∀ x ∈ C, x ≠ d.1.1 → x ≠ d.1.2 → 0 < det2 (d.1.2 - d.1.1) (x - d.1.1)
theorem ne_dart (d : {z // z ∈ contactDarts C}) : d.1.1 ≠ d.1.2 := by
  intro h
  have := (H1Planar.mem_contactDarts.mp d.2).2.2
  rw [h, dist_self] at this
  exact zero_ne_one this
theorem dartArg_mem (z : ℝ² × ℝ²) : -π < dartArg z ∧ dartArg z ≤ π :=
  ⟨Complex.neg_pi_lt_arg _, Complex.arg_le_pi _⟩
theorem dist_gap {p q r : ℝ²} (hq : dist p q = 1) (hr : dist p r = 1) :
    dist q r ^ 2 = 2 - 2 * cos (dartGap (p, q) (p, r)) := by
  obtain ⟨a, b⟩ := souradnice hq
  obtain ⟨c, d⟩ := souradnice hr
  have h1 := sin_sq_add_cos_sq (dartArg (p, q))
  have h2 := sin_sq_add_cos_sq (dartArg (p, r))
  rw [(cos_gap _ _).1, cos_sub, EuclideanSpace.dist_eq,
    sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _), Fin.sum_univ_two, Real.dist_eq,
    Real.dist_eq, sq_abs, sq_abs]
  rw [← a, ← b] at *
  rw [← c, ← d] at *
  linear_combination h1 + h2
theorem det_gap {p q r : ℝ²} (hq : dist p q = 1) (hr : dist p r = 1) :
    det2 (q - p) (r - p) = sin (dartGap (p, q) (p, r)) := by
  obtain ⟨a, b⟩ := souradnice hq
  obtain ⟨c, d⟩ := souradnice hr
  rw [(cos_gap _ _).2, sin_sub, ← a, ← b, ← c, ← d]
  simp only [det2, PiLp.sub_apply]
  ring
theorem dart_rep {d : {z // z ∈ contactDarts C}} {p : ℝ²} (h : d.1.1 = p) : d.1 = (p, d.1.2) :=
  Prod.ext h rfl
theorem A3_dolni (hsep : Sep C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (d : {z // z ∈ contactDarts C}) : π / 3 < uh hsep d := by
  by_contra! hle
  let e := CombMap.sigma (mapa C hsep) d
  have he : e.1.1 = d.1.1 := CombMap.sigma_fst _ d
  obtain ⟨d1, d2, dd⟩ := H1Planar.mem_contactDarts.mp d.2
  obtain ⟨-, e2, de⟩ := H1Planar.mem_contactDarts.mp e.2
  rw [he] at de
  have hu : uh hsep d = dartGap (d.1.1, d.1.2) (d.1.1, e.1.2) := by
    change dartGap d.1 e.1 = _
    rw [← dart_rep he]
  have hg := dist_gap dd de
  rw [← hu] at hg
  have hpos : 0 < uh hsep d := uhel_pos _ d
  have hc : 1 / 2 ≤ cos (uh hsep d) := by
    rw [← cos_pi_div_three]
    exact cos_le_cos_of_nonneg_of_le_pi hpos.le (by linarith [pi_pos]) hle
  by_cases hne : d.1.2 = e.1.2
  · have hgap : uh hsep d = 2 * π := by
      rw [hu, ← hne]; simp [dartGap]
    linarith [pi_pos]
  · have h1 := hsep _ d2 _ e2 hne
    have h2 : dist d.1.2 e.1.2 = 1 := by nlinarith
    exact htri ⟨_, d1, _, d2, _, e2, dd, h2, de⟩
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds dartGap_lt_pi_iff_det dartArg_eq_of_gap_eq
  CombMap.phi_two_ne det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
theorem A3_horni_I (h : Sit A V I C) (d : {z // z ∈ contactDarts C}) (hd : d.1.1 ∉ V) :
    uh h.sepC d ≤ π := by
  by_contra! hgt
  obtain ⟨s, h0, h1, h2⟩ := h.napeti
  obtain ⟨hpA, hqA, hpq⟩ := (h.mem_darts _).mp d.2
  have hNC := H1Planar.contactDarts_nonCrossing h.sepC
  have hpI : d.1.1 ∈ I := (h.hI _).mpr ⟨hpA, hd, _, hqA, hpq⟩
  have key : ∀ r ∈ A, dist d.1.1 r = 1 → r ≠ d.1.2 → det2 (d.1.2 - d.1.1) (r - d.1.1) < 0 := by
    intro r hr hpr hne
    have hm := H1Planar.NonCrossing.sigma_minimizes_dartGap hNC d
      ⟨(d.1.1, r), (h.mem_darts _).mpr ⟨hpA, hr, hpr⟩⟩ rfl
    have hm : uh h.sepC d ≤ dartGap (d.1.1, d.1.2) (d.1.1, r) := hm
    have hb := (dartGap_bounds (d.1.1, d.1.2) (d.1.1, r)).2
    have hlt : dartGap (d.1.1, d.1.2) (d.1.1, r) < 2 * π := by
      refine lt_of_le_of_ne hb fun he => hne ?_
      have ha : dartArg (d.1.1, r) = dartArg (d.1.1, d.1.2) := by
        refine dartArg_eq_of_gap_eq (a := (d.1.1, d.1.2)) ?_
        rw [he]; simp [dartGap]
      exact H1Planar.NonCrossing.dartArg_inj hNC ((h.mem_darts _).mpr ⟨hpA, hr, hpr⟩) d.2 ha
    rw [det_gap hpq hpr, ← sin_sub_two_pi]
    exact sin_neg_of_neg_of_neg_pi_lt (by linarith) (by linarith)
  have hdet : ∑ r ∈ A, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) = 0 := by
    have h3 := h2 _ hpI
    have e0 := congrArg (fun x : ℝ² => x 0) h3
    have e1 := congrArg (fun x : ℝ² => x 1) h3
    simp only [WithLp.ofLp_sum, Finset.sum_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul,
      PiLp.zero_apply] at e0 e1
    have e : ∀ r, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) =
        (d.1.2 1 - d.1.1 1) * (s d.1.1 r * (d.1.1 0 - r 0)) -
          (d.1.2 0 - d.1.1 0) * (s d.1.1 r * (d.1.1 1 - r 1)) := by
      intro r; simp only [det2, PiLp.sub_apply]; ring
    rw [Finset.sum_congr rfl fun r _ => e r, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← Finset.mul_sum, e0, e1]
    ring
  have hle : ∀ r ∈ A, s d.1.1 r * det2 (d.1.2 - d.1.1) (r - d.1.1) ≤ 0 := by
    intro r hr
    by_cases hs : s d.1.1 r = 0
    · simp [hs]
    by_cases hne : r = d.1.2
    · rw [hne, H1Planar.det2_self, mul_zero]
    · exact mul_nonpos_of_nonneg_of_nonpos (h0 _ _).1 (key r hr ((h1 _ hpA r hr).mp hs).1 hne).le
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hdet
  have honly : ∀ r ∈ A, r ≠ d.1.2 → s d.1.1 r = 0 := by
    intro r hr hne
    by_contra hs
    rcases mul_eq_zero.mp (hz r hr) with h' | h'
    · exact hs h'
    · exact (key r hr ((h1 _ hpA r hr).mp hs).1 hne).ne h'
  have h3 := h2 _ hpI
  rw [Finset.sum_eq_single_of_mem _ hqA fun r hr hne => by rw [honly r hr hne, zero_smul]] at h3
  rcases smul_eq_zero.mp h3 with h' | h'
  · exact (h1 _ hpA _ hqA).mpr ⟨hpq, Or.inl hd⟩ h'
  · exact ne_dart d (sub_eq_zero.mp h')
theorem A3_horni_V (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O)
    (d : {z // z ∈ contactDarts C}) (hd : d.1.1 ∈ V)
    (hσ : CombMap.sigma (mapa C hsep) d ∉ O) : uh hsep d < π := by
  classical
  have hNC := H1Planar.contactDarts_nonCrossing hsep
  rw [← hO.2.1] at hd
  obtain ⟨x, hxO, hx⟩ := Finset.mem_image.mp hd
  have hx : x.1.1 = d.1.1 := hx
  have hl := (hO.2.2 x hxO).2
  let e := CombMap.sigma (mapa C hsep) d
  have he : e.1.1 = d.1.1 := CombMap.sigma_fst _ d
  have hex : e ≠ x := fun h => hσ (show e ∈ O by rw [h]; exact hxO)
  have gap : ∀ y : {z // z ∈ contactDarts C}, y.1.1 = d.1.1 → y ≠ x → dartGap x.1 y.1 < π := by
    intro y hy hyx
    refine (dartGap_lt_pi_iff_det x.1 y.1 (ne_dart x) (ne_dart y)).mpr ?_
    rw [hy, ← hx]
    refine hl _ (H1Planar.mem_contactDarts.mp y.2).2.1 ?_ fun h => hyx ?_
    · rw [hx, ← hy]; exact (ne_dart y).symm
    · exact Subtype.ext (Prod.ext (hy.trans hx.symm) h)
  change dartGap d.1 e.1 < π
  by_cases hdx : d = x
  · rw [hdx]; exact gap e he hex
  have g1 := gap d rfl hdx
  have g2 := gap e he hex
  have g3 : dartGap d.1 e.1 ≤ dartGap d.1 x.1 :=
    H1Planar.NonCrossing.sigma_minimizes_dartGap hNC d x hx
  have b1 := dartGap_bounds x.1 d.1
  have b2 := dartGap_bounds x.1 e.1
  have m1 := dartArg_mem x.1
  have m2 := dartArg_mem d.1
  have m3 := dartArg_mem e.1
  unfold dartGap at *
  split_ifs at * <;> linarith [m1.1, m1.2, m2.1, m2.2, m3.1, m3.2, b1.1, b1.2, b2.1, b2.2]
theorem A3 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (d : {z // z ∈ contactDarts C}) (hσ : CombMap.sigma (mapa C h.sepC) d ∉ O) :
    π / 3 < uh h.sepC d ∧ uh h.sepC d ≤ π := by
  refine ⟨A3_dolni h.sepC htri d, ?_⟩
  by_cases hd : d.1.1 ∈ V
  · exact (A3_horni_V h.sepC hO d hd hσ).le
  · exact A3_horni_I h d hd
end Most
end
section
namespace VahaW
open Real Finset EuclideanGeometry
open scoped InnerProductSpace
noncomputable def ang (v : ℝ²) : ℝ := Complex.arg ⟨v 0, v 1⟩
theorem ang_cs (v : ℝ²) (h : ‖v‖ = 1) : cos (ang v) = v 0 ∧ sin (ang v) = v 1 := by
  have hn : ‖(⟨v 0, v 1⟩ : ℂ)‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    simpa using h
  have h1 := Complex.norm_mul_cos_arg ⟨v 0, v 1⟩
  have h2 := Complex.norm_mul_sin_arg ⟨v 0, v 1⟩
  rw [hn, one_mul] at h1 h2
  exact ⟨h1, h2⟩
noncomputable def dir (φ : ℝ) : ℝ² := !₂[cos φ, sin φ]
theorem inner_dir (v : ℝ²) (h : ‖v‖ = 1) (φ : ℝ) : ⟪v, dir φ⟫_ℝ = cos (ang v - φ) := by
  obtain ⟨c, s⟩ := ang_cs v h
  rw [cos_sub, c, s]
  simp [dir, PiLp.inner_apply, Fin.sum_univ_two, mul_comm]
end VahaW
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
structure Vst (A V I C : Finset ℝ²) (h : Sit A V I C) (O : Finset {z // z ∈ contactDarts C}) : Prop where
  hust : diam (A : Set ℝ²) < √(2 * √3 / π * A.card) - 43 / 1250
  obvod : π * diam (A : Set ℝ²) - 1 < V.card
  tri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1
  ne : I.Nonempty
  vne : Vnejsi V h.sepC O
section Pojmy
variable {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
noncomputable def hvezdy : Finset (Finset {z // z ∈ contactDarts C}) :=
  ((orbitsOf (CombMap.phi (mapa C hsep))).erase O).filter fun f => 5 ≤ f.card
def telo (f : Finset {z // z ∈ contactDarts C}) : Set ℝ² := convexHull ℝ (f.image fun d => d.1.1 : Finset ℝ²)
noncomputable def stred (d : {z // z ∈ contactDarts C}) : ℝ² := midpoint ℝ d.1.1 d.1.2
noncomputable def strany (c : ℝ²) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun d => Konec hsep O d ∧ d ∉ O ∧ dist (stred d) c < r).card
def zasahne (d : {z // z ∈ contactDarts C}) (c : ℝ²) (r : ℝ) : Prop :=
  ∃ i ≤ pocetK hsep O d, dist (stred ((tau hsep)^[i] d)) c < r
def nor (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
def Orientace (c : ℝ²) (r η D Θ : ℝ) : Prop :=
  ((Finset.univ.filter fun d => Konec hsep O d ∧ zasahne hsep O d c r ∧
    ∀ k : ℤ, ⟪nor d, VahaW.dir (Θ + k * (π / 3))⟫_ℝ < cos η).card : ℝ) ≤ 2 * η * D
def Male (A : Finset ℝ²) (c : ℝ²) (r κ D : ℝ) : Prop :=
  ((A.filter fun x => dist x c < r ∧ ∃ f ∈ hvezdy hsep O, x ∈ telo f).card : ℝ) ≤ 6 * κ ^ 2 * D ^ 2 ∧
  ∀ f ∈ hvezdy hsep O, ∀ x ∈ telo f, ∀ y ∈ telo f, dist x c < r → dist y c < r → dist x y ≤ 151 / 100 * κ * D
end Pojmy
def Blizko (V : Finset ℝ²) (D δ : ℝ) (c : ℝ²) : Prop := ∀ v ∈ V, |dist v c - D / 2| ≤ δ * D
theorem Blizko.mono {V : Finset ℝ²} {D δ δ' : ℝ} {c : ℝ²} (h : Blizko V D δ c) (hD : 0 ≤ D)
    (hd : δ ≤ δ') : Blizko V D δ' c :=
  fun v hv => (h v hv).trans (mul_le_mul_of_nonneg_right hd hD)
def D4 : Prop := ∀ β₁ η κ : ℝ, 0 < β₁ → β₁ ≤ 1 / 100 → 0 < η → η ≤ 1 / 10 → 0 < κ → κ ≤ β₁ * η / 10 ^ 6 →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D →
  Male h.sepC O A c ((1 / 2 - β₁) * D) κ D → ∃ Θ, Orientace h.sepC O c ((1 / 2 - 2 * β₁) * D) η D Θ
end Kostra
end
section
open Set Metric EuclideanGeometry MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Pocty
theorem dist_sq (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
end Pocty
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
theorem Sit.a3h {A V I : Finset ℝ²} (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) : A3h h.sepC O := fun d hd => (A3 h htri hO d hd).2
def obal (hsep : Sep C) (e : {z // z ∈ contactDarts C}) : Set ℝ² :=
  convexHull ℝ {p | ∃ g, (CombMap.phi (mapa C hsep)).SameCycle e g ∧ g.1.1 = p}
theorem norma_vek (d : {z // z ∈ contactDarts C}) : ‖vek d‖ = 1 := by
  rw [vek, ← dist_eq_norm, dist_comm]; exact (H1Planar.mem_contactDarts.mp d.2).2.2
theorem blizky_vrchol {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {s t : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (ht : t ∈ Icc (0 : ℝ) 1) : ‖s • u + t • v‖ ≤ 1 ∨ ‖(s - 1) • u + t • v‖ ≤ 1 ∨
      ‖s • u + (t - 1) • v‖ ≤ 1 ∨ ‖(s - 1) • u + (t - 1) • v‖ ≤ 1 := by
  have key : ∀ a b : ℝ, |a| + |b| ≤ 1 → ‖a • u + b • v‖ ≤ 1 := fun a b h =>
    (norm_add_le _ _).trans (by rwa [norm_smul, norm_smul, hu, hv, mul_one, mul_one])
  have a1 := abs_of_nonneg hs.1
  have a2 := abs_of_nonneg ht.1
  have a3 : |s - 1| = 1 - s := by rw [abs_of_nonpos (by linarith [hs.2])]; ring
  have a4 : |t - 1| = 1 - t := by rw [abs_of_nonpos (by linarith [ht.2])]; ring
  rcases le_total s (1 / 2) with h | h <;> rcases le_total t (1 / 2) with h' | h'
  · exact .inl (key _ _ (by linarith))
  · exact .inr (.inr (.inl (key _ _ (by linarith))))
  · exact .inr (.inl (key _ _ (by linarith)))
  · exact .inr (.inr (.inr (key _ _ (by linarith))))
theorem rovnob_konvexni (a u v : ℝ²) : Convex ℝ
    {x : ℝ² | ∃ s ∈ Icc (0 : ℝ) 1, ∃ t ∈ Icc (0 : ℝ) 1, x = a + (s • u + t • v)} := by
  rintro _ ⟨s, hs, t, ht, rfl⟩ _ ⟨s', hs', t', ht', rfl⟩ α β hα hβ hαβ
  refine ⟨α • s + β • s', convex_Icc _ _ hs hs' hα hβ hαβ, α • t + β • t',
    convex_Icc _ _ ht ht' hα hβ hαβ, ?_⟩
  have : a = (α + β) • a := by rw [hαβ, one_smul]
  conv_rhs => rw [this]
  simp only [smul_eq_mul]; module
theorem tau_inj : Function.Injective (tau hsep) := fun _ _ h =>
  (CombMap.alpha (mapa C hsep)).injective ((CombMap.phi (mapa C hsep)).injective
    ((CombMap.phi (mapa C hsep)).injective h))
section
variable (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep)))
include hO
theorem kosy_tau {t : {z // z ∈ contactDarts C}}
    (h : Kosy hsep O (CombMap.alpha (mapa C hsep) t)) : Kosy hsep O (tau hsep t) := by
  refine ⟨fun h' => h.1 ((phi_mem hO _).mp ((phi_mem hO _).mp h')), ?_⟩
  rw [← h.2]
  refine congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr ?_)
  exact Equiv.Perm.sameCycle_apply_left.mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl)
theorem stejna_hrana {d d' : {z // z ∈ contactDarts C}} (hd : Konec hsep O d)
    (hd' : Konec hsep O d') {j j' : ℕ} (hj : j ≤ pocetK hsep O d) (hj' : j' ≤ pocetK hsep O d')
    (e : (tau hsep)^[j] d = (tau hsep)^[j'] d') : d = d' := by
  wlog hle : j ≤ j' generalizing d d' j j'
  · exact (this hd' hd hj' hj e.symm (by omega)).symm
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hle
  rw [Function.iterate_add_apply] at e
  have e' := tau_inj.iterate j e
  cases m with
  | zero => exact e'
  | succ m =>
    rw [Function.iterate_succ_apply'] at e'
    exact absurd (e' ▸ kosy_tau hO (pas_pocetK d' m (by omega))) hd
end
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem opacna_hrana {d d' : {z // z ∈ contactDarts C}} (hd : Konec hsep O d)
    (hd' : Konec hsep O d') {j j' : ℕ} (hj : j ≤ pocetK hsep O d) (hj' : j' ≤ pocetK hsep O d')
    (e : CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d) = (tau hsep)^[j'] d') :
    d' = druhy hsep O d := by
  have z := zpet (pas_pocetK (hsep := hsep) (O := O) d) (Nat.sub_le (pocetK hsep O d) j)
  rw [Nat.sub_sub_self hj, e] at z
  exact (stejna_hrana hO (druhy_konec htri hO h3 d) hd'
    (by rw [(druhy_druhy hO hd).2]; omega) hj' z).symm
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts dartArg det2 asComplex asComplex_norm GraphConnected
  CombMap.cornerIndex CombMap.faceTurn CombMap.cornerExcess CombMap.sum_cornerExcess
  NonCrossing.cornerExcess_eq_gap
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
def nor (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
theorem inner_nor (d : {z // z ∈ contactDarts C}) (x : ℝ²) : ⟪x, nor d⟫_ℝ = det2 (vek d) x := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [nor, det2]; ring
theorem norma_nor (d : {z // z ∈ contactDarts C}) : ‖nor d‖ = 1 := by
  have h := norma_vek d
  rw [EuclideanSpace.norm_eq, Fin.sum_univ_two] at h ⊢
  rw [← h]; simp [nor, add_comm]
theorem Sit.cyklus (h : Sit A V I C) (hO : Vnejsi V h.sepC O) :
    ∃ (m : ℕ) (_ : NeZero m) (d : Fin m → {z // z ∈ contactDarts C}), Function.Injective d ∧
      (∀ i, (d (finRotate m i)).1.1 = (d i).1.2) ∧
      (∀ i, (d i).1.1 ≠ (d (finRotate m i)).1.2) ∧
      (∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
        0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1)) ∧
      (∀ i, d i ∈ O) ∧
      ∀ i, ∀ x ∈ A, x ≠ (d i).1.1 → x ≠ (d i).1.2 → 0 < ⟪x - (d i).1.1, nor (d i)⟫_ℝ := by
  obtain ⟨h3, c, hper, hinj, himg, hstep⟩ := rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg
  have hmod : ∀ n, c (n % V.card) = c n := fun n => Function.Periodic.map_mod_nat hper n
  have hcV : ∀ n, c n ∈ V := fun n => by
    have := Finset.mem_image_of_mem c (Finset.mem_range.mpr (Nat.mod_lt n (show 0 < V.card by omega)))
    rwa [himg, hmod] at this
  have hVA : ∀ x ∈ V, x ∈ A := fun x hx => ((h.hV x).mp hx).1
  let d : Fin V.card → {z // z ∈ contactDarts C} := fun i =>
    ⟨(c i, c (i + 1)), (h.mem_darts _).mpr ⟨hVA _ (hcV _), hVA _ (hcV _), (hstep i).1⟩⟩
  have hrot : ∀ i : Fin V.card, ((finRotate V.card i : Fin V.card) : ℕ) = (i + 1) % V.card := by
    intro i
    obtain ⟨k, hk⟩ : ∃ k, V.card = k + 1 := ⟨V.card - 1, by omega⟩
    revert i; rw [hk]; intro i
    rw [finRotate_apply, Fin.val_add, Fin.val_one', Nat.add_mod_mod]
  have hs : ∀ i, ∀ x ∈ C, x ≠ (d i).1.1 → x ≠ (d i).1.2 →
      0 < det2 ((d i).1.2 - (d i).1.1) (x - (d i).1.1) := fun i x hx h1 h2 =>
    (hstep i).2 x ((h.hC x).mp hx).1 h1 h2
  refine ⟨V.card, ⟨by omega⟩, d, fun i j e => ?_, fun i => ?_, fun i he => ?_, hs, fun i => ?_,
    fun i x hx h1 h2 => by rw [inner_nor]; exact (hstep i).2 x hx h1 h2⟩
  · exact Fin.ext (hinj _ i.2 _ j.2 (congrArg (fun z => z.1.1) e))
  · change c _ = c _; rw [hrot, hmod]
  · change c i = c (_ + 1) at he
    have hi := i.2
    rw [hrot, ← hmod (_ + 1), Nat.mod_add_mod] at he
    have := hinj _ hi _ (Nat.mod_lt _ (by omega)) he
    rcases lt_or_ge (i.1 + 1 + 1) V.card with hl | hl
    · rw [Nat.mod_eq_of_lt hl] at this; omega
    · rw [Nat.mod_eq_sub_mod hl, Nat.mod_eq_of_lt (by omega)] at this; omega
  · have : (d i).1.1 ∈ O.image fun d => d.1.1 := hO.2.1 ▸ hcV i
    obtain ⟨e, he, h1⟩ := Finset.mem_image.mp this
    by_cases h2 : e.1.2 = (d i).1.2
    · rwa [show d i = e from Subtype.ext (Prod.ext h1.symm h2.symm)]
    exfalso
    have me := H1Planar.mem_contactDarts.mp e.2
    have md := H1Planar.mem_contactDarts.mp (d i).2
    have ne : ∀ g : {z // z ∈ contactDarts C}, g.1.2 ≠ g.1.1 := fun g hg => by
      have := (H1Planar.mem_contactDarts.mp g.2).2.2
      rw [hg, dist_self] at this; norm_num at this
    have p1 := hs i e.1.2 me.2.1 (fun hh => ne e (hh.trans h1.symm)) h2
    have p2 := (hO.2.2 e he).2 (d i).1.2 md.2.1 (fun hh => ne (d i) (hh.trans h1))
      (Ne.symm h2)
    rw [h1, H1Planar.det2_skew] at p2
    linarith
theorem Sit.obeh (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    CombMap.faceTurn (mapa C h.sepC) f = -1 := by
  obtain ⟨m, _, d, -, h1, h2, h3, h4, -⟩ := h.cyklus hO
  have hc := h.card_C
  have hv := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have := H1Planar.L3Two.turns_of_supporting_cycle (H1Planar.contactDarts_nonCrossing h.sepC)
    (by omega) h.connected d h1 h2 h3 0 f hf
  rw [this, if_neg]
  intro e
  obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO.1
  have hd := h4 0
  rw [← hx, H1Planar.mem_orbitOf_iff] at hd
  exact hne (e.trans (((H1Planar.orbitOf_eq_iff _).mpr hd).symm.trans hx))
theorem castecne {T : ℕ → ℝ} {l : ℕ} (hT : Monotone T) (h0 : 0 ≤ T 0) (h1 : T l ≤ 2 * π)
    (hs : ∑ i ∈ Finset.range l, sin (T i) = 0) {j : ℕ} (hj : j ≤ l) :
    0 ≤ ∑ i ∈ Finset.range j, sin (T i) := by
  by_cases h : T j ≤ π
  · exact Finset.sum_nonneg fun i hi => sin_nonneg_of_nonneg_of_le_pi (h0.trans (hT (Nat.zero_le _)))
      ((hT (Finset.mem_range.mp hi).le).trans h)
  · rw [← Finset.sum_range_add_sum_Ico _ hj] at hs
    have : ∑ i ∈ Finset.Ico j l, sin (T i) ≤ 0 := Finset.sum_nonpos fun i hi => by
      obtain ⟨a, b⟩ := Finset.mem_Ico.mp hi
      have h2 := hT a
      have h3 := hT b.le
      have := sin_nonneg_of_nonneg_of_le_pi (x := T i - π) (by linarith) (by linarith)
      rw [sin_sub_pi] at this; linarith
    linarith
theorem vek_arg (d : {z // z ∈ contactDarts C}) :
    vek d 0 = cos (dartArg d.1) ∧ vek d 1 = sin (dartArg d.1) := by
  have n : ‖asComplex (d.1.2 - d.1.1)‖ = 1 := (asComplex_norm _).trans (norma_vek d)
  have a := Complex.norm_mul_cos_arg (asComplex (d.1.2 - d.1.1))
  have b := Complex.norm_mul_sin_arg (asComplex (d.1.2 - d.1.1))
  rw [n, one_mul] at a b
  exact ⟨a.symm, b.symm⟩
theorem det_vek (d e : {z // z ∈ contactDarts C}) :
    det2 (vek d) (vek e) = sin (dartArg e.1 - dartArg d.1) := by
  rw [det2, (vek_arg d).1, (vek_arg d).2, (vek_arg e).1, (vek_arg e).2, sin_sub]; ring
theorem Sit.konvexni (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d e : {z // z ∈ contactDarts C}} (hd : d ∈ f) (he : e ∈ f) :
    det2 (vek d) (e.1.1 - d.1.1) ≤ 0 := by
  classical
  have h3 := h.a3h htri hO
  have ht := h.obeh hO hf hne
  set M := mapa C h.sepC with hM
  obtain ⟨per, vse⟩ := H1Planar.L3Two.face_period hf hd
  let g : ℕ → {z // z ∈ contactDarts C} := fun i => (CombMap.phi M)^[i] d
  have gs : ∀ i, g (i + 1) = CombMap.phi M (g i) := fun i => Function.iterate_succ_apply' ..
  have gl : g f.card = d := by rw [← per]; exact Function.iterate_minimalPeriod
  have hfim : (Finset.range f.card).image g = f := by
    refine (Finset.eq_of_subset_of_card_le (fun b hb => ?_)
      (Finset.card_image_le.trans (Finset.card_range _).le)).symm
    obtain ⟨n, hn, rfl⟩ := vse b hb
    exact Finset.mem_image_of_mem _ (Finset.mem_range.mpr hn)
  have hgi : Set.InjOn g (Finset.range f.card) :=
    Finset.card_image_iff.mp (by rw [hfim, Finset.card_range])
  have gf : ∀ i, g i ∈ f := by
    intro i
    obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    rw [← hx, H1Planar.mem_orbitOf_iff] at hd ⊢
    exact hd.trans ⟨i, by rw [zpow_natCast]; exact Equiv.Perm.iterate_eq_pow _ i ▸ rfl⟩
  have nO : ∀ i, g i ∉ O := by
    intro i hi
    obtain ⟨x, hx⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    obtain ⟨y, hy⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO.1
    have a := gf i
    rw [← hx, H1Planar.mem_orbitOf_iff] at a
    rw [← hy, H1Planar.mem_orbitOf_iff] at hi
    exact hne (hx.symm.trans (((H1Planar.orbitOf_eq_iff _).mpr (a.trans hi.symm)).trans hy))
  let X : ℕ → ℝ := fun i => CombMap.cornerExcess M (g i)
  let T : ℕ → ℝ := fun n => -∑ i ∈ Finset.range n, X i
  have hX : ∀ i, X i ≤ 0 := fun i => by
    have a := h3 (CombMap.alpha M (g i)) fun hh => nO i ((phi_mem hO.1 (g i)).mp hh)
    have b := NonCrossing.cornerExcess_eq_gap (H1Planar.contactDarts_nonCrossing h.sepC) (g i)
    change X i = uh h.sepC (CombMap.alpha M (g i)) - π at b
    linarith
  have hTm : Monotone T := monotone_nat_of_le_succ fun n => by
    simp only [T, Finset.sum_range_succ]; linarith [hX n]
  have hTl : T f.card = 2 * π := by
    have s := CombMap.sum_cornerExcess M hf
    rw [ht, ← hfim, Finset.sum_image hgi] at s
    simp only [T, X]; rw [s]; push_cast; ring
  have harg : ∀ i, ∃ n : ℤ, dartArg (g i).1 - dartArg d.1 = -T i + n * (2 * π) := by
    intro i
    induction i with
    | zero => exact ⟨0, by simp [g, T]⟩
    | succ i ih =>
      obtain ⟨n, hn⟩ := ih
      refine ⟨n - CombMap.cornerIndex M (g i), ?_⟩
      have : X i = 2 * π * (CombMap.cornerIndex M (g i) : ℝ) +
        (dartArg (CombMap.phi M (g i)).1 - dartArg (g i).1) := rfl
      rw [← gs] at this
      simp only [T, Finset.sum_range_succ] at hn ⊢
      push_cast; linarith
  have hdet : ∀ i, det2 (vek d) (vek (g i)) = -sin (T i) := by
    intro i
    obtain ⟨n, hn⟩ := harg i
    rw [det_vek, hn, sin_add_int_mul_two_pi, sin_neg]
  have hsum : ∀ j, det2 (vek d) ((g j).1.1 - d.1.1) = -∑ i ∈ Finset.range j, sin (T i) := by
    intro j
    induction j with
    | zero => simp [g, det2]
    | succ j ih =>
      have p : (g (j + 1)).1.1 = (g j).1.2 := by rw [gs]; exact phi1 h.sepC (g j)
      rw [Finset.sum_range_succ, neg_add, ← ih, ← hdet, p]
      simp only [det2, vek, PiLp.sub_apply]; ring
  have h0 : ∑ i ∈ Finset.range f.card, sin (T i) = 0 := by
    have := hsum f.card
    rw [gl, sub_self] at this
    simp only [det2, PiLp.zero_apply, mul_zero, sub_zero] at this
    linarith
  obtain ⟨n, hn, rfl⟩ := vse e he
  have := castecne hTm (by simp [T]) hTl.le h0 hn.le
  have e' := hsum n
  change det2 (vek d) ((g n).1.1 - d.1.1) ≤ 0
  linarith
theorem polorovina (a : ℝ²) (u : ℝ²) : Convex ℝ {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} := by
  have : {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} = {x : ℝ² | ⟪u, x⟫_ℝ ≤ ⟪u, a⟫_ℝ} := by
    ext x; simp [inner_sub_left, real_inner_comm]
  rw [this]
  exact convex_halfSpace_le (innerₛₗ ℝ u).isLinear _
theorem Sit.nor_stena (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hO : Vnejsi V h.sepC O) {d : {z // z ∈ contactDarts C}} (hd : d ∉ O) {x : ℝ²}
    (hx : x ∈ obal h.sepC d) : ⟪x - d.1.1, nor d⟫_ℝ ≤ 0 := by
  refine convexHull_min ?_ (polorovina _ _) hx
  rintro _ ⟨e, he, rfl⟩
  have hdf : d ∈ orbitOf (CombMap.phi (mapa C h.sepC)) d := (H1Planar.mem_orbitOf_iff _).mpr .rfl
  rw [mem_ofPred_eq, inner_nor]
  exact h.konvexni htri hO ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
    (fun e => hd (e ▸ hdf)) hdf ((H1Planar.mem_orbitOf_iff _).mpr he)
theorem Sit.nor_rafek (h : Sit A V I C) (hO : Vnejsi V h.sepC O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ O) {x : ℝ²} (hx : x ∈ convexHull ℝ (C : Set ℝ²)) :
    0 ≤ ⟪x - d.1.1, nor d⟫_ℝ := by
  have : x ∈ {x : ℝ² | ⟪x - d.1.1, -nor d⟫_ℝ ≤ 0} := by
    refine convexHull_min (fun y hy => ?_) (polorovina _ _) hx
    rw [mem_ofPred_eq, inner_neg_right, inner_nor, neg_nonpos]
    by_cases h1 : y = d.1.1
    · simp [h1, det2]
    by_cases h2 : y = d.1.2
    · rw [h2]; exact (H1Planar.det2_self (vek d)).ge
    exact ((hO.2.2 d hd).2 y hy h1 h2).le
  rwa [mem_ofPred_eq, inner_neg_right, neg_nonpos] at this
end Most
end
section
open Set Metric EuclideanGeometry Real Filter
open scoped InnerProductSpace Topology
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma NonCrossing
  NonCrossing.toCombMap contactDarts det2 asComplex asComplex_norm GraphConnected
  dartArgument edgeArgument CombMap.cornerExcess NonCrossing.mem_V
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f g : Finset {z // z ∈ contactDarts C}}
def St (f : Finset {z // z ∈ contactDarts C}) : Set ℝ² := {x | ∀ d ∈ f, ⟪x - d.1.1, nor d⟫_ℝ < 0}
def Uvnitr (O : Finset {z // z ∈ contactDarts C}) : Set ℝ² :=
  {x | ∀ d ∈ O, 0 < ⟪x - d.1.1, nor d⟫_ℝ}
def Mimo (C : Finset ℝ²) (x : ℝ²) : Prop := ∀ e ∈ contactDarts C, x ∉ segment ℝ e.1 e.2
noncomputable def W (x : ℝ²) (f : Finset {z // z ∈ contactDarts C}) : ℝ :=
  ∑ e ∈ f, dartArgument (asComplex x) e.1
theorem uvnitr_open (O : Finset {z // z ∈ contactDarts C}) : IsOpen (Uvnitr O) := by
  have : Uvnitr O = ⋂ d ∈ O, {x | 0 < ⟪x - d.1.1, nor d⟫_ℝ} := by ext; simp [Uvnitr]
  rw [this]
  exact isOpen_biInter_finset fun d _ => isOpen_lt continuous_const (by fun_prop)
theorem mimo_open (C : Finset ℝ²) : IsOpen {x | Mimo C x} := by
  have : {x | Mimo C x} = ⋂ e ∈ contactDarts C, (segment ℝ e.1 e.2)ᶜ := by ext; simp [Mimo]
  rw [this]
  exact isOpen_biInter_finset fun e _ => by
    rw [isOpen_compl_iff, ← closure_openSegment]; exact isClosed_closure
theorem ostre {U : Set ℝ²} (hU : IsOpen U) {a n x : ℝ²} (hn : ‖n‖ = 1) (hx : x ∈ U)
    (h : ∀ y ∈ U, ⟪y - a, n⟫_ℝ ≤ 0) : ⟪x - a, n⟫_ℝ < 0 := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp hU x hx
  have := h (x + (ε / 2) • n) (hb (by
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, hn, Real.norm_eq_abs,
      abs_of_pos (by linarith)]; linarith))
  rw [show x + (ε / 2) • n - a = x - a + (ε / 2) • n by abel, inner_add_left, inner_smul_left,
    real_inner_self_eq_norm_sq, hn] at this
  simp only [conj_trivial] at this
  linarith
theorem mimo_primky (L : Finset (ℝ² × ℝ)) (hL : ∀ l ∈ L, l.1 ≠ 0) :
    Dense {x : ℝ² | ∀ l ∈ L, ⟪x, l.1⟫_ℝ ≠ l.2} := by
  have : {x : ℝ² | ∀ l ∈ L, ⟪x, l.1⟫_ℝ ≠ l.2} = ⋂ l ∈ (L : Set (ℝ² × ℝ)), {x | ⟪x, l.1⟫_ℝ ≠ l.2} := by
    ext; simp
  rw [this]
  refine dense_biInter_of_isOpen (fun l _ => isOpen_ne_fun (by fun_prop) continuous_const)
    L.countable_toSet fun l hl => ?_
  have h0 : 0 < ‖l.1‖ := norm_pos_iff.mpr (hL l hl)
  refine Metric.dense_iff.mpr fun x r hr => ?_
  by_cases hx : ⟪x, l.1⟫_ℝ = l.2
  · refine ⟨x + (r / (2 * ‖l.1‖)) • l.1, ?_, fun h => ?_⟩
    · rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
        abs_of_pos (by positivity)]
      field_simp; linarith
    · have h' : ⟪x + (r / (2 * ‖l.1‖)) • l.1, l.1⟫_ℝ = l.2 := h
      rw [inner_add_left, hx, inner_smul_left, real_inner_self_eq_norm_sq] at h'
      have : 0 < r / (2 * ‖l.1‖) * ‖l.1‖ ^ 2 := by positivity
      simp only [conj_trivial] at h'
      linarith
  · exact ⟨x, mem_ball_self hr, hx⟩
theorem orbita (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact ((H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd)).symm
theorem neprazdna (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) : ∃ d, d ∈ f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact ⟨x, (H1Planar.mem_orbitOf_iff _).mpr .rfl⟩
theorem jina_stena (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep)))
    (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hne : f ≠ O) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : d ∉ O := fun h => hne ((orbita hf hd).symm.trans (orbita hO h))
theorem W_lokalne (hsep : Sep C) {x : ℝ²} (hx : Mimo C x) {U : Set ℝ²} (hU : IsOpen U)
    (hxU : x ∈ U) : ∃ ε > 0, ball x ε ⊆ U ∧ ∀ y ∈ ball x ε, Mimo C y ∧
      ∀ f ∈ orbitsOf (CombMap.phi (mapa C hsep)), W y f = W x f := by
  obtain ⟨ε, he, hb⟩ := Metric.isOpen_iff.mp (hU.inter (mimo_open C)) x ⟨hxU, hx⟩
  refine ⟨ε, he, fun y hy => (hb hy).1, fun y hy => ⟨(hb hy).2, fun f hf => ?_⟩⟩
  exact H1Planar.L3Two.geometric_dartArgument_eq_of_isPreconnected (mapa C hsep) hf
    (convex_ball x ε).isPreconnected (fun p hp a _ => (hb hp).2 _ a.2) hy (mem_ball_self he)
theorem W_obal {d : {z // z ∈ contactDarts C}} {x : ℝ²}
    (h : W x (orbitOf (CombMap.phi (mapa C hsep)) d) ≠ 0) : x ∈ obal hsep d := by
  have lin : IsLinearMap ℝ asComplex :=
    ⟨fun a b => by apply Complex.ext <;> simp [asComplex],
      fun c a => by apply Complex.ext <;> simp [asComplex]⟩
  have inj : Function.Injective asComplex := fun a b e => by
    ext i; fin_cases i
    · exact congrArg Complex.re e
    · exact congrArg Complex.im e
  by_contra hx
  refine h (H1Planar.L3Two.sum_edgeArgument_eq_zero_of_not_mem_convexHull
    (CombMap.phi (mapa C hsep)) (fun a => asComplex a.1.1) (fun a => asComplex a.1.2)
    (fun a => congrArg asComplex (phi1 hsep a)) ((H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩)
    fun hh => hx ?_)
  have e : (fun a : {z // z ∈ contactDarts C} => asComplex a.1.1) ''
      (orbitOf (CombMap.phi (mapa C hsep)) d : Set _) =
      asComplex '' {p | ∃ g, (CombMap.phi (mapa C hsep)).SameCycle d g ∧ g.1.1 = p} := by
    ext z; constructor
    · rintro ⟨a, ha, rfl⟩; exact ⟨_, ⟨a, (H1Planar.mem_orbitOf_iff _).mp ha, rfl⟩, rfl⟩
    · rintro ⟨_, ⟨a, ha, rfl⟩, rfl⟩; exact ⟨a, (H1Planar.mem_orbitOf_iff _).mpr ha, rfl⟩
  rw [e, ← lin.image_convexHull] at hh
  obtain ⟨y, hy, hxy⟩ := hh
  exact inj hxy ▸ hy
theorem W_neg (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {x : ℝ²} (hx : x ∈ St f) :
    W x f < 0 := by
  refine Finset.sum_neg (fun e he => ?_) (neprazdna hf)
  have h := hx e he
  rw [inner_nor] at h
  change edgeArgument (asComplex e.1.1) (asComplex e.1.2) (asComplex x) < 0
  have hn : asComplex e.1.1 ≠ asComplex x := fun hh => by
    have h0 : x 0 = e.1.1 0 := (congrArg Complex.re hh).symm
    have h1 : x 1 = e.1.1 1 := (congrArg Complex.im hh).symm
    simp [det2, h0, h1] at h
  change Complex.arg _ < 0
  rw [Complex.arg_neg_iff, H1Planar.L3Two.dartRatio_im]
  refine div_neg_of_neg_of_pos ?_ (Complex.normSq_pos.mpr (sub_ne_zero.mpr hn))
  simpa [det2, vek, asComplex] using h
theorem primka_tyce {u v : ℝ²} (h : u ≠ v) {x : ℝ²} (hx : x ∈ segment ℝ u v) :
    !₂[-((v - u) 1), (v - u) 0] ≠ (0 : ℝ²) ∧
      ⟪x, !₂[-((v - u) 1), (v - u) 0]⟫_ℝ = ⟪u, !₂[-((v - u) 1), (v - u) 0]⟫_ℝ := by
  constructor
  · intro e
    have e0 := congrArg (fun z : ℝ² => z 0) e
    have e1 := congrArg (fun z : ℝ² => z 1) e
    simp at e0 e1
    exact h (by ext i; fin_cases i <;> simp <;> linarith)
  · have := H1Planar.L3Two.det_zero_on_segment hx
    simp only [PiLp.inner_apply, Fin.sum_univ_two]
    simp [det2] at this ⊢
    linarith
theorem Sit.jedina (h : Sit A V I C) (hO : Vnejsi V h.sepC O) {x : ℝ²} (hx : x ∈ Uvnitr O)
    (hm : Mimo C x) : ∃ f ∈ orbitsOf (CombMap.phi (mapa C h.sepC)), f ≠ O ∧ W x f = -(2 * π) ∧
      ∀ g ∈ orbitsOf (CombMap.phi (mapa C h.sepC)), g ≠ O → g ≠ f → W x g = 0 := by
  classical
  have hE := H1Planar.contactDarts_nonCrossing h.sepC
  obtain ⟨m, _, d, inj, h1, h2, h3, h4, -⟩ := h.cyklus hO
  obtain ⟨T, hT, hGT, hmax⟩ := H1Planar.NonCrossing.exists_maximal_extension hE
  obtain ⟨ε, he, hU, hloc⟩ := W_lokalne h.sepC hm (uvnitr_open O) hx
  let L : Finset (ℝ² × ℝ) :=
    T.image (fun z => (!₂[-((z.2 - z.1) 1), (z.2 - z.1) 0],
      ⟪z.1, !₂[-((z.2 - z.1) 1), (z.2 - z.1) 0]⟫_ℝ)) ∪
    Finset.univ.image fun i => (!₂[0, 1], (d i).1.1 1)
  have hL : ∀ l ∈ L, l.1 ≠ 0 := by
    intro l hl
    rcases Finset.mem_union.mp hl with hl | hl <;> obtain ⟨z, hz, rfl⟩ := Finset.mem_image.mp hl
    · exact (primka_tyce (NonCrossing.mem_V hT z hz).2.2 (left_mem_segment ℝ _ _)).1
    · intro e; simpa using congrArg (fun z : ℝ² => z 1) e
  obtain ⟨q, hqL, hq⟩ := (mimo_primky L hL).inter_open_nonempty _ isOpen_ball ⟨x, mem_ball_self he⟩ |>.imp
    fun _ h => And.symm h
  have hqT : ∀ z ∈ T, asComplex q ∉ segment ℝ (asComplex z.1) (asComplex z.2) := fun z hz hh =>
    hqL _ (Finset.mem_union_left _ (Finset.mem_image_of_mem _ hz))
      (primka_tyce (NonCrossing.mem_V hT z hz).2.2 ((H1Planar.L3Two.asComplex_mem_segments _ _ _).1.mp hh)).2
  have hqg : ∀ i, (d i).1.1 1 ≠ q 1 := fun i hh =>
    hqL _ (Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ i))) (by
      rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [hh])
  have hin : ∀ i, 0 < det2 ((d i).1.2 - (d i).1.1) (q - (d i).1.1) := fun i => by
    have := hU hq (d i) (h4 i)
    rwa [inner_nor] at this
  have hc := h.card_C
  have hv := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have out := H1Planar.L3Two.exterior_dartArgument_eq_two_pi_of_supporting_cycle hE d inj h1 h2 h3
    q hin hqg 0
  have pos := (H1Planar.L3Two.exterior_orbit_of_supporting_cycle hT
    (fun i => ⟨(d i).1, hGT (d i).2⟩) h1 h2 h3 0).2 0
  obtain ⟨F, ⟨hF, hW, hz⟩, -⟩ := H1Planar.L3Two.existsUnique_negative_orbit_of_maximal_extension hE
    (by omega) h.connected (d 0) (asComplex q) hT hGT hmax hqT pos out
  have ho : orbitOf (CombMap.phi (mapa C h.sepC)) (d 0) = O := orbita hO.1 (h4 0)
  obtain ⟨hne, hF⟩ := Finset.mem_erase.mp hF
  refine ⟨F, hF, fun e => hne (e.trans ho.symm), ?_, fun g hg hgO hgF => ?_⟩
  · rw [← (hloc q hq).2 F hF]; exact hW
  · rw [← (hloc q hq).2 g hg]
    exact hz g (Finset.mem_erase.mpr ⟨fun e => hgO (e.trans ho), hg⟩) hgF
theorem st_obal (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}}
    (hd : d ∈ f) : St f ⊆ obal hsep d := fun x hx =>
  W_obal (by rw [orbita hf hd]; exact (W_neg hf hx).ne)
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
include htri
theorem Sit.B6 (h : Sit A V I C) (hO : Vnejsi V h.sepC O) {x : ℝ²} (hx : x ∈ Uvnitr O)
    (hm : Mimo C x) :
    ∃! f, f ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) ∧ f ≠ O ∧ x ∈ St f := by
  obtain ⟨F, hF, hFO, hW, -⟩ := h.jedina hO hx hm
  obtain ⟨ε, he, -, hloc⟩ := W_lokalne h.sepC hm isOpen_univ (mem_univ x)
  refine ⟨F, ⟨hF, hFO, fun d hd => ?_⟩, fun g ⟨hg, hgO, hxg⟩ => ?_⟩
  · refine ostre isOpen_ball (norma_nor d) (mem_ball_self he) fun y hy =>
      h.nor_stena htri hO (jina_stena hF hO.1 hFO hd) (W_obal ?_)
    rw [orbita hF hd, (hloc y hy).2 F hF, hW]
    linarith [pi_pos]
  · obtain ⟨F', _, _, _, hz⟩ := h.jedina hO hx hm
    have e1 : g = F' := by by_contra hh; exact (W_neg hg hxg).ne (hz g hg hgO hh)
    have e2 : F = F' := by
      by_contra hh
      have := hz F hF hFO hh
      linarith [pi_pos]
    exact e1.trans e2.symm
end Most
end
section
open Set Metric MeasureTheory Real
open scoped ENNReal
namespace Izodiam
theorem radial (F : ℝ → ℝ≥0∞) (b : ℝ) (hb : 0 ≤ b) (h1 : ∀ r, 0 < r → F r ≤ ENNReal.ofReal r)
    (h2 : ∀ r, 0 < r → b < r ^ 2 → F r = 0) :
    ∫⁻ r in Ioi (0:ℝ), F r ≤ ENNReal.ofReal (b / 2) := by
  have hint : Integrable (fun r : ℝ => r) (volume.restrict (Ioc 0 (√b))) :=
    continuous_id.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 (√b))] fun r : ℝ => r :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => hr.1.le)
  calc ∫⁻ r in Ioi (0:ℝ), F r
      ≤ ∫⁻ r in Ioi (0:ℝ), (Ioc 0 (√b)).indicator (fun r => ENNReal.ofReal r) r :=
        setLIntegral_mono' measurableSet_Ioi fun r hr => by
          by_cases hr2 : r ≤ √b
          · have hm : r ∈ Ioc 0 (√b) := ⟨hr, hr2⟩
            rw [Set.indicator_of_mem hm]; exact h1 r hr
          · rw [h2 r hr ((Real.sqrt_lt' hr).mp (not_le.mp hr2))]; exact bot_le
    _ ≤ ∫⁻ r, (Ioc 0 (√b)).indicator (fun r => ENNReal.ofReal r) r := setLIntegral_le_lintegral _ _
    _ = ∫⁻ r in Ioc 0 (√b), ENNReal.ofReal r := lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (b / 2) := by
        rw [← ofReal_integral_eq_lintegral_ofReal hint hnn]
        congr 1
        rw [← intervalIntegral.integral_of_le (Real.sqrt_nonneg b), integral_id, Real.sq_sqrt hb]
        ring
noncomputable def G (K : Set (ℝ × ℝ)) (θ : ℝ) : ℝ≥0∞ :=
  ∫⁻ r in Ioi (0:ℝ), ENNReal.ofReal r * K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * cos θ, r * sin θ)
theorem par (K : Set (ℝ × ℝ)) (d : ℝ) (h0 : ((0:ℝ), (0:ℝ)) ∈ K)
    (hd : ∀ p ∈ K, ∀ q ∈ K, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2) (θ : ℝ) :
    G K θ + G K (θ + π / 2) ≤ ENNReal.ofReal (d ^ 2 / 2) := by
  have hF1 : ∀ φ r : ℝ, ENNReal.ofReal r * K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * cos φ, r * sin φ)
      ≤ ENNReal.ofReal r := fun φ r => by
    by_cases h : (r * cos φ, r * sin φ) ∈ K
    · rw [Set.indicator_of_mem h]; simp
    · rw [Set.indicator_of_notMem h]; simp
  have hF0 : ∀ φ r : ℝ, (r * cos φ, r * sin φ) ∉ K →
      ENNReal.ofReal r * K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * cos φ, r * sin φ) = 0 :=
    fun φ r h => by rw [Set.indicator_of_notMem h, mul_zero]
  have hr0 : ∀ φ r : ℝ, (r * cos φ, r * sin φ) ∈ K → r ^ 2 ≤ d ^ 2 := fun φ r h => by
    have := hd _ h _ h0
    have e : (r * cos φ - 0) ^ 2 + (r * sin φ - 0) ^ 2 = r ^ 2 := by
      linear_combination r ^ 2 * sin_sq_add_cos_sq φ
    simp only at this
    linarith
  set S : Set ℝ := insert 0 {x | ∃ r, 0 < r ∧ (r * cos θ, r * sin θ) ∈ K ∧ x = r ^ 2} with hS
  have hSd : ∀ x ∈ S, x ≤ d ^ 2 := by
    rintro x (rfl | ⟨r, -, hr, rfl⟩)
    · positivity
    · exact hr0 θ r hr
  have hbdd : BddAbove S := ⟨d ^ 2, hSd⟩
  have hne : S.Nonempty := ⟨0, Set.mem_insert _ _⟩
  have ha0 : 0 ≤ sSup S := le_csSup hbdd (Set.mem_insert _ _)
  have ha1 : sSup S ≤ d ^ 2 := csSup_le hne hSd
  have g1 : G K θ ≤ ENNReal.ofReal (sSup S / 2) :=
    radial _ _ ha0 (fun r _ => hF1 θ r) fun r hr hlt => hF0 θ r fun h =>
      absurd (le_csSup hbdd (Set.mem_insert_of_mem _ ⟨r, hr, h, rfl⟩)) (not_le.mpr hlt)
  have g2 : G K (θ + π / 2) ≤ ENNReal.ofReal ((d ^ 2 - sSup S) / 2) :=
    radial _ _ (by linarith) (fun r _ => hF1 _ r) fun r hr hlt => hF0 _ r fun h => by
      have hle : sSup S ≤ d ^ 2 - r ^ 2 := csSup_le hne (by
        rintro x (rfl | ⟨r1, -, hr1, rfl⟩)
        · linarith [hr0 _ r h]
        · have := hd _ hr1 _ h
          rw [cos_add_pi_div_two, sin_add_pi_div_two] at this
          have e : (r1 * cos θ - r * -sin θ) ^ 2 + (r1 * sin θ - r * cos θ) ^ 2
              = r1 ^ 2 + r ^ 2 := by
            linear_combination (r1 ^ 2 + r ^ 2) * sin_sq_add_cos_sq θ
          simp only at this
          linarith)
      linarith
  calc G K θ + G K (θ + π / 2)
      ≤ ENNReal.ofReal (sSup S / 2) + ENNReal.ofReal ((d ^ 2 - sSup S) / 2) := add_le_add g1 g2
    _ = ENNReal.ofReal (d ^ 2 / 2) := by
        rw [← ENNReal.ofReal_add (by positivity) (by linarith)]; congr 1; ring
theorem jadro (K : Set (ℝ × ℝ)) (hK : MeasurableSet K) (d : ℝ) (h0 : ((0:ℝ), (0:ℝ)) ∈ K)
    (hup : ∀ p ∈ K, 0 ≤ p.2)
    (hd : ∀ p ∈ K, ∀ q ∈ K, (p.1 - q.1) ^ 2 + (p.2 - q.2) ^ 2 ≤ d ^ 2) :
    volume K ≤ ENNReal.ofReal (π * d ^ 2 / 4) := by
  have e1 : volume K = ∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) := by
    rw [lintegral_comp_polarCoord_symm, lintegral_indicator_one hK]
  have hmeas : Measurable fun p : ℝ × ℝ =>
      ENNReal.ofReal p.1 • K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) := by
    simp only [smul_eq_mul]
    exact (ENNReal.measurable_ofReal.comp measurable_fst).mul
      ((measurable_one.indicator hK).comp continuous_polarCoord_symm.measurable)
  have e2 : (∫⁻ p in polarCoord.target,
      ENNReal.ofReal p.1 • K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p))
      = ∫⁻ θ in Ioo (-π) π, G K θ := by
    rw [polarCoord_target, Measure.volume_eq_prod, ← Measure.prod_restrict,
      lintegral_prod_symm _ hmeas.aemeasurable]
    rfl
  have hneg : ∀ θ ∈ Ioo (-π) 0, G K θ = 0 := fun θ hθ => by
    have hz : ∀ r ∈ Ioi (0:ℝ), ENNReal.ofReal r
        * K.indicator (1 : ℝ × ℝ → ℝ≥0∞) (r * cos θ, r * sin θ) = 0 := fun r hr => by
      have hn : (r * cos θ, r * sin θ) ∉ K := fun h => by
        have h1 := hup _ h
        have hs : sin θ < 0 := Real.sin_neg_of_neg_of_neg_pi_lt hθ.2 hθ.1
        have := mul_neg_of_pos_of_neg (mem_Ioi.mp hr) hs
        simp only at h1
        linarith
      rw [Set.indicator_of_notMem hn, mul_zero]
    unfold G
    rw [setLIntegral_congr_fun measurableSet_Ioi hz]
    simp
  have hshift : ∫⁻ θ in Ioc (π / 2) π, G K θ ≤ ∫⁻ θ in Icc 0 (π / 2), G K (θ + π / 2) :=
    calc ∫⁻ θ in Ioc (π / 2) π, G K θ
        = ∫⁻ θ, (Ioc (π / 2) π).indicator (G K) θ := (lintegral_indicator measurableSet_Ioc _).symm
      _ = ∫⁻ θ, (Ioc (π / 2) π).indicator (G K) (θ + π / 2) :=
          (lintegral_add_right_eq_self _ _).symm
      _ ≤ ∫⁻ θ, (Icc 0 (π / 2)).indicator (fun θ => G K (θ + π / 2)) θ :=
          lintegral_mono fun θ => by
            by_cases h : θ + π / 2 ∈ Ioc (π / 2) π
            · have hm : θ ∈ Icc 0 (π / 2) := ⟨by linarith [h.1], by linarith [h.2]⟩
              rw [Set.indicator_of_mem h, Set.indicator_of_mem hm]
            · rw [Set.indicator_of_notMem h]; exact bot_le
      _ = ∫⁻ θ in Icc 0 (π / 2), G K (θ + π / 2) := lintegral_indicator measurableSet_Icc _
  calc volume K = ∫⁻ θ in Ioo (-π) π, G K θ := e1.trans e2
    _ ≤ ∫⁻ θ in Ioo (-π) 0 ∪ (Icc 0 (π / 2) ∪ Ioc (π / 2) π), G K θ :=
        lintegral_mono_set fun θ hθ => by
          rcases lt_or_ge θ 0 with h | h
          · exact Or.inl ⟨hθ.1, h⟩
          rcases le_or_gt θ (π / 2) with h' | h'
          · exact Or.inr (Or.inl ⟨h, h'⟩)
          · exact Or.inr (Or.inr ⟨h', hθ.2.le⟩)
    _ ≤ (∫⁻ θ in Ioo (-π) 0, G K θ)
        + ((∫⁻ θ in Icc 0 (π / 2), G K θ) + ∫⁻ θ in Ioc (π / 2) π, G K θ) :=
        (lintegral_union_le _ _ _).trans (add_le_add le_rfl (lintegral_union_le _ _ _))
    _ = (∫⁻ θ in Icc 0 (π / 2), G K θ) + ∫⁻ θ in Ioc (π / 2) π, G K θ := by
        rw [setLIntegral_congr_fun measurableSet_Ioo hneg]; simp
    _ ≤ (∫⁻ θ in Icc 0 (π / 2), G K θ) + ∫⁻ θ in Icc 0 (π / 2), G K (θ + π / 2) :=
        add_le_add le_rfl hshift
    _ ≤ ∫⁻ θ in Icc 0 (π / 2), (G K θ + G K (θ + π / 2)) := le_lintegral_add _ _
    _ ≤ ∫⁻ _ in Icc 0 (π / 2), ENNReal.ofReal (d ^ 2 / 2) := lintegral_mono fun θ => par K d h0 hd θ
    _ = ENNReal.ofReal (π * d ^ 2 / 4) := by
        rw [setLIntegral_const, Real.volume_Icc, ← ENNReal.ofReal_mul (by positivity)]
        congr 1; ring
abbrev E2 := EuclideanSpace ℝ (Fin 2)
theorem dist_sq (p q : E2) : dist p q ^ 2 = (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two]
  simp only [Real.dist_eq, sq_abs]
theorem izodiam_kompakt (K : Set E2) (hK : IsCompact K) (d : ℝ)
    (hd : ∀ p ∈ K, ∀ q ∈ K, dist p q ≤ d) : volume K ≤ ENNReal.ofReal (π * d ^ 2 / 4) := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp
  obtain ⟨O, hO, hmin⟩ := hK.exists_isMinOn hne
    (show ContinuousOn (fun p : E2 => p 1) K by fun_prop)
  have hd0 : 0 ≤ d := by have := hd O hO O hO; rwa [dist_self] at this
  let φ : E2 → ℝ × ℝ := fun p => MeasurableEquiv.finTwoArrow (WithLp.ofLp (p + -O))
  have hφ : ∀ p, φ p = (p 0 - O 0, p 1 - O 1) := fun p => by
    simp [φ, MeasurableEquiv.finTwoArrow, sub_eq_add_neg]
  have hmp : MeasurePreserving φ volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp
      ((PiLp.volume_preserving_ofLp (Fin 2)).comp (measurePreserving_add_right volume (-O)))
  have hinj : Function.Injective φ := fun p q h => by
    rw [hφ, hφ, Prod.mk.injEq] at h
    ext i; fin_cases i
    · simpa using h.1
    · simpa using h.2
  have hcont : Continuous φ := by
    have : φ = fun p => (p 0 - O 0, p 1 - O 1) := funext hφ
    rw [this]; fun_prop
  have hmeasK : MeasurableSet (φ '' K) := (hK.image hcont).isClosed.measurableSet
  have hvol : volume K = volume (φ '' K) := by
    rw [← hmp.measure_preimage hmeasK.nullMeasurableSet, Set.preimage_image_eq K hinj]
  rw [hvol]
  refine jadro _ hmeasK d ⟨O, hO, by rw [hφ]; simp⟩ ?_ ?_
  · rintro _ ⟨p, hp, rfl⟩
    rw [hφ]
    have := hmin hp
    simp only [Set.mem_ofPred_eq] at this
    simpa using this
  · rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩
    rw [hφ, hφ]
    have h1 := hd p hp q hq
    have h2 := dist_sq p q
    have h3 : dist p q ^ 2 ≤ d ^ 2 := pow_le_pow_left₀ dist_nonneg h1 2
    simp only
    nlinarith
theorem izodiam (s : Set E2) (d : ℝ) (hb : Bornology.IsBounded s) (hd : diam s ≤ d) :
    volume s ≤ ENNReal.ofReal (π * d ^ 2 / 4) :=
  (measure_mono subset_closure).trans <|
    izodiam_kompakt (closure s) (isCompact_of_isClosed_isBounded isClosed_closure hb.closure) d
      fun p hp q hq => (dist_le_diam_of_mem hb.closure hp hq).trans (by rwa [diam_closure])
end Izodiam
end
section
open Set Metric MeasureTheory Real
open scoped ENNReal InnerProductSpace
namespace Bunky
abbrev E2 := EuclideanSpace ℝ (Fin 2)
noncomputable def R : ℝ := 1 / √3
noncomputable def lam : ℝ := 1 / 6 - √3 / (4 * π)
noncomputable def w (a : ℝ) : ℝ := π / 6 * (2 * R - a) / (2 * R - 1)
theorem R_pos : 0 < R := by unfold R; positivity
theorem R_sq : R ^ 2 = 1 / 3 := by
  unfold R; rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
theorem R_gt : 1 / 2 < R := by
  by_contra h; push Not at h; nlinarith [R_sq, R_pos]
theorem R_lt : R < 7 / 12 := by
  by_contra h; push Not at h; nlinarith [R_sq, R_pos]
theorem meas_le_lt {α : Type*} [MeasurableSpace α] {f g f' g' : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g') :
    MeasurableSet {z | f z ≤ g z ∧ f' z < g' z} :=
  (measurableSet_le hf hg).inter (measurableSet_lt hf' hg')
theorem meas_lt_lt {α : Type*} [MeasurableSpace α] {f g f' g' : α → ℝ} (hf : Measurable f)
    (hg : Measurable g) (hf' : Measurable f') (hg' : Measurable g') :
    MeasurableSet {z | f z < g z ∧ f' z < g' z} :=
  (measurableSet_lt hf hg).inter (measurableSet_lt hf' hg')
theorem inner_coord (x y : E2) : ⟪x, y⟫_ℝ = x 0 * y 0 + x 1 * y 1 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two]
  ring
theorem norm_sq_coord (x : E2) : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_coord]; ring
theorem rot (c s : ℝ) (h : c ^ 2 + s ^ 2 = 1) :
    MeasurePreserving (fun y : E2 => (c * y 0 + s * y 1, -s * y 0 + c * y 1)) volume volume := by
  set M : Matrix (Fin 2) (Fin 2) ℝ := !![c, s; -s, c] with hM
  have hdet : M.det = 1 := by rw [hM, Matrix.det_fin_two_of]; linear_combination h
  have hmap : Measure.map (Matrix.toLin' M) volume = volume := by
    rw [Real.map_matrix_volume_pi_eq_smul_volume_pi (by rw [hdet]; norm_num), hdet]; simp
  have h1 : MeasurePreserving (Matrix.toLin' M) (volume : Measure (Fin 2 → ℝ)) volume :=
    ⟨(LinearMap.continuous_of_finiteDimensional _).measurable, hmap⟩
  have h2 : MeasurePreserving
      (fun y : E2 => MeasurableEquiv.finTwoArrow (Matrix.toLin' M (WithLp.ofLp y))) volume volume :=
    (volume_preserving_finTwoArrow ℝ).comp (h1.comp (PiLp.volume_preserving_ofLp (Fin 2)))
  have e : (fun y : E2 => (c * y 0 + s * y 1, -s * y 0 + c * y 1))
      = fun y : E2 => MeasurableEquiv.finTwoArrow (Matrix.toLin' M (WithLp.ofLp y)) := by
    funext y
    simp [hM, MeasurableEquiv.finTwoArrow, Matrix.toLin'_apply, Matrix.mulVec, dotProduct,
      Fin.sum_univ_two]
  rw [e]; exact h2
theorem cap_one : ∫ t in (1 / 2 : ℝ)..R, 2 * √(R ^ 2 - t ^ 2) = π / 18 - √3 / 12 := by
  have hs : R * sin (π / 3) = 1 / 2 := by
    rw [sin_pi_div_three]; unfold R; field_simp
  have key : ∫ φ in (π / 3)..(π / 2), 2 * √(R ^ 2 - (R * sin φ) ^ 2) * (R * cos φ)
      = ∫ t in (R * sin (π / 3))..(R * sin (π / 2)), 2 * √(R ^ 2 - t ^ 2) :=
    intervalIntegral.integral_comp_mul_deriv (f := fun φ => R * sin φ) (f' := fun φ => R * cos φ)
      (g := fun t => 2 * √(R ^ 2 - t ^ 2))
      (fun x _ => (hasDerivAt_sin x).const_mul R) (by fun_prop) (by fun_prop)
  rw [hs, sin_pi_div_two, mul_one] at key
  rw [← key]
  have e : ∀ φ ∈ uIcc (π / 3) (π / 2),
      2 * √(R ^ 2 - (R * sin φ) ^ 2) * (R * cos φ) = 2 * R ^ 2 * cos φ ^ 2 := by
    intro φ hφ
    rw [uIcc_of_le (by linarith [pi_pos])] at hφ
    have hc : 0 ≤ cos φ := cos_nonneg_of_mem_Icc ⟨by linarith [hφ.1, pi_pos], hφ.2⟩
    have : R ^ 2 - (R * sin φ) ^ 2 = (R * cos φ) ^ 2 := by
      linear_combination (-(R ^ 2)) * sin_sq_add_cos_sq φ
    rw [this, Real.sqrt_sq (mul_nonneg R_pos.le hc)]; ring
  rw [intervalIntegral.integral_congr e, intervalIntegral.integral_const_mul, integral_cos_sq, R_sq,
    cos_pi_div_two, sin_pi_div_two, cos_pi_div_three, sin_pi_div_three]
  ring
theorem cap_chord (c : ℝ) (h1 : 1 / 2 ≤ c) (h2 : c ≤ R) :
    ∫ t in c..R, 2 * √(R ^ 2 - t ^ 2) ≤ (R - c) / (R - 1 / 2) * (π / 18 - √3 / 12) := by
  set g : ℝ → ℝ := fun t => 2 * √(R ^ 2 - t ^ 2) with hg
  have hgc : Continuous g := by fun_prop
  have hi : ∀ a b : ℝ, IntervalIntegrable g volume a b := fun a b => hgc.intervalIntegrable a b
  have hanti : ∀ s t : ℝ, 0 ≤ s → s ≤ t → g t ≤ g s := fun s t hs hst =>
    mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by nlinarith)) (by norm_num)
  have I1 : (c - 1 / 2) * g c ≤ ∫ t in (1 / 2 : ℝ)..c, g t := by
    have := intervalIntegral.integral_mono_on h1 (intervalIntegrable_const (c := g c)) (hi _ _)
      (fun x hx => hanti x c (by linarith [hx.1]) hx.2)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have I2 : ∫ t in c..R, g t ≤ (R - c) * g c := by
    have := intervalIntegral.integral_mono_on h2 (hi _ _) (intervalIntegrable_const (c := g c))
      (fun x hx => hanti c x (by linarith) hx.1)
    rwa [intervalIntegral.integral_const, smul_eq_mul] at this
  have hsum : (∫ t in (1 / 2 : ℝ)..c, g t) + ∫ t in c..R, g t = π / 18 - √3 / 12 := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]; exact cap_one
  have hR := R_gt
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
  have e1 := mul_le_mul_of_nonneg_left I1 (sub_nonneg.mpr h2)
  have e2 := mul_le_mul_of_nonneg_left I2 (sub_nonneg.mpr h1)
  nlinarith
theorem usec_rovina (c : ℝ) (_h1 : 1 / 2 ≤ c) (h2 : c ≤ R) :
    volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1}
      ≤ ENNReal.ofReal (∫ t in c..R, 2 * √(R ^ 2 - t ^ 2)) := by
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1} :=
    meas_le_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hsec : ∀ s : ℝ, volume (Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1})
      ≤ (Ioc c R).indicator (fun s => ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2))) s := fun s => by
    by_cases hs : s ∈ Ioc c R
    · rw [Set.indicator_of_mem hs]
      refine (measure_mono (t := Icc (-√(R ^ 2 - s ^ 2)) (√(R ^ 2 - s ^ 2))) fun t ht => ?_).trans ?_
      · have h : s ^ 2 + t ^ 2 ≤ R ^ 2 := ht.1
        exact abs_le.mp (Real.abs_le_sqrt (by linarith))
      · rw [Real.volume_Icc]; apply le_of_eq; congr 1; ring
    · rw [Set.indicator_of_notMem hs]
      have : Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1} = ∅ :=
        Set.eq_empty_of_forall_notMem fun t ht => hs ⟨ht.2, by
          have h : s ^ 2 + t ^ 2 ≤ R ^ 2 := ht.1
          by_contra hlt; push Not at hlt
          nlinarith [sq_nonneg t, R_pos]⟩
      rw [this, measure_empty]
  have hint : Integrable (fun s => 2 * √(R ^ 2 - s ^ 2)) (volume.restrict (Ioc c R)) :=
    (by fun_prop : Continuous fun s : ℝ => 2 * √(R ^ 2 - s ^ 2)).integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc c R)] fun s => 2 * √(R ^ 2 - s ^ 2) :=
    ae_of_all _ fun s => by positivity
  rw [Measure.volume_eq_prod, Measure.prod_apply hmeas]
  calc ∫⁻ s, volume (Prod.mk s ⁻¹' {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ c < z.1})
      ≤ ∫⁻ s, (Ioc c R).indicator (fun s => ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2))) s :=
        lintegral_mono hsec
    _ = ∫⁻ s in Ioc c R, ENNReal.ofReal (2 * √(R ^ 2 - s ^ 2)) :=
        lintegral_indicator measurableSet_Ioc _
    _ = ENNReal.ofReal (∫ s in Ioc c R, 2 * √(R ^ 2 - s ^ 2)) :=
        (ofReal_integral_eq_lintegral_ofReal hint hnn).symm
    _ = _ := by rw [intervalIntegral.integral_of_le h2]
theorem usec_le (q : E2) (a : ℝ) (ha : ‖q‖ = a) (h1 : 1 ≤ a) (h2 : a ≤ 2 * R) :
    volume {y : E2 | ‖y‖ ≤ R ∧ a ^ 2 / 2 < ⟪y, q⟫_ℝ} ≤ ENNReal.ofReal (2 * lam * w a) := by
  have ha0 : 0 < a := by linarith
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = a ^ 2 := by rw [← norm_sq_coord, ha]
  have hu2 : (q 0 / a) ^ 2 + (q 1 / a) ^ 2 = 1 := by
    rw [div_pow, div_pow, ← add_div, hq2]; exact div_self (by positivity)
  have hmp := rot (q 0 / a) (q 1 / a) hu2
  have hmeas : MeasurableSet {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1} :=
    meas_le_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpre : {y : E2 | ‖y‖ ≤ R ∧ a ^ 2 / 2 < ⟪y, q⟫_ℝ}
      ⊆ (fun y : E2 => (q 0 / a * y 0 + q 1 / a * y 1, -(q 1 / a) * y 0 + q 0 / a * y 1)) ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1} := by
    rintro y ⟨hy1, hy2⟩
    refine ⟨?_, ?_⟩
    · have e : (q 0 / a * y 0 + q 1 / a * y 1) ^ 2 + (-(q 1 / a) * y 0 + q 0 / a * y 1) ^ 2
          = ‖y‖ ^ 2 := by
        rw [norm_sq_coord]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
      show (q 0 / a * y 0 + q 1 / a * y 1) ^ 2 + (-(q 1 / a) * y 0 + q 0 / a * y 1) ^ 2 ≤ R ^ 2
      rw [e]; exact pow_le_pow_left₀ (norm_nonneg y) hy1 2
    · show a / 2 < q 0 / a * y 0 + q 1 / a * y 1
      rw [inner_coord] at hy2
      have e : q 0 / a * y 0 + q 1 / a * y 1 = (y 0 * q 0 + y 1 * q 1) / a := by ring
      rw [e, lt_div_iff₀ ha0]; nlinarith
  have hR := R_gt
  have hfin : (R - a / 2) / (R - 1 / 2) * (π / 18 - √3 / 12) = 2 * lam * w a := by
    unfold lam w
    have h3 : R - 1 / 2 ≠ 0 := by linarith
    have h4 : 2 * R - 1 ≠ 0 := by linarith
    field_simp
    ring
  calc volume {y : E2 | ‖y‖ ≤ R ∧ a ^ 2 / 2 < ⟪y, q⟫_ℝ}
      ≤ volume ((fun y : E2 => (q 0 / a * y 0 + q 1 / a * y 1, -(q 1 / a) * y 0 + q 0 / a * y 1)) ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1}) := measure_mono hpre
    _ = volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 ≤ R ^ 2 ∧ a / 2 < z.1} :=
        hmp.measure_preimage hmeas.nullMeasurableSet
    _ ≤ ENNReal.ofReal (∫ t in (a / 2)..R, 2 * √(R ^ 2 - t ^ 2)) :=
        usec_rovina (a / 2) (by linarith) (by linarith)
    _ ≤ ENNReal.ofReal (2 * lam * w a) :=
        ENNReal.ofReal_le_ofReal ((cap_chord (a / 2) (by linarith) (by linarith)).trans hfin.le)
def kuzel (u : E2) (r : ℝ) : Set E2 := {y | ‖y‖ < 1 ∧ ‖y‖ * cos r < ⟪y, u⟫_ℝ}
theorem lint_id (b : ℝ) (hb : 0 ≤ b) :
    ∫⁻ r in Ioo (0:ℝ) b, ENNReal.ofReal r = ENNReal.ofReal (b ^ 2 / 2) := by
  have hint : Integrable (fun r : ℝ => r) (volume.restrict (Ioc 0 b)) :=
    continuous_id.integrableOn_Ioc
  have hnn : 0 ≤ᵐ[volume.restrict (Ioc 0 b)] fun r : ℝ => r :=
    (ae_restrict_iff' measurableSet_Ioc).mpr (ae_of_all _ fun r hr => hr.1.le)
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc, ← ofReal_integral_eq_lintegral_ofReal hint hnn,
    ← intervalIntegral.integral_of_le hb, integral_id]
  congr 1; ring
theorem kuzel_rovina (r : ℝ) (_h0 : 0 ≤ r) (h1 : r ≤ π) :
    ENNReal.ofReal r
      ≤ volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} := by
  set K0 : Set (ℝ × ℝ) := {z | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} with hK0
  have e0 : ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-r) r, ENNReal.ofReal p.1 = ENNReal.ofReal r := by
    rw [Measure.volume_eq_prod, ← Measure.prod_restrict]
    have := lintegral_prod_mul (μ := volume.restrict (Ioo (0:ℝ) 1))
      (ν := volume.restrict (Ioo (-r) r)) (f := fun x => ENNReal.ofReal x) (g := fun _ => 1)
      ENNReal.measurable_ofReal.aemeasurable aemeasurable_const
    simp only [mul_one] at this
    rw [this, lint_id 1 zero_le_one, lintegral_one, Measure.restrict_apply_univ, Real.volume_Ioo,
      ← ENNReal.ofReal_mul (by norm_num)]
    congr 1; ring
  calc ENNReal.ofReal r = ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-r) r, ENNReal.ofReal p.1 := e0.symm
    _ ≤ ∫⁻ p in Ioo (0:ℝ) 1 ×ˢ Ioo (-r) r,
          ENNReal.ofReal p.1 • K0.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) :=
        setLIntegral_mono' (measurableSet_Ioo.prod measurableSet_Ioo) fun p hp => by
          obtain ⟨⟨hp1, hp2⟩, hp3, hp4⟩ := hp
          have hc : cos r < cos p.2 := by
            rw [← cos_abs p.2]
            exact cos_lt_cos_of_nonneg_of_le_pi (abs_nonneg _) h1 (abs_lt.mpr ⟨hp3, hp4⟩)
          have hsq : (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 = p.1 ^ 2 := by
            linear_combination p.1 ^ 2 * sin_sq_add_cos_sq p.2
          have hmem : polarCoord.symm p ∈ K0 := by
            rw [polarCoord_symm_apply]
            refine ⟨?_, ?_⟩
            · show (p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2 < 1
              rw [hsq]; nlinarith
            · show √((p.1 * cos p.2) ^ 2 + (p.1 * sin p.2) ^ 2) * cos r < p.1 * cos p.2
              rw [hsq, Real.sqrt_sq hp1.le]
              exact mul_lt_mul_of_pos_left hc hp1
          rw [Set.indicator_of_mem hmem]; simp
    _ ≤ ∫⁻ p in polarCoord.target,
          ENNReal.ofReal p.1 • K0.indicator (1 : ℝ × ℝ → ℝ≥0∞) (polarCoord.symm p) :=
        lintegral_mono_set (by
          rw [polarCoord_target]
          exact Set.prod_mono Ioo_subset_Ioi_self (Ioo_subset_Ioo (by linarith) h1))
    _ = ∫⁻ p, K0.indicator 1 p := lintegral_comp_polarCoord_symm _
    _ ≤ volume K0 := lintegral_indicator_one_le K0
theorem kuzel_vol (u : E2) (hu : ‖u‖ = 1) (r : ℝ) (h0 : 0 ≤ r) (h1 : r ≤ π) :
    ENNReal.ofReal r ≤ volume (kuzel u r) := by
  have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by rw [← norm_sq_coord, hu]; norm_num
  have hmp := rot (u 0) (u 1) hu2
  have hmeas : MeasurableSet
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} :=
    meas_lt_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have hpre : (fun y : E2 => (u 0 * y 0 + u 1 * y 1, -u 1 * y 0 + u 0 * y 1)) ⁻¹'
      {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} ⊆ kuzel u r := by
    intro y hy
    have e : (u 0 * y 0 + u 1 * y 1) ^ 2 + (-u 1 * y 0 + u 0 * y 1) ^ 2 = ‖y‖ ^ 2 := by
      rw [norm_sq_coord]; linear_combination (y 0 ^ 2 + y 1 ^ 2) * hu2
    have h1' : (u 0 * y 0 + u 1 * y 1) ^ 2 + (-u 1 * y 0 + u 0 * y 1) ^ 2 < 1 := hy.1
    have h2' : √((u 0 * y 0 + u 1 * y 1) ^ 2 + (-u 1 * y 0 + u 0 * y 1) ^ 2) * cos r
        < u 0 * y 0 + u 1 * y 1 := hy.2
    rw [e] at h1' h2'
    rw [Real.sqrt_sq (norm_nonneg y)] at h2'
    refine ⟨by nlinarith [norm_nonneg y], ?_⟩
    rw [inner_coord]; linarith
  calc ENNReal.ofReal r ≤ volume {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1
        ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1} := kuzel_rovina r h0 h1
    _ = volume ((fun y : E2 => (u 0 * y 0 + u 1 * y 1, -u 1 * y 0 + u 0 * y 1)) ⁻¹'
        {z : ℝ × ℝ | z.1 ^ 2 + z.2 ^ 2 < 1 ∧ √(z.1 ^ 2 + z.2 ^ 2) * cos r < z.1}) :=
        (hmp.measure_preimage hmeas.nullMeasurableSet).symm
    _ ≤ volume (kuzel u r) := measure_mono hpre
theorem kuzel_disj (u v : E2) (r s : ℝ) (hr : 0 ≤ r) (hs : 0 ≤ s) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1)
    (h : r + s ≤ InnerProductGeometry.angle u v) : Disjoint (kuzel u r) (kuzel v s) := by
  rw [Set.disjoint_left]
  rintro y ⟨-, hy1⟩ ⟨-, hy2⟩
  have hy0 : y ≠ 0 := by rintro rfl; simp at hy1
  have hn : 0 < ‖y‖ := norm_pos_iff.mpr hy0
  have key : ∀ (v : E2) (s : ℝ), 0 ≤ s → ‖v‖ = 1 → ‖y‖ * cos s < ⟪y, v⟫_ℝ →
      InnerProductGeometry.angle y v < s := by
    intro v s hs hv hy
    by_contra hge; push Not at hge
    have := cos_le_cos_of_nonneg_of_le_pi hs (InnerProductGeometry.angle_le_pi y v) hge
    rw [InnerProductGeometry.cos_angle, hv, mul_one, div_le_iff₀ hn] at this
    linarith
  have a1 := key u r hr hu hy1
  have a2 := key v s hs hv hy2
  have := InnerProductGeometry.angle_le_angle_add_angle u y v
  rw [InnerProductGeometry.angle_comm u y] at this
  linarith
theorem soucet_kuzelu {ι : Type*} (s : Finset ι) (u : ι → E2) (r : ι → ℝ)
    (hu : ∀ i ∈ s, ‖u i‖ = 1) (hr : ∀ i ∈ s, 0 ≤ r i ∧ r i ≤ π)
    (hdis : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → r i + r j ≤ InnerProductGeometry.angle (u i) (u j)) :
    ∑ i ∈ s, r i ≤ π := by
  have hmeas : ∀ i, MeasurableSet (kuzel (u i) (r i)) := fun i => by
    show MeasurableSet {y : E2 | ‖y‖ < 1 ∧ ‖y‖ * cos (r i) < ⟪y, u i⟫_ℝ}
    exact meas_lt_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
  have h1 : volume (⋃ i ∈ s, kuzel (u i) (r i)) = ∑ i ∈ s, volume (kuzel (u i) (r i)) :=
    measure_biUnion_finset (fun i hi j hj hij => kuzel_disj _ _ _ _ (hr i hi).1 (hr j hj).1
      (hu i hi) (hu j hj) (hdis i hi j hj hij)) fun i _ => hmeas i
  have h2 : volume (⋃ i ∈ s, kuzel (u i) (r i)) ≤ volume (ball (0 : E2) 1) :=
    measure_mono (iUnion₂_subset fun i _ y hy => by simpa using hy.1)
  have h3 : ∑ i ∈ s, ENNReal.ofReal (r i) ≤ ∑ i ∈ s, volume (kuzel (u i) (r i)) :=
    Finset.sum_le_sum fun i hi => kuzel_vol _ (hu i hi) _ (hr i hi).1 (hr i hi).2
  rw [← ENNReal.ofReal_sum_of_nonneg fun i hi => (hr i hi).1, ← h1] at h3
  have h4 := h3.trans h2
  rw [EuclideanSpace.volume_ball_fin_two, ENNReal.ofReal_one, one_pow, one_mul] at h4
  exact (ENNReal.ofReal_le_ofReal_iff pi_pos.le).mp h4
theorem kappa_pos : 0 < 2 * R - 1 := by linarith [R_gt]
theorem kappa_lt : 2 * R - 1 < 1 / 6 := by linarith [R_lt]
theorem w_nonneg (a : ℝ) (h : a ≤ 2 * R) : 0 ≤ w a := by
  unfold w
  have := kappa_pos
  exact div_nonneg (mul_nonneg (by positivity) (by linarith)) (by linarith)
theorem w_le (a : ℝ) (h : 1 ≤ a) : w a ≤ π / 6 := by
  unfold w
  rw [div_le_iff₀ kappa_pos]
  nlinarith [mul_nonneg pi_pos.le (sub_nonneg.mpr h)]
theorem w_one : w 1 = π / 6 := by
  unfold w
  have := kappa_pos
  field_simp
theorem cos_chord (τ : ℝ) (h0 : 0 ≤ τ) (h1 : τ ≤ π / 3) : 1 - 3 / (2 * π) * τ ≤ cos τ := by
  have hp := pi_pos
  have hc : (1 - 3 * τ / π) • cos 0 + (3 * τ / π) • cos (π / 3)
      ≤ cos ((1 - 3 * τ / π) • (0:ℝ) + (3 * τ / π) • (π / 3)) :=
    strictConcaveOn_cos_Icc.concaveOn.2 ⟨by linarith, by linarith⟩ ⟨by linarith, by linarith⟩
      (by rw [sub_nonneg, div_le_one hp]; linarith) (by positivity) (by ring)
  simp only [smul_eq_mul, cos_zero, cos_pi_div_three, mul_zero, zero_add] at hc
  have e : 3 * τ / π * (π / 3) = τ := by field_simp
  have e2 : (1 - 3 * τ / π) * 1 + 3 * τ / π * (1 / 2) = 1 - 3 / (2 * π) * τ := by
    field_simp; ring
  rw [e, e2] at hc
  exact hc
theorem uhel_sousedu (q q' : E2) (a b : ℝ) (ha : ‖q‖ = a) (hb : ‖q'‖ = b) (ha1 : 1 ≤ a)
    (ha2 : a ≤ 2 * R) (hb1 : 1 ≤ b) (hb2 : b ≤ 2 * R) (hd : 1 ≤ dist q q') :
    w a + w b ≤ InnerProductGeometry.angle q q' := by
  have hk := kappa_pos
  have hk6 := kappa_lt
  have hin : ⟪q, q'⟫_ℝ ≤ (a ^ 2 + b ^ 2 - 1) / 2 := by
    have h1 := norm_sub_sq_real q q'
    rw [← dist_eq_norm, ha, hb] at h1
    nlinarith [hd]
  have hτ0 : 0 ≤ w a + w b := add_nonneg (w_nonneg a ha2) (w_nonneg b hb2)
  have hτ1 : w a + w b ≤ π / 3 := by linarith [w_le a ha1, w_le b hb1]
  have h1 := cos_chord _ hτ0 hτ1
  have e : 1 - 3 / (2 * π) * (w a + w b)
      = (a * b * ((a + b - 2) + 2 * (2 * R - 1))) / (4 * (2 * R - 1)) / (a * b) := by
    unfold w
    have : a * b ≠ 0 := by positivity
    field_simp
    ring
  rw [e] at h1
  have hab : 0 < a * b := by positivity
  have hs0 : 0 ≤ a + b - 2 := by linarith
  have t1 : a ^ 2 + b ^ 2 - 1 - a * b ≤ (a + b - 2) * (1 + (a + b - 2)) := by
    nlinarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr hb1)]
  have t2 : 2 * (2 * R - 1) * (1 + (a + b - 2)) ≤ 1 := by nlinarith
  have t3 : 2 * (2 * R - 1) * ((a + b - 2) * (1 + (a + b - 2))) ≤ a + b - 2 := by
    nlinarith [mul_nonneg hs0 (sub_nonneg.mpr t2)]
  have t4 : a + b - 2 ≤ a * b * (a + b - 2) := by
    nlinarith [mul_nonneg hs0 (by nlinarith : (0:ℝ) ≤ a * b - 1)]
  have t5 : 2 * (2 * R - 1) * (a ^ 2 + b ^ 2 - 1 - a * b)
      ≤ 2 * (2 * R - 1) * ((a + b - 2) * (1 + (a + b - 2))) :=
    mul_le_mul_of_nonneg_left t1 (by linarith)
  have key : ⟪q, q'⟫_ℝ * (4 * (2 * R - 1)) ≤ a * b * ((a + b - 2) + 2 * (2 * R - 1)) := by
    nlinarith [mul_le_mul_of_nonneg_right hin (by linarith : (0:ℝ) ≤ 4 * (2 * R - 1))]
  have hcos : ⟪q, q'⟫_ℝ / (a * b) ≤ cos (w a + w b) := by
    refine le_trans ?_ h1
    rw [div_le_div_iff_of_pos_right hab, le_div_iff₀ (by linarith)]
    exact key
  unfold InnerProductGeometry.angle
  calc w a + w b = arccos (cos (w a + w b)) := (arccos_cos hτ0 (by linarith [pi_pos])).symm
    _ ≤ arccos (⟪q, q'⟫_ℝ / (‖q‖ * ‖q'‖)) := Real.arccos_le_arccos (by rw [ha, hb]; exact hcos)
theorem norm_soucet (q q' : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (h : ℝ) (hh0 : 0 ≤ h)
    (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) :
    ‖q + q'‖ = 2 * cos h := by
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh1⟩
  have hqq : ⟪q, q'⟫_ℝ = cos (2 * h) := by
    have := InnerProductGeometry.cos_angle q q'
    rw [hang, hq, hq', mul_one, div_one] at this; exact this.symm
  have h2 : ‖q + q'‖ ^ 2 = (2 * cos h) ^ 2 := by
    rw [norm_add_sq_real, hq, hq', hqq, cos_two_mul]; ring
  rw [← Real.sqrt_sq (norm_nonneg (q + q')), h2, Real.sqrt_sq (by positivity)]
theorem arccos_cos_abs (x : ℝ) (hx : |x| ≤ π) : arccos (cos x) = |x| := by
  rw [← cos_abs, arccos_cos (abs_nonneg x) hx]
theorem dvojice (q q' z : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (hz : ‖z‖ = 1) (h : ℝ)
    (hh0 : 0 ≤ h) (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) :
    (InnerProductGeometry.angle z q = |InnerProductGeometry.angle z (q + q') - h| ∧
      cos (InnerProductGeometry.angle z q') = cos (InnerProductGeometry.angle z (q + q') + h)) ∨
    (InnerProductGeometry.angle z q' = |InnerProductGeometry.angle z (q + q') - h| ∧
      cos (InnerProductGeometry.angle z q) = cos (InnerProductGeometry.angle z (q + q') + h)) := by
  set δ := InnerProductGeometry.angle z (q + q') with hδ
  have hδ0 : 0 ≤ δ := InnerProductGeometry.angle_nonneg _ _
  have hδ1 : δ ≤ π := InnerProductGeometry.angle_le_pi _ _
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh1⟩
  have hq2 : q 0 ^ 2 + q 1 ^ 2 = 1 := by rw [← norm_sq_coord, hq]; norm_num
  have hp2 : q' 0 ^ 2 + q' 1 ^ 2 = 1 := by rw [← norm_sq_coord, hq']; norm_num
  have hz2 : z 0 ^ 2 + z 1 ^ 2 = 1 := by rw [← norm_sq_coord, hz]; norm_num
  have hqq : q 0 * q' 0 + q 1 * q' 1 = 2 * cos h ^ 2 - 1 := by
    have := InnerProductGeometry.cos_angle q q'
    rw [hang, hq, hq', mul_one, div_one, inner_coord, cos_two_mul] at this; exact this.symm
  have hP : cos (InnerProductGeometry.angle z q) = z 0 * q 0 + z 1 * q 1 := by
    rw [InnerProductGeometry.cos_angle, hz, hq, mul_one, div_one, inner_coord]
  have hP' : cos (InnerProductGeometry.angle z q') = z 0 * q' 0 + z 1 * q' 1 := by
    rw [InnerProductGeometry.cos_angle, hz, hq', mul_one, div_one, inner_coord]
  have hsum : (z 0 * q 0 + z 1 * q 1) + (z 0 * q' 0 + z 1 * q' 1) = 2 * cos h * cos δ := by
    have := InnerProductGeometry.cos_angle z (q + q')
    rw [hz, norm_soucet q q' hq hq' h hh0 hh1 hang, one_mul, inner_coord] at this
    simp only [PiLp.add_apply] at this
    rw [hδ, this]
    field_simp
    ring
  have gram : ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1)) ^ 2
        * ((q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2)
      + ((z 0 * q 0 + z 1 * q 1) + (z 0 * q' 0 + z 1 * q' 1)) ^ 2
        * ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2)
      = ((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2) * ((q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2) := by
    linear_combination (((q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2)
        * ((q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2)) * hz2
      + (2 * ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1))
          * ((z 0 * q 0 + z 1 * q 1) + (z 0 * q' 0 + z 1 * q' 1))
        - (z 0 ^ 2 + z 1 ^ 2) * (q 0 ^ 2 + q 1 ^ 2 - q' 0 ^ 2 - q' 1 ^ 2)) * (hq2 - hp2)
  have hSS : (q 0 + q' 0) ^ 2 + (q 1 + q' 1) ^ 2 = 4 * cos h ^ 2 := by
    linear_combination hq2 + hp2 + 2 * hqq
  have hDD : (q 0 - q' 0) ^ 2 + (q 1 - q' 1) ^ 2 = 4 * sin h ^ 2 := by
    linear_combination hq2 + hp2 - 2 * hqq - 4 * sin_sq_add_cos_sq h
  rw [hSS, hDD, hsum] at gram
  have hdiff : ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1)) ^ 2
      = (2 * sin h * sin δ) ^ 2 := by
    have : ((z 0 * q 0 + z 1 * q 1) - (z 0 * q' 0 + z 1 * q' 1)) ^ 2 * (4 * cos h ^ 2)
        = (2 * sin h * sin δ) ^ 2 * (4 * cos h ^ 2) := by
      linear_combination gram - 16 * sin h ^ 2 * cos h ^ 2 * sin_sq_add_cos_sq δ
    exact mul_right_cancel₀ (by positivity) this
  have hab : |δ - h| ≤ π := abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩
  have hang' : ∀ v : E2, InnerProductGeometry.angle z v
      = arccos (cos (InnerProductGeometry.angle z v)) := fun v =>
    (arccos_cos (InnerProductGeometry.angle_nonneg _ _) (InnerProductGeometry.angle_le_pi _ _)).symm
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ hdiff with hd | hd
  · left
    refine ⟨?_, ?_⟩
    · rw [hang' q, hP, ← arccos_cos_abs _ hab, cos_sub]; congr 1; linarith
    · rw [hP', cos_add]; linarith
  · right
    refine ⟨?_, ?_⟩
    · rw [hang' q', hP', ← arccos_cos_abs _ hab, cos_sub]; congr 1; linarith
    · rw [hP, cos_add]; linarith
theorem uhel_osy (q q' : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (h : ℝ) (hh0 : 0 ≤ h)
    (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) :
    InnerProductGeometry.angle q (q + q') = h := by
  have hch : 0 < cos h := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], hh1⟩
  have hqq : ⟪q, q'⟫_ℝ = cos (2 * h) := by
    have := InnerProductGeometry.cos_angle q q'
    rw [hang, hq, hq', mul_one, div_one] at this; exact this.symm
  have hc : cos (InnerProductGeometry.angle q (q + q')) = cos h := by
    rw [InnerProductGeometry.cos_angle, hq, norm_soucet q q' hq hq' h hh0 hh1 hang, one_mul,
      inner_add_right, real_inner_self_eq_norm_sq, hq, hqq, cos_two_mul]
    field_simp
    ring
  exact injOn_cos ⟨InnerProductGeometry.angle_nonneg _ _, InnerProductGeometry.angle_le_pi _ _⟩
    ⟨hh0, by linarith [pi_pos]⟩ hc
theorem mezera_soused (q q' z : E2) (hq : ‖q‖ = 1) (hq' : ‖q'‖ = 1) (hz : z ≠ 0) (h : ℝ)
    (hh0 : 0 ≤ h) (hh1 : h < π / 2) (hang : InnerProductGeometry.angle q q' = 2 * h) (θ : ℝ)
    (hθ : h < θ) (h1 : θ ≤ InnerProductGeometry.angle z q)
    (h2 : θ ≤ InnerProductGeometry.angle z q') :
    h + θ ≤ InnerProductGeometry.angle z (q + q') := by
  have hn : 0 < ‖z‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz)
  have hz1 : ‖‖z‖⁻¹ • z‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]
  have key := dvojice q q' (‖z‖⁻¹ • z) hq hq' hz1 h hh0 hh1 hang
  simp only [InnerProductGeometry.angle_smul_left_of_pos _ _ hn] at key
  have hδ0 := InnerProductGeometry.angle_nonneg z (q + q')
  rcases key with ⟨k, -⟩ | ⟨k, -⟩
  · rw [k] at h1
    rcases le_abs.mp h1 with h3 | h3 <;> linarith
  · rw [k] at h2
    rcases le_abs.mp h2 with h3 | h3 <;> linarith
open InnerProductGeometry
theorem R_lt_cos : R < cos (π / 4) := by
  rw [cos_pi_div_four]
  have h2 : (√2) ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  by_contra h; push Not at h
  nlinarith [R_sq, R_pos, Real.sqrt_nonneg 2]
theorem uhel_velky (z v : E2) (b : ℝ) (hz : ‖z‖ = b) (hv : ‖v‖ = 1) (hb1 : 1 ≤ b)
    (hb2 : b ≤ 2 * R) (hd : 1 ≤ dist z v) : π / 4 < angle z v := by
  by_contra hle; push Not at hle
  have h1 := cos_le_cos_of_nonneg_of_le_pi (angle_nonneg z v) (by linarith [pi_pos]) hle
  rw [cos_angle, hz, hv, mul_one] at h1
  have hin : ⟪z, v⟫_ℝ ≤ b ^ 2 / 2 := by
    have h2 := norm_sub_sq_real z v
    rw [← dist_eq_norm, hz, hv] at h2
    nlinarith [hd]
  have hb0 : 0 < b := by linarith
  have : ⟪z, v⟫_ℝ / b ≤ b / 2 := by rw [div_le_iff₀ hb0]; nlinarith
  linarith [R_lt_cos]
theorem mezery_disj (q1 q1' q2 q2' : E2) (h1 h2 : ℝ) (u1 : ‖q1‖ = 1) (u1' : ‖q1'‖ = 1)
    (u2 : ‖q2‖ = 1) (u2' : ‖q2'‖ = 1) (hh1 : π / 6 ≤ h1 ∧ h1 ≤ π / 4)
    (hh2 : π / 6 ≤ h2 ∧ h2 ≤ π / 4) (a1 : angle q1 q1' = 2 * h1) (a2 : angle q2 q2' = 2 * h2)
    (s11 : q1 = q2 ∨ π / 3 ≤ angle q1 q2) (s12 : q1 = q2' ∨ π / 3 ≤ angle q1 q2')
    (s21 : q1' = q2 ∨ π / 3 ≤ angle q1' q2) (s22 : q1' = q2' ∨ π / 3 ≤ angle q1' q2')
    (hne : ¬(q1 = q2 ∧ q1' = q2') ∧ ¬(q1 = q2' ∧ q1' = q2)) :
    (h1 - π / 6) + (h2 - π / 6) ≤ angle (q1 + q1') (q2 + q2') := by
  have hp := pi_pos
  have a2' : angle q2' q2 = 2 * h2 := by rw [angle_comm]; exact a2
  have o2 : angle q2 (q2 + q2') = h2 := uhel_osy q2 q2' u2 u2' h2 (by linarith) (by linarith) a2
  have o2' : angle q2' (q2 + q2') = h2 := by
    rw [add_comm]; exact uhel_osy q2' q2 u2' u2 h2 (by linarith) (by linarith) a2'
  have stepA : ∀ v : E2, v ≠ 0 → (v = q2 ∨ π / 3 ≤ angle v q2) → (v = q2' ∨ π / 3 ≤ angle v q2') →
      h2 ≤ angle v (q2 + q2') ∧ (v ≠ q2 → v ≠ q2' → h2 + π / 3 ≤ angle v (q2 + q2')) := by
    intro v hv c1 c2
    rcases c1 with rfl | c1
    · exact ⟨o2.ge, fun h => absurd rfl h⟩
    rcases c2 with rfl | c2
    · exact ⟨o2'.ge, fun _ h => absurd rfl h⟩
    have := mezera_soused q2 q2' v u2 u2' hv h2 (by linarith) (by linarith) a2 (π / 3)
      (by linarith) c1 c2
    exact ⟨by linarith, fun _ _ => this⟩
  have n1 : q1 ≠ 0 := fun h => by rw [h, norm_zero] at u1; norm_num at u1
  have n1' : q1' ≠ 0 := fun h => by rw [h, norm_zero] at u1'; norm_num at u1'
  obtain ⟨b1, B1⟩ := stepA q1 n1 s11 s12
  obtain ⟨b1', B1'⟩ := stepA q1' n1' s21 s22
  have hself : q1 ≠ q1' := fun h => by
    rw [← h, angle_self n1] at a1; linarith
  have big : h2 + π / 3 ≤ angle q1 (q2 + q2') ∨ h2 + π / 3 ≤ angle q1' (q2 + q2') := by
    by_cases c : q1 = q2
    · by_cases c' : q1' = q2'
      · exact absurd ⟨c, c'⟩ hne.1
      · exact Or.inr (B1' (fun h => hself (c.trans h.symm)) c')
    · by_cases d : q1 = q2'
      · by_cases d' : q1' = q2
        · exact absurd ⟨d, d'⟩ hne.2
        · exact Or.inr (B1' d' (fun h => hself (d.trans h.symm)))
      · exact Or.inl (B1 c d)
  have hzn : ‖q2 + q2'‖ = 2 * cos h2 :=
    norm_soucet q2 q2' u2 u2' h2 (by linarith) (by linarith) a2
  have hc2 : 0 < cos h2 := cos_pos_of_mem_Ioo ⟨by linarith, by linarith⟩
  have hz0 : q2 + q2' ≠ 0 := fun h => by rw [h, norm_zero] at hzn; linarith
  have hn : 0 < ‖q2 + q2'‖⁻¹ := inv_pos.mpr (norm_pos_iff.mpr hz0)
  have hz1 : ‖‖q2 + q2'‖⁻¹ • (q2 + q2')‖ = 1 := by
    rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz0)]
  have key := dvojice q1 q1' (‖q2 + q2'‖⁻¹ • (q2 + q2')) u1 u1' hz1 h1 (by linarith)
    (by linarith) a1
  simp only [angle_smul_left_of_pos _ _ hn] at key
  rw [angle_comm q1 (q2 + q2')] at b1 big
  rw [angle_comm q1' (q2 + q2')] at b1' big
  rw [angle_comm (q1 + q1') (q2 + q2')]
  have hδ0 := angle_nonneg (q2 + q2') (q1 + q1')
  have hδ1 := angle_le_pi (q2 + q2') (q1 + q1')
  by_contra hlt; push Not at hlt
  have habs : |angle (q2 + q2') (q1 + q1') - h1| = h1 - angle (q2 + q2') (q1 + q1') := by
    rw [abs_of_nonpos (by linarith)]; ring
  rcases key with ⟨k1, k2⟩ | ⟨k1, k2⟩
  · have k3 : angle (q2 + q2') q1' = angle (q2 + q2') (q1 + q1') + h1 :=
      injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩ k2
    rw [habs] at k1
    rcases big with g | g <;> linarith
  · have k3 : angle (q2 + q2') q1 = angle (q2 + q2') (q1 + q1') + h1 :=
      injOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith, by linarith⟩ k2
    rw [habs] at k1
    rcases big with g | g <;> linarith
def bunka (A : Finset E2) (p : E2) : Set E2 := {y | dist y p ≤ R ∧ ∀ q ∈ A, dist y p ≤ dist y q}
theorem lam_pos : 0 < lam := by
  unfold lam
  have h3 : √3 < 2 := by
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3 by norm_num), Real.sqrt_nonneg 3]
  rw [sub_pos, div_lt_iff₀ (by positivity)]
  nlinarith [pi_gt_three]
theorem bunka_pokryti (A : Finset E2) (p y : E2) (hy : dist y p ≤ R) (hn : y ∉ bunka A p) :
    ∃ x ∈ A, x ≠ p ∧ dist x p ≤ 2 * R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ := by
  have hex : ¬ ∀ q ∈ A, dist y p ≤ dist y q := fun h => hn ⟨hy, h⟩
  push Not at hex
  obtain ⟨x, hx, hlt⟩ := hex
  refine ⟨x, hx, ?_, ?_, ?_⟩
  · rintro rfl; exact lt_irrefl _ hlt
  · have := dist_triangle x y p
    rw [dist_comm x y] at this
    linarith
  · have h1 := norm_sub_sq_real (y - p) (x - p)
    rw [sub_sub_sub_cancel_right, ← dist_eq_norm y x, ← dist_eq_norm y p] at h1
    have h2 := mul_self_lt_mul_self dist_nonneg hlt
    nlinarith
theorem bunka_ge (A : Finset E2) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y) (p : E2)
    (hp : p ∈ A) {ι : Type*} (s : Finset ι) (q q' : ι → E2)
    (hq : ∀ i ∈ s, q i ∈ A ∧ q' i ∈ A ∧ dist (q i) p = 1 ∧ dist (q' i) p = 1 ∧ q i ≠ q' i ∧
      angle (q i - p) (q' i - p) ≤ π / 2)
    (hdist : ∀ i ∈ s, ∀ j ∈ s, i ≠ j →
      ¬(q i = q j ∧ q' i = q' j) ∧ ¬(q i = q' j ∧ q' i = q j)) :
    √3 / 2 + lam * ∑ i ∈ s, (angle (q i - p) (q' i - p) - π / 3)
      ≤ (volume (bunka A p)).toReal := by
  classical
  have hpi := pi_pos
  have hRg := R_gt
  set N : Finset E2 := A.filter (fun x => x ≠ p ∧ dist x p ≤ 2 * R) with hN
  have hNmem : ∀ x ∈ N, x ∈ A ∧ x ≠ p ∧ dist x p ≤ 2 * R := fun x hx => by
    simpa [hN] using hx
  have hN1 : ∀ x ∈ N, 1 ≤ ‖x - p‖ := fun x hx => by
    rw [← dist_eq_norm]; exact hsep x (hNmem x hx).1 p hp (hNmem x hx).2.1
  have hN2 : ∀ x ∈ N, ‖x - p‖ ≤ 2 * R := fun x hx => by
    rw [← dist_eq_norm]; exact (hNmem x hx).2.2
  have hN0 : ∀ x ∈ N, 0 < ‖x - p‖ := fun x hx => by linarith [hN1 x hx]
  set H : ι → ℝ := fun i => angle (q i - p) (q' i - p) / 2 with hH
  have hang : ∀ i, angle (q i - p) (q' i - p) = 2 * H i := fun i => by simp only [hH]; ring
  have hqn : ∀ i ∈ s, ‖q i - p‖ = 1 ∧ ‖q' i - p‖ = 1 := fun i hi => by
    rw [← dist_eq_norm, ← dist_eq_norm]; exact ⟨(hq i hi).2.2.1, (hq i hi).2.2.2.1⟩
  have cross : ∀ v ∈ A, ∀ v' ∈ A, ‖v - p‖ = 1 → ‖v' - p‖ = 1 →
      (v - p = v' - p ∨ π / 3 ≤ angle (v - p) (v' - p)) := by
    intro v hv v' hv' n n'
    by_cases e : v = v'
    · exact Or.inl (by rw [e])
    · right
      have := uhel_sousedu (v - p) (v' - p) 1 1 n n' le_rfl (by linarith) le_rfl (by linarith)
        (by rw [dist_sub_right]; exact hsep v hv v' hv' e)
      rw [w_one] at this; linarith
  have hHlo : ∀ i ∈ s, π / 6 ≤ H i := fun i hi => by
    rcases cross _ (hq i hi).1 _ (hq i hi).2.1 (hqn i hi).1 (hqn i hi).2 with e | e
    · exact absurd (sub_left_inj.mp e) (hq i hi).2.2.2.2.1
    · simp only [hH]; linarith
  have hHhi : ∀ i ∈ s, H i ≤ π / 4 := fun i hi => by
    simp only [hH]; linarith [(hq i hi).2.2.2.2.2]
  have hm : ∀ i ∈ s, 0 < ‖(q i - p) + (q' i - p)‖ := fun i hi => by
    rw [norm_soucet _ _ (hqn i hi).1 (hqn i hi).2 (H i) (by linarith [hHlo i hi])
      (by linarith [hHhi i hi]) (hang i)]
    have := cos_pos_of_mem_Ioo (x := H i) ⟨by linarith [hHlo i hi], by linarith [hHhi i hi]⟩
    linarith
  have LR : ∀ x ∈ N, ∀ i ∈ s,
      w ‖x - p‖ + (H i - π / 6) ≤ angle (x - p) ((q i - p) + (q' i - p)) := by
    intro x hx i hi
    obtain ⟨n, n'⟩ := hqn i hi
    have hlo := hHlo i hi
    have hhi := hHhi i hi
    by_cases e1 : x = q i
    · rw [e1, n, w_one, uhel_osy _ _ n n' (H i) (by linarith) (by linarith) (hang i)]; linarith
    by_cases e2 : x = q' i
    · rw [e2, n', w_one, add_comm (q i - p), uhel_osy _ _ n' n (H i) (by linarith) (by linarith)
        (by rw [angle_comm]; exact hang i)]
      linarith
    have d1 : 1 ≤ dist (x - p) (q i - p) := by
      rw [dist_sub_right]; exact hsep x (hNmem x hx).1 _ (hq i hi).1 e1
    have d2 : 1 ≤ dist (x - p) (q' i - p) := by
      rw [dist_sub_right]; exact hsep x (hNmem x hx).1 _ (hq i hi).2.1 e2
    have A1 := uhel_sousedu (x - p) (q i - p) _ 1 rfl n (hN1 x hx) (hN2 x hx) le_rfl
      (by linarith) d1
    have A2 := uhel_sousedu (x - p) (q' i - p) _ 1 rfl n' (hN1 x hx) (hN2 x hx) le_rfl
      (by linarith) d2
    have B1 := uhel_velky (x - p) (q i - p) _ rfl n (hN1 x hx) (hN2 x hx) d1
    have B2 := uhel_velky (x - p) (q' i - p) _ rfl n' (hN1 x hx) (hN2 x hx) d2
    rw [w_one] at A1 A2
    have := mezera_soused (q i - p) (q' i - p) (x - p) n n' (norm_pos_iff.mp (hN0 x hx)) (H i)
      (by linarith) (by linarith) (hang i)
      (min (angle (x - p) (q i - p)) (angle (x - p) (q' i - p)))
      (lt_min (by linarith) (by linarith)) (min_le_left _ _) (min_le_right _ _)
    have hmin : w ‖x - p‖ + π / 6 ≤ min (angle (x - p) (q i - p)) (angle (x - p) (q' i - p)) :=
      le_min A1 A2
    linarith
  let u : E2 ⊕ ι → E2 := Sum.elim (fun x => ‖x - p‖⁻¹ • (x - p))
    (fun i => ‖(q i - p) + (q' i - p)‖⁻¹ • ((q i - p) + (q' i - p)))
  let r : E2 ⊕ ι → ℝ := Sum.elim (fun x => w ‖x - p‖) (fun i => H i - π / 6)
  have hpack : ∑ t ∈ N.disjSum s, r t ≤ π := by
    refine soucet_kuzelu _ u r ?_ ?_ ?_
    · rintro (x | i) ht
      · have hx := Finset.inl_mem_disjSum.mp ht
        simp only [u, Sum.elim_inl]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hN0 x hx).ne']
      · have hi := Finset.inr_mem_disjSum.mp ht
        simp only [u, Sum.elim_inr]
        rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (hm i hi).ne']
    · rintro (x | i) ht
      · have hx := Finset.inl_mem_disjSum.mp ht
        simp only [r, Sum.elim_inl]
        exact ⟨w_nonneg _ (hN2 x hx), by linarith [w_le _ (hN1 x hx)]⟩
      · have hi := Finset.inr_mem_disjSum.mp ht
        simp only [r, Sum.elim_inr]
        exact ⟨by linarith [hHlo i hi], by linarith [hHhi i hi]⟩
    · rintro (x | i) ht (y | j) ht' hne
      · have hx := Finset.inl_mem_disjSum.mp ht
        have hy := Finset.inl_mem_disjSum.mp ht'
        simp only [u, r, Sum.elim_inl]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hN0 x hx)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hN0 y hy))]
        exact uhel_sousedu _ _ _ _ rfl rfl (hN1 x hx) (hN2 x hx) (hN1 y hy) (hN2 y hy)
          (by rw [dist_sub_right]
              exact hsep x (hNmem x hx).1 y (hNmem y hy).1 fun h => hne (by rw [h]))
      · have hx := Finset.inl_mem_disjSum.mp ht
        have hj := Finset.inr_mem_disjSum.mp ht'
        simp only [u, r, Sum.elim_inl, Sum.elim_inr]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hN0 x hx)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hm j hj))]
        exact LR x hx j hj
      · have hi := Finset.inr_mem_disjSum.mp ht
        have hy := Finset.inl_mem_disjSum.mp ht'
        simp only [u, r, Sum.elim_inl, Sum.elim_inr]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hm i hi)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hN0 y hy)), angle_comm, add_comm]
        exact LR y hy i hi
      · have hi := Finset.inr_mem_disjSum.mp ht
        have hj := Finset.inr_mem_disjSum.mp ht'
        have hij : i ≠ j := fun h => hne (by rw [h])
        simp only [u, r, Sum.elim_inr]
        rw [angle_smul_left_of_pos _ _ (inv_pos.mpr (hm i hi)),
          angle_smul_right_of_pos _ _ (inv_pos.mpr (hm j hj))]
        obtain ⟨d1, d2⟩ := hdist i hi j hj hij
        exact mezery_disj _ _ _ _ (H i) (H j) (hqn i hi).1 (hqn i hi).2 (hqn j hj).1 (hqn j hj).2
          ⟨hHlo i hi, hHhi i hi⟩ ⟨hHlo j hj, hHhi j hj⟩ (hang i) (hang j)
          (cross _ (hq i hi).1 _ (hq j hj).1 (hqn i hi).1 (hqn j hj).1)
          (cross _ (hq i hi).1 _ (hq j hj).2.1 (hqn i hi).1 (hqn j hj).2)
          (cross _ (hq i hi).2.1 _ (hq j hj).1 (hqn i hi).2 (hqn j hj).1)
          (cross _ (hq i hi).2.1 _ (hq j hj).2.1 (hqn i hi).2 (hqn j hj).2)
          ⟨fun h => d1 ⟨sub_left_inj.mp h.1, sub_left_inj.mp h.2⟩,
            fun h => d2 ⟨sub_left_inj.mp h.1, sub_left_inj.mp h.2⟩⟩
  have hcov : closedBall p R ⊆ bunka A p ∪
      ⋃ x ∈ N, {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ} := by
    intro y hy
    by_cases hb : y ∈ bunka A p
    · exact Or.inl hb
    · obtain ⟨x, hxA, hxp, hx2, hx3⟩ := bunka_pokryti A p y (mem_closedBall.mp hy) hb
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨x, by simp [hN, hxA, hxp, hx2],
        mem_closedBall.mp hy, hx3⟩)
  have hseg : ∀ x ∈ N, volume {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}
      ≤ ENNReal.ofReal (2 * lam * w ‖x - p‖) := fun x hx => by
    have hms : MeasurableSet {y : E2 | ‖y‖ ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y, x - p⟫_ℝ} :=
      meas_le_lt (by fun_prop) (by fun_prop) (by fun_prop) (by fun_prop)
    have e : {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}
        = (fun y => y - p) ⁻¹' {y : E2 | ‖y‖ ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y, x - p⟫_ℝ} := by
      ext y; simp [dist_eq_norm]
    rw [e, (measurePreserving_sub_right volume p).measure_preimage hms.nullMeasurableSet]
    exact usec_le (x - p) _ rfl (hN1 x hx) (hN2 x hx)
  have hw0 : ∀ x ∈ N, 0 ≤ 2 * lam * w ‖x - p‖ := fun x hx =>
    mul_nonneg (mul_nonneg zero_le_two lam_pos.le) (w_nonneg _ (hN2 x hx))
  have hvol : ENNReal.ofReal (π / 3)
      ≤ volume (bunka A p) + ENNReal.ofReal (∑ x ∈ N, 2 * lam * w ‖x - p‖) := by
    calc ENNReal.ofReal (π / 3) = volume (closedBall p R) := by
          rw [EuclideanSpace.volume_closedBall_fin_two, ← ENNReal.ofReal_pow R_pos.le, R_sq,
            ← ENNReal.ofReal_mul (by norm_num)]
          congr 1; ring
      _ ≤ volume (bunka A p ∪
          ⋃ x ∈ N, {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}) :=
          measure_mono hcov
      _ ≤ volume (bunka A p) + volume
          (⋃ x ∈ N, {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ}) :=
          measure_union_le _ _
      _ ≤ volume (bunka A p) + ∑ x ∈ N,
          volume {y : E2 | dist y p ≤ R ∧ ‖x - p‖ ^ 2 / 2 < ⟪y - p, x - p⟫_ℝ} :=
          add_le_add le_rfl (measure_biUnion_finset_le _ _)
      _ ≤ volume (bunka A p) + ∑ x ∈ N, ENNReal.ofReal (2 * lam * w ‖x - p‖) :=
          add_le_add le_rfl (Finset.sum_le_sum hseg)
      _ = _ := by rw [← ENNReal.ofReal_sum_of_nonneg hw0]
  have hfin : volume (bunka A p) ≠ ⊤ :=
    ne_top_of_le_ne_top (measure_closedBall_lt_top (x := p) (r := R)).ne
      (measure_mono fun y hy => mem_closedBall.mpr hy.1)
  have hreal : π / 3 ≤ (volume (bunka A p)).toReal + ∑ x ∈ N, 2 * lam * w ‖x - p‖ := by
    have := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, ENNReal.ofReal_ne_top⟩) hvol
    rwa [ENNReal.toReal_add hfin ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal (by positivity),
      ENNReal.toReal_ofReal (Finset.sum_nonneg hw0)] at this
  rw [Finset.sum_disjSum] at hpack
  simp only [r, Sum.elim_inl, Sum.elim_inr] at hpack
  have e3 : ∑ i ∈ s, (angle (q i - p) (q' i - p) - π / 3) = 2 * ∑ i ∈ s, (H i - π / 6) := by
    rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun i _ => by simp only [hH]; ring
  rw [e3]
  rw [← Finset.mul_sum] at hreal
  have hlp : 2 * lam * π = π / 3 - √3 / 2 := by unfold lam; field_simp; ring
  have hl := mul_le_mul_of_nonneg_left hpack lam_pos.le
  nlinarith
theorem bunka_closed (A : Finset E2) (p : E2) : IsClosed (bunka A p) := by
  have e : bunka A p = {y | dist y p ≤ R} ∩ ⋂ q ∈ A, {y | dist y p ≤ dist y q} := by
    ext y; simp [bunka]
  rw [e]
  exact (isClosed_le (by fun_prop) (by fun_prop)).inter
    (isClosed_biInter fun q _ => isClosed_le (by fun_prop) (by fun_prop))
theorem bunka_fin (A : Finset E2) (p : E2) : volume (bunka A p) ≠ ⊤ :=
  ne_top_of_le_ne_top (measure_closedBall_lt_top (x := p) (r := R)).ne
    (measure_mono fun _ hy => mem_closedBall.mpr hy.1)
theorem bunky_soucet (A : Finset E2) :
    volume (⋃ p ∈ A, bunka A p) = ∑ p ∈ A, volume (bunka A p) := by
  refine measure_biUnion_finset₀ (fun p hp p' hp' hne => ?_) fun p _ =>
    (bunka_closed A p).measurableSet.nullMeasurableSet
  have hsub : bunka A p ∩ bunka A p' ⊆ (AffineSubspace.perpBisector p p' : Set E2) := fun y hy => by
    rw [SetLike.mem_coe, AffineSubspace.mem_perpBisector_iff_dist_eq]
    exact le_antisymm (hy.1.2 p' hp') (hy.2.2 p hp)
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace volume _
    (by rwa [Ne, AffineSubspace.perpBisector_eq_top]))
theorem okoli (A : Finset E2) (S : Set E2) (hAS : (A : Set E2) ⊆ S) (hb : Bornology.IsBounded S)
    (D : ℝ) (hD : diam S ≤ D) :
    volume (S ∪ ⋃ p ∈ A, closedBall p R) ≤ ENNReal.ofReal (π * (D + 2 * R) ^ 2 / 4) := by
  have hD0 : 0 ≤ D := diam_nonneg.trans hD
  have hR := R_pos
  have hbU : Bornology.IsBounded (S ∪ ⋃ p ∈ A, closedBall p R) :=
    hb.union ((Bornology.isBounded_biUnion_finset A).mpr fun p _ => isBounded_closedBall)
  have key : ∀ y ∈ S ∪ ⋃ p ∈ A, closedBall p R, ∃ a ∈ S, dist y a ≤ R := by
    rintro y (hy | hy)
    · exact ⟨y, hy, by rw [dist_self]; exact hR.le⟩
    · obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
      exact ⟨p, hAS hp, mem_closedBall.mp hy⟩
  refine Izodiam.izodiam _ _ hbU (diam_le_of_forall_dist_le (by positivity) ?_)
  intro y hy y' hy'
  obtain ⟨a, ha, h1⟩ := key y hy
  obtain ⟨a', ha', h2⟩ := key y' hy'
  have h3 := (dist_le_diam_of_mem hb ha ha').trans hD
  calc dist y y' ≤ dist y a + dist a a' + dist a' y' := dist_triangle4 _ _ _ _
    _ ≤ D + 2 * R := by rw [dist_comm a' y']; linarith
theorem bunky_le (A : Finset E2) (S : Set E2) (hAS : (A : Set E2) ⊆ S)
    (hb : Bornology.IsBounded S) (D : ℝ) (hD : diam S ≤ D) :
    (volume (S \ ⋃ p ∈ A, bunka A p)).toReal + ∑ p ∈ A, (volume (bunka A p)).toReal
      ≤ π * (D + 2 * R) ^ 2 / 4 := by
  have hD0 : 0 ≤ D := diam_nonneg.trans hD
  have hU : MeasurableSet (⋃ p ∈ A, bunka A p) :=
    Finset.measurableSet_biUnion A fun p _ => (bunka_closed A p).measurableSet
  have hsub : (S \ ⋃ p ∈ A, bunka A p) ∪ (⋃ p ∈ A, bunka A p)
      ⊆ S ∪ ⋃ p ∈ A, closedBall p R := by
    rintro y (hy | hy)
    · exact Or.inl hy.1
    · obtain ⟨p, hp, hy⟩ := Set.mem_iUnion₂.mp hy
      exact Or.inr (Set.mem_iUnion₂.mpr ⟨p, hp, mem_closedBall.mpr hy.1⟩)
  have h1 : volume (S \ ⋃ p ∈ A, bunka A p) + ∑ p ∈ A, volume (bunka A p)
      ≤ ENNReal.ofReal (π * (D + 2 * R) ^ 2 / 4) := by
    rw [← bunky_soucet, ← measure_union Set.disjoint_sdiff_left hU]
    exact (measure_mono hsub).trans (okoli A S hAS hb D hD)
  have hfin : ∑ p ∈ A, volume (bunka A p) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ => bunka_fin A p
  have hfin2 : volume (S \ ⋃ p ∈ A, bunka A p) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.ofReal_ne_top ((le_add_right le_rfl).trans h1)
  have h2 := ENNReal.toReal_mono ENNReal.ofReal_ne_top h1
  rwa [ENNReal.toReal_add hfin2 hfin, ENNReal.toReal_sum fun p _ => bunka_fin A p,
    ENNReal.toReal_ofReal (by positivity)] at h2
theorem soucet_odchylek (A : Finset E2) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (S : Set E2) (hAS : (A : Set E2) ⊆ S) (hb : Bornology.IsBounded S) (D : ℝ)
    (hD : diam S ≤ D) {κ : Type*} (K : Finset κ) (c q q' : κ → E2)
    (hK : ∀ k ∈ K, c k ∈ A ∧ q k ∈ A ∧ q' k ∈ A ∧ dist (q k) (c k) = 1 ∧ dist (q' k) (c k) = 1 ∧
      q k ≠ q' k ∧ angle (q k - c k) (q' k - c k) ≤ π / 2)
    (hdist : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → c k = c l →
      ¬(q k = q l ∧ q' k = q' l) ∧ ¬(q k = q' l ∧ q' k = q l)) :
    A.card * (√3 / 2) + lam * ∑ k ∈ K, (angle (q k - c k) (q' k - c k) - π / 3)
      + (volume (S \ ⋃ p ∈ A, bunka A p)).toReal ≤ π * (D + 2 * R) ^ 2 / 4 := by
  classical
  have h1 : ∀ p ∈ A, √3 / 2 + lam * ∑ k ∈ K with c k = p, (angle (q k - c k) (q' k - c k) - π / 3)
      ≤ (volume (bunka A p)).toReal := by
    intro p hp
    have := bunka_ge A hsep p hp (K.filter fun k => c k = p) q q'
      (fun k hk => by
        obtain ⟨hkK, hc⟩ := Finset.mem_filter.mp hk
        have h := hK k hkK
        rw [hc] at h
        exact h.2)
      (fun k hk l hl hne => by
        obtain ⟨hkK, hc⟩ := Finset.mem_filter.mp hk
        obtain ⟨hlK, hc'⟩ := Finset.mem_filter.mp hl
        exact hdist k hkK l hlK hne (hc.trans hc'.symm))
    refine le_trans (le_of_eq ?_) this
    congr 2
    exact Finset.sum_congr rfl fun k hk => by rw [(Finset.mem_filter.mp hk).2]
  have h2 := Finset.sum_le_sum h1
  rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, ← Finset.mul_sum,
    Finset.sum_fiberwise_of_maps_to (fun k hk => (hK k hk).1)] at h2
  have h3 := bunky_le A S hAS hb D hD
  linarith
theorem lam_gt : 0.0288 < lam := by
  unfold lam
  have h3 : √3 < 1.7321 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hp := pi_gt_d4
  rw [lt_sub_iff_add_lt, ← lt_sub_iff_add_lt', div_lt_iff₀ (by positivity)]
  nlinarith
theorem piR_le : π * R ≤ 1.814 := by
  have h1 : R ≤ 0.5774 := by
    by_contra h; push Not at h; nlinarith [R_sq, R_pos]
  nlinarith [pi_lt_d4, pi_pos, R_pos]
theorem soucet_odchylek_cislo (A : Finset E2) (hsep : ∀ x ∈ A, ∀ y ∈ A, x ≠ y → 1 ≤ dist x y)
    (S : Set E2) (hAS : (A : Set E2) ⊆ S) (hb : Bornology.IsBounded S) (D : ℝ)
    (hD : diam S ≤ D) (hn : π * D ^ 2 / 4 ≤ A.card * (√3 / 2)) {κ : Type*} (K : Finset κ)
    (c q q' : κ → E2)
    (hK : ∀ k ∈ K, c k ∈ A ∧ q k ∈ A ∧ q' k ∈ A ∧ dist (q k) (c k) = 1 ∧ dist (q' k) (c k) = 1 ∧
      q k ≠ q' k ∧ angle (q k - c k) (q' k - c k) ≤ π / 2)
    (hdist : ∀ k ∈ K, ∀ l ∈ K, k ≠ l → c k = c l →
      ¬(q k = q l ∧ q' k = q' l) ∧ ¬(q k = q' l ∧ q' k = q l)) :
    ∑ k ∈ K, (angle (q k - c k) (q' k - c k) - π / 3) ≤ 64 * D + 38 ∧
      (volume (S \ ⋃ p ∈ A, bunka A p)).toReal ≤ 1.82 * D + 2 := by
  have hD0 : 0 ≤ D := diam_nonneg.trans hD
  have main := soucet_odchylek A hsep S hAS hb D hD K c q q' hK hdist
  have hexp : π * (D + 2 * R) ^ 2 / 4 = π * D ^ 2 / 4 + π * R * D + π / 3 := by
    have := R_sq
    linear_combination π * this
  have hl := lam_gt
  have hpR := piR_le
  have hp := pi_lt_d4
  have hvol : 0 ≤ (volume (S \ ⋃ p ∈ A, bunka A p)).toReal := ENNReal.toReal_nonneg
  have hx0 : 0 ≤ ∑ k ∈ K, (angle (q k - c k) (q' k - c k) - π / 3) := by
    refine Finset.sum_nonneg fun k hk => ?_
    obtain ⟨hc, h1, h2, d1, d2, hne, -⟩ := hK k hk
    have := uhel_sousedu (q k - c k) (q' k - c k) 1 1 (by rw [← dist_eq_norm]; exact d1)
      (by rw [← dist_eq_norm]; exact d2) le_rfl (by linarith [R_gt]) le_rfl (by linarith [R_gt])
      (by rw [dist_sub_right]; exact hsep _ h1 _ h2 hne)
    rw [w_one] at this; linarith
  have hDR := mul_le_mul_of_nonneg_right hpR hD0
  constructor
  · have h1 := mul_le_mul_of_nonneg_right hl.le hx0
    nlinarith
  · have h1 := mul_nonneg lam_pos.le hx0
    nlinarith
end Bunky
end
section
open Set Metric EuclideanGeometry MeasureTheory Real
open scoped InnerProductSpace BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²}
section Mapa
variable (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
noncomputable def odch (t : {z // z ∈ contactDarts C}) : ℝ :=
  π / 6 - |arcsin ⟪vek t, vek (CombMap.phi (mapa C hsep) t)⟫_ℝ|
noncomputable def soucetPasu (e : {z // z ∈ contactDarts C}) : ℝ :=
  ∑ i ∈ Finset.range (pocetK hsep O e), odch hsep (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] e))
noncomputable def smer (e : {z // z ∈ contactDarts C}) : AddCircle (π / 3) := (VahaW.ang (nor e) : ℝ)
end Mapa
theorem norma_nor' (e : {z // z ∈ contactDarts C}) : ‖nor e‖ = 1 := Most.norma_nor e
theorem inner_nor_nor (d e : {z // z ∈ contactDarts C}) : ⟪nor d, nor e⟫_ℝ = ⟪vek d, vek e⟫_ℝ := by
  rw [PiLp.inner_apply, PiLp.inner_apply, Fin.sum_univ_two, Fin.sum_univ_two]
  simp [nor]; ring
section Sit
variable {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
theorem kosy_phi (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    Kosy h.sepC O (CombMap.phi (mapa C h.sepC) t) := by
  refine ⟨fun h' => ht.1 ((phi_mem hv.vne.1 _).mp h'), ?_⟩
  rw [← ht.2]
  exact congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl))
theorem a4 (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    vek (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) t)) = -vek t ∧
      |⟪vek t, vek (CombMap.phi (mapa C h.sepC) t)⟫_ℝ| < 1 / 2 ∧
      det2 (vek t) (vek (CombMap.phi (mapa C h.sepC) t)) < 0 :=
  A4 hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) ht
theorem inner_phi (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    ⟪vek (CombMap.phi (mapa C h.sepC) t), vek (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) t))⟫_ℝ =
      -⟪vek t, vek (CombMap.phi (mapa C h.sepC) t)⟫_ℝ := by
  rw [(a4 hv ht).1, inner_neg_right, real_inner_comm]
theorem odch_phi (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    odch h.sepC (CombMap.phi (mapa C h.sepC) t) = odch h.sepC t := by
  rw [odch, odch, inner_phi hv ht, arcsin_neg, abs_neg]
theorem arcsin_mez {s : ℝ} (hs : |s| < 1 / 2) : |arcsin s| < π / 6 := by
  have hp := pi_pos
  obtain ⟨h1, h2⟩ := abs_lt.mp hs
  rw [abs_lt]
  constructor
  · rw [lt_arcsin_iff_sin_lt' ⟨by linarith, by linarith⟩, sin_neg, sin_pi_div_six]; linarith
  · rw [arcsin_lt_iff_lt_sin' ⟨by linarith, by linarith⟩, sin_pi_div_six]; linarith
theorem odch_pos (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    0 < odch h.sepC t := sub_pos.mpr (arcsin_mez (a4 hv ht).2.1)
theorem hustota (hv : Vst A V I C h O) : π * diam (A : Set ℝ²) ^ 2 / 4 ≤ A.card * (√3 / 2) := by
  have h1 : diam (A : Set ℝ²) ≤ √(2 * √3 / π * A.card) := by linarith [hv.hust]
  have h2 := pow_le_pow_left₀ diam_nonneg h1 2
  rw [sq_sqrt (by positivity)] at h2
  calc π * diam (A : Set ℝ²) ^ 2 / 4 ≤ π * (2 * √3 / π * A.card) / 4 := by gcongr
    _ = A.card * (√3 / 2) := by field_simp; ring
theorem dist_vek (t : {z // z ∈ contactDarts C}) : dist t.1.1 t.1.2 = 1 :=
  (H1Planar.mem_contactDarts.mp t.2).2.2
theorem soucet_odch (hv : Vst A V I C h O) :
    ∑ t ∈ Finset.univ.filter (Kosy h.sepC O), odch h.sepC t ≤ 128 * diam (A : Set ℝ²) + 76 := by
  have hCA : ∀ x ∈ C, x ∈ A := fun x hx => ((h.hC x).mp hx).1
  have hd1 : ∀ t : {z // z ∈ contactDarts C}, t.1.1 ∈ A := fun t => hCA _ (H1Planar.mem_contactDarts.mp t.2).1
  have hd2 : ∀ t : {z // z ∈ contactDarts C}, t.1.2 ∈ A := fun t => hCA _ (H1Planar.mem_contactDarts.mp t.2).2.1
  let F := CombMap.phi (mapa C h.sepC)
  let s : {z // z ∈ contactDarts C} → ℝ := fun t => ⟪vek t, vek (F t)⟫_ℝ
  let K := (Finset.univ.filter (Kosy h.sepC O)).filter fun t => s t ≤ 0
  have e1 : ∀ t : {z // z ∈ contactDarts C}, t.1.1 - t.1.2 = -vek t := fun t => (neg_sub _ _).symm
  have e2 : ∀ t : {z // z ∈ contactDarts C}, (F t).1.2 - t.1.2 = vek (F t) := fun t => by
    rw [vek, show (F t).1.1 = t.1.2 from phi1 h.sepC t]
  have hu : ∀ t, InnerProductGeometry.angle (t.1.1 - t.1.2) ((F t).1.2 - t.1.2) = π / 2 + arcsin (s t) := fun t => by
    rw [e1, e2, InnerProductGeometry.angle, norm_neg, norma_vek, norma_vek, inner_neg_left, arccos_eq_pi_div_two_sub_arcsin]
    rw [mul_one, div_one, arcsin_neg]; ring
  have hs0 : ∀ t ∈ K, arcsin (s t) ≤ 0 := fun t ht => arcsin_nonpos.mpr (Finset.mem_filter.mp ht).2
  have hK : ∀ t ∈ K, Kosy h.sepC O t := fun t ht =>
    (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2
  have hc3 := (Bunky.soucet_odchylek_cislo A h.sep A Subset.rfl A.finite_toSet.isBounded _ le_rfl
    (hustota hv) K (fun t => t.1.2) (fun t => t.1.1) (fun t => (F t).1.2) (fun t ht => by
      have hF := phi1 h.sepC t
      refine ⟨hd2 t, hd1 t, hd2 _, dist_vek t, ?_, ?_, ?_⟩
      · rw [dist_comm, ← hF]; exact dist_vek _
      · intro he
        have h1 : vek (F t) = -vek t := by rw [← e1, ← e2]; exact congrArg (· - t.1.2) he.symm
        have h2 := (a4 hv (hK t ht)).2.1
        rw [show vek (CombMap.phi (mapa C h.sepC) t) = -vek t from h1, inner_neg_right,
          real_inner_self_eq_norm_sq, norma_vek] at h2
        norm_num at h2
      · rw [hu]; linarith [hs0 t ht]) (fun t ht u hu' htu hc => by
      refine ⟨fun he => htu (Subtype.ext (Prod.ext he.1 hc)), fun he => ?_⟩
      have h1 : vek (F t) = -vek u := by
        rw [← e1, ← e2]; exact congrArg₂ (· - ·) he.2 hc
      have h2 : vek (F u) = -vek t := by
        rw [← e1, ← e2]; exact congrArg₂ (· - ·) he.1.symm hc.symm
      have d1 := (a4 hv (hK t ht)).2.2
      have d2 := (a4 hv (hK u hu')).2.2
      rw [show vek (CombMap.phi (mapa C h.sepC) t) = -vek u from h1] at d1
      rw [show vek (CombMap.phi (mapa C h.sepC) u) = -vek t from h2] at d2
      simp only [det2, PiLp.neg_apply] at d1 d2
      linarith)).1
  have hKs : ∑ t ∈ K, odch h.sepC t ≤ 64 * diam (A : Set ℝ²) + 38 := by
    refine le_of_eq_of_le (Finset.sum_congr rfl fun t ht => ?_) hc3
    rw [hu, odch, show ⟪vek t, vek (CombMap.phi (mapa C h.sepC) t)⟫_ℝ = s t from rfl, abs_of_nonpos (hs0 t ht)]
    ring
  have hL : ∑ t ∈ (Finset.univ.filter (Kosy h.sepC O)).filter (fun t => ¬ s t ≤ 0), odch h.sepC t ≤
      ∑ t ∈ K, odch h.sepC t := by
    rw [← Finset.sum_congr rfl fun t ht => odch_phi hv (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2,
      ← Finset.sum_image (f := odch h.sepC) (g := F) fun a _ b _ hab => F.injective hab]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun t ht _ => (odch_pos hv (hK t ht)).le
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨ht1, ht2⟩ := Finset.mem_filter.mp ht
    have hk := (Finset.mem_filter.mp ht1).2
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, kosy_phi hv hk⟩, ?_⟩
    change ⟪vek (F t), vek (F (F t))⟫_ℝ ≤ 0
    rw [inner_phi hv hk]
    have : 0 < s t := not_le.mp ht2
    exact neg_nonpos.mpr this.le
  rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.filter (Kosy h.sepC O)) fun t => s t ≤ 0]
  linarith
theorem krok_jediny (hv : Vst A V I C h O) {e : {z // z ∈ contactDarts C}} {i j : ℕ}
    (hi : i ≤ pocetK h.sepC O e) (hj : j ≤ pocetK h.sepC O e)
    (hij : (tau h.sepC)^[i] e = (tau h.sepC)^[j] e) : i = j :=
  (jePas hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) (pas_pocetK e)).injektivni hi hj (congrArg (fun x => x.1.2) hij)
theorem soucet_pasu (hv : Vst A V I C h O) :
    ∑ e ∈ Finset.univ.filter (Konec h.sepC O), soucetPasu h.sepC O e ≤ 128 * diam (A : Set ℝ²) + 76 := by
  refine le_trans ?_ (soucet_odch hv)
  simp only [soucetPasu]
  rw [Finset.sum_sigma', ← Finset.sum_image (f := odch h.sepC)
    (g := fun x : (_ : {z // z ∈ contactDarts C}) × ℕ => CombMap.alpha (mapa C h.sepC) ((tau h.sepC)^[x.2] x.1))]
  · refine Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => ?_) fun t ht _ =>
      (odch_pos hv (Finset.mem_filter.mp ht).2).le
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hu
    obtain ⟨-, h2⟩ := Finset.mem_sigma.mp hx
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, pas_pocetK x.1 x.2 (Finset.mem_range.mp h2)⟩
  · rintro ⟨e, i⟩ hx ⟨e', i'⟩ hx' hh
    obtain ⟨h1, h2⟩ := Finset.mem_sigma.mp hx
    obtain ⟨h1', h2'⟩ := Finset.mem_sigma.mp hx'
    have h3 := (Finset.mem_range.mp h2).le
    have h3' := (Finset.mem_range.mp h2').le
    have hh := (CombMap.alpha (mapa C h.sepC)).injective hh
    obtain rfl := stejna_hrana hv.vne.1 (Finset.mem_filter.mp h1).2 (Finset.mem_filter.mp h1').2 h3 h3' hh
    obtain rfl := krok_jediny hv h3 h3' hh
    rfl
theorem soucetPasu_nonneg (hv : Vst A V I C h O) (e : {z // z ∈ contactDarts C}) : 0 ≤ soucetPasu h.sepC O e :=
  Finset.sum_nonneg fun i hi => (odch_pos hv (pas_pocetK e i (Finset.mem_range.mp hi))).le
theorem pas_sipky (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    Konec h.sepC O (druhy h.sepC O t) ∧ pocetK h.sepC O t < pocetK h.sepC O (druhy h.sepC O t) ∧
      (tau h.sepC)^[pocetK h.sepC O t] (druhy h.sepC O t) = CombMap.alpha (mapa C h.sepC) t := by
  have h3 := h.a3h hv.tri hv.vne
  have hp := pas_pocetK (hsep := h.sepC) (O := O) t
  refine ⟨druhy_konec hv.tri hv.vne.1 h3 t, ?_, ?_⟩
  · by_contra hlt
    have hk := druhy_konec hv.tri hv.vne.1 h3 (druhy h.sepC O t)
    set j := pocetK h.sepC O (druhy h.sepC O t) with hj
    have e : druhy h.sepC O (druhy h.sepC O t) = (tau h.sepC)^[pocetK h.sepC O t - j] t := by
      have hz := zpet hp (not_lt.mp hlt)
      change CombMap.alpha (mapa C h.sepC) ((tau h.sepC)^[j] (druhy h.sepC O t)) = _
      rw [show druhy h.sepC O t = CombMap.alpha (mapa C h.sepC) ((tau h.sepC)^[pocetK h.sepC O t] t) from rfl, hz]
      rfl
    rw [e] at hk
    refine hk ?_
    rcases Nat.eq_zero_or_pos (pocetK h.sepC O t - j) with h0 | h0
    · rw [h0]; exact ht
    · obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero h0.ne'
      rw [hm, Function.iterate_succ_apply']
      exact kosy_tau hv.vne.1 (hp m (by omega))
  · have := zpet hp (le_refl _)
    rw [Nat.sub_self] at this
    exact this
theorem pocet_kroku (hv : Vst A V I C h O) (e : {z // z ∈ contactDarts C}) (z : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (S : Finset ℕ) (hS : ∀ i ∈ S, i ≤ pocetK h.sepC O e ∧ dist ((tau h.sepC)^[i] e).1.2 z ≤ r) :
    (S.card : ℝ) ≤ 12 / 5 * r + 1 := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp; positivity
  have hP := jePas hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) (pas_pocetK e)
  have h1 : S.card ≤ S.max' hne - S.min' hne + 1 := by
    have : S ⊆ Finset.Icc (S.min' hne) (S.max' hne) := fun i hi =>
      Finset.mem_Icc.mpr ⟨S.min'_le i hi, S.le_max' i hi⟩
    refine (Finset.card_le_card this).trans ?_
    rw [Nat.card_Icc]; have := S.min'_le_max' hne; omega
  obtain ⟨a1, a2⟩ := hS _ (S.max'_mem hne)
  obtain ⟨b1, b2⟩ := hS _ (S.min'_mem hne)
  have h3 : ((S.max' hne - S.min' hne : ℕ) : ℝ) ≤ 12 / 5 * r := by
    rcases (S.min'_le_max' hne).eq_or_lt with he | hlt
    · rw [he, Nat.sub_self]; simp; positivity
    have k1 := Pasy.posun (p := fun i => ((tau h.sepC)^[i] e).1.2) (n := nor e) (fun i hi => hP.slozka hi) hlt a1
    have k2 := real_inner_le_norm (((tau h.sepC)^[S.max' hne] e).1.2 - ((tau h.sepC)^[S.min' hne] e).1.2) (nor e)
    rw [norma_nor' e, mul_one, ← dist_eq_norm] at k2
    have k3 := dist_triangle_right ((tau h.sepC)^[S.max' hne] e).1.2 ((tau h.sepC)^[S.min' hne] e).1.2 z
    have k4 : (17 / 20 : ℝ) < √3 / 2 := by
      rw [lt_div_iff₀ two_pos]; exact lt_sqrt_of_sq_lt (by norm_num)
    have k5 : ((S.max' hne - S.min' hne : ℕ) : ℝ) * (√3 / 2) ≤ 2 * r := by
      refine (k1.le.trans k2).trans ?_; linarith
    have k6 : (0 : ℝ) ≤ ((S.max' hne - S.min' hne : ℕ) : ℝ) := Nat.cast_nonneg _
    nlinarith
  have : (S.card : ℝ) ≤ ((S.max' hne - S.min' hne : ℕ) : ℝ) + 1 := by exact_mod_cast h1
  linarith
theorem pocet_pasu (hv : Vst A V I C h O) (B : Finset {z // z ∈ contactDarts C}) (z : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (S : Finset {z // z ∈ contactDarts C})
    (hS : ∀ t ∈ S, Kosy h.sepC O t ∧ dist t.1.1 z ≤ r ∧ druhy h.sepC O t ∈ B) :
    (S.card : ℝ) ≤ B.card * (12 / 5 * r + 1) := by
  rw [Finset.card_eq_sum_card_fiberwise (f := druhy h.sepC O) (t := B) fun t ht => (hS t ht).2.2]
  push_cast
  rw [← nsmul_eq_mul]
  refine Finset.sum_le_card_nsmul _ _ _ fun e _ => ?_
  have hinj : Set.InjOn (pocetK h.sepC O) (S.filter fun t => druhy h.sepC O t = e) := by
    intro a ha b hb hab
    obtain ⟨a1, a2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp ha)
    obtain ⟨b1, b2⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hb)
    have ea := (pas_sipky hv (hS a a1).1).2.2
    have eb := (pas_sipky hv (hS b b1).1).2.2
    rw [a2] at ea
    rw [b2, ← hab, ea] at eb
    exact (CombMap.alpha (mapa C h.sepC)).injective eb
  rw [← Finset.card_image_of_injOn hinj]
  refine pocet_kroku hv e z hr _ fun i hi => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hi
  obtain ⟨t1, t2⟩ := Finset.mem_filter.mp ht
  obtain ⟨-, k1, k2⟩ := pas_sipky hv (hS t t1).1
  rw [t2] at k1 k2
  exact ⟨k1.le, by rw [k2]; exact (hS t t1).2.1⟩
theorem pocet_pasu_phi (hv : Vst A V I C h O) (B : Finset {z // z ∈ contactDarts C}) (z : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (S : Finset {z // z ∈ contactDarts C}) (hS : ∀ t ∈ S, Kosy h.sepC O t ∧ dist t.1.1 z ≤ r ∧
      druhy h.sepC O (CombMap.phi (mapa C h.sepC) t) ∈ B) :
    (S.card : ℝ) ≤ B.card * (12 / 5 * (r + 1) + 1) := by
  rw [← Finset.card_image_of_injective S (CombMap.phi (mapa C h.sepC)).injective]
  refine pocet_pasu hv B z (by linarith) _ fun u hu => ?_
  obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp hu
  obtain ⟨a, b, c⟩ := hS t ht
  refine ⟨kosy_phi hv a, ?_, c⟩
  rw [phi1]
  have := dist_triangle t.1.2 t.1.1 z
  rw [dist_comm t.1.2 t.1.1, dist_vek] at this
  linarith
theorem kruh_le {x y : ℝ} (k : ℤ) : ‖(x : AddCircle (π / 3))‖ ≤ y ∨ y < |x - k * (π / 3)| := by
  refine or_iff_not_imp_right.mpr fun hy => ?_
  have hp : 0 < π / 3 := by positivity
  refine le_trans ?_ (not_lt.mp hy)
  rw [AddCircle.norm_eq' _ hp]
  have e : |x - k * (π / 3)| = π / 3 * |(π / 3)⁻¹ * x - k| := by
    rw [← abs_of_pos hp, ← abs_mul, abs_of_pos hp]; congr 1; field_simp
  rw [e]
  exact mul_le_mul_of_nonneg_left (round_le _ k) hp.le
theorem dist_smer {d e : {z // z ∈ contactDarts C}} {y : ℝ} (k : ℤ)
    (hk : |VahaW.ang (nor d) - VahaW.ang (nor e) - k * (π / 3)| ≤ y) : dist (smer d) (smer e) ≤ y := by
  rw [dist_eq_norm, smer, smer, ← AddCircle.coe_sub]
  exact (kruh_le k).resolve_right (not_lt.mpr hk)
theorem smer_krok (hv : Vst A V I C h O) {t : {z // z ∈ contactDarts C}} (ht : Kosy h.sepC O t) :
    dist (smer t) (smer (CombMap.phi (mapa C h.sepC) t)) ≤ odch h.sepC t := by
  set u := CombMap.phi (mapa C h.sepC) t with hu
  have hs := (a4 hv ht).2.1
  rw [← hu, ← inner_nor_nor] at hs
  have hc : cos (VahaW.ang (nor t) - VahaW.ang (nor u)) = ⟪nor t, nor u⟫_ℝ := by
    obtain ⟨c1, s1⟩ := VahaW.ang_cs _ (norma_nor' t)
    obtain ⟨c2, s2⟩ := VahaW.ang_cs _ (norma_nor' u)
    rw [cos_sub, c1, s1, c2, s2, PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]
  have ho : odch h.sepC t = π / 6 - |arcsin ⟪nor t, nor u⟫_ℝ| := by rw [odch, ← hu, inner_nor_nor]
  rw [ho]
  set s := ⟪nor t, nor u⟫_ℝ with hsd
  obtain ⟨l1, l2⟩ := abs_lt.mp hs
  rw [← cos_arccos (by linarith : -1 ≤ s) (by linarith)] at hc
  obtain ⟨m, hm⟩ := cos_eq_cos_iff.mp hc.symm
  have ha := arcsin_mez hs
  rw [arccos_eq_pi_div_two_sub_arcsin] at hm
  rcases le_total 0 (arcsin s) with h0 | h0
  · rw [abs_of_nonneg h0] at ha ⊢
    rcases hm with hm | hm
    · refine dist_smer (6 * m + 1) (le_of_eq ?_)
      rw [hm]; push_cast
      rw [abs_of_nonneg (by linarith)]; ring
    · refine dist_smer (6 * m - 1) (le_of_eq ?_)
      rw [hm]; push_cast
      rw [abs_of_nonpos (by linarith)]; ring
  · rw [abs_of_nonpos h0] at ha ⊢
    rcases hm with hm | hm
    · refine dist_smer (6 * m + 2) (le_of_eq ?_)
      rw [hm]; push_cast
      rw [abs_of_nonpos (by linarith)]; ring
    · refine dist_smer (6 * m - 2) (le_of_eq ?_)
      rw [hm]; push_cast
      rw [abs_of_nonneg (by linarith)]; ring
theorem smer_neg {d e : {z // z ∈ contactDarts C}} (hde : vek e = -vek d) : smer e = smer d := by
  have hn : nor e = -nor d := by
    ext j; fin_cases j <;> simp [nor, hde]
  obtain ⟨c1, s1⟩ := VahaW.ang_cs _ (norma_nor' d)
  obtain ⟨c2, s2⟩ := VahaW.ang_cs _ (norma_nor' e)
  have hc : cos (VahaW.ang (nor e) - VahaW.ang (nor d)) = cos π := by
    have h1 := cos_sq_add_sin_sq (VahaW.ang (nor d))
    rw [c1, s1] at h1
    rw [cos_sub, c1, s1, c2, s2, hn, cos_pi, PiLp.neg_apply, PiLp.neg_apply]; linarith
  obtain ⟨m, hm⟩ := cos_eq_cos_iff.mp hc.symm
  refine dist_le_zero.mp ?_
  rcases hm with hm | hm
  · exact dist_smer (6 * m + 3) (le_of_eq (by rw [hm]; push_cast; rw [abs_eq_zero]; ring))
  · exact dist_smer (6 * m - 3) (le_of_eq (by rw [hm]; push_cast; rw [abs_eq_zero]; ring))
theorem smer_druhy (hv : Vst A V I C h O) (d : {z // z ∈ contactDarts C}) :
    smer (druhy h.sepC O d) = smer d :=
  smer_neg (vek_druhy hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) d)
theorem smer_orientace {d : {z // z ∈ contactDarts C}} {Θ η : ℝ} (hη : η ≤ π)
    (hd : dist (smer d) (Θ : AddCircle (π / 3)) ≤ η) :
    ∃ k : ℤ, cos η ≤ ⟪nor d, VahaW.dir (Θ + k * (π / 3))⟫_ℝ := by
  rw [dist_eq_norm, smer, ← AddCircle.coe_sub, AddCircle.norm_eq] at hd
  refine ⟨round ((π / 3)⁻¹ * (VahaW.ang (nor d) - Θ)), ?_⟩
  rw [VahaW.inner_dir _ (norma_nor' d), ← cos_abs (_ - _)]
  refine cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) hη ?_
  rwa [← sub_sub]
end Sit
end Kostra
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
theorem telo_obal {C : Finset ℝ²} {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    telo f = obal hsep d := by
  unfold telo obal
  congr 1
  ext p
  simp only [Finset.coe_image, mem_image, Finset.mem_coe, mem_ofPred_eq]
  refine exists_congr fun e => and_congr_left fun _ => ?_
  rw [← Most.orbita hf hd]; exact H1Planar.mem_orbitOf_iff _
end Kostra
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V side diam_ge_two inner_coord dist_sq)
namespace LemmaS
def kriz (x y r : ℝ²) : ℝ := (y 0 - x 0) * (r 1 - x 1) - (y 1 - x 1) * (r 0 - x 0)
theorem v_trojuhelniku (S : Set ℝ²) (a b c p : ℝ²) (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S)
    (h1 : 0 ≤ kriz a b p) (h2 : 0 < kriz b c p) (h3 : 0 ≤ kriz c a p) :
    p ∈ convexHull ℝ S := by
  set s := kriz b c p + kriz c a p + kriz a b p with hs
  have hs0 : 0 < s := by linarith
  have hp : p = (kriz b c p / s) • a + (kriz c a p / s) • b + (kriz a b p / s) • c := by
    have e : ∀ i : Fin 2, s * p i = kriz b c p * a i + kriz c a p * b i + kriz a b p * c i := by
      intro i; rw [hs]; unfold kriz; fin_cases i <;> simp <;> ring
    ext i
    have := e i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp
    linarith
  rw [hp]
  have hC := convex_convexHull ℝ S
  have key := hC.sum_mem (t := Finset.univ) (w := ![kriz b c p / s, kriz c a p / s, kriz a b p / s])
    (z := ![a, b, c]) (by intro i _; fin_cases i <;> simp <;> positivity)
    (by simp [Fin.sum_univ_three]; field_simp; linarith)
    (by intro i _; fin_cases i <;> simp <;> exact subset_convexHull ℝ S ‹_›)
  simpa [Fin.sum_univ_three] using key
theorem v_obalu (S : Set ℝ²) (m : ℕ) (hm : 3 ≤ m) (c : ℕ → ℝ²) (hS : ∀ i, c i ∈ S)
    (hper : c m = c 0) (p : ℝ²) (h : ∀ i, 0 < kriz (c i) (c (i + 1)) p) :
    p ∈ convexHull ℝ S := by
  have hex : ∃ j, 1 ≤ j ∧ kriz (c 0) (c (j + 1)) p ≤ 0 := by
    refine ⟨m - 2, by omega, ?_⟩
    have h1 := h (m - 1)
    rw [show m - 1 + 1 = m by omega, hper] at h1
    rw [show m - 2 + 1 = m - 1 by omega]
    unfold kriz at *; linarith
  classical
  obtain ⟨hj1, hj⟩ := Nat.find_spec hex
  have hmin := fun k => Nat.find_min hex (m := k)
  set j := Nat.find hex
  have hj0 : 0 < kriz (c 0) (c j) p := by
    rcases Nat.lt_or_ge 1 j with h1 | h1
    · have := hmin (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      by_contra h'
      exact this ⟨by omega, not_lt.mp h'⟩
    · rw [show j = 0 + 1 by omega]; exact h 0
  refine v_trojuhelniku S (c 0) (c j) (c (j + 1)) p (hS _) (hS _) (hS _) hj0.le (h j) ?_
  unfold kriz at *; linarith
theorem krajni (A : Finset ℝ²) (v q : ℝ²) (hD : 0 < diam (A : Set ℝ²)) (hq : q ∈ A)
    (hvq : dist v q = diam (A : Set ℝ²)) : v ∉ convexHull ℝ ((A : Set ℝ²) \ {v}) := by
  have hsub : (A : Set ℝ²) \ {v} ⊆ closedBall q (diam (A : Set ℝ²)) \ {v} := fun x hx =>
    ⟨mem_closedBall.mpr (dist_le_diam_of_mem A.finite_toSet.isBounded hx.1 hq), hx.2⟩
  have hconv : Convex ℝ (closedBall q (diam (A : Set ℝ²)) \ {v}) := by
    intro x hx y hy a b ha hb hab
    refine ⟨convex_closedBall q _ hx.1 hy.1 ha hb hab, fun he => ?_⟩
    rw [mem_singleton_iff] at he
    rcases eq_or_ne x y with rfl | hxy
    · rw [← add_smul, hab, one_smul] at he; exact hx.2 he
    rcases ha.eq_or_lt with rfl | ha
    · rw [zero_add] at hab; subst hab; simp at he; exact hy.2 he
    rcases hb.eq_or_lt with rfl | hb
    · rw [add_zero] at hab; subst hab; simp at he; exact hx.2 he
    have := strictConvex_closedBall ℝ q (diam (A : Set ℝ²)) hx.1 hy.1 hxy ha hb hab
    rw [he, interior_closedBall q hD.ne', mem_ball, hvq] at this
    exact lt_irrefl _ this
  exact fun h => (convexHull_min hsub hconv h).2 rfl
theorem polorovina (A : Finset ℝ²) (hsep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q)
    (hD : 2 ≤ diam (A : Set ℝ²)) (a b : ℝ²) (ha : a ∈ A) (hb : b ∈ A) (hab : dist a b = 1)
    (ha' : ∃ q ∈ A, dist a q = diam (A : Set ℝ²)) (hb' : ∃ q ∈ A, dist b q = diam (A : Set ℝ²)) :
    ∃ w : ℝ², ‖w‖ = 1 ∧ ⟪b - a, w⟫_ℝ = 0 ∧ ∀ r ∈ A, r ≠ a → r ≠ b → 0 < ⟪r - a, w⟫_ℝ := by
  have he : (b 0 - a 0) ^ 2 + (b 1 - a 1) ^ 2 = 1 := by
    have h := dist_sq b a
    rw [dist_comm, hab] at h; linarith
  let n : ℝ² := !₂[-(b 1 - a 1), b 0 - a 0]
  have hn : ‖n‖ = 1 := by
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one]
    simp [n, Fin.sum_univ_two]; linarith
  have h0 : ⟪b - a, n⟫_ℝ = 0 := by rw [inner_coord]; simp [n]; ring
  have hk : ∀ r : ℝ², ⟪r - a, n⟫_ℝ = kriz a b r := by
    intro r; rw [inner_coord]; simp [n, kriz]; ring
  have hs := side A hsep hD a b ha hb hab ha' hb'
  by_cases hall : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < kriz a b r
  · exact ⟨n, hn, h0, fun r hr h1 h2 => by rw [hk]; exact hall r hr h1 h2⟩
  · push Not at hall
    obtain ⟨z, hz, za, zb, hz0⟩ := hall
    refine ⟨-n, by rw [norm_neg, hn], by rw [inner_neg_right, h0, neg_zero], fun r hr h1 h2 => ?_⟩
    have := hs z r hz hr za zb h1 h2
    rw [inner_neg_right, hk]
    unfold kriz at *
    nlinarith
theorem na_primce (A : Finset ℝ²) (a b w : ℝ²) (h0 : ⟪b - a, w⟫_ℝ = 0)
    (h : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < ⟪r - a, w⟫_ℝ) (r : ℝ²) (hr : r ∈ A)
    (hl : r ∈ line[ℝ, a, b]) : r = a ∨ r = b := by
  by_contra hne
  push Not at hne
  have := h r hr hne.1 hne.2
  obtain ⟨t, rfl⟩ := (mem_affineSpan_pair_iff_exists_lineMap_eq).mp hl
  rw [AffineMap.lineMap_apply] at this
  simp [inner_smul_left, h0] at this
theorem lemmaS (A : Finset ℝ²) (hcard : 65 ≤ A.card) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (∀ v∈V, (V.filter (dist v ·=1)).card = 2) ∧
    (∀ a∈V, ∀ b∈V, dist a b=1→
      (∃ w : ℝ², ‖w‖ = 1 ∧ ⟪b-a,w⟫_ℝ=0 ∧ ∀ r∈A, r ≠ a → r ≠ b → 0 < ⟪r-a,w⟫_ℝ) ∧
      ∀ r∈A, r ∈ line[ℝ, a, b]→ r = a ∨ r = b) ∧
    (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) ∧
    ConvexIndependent ℝ (Subtype.val : ↥(V : Set ℝ²) → ℝ²) ∧
    3 ≤ V.card ∧ ∃ c : ℕ → ℝ², (∀ i, c (i + V.card) = c i) ∧
      (∀ i < V.card, ∀ j < V.card, c i = c j → i = j) ∧
      (∀ x, x ∈ V ↔ ∃ i < V.card, c i = x) ∧
      ∀ i, dist (c i) (c (i + 1)) = 1 ∧ ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) →
        0 < kriz (c i) (c (i + 1)) r := by
  intro D V hsep hdeg
  have hD : 2 ≤ diam (A : Set ℝ²) := diam_ge_two A hcard hsep
  have hV : ∀ x, x ∈ V ↔ x ∈ A ∧ ∃ q ∈ A, dist x q = diam (A : Set ℝ²) := fun x =>
    Finset.mem_filter
  have hne : V.Nonempty := by
    have hA : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨z, hz, hmax⟩ := (A ×ˢ A).exists_max_image (fun z => dist z.1 z.2) (hA.product hA)
    obtain ⟨h1, h2⟩ := Finset.mem_product.mp hz
    refine ⟨z.1, (hV _).mpr ⟨h1, z.2, h2, le_antisymm
      (dist_le_diam_of_mem A.finite_toSet.isBounded h1 h2) ?_⟩⟩
    exact diam_le_of_forall_dist_le dist_nonneg fun x hx y hy =>
      hmax (x, y) (Finset.mem_product.mpr ⟨hx, hy⟩)
  obtain ⟨h3, c, hper, hinj, himg, hc⟩ := rim_cycle_V A V hV hsep hD hne
    (fun v hv => by convert hdeg v hv)
  have hmem : ∀ x, x ∈ V ↔ ∃ i < V.card, c i = x := by
    intro x; conv_lhs => rw [← himg]
    simp
  have hcV : ∀ i, c i ∈ V := by
    intro i
    have hp : ∀ k, c (i % V.card + k * V.card) = c (i % V.card) := by
      intro k
      induction k with
      | zero => simp
      | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
    have := hp (i / V.card)
    rw [Nat.mod_add_div'] at this
    rw [this]
    exact (hmem _).mpr ⟨_, Nat.mod_lt _ (by omega), rfl⟩
  refine ⟨?_, ?_, ?_, ?_, h3, c, hper, hinj, hmem, hc⟩
  · intro v hv
    refine le_antisymm ?_ (hdeg v hv)
    obtain ⟨i, hi, rfl⟩ := (hmem v).mp hv
    obtain ⟨k, hk⟩ : ∃ k, c (k + 1) = c i := ⟨i + V.card - 1, by
      rw [show i + V.card - 1 + 1 = i + V.card by omega, hper]⟩
    rw [← hk]
    refine (Finset.card_le_card (t := {c k, c (k + 2)}) fun u hu => ?_).trans Finset.card_le_two
    obtain ⟨huV, hu1⟩ := Finset.mem_filter.mp hu
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hno
    push Not at hno
    have hA := fun x hx => ((hV x).mp hx).1
    have hne1 : ∀ x y : ℝ², dist x y = 1 → x ≠ y := by
      rintro x _ h rfl; simp at h
    have huv := (hne1 _ _ hu1).symm
    have d1 := (hc k).1
    have d2 := (hc (k + 1)).1
    have p1 := (hc k).2 u (hA u huV) hno.1 huv
    have p2 := (hc (k + 1)).2 u (hA u huV) huv hno.2
    have hs := side A hsep hD (c (k + 1)) u (hA _ (hcV _)) (hA u huV) hu1
      ((hV _).mp (hcV _)).2 ((hV u).mp huV).2 (c k) (c (k + 2)) (hA _ (hcV _)) (hA _ (hcV _))
      (hne1 _ _ d1) hno.1.symm (hne1 _ _ d2).symm hno.2.symm
    rw [show k + 1 + 1 = k + 2 by ring] at p2
    nlinarith
  · intro a ha b hb hab
    obtain ⟨ha1, ha2⟩ := (hV a).mp ha
    obtain ⟨hb1, hb2⟩ := (hV b).mp hb
    obtain ⟨w, hw, h0, h⟩ := polorovina A hsep hD a b ha1 hb1 hab ha2 hb2
    exact ⟨⟨w, hw, h0, h⟩, na_primce A a b w h0 h⟩
  · intro p hp
    by_cases hpV : p ∈ V
    · exact subset_convexHull ℝ _ hpV
    · refine v_obalu _ V.card h3 c hcV (by simpa using hper 0) p fun i => (hc i).2 p hp ?_ ?_
      · rintro rfl; exact hpV (hcV _)
      · rintro rfl; exact hpV (hcV _)
  · rw [convexIndependent_set_iff_notMem_convexHull_sdiff]
    intro v hv h
    obtain ⟨_, q, hq, hvq⟩ := (hV v).mp hv
    exact krajni A v q (by linarith) hq hvq
      (convexHull_mono (sdiff_subset_sdiff_left fun x hx => ((hV x).mp hx).1) h)
end LemmaS
end
section
open Set Metric EuclideanGeometry MeasureTheory Real
open scoped InnerProductSpace BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
theorem A_obal (hv : Vst A V I C h O) (h65 : 65 ≤ A.card) : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) := by
  have e : V = A.filter fun x => ∃ q ∈ A, dist x q = diam (A : Set ℝ²) := by
    ext x; rw [Finset.mem_filter, h.hV]
  have := (LemmaS.lemmaS A h65 h.sep (fun v hv => by
    have := h.deg v (by rw [e]; exact hv); rw [e] at this; convert this)).2.2.1
  rw [e]; exact this
theorem A_blizko (hv : Vst A V I C h O) (h65 : 65 ≤ A.card) {δ : ℝ} {c : ℝ²}
    (hc : Blizko V (diam (A : Set ℝ²)) δ c) :
    ∀ x ∈ A, dist x c ≤ (1 / 2 + δ) * diam (A : Set ℝ²) := fun x hx =>
  mem_closedBall.mp (convexHull_min (fun v hv => mem_closedBall.mpr (by
    have := (abs_le.mp (hc v hv)).2; linarith)) (convex_closedBall _ _) (A_obal hv h65 hx))
theorem v_uvnitr (hv : Vst A V I C h O) (h65 : 65 ≤ A.card) {x : ℝ²} (hx : x ∈ A) (hxV : x ∉ V) :
    x ∈ Uvnitr O := by
  intro d hd
  have hdV : d.1.1 ∈ V := by rw [← hv.vne.2.1]; exact Finset.mem_image_of_mem _ hd
  have hdV2 := (hv.vne.2.2 d hd).1
  have h0 : 0 ≤ ⟪x - d.1.1, Most.nor d⟫_ℝ :=
    h.nor_rafek hv.vne hd (convexHull_mono (fun v hv' => h.VC v hv') (A_obal hv h65 hx))
  refine h0.lt_of_ne' fun he => ?_
  obtain ⟨a1, a2⟩ := (h.hV _).mp hdV
  obtain ⟨b1, b2⟩ := (h.hV _).mp hdV2
  obtain ⟨w, -, w0, w1⟩ := LemmaS.polorovina A h.sep h.two_le _ _ a1 b1 (dist_vek d) a2 b2
  have h1 := w1 x hx (fun e => hxV (e ▸ hdV)) (fun e => hxV (e ▸ hdV2))
  have hn : ⟪vek d, Most.nor d⟫_ℝ = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [Most.nor]; ring
  have hw : ⟪w, vek d⟫_ℝ = 0 := by rw [real_inner_comm]; exact w0
  rw [Pasy.rozklad (norma_vek d) (Most.norma_nor d) hn (x - d.1.1) w, he, hw] at h1
  simp at h1
theorem vrchol_kosy (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} (hd : Kosy h.sepC O d) {x : ℝ²}
    (hx : x ∈ obal h.sepC d) : ∃ p ∈ C, dist x p ≤ 1 := by
  set u := vek (CombMap.phi (mapa C h.sepC) d) with hu
  have hC : ∀ g : {z // z ∈ contactDarts C}, g.1.1 ∈ C := fun g => (H1Planar.mem_contactDarts.mp g.2).1
  have hk : ∀ g : {z // z ∈ contactDarts C}, g.1.2 = g.1.1 + vek g := fun g => by rw [vek]; abel
  have q1 : (CombMap.phi (mapa C h.sepC) d).1.1 = d.1.1 + vek d := by rw [phi1, hk]
  have q2 : (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) d)).1.1 = d.1.1 + (vek d + u) := by
    rw [phi1, hk, q1, add_assoc]
  have q3 : (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) d))).1.1 =
      d.1.1 + u := by
    rw [phi1, hk, q2, (a4 hv hd).1]; abel
  have hQ : x ∈ {x : ℝ² | ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1, x = d.1.1 + (r • vek d + s • u)} := by
    refine convexHull_min ?_ (rovnob_konvexni _ _ _) hx
    rintro _ ⟨g, hg, rfl⟩
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rcases sousedni hd.2 hg with rfl | rfl | rfl | e
    · exact ⟨0, z0, 0, z0, by simp⟩
    · exact ⟨1, z1, 0, z0, by rw [q1]; simp⟩
    · exact ⟨1, z1, 1, z1, by rw [q2]; simp⟩
    · refine ⟨0, z0, 1, z1, ?_⟩
      rw [show g = CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) d)) from
        (CombMap.phi (mapa C h.sepC)).injective (e.symm.trans (phi4 hd.2).symm), q3]; simp
  obtain ⟨r, hr, s, hs, rfl⟩ := hQ
  rcases blizky_vrchol (norma_vek d) (norma_vek (CombMap.phi (mapa C h.sepC) d)) hr hs with k | k | k | k
  · exact ⟨_, hC d, by
      rw [dist_eq_norm]; refine le_of_eq_of_le (congrArg Norm.norm ?_) k; module⟩
  · exact ⟨_, hC (CombMap.phi (mapa C h.sepC) d), by
      rw [q1, dist_eq_norm]; refine le_of_eq_of_le (congrArg Norm.norm ?_) k; module⟩
  · exact ⟨_, hC (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) d))), by
      rw [q3, dist_eq_norm]; refine le_of_eq_of_le (congrArg Norm.norm ?_) k; module⟩
  · exact ⟨_, hC (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) d)), by
      rw [q2, dist_eq_norm]; refine le_of_eq_of_le (congrArg Norm.norm ?_) k; module⟩
theorem bod (hv : Vst A V I C h O) (h65 : 65 ≤ A.card) {x : ℝ²} (hx : x ∈ A) (hxV : x ∉ V) :
    (∃ f ∈ hvezdy h.sepC O, x ∈ telo f) ∨ ∃ t, Kosy h.sepC O t ∧ t.1.1 = x := by
  have hst : ∀ d : {z // z ∈ contactDarts C}, d ∉ O → ¬ Kosy h.sepC O d →
      orbitOf (CombMap.phi (mapa C h.sepC)) d ∈ hvezdy h.sepC O := fun d hd hk => by
    have h5 := ((h.konec_iff hv.tri d).mp hk).resolve_left hd
    refine Finset.mem_filter.mpr ⟨Finset.mem_erase.mpr ⟨fun e => hd ?_, (H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩⟩, h5⟩
    rw [← e]; exact (H1Planar.mem_orbitOf_iff _).mpr .rfl
  by_cases hxC : x ∈ C
  · obtain ⟨-, q, hq, hxq⟩ := (h.hC x).mp hxC
    let d : {z // z ∈ contactDarts C} := ⟨(x, q), (h.mem_darts _).mpr ⟨hx, hq, hxq⟩⟩
    have hd : d ∉ O := fun hd => hxV (by rw [← hv.vne.2.1]; exact Finset.mem_image_of_mem (fun d : {z // z ∈ contactDarts C} => d.1.1) hd)
    by_cases hk : Kosy h.sepC O d
    · exact Or.inr ⟨d, hk, rfl⟩
    · exact Or.inl ⟨_, hst d hd hk, subset_convexHull ℝ _
        (Finset.mem_coe.mpr (Finset.mem_image_of_mem (fun d : {z // z ∈ contactDarts C} => d.1.1) ((H1Planar.mem_orbitOf_iff _).mpr .rfl)))⟩
  · left
    have hdal : ∀ p ∈ C, 1 < dist x p := fun p hp => by
      have hpA := ((h.hC p).mp hp).1
      refine (h.sep x hx p hpA fun e => hxC (e ▸ hp)).lt_of_ne fun e => hxC ((h.hC x).mpr ⟨hx, p, hpA, e.symm⟩)
    have hm : Mimo C x := fun e he hxe => by
      obtain ⟨e1, e2, e3⟩ := H1Planar.mem_contactDarts.mp he
      have := dist_add_dist_of_mem_segment hxe
      rw [e3, dist_comm] at this
      linarith [hdal _ e1, hdal _ e2]
    obtain ⟨f, ⟨hf, hfO, hxf⟩, -⟩ := h.B6 hv.tri hv.vne (v_uvnitr hv h65 hx hxV) hm
    obtain ⟨d, hd⟩ := neprazdna hf
    have hxo := st_obal hf hd hxf
    have hdO := jina_stena hf hv.vne.1 hfO hd
    have hk : ¬ Kosy h.sepC O d := fun hk => by
      obtain ⟨p, hp, hxp⟩ := vrchol_kosy hv hk hxo
      linarith [hdal p hp]
    have hf2 := hst d hdO hk
    rw [Most.orbita hf hd] at hf2
    exact ⟨f, hf2, by rw [telo_obal hf hd]; exact hxo⟩
theorem hodne_bodu (hv : Vst A V I C h O) (z : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (hd : diam ((A : Set ℝ²) ∪ closedBall z r) ≤ diam (A : Set ℝ²)) :
    3 * r ^ 2 - 1.8 * diam (A : Set ℝ²) - 2 ≤ ((A.filter fun x => dist x z ≤ r + 1).card : ℝ) := by
  set P := A.filter fun x => dist x z ≤ r + 1 with hP
  set S := (A : Set ℝ²) ∪ closedBall z r with hS
  have hb : Bornology.IsBounded S := A.finite_toSet.isBounded.union isBounded_closedBall
  have h1 := (Bunky.soucet_odchylek_cislo A h.sep S subset_union_left hb _ hd (hustota hv)
    (∅ : Finset ℕ) (fun _ => 0) (fun _ => 0) (fun _ => 0) (by simp) (by simp)).2
  have hR := Bunky.R_pos
  have hR1 := Bunky.R_lt
  have hsub : closedBall z r ⊆ (S \ ⋃ p ∈ A, Bunky.bunka A p) ∪ ⋃ p ∈ P, closedBall p Bunky.R := fun y hy => by
    by_cases hyU : y ∈ ⋃ p ∈ A, Bunky.bunka A p
    · right
      obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.mp hyU
      refine mem_iUnion₂.mpr ⟨p, Finset.mem_filter.mpr ⟨hp, ?_⟩, mem_closedBall.mpr hyp.1⟩
      have := dist_triangle_left p z y
      have := mem_closedBall.mp hy
      linarith [hyp.1]
    · exact Or.inl ⟨Or.inr hy, hyU⟩
  have hfin : volume (S \ ⋃ p ∈ A, Bunky.bunka A p) ≠ ⊤ :=
    ne_top_of_le_ne_top hb.measure_lt_top.ne (measure_mono sdiff_subset)
  have hvol : ∀ (w : ℝ²) {ρ : ℝ}, 0 ≤ ρ → (volume (closedBall w ρ)).toReal = π * ρ ^ 2 := fun w ρ hρ => by
    rw [EuclideanSpace.volume_closedBall_fin_two, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hρ]
    simp [mul_comm, pi_pos.le]
  have hfinP : ∑ p ∈ P, volume (closedBall p Bunky.R) ≠ ⊤ :=
    ENNReal.sum_ne_top.mpr fun p _ => measure_closedBall_lt_top.ne
  have h2 : (volume (closedBall z r)).toReal ≤
      (volume (S \ ⋃ p ∈ A, Bunky.bunka A p)).toReal + ∑ p ∈ P, (volume (closedBall p Bunky.R)).toReal := by
    rw [← ENNReal.toReal_sum fun p _ => measure_closedBall_lt_top.ne, ← ENNReal.toReal_add hfin hfinP]
    exact ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨hfin, hfinP⟩)
      ((measure_mono hsub).trans ((measure_union_le _ _).trans (add_le_add_right (measure_biUnion_finset_le _ _) _)))
  rw [hvol z hr, Finset.sum_congr rfl fun p _ => hvol p hR.le, Finset.sum_const, nsmul_eq_mul, Bunky.R_sq] at h2
  have hpi := pi_gt_d2
  have hD : 0 ≤ diam (A : Set ℝ²) := diam_nonneg
  have h3 : π * (3 * r ^ 2) ≤ π * P.card + 3 * (1.82 * diam (A : Set ℝ²) + 2) := by nlinarith
  by_contra hlt
  push Not at hlt
  have h4 := mul_lt_mul_of_pos_left hlt pi_pos
  nlinarith
def Dobry (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (r T : ℝ)
    (e : {z // z ∈ contactDarts C}) : Prop :=
  Konec hsep O e ∧ soucetPasu hsep O e ≤ T ∧ (e ∉ O → r ≤ dist (stred e) c) ∧
    (druhy hsep O e ∉ O → r ≤ dist (stred (druhy hsep O e)) c)
theorem spatne (hv : Vst A V I C h O) (c : ℝ²) (r : ℝ) {T : ℝ} (hT : 0 < T) :
    ((Finset.univ.filter fun e => Konec h.sepC O e ∧ ¬ Dobry h.sepC O c r T e).card : ℝ) ≤
      2 * strany h.sepC O c r + (128 * diam (A : Set ℝ²) + 76) / T := by
  have h3 := h.a3h hv.tri hv.vne
  let S := Finset.univ.filter fun d => Konec h.sepC O d ∧ d ∉ O ∧ dist (stred d) c < r
  let S2 := S.image (druhy h.sepC O)
  let S3 := (Finset.univ.filter (Konec h.sepC O)).filter fun e => T < soucetPasu h.sepC O e
  have hsub : (Finset.univ.filter fun e => Konec h.sepC O e ∧ ¬ Dobry h.sepC O c r T e) ⊆ (S ∪ S2) ∪ S3 := by
    intro e he
    obtain ⟨-, hk, hn⟩ := Finset.mem_filter.mp he
    by_contra hno
    simp only [Finset.mem_union, not_or] at hno
    obtain ⟨⟨n1, n2⟩, n3⟩ := hno
    refine hn ⟨hk, not_lt.mp fun hl => n3 ?_, fun hO => not_lt.mp fun hl => n1 ?_, fun hO => not_lt.mp fun hl => n2 ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk⟩, hl⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hk, hO, hl⟩
    · exact Finset.mem_image.mpr ⟨druhy h.sepC O e, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        druhy_konec hv.tri hv.vne.1 h3 e, hO, hl⟩, (druhy_druhy hv.vne.1 hk).1⟩
  have c1 : (S3.card : ℝ) ≤ (128 * diam (A : Set ℝ²) + 76) / T := by
    rw [le_div_iff₀ hT, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum S3 (soucetPasu h.sepC O) T fun e he => (Finset.mem_filter.mp he).2.le).trans ?_
    exact (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
      fun e _ _ => soucetPasu_nonneg hv e).trans (soucet_pasu hv)
  have c2 : (S2.card : ℝ) ≤ strany h.sepC O c r := by exact_mod_cast Finset.card_image_le
  have c3 := ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
    (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have c4 : ((Finset.univ.filter fun e => Konec h.sepC O e ∧ ¬ Dobry h.sepC O c r T e).card : ℝ) ≤
      strany h.sepC O c r + S2.card + S3.card := by exact_mod_cast c3
  linarith
end Kostra
end
section
open Set Metric EuclideanGeometry MeasureTheory Real
open scoped InnerProductSpace BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
theorem kvadrat {a : ℝ} (ha : 0 < a) (b c : ℝ) : ∃ D₁ : ℝ, ∀ D, D₁ ≤ D → b * D + c < a * D ^ 2 := by
  refine ⟨max 1 ((|b| + |c|) / a + 1), fun D hD => ?_⟩
  obtain ⟨h1, h2⟩ := max_le_iff.mp hD
  have h3 : |b| + |c| < a * D := by rw [← div_lt_iff₀' ha]; linarith
  have h4 := le_abs_self b
  have h5 := le_abs_self c
  have h6 := abs_nonneg c
  nlinarith [mul_lt_mul_of_pos_right h3 (by linarith : 0 < D)]
theorem velke_n (hv : Vst A V I C h O) (hD : 10 ≤ diam (A : Set ℝ²)) : 65 ≤ A.card := by
  have h1 := hustota hv
  have h2 : √3 ≤ 2 := by rw [sqrt_le_left two_pos.le]; norm_num
  have h3 : (65 : ℝ) ≤ A.card := by
    have := pi_gt_three
    have h4 : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
    nlinarith [mul_le_mul_of_nonneg_left h2 h4, mul_self_nonneg (diam (A : Set ℝ²) - 10)]
  exact_mod_cast h3
set_option maxHeartbeats 1000000 in
theorem J1 {β₁ σ κ η₀ T : ℝ} (hβ : 0 < β₁) (hβ1 : β₁ ≤ 1 / 100) (hσ : 0 < σ) (hκ : 0 < κ) (hκσ : κ ≤ σ / 1000)
    (hη₀ : 0 < η₀) (hT : 0 < T) (hTσ : 128 / T ≤ σ / 100) (N : ℕ) :
    ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
    D₁ ≤ D → ∀ c, Blizko V D (β₁ / 2) c → (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D →
    Male h.sepC O A c ((1 / 2 - β₁) * D) κ D → ∀ z, dist z c + σ * D / 2 < (1 / 2 - β₁) * D →
    ∀ X : Finset {z // z ∈ contactDarts C}, X.card ≤ N →
    ∃ t, Kosy h.sepC O t ∧ dist t.1.1 z ≤ σ * D / 2 ∧ odch h.sepC t ≤ η₀ ∧
      Dobry h.sepC O c ((1 / 2 - β₁) * D) T (druhy h.sepC O t) ∧ druhy h.sepC O t ∉ X ∧
      Dobry h.sepC O c ((1 / 2 - β₁) * D) T (druhy h.sepC O (CombMap.phi (mapa C h.sepC) t)) ∧
      druhy h.sepC O (CombMap.phi (mapa C h.sepC) t) ∉ X := by
  obtain ⟨q, hq⟩ : ∃ q : ℝ, q = 76 / T + N := ⟨_, rfl⟩
  have hq0 : 0 ≤ q := by rw [hq]; positivity
  obtain ⟨D₀, hD₀⟩ := kvadrat (a := σ ^ 2 / 2) (by positivity)
    (3 * σ + 1.8 + 128 / η₀ + 0.1 * σ + 2.4 * σ * q) (2 + 76 / η₀ + 6.8 * q)
  refine ⟨max D₀ (max 10 (2 / σ)), ?_⟩
  intro A V I C h O hv D hD c hc hs hM z hz X hX
  obtain ⟨hD0, hD⟩ := max_le_iff.mp hD
  obtain ⟨hD10, hDσ⟩ := max_le_iff.mp hD
  have hDp : 0 < D := by linarith
  have h65 := velke_n hv hD10
  have hr1 : 1 ≤ σ * D / 2 := by rw [div_le_iff₀ hσ] at hDσ; linarith
  set r := σ * D / 2 with hr
  have hAc := A_blizko hv h65 hc
  have hdia : diam ((A : Set ℝ²) ∪ closedBall z (r - 1)) ≤ diam (A : Set ℝ²) := by
    have hzc : ∀ y ∈ closedBall z (r - 1), dist y c ≤ (1 / 2 - β₁) * D := fun y hy => by
      have := dist_triangle y z c; have := mem_closedBall.mp hy; linarith
    refine diam_le_of_forall_dist_le diam_nonneg ?_
    rintro x (hx | hx) y (hy | hy)
    · exact dist_le_diam_of_mem A.finite_toSet.isBounded hx hy
    · have := dist_triangle_right x y c; have := hAc x hx; have := hzc y hy
      change _ ≤ D; nlinarith
    · have := dist_triangle_right x y c; have := hAc y hy; have := hzc x hx
      change _ ≤ D; nlinarith
    · have := dist_triangle_right x y c; have := hzc x hx; have := hzc y hy
      change _ ≤ D; nlinarith
  have hP := hodne_bodu hv z (by linarith : 0 ≤ r - 1) hdia
  rw [sub_add_cancel] at hP
  set P := A.filter fun x => dist x z ≤ r with hPd
  let T0 := Finset.univ.filter fun t : {z // z ∈ contactDarts C} => Kosy h.sepC O t ∧ dist t.1.1 z ≤ r
  let H := A.filter fun x => dist x c < (1 / 2 - β₁) * D ∧ ∃ f ∈ hvezdy h.sepC O, x ∈ telo f
  have hPT : P ⊆ H ∪ T0.image fun t => t.1.1 := by
    intro x hx
    obtain ⟨hxA, hxz⟩ := Finset.mem_filter.mp hx
    have hxc : dist x c < (1 / 2 - β₁) * D := by have := dist_triangle x z c; linarith
    have hxV : x ∉ V := fun hxV => by
      have := (abs_le.mp (hc x hxV)).1
      nlinarith
    rcases bod hv h65 hxA hxV with hf | ⟨t, ht, rfl⟩
    · exact Finset.mem_union_left _ (Finset.mem_filter.mpr ⟨hxA, hxc, hf⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ht, hxz⟩, rfl⟩)
  have hT0 : (P.card : ℝ) ≤ 6 * κ ^ 2 * D ^ 2 + T0.card := by
    have h1 := ((Finset.card_le_card hPT).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left Finset.card_image_le _)
    have h2 : (P.card : ℝ) ≤ H.card + T0.card := by exact_mod_cast h1
    have h3 : (H.card : ℝ) ≤ 6 * κ ^ 2 * D ^ 2 := hM.1
    linarith
  by_contra hno
  let B0 := Finset.univ.filter fun e => Konec h.sepC O e ∧ ¬ Dobry h.sepC O c ((1 / 2 - β₁) * D) T e
  let B := B0 ∪ X
  have hBn : ∀ t, Kosy h.sepC O t → druhy h.sepC O t ∉ B →
      Dobry h.sepC O c ((1 / 2 - β₁) * D) T (druhy h.sepC O t) ∧ druhy h.sepC O t ∉ X := fun t ht hn => by
    simp only [B, B0, Finset.mem_union, not_or, Finset.mem_filter, Finset.mem_univ, true_and, not_and, not_not] at hn
    exact ⟨hn.1 (pas_sipky hv ht).1, hn.2⟩
  let T1 := T0.filter fun t => η₀ < odch h.sepC t
  let T2 := T0.filter fun t => druhy h.sepC O t ∈ B
  let T3 := T0.filter fun t => druhy h.sepC O (CombMap.phi (mapa C h.sepC) t) ∈ B
  have hcov : T0 ⊆ (T1 ∪ T2) ∪ T3 := by
    intro t ht
    obtain ⟨-, hk, hz'⟩ := Finset.mem_filter.mp ht
    by_contra hh
    simp only [Finset.mem_union, not_or, T1, T2, T3, Finset.mem_filter, ht, true_and, not_lt] at hh
    obtain ⟨a, b⟩ := hBn t hk hh.1.2
    obtain ⟨a', b'⟩ := hBn _ (kosy_phi hv hk) hh.2
    exact hno ⟨t, hk, hz', hh.1.1, a, b, a', b'⟩
  have n1 : (T1.card : ℝ) ≤ (128 * D + 76) / η₀ := by
    rw [le_div_iff₀ hη₀, ← nsmul_eq_mul]
    refine (Finset.card_nsmul_le_sum T1 (odch h.sepC) η₀ fun e he => (Finset.mem_filter.mp he).2.le).trans ?_
    refine (Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => ?_)
      fun e he _ => (odch_pos hv (Finset.mem_filter.mp he).2).le).trans (soucet_odch hv)
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp (Finset.mem_filter.mp ht).1).2.1⟩
  have n2 := pocet_pasu hv B z (by linarith : 0 ≤ r) T2 fun t ht => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_filter.mp a).2.1, (Finset.mem_filter.mp a).2.2, b⟩
  have n3 := pocet_pasu_phi hv B z (by linarith : 0 ≤ r) T3 fun t ht => by
    obtain ⟨a, b⟩ := Finset.mem_filter.mp ht
    exact ⟨(Finset.mem_filter.mp a).2.1, (Finset.mem_filter.mp a).2.2, b⟩
  have nB : (B.card : ℝ) ≤ σ / 80 * D + q := by
    have h1 : (B.card : ℝ) ≤ B0.card + X.card := by exact_mod_cast Finset.card_union_le _ _
    have h2 : (B0.card : ℝ) ≤ _ := spatne hv c ((1 / 2 - β₁) * D) hT
    have h3 : (X.card : ℝ) ≤ N := by exact_mod_cast hX
    have h4 : (128 * diam (A : Set ℝ²) + 76) / T = 128 / T * D + 76 / T := by change (128 * D + 76) / T = _; ring
    have h5 := mul_le_mul_of_nonneg_right hTσ hDp.le
    have h6 := mul_le_mul_of_nonneg_right hκσ hDp.le
    rw [h4] at h2
    rw [hq]; nlinarith
  have nT : (T0.card : ℝ) ≤ T1.card + T2.card + T3.card := by
    exact_mod_cast ((Finset.card_le_card hcov).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_right (Finset.card_union_le _ _) _)
  have hfin := hD₀ D hD0
  have hBr : (B.card : ℝ) * (12 / 5 * r + 1) + B.card * (12 / 5 * (r + 1) + 1) ≤
      (σ / 80 * D + q) * (2.4 * σ * D + 4.4) := by
    have : (B.card : ℝ) * (12 / 5 * r + 1) + B.card * (12 / 5 * (r + 1) + 1) = B.card * (2.4 * σ * D + 4.4) := by
      rw [hr]; ring
    rw [this]
    exact mul_le_mul_of_nonneg_right nB (by positivity)
  have hκ2 : κ ^ 2 ≤ (σ / 1000) ^ 2 := pow_le_pow_left₀ hκ.le hκσ 2
  have hκ3 := mul_le_mul_of_nonneg_right hκ2 (sq_nonneg D)
  have e1 : (128 * D + 76) / η₀ = 128 / η₀ * D + 76 / η₀ := by ring
  rw [e1] at n1
  have hr2 : 3 * (r - 1) ^ 2 = 0.75 * σ ^ 2 * D ^ 2 - 3 * σ * D + 3 := by rw [hr]; ring
  change 3 * (r - 1) ^ 2 - 1.8 * D - 2 ≤ _ at hP
  rw [hr2] at hP
  have hσD : 0 ≤ σ ^ 2 * D ^ 2 := by positivity
  have hσD1 : 0 ≤ σ * D := by positivity
  linarith
end Kostra
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace BigOperators
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
def J2 : Prop := ∀ β₁ η κ σ : ℝ, 0 < β₁ → β₁ ≤ 1 / 100 → 0 < η → η ≤ 1 / 10 → 0 < κ → κ ≤ β₁ * η / 10 ^ 6 →
  σ = β₁ / 10 ^ 4 →
  ∃ N : ℕ, ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O → let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → (strany h.sepC O c ((1 / 2 - β₁) * D) : ℝ) < κ * D →
  Male h.sepC O A c ((1 / 2 - β₁) * D) κ D → ∀ z, dist z c ≤ (1 / 2 - 2 * β₁) * D →
  ∃ (Θ : AddCircle (π / 3)) (X : Finset {z // z ∈ contactDarts C}), X.card ≤ N ∧
    ∀ e, Dobry h.sepC O c ((1 / 2 - β₁) * D) (1600 / (σ * η)) e → zasahne h.sepC O e z (σ * D) → e ∉ X →
      dist (smer e) Θ ≤ 4 * (σ * η / 40)
noncomputable def uzel (c : ℝ²) (s : ℝ) (i j : ℤ) : ℝ² := c + !₂[(i : ℝ) * s, (j : ℝ) * s]
theorem dist_uzel (c : ℝ²) (s : ℝ) (i j : ℤ) (y : ℝ²) :
    dist y (uzel c s i j) ^ 2 = (y 0 - c 0 - i * s) ^ 2 + (y 1 - c 1 - j * s) ^ 2 := by
  rw [Pocty.dist_sq]; simp [uzel]; ring
theorem dist_uzel_c (c : ℝ²) (s : ℝ) (i j : ℤ) :
    dist (uzel c s i j) c ^ 2 = ((i : ℝ) ^ 2 + (j : ℝ) ^ 2) * s ^ 2 := by
  rw [dist_comm, dist_uzel]; ring
theorem krok_k_nule {k : ℤ} (hk : k ≠ 0) :
    ∃ k' : ℤ, k'.natAbs + 1 = k.natAbs ∧ ((k : ℝ) - k') ^ 2 = 1 ∧ (k' : ℝ) ^ 2 ≤ (k : ℝ) ^ 2 := by
  rcases lt_or_gt_of_ne hk with h | h
  · refine ⟨k + 1, by omega, by push_cast; ring, ?_⟩
    have : (k : ℝ) ≤ -1 := by exact_mod_cast (by omega : k ≤ -1)
    push_cast; nlinarith
  · refine ⟨k - 1, by omega, by push_cast; ring, ?_⟩
    have : (1 : ℝ) ≤ k := by exact_mod_cast h
    push_cast; nlinarith
theorem k_nule (x : ℝ) : ∃ k : ℤ, |(k : ℝ)| ≤ |x| ∧ |x - k| ≤ 1 := by
  rcases le_total 0 x with h | h
  · refine ⟨⌊x⌋, ?_, ?_⟩
    · rw [abs_of_nonneg h, abs_of_nonneg (by exact_mod_cast Int.floor_nonneg.mpr h)]; exact Int.floor_le x
    · rw [abs_of_nonneg (by linarith [Int.floor_le x])]; linarith [Int.lt_floor_add_one x]
  · refine ⟨⌈x⌉, ?_, ?_⟩
    · have : (⌈x⌉ : ℝ) ≤ 0 := by exact_mod_cast Int.ceil_le.mpr (by simpa using h)
      rw [abs_of_nonpos h, abs_of_nonpos this]; linarith [Int.le_ceil x]
    · rw [abs_of_nonpos (by linarith [Int.le_ceil x])]; linarith [Int.ceil_lt_add_one x]
theorem po_siti {E : Type*} [PseudoMetricSpace E] (g : ℝ² → E) (c : ℝ²) {s r y : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r)
    (hg : ∀ z z', dist z c ≤ r → dist z' c ≤ r → dist z z' ≤ s → dist (g z) (g z') ≤ y) :
    ∀ (n : ℕ) (i j : ℤ), i.natAbs + j.natAbs = n → dist (uzel c s i j) c ≤ r →
      dist (g (uzel c s i j)) (g (uzel c s 0 0)) ≤ n * y := by
  intro n
  induction n with
  | zero =>
    intro i j hij _
    obtain rfl : i = 0 := by omega
    obtain rfl : j = 0 := by omega
    simp
  | succ n ih =>
    intro i j hij hd
    have hd2 := pow_le_pow_left₀ dist_nonneg hd 2
    rw [dist_uzel_c] at hd2
    have hs2 := sq_nonneg s
    obtain ⟨i', j', h1, h2, h3⟩ : ∃ i' j' : ℤ, i'.natAbs + j'.natAbs = n ∧
        ((i : ℝ) - i') ^ 2 + ((j : ℝ) - j') ^ 2 = 1 ∧ (i' : ℝ) ^ 2 + (j' : ℝ) ^ 2 ≤ (i : ℝ) ^ 2 + (j : ℝ) ^ 2 := by
      by_cases hi : i = 0
      · obtain ⟨k, a, b, e⟩ := krok_k_nule (k := j) (by omega)
        exact ⟨i, k, by omega, by rw [b]; ring, by linarith⟩
      · obtain ⟨k, a, b, e⟩ := krok_k_nule hi
        exact ⟨k, j, by omega, by rw [b]; ring, by linarith⟩
    have hd' : dist (uzel c s i' j') c ≤ r := by
      refine le_of_sq_le_sq ?_ hr
      rw [dist_uzel_c]; exact (mul_le_mul_of_nonneg_right h3 hs2).trans hd2
    have hst : dist (uzel c s i j) (uzel c s i' j') ≤ s := by
      refine le_of_sq_le_sq (le_of_eq ?_) hs
      rw [dist_uzel]
      have e0 : (uzel c s i j) 0 = c 0 + i * s := by simp [uzel]
      have e1 : (uzel c s i j) 1 = c 1 + j * s := by simp [uzel]
      rw [e0, e1]; linear_combination s ^ 2 * h2
    have := dist_triangle (g (uzel c s i j)) (g (uzel c s i' j')) (g (uzel c s 0 0))
    have a := hg _ _ hd hd' hst
    have b := ih i' j' h1 hd'
    push_cast; linarith
theorem dist_stred {C : Finset ℝ²} (t : {z // z ∈ contactDarts C}) : dist (stred t) t.1.2 ≤ 1 / 2 := by
  rw [stred, dist_midpoint_right, dist_vek]; norm_num
set_option maxHeartbeats 1000000 in
theorem D4_z_J2 (h2 : J2) : D4 := by
  intro β₁ η κ hβ hβ1 hη hη1 hκ hκ1
  obtain ⟨σ, hσd⟩ : ∃ σ, σ = β₁ / 10 ^ 4 := ⟨_, rfl⟩
  have hσ : 0 < σ := by rw [hσd]; positivity
  have hσ1 : σ ≤ 1 / 10 ^ 6 := by rw [hσd]; linarith
  have hβσ : β₁ = 10 ^ 4 * σ := by rw [hσd]; ring
  have hση : 0 < σ * η := mul_pos hσ hη
  have hκσ : κ ≤ σ * η / 100 := by rw [hβσ] at hκ1; linarith
  obtain ⟨N, δ, hδ, D₂, H2⟩ := h2 β₁ η κ σ hβ hβ1 hη hη1 hκ hκ1 hσd
  have hT : 0 < 1600 / (σ * η) := by positivity
  have hTσ : 128 / (1600 / (σ * η)) = 8 / 100 * (σ * η) := by field_simp; norm_num
  obtain ⟨D₃, H1⟩ := J1 (N := N + N) hβ hβ1 hσ hκ (by nlinarith) (by positivity : 0 < σ * η / 40) hT
    (by rw [hTσ]; nlinarith)
  obtain ⟨M, hM⟩ := exists_nat_ge (1 / σ)
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 76 / (1600 / (σ * η)) + (2 * M + 1) ^ 2 * N := ⟨_, rfl⟩
  refine ⟨min δ (β₁ / 2), lt_min hδ (by linarith), max (max D₂ D₃) (max (4 / σ) (Q / η)), ?_⟩
  intro A V I C h O hv D hD c hc hs hMa
  obtain ⟨hD', hD''⟩ := max_le_iff.mp hD
  obtain ⟨hD2, hD3⟩ := max_le_iff.mp hD'
  obtain ⟨hDσ, hDQ⟩ := max_le_iff.mp hD''
  have hσD : 4 ≤ σ * D := by rwa [div_le_iff₀' hσ] at hDσ
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hDσ
  have H := H2 A V I C h O hv hD2 c (hc.mono hDp.le (min_le_left _ _)) hs hMa
  have H' := H1 A V I C h O hv hD3 c (hc.mono hDp.le (min_le_right _ _)) hs hMa
  have h0 : ∀ z, ∃ (Θ : AddCircle (π / 3)) (X : Finset {z // z ∈ contactDarts C}),
      dist z c ≤ (1 / 2 - 2 * β₁) * D → X.card ≤ N ∧
      ∀ e, Dobry h.sepC O c ((1 / 2 - β₁) * D) (1600 / (σ * η)) e → zasahne h.sepC O e z (σ * D) → e ∉ X →
        dist (smer e) Θ ≤ 4 * (σ * η / 40) := fun z => by
    by_cases hz : dist z c ≤ (1 / 2 - 2 * β₁) * D
    · obtain ⟨Θ, X, a⟩ := H z hz; exact ⟨Θ, X, fun _ => a⟩
    · exact ⟨0, ∅, fun h => absurd h hz⟩
  choose G X hGX using h0
  have hr0 : 0 ≤ (1 / 2 - 2 * β₁) * D := mul_nonneg (by linarith) hDp.le
  have hsp : 0 ≤ σ * D / 2 := by linarith
  have hstep : ∀ z z', dist z c ≤ (1 / 2 - 2 * β₁) * D → dist z' c ≤ (1 / 2 - 2 * β₁) * D →
      dist z z' ≤ σ * D / 2 → dist (G z) (G z') ≤ 8 * (σ * η / 40) := by
    intro z z' hz hz' hzz
    obtain ⟨n1, g1⟩ := hGX z hz
    obtain ⟨n2, g2⟩ := hGX z' hz'
    have hw : dist (midpoint ℝ z z') c ≤ (1 / 2 - 2 * β₁) * D :=
      (convex_closedBall c _).midpoint_mem (mem_closedBall.mpr hz) (mem_closedBall.mpr hz')
    obtain ⟨t, tk, tz, -, td, tX, -, -⟩ := H' (midpoint ℝ z z') (by rw [hβσ] at hw ⊢; nlinarith) (X z ∪ X z')
      ((Finset.card_union_le _ _).trans (Nat.add_le_add n1 n2))
    obtain ⟨-, k1, k2⟩ := pas_sipky hv tk
    have hzas : ∀ y, dist (midpoint ℝ z z') y ≤ σ * D / 4 → zasahne h.sepC O (druhy h.sepC O t) y (σ * D) := by
      intro y hy
      refine ⟨_, k1.le, ?_⟩
      rw [k2]
      have a1 := dist_stred (CombMap.alpha (mapa C h.sepC) t)
      have a2 : (CombMap.alpha (mapa C h.sepC) t).1.2 = t.1.1 := rfl
      rw [a2] at a1
      have a3 := dist_triangle4 (stred (CombMap.alpha (mapa C h.sepC) t)) t.1.1 (midpoint ℝ z z') y
      linarith
    have m1 : dist (midpoint ℝ z z') z ≤ σ * D / 4 := by
      rw [dist_midpoint_left, norm_ofNat]; linarith
    have m2 : dist (midpoint ℝ z z') z' ≤ σ * D / 4 := by
      rw [dist_midpoint_right, norm_ofNat]; linarith
    rw [Finset.mem_union, not_or] at tX
    have q1 := g1 _ td (hzas z m1) tX.1
    have q2 := g2 _ td (hzas z' m2) tX.2
    have := dist_triangle_left (G z) (G z') (smer (druhy h.sepC O t))
    linarith
  have hsit := po_siti G c hsp hr0 hstep
  obtain ⟨Θ, hΘ⟩ := QuotientAddGroup.mk_surjective (G (uzel c (σ * D / 2) 0 0))
  refine ⟨Θ, ?_⟩
  let W := (Finset.Icc (-(M : ℤ)) M ×ˢ Finset.Icc (-(M : ℤ)) M).biUnion fun p =>
    if dist (uzel c (σ * D / 2) p.1 p.2) c ≤ (1 / 2 - 2 * β₁) * D then X (uzel c (σ * D / 2) p.1 p.2) else ∅
  let B0 := Finset.univ.filter fun e => Konec h.sepC O e ∧
    ¬ Dobry h.sepC O c ((1 / 2 - β₁) * D) (1600 / (σ * η)) e
  have hsub : (Finset.univ.filter fun d => Konec h.sepC O d ∧ zasahne h.sepC O d c ((1 / 2 - 2 * β₁) * D) ∧
      ∀ k : ℤ, ⟪nor d, VahaW.dir (Θ + k * (π / 3))⟫_ℝ < cos η) ⊆ B0 ∪ W := by
    intro e he
    obtain ⟨-, ek, ⟨i₀, hi₀, hi₁⟩, eo⟩ := Finset.mem_filter.mp he
    by_contra hno
    rw [Finset.mem_union, not_or] at hno
    have eD : Dobry h.sepC O c ((1 / 2 - β₁) * D) (1600 / (σ * η)) e := by
      by_contra hh; exact hno.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, ek, hh⟩)
    set y := stred ((tau h.sepC)^[i₀] e) with hy
    have hs0 : 0 < σ * D / 2 := by linarith
    have hyc := pow_le_pow_left₀ dist_nonneg hi₁.le 2
    rw [Pocty.dist_sq] at hyc
    obtain ⟨i, i1, i2⟩ := k_nule ((y 0 - c 0) / (σ * D / 2))
    obtain ⟨j, j1, j2⟩ := k_nule ((y 1 - c 1) / (σ * D / 2))
    have par : ∀ (x : ℝ) (k : ℤ), |(k : ℝ)| ≤ |x / (σ * D / 2)| → |x / (σ * D / 2) - k| ≤ 1 →
        ((k : ℝ) * (σ * D / 2)) ^ 2 ≤ x ^ 2 ∧ (x - k * (σ * D / 2)) ^ 2 ≤ (σ * D / 2) ^ 2 := by
      intro x k a b
      constructor
      · rw [sq_le_sq, abs_mul, abs_of_pos hs0]
        rwa [abs_div, abs_of_pos hs0, le_div_iff₀ hs0] at a
      · rw [sq_le_sq, abs_of_pos hs0]
        have : x - k * (σ * D / 2) = (x / (σ * D / 2) - k) * (σ * D / 2) := by field_simp
        rw [this, abs_mul, abs_of_pos hs0]
        exact mul_le_of_le_one_left hs0.le b
    obtain ⟨p1, p2⟩ := par _ i i1 i2
    obtain ⟨p3, p4⟩ := par _ j j1 j2
    have hreg : dist (uzel c (σ * D / 2) i j) c ≤ (1 / 2 - 2 * β₁) * D := by
      refine le_of_sq_le_sq ?_ hr0
      rw [dist_uzel_c]; linarith
    have hzas : zasahne h.sepC O e (uzel c (σ * D / 2) i j) (σ * D) := by
      refine ⟨i₀, hi₀, lt_of_pow_lt_pow_left₀ 2 (by linarith) ?_⟩
      rw [← hy, dist_uzel]
      nlinarith [mul_pos hs0 hs0]
    have mez : ∀ (x : ℝ) (k : ℤ), ((k : ℝ) * (σ * D / 2)) ^ 2 ≤ x ^ 2 → x ^ 2 ≤ ((1 / 2 - 2 * β₁) * D) ^ 2 →
        |(k : ℝ)| ≤ 1 / σ := by
      intro x k a b
      have := abs_le_of_sq_le_sq' (a.trans b) hr0
      have e1 : |(k : ℝ)| * (σ * D / 2) ≤ (1 / 2 - 2 * β₁) * D := by
        rw [← abs_of_pos hs0, ← abs_mul]; exact abs_le.mpr this
      rw [le_div_iff₀ hσ]
      by_contra hh
      push Not at hh
      nlinarith
    have b1 := mez _ i p1 (by nlinarith [sq_nonneg (y 1 - c 1)])
    have b2 := mez _ j p3 (by nlinarith [sq_nonneg (y 0 - c 0)])
    have rozsah : ∀ k : ℤ, |(k : ℝ)| ≤ 1 / σ → k ∈ Finset.Icc (-(M : ℤ)) M := fun k hk => by
      obtain ⟨a, b⟩ := abs_le.mp (hk.trans hM)
      exact Finset.mem_Icc.mpr ⟨by exact_mod_cast a, by exact_mod_cast b⟩
    have eX : e ∉ X (uzel c (σ * D / 2) i j) := fun hh => hno.2 (Finset.mem_biUnion.mpr
      ⟨(i, j), Finset.mem_product.mpr ⟨rozsah i b1, rozsah j b2⟩, by simp only [if_pos hreg]; exact hh⟩)
    have f1 := (hGX _ hreg).2 e eD hzas eX
    have f2 := hsit _ i j rfl hreg
    have f3 : (((i.natAbs + j.natAbs : ℕ) : ℝ)) * (8 * (σ * η / 40)) ≤ 2 / 5 * η := by
      have e1 : (((i.natAbs + j.natAbs : ℕ) : ℝ)) = |(i : ℝ)| + |(j : ℝ)| := by
        push_cast [Nat.cast_natAbs]; ring
      rw [e1]
      calc (|(i : ℝ)| + |(j : ℝ)|) * (8 * (σ * η / 40)) ≤ (1 / σ + 1 / σ) * (8 * (σ * η / 40)) :=
            mul_le_mul_of_nonneg_right (add_le_add b1 b2) (by positivity)
        _ = 2 / 5 * η := by field_simp; norm_num
    have f4 : dist (smer e) (Θ : AddCircle (π / 3)) ≤ η := by
      have := dist_triangle (smer e) (G (uzel c (σ * D / 2) i j)) (G (uzel c (σ * D / 2) 0 0))
      rw [show ((Θ : ℝ) : AddCircle (π / 3)) = G (uzel c (σ * D / 2) 0 0) from hΘ]
      nlinarith
    obtain ⟨k, hk⟩ := smer_orientace (by linarith [pi_gt_three]) f4
    exact absurd (eo k) (not_lt.mpr hk)
  have hW : W.card ≤ (2 * M + 1) ^ 2 * N := by
    refine (Finset.card_biUnion_le_card_mul _ _ N fun p _ => ?_).trans (le_of_eq ?_)
    · by_cases hp : dist (uzel c (σ * D / 2) p.1 p.2) c ≤ (1 / 2 - 2 * β₁) * D
      · rw [if_pos hp]; exact (hGX _ hp).1
      · rw [if_neg hp]; simp
    · rw [Finset.card_product, Int.card_Icc, show ((M : ℤ) + 1 - -(M : ℤ)).toNat = 2 * M + 1 by omega]; ring
  have hB0 : (B0.card : ℝ) ≤ _ := spatne hv c ((1 / 2 - β₁) * D) hT
  have hWr : (W.card : ℝ) ≤ (2 * M + 1) ^ 2 * N := by exact_mod_cast hW
  have hU : (((Finset.univ.filter fun d => Konec h.sepC O d ∧ zasahne h.sepC O d c ((1 / 2 - 2 * β₁) * D) ∧
      ∀ k : ℤ, ⟪nor d, VahaW.dir (Θ + k * (π / 3))⟫_ℝ < cos η).card : ℕ) : ℝ) ≤ B0.card + W.card := by
    exact_mod_cast (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
  refine hU.trans ?_
  have e1 : (128 * diam (A : Set ℝ²) + 76) / (1600 / (σ * η)) =
      128 / (1600 / (σ * η)) * D + 76 / (1600 / (σ * η)) := by change (128 * D + 76) / _ = _; ring
  rw [e1, hTσ] at hB0
  have hQD : Q ≤ η * D := by rwa [div_le_iff₀' hη] at hDQ
  have hηD : 0 < η * D := mul_pos hη hDp
  have k0 : σ * η * D ≤ 1 / 10 ^ 6 * (η * D) := by
    rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hσ1 hηD.le
  have k1 := mul_le_mul_of_nonneg_right hκσ hDp.le
  have k2 : 8 / 100 * (σ * η) * D = 8 / 100 * (σ * η * D) := by ring
  rw [k2] at hB0
  linarith
end Kostra
end
section
open EuclideanGeometry Set
open scoped InnerProductSpace
namespace Osy
noncomputable def osa (p : ℕ → ℝ²) (e : ℝ²) (i : ℕ) (t : ℝ) : ℝ² :=
  p i + (1 / 2 : ℝ) • e + t • (p (i + 1) - p i)
def Osa (p : ℕ → ℝ²) (e : ℝ²) (k : ℕ) : Set ℝ² := {z | ∃ i < k, ∃ t ∈ Icc (0 : ℝ) 1, z = osa p e i t}
def dt (u v : ℝ²) : ℝ := u 0 * v 1 - u 1 * v 0
theorem nsq (v : ℝ²) : ‖v‖ ^ 2 = v 0 ^ 2 + v 1 ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, Pasy.ic]; ring
def Strana (a e s x f : ℝ²) : Prop :=
  (f = e ∧ (x = a ∨ x = a + s)) ∨ (f = -e ∧ (x = a + e ∨ x = a + e + s)) ∨
    (f = s ∧ (x = a ∨ x = a + e)) ∨ (f = -s ∧ (x = a + s ∨ x = a + e + s))
theorem vahy {α β w D1 D2 D3 D4 : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1)
    (hh : α = 1 / 2 ∨ w = 1 / 2) (h1 : w ^ 2 ≤ D1 ∨ (1 - w) ^ 2 ≤ D1)
    (h2 : 1 - w + w ^ 2 ≤ D2) (h3 : 1 - w + w ^ 2 ≤ D3) (h4 : 1 - w + w ^ 2 ≤ D4)
    (h : (1 - α) * (1 - β) * D1 + α * (1 - β) * D2 + (1 - α) * β * D3 + α * β * D4 =
      α * (1 - α) + β * (1 - β)) : False := by
  obtain ⟨a0, a1⟩ := ha
  obtain ⟨b0, b1⟩ := hb
  have k2 := mul_le_mul_of_nonneg_left h2 (mul_nonneg a0 (sub_nonneg.mpr b1))
  have k3 := mul_le_mul_of_nonneg_left h3 (mul_nonneg (sub_nonneg.mpr a1) b0)
  have k4 := mul_le_mul_of_nonneg_left h4 (mul_nonneg a0 b0)
  have k0 := mul_nonneg (sub_nonneg.mpr a1) (sub_nonneg.mpr b1)
  rcases hh with rfl | rfl
  · rcases h1 with h1 | h1 <;> have k1 := mul_le_mul_of_nonneg_left h1 k0
    · nlinarith [sq_nonneg (w + (1 - β) / 4 - 1 / 2), sq_nonneg ((1 - β) / 2 - 1 / 3)]
    · nlinarith [sq_nonneg (1 - w + (1 - β) / 4 - 1 / 2), sq_nonneg ((1 - β) / 2 - 1 / 3)]
  · have k1 : (1 - α) * (1 - β) * (1 / 4) ≤ (1 - α) * (1 - β) * D1 :=
      mul_le_mul_of_nonneg_left (by rcases h1 with h | h <;> linarith) k0
    nlinarith [sq_nonneg (α - β), sq_nonneg (α + β - 2 / 3)]
theorem dt_ne {e s : ℝ²} (he : ‖e‖ = 1) (hs : ‖s‖ = 1) (h : |⟪s, e⟫_ℝ| < 1 / 2) : dt e s ≠ 0 := by
  intro h0
  rw [Pasy.nc] at he hs
  have h1 := sq_lt_sq' (by linarith [(abs_lt.mp h).1]) (abs_lt.mp h).2
  rw [Pasy.ic] at h1
  unfold dt at h0
  nlinarith
theorem nezavisle {e s : ℝ²} (hd : dt e s ≠ 0) {α β : ℝ} (h : α • e + β • s = 0) :
    α = 0 ∧ β = 0 := by
  have h0 := congrArg (fun v : ℝ² => v 0) h
  have h1 := congrArg (fun v : ℝ² => v 1) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, PiLp.zero_apply] at h0 h1
  constructor <;> refine (mul_eq_zero.mp ?_).resolve_right hd <;> unfold dt
  · linear_combination s 1 * h0 - s 0 * h1
  · linear_combination e 0 * h1 - e 1 * h0
theorem dt_souradnice {e s : ℝ²} (hd : dt e s ≠ 0) (v : ℝ²) :
    v = (dt v s / dt e s) • e + (dt e v / dt e s) • s := by
  ext i
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  field_simp
  fin_cases i <;> simp [dt] <;> ring
theorem tyc {A : Set ℝ²} (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) {a e s x f : ℝ²}
    (he : ‖e‖ = 1) (hs : ‖s‖ = 1) (hf : ‖f‖ = 1) (hu : |⟪s, e⟫_ℝ| < 1 / 2)
    (c1 : a ∈ A) (c2 : a + e ∈ A) (c3 : a + s ∈ A) (c4 : a + e + s ∈ A) (hx : x ∈ A)
    (hy : x + f ∈ A) {α β w : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hh : α = 1 / 2 ∨ w = 1 / 2)
    (h : a + α • e + β • s = x + w • f) : Strana a e s x f := by
  have hd := dt_ne he hs hu
  have hf' := (Pasy.nc _).mp hf
  let D : ℝ² → ℝ := fun c => ‖c - (x + w • f)‖ ^ 2
  have blizko : ∀ c ∈ A, (c = x ∨ c = x + f) ∨ 1 - w + w ^ 2 ≤ D c := by
    intro c hc
    by_cases h1 : c = x
    · exact .inl (.inl h1)
    by_cases h2 : c = x + f
    · exact .inl (.inr h2)
    right
    have d1 := one_le_pow₀ (n := 2) (dist_eq_norm c x ▸ sep c hc x hx h1)
    have d2 := one_le_pow₀ (n := 2) (dist_eq_norm c (x + f) ▸ sep c hc _ hy h2)
    have k1 := mul_le_mul_of_nonneg_left d1 (sub_nonneg.mpr hw.2)
    have k2 := mul_le_mul_of_nonneg_left d2 hw.1
    have : D c = (1 - w) * ‖c - x‖ ^ 2 + w * ‖c - (x + f)‖ ^ 2 - w * (1 - w) := by
      simp only [D, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (w ^ 2 - w) * hf'
    linarith
  have dole : ∀ c ∈ A, w ^ 2 ≤ D c ∨ (1 - w) ^ 2 ≤ D c := by
    intro c hc
    rcases blizko c hc with (rfl | rfl) | h
    · left; refine le_of_eq ?_
      simp only [D, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-w ^ 2) * hf'
    · right; refine le_of_eq ?_
      simp only [D, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
      linear_combination (-(1 - w) ^ 2) * hf'
    · left; linarith [hw.2]
  have soucet : (1 - α) * (1 - β) * D a + α * (1 - β) * D (a + e) + (1 - α) * β * D (a + s) +
      α * β * D (a + e + s) = α * (1 - α) + β * (1 - β) := by
    have e1 := (Pasy.nc _).mp he
    have e2 := (Pasy.nc _).mp hs
    simp only [D, ← h, nsq, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    linear_combination α * (1 - α) * e1 + β * (1 - β) * e2
  have ha' : 1 - α ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ha.2], by linarith [ha.1]⟩
  have hb' : 1 - β ∈ Icc (0 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hh' : 1 - α = 1 / 2 ∨ w = 1 / 2 := hh.imp_left fun h => by linarith
  have ne : ∀ {α β : ℝ}, α • e + β • s = 0 → α = 0 ∧ β = 0 := fun h => nezavisle hd h
  have uh := abs_lt.mp hu
  have n1 : ‖e + s‖ ^ 2 ≠ 1 := by
    rw [norm_add_sq_real, he, hs, real_inner_comm]; intro h; linarith
  have n2 : ‖e - s‖ ^ 2 ≠ 1 := by
    rw [norm_sub_sq_real, he, hs, real_inner_comm]; intro h; linarith
  have dva : ∀ c d : ℝ², c ≠ d → (c = x ∨ c = x + f) → (d = x ∨ d = x + f) →
      (x = c ∧ f = d - c) ∨ (x = d ∧ f = c - d) := by
    rintro c d hne (rfl | rfl) (rfl | rfl)
    · exact (hne rfl).elim
    · exact .inl ⟨rfl, by abel⟩
    · exact .inr ⟨rfl, by abel⟩
    · exact (hne rfl).elim
  have f2 : ‖f‖ ^ 2 = 1 := by rw [hf, one_pow]
  have q12 : a ≠ a + e := fun h => by
    have := (ne (α := 1) (β := 0) (by linear_combination (norm := module) -h)).1; norm_num at this
  have q13 : a ≠ a + s := fun h => by
    have := (ne (α := 0) (β := 1) (by linear_combination (norm := module) -h)).2; norm_num at this
  have q14 : a ≠ a + e + s := fun h => by
    have := (ne (α := 1) (β := 1) (by linear_combination (norm := module) -h)).1; norm_num at this
  have q23 : a + e ≠ a + s := fun h => by
    have := (ne (α := 1) (β := -1) (by linear_combination (norm := module) h)).1; norm_num at this
  have q24 : a + e ≠ a + e + s := fun h => by
    have := (ne (α := 0) (β := 1) (by linear_combination (norm := module) -h)).2; norm_num at this
  have q34 : a + s ≠ a + e + s := fun h => by
    have := (ne (α := 1) (β := 0) (by linear_combination (norm := module) -h)).1; norm_num at this
  have s12 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q12 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inl ⟨by rw [r]; abel, .inl rfl⟩
    · exact .inr (.inl ⟨by rw [r]; abel, .inl rfl⟩)
  have s13 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q13 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inr (.inr (.inl ⟨by rw [r]; abel, .inl rfl⟩))
    · exact .inr (.inr (.inr ⟨by rw [r]; abel, .inl rfl⟩))
  have s24 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q24 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inr (.inr (.inl ⟨by rw [r]; abel, .inr rfl⟩))
    · exact .inr (.inr (.inr ⟨by rw [r]; abel, .inr rfl⟩))
  have s34 : _ → _ → Strana a e s x f := fun u v => by
    rcases dva _ _ q34 u v with ⟨rfl, r⟩ | ⟨rfl, r⟩
    · exact .inl ⟨by rw [r]; abel, .inr rfl⟩
    · exact .inr (.inl ⟨by rw [r]; abel, .inr rfl⟩)
  have s14 : (a = x ∨ a = x + f) → (a + e + s = x ∨ a + e + s = x + f) → Strana a e s x f :=
    fun u v => by
      exfalso
      rcases dva _ _ q14 u v with ⟨_, r⟩ | ⟨_, r⟩
      · exact n1 (by rw [← f2, r]; congr 2; abel)
      · exact n1 (by rw [← f2, r, ← norm_neg]; congr 2; abel)
  have s23 : (a + e = x ∨ a + e = x + f) → (a + s = x ∨ a + s = x + f) → Strana a e s x f :=
    fun u v => by
      exfalso
      rcases dva _ _ q23 u v with ⟨_, r⟩ | ⟨_, r⟩
      · exact n2 (by rw [← f2, r, ← norm_neg]; congr 2; abel)
      · exact n2 (by rw [← f2, r]; congr 2; abel)
  rcases blizko _ c1 with b1 | b1 <;> rcases blizko _ c2 with b2 | b2
  · exact s12 b1 b2
  · rcases blizko _ c3 with b3 | b3
    · exact s13 b1 b3
    rcases blizko _ c4 with b4 | b4
    · exact s14 b1 b4
    exact (vahy ha hb hh (dole _ c1) b2 b3 b4 soucet).elim
  · rcases blizko _ c3 with b3 | b3
    · exact s23 b2 b3
    rcases blizko _ c4 with b4 | b4
    · exact s24 b2 b4
    exact (vahy ha' hb hh' (dole _ c2) b1 b4 b3 (by linarith)).elim
  · rcases blizko _ c3 with b3 | b3 <;> rcases blizko _ c4 with b4 | b4
    · exact s34 b3 b4
    · exact (vahy ha hb' hh (dole _ c3) b4 b1 b2 (by linarith)).elim
    · exact (vahy ha' hb' hh' (dole _ c4) b3 b2 b1 (by linarith)).elim
    · exact (vahy ha hb hh (dole _ c1) b2 b3 b4 soucet).elim
variable {A : Set ℝ²} {p p' : ℕ → ℝ²} {e n e' n' : ℝ²} {k k' : ℕ}
def VA (A : Set ℝ²) (p : ℕ → ℝ²) (e : ℝ²) (k : ℕ) : Prop := ∀ i ≤ k, p i ∈ A ∧ p i + e ∈ A
theorem tyc_pas (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) {i : ℕ} (hi : i < k) {x f : ℝ²} (hf : ‖f‖ = 1) (hx : x ∈ A)
    (hy : x + f ∈ A) {α β w : ℝ} (ha : α ∈ Icc (0 : ℝ) 1) (hb : β ∈ Icc (0 : ℝ) 1)
    (hw : w ∈ Icc (0 : ℝ) 1) (hh : α = 1 / 2 ∨ w = 1 / 2)
    (e1 : p i + α • e + β • (p (i + 1) - p i) = x + w • f) :
    Strana (p i) e (p (i + 1) - p i) x f :=
  tyc sep h.e1 (h.krok i hi) hf (h.uhel i hi) (hA i hi.le).1 (hA i hi.le).2
    (by rw [add_sub_cancel]; exact (hA (i + 1) hi).1)
    (by rw [show p i + e + (p (i + 1) - p i) = p (i + 1) + e by abel]; exact (hA (i + 1) hi).2)
    hx hy ha hb hw hh e1
theorem B7a (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) {i : ℕ} (hi : i < k) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {x f : ℝ²}
    (hf : ‖f‖ = 1) (hx : x ∈ A) (hy : x + f ∈ A) {w : ℝ} (hw : w ∈ Icc (0 : ℝ) 1)
    (hz : osa p e i t = x + w • f) :
    w = 1 / 2 ∧ ∃ j, (t = 0 ∧ j = i ∨ t = 1 ∧ j = i + 1) ∧
      (f = e ∧ x = p j ∨ f = -e ∧ x = p j + e) := by
  have hd := dt_ne h.e1 (h.krok i hi) (h.uhel i hi)
  have S := tyc_pas sep h hA hi hf hx hy (by norm_num : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1) ht hw
    (.inl rfl) hz
  unfold osa at hz
  set s := p (i + 1) - p i with hs
  have ps : p (i + 1) = p i + s := by rw [hs]; abel
  rcases S with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl | rfl⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := 1 / 2 - w) (β := t) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i, .inl ⟨v, rfl⟩, .inl ⟨rfl, rfl⟩⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := 1 / 2 - w) (β := t - 1) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i + 1, .inr ⟨by linarith, rfl⟩, .inl ⟨rfl, ps.symm⟩⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := w - 1 / 2) (β := t) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i, .inl ⟨v, rfl⟩, .inr ⟨rfl, rfl⟩⟩
  · obtain ⟨u, v⟩ := nezavisle hd (α := w - 1 / 2) (β := t - 1) (by
      linear_combination (norm := module) hz)
    exact ⟨by linarith, i + 1, .inr ⟨by linarith, rfl⟩, .inr ⟨rfl, by rw [ps]; abel⟩⟩
  · have := (nezavisle hd (α := 1 / 2) (β := t - w) (by linear_combination (norm := module) hz)).1
    norm_num at this
  · have := (nezavisle hd (α := -1 / 2) (β := t - w) (by linear_combination (norm := module) hz)).1
    norm_num at this
  · have := (nezavisle hd (α := 1 / 2) (β := t - 1 + w) (by
      linear_combination (norm := module) hz)).1
    norm_num at this
  · have := (nezavisle hd (α := -1 / 2) (β := t - 1 + w) (by
      linear_combination (norm := module) hz)).1
    norm_num at this
def Pricka (p : ℕ → ℝ²) (e : ℝ²) (k : ℕ) (p' : ℕ → ℝ²) (e' : ℝ²) (k' : ℕ) : Prop :=
  ∃ j ≤ k, ∃ j' ≤ k', e' = e ∧ p' j' = p j ∨ e' = -e ∧ p' j' = p j + e
theorem zustane (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) (h' : Pasy.JePas p' e' n' k') (hA' : VA A p' e' k') {i i' : ℕ} (hi : i < k)
    (hi' : i' < k') {t t' : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) (ht' : t' ∈ Ioo (0 : ℝ) 1)
    (hz : osa p e i t = osa p' e' i' t') {q : ℝ} (hq : q = 0 ∨ q = 1) :
    ∃ α ∈ Icc (0 : ℝ) 1, ∃ β ∈ Icc (0 : ℝ) 1,
      p i + α • e + β • (p (i + 1) - p i) = osa p' e' i' q := by
  have hd := dt_ne h.e1 (h.krok i hi) (h.uhel i hi)
  have ns := h.krok i hi
  set s := p (i + 1) - p i with hs
  have ps : p (i + 1) = p i + s := by rw [hs]; abel
  let al : ℝ → ℝ := fun τ => dt (osa p' e' i' τ - p i) s / dt e s
  let be : ℝ → ℝ := fun τ => dt e (osa p' e' i' τ - p i) / dt e s
  have bod : ∀ τ, p i + al τ • e + be τ • s = osa p' e' i' τ := fun τ => by
    have := dt_souradnice hd (osa p' e' i' τ - p i)
    rw [add_assoc, ← this]; abel
  let g : ℝ → ℝ := fun τ => min (min (al τ) (1 - al τ)) (min (be τ) (1 - be τ))
  have hc : Continuous g := by
    simp only [g, al, be, dt, osa, PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply]
    fun_prop
  have start : 0 < g t' := by
    have e1 := (bod t').trans hz.symm
    unfold osa at e1
    obtain ⟨u, v⟩ := nezavisle hd (α := al t' - 1 / 2) (β := be t' - t) (by
      linear_combination (norm := module) e1)
    have u' : al t' = 1 / 2 := by linarith
    have v' : be t' = t := by linarith
    simp only [g, u', v']
    refine lt_min (lt_min ?_ ?_) (lt_min ht.1 ?_) <;> linarith [ht.2]
  have meze : ∀ τ, 0 ≤ g τ → al τ ∈ Icc (0 : ℝ) 1 ∧ be τ ∈ Icc (0 : ℝ) 1 := fun τ hτ => by
    obtain ⟨u, v⟩ := le_min_iff.mp hτ
    obtain ⟨u1, u2⟩ := le_min_iff.mp u
    obtain ⟨v1, v2⟩ := le_min_iff.mp v
    exact ⟨⟨u1, by linarith⟩, v1, by linarith⟩
  by_cases hg : 0 ≤ g q
  · exact ⟨_, (meze q hg).1, _, (meze q hg).2, bod q⟩
  exfalso
  push Not at hg
  obtain ⟨τ, hτ, h0⟩ := intermediate_value_uIcc (a := t') (b := q) hc.continuousOn
    (show (0 : ℝ) ∈ uIcc (g t') (g q) from mem_uIcc.mpr (.inr ⟨hg.le, start.le⟩))
  have hqI : q ∈ Icc (0 : ℝ) 1 := by rcases hq with rfl | rfl <;> simp
  have hτI : τ ∈ Icc (0 : ℝ) 1 := uIcc_subset_Icc ⟨ht'.1.le, ht'.2.le⟩ hqI hτ
  have hτq : τ ≠ q := fun h => by rw [h] at h0; linarith
  have hτ' : τ ∈ Ioo (0 : ℝ) 1 := by
    rcases hq with rfl | rfl
    · rw [uIcc_of_ge ht'.1.le] at hτ
      exact ⟨lt_of_le_of_ne hτ.1 (Ne.symm hτq), hτ.2.trans_lt ht'.2⟩
    · rw [uIcc_of_le ht'.2.le] at hτ
      exact ⟨ht'.1.trans_le hτ.1, lt_of_le_of_ne hτ.2 hτq⟩
  obtain ⟨Ia, Ib⟩ := meze τ h0.ge
  have spor : ∀ x f : ℝ², ‖f‖ = 1 → x ∈ A → x + f ∈ A → ∀ w ∈ Icc (0 : ℝ) 1,
      osa p' e' i' τ ≠ x + w • f := fun x f hf hx hy w hw e1 => by
    obtain ⟨_, _, ⟨r, _⟩ | ⟨r, _⟩, _⟩ := B7a sep h' hA' hi' hτI hf hx hy hw e1
    · exact hτ'.1.ne' r
    · exact hτ'.2.ne r
  have a1 := hA i hi.le
  have a2 := hA (i + 1) hi
  rw [ps] at a2
  have b := bod τ
  rcases min_choice (min (al τ) (1 - al τ)) (min (be τ) (1 - be τ)) with r | r <;>
    simp only [g] at h0 <;> rw [r] at h0
  · rcases min_choice (al τ) (1 - al τ) with r | r <;> rw [r] at h0
    · exact spor (p i) s ns a1.1 a2.1 _ Ib (by rw [← b, h0]; module)
    · have h0 : al τ = 1 := by linarith
      exact spor (p i + e) s ns a1.2 (by rw [show p i + e + s = p i + s + e by abel]; exact a2.2)
        _ Ib (by rw [← b, h0]; module)
  · rcases min_choice (be τ) (1 - be τ) with r | r <;> rw [r] at h0
    · exact spor (p i) e h.e1 a1.1 a1.2 _ Ia (by rw [← b, h0]; module)
    · have h0 : be τ = 1 := by linarith
      exact spor (p i + s) e h.e1 a2.1 a2.2 _ Ia (by rw [← b, h0]; module)
theorem B7b (sep : ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q) (h : Pasy.JePas p e n k)
    (hA : VA A p e k) (h' : Pasy.JePas p' e' n' k') (hA' : VA A p' e' k') {z : ℝ²}
    (hz : z ∈ Osa p e k) (hz' : z ∈ Osa p' e' k') :
    (∃ i < k, ∃ i' < k', Pasy.Spolecny p e p' e' i i') ∨ Pricka p e k p' e' k' := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hz
  obtain ⟨i', hi', t', ht', hz⟩ := hz'
  have half : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by norm_num
  have konec' : ∀ j' ≤ k', osa p e i t = p' j' + (1 / 2 : ℝ) • e' → Pricka p e k p' e' k' := by
    intro j' hj' e1
    obtain ⟨_, j, hj, hh⟩ := B7a sep h hA hi ht h'.e1 (hA' j' hj').1 (hA' j' hj').2 half e1
    exact ⟨j, by omega, j', hj', hh⟩
  have konec : ∀ j ≤ k, osa p' e' i' t' = p j + (1 / 2 : ℝ) • e → Pricka p e k p' e' k' := by
    intro j hj e1
    obtain ⟨_, j', hj', hh⟩ := B7a sep h' hA' hi' ht' h.e1 (hA j hj).1 (hA j hj).2 half e1
    refine ⟨j, hj, j', by omega, hh.imp (fun ⟨a, b⟩ => ⟨a.symm, b.symm⟩) fun ⟨a, b⟩ => ⟨?_, ?_⟩⟩
    · rw [a, neg_neg]
    · rw [b, a]; abel
  have osa0 : ∀ (p : ℕ → ℝ²) e i, osa p e i 0 = p i + (1 / 2 : ℝ) • e := fun p e i => by
    unfold osa; module
  have osa1 : ∀ (p : ℕ → ℝ²) e i, osa p e i 1 = p (i + 1) + (1 / 2 : ℝ) • e := fun p e i => by
    unfold osa; module
  rcases ht'.1.eq_or_lt with r | l0'
  · exact .inr (konec' i' hi'.le (by rw [hz, ← r, osa0]))
  rcases ht'.2.eq_or_lt with r | l1'
  · exact .inr (konec' (i' + 1) hi' (by rw [hz, r, osa1]))
  rcases ht.1.eq_or_lt with r | l0
  · exact .inr (konec i hi.le (by rw [← hz, ← r, osa0]))
  rcases ht.2.eq_or_lt with r | l1
  · exact .inr (konec (i + 1) hi (by rw [← hz, r, osa1]))
  obtain ⟨α, ha, β, hb, e0⟩ := zustane sep h hA h' hA' hi hi' ⟨l0, l1⟩ ⟨l0', l1'⟩ hz (.inl rfl)
  obtain ⟨α', ha', β', hb', e1⟩ := zustane sep h hA h' hA' hi hi' ⟨l0, l1⟩ ⟨l0', l1'⟩ hz (.inr rfl)
  rw [osa0] at e0
  rw [osa1] at e1
  have T0 := tyc_pas sep h hA hi h'.e1 (hA' i' hi'.le).1 (hA' i' hi'.le).2 ha hb half (.inr rfl) e0
  have T1 := tyc_pas sep h hA hi h'.e1 (hA' (i' + 1) hi').1 (hA' (i' + 1) hi').2 ha' hb' half
    (.inr rfl) e1
  have ps : p i + (p (i + 1) - p i) = p (i + 1) := by abel
  have ps' : p i + e + (p (i + 1) - p i) = p (i + 1) + e := by abel
  rw [Strana, ps, ps'] at T0 T1
  have hne : p' (i' + 1) ≠ p' i' := fun r => by
    have := h'.krok i' hi'
    rw [r, sub_self, norm_zero] at this; norm_num at this
  have ne0 : e' ≠ 0 := fun r => by have := h'.e1; rw [r, norm_zero] at this; norm_num at this
  rcases T0 with ⟨r, x0⟩ | ⟨r, x0⟩ | ⟨r, x0⟩ | ⟨r, x0⟩
  · rcases x0 with x0 | x0
    · exact .inr ⟨i, hi.le, i', hi'.le, .inl ⟨r, x0⟩⟩
    · exact .inr ⟨i + 1, hi, i', hi'.le, .inl ⟨r, x0⟩⟩
  · rcases x0 with x0 | x0
    · exact .inr ⟨i, hi.le, i', hi'.le, .inr ⟨r, x0⟩⟩
    · exact .inr ⟨i + 1, hi, i', hi'.le, .inr ⟨r, x0⟩⟩
  all_goals
    have hd := dt_ne h.e1 (h.krok i hi) (h.uhel i hi)
    have pr : p (i + 1) = p i + (p (i + 1) - p i) := ps.symm
  · refine .inl ⟨i, hi, i', hi', .inl r.symm, ?_, ?_⟩ <;>
    rcases T1 with ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩
    all_goals first
      | (exfalso
         have := (nezavisle hd (α := 1) (β := -1) (by
           rw [← r, r']; module)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 1) (β := 1) (by
           rw [← r, r']; module)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 0) (β := 2) (by
           have := r.symm.trans r'
           linear_combination (norm := module) this)).2
         norm_num at this)
      | (rcases x0 with x0 | x0 <;> rcases x1 with x1 | x1 <;>
          first
          | exact (hne (x1.trans x0.symm)).elim
          | (left; rw [x0, x1]; abel1)
          | (right; rw [x0, x1]; abel1)
          | (rw [x0, x1, r]; abel; done))
  · refine .inl ⟨i, hi, i', hi', .inr (by rw [r, neg_neg]), ?_, ?_⟩ <;>
    rcases T1 with ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩ | ⟨r', x1⟩
    all_goals first
      | (exfalso
         have := (nezavisle hd (α := 1) (β := 1) (by
           have := r.symm.trans r'
           linear_combination (norm := module) -this)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 1) (β := -1) (by
           have := r.symm.trans r'
           linear_combination (norm := module) this)).1
         norm_num at this)
      | (exfalso
         have := (nezavisle hd (α := 0) (β := 2) (by
           have := r.symm.trans r'
           linear_combination (norm := module) -this)).2
         norm_num at this)
      | (rcases x0 with x0 | x0 <;> rcases x1 with x1 | x1 <;>
          first
          | exact (hne (x1.trans x0.symm)).elim
          | (left; rw [x0, x1]; abel1)
          | (right; rw [x0, x1]; abel1)
          | (rw [x0, x1, r]; abel; done))
theorem znamenko {X : Type*} [TopologicalSpace X] {S : Set X} (hS : IsPreconnected S) {f : X → ℝ}
    (hf : ContinuousOn f S) (h0 : ∀ x ∈ S, f x ≠ 0) : (∀ x ∈ S, f x < 0) ∨ ∀ x ∈ S, 0 < f x := by
  by_contra! h
  obtain ⟨⟨x, hx, h1⟩, y, hy, h2⟩ := h
  obtain ⟨z, hz, e⟩ := hS.intermediate_value hy hx hf ⟨h2, h1⟩
  exact h0 z hz e
def Kuz (e n v : ℝ²) : Prop := √3 * |⟪v, e⟫_ℝ| ≤ ⟪v, n⟫_ℝ
theorem Kuz.add {v w : ℝ²} (h : Kuz e n v) (h' : Kuz e n w) : Kuz e n (v + w) := by
  unfold Kuz at *
  rw [inner_add_left, inner_add_left]
  nlinarith [abs_add_le ⟪v, e⟫_ℝ ⟪w, e⟫_ℝ, Real.sqrt_nonneg 3]
theorem Kuz.smul {v : ℝ²} (h : Kuz e n v) {t : ℝ} (ht : 0 ≤ t) : Kuz e n (t • v) := by
  unfold Kuz at *
  rw [real_inner_smul_left, real_inner_smul_left, abs_mul, abs_of_nonneg ht]
  nlinarith
theorem kuz_krok (h : Pasy.JePas p e n k) {i : ℕ} (hi : i < k) : Kuz e n (p (i + 1) - p i) := by
  have := mul_le_mul_of_nonneg_left (h.uhel i hi).le (Real.sqrt_nonneg 3)
  unfold Kuz; linarith [h.slozka hi]
theorem kuz_posun (h : Pasy.JePas p e n k) {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) :
    Kuz e n (p j - p i) := by
  induction j, hij using Nat.le_induction with
  | base => simp [Kuz]
  | succ j hij ih =>
    rw [← sub_add_sub_cancel (p (j + 1)) (p j) (p i)]
    exact (kuz_krok h hj).add (ih (by omega))
theorem kuz_osa (h : Pasy.JePas p e n k) {i j : ℕ} (hj : j < k) {t t' : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) (hij : i < j ∨ i = j ∧ t ≤ t') :
    Kuz e n (osa p e j t' - osa p e i t) := by
  rcases hij with hij | ⟨rfl, htt⟩
  · have := (((kuz_krok h (hij.trans hj)).smul (sub_nonneg.mpr ht.2)).add
      (kuz_posun h (Nat.succ_le_of_lt hij) hj.le)).add ((kuz_krok h hj).smul ht'.1)
    convert this using 1
    unfold osa; module
  · convert (kuz_krok h hj).smul (sub_nonneg.mpr htt) using 1
    unfold osa; module
theorem lipschitz (h : Pasy.JePas p e n k) {z z' : ℝ²} (hz : z ∈ Osa p e k) (hz' : z' ∈ Osa p e k) :
    √3 * |⟪z', e⟫_ℝ - ⟪z, e⟫_ℝ| ≤ |⟪z', n⟫_ℝ - ⟪z, n⟫_ℝ| := by
  obtain ⟨i, hi, t, ht, rfl⟩ := hz
  obtain ⟨j, hj, t', ht', rfl⟩ := hz'
  rw [← inner_sub_left, ← inner_sub_left]
  by_cases hc : i < j ∨ i = j ∧ t ≤ t'
  · exact (kuz_osa h hj ht ht' hc).trans (le_abs_self _)
  · have := kuz_osa h hi ht' ht (i := j) (by
      rcases lt_trichotomy i j with l | l | l
      · exact (hc (.inl l)).elim
      · exact .inr ⟨l.symm, (not_le.mp fun r => hc (.inr ⟨l, r⟩)).le⟩
      · exact .inl l)
    rw [← abs_neg, ← inner_neg_left, ← abs_neg ⟪_, n⟫_ℝ, ← inner_neg_left, neg_sub]
    exact this.trans (le_abs_self _)
theorem vyska_osy (h : Pasy.JePas p e n k) (i : ℕ) (t : ℝ) :
    ⟪osa p e i t, n⟫_ℝ = ⟪p i, n⟫_ℝ + t * ⟪p (i + 1) - p i, n⟫_ℝ := by
  rw [osa, inner_add_left, inner_add_left, real_inner_smul_left, real_inner_smul_left, h.en]; ring
theorem vysky (h : Pasy.JePas p e n k) {y : ℝ} {m : ℕ} (hm : m < k)
    (hy : y ∈ Icc ⟪p 0, n⟫_ℝ ⟪p (m + 1), n⟫_ℝ) :
    ∃ i ≤ m, ∃ t ∈ Icc (0 : ℝ) 1, ⟪osa p e i t, n⟫_ℝ = y := by
  have krok : ∀ i < k, ⟪p i, n⟫_ℝ ≤ y → y ≤ ⟪p (i + 1), n⟫_ℝ →
      ∃ t ∈ Icc (0 : ℝ) 1, ⟪osa p e i t, n⟫_ℝ = y := by
    intro i hi a b
    have hv := h.vpred i hi
    refine ⟨(y - ⟪p i, n⟫_ℝ) / ⟪p (i + 1) - p i, n⟫_ℝ, ⟨div_nonneg (by linarith) hv.le,
      (div_le_one hv).mpr (by rw [inner_sub_left]; linarith)⟩, ?_⟩
    rw [vyska_osy h, div_mul_cancel₀ _ hv.ne']; ring
  induction m with
  | zero => obtain ⟨t, a, b⟩ := krok 0 hm hy.1 hy.2; exact ⟨0, le_rfl, t, a, b⟩
  | succ m ih =>
    rcases le_total y ⟪p (m + 1), n⟫_ℝ with l | l
    · obtain ⟨i, a, b⟩ := ih (by omega) ⟨hy.1, l⟩; exact ⟨i, by omega, b⟩
    · obtain ⟨t, a, b⟩ := krok _ hm l hy.2; exact ⟨_, le_rfl, t, a, b⟩
theorem B7c (h : Pasy.JePas p e n k) (hk : 0 < k) :
    ∃ G : ℝ → ℝ, LipschitzOnWith (NNReal.sqrt 3)⁻¹ G (Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ) ∧
      Osa p e k = {z | ⟪z, n⟫_ℝ ∈ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ ∧ ⟪z, e⟫_ℝ = G ⟪z, n⟫_ℝ} := by
  have ex : ∀ y ∈ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ, ∃ z ∈ Osa p e k, ⟪z, n⟫_ℝ = y := by
    intro y hy
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
    obtain ⟨i, hi, t, ht, e1⟩ := vysky h (Nat.lt_succ_self m) hy
    exact ⟨_, ⟨i, Nat.lt_succ_of_le hi, t, ht, rfl⟩, e1⟩
  choose! z hz hzy using ex
  have s3 : 0 < √3 := by positivity
  have meze : ∀ x ∈ Osa p e k, ⟪x, n⟫_ℝ ∈ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ := by
    rintro _ ⟨i, hi, t, ht, rfl⟩
    have kz : ∀ {v}, Kuz e n v → 0 ≤ ⟪v, n⟫_ℝ := fun hv => le_trans (by positivity) hv
    have a := kz (kuz_posun h (Nat.zero_le i) hi.le)
    have b := kz (kuz_posun h (Nat.succ_le_of_lt hi) le_rfl)
    have c := h.vpred i hi
    rw [vyska_osy h]
    rw [Nat.succ_eq_add_one] at b
    rw [inner_sub_left] at a b c ⊢
    constructor <;> nlinarith [ht.1, ht.2]
  have jedn : ∀ x ∈ Osa p e k, ⟪x, e⟫_ℝ = ⟪z ⟪x, n⟫_ℝ, e⟫_ℝ := by
    intro x hx
    have := lipschitz h (hz _ (meze x hx)) hx
    rw [hzy _ (meze x hx), sub_self, abs_zero] at this
    have := le_antisymm (by nlinarith) (abs_nonneg (⟪x, e⟫_ℝ - ⟪z ⟪x, n⟫_ℝ, e⟫_ℝ))
    linarith [abs_eq_zero.mp this]
  refine ⟨fun y => ⟪z y, e⟫_ℝ, LipschitzOnWith.of_dist_le_mul fun y hy y' hy' => ?_, ?_⟩
  · have := lipschitz h (hz y' hy') (hz y hy)
    rw [hzy y hy, hzy y' hy'] at this
    rw [Real.dist_eq, Real.dist_eq, NNReal.coe_inv, Real.coe_sqrt, NNReal.coe_ofNat,
      ← div_eq_inv_mul, le_div_iff₀ s3]
    linarith
  · ext x
    refine ⟨fun hx => ⟨meze x hx, jedn x hx⟩, fun ⟨hx, e1⟩ => ?_⟩
    have : x = z ⟪x, n⟫_ℝ := by
      rw [← sub_eq_zero, ← inner_self_eq_zero (𝕜 := ℝ), Pasy.rozklad h.e1 h.n1 h.en]
      simp only [inner_sub_left]
      rw [hzy _ hx, e1]; ring
    rw [this]; exact hz _ hx
theorem B7c_strana {G : ℝ → ℝ} {a b : ℝ} {K : NNReal} (hG : LipschitzOnWith K G (Icc a b))
    (hO : Osa p e k = {z | ⟪z, n⟫_ℝ ∈ Icc a b ∧ ⟪z, e⟫_ℝ = G ⟪z, n⟫_ℝ}) {S : Set ℝ²}
    (hS : IsPreconnected S) (hv : ∀ z ∈ S, ⟪z, n⟫_ℝ ∈ Icc a b) (hd : Disjoint S (Osa p e k)) :
    (∀ z ∈ S, ⟪z, e⟫_ℝ < G ⟪z, n⟫_ℝ) ∨ ∀ z ∈ S, G ⟪z, n⟫_ℝ < ⟪z, e⟫_ℝ := by
  have := znamenko hS (f := fun z => ⟪z, e⟫_ℝ - G ⟪z, n⟫_ℝ)
    ((by fun_prop : Continuous fun z : ℝ² => ⟪z, e⟫_ℝ).continuousOn.sub
      (hG.continuousOn.comp (by fun_prop : Continuous fun z : ℝ² => ⟪z, n⟫_ℝ).continuousOn hv))
    fun z hz h0 => Set.disjoint_left.mp hd hz (hO ▸ ⟨hv z hz, sub_eq_zero.mp h0⟩)
  simpa only [sub_neg, sub_pos] using this
end Osy
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
namespace Kriz
open Osy
variable {p : ℕ → ℝ²} {e n : ℝ²} {k : ℕ}
theorem gram (a b v : ℝ²) (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) :
    ⟪a, v⟫_ℝ ^ 2 + ⟪b, v⟫_ℝ ^ 2 - 2 * ⟪a, b⟫_ℝ * ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ = ‖v‖ ^ 2 * (1 - ⟪a, b⟫_ℝ ^ 2) := by
  rw [Pasy.nc] at ha hb
  rw [Pasy.ic, Pasy.ic, Pasy.ic, nsq]
  linear_combination ((a 0 * v 0 + a 1 * v 1) ^ 2 * 0 + (a 0 * v 1 - a 1 * v 0) ^ 2 * 0
    + (v 0 ^ 2 + v 1 ^ 2) * (b 0 ^ 2 + b 1 ^ 2) - (b 0 * v 0 + b 1 * v 1) ^ 2 * 1 ) * ha
    + ((v 0 ^ 2 + v 1 ^ 2) - (a 0 * v 0 + a 1 * v 1) ^ 2) * hb
theorem mimo_kuzel (he : ‖e‖ = 1) (hn : ‖n‖ = 1) (hen : ⟪e, n⟫_ℝ = 0) {y : ℝ²}
    (h : 0 < √3 * ⟪y, e⟫_ℝ + |⟪y, n⟫_ℝ|) : 0 < 2 * ⟪y, e⟫_ℝ + ‖y‖ := by
  have r := Pasy.rozklad he hn hen y y
  rw [real_inner_self_eq_norm_sq] at r
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have hy := norm_nonneg y
  have ha := sq_abs ⟪y, n⟫_ℝ
  have hb := abs_nonneg ⟪y, n⟫_ℝ
  by_contra hh
  push Not at hh
  have h1 : ⟪y, e⟫_ℝ ≤ 0 := by linarith
  have h2 : ‖y‖ ^ 2 ≤ 4 * ⟪y, e⟫_ℝ ^ 2 := by nlinarith
  have h4 : (√3 * -⟪y, e⟫_ℝ) ^ 2 < |⟪y, n⟫_ℝ| ^ 2 :=
    pow_lt_pow_left₀ (by linarith) (mul_nonneg h30.le (by linarith)) two_ne_zero
  nlinarith
theorem polorovina {a b y : ℝ²} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : |⟪a, b⟫_ℝ| < 1 / 2)
    (h1 : 0 < 2 * ⟪y, a⟫_ℝ + ‖y‖) (h2 : 0 < 2 * ⟪y, b⟫_ℝ + ‖y‖) : 0 < ⟪y, a + b⟫_ℝ := by
  have g := gram a b y ha hb
  rw [real_inner_comm y a, real_inner_comm y b] at g
  rw [inner_add_right]
  obtain ⟨c1, c2⟩ := abs_lt.mp hab
  have hy := norm_nonneg y
  set A := ⟪y, a⟫_ℝ
  set B := ⟪y, b⟫_ℝ
  set c := ⟪a, b⟫_ℝ
  set N := ‖y‖
  by_contra hh
  push Not at hh
  have hN : 0 < N := by linarith
  have q1 : 0 < (2 * A + N) * (2 * B + N) * (1 + c) := mul_pos (mul_pos h1 h2) (by linarith)
  have q2 : 0 ≤ (2 * A + 2 * B + 2 * N) * (-(A + B)) := mul_nonneg (by linarith) (by linarith)
  have q3 : 0 ≤ (-(A + B)) * N * (1 + c) := mul_nonneg (mul_nonneg (by linarith) hN.le) (by linarith)
  have q4 : 0 ≤ (A + B + N) * N * (1 + c) := mul_nonneg (mul_nonneg (by linarith) hN.le) (by linarith)
  have q5 : 0 < N ^ 2 * ((1 / 2 - c) * (1 + c)) := by
    have : 0 < (1 / 2 - c) * (1 + c) := mul_pos (by linarith) (by linarith)
    positivity
  have q6 : 0 < N ^ 2 * ((1 / 2 + c) * (1 - c)) := by
    have : 0 < (1 / 2 + c) * (1 - c) := mul_pos (by linarith) (by linarith)
    positivity
  have q7 : 0 ≤ (-(A + B)) * (N * ((1 / 2 + c) * (1 - c))) :=
    mul_nonneg (by linarith) (mul_nonneg hN.le (mul_nonneg (by linarith) (by linarith)))
  nlinarith
theorem strana (h : Pasy.JePas p e n k) (hk : 0 < k) {o : ℝ²} (ho : o ∈ Osa p e k) (o' : ℝ²) :
    ∃ ε, (ε = e ∨ ε = -e) ∧ ∀ S : Set ℝ², IsPreconnected S → o' ∈ S →
      (∀ y ∈ S, ⟪y, n⟫_ℝ ∈ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ) → Disjoint S (Osa p e k) →
      ∀ y ∈ S, 0 < 2 * ⟪y - o, ε⟫_ℝ + ‖y - o‖ := by
  obtain ⟨G, hG, hO⟩ := B7c h hk
  have ho2 := ho
  rw [hO] at ho2
  obtain ⟨o1, o2⟩ := ho2
  have h30 : 0 < √3 := by positivity
  have lip : ∀ y : ℝ², ⟪y, n⟫_ℝ ∈ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ →
      √3 * |G ⟪y, n⟫_ℝ - ⟪o, e⟫_ℝ| ≤ |⟪y - o, n⟫_ℝ| := fun y hy => by
    have := hG.dist_le_mul _ hy _ o1
    rw [Real.dist_eq, Real.dist_eq, ← o2, ← inner_sub_left] at this
    calc √3 * |G ⟪y, n⟫_ℝ - ⟪o, e⟫_ℝ| ≤ √3 * (((NNReal.sqrt 3)⁻¹ : NNReal) * |⟪y - o, n⟫_ℝ|) := by gcongr
      _ = |⟪y - o, n⟫_ℝ| := by
        rw [NNReal.coe_inv, Real.coe_sqrt]
        change √3 * ((√3)⁻¹ * _) = _
        rw [← mul_assoc, mul_inv_cancel₀ h30.ne', one_mul]
  by_cases hs : ⟪o', e⟫_ℝ < G ⟪o', n⟫_ℝ
  · refine ⟨-e, Or.inr rfl, fun S hS hoS hv hd y hy => ?_⟩
    rcases B7c_strana hG hO hS hv hd with hh | hh
    · refine mimo_kuzel (n := n) (by rw [norm_neg]; exact h.e1) h.n1 (by rw [inner_neg_left, h.en, neg_zero]) ?_
      have l := lip y (hv y hy)
      have := le_abs_self (G ⟪y, n⟫_ℝ - ⟪o, e⟫_ℝ)
      have a := hh y hy
      rw [inner_neg_right, inner_sub_left y o e]
      nlinarith [mul_le_mul_of_nonneg_left this h30.le, mul_lt_mul_of_pos_left a h30]
    · exact absurd (hh o' hoS) (not_lt.mpr hs.le)
  · refine ⟨e, Or.inl rfl, fun S hS hoS hv hd y hy => ?_⟩
    rcases B7c_strana hG hO hS hv hd with hh | hh
    · exact absurd (hh o' hoS) hs
    · refine mimo_kuzel (n := n) h.e1 h.n1 h.en ?_
      have l := lip y (hv y hy)
      have := neg_abs_le (G ⟪y, n⟫_ℝ - ⟪o, e⟫_ℝ)
      have a := hh y hy
      rw [inner_sub_left y o e]
      nlinarith [mul_le_mul_of_nonneg_left this h30.le, mul_lt_mul_of_pos_left a h30]
theorem dve_strany {p' : ℕ → ℝ²} {e' n' : ℝ²} {k' : ℕ} (h : Pasy.JePas p e n k) (hk : 0 < k)
    (h' : Pasy.JePas p' e' n' k') (hk' : 0 < k') (hee : |⟪e, e'⟫_ℝ| < 1 / 2) {o : ℝ²} (ho : o ∈ Osa p e k)
    (ho' : o ∈ Osa p' e' k') (o' : ℝ²) :
    ∃ v : ℝ², 1 ≤ ‖v‖ ^ 2 ∧ ‖v‖ ≤ 2 ∧ ∀ S : Set ℝ², IsPreconnected S → o' ∈ S →
      (∀ y ∈ S, ⟪y, n⟫_ℝ ∈ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ ∧ ⟪y, n'⟫_ℝ ∈ Icc ⟪p' 0, n'⟫_ℝ ⟪p' k', n'⟫_ℝ) →
      Disjoint S (Osa p e k) → Disjoint S (Osa p' e' k') → ∀ y ∈ S, 0 < ⟪y - o, v⟫_ℝ := by
  obtain ⟨a, ha, Ha⟩ := strana h hk ho o'
  obtain ⟨b, hb, Hb⟩ := strana h' hk' ho' o'
  have na : ‖a‖ = 1 := by rcases ha with rfl | rfl <;> simp [h.e1]
  have nb : ‖b‖ = 1 := by rcases hb with rfl | rfl <;> simp [h'.e1]
  have hab : |⟪a, b⟫_ℝ| < 1 / 2 := by
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;> simpa [inner_neg_left, inner_neg_right] using hee
  have hn := norm_add_sq_real a b
  rw [na, nb] at hn
  obtain ⟨c1, c2⟩ := abs_lt.mp hab
  exact ⟨a + b, by rw [hn]; linarith, (norm_add_le _ _).trans (by rw [na, nb]; norm_num), fun S hS hoS hv d d' y hy =>
    polorovina na nb hab (Ha S hS hoS (fun y hy => (hv y hy).1) d y hy) (Hb S hS hoS (fun y hy => (hv y hy).2) d' y hy)⟩
theorem vyber {a b v : ℝ²} (ha : ‖a‖ = 1) (hb : ‖b‖ = 1) (hab : |⟪a, b⟫_ℝ| < 1 / 2) :
    ‖v‖ ^ 2 ≤ 4 * ⟪a, v⟫_ℝ ^ 2 ∨ ‖v‖ ^ 2 ≤ 4 * ⟪b, v⟫_ℝ ^ 2 := by
  by_contra hh
  push Not at hh
  obtain ⟨h1, h2⟩ := hh
  have g := gram a b v ha hb
  have c0 := abs_nonneg ⟪a, b⟫_ℝ
  have cs := sq_abs ⟪a, b⟫_ℝ
  have t1 : -(2 * ⟪a, b⟫_ℝ * ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ) ≤ |⟪a, b⟫_ℝ| * (⟪a, v⟫_ℝ ^ 2 + ⟪b, v⟫_ℝ ^ 2) := by
    have e1 : -(2 * ⟪a, b⟫_ℝ * ⟪a, v⟫_ℝ * ⟪b, v⟫_ℝ) ≤ |⟪a, b⟫_ℝ| * (2 * |⟪a, v⟫_ℝ| * |⟪b, v⟫_ℝ|) := by
      refine (neg_le_abs _).trans (le_of_eq ?_)
      rw [abs_mul, abs_mul, abs_mul, abs_two]; ring
    have e2 : 2 * |⟪a, v⟫_ℝ| * |⟪b, v⟫_ℝ| ≤ ⟪a, v⟫_ℝ ^ 2 + ⟪b, v⟫_ℝ ^ 2 := by
      rw [← sq_abs ⟪a, v⟫_ℝ, ← sq_abs ⟪b, v⟫_ℝ]; exact two_mul_le_add_sq _ _
    exact e1.trans (mul_le_mul_of_nonneg_left e2 c0)
  have hv : 0 < ‖v‖ ^ 2 := by nlinarith [sq_nonneg ⟪a, v⟫_ℝ]
  nlinarith [mul_pos hv (mul_pos (sub_pos.mpr hab) (by linarith : 0 < 1 + |⟪a, b⟫_ℝ|)),
    mul_nonneg c0 (by linarith : 0 ≤ ‖v‖ ^ 2 / 2 - ⟪a, v⟫_ℝ ^ 2 - ⟪b, v⟫_ℝ ^ 2)]
theorem krok_kladny (h : Pasy.JePas p e n k) {v : ℝ²} (hv : ‖v‖ ^ 2 ≤ 4 * ⟪n, v⟫_ℝ ^ 2) (h0 : 0 ≤ ⟪n, v⟫_ℝ)
    {i : ℕ} (hi : i < k) : 0 ≤ ⟪p (i + 1) - p i, v⟫_ℝ := by
  set f := p (i + 1) - p i
  have r := Pasy.rozklad h.e1 h.n1 h.en f v
  have rf := Pasy.rozklad h.e1 h.n1 h.en f f
  have rv := Pasy.rozklad h.e1 h.n1 h.en v v
  rw [real_inner_self_eq_norm_sq, h.krok i hi] at rf
  rw [real_inner_self_eq_norm_sq, real_inner_comm n v] at rv
  rw [real_inner_comm n v] at r
  have hs := h.slozka hi
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  set α := ⟪f, n⟫_ℝ
  set β := ⟪f, e⟫_ℝ
  set a := ⟪n, v⟫_ℝ
  set b := ⟪v, e⟫_ℝ
  have hα : 3 / 4 ≤ α ^ 2 := by nlinarith
  have hb : (β * b) ^ 2 ≤ (α * a) ^ 2 := by
    have e1 : β ^ 2 ≤ 1 / 4 := by nlinarith
    have e2 : b ^ 2 ≤ 3 * a ^ 2 := by nlinarith
    rw [mul_pow, mul_pow]
    calc β ^ 2 * b ^ 2 ≤ 1 / 4 * (3 * a ^ 2) := mul_le_mul e1 e2 (sq_nonneg _) (by norm_num)
      _ ≤ α ^ 2 * a ^ 2 := by nlinarith [sq_nonneg a]
  have := abs_le_of_sq_le_sq hb (mul_nonneg (by linarith [div_pos h30 two_pos]) h0)
  rw [r]; linarith [neg_abs_le (β * b), (abs_le.mp this).1]
theorem rust (h : Pasy.JePas p e n k) {v : ℝ²} (hv : ‖v‖ ^ 2 ≤ 4 * ⟪n, v⟫_ℝ ^ 2) (h0 : 0 ≤ ⟪n, v⟫_ℝ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ k) : ⟪p i, v⟫_ℝ ≤ ⟪p j, v⟫_ℝ := by
  induction j, hij using Nat.le_induction with
  | base => exact le_rfl
  | succ j hij ih =>
    have := krok_kladny h hv h0 (i := j) (by omega)
    rw [inner_sub_left] at this
    linarith [ih (by omega)]
theorem rameno (h : Pasy.JePas p e n k) {v : ℝ²} (hv : ‖v‖ ^ 2 ≤ 4 * ⟪n, v⟫_ℝ ^ 2) {m M : ℕ} (hm : M ≤ m)
    (hk : m + 1 + M ≤ k) {q : ℝ} (hU : ∀ i, m ≤ i + M → i ≤ m + M → ∀ t ∈ Icc (0 : ℝ) 1,
      -q ≤ ⟪osa p e i t - osa p e m (1 / 2), v⟫_ℝ) :
    ∃ J : Finset ℕ, J.card = M ∧ (∀ i ∈ J, m ≤ i + M ∧ i ≤ m + M ∧ i < k ∧
      ⟪osa p e i (1 / 2) - osa p e m (1 / 2), v⟫_ℝ ≤ 0) ∧ ∑ i ∈ J, |⟪p (i + 1) - p i, v⟫_ℝ| ≤ q := by
  have os : ∀ i t, ⟪osa p e i t - osa p e m (1 / 2), v⟫_ℝ =
      (1 - t) * ⟪p i, v⟫_ℝ + t * ⟪p (i + 1), v⟫_ℝ - (⟪p m, v⟫_ℝ + ⟪p (m + 1), v⟫_ℝ) / 2 := fun i t => by
    simp only [osa, inner_sub_left, inner_add_left, inner_smul_left]; simp; ring
  rcases le_total 0 ⟪n, v⟫_ℝ with h0 | h0
  · have R := fun {i j : ℕ} (a : i ≤ j) (b : j ≤ k) => rust h hv h0 a b
    refine ⟨Finset.Ico (m - M) m, by rw [Nat.card_Ico]; omega, fun i hi => ?_, ?_⟩
    · obtain ⟨i1, i2⟩ := Finset.mem_Ico.mp hi
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [os]
      linarith [R (by omega : i ≤ i + 1) (by omega), R (by omega : i + 1 ≤ m) (by omega),
        R (by omega : m ≤ m + 1) (by omega)]
    · rw [Finset.sum_congr rfl fun i hi => by
        rw [abs_of_nonneg (krok_kladny h hv h0 (by have := Finset.mem_Ico.mp hi; omega)), inner_sub_left],
        Finset.sum_Ico_sub (fun i => ⟪p i, v⟫_ℝ) (by omega)]
      have a := hU (m - M) (by omega) (by omega) 0 (by simp)
      rw [os] at a
      linarith [R (by omega : m ≤ m + 1) (by omega)]
  · have hv' : ‖-v‖ ^ 2 ≤ 4 * ⟪n, -v⟫_ℝ ^ 2 := by rw [norm_neg, inner_neg_right, neg_sq]; exact hv
    have h0' : 0 ≤ ⟪n, -v⟫_ℝ := by rw [inner_neg_right]; linarith
    have R : ∀ {i j : ℕ}, i ≤ j → j ≤ k → ⟪p j, v⟫_ℝ ≤ ⟪p i, v⟫_ℝ := fun a b => by
      have := rust h hv' h0' a b
      rw [inner_neg_right, inner_neg_right] at this; linarith
    refine ⟨Finset.Ico (m + 1) (m + 1 + M), by rw [Nat.card_Ico]; omega, fun i hi => ?_, ?_⟩
    · obtain ⟨i1, i2⟩ := Finset.mem_Ico.mp hi
      refine ⟨by omega, by omega, by omega, ?_⟩
      rw [os]
      linarith [R (by omega : i ≤ i + 1) (by omega), R (by omega : m + 1 ≤ i) (by omega),
        R (by omega : m ≤ m + 1) (by omega)]
    · rw [Finset.sum_congr rfl fun i hi => by
        rw [← abs_neg, ← inner_neg_right, abs_of_nonneg (krok_kladny h hv' h0' (by have := Finset.mem_Ico.mp hi; omega)),
          inner_neg_right, inner_sub_left], Finset.sum_neg_distrib,
        Finset.sum_Ico_sub (fun i => ⟪p i, v⟫_ℝ) (by omega)]
      have a := hU (m + M) (by omega) (by omega) 1 (by simp)
      rw [os, show m + M + 1 = m + 1 + M by omega] at a
      linarith [R (by omega : m ≤ m + 1) (by omega)]
theorem kus (h : Pasy.JePas p e n k) (hk : 0 < k) {m : ℝ²} (hm : m ∈ Osa p e k) {L : ℝ} (hL : 0 ≤ L)
    (hc : Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L) ⊆ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ) :
    IsPreconnected {y ∈ Osa p e k | ⟪y, n⟫_ℝ ∈ Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L)} ∧
      (∀ y ∈ Osa p e k, ⟪y, n⟫_ℝ ∈ Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L) → dist y m ≤ 2 * L) ∧
      ∀ x ∈ Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L), ∃ y ∈ Osa p e k, ⟪y, n⟫_ℝ = x := by
  obtain ⟨G, hG, hO⟩ := B7c h hk
  let g : ℝ → ℝ² := fun x => x • n + G x • e
  have g1 : ∀ x, ⟪g x, n⟫_ℝ = x := fun x => by
    simp only [g, inner_add_left, inner_smul_left, h.en, real_inner_self_eq_norm_sq, h.n1]; simp
  have g2 : ∀ x, ⟪g x, e⟫_ℝ = G x := fun x => by
    simp only [g, inner_add_left, inner_smul_left, real_inner_comm e n, h.en, real_inner_self_eq_norm_sq, h.e1]; simp
  have gO : ∀ x ∈ Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L), g x ∈ Osa p e k := fun x hx => by
    rw [hO]; exact ⟨by rw [g1]; exact hc hx, by rw [g1, g2]⟩
  refine ⟨?_, fun y hy hyh => ?_, fun x hx => ⟨g x, gO x hx, g1 x⟩⟩
  · have e1 : {y ∈ Osa p e k | ⟪y, n⟫_ℝ ∈ Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L)} =
        g '' Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L) := by
      ext y; constructor
      · rintro ⟨y1, y2⟩
        refine ⟨_, y2, ?_⟩
        rw [hO] at y1
        have r : ∀ w, ⟪g ⟪y, n⟫_ℝ - y, w⟫_ℝ = 0 := fun w => by
          rw [Pasy.rozklad h.e1 h.n1 h.en, inner_sub_left, inner_sub_left, g1, g2, y1.2]; ring
        exact sub_eq_zero.mp (inner_self_eq_zero.mp (r _))
      · rintro ⟨x, hx, rfl⟩
        exact ⟨gO x hx, by rw [g1]; exact hx⟩
    rw [e1]
    refine isPreconnected_Icc.image _ ?_
    exact (continuousOn_id.smul continuousOn_const).add ((hG.continuousOn.mono hc).smul continuousOn_const)
  · have l := lipschitz h hm hy
    have hh : |⟪y, n⟫_ℝ - ⟪m, n⟫_ℝ| ≤ L := abs_le.mpr ⟨by linarith [hyh.1], by linarith [hyh.2]⟩
    have r := Pasy.rozklad h.e1 h.n1 h.en (y - m) (y - m)
    rw [real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_left] at r
    have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
    have h30 : 0 < √3 := by positivity
    rw [dist_eq_norm]
    refine le_of_sq_le_sq ?_ (by linarith)
    have a1 := pow_le_pow_left₀ (mul_nonneg h30.le (abs_nonneg _)) l 2
    have a2 := pow_le_pow_left₀ (abs_nonneg _) hh 2
    rw [mul_pow, h3, sq_abs, sq_abs] at a1
    rw [sq_abs] at a2
    nlinarith
theorem utek (h : Pasy.JePas p e n k) (hk : 0 < k) {m v : ℝ²} (hm : m ∈ Osa p e k) (hv : 1 ≤ ‖v‖ ^ 2)
    (he : |⟪e, v⟫_ℝ| ≤ 1 / 4) {L : ℝ} (hL : 0 ≤ L)
    (hc : Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L) ⊆ Icc ⟪p 0, n⟫_ℝ ⟪p k, n⟫_ℝ) :
    ∃ y ∈ Osa p e k, ⟪y, n⟫_ℝ ∈ Icc (⟪m, n⟫_ℝ - L) (⟪m, n⟫_ℝ + L) ∧ ⟪y - m, v⟫_ℝ ≤ -(4 / 5 * L) := by
  have rv := Pasy.rozklad h.e1 h.n1 h.en v v
  rw [real_inner_self_eq_norm_sq, real_inner_comm e v, real_inner_comm n v] at rv
  have h3 : √3 ^ 2 = 3 := sq_sqrt (by norm_num)
  have h30 : 0 < √3 := by positivity
  have h17 : 1.7 < √3 := lt_sqrt_of_sq_lt (by norm_num)
  have he2 : ⟪e, v⟫_ℝ ^ 2 ≤ 1 / 16 := by rw [← sq_abs]; nlinarith [abs_nonneg ⟪e, v⟫_ℝ]
  have hN : 96 / 100 ≤ |⟪n, v⟫_ℝ| := by
    refine le_of_sq_le_sq ?_ (abs_nonneg _)
    rw [sq_abs]; nlinarith
  have konec : ∀ y ∈ Osa p e k, |⟪y, n⟫_ℝ - ⟪m, n⟫_ℝ| = L → (⟪y, n⟫_ℝ - ⟪m, n⟫_ℝ) * ⟪n, v⟫_ℝ = -(L * |⟪n, v⟫_ℝ|) →
      ⟪y - m, v⟫_ℝ ≤ -(4 / 5 * L) := by
    intro y hy h1 h2
    have l := lipschitz h hm hy
    rw [h1] at l
    have r := Pasy.rozklad h.e1 h.n1 h.en (y - m) v
    rw [inner_sub_left y m e, inner_sub_left y m n, real_inner_comm n v, real_inner_comm e v, h2] at r
    have a : (⟪y, e⟫_ℝ - ⟪m, e⟫_ℝ) * ⟪e, v⟫_ℝ ≤ |⟪y, e⟫_ℝ - ⟪m, e⟫_ℝ| * (1 / 4) :=
      (le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left he (abs_nonneg _))
    have b := abs_nonneg (⟪y, e⟫_ℝ - ⟪m, e⟫_ℝ)
    have d : 1.7 * |⟪y, e⟫_ℝ - ⟪m, e⟫_ℝ| ≤ L := (mul_le_mul_of_nonneg_right h17.le b).trans l
    rw [r]
    nlinarith [mul_le_mul_of_nonneg_left hN hL]
  obtain ⟨-, -, H⟩ := kus h hk hm hL hc
  rcases le_total 0 ⟪n, v⟫_ℝ with h0 | h0
  · obtain ⟨y, hy, hh⟩ := H (⟪m, n⟫_ℝ - L) ⟨le_rfl, by linarith⟩
    exact ⟨y, hy, by rw [hh]; exact ⟨le_rfl, by linarith⟩, konec y hy (by rw [hh, sub_sub_cancel_left, abs_neg, abs_of_nonneg hL])
      (by rw [hh, abs_of_nonneg h0]; ring)⟩
  · obtain ⟨y, hy, hh⟩ := H (⟪m, n⟫_ℝ + L) ⟨by linarith, le_rfl⟩
    exact ⟨y, hy, by rw [hh]; exact ⟨by linarith, le_rfl⟩, konec y hy (by rw [hh, add_sub_cancel_left, abs_of_nonneg hL])
      (by rw [hh, abs_of_nonpos h0]; ring)⟩
end Kriz
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha NonCrossing
  NonCrossing.toCombMap contactDarts det2 GraphConnected
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²} {hsep : Sep C} {O f : Finset {z // z ∈ contactDarts C}}
  {d d' : {z // z ∈ contactDarts C}} {k k' : ℕ}
def osaPasu (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (k : ℕ) : Set ℝ² :=
  Osy.Osa (fun i => ((tau hsep)^[i] d).1.2) (-vek d) k
section
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem zacatek (h : Pas hsep O d k) {i : ℕ} (hi : i ≤ k) :
    ((tau hsep)^[i] d).1.2 + -vek d = ((tau hsep)^[i] d).1.1 := by
  rw [← vek_tau htri hO h3 h hi, vek]; abel
theorem pricky (h : Pas hsep O d k) :
    Osy.VA (C : Set ℝ²) (fun i => ((tau hsep)^[i] d).1.2) (-vek d) k := fun i hi => by
  have m := H1Planar.mem_contactDarts.mp ((tau hsep)^[i] d).2
  exact ⟨m.2.1, by rw [zacatek htri hO h3 h hi]; exact m.1⟩
theorem B7b (h : Pas hsep O d k) (h' : Pas hsep O d' k')
    (ruzne : ∀ i ≤ k, ∀ i' ≤ k', (tau hsep)^[i'] d' ≠ (tau hsep)^[i] d ∧
      (tau hsep)^[i'] d' ≠ CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
    (hz : ¬ Disjoint (osaPasu hsep d k) (osaPasu hsep d' k')) :
    ∃ i < k, ∃ i' < k', Pasy.Spolecny (fun i => ((tau hsep)^[i] d).1.2) (-vek d)
      (fun i => ((tau hsep)^[i] d').1.2) (-vek d') i i' := by
  obtain ⟨z, hz, hz'⟩ := Set.not_disjoint_iff.mp hz
  refine (Osy.B7b (fun p hp q hq => hsep p hp q hq) (jePas htri hO h3 h) (pricky htri hO h3 h)
    (jePas htri hO h3 h') (pricky htri hO h3 h') hz hz').resolve_right ?_
  rintro ⟨j, hj, j', hj', ⟨r, x⟩ | ⟨r, x⟩⟩
  · refine (ruzne j hj j' hj').1 (Subtype.ext (Prod.ext ?_ x))
    rw [← zacatek htri hO h3 h' hj', ← zacatek htri hO h3 h hj, r]
    exact congrArg (· + _) x
  · refine (ruzne j hj j' hj').2 (Subtype.ext (Prod.ext ?_ ?_))
    · change _ = ((tau hsep)^[j] d).1.2
      rw [← zacatek htri hO h3 h' hj', r, neg_neg]
      change ((tau hsep)^[j'] d').1.2 = ((tau hsep)^[j] d).1.2 + -vek d at x
      rw [x]; abel
    · change _ = ((tau hsep)^[j] d).1.1
      rw [← zacatek htri hO h3 h hj]; exact x
end
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
include htri
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace BigOperators
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
noncomputable def body (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (i : ℕ) : ℝ² := ((tau hsep)^[i] d).1.2
noncomputable def kos (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (i : ℕ) : {z // z ∈ contactDarts C} :=
  CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d)
noncomputable def pric (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) (i : ℕ) :
    {z // z ∈ contactDarts C} := druhy hsep O (CombMap.phi (mapa C hsep) (kos hsep d i))
theorem jp (hv : Vst A V I C h O) (d : {z // z ∈ contactDarts C}) :
    Pasy.JePas (body h.sepC d) (-vek d) (nor d) (pocetK h.sepC O d) :=
  jePas hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) (pas_pocetK d)
theorem kosy_kos {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i < pocetK h.sepC O d) :
    Kosy h.sepC O (kos h.sepC d i) := pas_pocetK d i hi
theorem vek_kos (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i ≤ pocetK h.sepC O d) :
    vek (kos h.sepC d i) = -vek d := by
  rw [kos, vek_alpha, vek_tau hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) (pas_pocetK d) hi]
theorem krok_body (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i < pocetK h.sepC O d) :
    body h.sepC d (i + 1) - body h.sepC d i = vek (CombMap.phi (mapa C h.sepC) (kos h.sepC d i)) := by
  have := (krok_tau hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) (kosy_kos (h := h) hi)).2
  rw [body, body, Function.iterate_succ_apply']; exact this
theorem kon (t : {z // z ∈ contactDarts C}) : t.1.2 = t.1.1 + vek t := by rw [vek]; abel
theorem stred_body (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i ≤ pocetK h.sepC O d) :
    stred ((tau h.sepC)^[i] d) = body h.sepC d i + (1 / 2 : ℝ) • -vek d := by
  have := vek_tau hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) (pas_pocetK d) hi
  rw [stred, body, midpoint_eq_smul_add, ← this, kon ((tau h.sepC)^[i] d), invOf_eq_inv]; module
theorem pricny (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i < pocetK h.sepC O d) :
    ∃ j < pocetK h.sepC O (pric h.sepC O d i), Konec h.sepC O (pric h.sepC O d i) ∧
      -vek (pric h.sepC O d i) = body h.sepC d (i + 1) - body h.sepC d i ∧
      kos h.sepC (pric h.sepC O d i) j = CombMap.phi (mapa C h.sepC) (kos h.sepC d i) ∧
      Osy.osa (body h.sepC (pric h.sepC O d i)) (-vek (pric h.sepC O d i)) j (1 / 2) =
        Osy.osa (body h.sepC d) (-vek d) i (1 / 2) ∧
      Pasy.Spolecny (body h.sepC d) (-vek d) (body h.sepC (pric h.sepC O d i)) (-vek (pric h.sepC O d i)) i j := by
  set b := kos h.sepC d i with hb
  have kb := kosy_kos (h := h) hi
  have kf := kosy_phi hv kb
  obtain ⟨x1, x2, x3⟩ := pas_sipky hv kf
  have hx : pric h.sepC O d i = druhy h.sepC O (CombMap.phi (mapa C h.sepC) b) := rfl
  rw [← hx] at x1 x2 x3
  set x := pric h.sepC O d i
  set j := pocetK h.sepC O (CombMap.phi (mapa C h.sepC) b)
  have f0 := krok_body hv hi
  have e1 : vek x = -vek (CombMap.phi (mapa C h.sepC) b) :=
    vek_druhy hv.tri hv.vne.1 (h.a3h hv.tri hv.vne) _
  have k1 : kos h.sepC x j = CombMap.phi (mapa C h.sepC) b := by
    rw [kos, x3]; rfl
  have b1 : b.1.1 = body h.sepC d i := rfl
  have p1 : body h.sepC x j = body h.sepC d i + -vek d := by
    rw [body, x3]
    change (CombMap.phi (mapa C h.sepC) b).1.1 = _
    rw [phi1, kon, b1, hb, vek_kos hv hi.le]
  have p2 : body h.sepC x (j + 1) - body h.sepC x j = vek d := by
    rw [krok_body hv x2, k1, (a4 hv kb).1, vek_kos hv hi.le, neg_neg]
  have p3 : body h.sepC x (j + 1) = body h.sepC d i := by
    rw [← sub_add_cancel (body h.sepC x (j + 1)) (body h.sepC x j), p2, p1]; abel
  have p4 : body h.sepC d (i + 1) = body h.sepC d i + vek (CombMap.phi (mapa C h.sepC) b) := by rw [← f0]; abel
  refine ⟨j, x2, x1, by rw [e1, neg_neg, f0], k1, ?_, ?_, ?_, ?_⟩
  · rw [Osy.osa, Osy.osa, p2, f0, p1, e1, ← hb]; module
  · left; rw [f0, e1, neg_neg]
  · right; rw [p2, neg_neg]
  · rw [p3, p4, p1, e1]; abel
theorem pric_inj (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i i' : ℕ} (hi : i < pocetK h.sepC O d)
    (hi' : i' < pocetK h.sepC O d) (he : pric h.sepC O d i = pric h.sepC O d i') : i = i' := by
  obtain ⟨j, hj, -, -, -, -, S⟩ := pricny hv hi
  obtain ⟨j', hj', -, -, -, -, S'⟩ := pricny hv hi'
  rw [← he] at hj' S'
  exact (Pasy.nejvys_jeden (jp hv d) (jp hv _) hi hi' hj hj' S S').1
theorem dist_pric (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i < pocetK h.sepC O d) :
    dist (smer d) (smer (pric h.sepC O d i)) ≤ odch h.sepC (kos h.sepC d i) := by
  rw [pric, smer_druhy hv, ← smer_neg (vek_kos hv hi.le)]
  exact smer_krok hv (kosy_kos (h := h) hi)
theorem spolecny_sipka (hv : Vst A V I C h O) {d d' : {z // z ∈ contactDarts C}} {i i' : ℕ}
    (hi : i < pocetK h.sepC O d) (hi' : i' < pocetK h.sepC O d')
    (R : Pasy.Spolecny (body h.sepC d) (-vek d) (body h.sepC d') (-vek d') i i') :
    kos h.sepC d' i' = CombMap.phi (mapa C h.sepC) (kos h.sepC d i) ∨
      kos h.sepC d' i' = CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC)
        (CombMap.phi (mapa C h.sepC) (kos h.sepC d i))) := by
  have kb := kosy_kos (h := h) hi
  have kb' := kosy_kos (h := h) hi'
  have f0 := krok_body hv hi
  have f0' := krok_body hv hi'
  have d1 := (a4 hv kb).2.2
  have d2 := (a4 hv kb').2.2
  have v1 := vek_kos hv hi.le
  have v2 := vek_kos hv hi'.le
  have q := R.stred
  have s1 := R.s1
  have s2 := R.s2
  rw [← f0, v1] at d1
  rw [← f0', v2] at d2
  have b1 : (kos h.sepC d i).1.1 = body h.sepC d i := rfl
  have b1' : (kos h.sepC d' i').1.1 = body h.sepC d' i' := rfl
  have b2 : (kos h.sepC d i).1.2 = body h.sepC d i + -vek d := by rw [kon, b1, v1]
  have b2' : (kos h.sepC d' i').1.2 = body h.sepC d' i' + -vek d' := by rw [kon, b1', v2]
  have c2 : (CombMap.phi (mapa C h.sepC) (kos h.sepC d i)).1.2 = body h.sepC d (i + 1) + -vek d := by
    rw [kon, phi1, b2, ← f0]; abel
  have e1 : (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC)
      (CombMap.phi (mapa C h.sepC) (kos h.sepC d i)))).1.1 = body h.sepC d (i + 1) := by
    rw [phi1, kon, phi1, c2, (a4 hv kb).1, v1]; abel
  have e2 : (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC)
      (CombMap.phi (mapa C h.sepC) (kos h.sepC d i)))).1.2 = body h.sepC d i := by
    rw [← phi1 h.sepC, phi4 kb.2, b1]
  set P := body h.sepC d i
  set P1 := body h.sepC d (i + 1)
  set Q := body h.sepC d' i'
  set Q1 := body h.sepC d' (i' + 1)
  have q0 : ∀ j, P j + P1 j + (-vek d) j = Q j + Q1 j + (-vek d') j := fun j => by
    have := congrArg (fun w : ℝ² => w j) q; simpa using this
  rcases s1 with s1 | s1 <;> rcases s2 with s2 | s2
  · exfalso; rw [s1] at d1; rw [s2] at d2; simp only [det2] at d1 d2; linarith
  · left
    have a0 : ∀ j, P1 j - P j = (-vek d') j := fun j => by
      have := congrArg (fun w : ℝ² => w j) s1; simpa using this
    have a1 : ∀ j, Q1 j - Q j = -(-vek d) j := fun j => by
      have := congrArg (fun w : ℝ² => w j) s2; simpa using this
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [phi1, b1', b2]; ext j; rw [PiLp.add_apply]; linarith [q0 j, a0 j, a1 j]
    · rw [c2, b2']; ext j; rw [PiLp.add_apply, PiLp.add_apply]; linarith [q0 j, a0 j, a1 j]
  · right
    have a0 : ∀ j, P1 j - P j = -(-vek d') j := fun j => by
      have := congrArg (fun w : ℝ² => w j) s1; simpa using this
    have a1 : ∀ j, Q1 j - Q j = (-vek d) j := fun j => by
      have := congrArg (fun w : ℝ² => w j) s2; simpa using this
    refine Subtype.ext (Prod.ext ?_ ?_)
    · rw [e1, b1']; ext j; linarith [q0 j, a0 j, a1 j]
    · rw [e2, b2']; ext j; rw [PiLp.add_apply]; linarith [q0 j, a0 j, a1 j]
  · exfalso; rw [s1] at d1; rw [s2] at d2; simp only [det2, PiLp.neg_apply] at d1 d2; linarith
noncomputable def Vyj (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (y : ℝ)
    (d : {z // z ∈ contactDarts C}) : Finset {z // z ∈ contactDarts C} :=
  let J := (Finset.range (pocetK hsep O d)).filter fun i => y < odch hsep (kos hsep d i)
  J.image (pric hsep O d) ∪ J.image fun i => druhy hsep O (CombMap.phi (mapa C hsep) (CombMap.phi (mapa C hsep)
    (CombMap.phi (mapa C hsep) (kos hsep d i))))
theorem pocet_vyj (hv : Vst A V I C h O) {y T : ℝ} (hy : 0 < y) {d : {z // z ∈ contactDarts C}}
    (hT : soucetPasu h.sepC O d ≤ T) :
    (((Finset.range (pocetK h.sepC O d)).filter fun i => y < odch h.sepC (kos h.sepC d i)).card : ℝ) ≤ T / y := by
  rw [le_div_iff₀ hy, ← nsmul_eq_mul]
  refine (Finset.card_nsmul_le_sum _ (fun i => odch h.sepC (kos h.sepC d i)) y
    fun i hi => (Finset.mem_filter.mp hi).2.le).trans (le_trans ?_ hT)
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
    fun i hi _ => (odch_pos hv (kosy_kos (h := h) (Finset.mem_range.mp hi))).le
theorem card_vyj (hv : Vst A V I C h O) {y T : ℝ} (hy : 0 < y) {d : {z // z ∈ contactDarts C}}
    (hT : soucetPasu h.sepC O d ≤ T) : ((Vyj h.sepC O y d).card : ℝ) ≤ 2 * (T / y) := by
  have h1 := pocet_vyj hv hy hT
  have h2 : (Vyj h.sepC O y d).card ≤ _ := Finset.card_union_le _ _
  have h3 := h2.trans (Nat.add_le_add Finset.card_image_le Finset.card_image_le)
  have h4 : ((Vyj h.sepC O y d).card : ℝ) ≤ _ := Nat.cast_le.mpr h3
  push_cast at h4; linarith
theorem setkani (hv : Vst A V I C h O) {y : ℝ} (hy : 0 ≤ y) {d d' : {z // z ∈ contactDarts C}}
    (hd : Konec h.sepC O d) (hd' : Konec h.sepC O d') (hX : d' ∉ Vyj h.sepC O y d)
    (hz : ¬ Disjoint (Osy.Osa (body h.sepC d) (-vek d) (pocetK h.sepC O d))
      (Osy.Osa (body h.sepC d') (-vek d') (pocetK h.sepC O d'))) : dist (smer d) (smer d') ≤ y := by
  have h3 := h.a3h hv.tri hv.vne
  rcases eq_or_ne d' d with rfl | h1
  · rwa [dist_self]
  rcases eq_or_ne d' (druhy h.sepC O d) with rfl | h2
  · rwa [smer_druhy hv, dist_self]
  obtain ⟨i, hi, i', hi', R⟩ := Most.B7b hv.tri hv.vne.1 h3 (pas_pocetK d) (pas_pocetK d') (fun _ hi _ hi' =>
    ⟨fun e => h1 (stejna_hrana hv.vne.1 hd' hd hi' hi e),
      fun e => h2 (opacna_hrana hv.tri hv.vne.1 h3 hd hd' hi hi' e.symm)⟩) hz
  have kb := kosy_kos (h := h) hi
  have konec : ∀ t, Kosy h.sepC O t → kos h.sepC d' i' = t → d' = druhy h.sepC O t := fun t ht e => by
    obtain ⟨x1, x2, x3⟩ := pas_sipky hv ht
    refine stejna_hrana hv.vne.1 hd' x1 hi'.le x2.le ?_
    rw [x3, ← e]; rfl
  have hsm : dist (smer d) (smer (CombMap.phi (mapa C h.sepC) (kos h.sepC d i))) ≤ odch h.sepC (kos h.sepC d i) := by
    rw [← smer_neg (vek_kos hv hi.le)]; exact smer_krok hv kb
  rcases le_or_gt (odch h.sepC (kos h.sepC d i)) y with ho | ho
  · rcases spolecny_sipka hv hi hi' R with e | e
    · rw [konec _ (kosy_phi hv kb) e, smer_druhy hv]; exact hsm.trans ho
    · rw [konec _ (kosy_phi hv (kosy_phi hv (kosy_phi hv kb))) e, smer_druhy hv,
        smer_neg (a4 hv (kosy_phi hv kb)).1]
      exact hsm.trans ho
  · refine absurd ?_ hX
    have hJ : i ∈ (Finset.range (pocetK h.sepC O d)).filter fun i => y < odch h.sepC (kos h.sepC d i) :=
      Finset.mem_filter.mpr ⟨Finset.mem_range.mpr hi, ho⟩
    rcases spolecny_sipka hv hi hi' R with e | e
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨i, hJ, (konec _ (kosy_phi hv kb) e).symm⟩)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨i, hJ, (konec _ (kosy_phi hv (kosy_phi hv (kosy_phi hv kb))) e).symm⟩)
theorem pruchod (hv : Vst A V I C h O) {c : ℝ²} {r T W : ℝ} (hW : 0 < W) (hV : ∀ v ∈ V, r + 1 ≤ dist v c)
    {e : {z // z ∈ contactDarts C}} (he : Dobry h.sepC O c r T e) {m : ℕ} (hm : m ≤ pocetK h.sepC O e)
    (hy : dist (stred ((tau h.sepC)^[m] e)) c + W ≤ r) :
    W ≤ m ∧ (m : ℝ) + W ≤ pocetK h.sepC O e ∧ ∀ x, |x - ⟪body h.sepC e m, nor e⟫_ℝ| ≤ W / 2 →
      x ∈ Icc ⟪body h.sepC e 0, nor e⟫_ℝ ⟪body h.sepC e (pocetK h.sepC O e), nor e⟫_ℝ := by
  obtain ⟨-, -, h1, h2⟩ := he
  have far : ∀ d : {z // z ∈ contactDarts C}, (d ∉ O → r ≤ dist (stred d) c) → r ≤ dist (stred d) c := fun d hd => by
    by_cases hO : d ∈ O
    · have a : d.1.1 ∈ V := by rw [← hv.vne.2.1]; exact Finset.mem_image_of_mem _ hO
      have b := dist_triangle d.1.1 (stred d) c
      have a2 : dist d.1.1 (stred d) = 1 / 2 := by rw [stred, dist_left_midpoint, dist_vek]; norm_num
      linarith [hV _ a]
    · exact hd hO
  have f1 := far e h1
  have f2 := far _ h2
  have f3 : stred (druhy h.sepC O e) = stred ((tau h.sepC)^[pocetK h.sepC O e] e) := midpoint_comm _ _
  rw [f3] at f2
  have P := jp hv e
  have ds : ∀ i j, i ≤ pocetK h.sepC O e → j ≤ pocetK h.sepC O e →
      dist (stred ((tau h.sepC)^[i] e)) (stred ((tau h.sepC)^[j] e)) = ‖body h.sepC e j - body h.sepC e i‖ :=
    fun i j hi hj => by rw [stred_body hv hi, stred_body hv hj, dist_add_right, dist_comm, dist_eq_norm]
  have g1 : W ≤ ‖body h.sepC e m - body h.sepC e 0‖ := by
    rw [← ds 0 m (Nat.zero_le _) hm]
    have := dist_triangle (stred ((tau h.sepC)^[0] e)) (stred ((tau h.sepC)^[m] e)) c
    have f1' : r ≤ dist (stred ((tau h.sepC)^[0] e)) c := f1
    linarith
  have g2 : W ≤ ‖body h.sepC e (pocetK h.sepC O e) - body h.sepC e m‖ := by
    rw [← ds m _ hm le_rfl, dist_comm]
    have := dist_triangle (stred ((tau h.sepC)^[pocetK h.sepC O e] e)) (stred ((tau h.sepC)^[m] e)) c
    linarith
  have l1 := g1.trans (Pasy.delka P.krok (Nat.zero_le _) hm)
  have l2 := g2.trans (Pasy.delka P.krok hm le_rfl)
  rw [Nat.sub_zero] at l1
  rw [Nat.cast_sub hm] at l2
  have m0 : 0 < m := by exact_mod_cast hW.trans_le l1
  have m1 : m < pocetK h.sepC O e := by
    have : (m : ℝ) < pocetK h.sepC O e := by linarith
    exact_mod_cast this
  have k1 := Pasy.kuzel P.krok (fun i hi => P.slozka hi) m0 hm
  have k2 := Pasy.kuzel P.krok (fun i hi => P.slozka hi) m1 le_rfl
  rw [inner_sub_left] at k1 k2
  have h3 : (1 : ℝ) / 2 ≤ √3 / 2 := by
    have : (1 : ℝ) ≤ √3 := by rw [Real.one_le_sqrt]; norm_num
    linarith
  refine ⟨l1, by linarith, fun x hx => ?_⟩
  obtain ⟨x1, x2⟩ := abs_le.mp hx
  have a1 : W / 2 ≤ √3 / 2 * ‖body h.sepC e m - body h.sepC e 0‖ := by nlinarith
  have a2 : W / 2 ≤ √3 / 2 * ‖body h.sepC e (pocetK h.sepC O e) - body h.sepC e m‖ := by nlinarith
  exact ⟨by linarith, by linarith⟩
theorem najdi (hv : Vst A V I C h O) {c : ℝ²} {r T y : ℝ} (hT : 0 < T) (hy : 0 < y)
    {d : {z // z ∈ contactDarts C}} (hd : soucetPasu h.sepC O d ≤ T) (Y : Finset {z // z ∈ contactDarts C})
    (J : Finset ℕ) (hJ : ∀ i ∈ J, i < pocetK h.sepC O d)
    (hn : 2 * strany h.sepC O c r + (128 * diam (A : Set ℝ²) + 76) / T + Y.card + T / y < J.card) :
    ∃ i ∈ J, odch h.sepC (kos h.sepC d i) ≤ y ∧ Dobry h.sepC O c r T (pric h.sepC O d i) ∧ pric h.sepC O d i ∉ Y := by
  by_contra hno
  let B := Finset.univ.filter fun e => Konec h.sepC O e ∧ ¬ Dobry h.sepC O c r T e
  let J1 := (Finset.range (pocetK h.sepC O d)).filter fun i => y < odch h.sepC (kos h.sepC d i)
  let J2 := J.filter fun i => pric h.sepC O d i ∈ B ∪ Y
  have hsub : J ⊆ J1 ∪ J2 := fun i hi => by
    by_contra hh
    rw [Finset.mem_union, not_or] at hh
    have a : odch h.sepC (kos h.sepC d i) ≤ y := not_lt.mp fun hl =>
      hh.1 (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (hJ i hi), hl⟩)
    have b : pric h.sepC O d i ∉ B ∪ Y := fun hl => hh.2 (Finset.mem_filter.mpr ⟨hi, hl⟩)
    rw [Finset.mem_union, not_or] at b
    obtain ⟨j, -, k, -⟩ := pricny hv (hJ i hi)
    exact hno ⟨i, hi, a, by_contra fun hD => b.1 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, k, hD⟩), b.2⟩
  have c1 := pocet_vyj hv hy hd
  have c2 : J2.card ≤ (B ∪ Y).card := Finset.card_le_card_of_injOn (pric h.sepC O d)
    (fun i hi => (Finset.mem_filter.mp hi).2) fun i hi i' hi' e =>
      pric_inj hv (hJ i (Finset.mem_filter.mp hi).1) (hJ i' (Finset.mem_filter.mp hi').1) e
  have c3 : (B.card : ℝ) ≤ _ := spatne hv c r hT
  have c4 : (J.card : ℝ) ≤ J1.card + (B.card + Y.card) := by
    exact_mod_cast ((Finset.card_le_card hsub).trans (Finset.card_union_le _ _)).trans
      (Nat.add_le_add_left (c2.trans (Finset.card_union_le _ _)) _)
  have c5 : (J1.card : ℝ) ≤ T / y := c1
  linarith
end Kostra
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace BigOperators
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
variable {A V I C : Finset ℝ²} {h : Sit A V I C} {O : Finset {z // z ∈ contactDarts C}}
abbrev Ax (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C}) : Set ℝ² :=
  Osy.Osa (body hsep d) (-vek d) (pocetK hsep O d)
noncomputable abbrev bo (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (i : ℕ) (t : ℝ) : ℝ² :=
  Osy.osa (body hsep d) (-vek d) i t
theorem stred_stred (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i j : ℕ} (hij : i ≤ j)
    (hj : j ≤ pocetK h.sepC O d) :
    dist (stred ((tau h.sepC)^[i] d)) (stred ((tau h.sepC)^[j] d)) ≤ (j : ℝ) - i := by
  rw [stred_body hv (hij.trans hj), stred_body hv hj, dist_add_right, dist_comm, dist_eq_norm, ← Nat.cast_sub hij]
  exact Pasy.delka (jp hv d).krok hij hj
theorem bo_stred (hv : Vst A V I C h O) {d : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i < pocetK h.sepC O d)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : dist (bo h.sepC d i t) (stred ((tau h.sepC)^[i] d)) ≤ 1 := by
  rw [stred_body hv hi.le, dist_eq_norm]
  have : bo h.sepC d i t - (body h.sepC d i + (1 / 2 : ℝ) • -vek d) =
      t • (body h.sepC d (i + 1) - body h.sepC d i) := by simp only [bo, Osy.osa]; abel
  rw [this, norm_smul, (jp hv d).krok i hi, mul_one, norm_eq_abs, abs_of_nonneg ht.1]; exact ht.2
structure Okoli (h : Sit A V I C) (O : Finset {z // z ∈ contactDarts C}) (c z : ℝ²) (R T y u : ℝ) : Prop where
  hV : ∀ v ∈ V, R + 1 ≤ dist v c
  hz : dist z c + 1000 * u ≤ R
  hT : 0 < T
  hy : 0 < y
  hu : 10 ≤ u
  hb : 2 * strany h.sepC O c R + (128 * diam (A : Set ℝ²) + 76) / T + 4 * (T / y) + T / y < u / 2
theorem okno (hv : Vst A V I C h O) {c z : ℝ²} {R T y u : ℝ} (ok : Okoli h O c z R T y u)
    {e : {z // z ∈ contactDarts C}} (he : Dobry h.sepC O c R T e) {m : ℕ} (hm : m ≤ pocetK h.sepC O e)
    (hy : dist (stred ((tau h.sepC)^[m] e)) z ≤ 100 * u) :
    900 * u ≤ m ∧ (m : ℝ) + 900 * u ≤ pocetK h.sepC O e ∧ ∀ a x, dist a z ≤ 200 * u → |x - ⟪a, nor e⟫_ℝ| ≤ 100 * u →
      x ∈ Icc ⟪body h.sepC e 0, nor e⟫_ℝ ⟪body h.sepC e (pocetK h.sepC O e), nor e⟫_ℝ := by
  have hu := ok.hu
  have hz := ok.hz
  have t1 := dist_triangle (stred ((tau h.sepC)^[m] e)) z c
  obtain ⟨w1, w2, w3⟩ := pruchod hv (W := 900 * u) (by linarith) ok.hV he hm (by linarith)
  refine ⟨w1, w2, fun a x ha hx => w3 x ?_⟩
  have b1 : dist (stred ((tau h.sepC)^[m] e)) (body h.sepC e m) ≤ 1 / 2 := by
    rw [stred, body, dist_midpoint_right, dist_vek]; norm_num
  have b2 : dist a (body h.sepC e m) ≤ 300 * u + 1 / 2 := by
    have := dist_triangle4 a z (stred ((tau h.sepC)^[m] e)) (body h.sepC e m)
    rw [dist_comm z] at this; linarith
  have b3 : |⟪a, nor e⟫_ℝ - ⟪body h.sepC e m, nor e⟫_ℝ| ≤ dist a (body h.sepC e m) := by
    rw [← inner_sub_left, dist_eq_norm]
    have := abs_real_inner_le_norm (a - body h.sepC e m) (nor e)
    rwa [norma_nor', mul_one] at this
  have b4 := abs_sub_le x ⟪a, nor e⟫_ℝ ⟪body h.sepC e m, nor e⟫_ℝ
  linarith
theorem slozka_vys {a b n : ℝ²} (hn : ‖n‖ = 1) : |⟪a, n⟫_ℝ - ⟪b, n⟫_ℝ| ≤ dist a b := by
  rw [← inner_sub_left, dist_eq_norm]
  have := abs_real_inner_le_norm (a - b) n
  rwa [hn, mul_one] at this
theorem najdi2 (hv : Vst A V I C h O) {c z : ℝ²} {R T y u : ℝ} (ok : Okoli h O c z R T y u)
    {d a b : {z // z ∈ contactDarts C}} (hd : Dobry h.sepC O c R T d) (ha : Dobry h.sepC O c R T a)
    (hb : Dobry h.sepC O c R T b) (J : Finset ℕ) (hJ : ∀ i ∈ J, i < pocetK h.sepC O d) (hn : u / 2 ≤ J.card) :
    ∃ i ∈ J, odch h.sepC (kos h.sepC d i) ≤ y ∧ Dobry h.sepC O c R T (pric h.sepC O d i) ∧
      pric h.sepC O d i ∉ Vyj h.sepC O y a ∧ pric h.sepC O d i ∉ Vyj h.sepC O y b := by
  have c1 := card_vyj hv ok.hy ha.2.1
  have c2 := card_vyj hv ok.hy hb.2.1
  have c3 : (((Vyj h.sepC O y a ∪ Vyj h.sepC O y b).card : ℕ) : ℝ) ≤
      (Vyj h.sepC O y a).card + (Vyj h.sepC O y b).card := by exact_mod_cast Finset.card_union_le _ _
  obtain ⟨i, i1, i2, i3, i4⟩ := najdi hv (c := c) (r := R) ok.hT ok.hy hd.2.1
    (Vyj h.sepC O y a ∪ Vyj h.sepC O y b) J hJ (by linarith [ok.hb])
  rw [Finset.mem_union, not_or] at i4
  exact ⟨i, i1, i2, i3, i4⟩
set_option maxHeartbeats 1000000 in
theorem most_w (hv : Vst A V I C h O) {c z : ℝ²} {R T y u : ℝ} (ok : Okoli h O c z R T y u)
    {w s t : {z // z ∈ contactDarts C}} (hw : Dobry h.sepC O c R T w) (hs : Dobry h.sepC O c R T s)
    (ht : Dobry h.sepC O c R T t) {m : ℕ} (hm : m < pocetK h.sepC O w) (hoz : dist (bo h.sepC w m (1 / 2)) z ≤ 2 * u)
    {v : ℝ²} (v1 : 1 ≤ ‖v‖ ^ 2) (hvn : ‖v‖ ^ 2 ≤ 4 * ⟪nor w, v⟫_ℝ ^ 2)
    (H : ∀ S : Set ℝ², IsPreconnected S → bo h.sepC w m (1 / 2) ∈ S → (∀ y ∈ S, dist y z ≤ 200 * u) →
      Disjoint S (Ax h.sepC O s) → Disjoint S (Ax h.sepC O t) →
      ∀ y ∈ S, -(10 * u) ≤ ⟪y - bo h.sepC w m (1 / 2), v⟫_ℝ)
    (ws : Disjoint (Ax h.sepC O w) (Ax h.sepC O s)) (wt : Disjoint (Ax h.sepC O w) (Ax h.sepC O t)) :
    ∃ x : {z // z ∈ contactDarts C}, dist (smer w) (smer x) ≤ y ∧ (dist (smer s) (smer x) ≤ y ∨ dist (smer t) (smer x) ≤ y) := by
  have hu := ok.hu
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  set o := bo h.sepC w m (1 / 2) with ho
  have oA : o ∈ Ax h.sepC O w := ⟨m, hm, 1 / 2, h12, rfl⟩
  have os : dist o (stred ((tau h.sepC)^[m] w)) ≤ 1 := bo_stred hv hm h12
  have sz : dist (stred ((tau h.sepC)^[m] w)) z ≤ 100 * u := by
    have := dist_triangle_left (stred ((tau h.sepC)^[m] w)) z o; linarith
  obtain ⟨w1, w2, w3⟩ := okno hv ok hw hm.le sz
  have P := jp hv w
  have k0 : 0 < pocetK h.sepC O w := by omega
  obtain ⟨K1, K2, -⟩ := Kriz.kus P k0 oA (L := 50 * u) (by linarith) fun x hx =>
    w3 o x (by linarith) (abs_le.mpr ⟨by linarith [hx.1], by linarith [hx.2]⟩)
  set Kw := {y ∈ Osy.Osa (body h.sepC w) (-vek w) (pocetK h.sepC O w) |
    ⟪y, nor w⟫_ℝ ∈ Icc (⟪o, nor w⟫_ℝ - 50 * u) (⟪o, nor w⟫_ℝ + 50 * u)} with hKw
  have oK : o ∈ Kw := ⟨oA, by constructor <;> linarith⟩
  have Kz : ∀ y ∈ Kw, dist y z ≤ 200 * u := fun y hy => by
    have := K2 y hy.1 hy.2
    have := dist_triangle y o z; linarith
  have Ks : Disjoint Kw (Ax h.sepC O s) := ws.mono_left fun y hy => hy.1
  have Kt : Disjoint Kw (Ax h.sepC O t) := wt.mono_left fun y hy => hy.1
  have HK := H Kw K1 oK Kz Ks Kt
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈45 * u⌉₊ := ⟨_, rfl⟩
  have M1 : 45 * u ≤ M := by rw [hM]; exact Nat.le_ceil _
  have M2 : (M : ℝ) < 45 * u + 1 := by rw [hM]; exact Nat.ceil_lt_add_one (by linarith)
  have mM : M ≤ m := by have : (M : ℝ) ≤ m := by linarith
                        exact_mod_cast this
  have mk : m + 1 + M ≤ pocetK h.sepC O w := by
    have : (m : ℝ) + 1 + M ≤ pocetK h.sepC O w := by linarith
    exact_mod_cast this
  have blizko : ∀ i, m ≤ i + M → i ≤ m + M → ∀ t ∈ Icc (0 : ℝ) 1, dist (bo h.sepC w i t) o ≤ 48 * u := by
    intro i i1 i2 t ht
    have ik : i < pocetK h.sepC O w := by omega
    have a1 := bo_stred hv ik ht
    have a2 : dist (stred ((tau h.sepC)^[i] w)) (stred ((tau h.sepC)^[m] w)) ≤ M := by
      rcases le_total i m with q | q
      · have b : (m : ℝ) ≤ i + M := by exact_mod_cast i1
        linarith [stred_stred hv q hm.le]
      · have b : (i : ℝ) ≤ m + M := by exact_mod_cast i2
        rw [dist_comm]; linarith [stred_stred hv q ik.le]
    have a3 := dist_triangle4 (bo h.sepC w i t) (stred ((tau h.sepC)^[i] w)) (stred ((tau h.sepC)^[m] w)) o
    rw [dist_comm (stred ((tau h.sepC)^[m] w)) o] at a3; linarith
  obtain ⟨J, J1, J2, J3⟩ := Kriz.rameno P hvn mM mk (q := 10 * u) fun i i1 i2 t ht => by
    have a1 := blizko i i1 i2 t ht
    have a2 := abs_le.mp ((slozka_vys (norma_nor' w)).trans a1)
    exact HK _ ⟨⟨i, by omega, t, ht, rfl⟩, by linarith, by linarith⟩
  have J4 : u / 2 ≤ ((J.filter fun i => |⟪body h.sepC w (i + 1) - body h.sepC w i, v⟫_ℝ| ≤ 1 / 4).card : ℝ) := by
    have b1 := Finset.card_filter_add_card_filter_not (s := J)
      fun i => |⟪body h.sepC w (i + 1) - body h.sepC w i, v⟫_ℝ| ≤ 1 / 4
    have b2 : ((J.filter fun i => ¬ |⟪body h.sepC w (i + 1) - body h.sepC w i, v⟫_ℝ| ≤ 1 / 4).card : ℝ) * (1 / 4) ≤
        10 * u := by
      rw [← nsmul_eq_mul]
      refine (Finset.card_nsmul_le_sum _ (fun i => |⟪body h.sepC w (i + 1) - body h.sepC w i, v⟫_ℝ|) _
        fun i hi => (not_le.mp (Finset.mem_filter.mp hi).2).le).trans (le_trans ?_ J3)
      exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun i _ _ => abs_nonneg _
    rw [J1] at b1
    have b3 : (((J.filter fun i => |⟪body h.sepC w (i + 1) - body h.sepC w i, v⟫_ℝ| ≤ 1 / 4).card : ℕ) : ℝ) +
      ((J.filter fun i => ¬ |⟪body h.sepC w (i + 1) - body h.sepC w i, v⟫_ℝ| ≤ 1 / 4).card : ℕ) = M := by
      exact_mod_cast b1
    linarith
  obtain ⟨i, iJ, i2, i3, i4, i5⟩ := najdi2 hv ok hw hs ht _
    (fun i hi => (J2 i (Finset.mem_filter.mp hi).1).2.2.1) J4
  obtain ⟨iJ, i6⟩ := Finset.mem_filter.mp iJ
  obtain ⟨i7, i8, ik, i9⟩ := J2 i iJ
  obtain ⟨j, hj, xk, xe, -, xo, -⟩ := pricny hv ik
  refine ⟨pric h.sepC O w i, (dist_pric hv ik).trans i2, ?_⟩
  set x := pric h.sepC O w i
  by_contra hno
  rw [not_or] at hno
  have xs : Disjoint (Ax h.sepC O x) (Ax h.sepC O s) :=
    (not_not.mp fun hh => hno.1 (setkani hv ok.hy.le hs.1 xk i4 hh)).symm
  have xt : Disjoint (Ax h.sepC O x) (Ax h.sepC O t) :=
    (not_not.mp fun hh => hno.2 (setkani hv ok.hy.le ht.1 xk i5 hh)).symm
  set r := bo h.sepC w i (1 / 2) with hr
  have rx : bo h.sepC x j (1 / 2) = r := xo
  have rA : r ∈ Ax h.sepC O x := ⟨j, hj, 1 / 2, h12, rx.symm⟩
  have ro := blizko i i7 i8 (1 / 2) h12
  have rz : dist r z ≤ 50 * u := by have := dist_triangle r o z; linarith
  have rs := bo_stred hv hj h12
  rw [rx] at rs
  obtain ⟨-, -, x3⟩ := okno hv ok i3 hj.le (by
    have := dist_triangle_left (stred ((tau h.sepC)^[j] x)) z r; linarith)
  have hc : Icc (⟪r, nor x⟫_ℝ - 13 * u) (⟪r, nor x⟫_ℝ + 13 * u) ⊆ _ := fun q hq =>
    x3 r q (by linarith) (abs_le.mpr ⟨by linarith [hq.1], by linarith [hq.2]⟩)
  have kx : 0 < pocetK h.sepC O x := by omega
  obtain ⟨X1, X2, -⟩ := Kriz.kus (jp hv x) kx rA (L := 13 * u) (by linarith) hc
  obtain ⟨g, g1, g2, g3⟩ := Kriz.utek (jp hv x) kx rA v1 (by rw [xe]; exact i6) (L := 13 * u) (by linarith) hc
  have rK : r ∈ Kw := by
    have a2 := abs_le.mp ((slozka_vys (norma_nor' w)).trans ro)
    exact ⟨⟨i, ik, 1 / 2, h12, rfl⟩, by linarith, by linarith⟩
  have rX : r ∈ {y ∈ Osy.Osa (body h.sepC x) (-vek x) (pocetK h.sepC O x) |
      ⟪y, nor x⟫_ℝ ∈ Icc (⟪r, nor x⟫_ℝ - 13 * u) (⟪r, nor x⟫_ℝ + 13 * u)} :=
    ⟨rA, by constructor <;> linarith⟩
  have fin := H _ (IsPreconnected.union r rK rX K1 X1) (Or.inl oK)
    (by
      rintro q (hq | hq)
      · exact Kz q hq
      · have a1 := X2 q hq.1 hq.2
        have a2 := dist_triangle q r z; linarith)
    (Disjoint.union_left Ks (xs.mono_left fun q hq => hq.1))
    (Disjoint.union_left Kt (xt.mono_left fun q hq => hq.1)) g (Or.inr ⟨g1, g2⟩)
  have e1 : ⟪g - o, v⟫_ℝ = ⟪g - r, v⟫_ℝ + ⟪r - o, v⟫_ℝ := by rw [← inner_add_left]; congr 1; abel
  rw [e1] at fin
  linarith
set_option maxHeartbeats 1000000 in
theorem mistni_jadro (hv : Vst A V I C h O) {c z : ℝ²} {R T y u : ℝ} (ok : Okoli h O c z R T y u)
    {k s : {z // z ∈ contactDarts C}} {m : ℕ} (hm : m < pocetK h.sepC O k)
    (hod : odch h.sepC (kos h.sepC k m) ≤ y) (hoz : dist (bo h.sepC k m (1 / 2)) z ≤ 2 * u)
    (hk : Dobry h.sepC O c R T k) (hl : Dobry h.sepC O c R T (pric h.sepC O k m)) (hs : Dobry h.sepC O c R T s)
    (hsz : zasahne h.sepC O s z u) (sk : s ∉ Vyj h.sepC O y k) (sl : s ∉ Vyj h.sepC O y (pric h.sepC O k m)) :
    dist (smer s) (smer k) ≤ 4 * y := by
  have hu := ok.hu
  have hy := ok.hy
  have h12 : (1 / 2 : ℝ) ∈ Icc (0 : ℝ) 1 := by constructor <;> norm_num
  obtain ⟨j, hj, -, le, -, lo, -⟩ := pricny hv hm
  have kl := (dist_pric hv hm).trans hod
  set l := pric h.sepC O k m
  set o' := bo h.sepC k m (1 / 2) with ho'
  by_contra hno
  push Not at hno
  have zk : ∀ x : {z // z ∈ contactDarts C}, dist (smer x) (smer k) ≤ y ∨ dist (smer x) (smer l) ≤ y → dist (smer x) (smer k) ≤ 2 * y := by
    rintro x (hx | hx)
    · linarith
    · have := dist_triangle_right (smer x) (smer k) (smer l); linarith
  have dk : ∀ x : {z // z ∈ contactDarts C}, Konec h.sepC O x → x ∉ Vyj h.sepC O y k → x ∉ Vyj h.sepC O y l → 2 * y < dist (smer x) (smer k) →
      Disjoint (Ax h.sepC O k) (Ax h.sepC O x) ∧ Disjoint (Ax h.sepC O l) (Ax h.sepC O x) := by
    intro x xk x1 x2 x3
    constructor
    · by_contra hh
      have := setkani hv hy.le hk.1 xk x1 hh
      rw [dist_comm] at this
      exact absurd (zk x (Or.inl this)) (not_le.mpr x3)
    · by_contra hh
      have := setkani hv hy.le hl.1 xk x2 hh
      rw [dist_comm] at this
      exact absurd (zk x (Or.inr this)) (not_le.mpr x3)
  obtain ⟨ks, ls⟩ := dk s hs.1 sk sl (by linarith)
  obtain ⟨i₀, hi₀, hiz⟩ := hsz
  obtain ⟨s1, s2, s3⟩ := okno hv ok hs hi₀ (by linarith)
  obtain ⟨M, hM⟩ : ∃ M, M = ⌈u⌉₊ := ⟨_, rfl⟩
  have M1 : u ≤ M := by rw [hM]; exact Nat.le_ceil _
  have M2 : (M : ℝ) < u + 1 := by rw [hM]; exact Nat.ceil_lt_add_one (by linarith)
  have mk : i₀ + M ≤ pocetK h.sepC O s := by
    have : (i₀ : ℝ) + M ≤ pocetK h.sepC O s := by linarith
    exact_mod_cast this
  obtain ⟨i, iJ, i2, ht, tk, tl⟩ := najdi2 hv ok hs hk hl (Finset.Ico i₀ (i₀ + M))
    (fun i hi => (Finset.mem_Ico.mp hi).2.trans_le mk) (by rw [Nat.card_Ico, Nat.add_sub_cancel_left]; linarith)
  obtain ⟨i3, i4⟩ := Finset.mem_Ico.mp iJ
  have ik : i < pocetK h.sepC O s := i4.trans_le mk
  obtain ⟨j', hj', -, te, -, too, -⟩ := pricny hv ik
  have st := (dist_pric hv ik).trans i2
  set t := pric h.sepC O s i
  obtain ⟨kt, lt⟩ := dk t ht.1 tk tl (by
    have := dist_triangle (smer s) (smer t) (smer k); linarith)
  set o := bo h.sepC s i (1 / 2) with ho
  have oz : dist o z ≤ 3 * u := by
    have a1 := bo_stred hv ik h12
    have a2 := stred_stred hv i3 ik.le
    have a3 : (i : ℝ) < i₀ + M := by exact_mod_cast i4
    rw [dist_comm] at a2
    have a4 := dist_triangle4 o (stred ((tau h.sepC)^[i] s)) (stred ((tau h.sepC)^[i₀] s)) z
    linarith
  have hee : |⟪-vek s, -vek t⟫_ℝ| < 1 / 2 := by
    have a1 := (a4 hv (kosy_kos (h := h) ik)).2.1
    rwa [vek_kos hv ik.le, ← krok_body hv ik, ← te] at a1
  obtain ⟨-, -, t3⟩ := okno hv ok ht hj'.le (by
    have a1 := bo_stred hv hj' h12
    rw [show bo h.sepC t j' (1 / 2) = o from too] at a1
    have := dist_triangle_left (stred ((tau h.sepC)^[j'] t)) z o; linarith)
  obtain ⟨v, v1, v2, Hv⟩ := Kriz.dve_strany (jp hv s) (by omega) (jp hv t) (by omega) hee
    (o := o) ⟨i, ik, 1 / 2, h12, rfl⟩ ⟨j', hj', 1 / 2, h12, too.symm⟩ o'
  have H : ∀ S : Set ℝ², IsPreconnected S → o' ∈ S → (∀ y ∈ S, dist y z ≤ 200 * u) →
      Disjoint S (Ax h.sepC O s) → Disjoint S (Ax h.sepC O t) → ∀ y ∈ S, -(10 * u) ≤ ⟪y - o', v⟫_ℝ := by
    intro S S1 S2 S3 S4 S5 q hq
    have a1 := Hv S S1 S2 (fun q hq => ⟨s3 q _ (S3 q hq) (by rw [sub_self, abs_zero]; linarith),
      t3 q _ (S3 q hq) (by rw [sub_self, abs_zero]; linarith)⟩) S4 S5 q hq
    have a2 := abs_real_inner_le_norm (o - o') v
    have a3 : ‖o - o'‖ ≤ 5 * u := by
      rw [← dist_eq_norm]; have := dist_triangle_right o o' z; linarith
    have a4 := abs_le.mp (a2.trans (mul_le_mul a3 v2 (norm_nonneg _) (by linarith)))
    have a5 : ⟪q - o', v⟫_ℝ = ⟪q - o, v⟫_ℝ + ⟪o - o', v⟫_ℝ := by rw [← inner_add_left]; congr 1; abel
    rw [a5]; linarith
  have hnn : |⟪nor k, nor l⟫_ℝ| < 1 / 2 := by
    have a1 := (a4 hv (kosy_kos (h := h) hm)).2.1
    rw [vek_kos hv hm.le, ← krok_body hv hm, ← le, inner_neg_neg] at a1
    rwa [inner_nor_nor]
  have zaver : ∀ w : {z // z ∈ contactDarts C}, dist (smer k) (smer w) ≤ y → (∃ x : {z // z ∈ contactDarts C}, dist (smer w) (smer x) ≤ y ∧
      (dist (smer s) (smer x) ≤ y ∨ dist (smer t) (smer x) ≤ y)) → False := by
    rintro w kw ⟨x, wx, hx⟩
    have a1 : dist (smer s) (smer x) ≤ 2 * y := by
      rcases hx with hx | hx
      · linarith
      · have := dist_triangle (smer s) (smer t) (smer x); linarith
    have a2 := dist_triangle_right (smer s) (smer k) (smer x)
    have a3 := dist_triangle (smer k) (smer w) (smer x)
    linarith
  rcases Kriz.vyber (norma_nor' k) (norma_nor' l) hnn (v := v) with hvn | hvn
  · exact zaver k (by rw [dist_self]; exact hy.le) (most_w hv ok hk hs ht hm hoz v1 hvn H ks kt)
  · have e : bo h.sepC l j (1 / 2) = o' := lo
    rw [← e] at H hoz
    exact zaver l kl (most_w hv ok hl hs ht hj hoz v1 hvn H ls lt)
end Kostra
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace BigOperators
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Kostra
open Most
open scoped Classical
set_option maxHeartbeats 1000000 in
theorem J2_plati : J2 := by
  intro β₁ η κ σ hβ hβ1 hη hη1 hκ hκ1 hσd
  have hσ : 0 < σ := by rw [hσd]; positivity
  have hβσ : β₁ = 10 ^ 4 * σ := by rw [hσd]; ring
  have hση : 0 < σ * η := mul_pos hσ hη
  have hκσ : κ ≤ σ * η / 100 := by rw [hβσ] at hκ1; linarith
  have hσ1 : σ * η ≤ σ / 10 := by nlinarith
  obtain ⟨T, hTd⟩ : ∃ T, T = 1600 / (σ * η) := ⟨_, rfl⟩
  obtain ⟨y, hyd⟩ : ∃ y, y = σ * η / 40 := ⟨_, rfl⟩
  have hT : 0 < T := by rw [hTd]; positivity
  have hy : 0 < y := by rw [hyd]; positivity
  have hTσ : 128 / T = 8 / 100 * (σ * η) := by rw [hTd]; field_simp; norm_num
  obtain ⟨D₃, H1⟩ := J1 (N := 0) hβ hβ1 hσ hκ (by linarith) hy hT (by rw [hTσ]; linarith)
  obtain ⟨N, hN⟩ := exists_nat_ge (4 * (T / y))
  obtain ⟨Q, hQ⟩ : ∃ Q : ℝ, Q = 76 / T + 5 * (T / y) := ⟨_, rfl⟩
  refine ⟨N, β₁ / 2, by linarith, max D₃ (max (10 / σ) (3 * Q / σ)), ?_⟩
  intro A V I C h O hv D hD c hc hs hMa z hz
  obtain ⟨hD3, hD''⟩ := max_le_iff.mp hD
  obtain ⟨hDσ, hDQ⟩ := max_le_iff.mp hD''
  have hu : 10 ≤ σ * D := by rwa [div_le_iff₀' hσ] at hDσ
  have hQD : 3 * Q ≤ σ * D := by rwa [div_le_iff₀' hσ] at hDQ
  have hDp : 0 < D := lt_of_lt_of_le (by positivity) hDσ
  have hβD : β₁ * D = 10 ^ 4 * (σ * D) := by rw [hβσ]; ring
  have k0 := mul_le_mul_of_nonneg_right hσ1 hDp.le
  have k1 := mul_le_mul_of_nonneg_right hκσ hDp.le
  have hzR : dist z c + 1000 * (σ * D) ≤ (1 / 2 - β₁) * D := by linarith
  rw [← hTd, ← hyd]
  have ok : Okoli h O c z ((1 / 2 - β₁) * D) T y (σ * D) := by
    refine ⟨fun v hvv => ?_, hzR, hT, hy, hu, ?_⟩
    · have := (abs_le.mp (hc v hvv)).1; linarith
    · have e1 : (128 * diam (A : Set ℝ²) + 76) / T = 128 / T * D + 76 / T := by
        change (128 * D + 76) / T = _; ring
      rw [e1, hTσ]
      linarith
  obtain ⟨t, tk, tz, tod, kD, -, lD, -⟩ := H1 A V I C h O hv hD3 c hc hs hMa z (by linarith) ∅ le_rfl
  obtain ⟨-, m1, m2⟩ := pas_sipky hv tk
  set k := druhy h.sepC O t
  set m := pocetK h.sepC O t
  have mt : kos h.sepC k m = t := by rw [kos, m2]; rfl
  have lt : pric h.sepC O k m = druhy h.sepC O (CombMap.phi (mapa C h.sepC) t) := by rw [pric, mt]
  have oz : dist (bo h.sepC k m (1 / 2)) z ≤ 2 * (σ * D) := by
    have a1 := bo_stred hv m1 (t := 1 / 2) ⟨by norm_num, by norm_num⟩
    rw [m2] at a1
    have a2 := dist_stred (CombMap.alpha (mapa C h.sepC) t)
    have a3 : (CombMap.alpha (mapa C h.sepC) t).1.2 = t.1.1 := rfl
    rw [a3] at a2
    have a4 := dist_triangle4 (bo h.sepC k m (1 / 2)) (stred (CombMap.alpha (mapa C h.sepC) t)) t.1.1 z
    linarith
  rw [← lt] at lD
  refine ⟨smer k, Vyj h.sepC O y k ∪ Vyj h.sepC O y (pric h.sepC O k m), ?_, fun e he hez heX => ?_⟩
  · have c1 := card_vyj hv hy kD.2.1
    have c2 := card_vyj hv hy lD.2.1
    have c3 : (((Vyj h.sepC O y k ∪ Vyj h.sepC O y (pric h.sepC O k m)).card : ℕ) : ℝ) ≤
        (Vyj h.sepC O y k).card + (Vyj h.sepC O y (pric h.sepC O k m)).card := by
      exact_mod_cast Finset.card_union_le _ _
    exact_mod_cast (by linarith : (((Vyj h.sepC O y k ∪ Vyj h.sepC O y (pric h.sepC O k m)).card : ℕ) : ℝ) ≤ N)
  · rw [Finset.mem_union, not_or] at heX
    exact mistni_jadro hv ok m1 (by rw [mt]; exact tod) oz kD lD he hez heX.1 heX.2
theorem D4_plati : D4 := D4_z_J2 J2_plati
end Kostra
end
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H2_R2_H2_R1_H2_R1.H2 := by
  intro β₁ η κ a1 a2 a3 a4 a5 a6
  obtain ⟨δ, hδ, D₁, hD⟩ := Kostra.D4_plati β₁ η κ a1 a2 a3 a4 a5 a6
  refine ⟨δ, hδ, D₁, fun A V I C h O hv => ?_⟩
  have h0 : Most.Sit A V I C := by obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; exact ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  have hv0 : Kostra.Vst A V I C h0 O := by obtain ⟨c1, c2, c3, c4, c5⟩ := hv; exact ⟨c1, c2, c3, c4, c5⟩
  exact hD A V I C h0 O hv0
