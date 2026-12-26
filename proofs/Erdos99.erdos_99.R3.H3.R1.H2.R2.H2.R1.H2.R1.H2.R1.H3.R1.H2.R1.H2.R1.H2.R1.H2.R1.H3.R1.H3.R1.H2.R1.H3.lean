import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1
import Mathlib
-- Problem: Erdős Problem 99 (Step R3.H3.R1.H2.R2.H2.R1.H2.R1.H2.R1.H3.R1.H2.R1.H2.R1.H2.R1.H2.R1.H3.R1.H3.R1.H2.R1.H3)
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
theorem soucet_uhlu (p : ℝ²) (hp : ∃ q, (p, q) ∈ E) :
    ∑ d ∈ (Finset.univ : Finset {z // z ∈ E}).filter (fun d => d.1.1 = p), uhel hE d = 2 * π := by
  classical
  let M := NonCrossing.toCombMap hE
  let S := (Finset.univ : Finset {z // z ∈ E}).filter (fun d => d.1.1 = p)
  obtain ⟨q, hq⟩ := hp
  have hne : rawStar E p ≠ [] := List.ne_nil_of_mem (mem_rawStar.mpr ⟨hq, rfl⟩ : (p, q) ∈ rawStar E p)
  obtain ⟨hzE, hzp⟩ := mem_rawStar.mp (List.getLast_mem hne)
  let z : {z // z ∈ E} := ⟨(rawStar E p).getLast hne, hzE⟩
  have hperm : ∑ d ∈ S, dartArg (CombMap.sigma M d).1 = ∑ d ∈ S, dartArg d.1 := by
    refine Finset.sum_equiv (CombMap.sigma M) (fun d => ?_) fun _ _ => rfl
    simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, CombMap.sigma_fst M d]
  have hzS : z ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hzp⟩
  have hwrap : ∑ d ∈ S, (if dartArg (CombMap.sigma M d).1 ≤ dartArg d.1 then 2 * π else 0) = 2 * π := by
    have hiff : ∀ d ∈ S, (dartArg (CombMap.sigma M d).1 ≤ dartArg d.1 ↔ d = z) := by
      intro d hd
      have hdp : d.1.1 = p := (Finset.mem_filter.mp hd).2
      have hmem : d.1 ∈ rawStar E p := mem_rawStar.mpr ⟨d.2, hdp⟩
      have h := rawStar_wrap_iff hE hmem
      rw [sigma_val hE d, hdp, h]
      exact ⟨fun h => Subtype.ext h, fun h => congrArg Subtype.val h⟩
    rw [Finset.sum_congr rfl fun d hd => if_congr (hiff d hd) rfl rfl, Finset.sum_ite_eq' S z, if_pos hzS]
  change ∑ d ∈ S, (dartArg (CombMap.sigma M d).1 - dartArg d.1 + _) = _
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, hperm, sub_self, zero_add]
  exact hwrap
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
theorem spolecny (h : Pas hsep O d k) (h' : Pas hsep O d' k') {i i' : ℕ} (hi : i < k)
    (hi' : i' < k') (e : CombMap.alpha (mapa C hsep) ((tau hsep)^[i'] d') =
      CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))) :
    Pasy.Spolecny (fun i => ((tau hsep)^[i] d).1.2) (-vek d)
      (fun i => ((tau hsep)^[i] d').1.2) (-vek d') i i' := by
  have s1 := (krok_tau htri hO h3 (h i hi)).2
  have s2 := (krok_tau htri hO h3 (h' i' hi')).2
  have a := (A4 htri hO h3 (h i hi)).1
  have v1 := vek_tau htri hO h3 h hi.le
  have v2 := vek_tau htri hO h3 h' hi'.le
  have v2' := vek_alpha hsep ((tau hsep)^[i'] d')
  rw [← e] at s1 a
  rw [v2', v2] at s1
  rw [a, vek_alpha, v1, neg_neg] at s2
  rw [← Function.iterate_succ_apply' (tau hsep)] at s1 s2
  have q : ((tau hsep)^[i'] d').1.2 = ((tau hsep)^[i] d).1.1 := by
    have := phi1 hsep (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
    rw [← e] at this; exact this
  have q1 : ((tau hsep)^[i] d).1.1 = ((tau hsep)^[i] d).1.2 - vek d := by rw [← v1]; simp [vek]
  refine ⟨.inl s1, .inr (by rw [s2, neg_neg]), ?_⟩
  have r1 := sub_eq_iff_eq_add.mp s1
  have r2 := sub_eq_iff_eq_add.mp s2
  rw [r1, r2, q, q1]
  abel
theorem bez_opakovani (h : Pas hsep O d k) {i j : ℕ} (hi : i < k) (hj : j < k)
    (R : (CombMap.phi (mapa C hsep)).SameCycle (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d))) : i = j := by
  have P := jePas htri hO h3 h
  have ee : ⟪-vek d, -vek d⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, P.e1, one_pow]
  have kol : ∀ {a b : ℕ}, a < k → b < k → CombMap.alpha (mapa C hsep) ((tau hsep)^[b] d) ≠
      CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) ((tau hsep)^[a] d)) := by
    intro a b ha hb e
    have s := (spolecny htri hO h3 h h ha hb e).s1
    have u := P.uhel a ha
    rcases s with s | s <;> rw [s] at u
    · rw [ee] at u; norm_num at u
    · rw [inner_neg_left, ee] at u; norm_num at u
  rcases sousedni (h i hi).2 R with e | e | e | e
  · have := congrArg (fun x => x.1.1) e
    exact (P.injektivni hj.le hi.le this).symm
  · exact (kol hi hj e).elim
  · have a := (krok_tau htri hO h3 (h i hi)).1
    change CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d) = tau hsep ((tau hsep)^[i] d) at e
    rw [← e, vek_alpha, vek_tau htri hO h3 h hj.le, vek_tau htri hO h3 h hi.le] at a
    have : ⟪-vek d, -vek d⟫_ℝ = -1 := by
      nth_rw 1 [a]; rw [inner_neg_right, ← inner_neg_neg, ee]
    linarith
  · exact (kol hj hi e).elim
theorem B3 (h : Pas hsep O d k) (h' : Pas hsep O d' k')
    (ruzne : ∀ i < k, ∀ i' < k', (tau hsep)^[i'] d' ≠ (tau hsep)^[i] d ∧
      CombMap.alpha (mapa C hsep) ((tau hsep)^[i'] d') ≠ (tau hsep)^[i + 1] d)
    {i j i' j' : ℕ} (hi : i < k) (hj : j < k) (hi' : i' < k') (hj' : j' < k')
    (R : (CombMap.phi (mapa C hsep)).SameCycle (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[i'] d')))
    (Q : (CombMap.phi (mapa C hsep)).SameCycle (CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d))
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[j'] d'))) : i = j ∧ i' = j' := by
  have spol : ∀ {a a' : ℕ}, a < k → a' < k' → (CombMap.phi (mapa C hsep)).SameCycle
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[a] d))
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[a'] d')) →
      Pasy.Spolecny (fun i => ((tau hsep)^[i] d).1.2) (-vek d)
        (fun i => ((tau hsep)^[i] d').1.2) (-vek d') a a' := by
    intro a a' ha ha' S
    rcases sousedni (h a ha).2 S with e | e | e | e
    · exact ((ruzne a ha a' ha').1 ((CombMap.alpha (mapa C hsep)).injective e)).elim
    · exact spolecny htri hO h3 h h' ha ha' e
    · exact ((ruzne a ha a' ha').2 (by rw [Function.iterate_succ_apply']; exact e)).elim
    · have s := spolecny htri hO h3 h' h ha' ha e
      exact ⟨s.s2, s.s1, s.stred.symm⟩
  exact Pasy.nejvys_jeden (jePas htri hO h3 h) (jePas htri hO h3 h') hi hj hi' hj'
    (spol hi hi' R) (spol hj hj' Q)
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
theorem Vnejsi.card (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O) :
    O.card = V.card := by
  classical
  obtain ⟨-, hV, hl⟩ := hO
  rw [← hV]
  refine (Finset.card_image_of_injOn fun d hd e he hde => ?_).symm
  have hde : d.1.1 = e.1.1 := hde
  by_contra hne
  have h2 : d.1.2 ≠ e.1.2 := fun h => hne (Subtype.ext (Prod.ext hde h))
  have nd := ne_dart d
  have ne := ne_dart e
  have a := (hl d hd).2 e.1.2 (H1Planar.mem_contactDarts.mp e.2).2.1 (hde ▸ ne.symm) h2.symm
  have b := (hl e he).2 d.1.2 (H1Planar.mem_contactDarts.mp d.2).2.1 (hde ▸ nd.symm) h2
  rw [hde] at a
  rw [H1Planar.det2_skew] at a
  linarith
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
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
theorem phi_ve_stene (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    CombMap.phi (mapa C hsep) d ∈ f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  rw [H1Planar.mem_orbitOf_iff] at hd ⊢
  exact hd.trans ⟨1, by simp⟩
theorem notMem_O (hsep : Sep C) {f O : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep)))
    (hne : f ≠ O) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) : d ∉ O := by
  intro hdO
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  obtain ⟨y, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hO
  rw [H1Planar.mem_orbitOf_iff] at hd hdO
  exact hne ((H1Planar.orbitOf_eq_iff _).mpr (hd.trans hdO.symm))
theorem A3_roh (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    π / 3 < uh h.sepC (CombMap.alpha (mapa C h.sepC) d) ∧
      uh h.sepC (CombMap.alpha (mapa C h.sepC) d) ≤ π :=
  A3 h htri hO _ (notMem_O h.sepC hf hO.1 hne (phi_ve_stene h.sepC hf hd))
theorem A5_ctyri (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {f : Finset {z // z ∈ contactDarts C}} (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) :
    4 ≤ f.card := by
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  exact H1Planar.contact_face_card_ge_four (mapa C h.sepC) (by omega) h.connected htri hf
end Most
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf orbitCount CombMap CombMap.phi CombMap.alpha GraphConnected NonCrossing
  NonCrossing.toCombMap contactDarts dartArg dartGap dartGap_bounds det2
  CombMap.cornerIndex CombMap.faceTurn CombMap.cornerExcess CombMap.sum_cornerExcess
  NonCrossing.cornerExcess_eq_gap
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (rim_cycle_V)
namespace Most
variable {A V I C : Finset ℝ²}
theorem phi_fst (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    (CombMap.phi (mapa C hsep) d).1.1 = d.1.2 :=
  CombMap.sigma_fst (mapa C hsep) (CombMap.alpha (mapa C hsep) d)
theorem Vnejsi.inj (hsep : Sep C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V hsep O)
    {d e : {z // z ∈ contactDarts C}} (hd : d ∈ O) (he : e ∈ O) (h : d.1.1 = e.1.1) : d = e := by
  classical
  have hc : (O.image fun d => d.1.1).card = O.card := by rw [hO.2.1, hO.card]
  exact Finset.card_image_iff.mp hc hd he h
theorem excess (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    CombMap.cornerExcess (mapa C hsep) d = uh hsep (CombMap.alpha (mapa C hsep) d) - π :=
  NonCrossing.cornerExcess_eq_gap (H1Planar.contactDarts_nonCrossing hsep) d
theorem soucet_stran (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) (i : Fin 2) :
    ∑ d ∈ f, (d.1.2 i - d.1.1 i) = 0 := by
  have h : ∑ d ∈ f, (CombMap.phi (mapa C hsep) d).1.1 i = ∑ d ∈ f, d.1.1 i := by
    refine Finset.sum_equiv (CombMap.phi (mapa C hsep)) (fun d => ?_) fun _ _ => rfl
    obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
    simp only [H1Planar.mem_orbitOf_iff]
    exact Equiv.Perm.sameCycle_apply_right.symm
  rw [Finset.sum_sub_distrib, sub_eq_zero, ← h]
  exact Finset.sum_congr rfl fun d _ => by rw [phi_fst]
theorem primy_roh (hsep : Sep C) (d : {z // z ∈ contactDarts C})
    (h : uh hsep (CombMap.alpha (mapa C hsep) d) = π) (i : Fin 2) :
    let e := CombMap.phi (mapa C hsep) d
    e.1.2 i - e.1.1 i = d.1.2 i - d.1.1 i := by
  intro e
  have he : e.1.1 = d.1.2 := phi_fst hsep d
  have h1 := (H1Planar.mem_contactDarts.mp d.2).2.2
  have h2 := (H1Planar.mem_contactDarts.mp e.2).2.2
  rw [he] at h2 ⊢
  have h1' := (dist_comm _ _).trans h1
  have hu : uh hsep (CombMap.alpha (mapa C hsep) d) = dartGap (d.1.2, d.1.1) (d.1.2, e.1.2) := by
    change dartGap (d.1.2, d.1.1) e.1 = _
    rw [← dart_rep he]
  obtain ⟨c0, s0⟩ := souradnice h1'
  obtain ⟨c1, s1⟩ := souradnice h2
  rw [hu] at h
  have hc := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).1
  have hs := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).2
  rw [h, cos_pi, cos_sub] at hc
  rw [h, sin_pi, sin_sub] at hs
  have n0 := sin_sq_add_cos_sq (dartArg (d.1.2, d.1.1))
  have n1 := sin_sq_add_cos_sq (dartArg (d.1.2, e.1.2))
  rw [← c0, ← s0] at n0 hc hs
  rw [← c1, ← s1] at n1 hc hs
  fin_cases i
  · change e.1.2 0 - d.1.2 0 = d.1.2 0 - d.1.1 0
    linear_combination (-(d.1.1 0 - d.1.2 0)) * hc + (d.1.1 1 - d.1.2 1) * hs +
      (e.1.2 0 - d.1.2 0) * n0 * (-1)
  · change e.1.2 1 - d.1.2 1 = d.1.2 1 - d.1.1 1
    linear_combination (-(d.1.1 1 - d.1.2 1)) * hc - (d.1.1 0 - d.1.2 0) * hs +
      (e.1.2 1 - d.1.2 1) * n0 * (-1)
theorem turn_vnitrni (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    CombMap.faceTurn (mapa C h.sepC) f ≤ -1 := by
  have hs := CombMap.sum_cornerExcess (mapa C h.sepC) hf
  have hle : ∀ d ∈ f, CombMap.cornerExcess (mapa C h.sepC) d ≤ 0 := fun d hd => by
    rw [excess]; linarith [(A3_roh h htri hO hf hne hd).2]
  have h0 := Finset.sum_nonpos hle
  rw [hs] at h0
  have ht : CombMap.faceTurn (mapa C h.sepC) f ≤ 0 := by
    by_contra! hc
    have : (0 : ℝ) < CombMap.faceTurn (mapa C h.sepC) f := by exact_mod_cast hc
    nlinarith [pi_pos]
  rcases ht.lt_or_eq with ht | ht
  · omega
  exfalso
  rw [ht, Int.cast_zero, mul_zero] at hs
  have hz := (Finset.sum_eq_zero_iff_of_nonpos hle).mp hs
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  let φ := CombMap.phi (mapa C h.sepC)
  have hconst : ∀ i : Fin 2, ∀ n : ℕ, ((φ ^ n) x).1.2 i - ((φ ^ n) x).1.1 i = x.1.2 i - x.1.1 i := by
    intro i n
    induction n with
    | zero => rfl
    | succ n ih =>
      rw [pow_succ', Equiv.Perm.mul_apply, ← ih]
      refine primy_roh h.sepC _ ?_ i
      have := hz ((φ ^ n) x) ((H1Planar.mem_orbitOf_iff _).mpr ⟨n, by simp [φ]⟩)
      rw [excess] at this
      linarith
  have hx : ∀ i : Fin 2, x.1.2 i = x.1.1 i := by
    intro i
    have h1 := soucet_stran h.sepC hf i
    have h2 : ∀ d ∈ orbitOf (CombMap.phi (mapa C h.sepC)) x,
        d.1.2 i - d.1.1 i = x.1.2 i - x.1.1 i := by
      intro d hd
      obtain ⟨n, rfl⟩ := ((H1Planar.mem_orbitOf_iff _).mp hd).exists_nat_pow_eq
      exact hconst i n
    rw [Finset.sum_congr rfl h2] at h1
    rw [Finset.sum_const, smul_eq_zero] at h1
    rcases h1 with h1 | h1
    · have := A5_ctyri h htri hf; omega
    · linarith
  exact ne_dart x (by ext i; exact (hx i).symm)
theorem turn_vnejsi (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O) :
    CombMap.faceTurn (mapa C h.sepC) O ≤ 1 := by
  classical
  let M := mapa C h.sepC
  let ix := CombMap.cornerIndex M
  have key : ∀ d ∈ O, ix d ≤ 1 ∧ (1 ≤ ix d → 0 < dartArg d.1 ∧ 0 ≤ d.1.2 1 - d.1.1 1 ∧
      (CombMap.phi M d).1.2 1 - d.1.2 1 < 0 ∧
      ∀ x ∈ C, x ≠ d.1.2 → x ≠ d.1.1 → x 1 < d.1.2 1) := by
    intro d hd
    have hdef : ix d = (if dartArg (CombMap.phi M d).1 ≤ dartArg (CombMap.alpha M d).1 then 1 else 0) +
      (if 0 < dartArg d.1 then 1 else 0) - 1 := rfl
    refine ⟨by rw [hdef]; split_ifs <;> norm_num, fun h1 => ?_⟩
    let e := CombMap.phi M d
    have heO : e ∈ O := phi_ve_stene h.sepC hO.1 hd
    have he : e.1.1 = d.1.2 := CombMap.sigma_fst M (CombMap.alpha M d)
    have hix : ix d = 1 := le_antisymm (by rw [hdef]; split_ifs <;> norm_num) h1
    have hd0 : 0 < dartArg d.1 := by
      by_contra hc
      rw [hdef, if_neg hc] at hix
      split_ifs at hix <;> norm_num at hix
    have m1 := dartArg_mem d.1
    have m2 := dartArg_mem e.1
    have hle : uh h.sepC (CombMap.alpha M d) ≤ 2 * π := (dartGap_bounds _ _).2
    have hex := excess h.sepC d
    have hex2 : CombMap.cornerExcess M d = 2 * π * (ix d : ℝ) + (dartArg e.1 - dartArg d.1) := rfl
    rw [hix, Int.cast_one, mul_one] at hex2
    have n1 := (H1Planar.mem_contactDarts.mp d.2).2.2
    have n2 := (H1Planar.mem_contactDarts.mp e.2).2.2
    rw [he] at n2
    have s1 := (souradnice n1).2
    have s2 := (souradnice n2).2
    rw [← dart_rep he] at s2
    have hltπ : uh h.sepC (CombMap.alpha M d) < 2 * π := by
      refine lt_of_le_of_ne hle fun hh => ?_
      have ha : dartArg e.1 = dartArg (CombMap.alpha M d).1 := by
        have hh : dartGap (CombMap.alpha M d).1 e.1 = 2 * π := hh
        have m3 := dartArg_mem (CombMap.alpha M d).1
        unfold dartGap at hh
        split_ifs at hh <;> linarith [m2.1, m2.2, m3.1, m3.2]
      have hee : e = CombMap.alpha M d := by
        have hNC := H1Planar.contactDarts_nonCrossing h.sepC
        have q1 : (d.1.2, e.1.2) ∈ contactDarts C := by rw [← dart_rep he]; exact e.2
        have := H1Planar.NonCrossing.dartArg_inj hNC q1 (show (d.1.2, d.1.1) ∈ contactDarts C from (CombMap.alpha M d).2)
          (by rw [← dart_rep he]; exact ha)
        exact Subtype.ext (Prod.ext he this)
      have h4 := A5_ctyri h htri hO.1
      have h3 : 2 < V.card := by rw [← hO.card]; omega
      obtain ⟨x, hxV, hx⟩ := Finset.exists_mem_notMem_of_card_lt_card
        (lt_of_le_of_lt (Finset.card_le_two (a := d.1.1) (b := d.1.2)) h3)
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      have p1 := (hO.2.2 d hd).2 x (h.VC x hxV) hx.1 hx.2
      have p2 := (hO.2.2 e heO).2 x (h.VC x hxV) (by rw [he]; exact hx.2) (by rw [hee]; exact hx.1)
      rw [hee] at p2
      change 0 < det2 (d.1.1 - d.1.2) (x - d.1.2) at p2
      simp only [det2, PiLp.sub_apply] at p1 p2
      linarith
    have harg : dartArg e.1 < dartArg d.1 - π := by linarith
    have y1 : 0 ≤ d.1.2 1 - d.1.1 1 := by
      rw [s1]; exact sin_nonneg_of_nonneg_of_le_pi hd0.le m1.2
    have y2 : e.1.2 1 - d.1.2 1 < 0 := by
      rw [s2]; exact sin_neg_of_neg_of_neg_pi_lt (by linarith) m2.1
    refine ⟨hd0, y1, y2, fun x hx hx2 hx1 => ?_⟩
    by_cases hxe : x = e.1.2
    · rw [hxe]; linarith
    have p1 := (hO.2.2 d hd).2 x hx hx1 hx2
    have p2 := (hO.2.2 e heO).2 x hx (by rw [he]; exact hx2) hxe
    have p3 := (hO.2.2 d hd).2 e.1.2 (H1Planar.mem_contactDarts.mp e.2).2.1
      (fun hh => by
        have t := (hO.2.2 e heO).2 x hx (by rw [he]; exact hx2) hxe
        rw [hh, he] at t
        simp only [det2, PiLp.sub_apply] at t p1
        linarith)
      (fun hh => by rw [hh, dist_self] at n2; exact zero_ne_one n2)
    rw [he] at p2
    simp only [det2, PiLp.sub_apply] at p1 p2 p3
    generalize d.1.1 0 = a0 at *; generalize d.1.1 1 = a1 at *
    generalize d.1.2 0 = b0 at *; generalize d.1.2 1 = b1 at *
    generalize e.1.2 0 = c0 at *; generalize e.1.2 1 = c1 at *
    generalize x 0 = x0 at *; generalize x 1 = x1 at *
    by_contra! hxy
    have id : ((b0 - a0) * (c1 - a1) - (b1 - a1) * (c0 - a0)) * (x1 - b1) =
        -((c0 - b0) * (x1 - b1) - (c1 - b1) * (x0 - b0)) * (b1 - a1) +
        ((b0 - a0) * (x1 - a1) - (b1 - a1) * (x0 - a0)) * (c1 - b1) := by ring
    have := mul_nonneg p3.le (sub_nonneg.mpr hxy)
    have t1 := mul_nonneg p2.le y1
    have t2 := mul_pos_of_neg_of_neg (neg_neg_of_pos p1) y2
    linarith
  have hone : (O.filter fun d => 1 ≤ ix d).card ≤ 1 := by
    refine Finset.card_le_one.mpr fun d hd e he => ?_
    obtain ⟨hdO, hd⟩ := Finset.mem_filter.mp hd
    obtain ⟨heO, he⟩ := Finset.mem_filter.mp he
    obtain ⟨ad, yd, -, ld⟩ := (key d hdO).2 hd
    obtain ⟨ae, ye, -, le⟩ := (key e heO).2 he
    have cd := (H1Planar.mem_contactDarts.mp d.2).2.1
    have ce := (H1Planar.mem_contactDarts.mp e.2).2.1
    by_cases hp : d.1.2 = e.1.2
    · refine (CombMap.phi M).injective (hO.inj h.sepC (phi_ve_stene h.sepC hO.1 hdO) (phi_ve_stene h.sepC hO.1 heO) ?_)
      exact (CombMap.sigma_fst M (CombMap.alpha M d)).trans
        (hp.trans (CombMap.sigma_fst M (CombMap.alpha M e)).symm)
    exfalso
    have q1 : e.1.2 = d.1.1 := by
      by_contra hc
      have := ld _ ce (Ne.symm hp) hc
      by_cases hc' : d.1.2 = e.1.1
      · rw [← hc'] at ye; linarith
      · linarith [le _ cd hp hc']
    have q2 : d.1.2 = e.1.1 := by
      by_contra hc
      have := le _ cd hp hc
      rw [q1] at this; linarith
    rw [q1, ← q2] at ye
    have z : ∀ x : {z // z ∈ contactDarts C}, 0 < dartArg x.1 → x.1.2 1 - x.1.1 1 = 0 →
        x.1.2 0 - x.1.1 0 = -1 := by
      intro x hx hx0
      obtain ⟨c, s⟩ := souradnice (H1Planar.mem_contactDarts.mp x.2).2.2
      have m := dartArg_mem x.1
      rw [hx0] at s
      have : dartArg x.1 = π := by
        refine le_antisymm m.2 (not_lt.mp fun hlt => ?_)
        exact (sin_pos_of_pos_of_lt_pi hx hlt).ne s
      rw [c]
      change cos (dartArg x.1) = -1
      rw [this, cos_pi]
    have z1 := z d ad (by linarith)
    have z2 := z e ae (by rw [q1, ← q2]; linarith)
    rw [q1, ← q2] at z2
    linarith
  calc CombMap.faceTurn M O = ∑ d ∈ O, ix d := rfl
    _ ≤ ∑ d ∈ O, (if 1 ≤ ix d then 1 else 0) := Finset.sum_le_sum fun d hd => by
        have := (key d hd).1
        split_ifs <;> omega
    _ = ((O.filter fun d => 1 ≤ ix d).card : ℤ) := by rw [Finset.sum_ite]; simp
    _ ≤ 1 := by exact_mod_cast hone
theorem B6i (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    ∑ d ∈ f, (π - uh h.sepC (CombMap.alpha (mapa C h.sepC) d)) = 2 * π := by
  classical
  let M := mapa C h.sepC
  have h3 := (rim_cycle_V A V h.hV h.sep h.two_le h.ne h.deg).1
  have hc := h.card_C
  have hEu := H1Planar.contact_euler_input C h.sepC (by omega) h.connected
  dsimp only at hEu
  have hT := H1Planar.NonCrossing.sum_faceTurn (H1Planar.contactDarts_nonCrossing h.sepC)
    (by omega) h.connected
  dsimp only at hT
  change 2 * C.card + 2 * orbitCount (CombMap.phi M) = _ at hEu
  change 2 * (∑ g ∈ orbitsOf (CombMap.phi M), CombMap.faceTurn M g) = _ at hT
  have hO1 : O ∈ orbitsOf (CombMap.phi M) := hO.1
  rw [H1Planar.orbitCount_eq_card_orbitsOf, ← Finset.card_erase_add_one hO1] at hEu
  rw [← Finset.sum_erase_add _ _ hO1] at hT
  have hin : ∀ g ∈ (orbitsOf (CombMap.phi M)).erase O, CombMap.faceTurn M g + 1 ≤ 0 := fun g hg => by
    have := turn_vnitrni h htri hO (Finset.mem_of_mem_erase hg) (Finset.ne_of_mem_erase hg)
    change CombMap.faceTurn M g ≤ -1 at this
    omega
  have hout : CombMap.faceTurn M O ≤ 1 := turn_vnejsi h htri hO
  have hsum : ∑ g ∈ (orbitsOf (CombMap.phi M)).erase O, (CombMap.faceTurn M g + 1) = 0 := by
    refine le_antisymm (Finset.sum_nonpos hin) ?_
    rw [Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul, mul_one]
    omega
  have h1 := (Finset.sum_eq_zero_iff_of_nonpos hin).mp hsum f (Finset.mem_erase.mpr ⟨hne, hf⟩)
  have h2 := CombMap.sum_cornerExcess M hf
  rw [show CombMap.faceTurn M f = -1 by omega] at h2
  rw [Finset.sum_congr rfl fun d _ => excess h.sepC d] at h2
  push_cast at h2
  rw [Finset.sum_sub_distrib] at h2 ⊢
  linarith
end Most
end
section
open EuclideanGeometry
open scoped InnerProductSpace
structure IsStar {ι : Type*} [Fintype ι] (d : ι → ℝ²) : Prop where
  unit : ∀ i, ‖d i‖ = 1
  sum : ∑ i, d i = 0
  card : 5 ≤ Fintype.card ι
  gap : ∀ u : ℝ², ‖u‖ = 1 → ∃ i, 1 / 2 ≤ ⟪d i, u⟫_ℝ
end
section
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts dartArg dartGap det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {A V I C : Finset ℝ²}
theorem cyklus (hsep : Sep C) {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) :
    (CombMap.phi (mapa C hsep)).IsCycleOn (f : Set {z // z ∈ contactDarts C}) := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  refine ⟨(CombMap.phi (mapa C hsep)).bijOn fun y => ?_, fun y hy z hz => ?_⟩
  · simp only [Finset.mem_coe, H1Planar.mem_orbitOf_iff]
    exact Equiv.Perm.sameCycle_apply_right
  · rw [Finset.mem_coe, H1Planar.mem_orbitOf_iff] at hy hz
    exact hy.symm.trans hz
theorem soucet_cyklu {α : Type*} [DecidableEq α] {ψ : Equiv.Perm α} {f : Finset α}
    (h : ψ.IsCycleOn (f : Set α)) {a : α} (ha : a ∈ f) (g : α → ℝ) :
    ∑ k ∈ Finset.range f.card, g ((ψ ^ k) a) = ∑ x ∈ f, g x := by
  refine Finset.sum_nbij (fun k => (ψ ^ k) a) (fun k _ => ?_) (fun i hi j hj hij => ?_)
    (fun x hx => ?_) fun _ _ => rfl
  · exact (h.1.perm_pow k).mapsTo ha
  · have := (h.pow_apply_eq_pow_apply ha).mp hij
    exact Nat.ModEq.eq_of_lt_of_lt this (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · obtain ⟨n, hn, hx⟩ := h.exists_pow_eq ha hx
    exact ⟨n, Finset.mem_coe.mpr (Finset.mem_range.mpr hn), hx⟩
theorem smer (hsep : Sep C) (d : {z // z ∈ contactDarts C}) (t : ℝ)
    (hc : cos t = -((CombMap.phi (mapa C hsep) d).1.2 1 - (CombMap.phi (mapa C hsep) d).1.1 1))
    (hs : sin t = (CombMap.phi (mapa C hsep) d).1.2 0 - (CombMap.phi (mapa C hsep) d).1.1 0) :
    cos (t + (π - uh hsep (CombMap.alpha (mapa C hsep) d))) = -(d.1.2 1 - d.1.1 1) ∧
      sin (t + (π - uh hsep (CombMap.alpha (mapa C hsep) d))) = d.1.2 0 - d.1.1 0 := by
  let e := CombMap.phi (mapa C hsep) d
  have he : e.1.1 = d.1.2 := phi_fst hsep d
  have h1 := (H1Planar.mem_contactDarts.mp d.2).2.2
  have h2 := (H1Planar.mem_contactDarts.mp e.2).2.2
  rw [he] at h2
  have h1' := (dist_comm _ _).trans h1
  have hu : uh hsep (CombMap.alpha (mapa C hsep) d) = dartGap (d.1.2, d.1.1) (d.1.2, e.1.2) := by
    change dartGap (d.1.2, d.1.1) e.1 = _
    rw [← dart_rep he]
  change cos t = -(e.1.2 1 - e.1.1 1) at hc
  change sin t = e.1.2 0 - e.1.1 0 at hs
  rw [he] at hc hs
  obtain ⟨c0, s0⟩ := souradnice h1'
  obtain ⟨c1, s1⟩ := souradnice h2
  have gc := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).1
  have gs := (cos_gap (d.1.2, d.1.1) (d.1.2, e.1.2)).2
  rw [cos_sub] at gc
  rw [sin_sub] at gs
  have n1 := sin_sq_add_cos_sq (dartArg (d.1.2, e.1.2))
  rw [← hu] at gc gs
  rw [cos_add, sin_add, cos_pi_sub, sin_pi_sub, gc, gs, hc, hs]
  rw [← c0, ← s0, ← c1, ← s1]
  rw [← c1, ← s1] at n1
  constructor
  · linear_combination (d.1.1 1 - d.1.2 1) * n1
  · linear_combination (-(d.1.1 0 - d.1.2 0)) * n1
theorem A6_od (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    ∃ (e : ℕ → {z // z ∈ contactDarts C}) (θ : ℕ → ℝ),
      e 0 = d ∧ ((∀ n, e n ∈ f) ∧ e f.card = e 0) ∧ Set.InjOn e (Finset.range f.card) ∧ (∀ x ∈ f, ∃ n < f.card, e n = x) ∧
      (∀ n, CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n) ∧
      (∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0) ∧
      (∀ n, θ n ≤ θ (n + 1) ∧ θ (n + 1) - θ n < 2 * π / 3) ∧
      θ f.card = θ 0 + 2 * π ∧
      ∑ n ∈ Finset.range f.card, cos (θ n) = 0 ∧ ∑ n ∈ Finset.range f.card, sin (θ n) = 0 := by
  classical
  let φ := CombMap.phi (mapa C h.sepC)
  have hcyc : (φ⁻¹).IsCycleOn (f : Set {z // z ∈ contactDarts C}) := (cyklus h.sepC hf).inv
  let e : ℕ → {z // z ∈ contactDarts C} := fun n => (φ⁻¹ ^ n) d
  let g : {z // z ∈ contactDarts C} → ℝ := fun x =>
    π - uh h.sepC (CombMap.alpha (mapa C h.sepC) x)
  let θ : ℕ → ℝ := fun n => dartArg d.1 + π / 2 + ∑ k ∈ Finset.range n, g (e (k + 1))
  have hef : ∀ n, e n ∈ f := fun n => (hcyc.1.perm_pow n).mapsTo hd
  have hφ : ∀ n, φ (e (n + 1)) = e n := by
    intro n
    change φ ((φ⁻¹ ^ (n + 1)) d) = _
    rw [pow_succ', Equiv.Perm.mul_apply]; exact Equiv.apply_symm_apply φ _
  have hθ : ∀ n, θ (n + 1) = θ n + g (e (n + 1)) := fun n => by
    change _ + ∑ k ∈ Finset.range (n + 1), _ = _
    rw [Finset.sum_range_succ, ← add_assoc]
  have hdir : ∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0 := by
    intro n
    induction n with
    | zero =>
      obtain ⟨c, s⟩ := souradnice (H1Planar.mem_contactDarts.mp d.2).2.2
      change cos (dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, _) = -(d.1.2 1 - d.1.1 1) ∧
        sin (dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, _) = d.1.2 0 - d.1.1 0
      rw [Finset.sum_range_zero, add_zero, cos_add_pi_div_two, sin_add_pi_div_two, c, s]
      exact ⟨rfl, rfl⟩
    | succ n ih =>
      rw [hθ]
      refine smer h.sepC (e (n + 1)) (θ n) ?_ ?_
      · rw [show CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n from hφ n]; exact ih.1
      · rw [show CombMap.phi (mapa C h.sepC) (e (n + 1)) = e n from hφ n]; exact ih.2
  refine ⟨e, θ, rfl, ⟨hef, hcyc.pow_card_apply hd⟩, ?_, ?_, hφ, hdir, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj hij
    exact Nat.ModEq.eq_of_lt_of_lt ((hcyc.pow_apply_eq_pow_apply hd).mp hij)
      (Finset.mem_range.mp hi) (Finset.mem_range.mp hj)
  · intro x hx
    exact hcyc.exists_pow_eq hd hx
  · intro n
    have := A3_roh h htri hO hf hne (hef (n + 1))
    have hg : θ (n + 1) = θ n + (π - uh h.sepC (CombMap.alpha (mapa C h.sepC) (e (n + 1)))) := hθ n
    constructor <;> linarith [this.1, this.2]
  · have h1 := soucet_cyklu hcyc (hef 1) g
    have h2 : ∑ x ∈ f, g x = 2 * π := B6i h htri hO hf hne
    have h3 : ∀ k, (φ⁻¹ ^ k) (e 1) = e (k + 1) := fun k => by
      change (φ⁻¹ ^ k) ((φ⁻¹ ^ 1) d) = (φ⁻¹ ^ (k + 1)) d
      rw [pow_add, Equiv.Perm.mul_apply]
    simp only [h3] at h1
    change dartArg d.1 + π / 2 + ∑ k ∈ Finset.range f.card, g (e (k + 1)) =
      dartArg d.1 + π / 2 + ∑ k ∈ Finset.range 0, g (e (k + 1)) + 2 * π
    rw [h1, h2, Finset.sum_range_zero, add_zero]
  · rw [Finset.sum_congr rfl fun n _ => (hdir n).1, Finset.sum_neg_distrib, neg_eq_zero]
    exact (soucet_cyklu hcyc hd fun x => x.1.2 1 - x.1.1 1).trans (soucet_stran h.sepC hf 1)
  · rw [Finset.sum_congr rfl fun n _ => (hdir n).2]
    exact (soucet_cyklu hcyc hd fun x => x.1.2 0 - x.1.1 0).trans (soucet_stran h.sepC hf 0)
theorem A6 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) :
    ∃ (e : ℕ → {z // z ∈ contactDarts C}) (θ : ℕ → ℝ),
      (∀ n, e n ∈ f) ∧ Set.InjOn e (Finset.range f.card) ∧ (∀ x ∈ f, ∃ n < f.card, e n = x) ∧
      (∀ n, cos (θ n) = -((e n).1.2 1 - (e n).1.1 1) ∧ sin (θ n) = (e n).1.2 0 - (e n).1.1 0) ∧
      (∀ n, θ n ≤ θ (n + 1) ∧ θ (n + 1) - θ n < 2 * π / 3) ∧
      θ f.card = θ 0 + 2 * π ∧
      ∑ n ∈ Finset.range f.card, cos (θ n) = 0 ∧ ∑ n ∈ Finset.range f.card, sin (θ n) = 0 := by
  obtain ⟨d, hd⟩ : f.Nonempty := Finset.card_pos.mp (by have := A5_ctyri h htri hf; omega)
  obtain ⟨e, θ, -, h1, h2, h3, -, h4⟩ := A6_od h htri hO hf hne hd
  exact ⟨e, θ, h1.1, h2, h3, h4⟩
theorem A6_hvezda (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) (h5 : 5 ≤ f.card) :
    IsStar (fun d : f => (!₂[-(d.1.1.2 1 - d.1.1.1 1), d.1.1.2 0 - d.1.1.1 0] : ℝ²)) := by
  obtain ⟨e, θ, h1, -, -, h4, hstep, h6, -, -⟩ := A6 h htri hO hf hne
  refine ⟨fun d => ?_, ?_, by simpa using h5, fun u hu => ?_⟩
  · have := (H1Planar.mem_contactDarts.mp d.1.2).2.2
    obtain ⟨c, s⟩ := souradnice this
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]
    simp only [Real.norm_eq_abs, sq_abs]
    change (-(d.1.1.2 1 - d.1.1.1 1)) ^ 2 + (d.1.1.2 0 - d.1.1.1 0) ^ 2 = 1
    rw [c, s, neg_sq]; exact sin_sq_add_cos_sq _
  · rw [Finset.sum_coe_sort f (fun d => (!₂[-(d.1.2 1 - d.1.1 1), d.1.2 0 - d.1.1 0] : ℝ²))]
    have s0 := soucet_stran h.sepC hf 0
    have s1 := soucet_stran h.sepC hf 1
    ext i
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    fin_cases i
    · change ∑ d ∈ f, -(d.1.2 1 - d.1.1 1) = 0
      rw [Finset.sum_neg_distrib, s1, neg_zero]
    · exact s0
  · have hu2 : u 0 ^ 2 + u 1 ^ 2 = 1 := by
      rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two] at hu
      simpa using hu
    let z : ℂ := ⟨u 0, u 1⟩
    have hz : ‖z‖ = 1 := by
      rw [Complex.norm_def, Complex.normSq_mk, Real.sqrt_eq_one]; linarith
    let t := toIcoMod two_pi_pos (θ 0) z.arg
    have ht := toIcoMod_mem_Ico two_pi_pos (θ 0) z.arg
    have htz : t = z.arg - toIcoDiv two_pi_pos (θ 0) z.arg • (2 * π) := rfl
    have hct : cos t = u 0 := by
      have := Complex.norm_mul_cos_arg z
      rw [hz, one_mul] at this
      rw [htz, zsmul_eq_mul, cos_sub_int_mul_two_pi]; exact this
    have hst : sin t = u 1 := by
      have := Complex.norm_mul_sin_arg z
      rw [hz, one_mul] at this
      rw [htz, zsmul_eq_mul, sin_sub_int_mul_two_pi]; exact this
    have hin : ∀ n, ⟪(!₂[-((e n).1.2 1 - (e n).1.1 1), (e n).1.2 0 - (e n).1.1 0] : ℝ²), u⟫_ℝ =
        cos (θ n - t) := by
      intro n
      rw [cos_sub, (h4 n).1, (h4 n).2, hct, hst]
      simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
    have hex : ∃ n, t < θ n := ⟨f.card, by rw [h6]; exact ht.2⟩
    have hsp := Nat.find_spec hex
    have hmin := fun k => Nat.find_min hex (m := k)
    set N := Nat.find hex
    have hN : N ≠ 0 := by intro h0; rw [h0] at hsp; exact not_lt.mpr ht.1 hsp
    obtain ⟨n, hn⟩ := Nat.exists_eq_succ_of_ne_zero hN
    have hlo : θ n ≤ t := not_lt.mp (hmin n (by omega))
    rw [hn] at hsp
    have hgap := (hstep n).2
    have hthird : ∀ k, |θ k - t| ≤ π / 3 → 1 / 2 ≤ cos (θ k - t) := by
      intro k hk
      rw [← cos_abs, ← cos_pi_div_three]
      exact cos_le_cos_of_nonneg_of_le_pi (abs_nonneg _) (by linarith [pi_pos]) hk
    rcases le_or_gt (t - θ n) (π / 3) with hc | hc
    · refine ⟨⟨e n, h1 n⟩, ?_⟩
      change 1 / 2 ≤ ⟪(!₂[-((e n).1.2 1 - (e n).1.1 1), (e n).1.2 0 - (e n).1.1 0] : ℝ²), u⟫_ℝ
      rw [hin]
      exact hthird n (abs_le.mpr ⟨by linarith, by linarith [pi_pos]⟩)
    · refine ⟨⟨e (n + 1), h1 _⟩, ?_⟩
      change 1 / 2 ≤ ⟪(!₂[-((e (n + 1)).1.2 1 - (e (n + 1)).1.1 1),
        (e (n + 1)).1.2 0 - (e (n + 1)).1.1 0] : ℝ²), u⟫_ℝ
      rw [hin]
      have hsp : t < θ (n + 1) := hsp
      exact hthird (n + 1) (abs_le.mpr ⟨by linarith [pi_pos], by linarith⟩)
end Most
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
noncomputable def exc : ℤ := ∑ f ∈ (orbitsOf (CombMap.phi (mapa C hsep))).erase O, ((f.card : ℤ) - 4)
noncomputable def hvezdy : Finset (Finset {z // z ∈ contactDarts C}) :=
  ((orbitsOf (CombMap.phi (mapa C hsep))).erase O).filter fun f => 5 ≤ f.card
noncomputable def stred (d : {z // z ∈ contactDarts C}) : ℝ² := midpoint ℝ d.1.1 d.1.2
noncomputable def strany (c : ℝ²) (r : ℝ) : ℕ :=
  (Finset.univ.filter fun d => Konec hsep O d ∧ d ∉ O ∧ dist (stred d) c < r).card
end Pojmy
def Blizko (V : Finset ℝ²) (D δ : ℝ) (c : ℝ²) : Prop := ∀ v ∈ V, |dist v c - D / 2| ≤ δ * D
def D5 : Prop := ∀ ε β₁ z : ℝ, 0 < ε → ε ≤ 1 / 100 → 0 < β₁ → β₁ ≤ 1 / 100 → 0 < z →
  ∃ δ > 0, ∃ D₁ : ℝ, ∀ A V I C (h : Sit A V I C) O, Vst A V I C h O →
  let D := diam (A : Set ℝ²)
  D₁ ≤ D → ∀ c, Blizko V D δ c → exc h.sepC O < 2 * V.card →
  ∃ β, 0 < β ∧ β ≤ ε ^ 3 * β₁ ∧
    (V.card : ℝ) - exc h.sepC O ≤ (480 * ε + z) * D - strany h.sepC O c ((1 / 2 - β) * D) / 5
end Kostra
end
section
open Set Metric EuclideanGeometry MeasureTheory
open scoped InnerProductSpace ENNReal
namespace Pocty
def Rozestup (A : Finset ℝ²) : Prop := ∀ p ∈ A, ∀ q ∈ A, p ≠ q → 1 ≤ dist p q
theorem Rozestup.mono {A B : Finset ℝ²} (h : Rozestup A) (s : B ⊆ A) : Rozestup B :=
  fun p hp q hq => h p (s hp) q (s hq)
theorem dist_sq (x y : ℝ²) : dist x y ^ 2 = (x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg fun i _ => sq_nonneg _),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
theorem obsah {A : Finset ℝ²} (hA : Rozestup A) {S : Set ℝ²} {m : ℝ} (hm : 0 ≤ m)
    (hS : ∀ x ∈ A, ball x (1 / 2) ⊆ S) (hv : volume S ≤ ENNReal.ofReal m) :
    A.card * (Real.pi / 4) ≤ m := by
  have hd : (A : Set ℝ²).PairwiseDisjoint fun x => ball x (1 / 2 : ℝ) := fun x hx y hy hne =>
    ball_disjoint_ball (by have := hA x hx y hy hne; linarith)
  have h1 : volume (⋃ x ∈ A, ball x (1 / 2 : ℝ)) = ENNReal.ofReal (A.card * (Real.pi / 4)) := by
    rw [measure_biUnion_finset hd fun _ _ => measurableSet_ball]
    simp only [EuclideanSpace.volume_ball_fin_two, Finset.sum_const, nsmul_eq_mul]
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ← ENNReal.ofReal_pow (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
    congr 2
    ring
  have h2 := (measure_mono (μ := volume) (iUnion₂_subset hS)).trans hv
  rw [h1] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hm).mp h2
theorem pocet_obdelnik {A : Finset ℝ²} (hA : Rozestup A) {a b c d : ℝ} (hab : a ≤ b) (hcd : c ≤ d)
    (h : ∀ x ∈ A, (a ≤ x 0 ∧ x 0 ≤ b) ∧ c ≤ x 1 ∧ x 1 ≤ d) :
    A.card * (Real.pi / 4) ≤ (b - a + 1) * (d - c + 1) := by
  refine obsah hA (S := WithLp.ofLp ⁻¹' (Icc ![a - 1 / 2, c - 1 / 2] ![b + 1 / 2, d + 1 / 2]))
    (by nlinarith) (fun x hx y hy => ?_) ?_
  · have hy' := mem_ball.mp hy
    have e := dist_sq y x
    have hn := dist_nonneg (x := y) (y := x)
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := h x hx
    have u0 := abs_le.mp (abs_le_of_sq_le_sq (a := y 0 - x 0) (b := 1 / 2) (by nlinarith) (by norm_num))
    have u1 := abs_le.mp (abs_le_of_sq_le_sq (a := y 1 - x 1) (b := 1 / 2) (by nlinarith) (by norm_num))
    refine ⟨fun i => ?_, fun i => ?_⟩ <;> fin_cases i <;> simp <;> linarith
  · rw [(PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
      Real.volume_Icc_pi, Fin.prod_univ_two, ← ENNReal.ofReal_mul (by simp; linarith)]
    refine ENNReal.ofReal_le_ofReal (le_of_eq ?_)
    simp; ring
theorem pocet_usecka {A : Finset ℝ²} (hA : Rozestup A) (p q : ℝ²) {r : ℝ} (hr : 0 ≤ r)
    (h : ∀ x ∈ A, ∃ y ∈ segment ℝ p q, dist x y ≤ r) :
    (A.card : ℝ) ≤ 4 / 3 * (2 * r + 1) * (dist p q + 2 * r + 1) := by
  classical
  obtain ⟨u, v, huv, h0, h1⟩ : ∃ u v : ℝ, u ^ 2 + v ^ 2 = 1 ∧ q 0 - p 0 = dist p q * u ∧
      q 1 - p 1 = dist p q * v := by
    have e := dist_sq p q
    rcases eq_or_ne p q with rfl | hne
    · exact ⟨1, 0, by norm_num, by simp, by simp⟩
    · have hd := dist_pos.mpr hne
      refine ⟨(q 0 - p 0) / dist p q, (q 1 - p 1) / dist p q, ?_, by field_simp, by field_simp⟩
      field_simp
      linarith
  set l := dist p q with hl
  have hl0 : 0 ≤ l := dist_nonneg
  let f : ℝ² → ℝ² := fun x => !₂[u * (x 0 - p 0) + v * (x 1 - p 1), u * (x 1 - p 1) - v * (x 0 - p 0)]
  have f0 : ∀ x, f x 0 = u * (x 0 - p 0) + v * (x 1 - p 1) := fun _ => rfl
  have f1 : ∀ x, f x 1 = u * (x 1 - p 1) - v * (x 0 - p 0) := fun _ => rfl
  have hf : ∀ x y, dist (f x) (f y) = dist x y := fun x y => by
    rw [← sq_eq_sq₀ dist_nonneg dist_nonneg, dist_sq, dist_sq, f0, f0, f1, f1]
    linear_combination ((x 0 - y 0) ^ 2 + (x 1 - y 1) ^ 2) * huv
  have hi : Function.Injective f := fun x y e => dist_eq_zero.mp (by rw [← hf, e, dist_self])
  have hB : Rozestup (A.image f) := by
    intro x hx y hy hne
    obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨y, hy', rfl⟩ := Finset.mem_image.mp hy
    rw [hf]; exact hA x hx' y hy' fun e => hne (e ▸ rfl)
  have key := pocet_obdelnik hB (a := -r) (b := l + r) (c := -r) (d := r) (by linarith)
    (by linarith) (by
      intro x hx
      obtain ⟨x, hx', rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨y, hy, hxy⟩ := h x hx'
      rw [segment_eq_image'] at hy
      obtain ⟨t, ⟨t0, t1⟩, rfl⟩ := hy
      have e := dist_sq (f x) (f (p + t • (q - p)))
      rw [hf] at e
      have g0 : f (p + t • (q - p)) 0 = t * l := by
        rw [f0]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h0, h1]
        linear_combination t * l * huv
      have g1 : f (p + t • (q - p)) 1 = 0 := by
        rw [f1]; simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul, h0, h1]
        ring
      rw [g0, g1] at e
      have hn := dist_nonneg (x := x) (y := p + t • (q - p))
      have a0 := abs_le.mp (abs_le_of_sq_le_sq (a := f x 0 - t * l) (b := r) (by nlinarith) hr)
      have a1 := abs_le.mp (abs_le_of_sq_le_sq (a := f x 1 - 0) (b := r) (by nlinarith) hr)
      have : 0 ≤ t * l := mul_nonneg t0 hl0
      have : t * l ≤ l := mul_le_of_le_one_left hl0 t1
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith)
  rw [Finset.card_image_of_injective _ hi] at key
  have hp := Real.pi_gt_three
  have : (0 : ℝ) ≤ A.card := Nat.cast_nonneg _
  nlinarith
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
def Potka (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (d : {z // z ∈ contactDarts C})
    (K : Set ℝ²) : Prop :=
  ∃ i < pocetK hsep O d, ∃ x ∈ K, x ∈ obal hsep (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] d))
noncomputable def okoli (C : Finset ℝ²) (K : Set ℝ²) : Finset ℝ² :=
  open Classical in C.filter fun p => ∃ x ∈ K, dist p x ≤ 1
theorem mem_okoli {K : Set ℝ²} {p : ℝ²} : p ∈ okoli C K ↔ p ∈ C ∧ ∃ x ∈ K, dist p x ≤ 1 := by
  classical exact Finset.mem_filter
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
theorem stupen (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    (hsep : Sep C) (p : ℝ²) :
    ((Finset.univ : Finset {z // z ∈ contactDarts C}).filter fun d => d.1.1 = p).card ≤ 5 := by
  by_cases hp : ∃ q, (p, q) ∈ contactDarts C
  · have h := soucet_uhlu (H1Planar.contactDarts_nonCrossing hsep) p hp
    have h2 := Finset.card_nsmul_le_sum
      ((Finset.univ : Finset {z // z ∈ contactDarts C}).filter fun d => d.1.1 = p)
      (uh hsep) (π / 3) fun d _ => (A3_dolni hsep htri d).le
    obtain ⟨q, hq⟩ := hp
    have h3 := Finset.sum_lt_sum_of_nonempty
      (s := (Finset.univ : Finset {z // z ∈ contactDarts C}).filter fun d => d.1.1 = p)
      (f := fun _ => π / 3) (g := uh hsep)
      ⟨⟨_, hq⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩ fun d _ => A3_dolni hsep htri d
    rw [Finset.sum_const, nsmul_eq_mul] at h3
    have h4 := h3.trans_eq h
    have hπ := pi_pos
    by_contra! hc
    have : (6 : ℝ) ≤ _ := Nat.cast_le (α := ℝ) |>.mpr hc
    nlinarith
  · rw [Finset.card_eq_zero.mpr]
    · omega
    · refine Finset.filter_eq_empty_iff.mpr fun d _ h => hp ⟨d.1.2, ?_⟩
      rw [← h]; exact d.2
theorem uhel_tyci (hsep : Sep C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {d e : {z // z ∈ contactDarts C}} (h : d.1.1 = e.1.1) (hne : d ≠ e) :
    ⟪vek d, vek e⟫_ℝ < 1 / 2 := by
  obtain ⟨d1, d2, d3⟩ := H1Planar.mem_contactDarts.mp d.2
  obtain ⟨_, e2, e3⟩ := H1Planar.mem_contactDarts.mp e.2
  have hn : d.1.2 ≠ e.1.2 := fun h' => hne (Subtype.ext (Prod.ext h h'))
  have h1 := lt_of_le_of_ne (hsep _ d2 _ e2 hn) fun h' =>
    htri ⟨_, d2, _, d1, _, e2, by rw [dist_comm]; exact d3, by rw [h]; exact e3, h'.symm⟩
  have h2 := norm_sub_sq_real (vek d) (vek e)
  rw [norma_vek, norma_vek, show vek d - vek e = d.1.2 - e.1.2 by rw [vek, vek, h]; abel,
    ← dist_eq_norm] at h2
  nlinarith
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
theorem blizka_hrana {d : {z // z ∈ contactDarts C}} {K : Set ℝ²} (h : Potka hsep O d K) :
    ∃ g : {z // z ∈ contactDarts C}, g.1.1 ∈ okoli C K ∧ ∃ j ≤ pocetK hsep O d,
      g = (tau hsep)^[j] d ∨ g = CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d) := by
  obtain ⟨i, hi, x, hxK, hx⟩ := h
  have hk := pas_pocetK (hsep := hsep) (O := O) d i hi
  set t := (tau hsep)^[i] d with ht
  have ht' : (tau hsep)^[i + 1] d = tau hsep t := Function.iterate_succ_apply' ..
  obtain ⟨k1, k2⟩ := krok_tau htri hO h3 hk
  set u := vek (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) t)) with hu
  have p2 : (tau hsep t).1.2 = t.1.1 + (vek t + u) := by rw [← k2, vek]; abel
  have p1 : (tau hsep t).1.1 = t.1.1 + u := by
    have : (tau hsep t).1.1 = (tau hsep t).1.2 - vek (tau hsep t) := by rw [vek]; abel
    rw [this, k1, p2]; abel
  have p0 : t.1.2 = t.1.1 + vek t := by rw [vek]; abel
  have hQ : x ∈ {x : ℝ² | ∃ r ∈ Icc (0 : ℝ) 1, ∃ s ∈ Icc (0 : ℝ) 1,
      x = t.1.1 + (r • vek t + s • u)} := by
    refine convexHull_min ?_ (rovnob_konvexni _ _ _) hx
    rintro _ ⟨g, hg, rfl⟩
    have z0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    have z1 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := by simp
    rcases sousedni hk.2 hg with rfl | rfl | rfl | e
    · exact ⟨1, z1, 0, z0, by rw [one_smul, zero_smul, add_zero]; exact p0⟩
    · exact ⟨0, z0, 0, z0, by rw [zero_smul, zero_smul, add_zero, add_zero]; exact phi1 hsep _⟩
    · exact ⟨0, z0, 1, z1, by rw [one_smul, zero_smul, zero_add]; exact p1⟩
    · refine ⟨1, z1, 1, z1, ?_⟩
      rw [one_smul, one_smul, ← p2, ← phi1 hsep (tau hsep t)]
      have := phi4 hk.2
      rw [show g = CombMap.phi (mapa C hsep) (tau hsep t) from
        (CombMap.phi (mapa C hsep)).injective (e.symm.trans this.symm)]
  obtain ⟨r, hr, s, hs, rfl⟩ := hQ
  have nu : ‖u‖ = 1 := norma_vek _
  have blizko : ∀ g : {z // z ∈ contactDarts C},
      ‖t.1.1 + (r • vek t + s • u) - g.1.1‖ ≤ 1 → g.1.1 ∈ okoli C K := fun g hg =>
    mem_okoli.mpr ⟨(H1Planar.mem_contactDarts.mp g.2).1, _, hxK, by
      rwa [dist_comm, dist_eq_norm]⟩
  rcases blizky_vrchol (norma_vek t) nu hr hs with h | h | h | h
  · exact ⟨t, blizko _ (by convert h using 2; abel), i, hi.le, .inl rfl⟩
  · refine ⟨CombMap.alpha (mapa C hsep) t, blizko _ ?_, i, hi.le, .inr rfl⟩
    change ‖_ - t.1.2‖ ≤ 1
    rw [p0]; convert h using 2; module
  · refine ⟨tau hsep t, blizko _ ?_, i + 1, hi, .inl ht'.symm⟩
    rw [p1]; convert h using 2; module
  · refine ⟨CombMap.alpha (mapa C hsep) (tau hsep t), blizko _ ?_, i + 1, hi, .inr (by rw [ht'])⟩
    change ‖_ - (tau hsep t).1.2‖ ≤ 1
    rw [p2]; convert h using 2; module
theorem volba {S : Finset {z // z ∈ contactDarts C}} {K : Set ℝ²}
    (hS : ∀ d ∈ S, Konec hsep O d ∧ Potka hsep O d K)
    (hS2 : ∀ d ∈ S, druhy hsep O d ∉ S) :
    ∃ g : {z // z ∈ contactDarts C} → {z // z ∈ contactDarts C},
      (∀ d ∈ S, (g d).1.1 ∈ okoli C K ∧ (vek (g d) = vek d ∨ vek (g d) = -vek d)) ∧
      ∀ d ∈ S, ∀ e ∈ S, g d = g e → d = e := by
  classical
  choose! g hg using fun d (hd : d ∈ S) => blizka_hrana htri hO h3 (hS d hd).2
  refine ⟨g, fun d hd => ⟨(hg d hd).1, ?_⟩, fun d hd e he h => ?_⟩
  · obtain ⟨_, j, hj, h | h⟩ := hg d hd
    · exact .inl (by rw [h, vek_tau htri hO h3 (pas_pocetK d) hj])
    · exact .inr (by rw [h, vek_alpha, vek_tau htri hO h3 (pas_pocetK d) hj])
  · obtain ⟨_, j, hj, h1⟩ := hg d hd
    obtain ⟨_, j', hj', h2⟩ := hg e he
    have kd := (hS d hd).1
    have ke := (hS e he).1
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> rw [h1, h2] at h
    · exact stejna_hrana hO kd ke hj hj' h
    · exact absurd (opacna_hrana htri hO h3 ke kd hj' hj h.symm ▸ hd) (hS2 e he)
    · exact absurd (opacna_hrana htri hO h3 kd ke hj hj' h ▸ he) (hS2 d hd)
    · exact stejna_hrana hO kd ke hj hj' ((CombMap.alpha (mapa C hsep)).injective h)
theorem B5 {S : Finset {z // z ∈ contactDarts C}} {K : Set ℝ²}
    (hS : ∀ d ∈ S, Konec hsep O d ∧ Potka hsep O d K)
    (hS2 : ∀ d ∈ S, druhy hsep O d ∉ S) : S.card ≤ 5 * (okoli C K).card := by
  classical
  obtain ⟨g, h1, h2⟩ := volba htri hO h3 hS hS2
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun d => (g d).1.1) (fun d hd => (h1 d hd).1)
    5 fun p _ => ?_
  refine (Finset.card_le_card_of_injOn g (fun d hd => ?_) fun d hd e he h => ?_).trans
    (stupen htri hsep p)
  · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hd).2⟩
  · exact h2 d (Finset.mem_filter.mp hd).1 e (Finset.mem_filter.mp he).1 h
theorem B5_uzky {S : Finset {z // z ∈ contactDarts C}} {K : Set ℝ²}
    (hS : ∀ d ∈ S, Konec hsep O d ∧ Potka hsep O d K)
    (hS2 : ∀ d ∈ S, druhy hsep O d ∉ S)
    (hu : ∀ d ∈ S, ∀ e ∈ S, 1 / 2 < |⟪vek d, vek e⟫_ℝ|) : S.card ≤ 2 * (okoli C K).card := by
  classical
  obtain ⟨g, h1, h2⟩ := volba htri hO h3 hS hS2
  refine Finset.card_le_mul_card_image_of_maps_to (f := fun d => (g d).1.1) (fun d hd => (h1 d hd).1)
    2 fun p _ => ?_
  by_contra! hc
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp hc
  have key : ∀ d ∈ S.filter (fun d => (g d).1.1 = p), ∀ e ∈ S.filter (fun d => (g d).1.1 = p),
      d ≠ e → ⟪vek (g d), vek (g e)⟫_ℝ < -(1 / 2) := by
    intro d hd e he hne
    obtain ⟨hd, hd'⟩ := Finset.mem_filter.mp hd
    obtain ⟨he, he'⟩ := Finset.mem_filter.mp he
    have a1 := uhel_tyci hsep htri (hd'.trans he'.symm) fun h => hne (h2 d hd e he h)
    have a2 : 1 / 2 < |⟪vek (g d), vek (g e)⟫_ℝ| := by
      rcases (h1 d hd).2 with x | x <;> rcases (h1 e he).2 with y | y <;>
        simpa only [x, y, inner_neg_left, inner_neg_right, abs_neg] using hu d hd e he
    rcases lt_abs.mp a2 with h | h <;> linarith
  have n := real_inner_self_nonneg (x := vek (g a) + vek (g b) + vek (g c))
  have s := fun d => real_inner_self_eq_norm_sq (vek (g d))
  simp only [norma_vek] at s
  simp only [inner_add_left, inner_add_right, s, real_inner_comm (vek (g a)) (vek (g b)),
    real_inner_comm (vek (g a)) (vek (g c)), real_inner_comm (vek (g b)) (vek (g c))] at n
  have := key a ha b hb hab
  have := key a ha c hc hac
  have := key b hb c hc hbc
  have := real_inner_comm (vek (g a)) (vek (g b))
  have := real_inner_comm (vek (g a)) (vek (g c))
  have := real_inner_comm (vek (g b)) (vek (g c))
  linarith
omit htri hO h3 in
theorem okoli_usecka (hsep : Sep C) (p q : ℝ²) :
    ((okoli C (segment ℝ p q)).card : ℝ) ≤ 4 * (dist p q + 3) := by
  have := Pocty.pocet_usecka (A := okoli C (segment ℝ p q))
    (Pocty.Rozestup.mono hsep fun _ hx => (mem_okoli.mp hx).1) p q zero_le_one
    fun x hx => (mem_okoli.mp hx).2
  linarith
theorem B5_usecka {S : Finset {z // z ∈ contactDarts C}} {p q : ℝ²}
    (hS : ∀ d ∈ S, Konec hsep O d ∧ Potka hsep O d (segment ℝ p q))
    (hS2 : ∀ d ∈ S, druhy hsep O d ∉ S) :
    (S.card : ℝ) ≤ 20 * (dist p q + 3) ∧
      ((∀ d ∈ S, ∀ e ∈ S, 1 / 2 < |⟪vek d, vek e⟫_ℝ|) → (S.card : ℝ) ≤ 8 * (dist p q + 3)) := by
  have h := okoli_usecka hsep p q
  refine ⟨?_, fun hu => ?_⟩
  · have := Nat.cast_le (α := ℝ).mpr (B5 htri hO h3 hS hS2); push_cast at this; linarith
  · have := Nat.cast_le (α := ℝ).mpr (B5_uzky htri hO h3 hS hS2 hu); push_cast at this; linarith
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace Most
variable {A V I C : Finset ℝ²}
section Pasy
variable (h : Sit A V I C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
  {d d' : {z // z ∈ contactDarts C}} {k k' : ℕ}
include htri hO
theorem Sit.A4 (hd : Kosy h.sepC O d) :
    vek (CombMap.phi (mapa C h.sepC) (CombMap.phi (mapa C h.sepC) d)) = -vek d ∧
      |⟪vek d, vek (CombMap.phi (mapa C h.sepC) d)⟫_ℝ| < 1 / 2 ∧
      det2 (vek d) (vek (CombMap.phi (mapa C h.sepC) d)) < 0 :=
  Most.A4 htri hO.1 (h.a3h htri hO) hd
end Pasy
def norm (d : {z // z ∈ contactDarts C}) : ℝ² := !₂[-(vek d 1), vek d 0]
theorem A5 (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O f : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O) (h5 : 5 ≤ f.card) :
    IsStar (fun d : f => norm d.1) := A6_hvezda h htri hO hf hne h5
end Most
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²}
theorem holub {α : Type*} (T : Finset α) {n : ℕ} (hn : 0 < n) (Z : ℕ → Finset α)
    (hZ : ∀ j < n, Z j ⊆ T) (hd : ∀ i < n, ∀ j < n, i ≠ j → Disjoint (Z i) (Z j)) :
    ∃ j < n, n * (Z j).card ≤ T.card := by
  by_contra! h
  have h1 : ((Finset.range n).biUnion Z).card = ∑ j ∈ Finset.range n, (Z j).card :=
    Finset.card_biUnion fun i hi j hj => hd i (Finset.mem_range.mp hi) j (Finset.mem_range.mp hj)
  have h2 := Finset.card_le_card (Finset.biUnion_subset.mpr fun j hj => hZ j (Finset.mem_range.mp hj))
  have h3 : ∑ j ∈ Finset.range n, T.card < ∑ j ∈ Finset.range n, n * (Z j).card :=
    Finset.sum_lt_sum_of_nonempty ⟨0, Finset.mem_range.mpr hn⟩ fun j hj => h j (Finset.mem_range.mp hj)
  rw [Finset.sum_const, Finset.card_range, smul_eq_mul, ← Finset.mul_sum, ← h1] at h3
  exact absurd (Nat.lt_of_mul_lt_mul_left h3) (not_lt.mpr h2)
noncomputable def kon {C : Finset ℝ²} (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) :
    Finset {z // z ∈ contactDarts C} :=
  Finset.univ.filter fun d => Konec hsep O d ∧ d ∉ O
theorem mem_kon {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}} {d : {z // z ∈ contactDarts C}} :
    d ∈ kon hsep O ↔ Konec hsep O d ∧ d ∉ O := by simp [kon]
theorem orb_eq {hsep : Sep C} {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C hsep))) {d : {z // z ∈ contactDarts C}} (hd : d ∈ f) :
    orbitOf (CombMap.phi (mapa C hsep)) d = f := by
  obtain ⟨x, rfl⟩ := (H1Planar.mem_orbitsOf_iff _).mp hf
  exact (H1Planar.orbitOf_eq_iff _).mpr ((H1Planar.mem_orbitOf_iff _).mp hd).symm
theorem self_orb (hsep : Sep C) (d : {z // z ∈ contactDarts C}) :
    d ∈ orbitOf (CombMap.phi (mapa C hsep)) d := (H1Planar.mem_orbitOf_iff _).mpr .rfl
section
variable (h : Sit A V I C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
include htri hO
theorem mem_hvezdy {f : Finset {z // z ∈ contactDarts C}} : f ∈ hvezdy h.sepC O ↔
    f ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) ∧ f ≠ O ∧ 5 ≤ f.card := by
  simp only [hvezdy, Finset.mem_filter, Finset.mem_erase]; tauto
theorem kon_hvezda {d : {z // z ∈ contactDarts C}} :
    d ∈ kon h.sepC O ↔ orbitOf (CombMap.phi (mapa C h.sepC)) d ∈ hvezdy h.sepC O := by
  have e : d ∈ O ↔ orbitOf (CombMap.phi (mapa C h.sepC)) d = O :=
    ⟨orb_eq hO.1, fun e => e ▸ self_orb h.sepC d⟩
  rw [mem_kon, h.konec_iff htri, mem_hvezdy h htri hO, e]
  have : orbitOf (CombMap.phi (mapa C h.sepC)) d ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) :=
    (H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩
  tauto
theorem soucet_kon (g : {z // z ∈ contactDarts C} → ℝ) :
    ∑ d ∈ kon h.sepC O, g d = ∑ f ∈ hvezdy h.sepC O, ∑ d ∈ f, g d := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := fun d => orbitOf (CombMap.phi (mapa C h.sepC)) d)
    fun d hd => (kon_hvezda h htri hO).mp hd]
  refine Finset.sum_congr rfl fun f hf => Finset.sum_congr ?_ fun _ _ => rfl
  ext d
  rw [Finset.mem_filter]
  constructor
  · rintro ⟨-, rfl⟩; exact self_orb h.sepC d
  · intro hd
    have e := orb_eq ((mem_hvezdy h htri hO).mp hf).1 hd
    exact ⟨(kon_hvezda h htri hO).mpr (e ▸ hf), e⟩
theorem exc_eq : (exc h.sepC O : ℝ) = ∑ f ∈ hvezdy h.sepC O, ((f.card : ℝ) - 4) := by
  unfold exc hvezdy
  push_cast
  rw [Finset.sum_filter]
  refine Finset.sum_congr rfl fun f hf => ?_
  split_ifs with h5
  · rfl
  · have := A5_ctyri h htri (Finset.mem_erase.mp hf).2
    have e : f.card = 4 := by omega
    rw [e]; norm_num
theorem kon_le : ((kon h.sepC O).card : ℝ) ≤ 5 * exc h.sepC O := by
  have h1 := soucet_kon h htri hO fun _ => 1
  simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1
  rw [h1, exc_eq h htri hO, Finset.mul_sum]
  refine Finset.sum_le_sum fun f hf => ?_
  have : (5 : ℝ) ≤ f.card := by exact_mod_cast ((mem_hvezdy h htri hO).mp hf).2.2
  linarith
end
end VetaL
end
section
open EuclideanGeometry Real
open scoped InnerProductSpace
namespace VetaL
noncomputable def rad (c p : ℝ²) : ℝ² := ‖c - p‖⁻¹ • (c - p)
theorem rad_norm {c p : ℝ²} (h : 0 < dist p c) : ‖rad c p‖ = 1 := by
  rw [dist_comm, dist_eq_norm] at h
  rw [rad, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h.ne']
theorem rad_smul {c p : ℝ²} (h : 0 < dist p c) : dist p c • rad c p = c - p := by
  rw [dist_comm, dist_eq_norm] at *
  rw [rad, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
theorem rad_lip {c p q : ℝ²} {D : ℝ} (hD : 0 < D) (hp : D / 4 ≤ dist p c) (hq : 0 < dist q c) :
    ‖rad c p - rad c q‖ ≤ 8 * dist p q / D := by
  have hp0 : 0 < dist p c := by linarith
  have e : dist p c • (rad c p - rad c q) = (q - p) + (dist q c - dist p c) • rad c q := by
    rw [smul_sub, rad_smul hp0, sub_smul, rad_smul hq]; abel
  have h1 := congrArg norm e
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos hp0] at h1
  have h2 := norm_add_le (q - p) ((dist q c - dist p c) • rad c q)
  rw [norm_smul, rad_norm hq, mul_one, Real.norm_eq_abs, ← dist_eq_norm, dist_comm q p] at h2
  have h3 := abs_dist_sub_le q p c
  rw [dist_comm q p] at h3
  rw [le_div_iff₀ hD]
  nlinarith [norm_nonneg (rad c p - rad c q)]
theorem start_blizko {c p n : ℝ²} {D H κ : ℝ} (hD : 0 ≤ D) (hp : 0 < dist p c)
    (h1 : |dist p c - D / 2| ≤ H) (h2 : ‖n - rad c p‖ ≤ κ) :
    dist p (c - (D / 2) • n) ≤ D / 2 * κ + H := by
  have e : p - (c - (D / 2) • n) = (D / 2) • (n - rad c p) - (dist p c - D / 2) • rad c p := by
    rw [sub_smul, rad_smul hp]; module
  rw [dist_eq_norm, e]
  refine (norm_sub_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_mul_of_nonneg_left h2 (by positivity)
  · rwa [norm_smul, rad_norm hp, mul_one, Real.norm_eq_abs]
variable {P : ℕ → ℝ²} {e n c : ℝ²} {k : ℕ} {κ : ℝ}
theorem posun_norm (J : Pasy.JePas P e n k) {i : ℕ} (hi : i ≤ k) :
    0 ≤ ⟪P i - P 0, n⟫_ℝ ∧ ‖P i - P 0‖ ≤ 1.16 * ⟪P i - P 0, n⟫_ℝ := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · simp
  · have h1 := Pasy.kuzel J.krok (fun _ => J.slozka) h hi
    have s3 : 1.73 < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
    have := norm_nonneg (P i - P 0)
    constructor <;> nlinarith
theorem postup (J : Pasy.JePas P e n k) (h0 : 0 < dist (P 0) c) (hκ : κ ≤ 1 / 100)
    (hn : ‖n - rad c (P 0)‖ ≤ κ) {i : ℕ} (hi : i ≤ k) (ht : ⟪P i - P 0, n⟫_ℝ ≤ dist (P 0) c) :
    dist (P i) c ≤ dist (P 0) c - 0.3 * ⟪P i - P 0, n⟫_ℝ := by
  obtain ⟨t0, hd⟩ := posun_norm J hi
  set t := ⟪P i - P 0, n⟫_ℝ with htd
  set ρ := dist (P 0) c with hρ
  have a := abs_real_inner_le_norm (P i - P 0) (n - rad c (P 0))
  rw [inner_sub_right] at a
  have a := (le_abs_self _).trans a
  have b : ‖P i - P 0‖ * ‖n - rad c (P 0)‖ ≤ 1.16 * t * (1 / 100) :=
    mul_le_mul hd (hn.trans hκ) (norm_nonneg _) (by linarith)
  have r : 0.98 * t ≤ ⟪P i - P 0, rad c (P 0)⟫_ℝ := by linarith
  have sm : ⟪P i - P 0, P 0 - c⟫_ℝ = -(ρ * ⟪P i - P 0, rad c (P 0)⟫_ℝ) := by
    rw [← real_inner_smul_right, hρ, rad_smul h0, ← inner_neg_right, neg_sub]
  have sq : dist (P i) c ^ 2 = ‖P i - P 0‖ ^ 2 + 2 * ⟪P i - P 0, P 0 - c⟫_ℝ + ρ ^ 2 := by
    rw [hρ, dist_eq_norm, dist_eq_norm, ← norm_add_sq_real]; congr 2; abel
  have n2 : ‖P i - P 0‖ ^ 2 ≤ (1.16 * t) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hd 2
  have r2 := mul_le_mul_of_nonneg_left r h0.le
  have tt := mul_le_mul_of_nonneg_left ht t0
  refine abs_le_of_sq_le_sq' ?_ (by linarith) |>.2
  rw [sq, sm]
  nlinarith
theorem kratky (J : Pasy.JePas P e n k) {D β H : ℝ} (hD : 0 < D) (hβ : β ≤ 1 / 100) (hH1 : 1 ≤ H)
    (hH : 100 * H ≤ β * D) (h1 : |dist (P 0) c - D / 2| ≤ H) (hκ : κ ≤ 1 / 100)
    (hn : ‖n - rad c (P 0)‖ ≤ κ) (hm : ∀ i ≤ k, (1 / 2 - β / 2) * D < dist (P i) c) :
    ∀ i ≤ k, ⟪P i - P 0, n⟫_ℝ ≤ 2 * β * D ∧
      dist (P i) c ≤ dist (P 0) c - 0.3 * ⟪P i - P 0, n⟫_ℝ := by
  obtain ⟨l1, l2⟩ := abs_le.mp h1
  have bD : β * D ≤ 1 / 100 * D := mul_le_mul_of_nonneg_right hβ hD.le
  have h0 : 0 < dist (P 0) c := by linarith
  intro i
  induction i with
  | zero => intro _; simp; nlinarith
  | succ i ih =>
    intro hi
    obtain ⟨a, -⟩ := ih (by omega)
    have st : ⟪P (i + 1) - P 0, n⟫_ℝ ≤ ⟪P i - P 0, n⟫_ℝ + 1 := by
      have : P (i + 1) - P 0 = (P i - P 0) + (P (i + 1) - P i) := by abel
      rw [this, inner_add_left]
      have := real_inner_le_norm (P (i + 1) - P i) n
      rw [J.krok i (by omega), J.n1] at this
      linarith
    have q := postup J h0 hκ hn hi (by linarith)
    have := hm (i + 1) hi
    exact ⟨by linarith, q⟩
end VetaL
end
section
open EuclideanGeometry
open scoped InnerProductSpace
namespace LemmaV
theorem tupy (x y X Y X' Y' : ℝ) (hp : x ^ 2 + y ^ 2 = 1) (hb : X ^ 2 + Y ^ 2 = 1)
    (he : X' ^ 2 + Y' ^ 2 = 1) (hX : 0 < X) (hX' : X' < 0) (hY : Y < 0) (hY' : Y' < 0)
    (h1 : 0 < x + X) (h2 : x + X' < 0) (h3 : 0 < y + Y) (h4 : 0 < y + Y') :
    (x + X) * (x + X') + (y + Y) * (y + Y') < 0 := by
  have id : -2 * ((x + X) * (x + X') + (y + Y) * (y + Y')) *
      ((x + X) * (y + Y') - (y + Y) * (x + X')) =
      ((x + X) ^ 2 + (y + Y) ^ 2) * ((x + X') ^ 2 + (y + Y') ^ 2) * (X' * Y - X * Y') := by
    linear_combination (-X'^3*Y + X'^2*Y'*X - 4*X'^2*X*Y - 2*X'^2*Y*x - X'*Y'^2*Y + 4*X'*Y'*X^2 + 2*X'*Y'*X*x - 2*X'*Y'*Y*y - 2*X'*Y' - X'*X^2*Y - 2*X'*X*Y*x - X'*Y^3 - 2*X'*Y^2*y - X'*Y*x^2 - X'*Y*y^2 + 3*X'*Y + 2*X'*y + Y'^3*X + 2*Y'^2*X*y + Y'*X^3 + 2*Y'*X^2*x + Y'*X*Y^2 + 2*Y'*X*Y*y + Y'*X*x^2 + Y'*X*y^2 - 3*Y'*X - 2*Y'*x + 2*X*Y - 2*X*y + 2*Y*x) * hp +
      (-X'^3*Y + X'^2*Y'*X + 2*X'^2*Y'*x - 2*X'^2*Y*x - X'*Y'^2*Y + 2*X'*Y'*X*x - 2*X'*Y'*Y*y - 4*X'*Y'*y^2 + 2*X'*Y' - X'*Y - 2*X'*y + Y'^3*X + 2*Y'^3*x + 2*Y'^2*X*y + 4*Y'^2*x*y + Y'*X - 2*x*y) * hb +
      (-2*(X'*X*Y*x + X'*Y^2*y + X'*Y - Y'*X*Y*y - Y'*X + Y'*Y^2*x - Y'*x - 2*X*Y*y^2 + X*Y - X*y + 2*Y^2*x*y + Y*x - x*y)) * he
  have hc : 0 < (x + X) * (y + Y') - (y + Y) * (x + X') := by nlinarith [mul_pos h1 h4]
  have hr : 0 < X' * Y - X * Y' := by nlinarith [mul_pos_of_neg_of_neg hX' hY]
  have : 0 < ((x + X) ^ 2 + (y + Y) ^ 2) * ((x + X') ^ 2 + (y + Y') ^ 2) * (X' * Y - X * Y') := by
    have := sq_pos_of_pos h1
    have := sq_pos_of_neg h2
    positivity
  rw [← id] at this
  by_contra h
  nlinarith [mul_nonneg (not_lt.mp h) hc.le]
theorem mezera (x y X Y x' y' X' Y' U V : ℝ) (hp : x ^ 2 + y ^ 2 = 1) (ha : X ^ 2 + Y ^ 2 = 1)
    (hp' : x' ^ 2 + y' ^ 2 = 1) (ha' : X' ^ 2 + Y' ^ 2 = 1) (h : x * X + y * Y < -1 / 2)
    (h1 : x' * X + y' * Y ≤ x * X + y * Y) (h2 : x * X' + y * Y' ≤ x * X + y * Y)
    (hs : 0 < x + X) (ht : 0 < y + Y) (hU : U < 0) (hV : V < 0)
    (gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ U * w + V * z) : False := by
  obtain ⟨n, hn0, hn⟩ : ∃ n : ℝ, 0 < n ∧ n ^ 2 = (x + X) ^ 2 + (y + Y) ^ 2 :=
    ⟨√((x + X) ^ 2 + (y + Y) ^ 2), by positivity, Real.sq_sqrt (by positivity)⟩
  have hn2 : n ^ 2 = 2 + 2 * (x * X + y * Y) := by linarith
  have hn1 : n ^ 2 < n := by nlinarith
  have key : ∀ q r : ℝ, 1 / 2 ≤ q * ((x + X) / n) + r * ((y + Y) / n) →
      n / 2 ≤ q * (x + X) + r * (y + Y) := by
    intro q r hq
    have e : q * ((x + X) / n) + r * ((y + Y) / n) = (q * (x + X) + r * (y + Y)) / n := by ring
    rw [e, le_div_iff₀ hn0] at hq
    linarith
  rcases gap ((x + X) / n) ((y + Y) / n) (by field_simp; linarith) with g | g | g | g | g <;>
    have g := key _ _ g
  · nlinarith
  · nlinarith [sq_nonneg (x - x'), sq_nonneg (y - y')]
  · nlinarith
  · nlinarith [sq_nonneg (X - X'), sq_nonneg (Y - Y')]
  · nlinarith [mul_neg_of_neg_of_pos hU hs, mul_neg_of_neg_of_pos hV ht]
theorem dal {c q r Q R : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1) (h3 : c ≤ r)
    (h4 : R < 0) (h5 : -c < R) : |q| < |Q| :=
  sq_lt_sq.mp (by nlinarith)
theorem dalP {c q r Q R : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1) (h3 : c ≤ r)
    (h4 : R < 0) (h5 : -c < R) (h6 : 0 < Q) : 0 < q + Q := by
  have := dal h1 h2 h3 h4 h5
  rw [abs_of_pos h6] at this
  linarith [neg_abs_le q]
theorem dalN {c q r Q R : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1) (h3 : c ≤ r)
    (h4 : R < 0) (h5 : -c < R) (h6 : Q < 0) : q + Q < 0 := by
  have := dal h1 h2 h3 h4 h5
  rw [abs_of_neg h6] at this
  linarith [le_abs_self q]
theorem dvoj {q r Q R q1 r1 Q1 R1 U V : ℝ} (h1 : q ^ 2 + r ^ 2 = 1) (h2 : Q ^ 2 + R ^ 2 = 1)
    (h3 : q1 ^ 2 + r1 ^ 2 = 1) (h4 : Q1 ^ 2 + R1 ^ 2 = 1) (he : U ^ 2 + V ^ 2 = 1)
    (h5 : q + Q + q1 + Q1 + U = 0) (h6 : r + R + r1 + R1 + V = 0)
    (h7 : (q1 + Q1) * (q1 + U) + (r1 + R1) * (r1 + V) < 0) : q * Q + r * R < -1 / 2 := by
  have e1 : (q + Q) ^ 2 = (q1 + Q1 + U) ^ 2 := by rw [show q + Q = -(q1 + Q1 + U) by linarith]; ring
  have e2 : (r + R) ^ 2 = (r1 + R1 + V) ^ 2 := by rw [show r + R = -(r1 + R1 + V) by linarith]; ring
  linarith
theorem jadro (c x y x' y' X Y X' Y' U V : ℝ)
    (hp : x ^ 2 + y ^ 2 = 1) (hp' : x' ^ 2 + y' ^ 2 = 1) (ha : X ^ 2 + Y ^ 2 = 1)
    (hb : X' ^ 2 + Y' ^ 2 = 1) (he : U ^ 2 + V ^ 2 = 1)
    (sx : x + x' + X + X' + U = 0) (sy : y + y' + Y + Y' + V = 0)
    (cy : c ≤ y) (cy' : c ≤ y') (hY : Y < 0) (hY' : Y' < 0) (hV : V < 0)
    (cY : -c < Y) (cY' : -c < Y') (cV : -c < V) (hX : 0 < X) (hX' : 0 < X') (hU : U < 0)
    (gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ U * w + V * z) : False := by
  have t1 := tupy x y X' Y' U V hp hb he hX' hU hY' hV (dalP hp hb cy hY' cY' hX')
    (dalN hp he cy hV cV hU) (by linarith) (by linarith)
  have t2 := tupy x y X Y U V hp ha he hX hU hY hV (dalP hp ha cy hY cY hX)
    (dalN hp he cy hV cV hU) (by linarith) (by linarith)
  have t3 := tupy x' y' X' Y' U V hp' hb he hX' hU hY' hV (dalP hp' hb cy' hY' cY' hX')
    (dalN hp' he cy' hV cV hU) (by linarith) (by linarith)
  have t4 := tupy x' y' X Y U V hp' ha he hX hU hY hV (dalP hp' ha cy' hY cY hX)
    (dalN hp' he cy' hV cV hU) (by linarith) (by linarith)
  have d1 := dvoj hp' ha hp hb he (by linarith) (by linarith) t1
  have d2 := dvoj hp' hb hp ha he (by linarith) (by linarith) t2
  have d3 := dvoj hp ha hp' hb he (by linarith) (by linarith) t3
  have d4 := dvoj hp hb hp' ha he (by linarith) (by linarith) t4
  have g1 : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ U * w + V * z :=
    fun w z h => (gap w z h).imp_right (Or.imp_right or_left_comm.mp)
  have m1 : ∀ {q r Q R q' r' Q' R' : ℝ}, q ^ 2 + r ^ 2 = 1 → Q ^ 2 + R ^ 2 = 1 →
      q' ^ 2 + r' ^ 2 = 1 → Q' ^ 2 + R' ^ 2 = 1 → c ≤ r → R < 0 → -c < R → 0 < Q →
      q * Q + r * R < -1 / 2 → (∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ q * w + r * z ∨
        1 / 2 ≤ q' * w + r' * z ∨ 1 / 2 ≤ Q * w + R * z ∨ 1 / 2 ≤ Q' * w + R' * z ∨
        1 / 2 ≤ U * w + V * z) →
      ¬(q' * Q + r' * R ≤ q * Q + r * R ∧ q * Q' + r * R' ≤ q * Q + r * R) :=
    fun a1 a2 a3 a4 a5 a6 a7 a8 a9 g m => mezera _ _ _ _ _ _ _ _ U V a1 a2 a3 a4 a9 m.1 m.2
      (dalP a1 a2 a5 a6 a7 a8) (by linarith) hU hV g
  have e1 := m1 hp ha hp' hb cy hY cY hX d3 gap
  have e2 := m1 hp hb hp' ha cy hY' cY' hX' d4 g1
  have e3 := m1 hp' ha hp hb cy' hY cY hX d1 fun w z h => or_left_comm.mp (gap w z h)
  have e4 := m1 hp' hb hp ha cy' hY' cY' hX' d2 fun w z h => or_left_comm.mp (g1 w z h)
  generalize x * X + y * Y = s1 at e1 e2 e3 e4
  generalize x * X' + y * Y' = s2 at e1 e2 e3 e4
  generalize x' * X + y' * Y = s3 at e1 e2 e3 e4
  generalize x' * X' + y' * Y' = s4 at e1 e2 e3 e4
  grind
theorem dva_tri (c x y x' y' X Y X' Y' U V : ℝ)
    (hp : x ^ 2 + y ^ 2 = 1) (hp' : x' ^ 2 + y' ^ 2 = 1) (ha : X ^ 2 + Y ^ 2 = 1)
    (hb : X' ^ 2 + Y' ^ 2 = 1) (he : U ^ 2 + V ^ 2 = 1)
    (sx : x + x' + X + X' + U = 0) (sy : y + y' + Y + Y' + V = 0)
    (cy : c ≤ y) (cy' : c ≤ y') (cY : -c < Y) (cY' : -c < Y') (cV : -c < V)
    (gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ x * w + y * z ∨ 1 / 2 ≤ x' * w + y' * z ∨
      1 / 2 ≤ X * w + Y * z ∨ 1 / 2 ≤ X' * w + Y' * z ∨ 1 / 2 ≤ U * w + V * z) : False := by
  have hY : Y < 0 := by linarith
  have hY' : Y' < 0 := by linarith
  have hV : V < 0 := by linarith
  have gap' : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → 1 / 2 ≤ -x * w + y * z ∨ 1 / 2 ≤ -x' * w + y' * z ∨
      1 / 2 ≤ -X * w + Y * z ∨ 1 / 2 ≤ -X' * w + Y' * z ∨ 1 / 2 ≤ -U * w + V * z := by
    intro w z h
    simpa using gap (-w) z (by linarith [neg_sq w])
  have a1 := dal hp ha cy hY cY
  have a2 := dal hp' hb cy' hY' cY'
  have b1 := neg_abs_le x
  have b2 := neg_abs_le x'
  have b3 := le_abs_self x
  have b4 := le_abs_self x'
  have n0 : ∀ {Q R : ℝ}, Q ^ 2 + R ^ 2 = 1 → R < 0 → -c < R → 0 < |Q| := fun h1 h2 h3 =>
    (abs_nonneg x).trans_lt (dal hp h1 cy h2 h3)
  have hp_ : (-x) ^ 2 + y ^ 2 = 1 := by rw [neg_sq]; exact hp
  have hp'_ : (-x') ^ 2 + y' ^ 2 = 1 := by rw [neg_sq]; exact hp'
  have ha_ : (-X) ^ 2 + Y ^ 2 = 1 := by rw [neg_sq]; exact ha
  have hb_ : (-X') ^ 2 + Y' ^ 2 = 1 := by rw [neg_sq]; exact hb
  have he_ : (-U) ^ 2 + V ^ 2 = 1 := by rw [neg_sq]; exact he
  rcases lt_or_gt_of_ne (abs_pos.mp (n0 ha hY cY)) with sX | sX <;>
  rcases lt_or_gt_of_ne (abs_pos.mp (n0 hb hY' cY')) with sX' | sX' <;>
  rcases lt_or_gt_of_ne (abs_pos.mp (n0 he hV cV)) with sU | sU
  · rw [abs_of_neg sX] at a1; rw [abs_of_neg sX'] at a2; linarith
  · exact jadro c (-x) y (-x') y' (-X) Y (-X') Y' (-U) V hp_ hp'_ ha_ hb_ he_ (by linarith) sy
      cy cy' hY hY' hV cY cY' cV (by linarith) (by linarith) (by linarith) gap'
  · exact jadro c (-x) y (-x') y' (-X) Y (-U) V (-X') Y' hp_ hp'_ ha_ he_ hb_ (by linarith)
      (by linarith) cy cy' hY hV hY' cY cV cY' (by linarith) (by linarith) (by linarith)
      fun w z h => by have := gap' w z h; tauto
  · exact jadro c x y x' y' X' Y' U V X Y hp hp' hb he ha (by linarith) (by linarith)
      cy cy' hY' hV hY cY' cV cY sX' sU sX fun w z h => by have := gap w z h; tauto
  · exact jadro c (-x) y (-x') y' (-X') Y' (-U) V (-X) Y hp_ hp'_ hb_ he_ ha_ (by linarith)
      (by linarith) cy cy' hY' hV hY cY' cV cY (by linarith) (by linarith) (by linarith)
      fun w z h => by have := gap' w z h; tauto
  · exact jadro c x y x' y' X Y U V X' Y' hp hp' ha he hb (by linarith) (by linarith)
      cy cy' hY hV hY' cY cV cY' sX sU sX' fun w z h => by have := gap w z h; tauto
  · exact jadro c x y x' y' X Y X' Y' U V hp hp' ha hb he sx sy
      cy cy' hY hY' hV cY cY' cV sX sX' sU gap
  · rw [abs_of_pos sX] at a1; rw [abs_of_pos sX'] at a2; linarith
theorem lemmaV {ι : Type*} [Fintype ι] {d : ι → ℝ²} (h : IsStar d) (u : ℝ²) (hu : ‖u‖ = 1)
    (c : ℝ) (hc : 1 / 2 ≤ c) :
    ((Finset.univ.filter fun i => c ≤ ⟪d i, u⟫_ℝ).card : ℤ) ≤
      (Finset.univ.filter fun i => ⟪d i, u⟫_ℝ ≤ -c).card + Fintype.card ι - 4 := by
  classical
  have ic : ∀ v w : ℝ², ⟪v, w⟫_ℝ = v 0 * w 0 + v 1 * w 1 := by
    intro v w; simp [PiLp.inner_apply, Fin.sum_univ_two]; ring
  have nc : ∀ v : ℝ², ‖v‖ = 1 ↔ v 0 ^ 2 + v 1 ^ 2 = 1 := by
    intro v
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_two]; simp
  have hu2 := (nc u).mp hu
  let y : ι → ℝ := fun i => ⟪d i, u⟫_ℝ
  let x : ι → ℝ := fun i => d i 1 * u 0 - d i 0 * u 1
  have hxy : ∀ i, x i ^ 2 + y i ^ 2 = 1 := by
    intro i
    simp only [x, y, ic]
    linear_combination (u 0 ^ 2 + u 1 ^ 2) * (nc _).mp (h.unit i) + hu2
  have s0 : ∀ k : Fin 2, ∑ i, d i k = 0 := by
    intro k
    have := congrArg (fun v : ℝ² => v k) h.sum
    simpa using this
  have sx : ∑ i, x i = 0 := by
    simp only [x, Finset.sum_sub_distrib, ← Finset.sum_mul, s0]; ring
  have sy : ∑ i, y i = 0 := by
    simp only [y, ic, Finset.sum_add_distrib, ← Finset.sum_mul, s0]; ring
  have gap : ∀ w z : ℝ, w ^ 2 + z ^ 2 = 1 → ∃ i, 1 / 2 ≤ x i * w + y i * z := by
    intro w z hwz
    obtain ⟨i, hi⟩ := h.gap !₂[z * u 0 - w * u 1, z * u 1 + w * u 0]
      ((nc _).mpr (by simp; linear_combination (w ^ 2 + z ^ 2) * hu2 + hwz))
    refine ⟨i, hi.trans_eq ?_⟩
    simp only [x, y, ic]; simp; ring
  have y1 : ∀ i, -1 ≤ y i := fun i => by nlinarith [hxy i, sq_nonneg (x i)]
  let K := Finset.univ.filter fun i => c ≤ y i
  let R := Finset.univ.filter fun i => ¬ c ≤ y i
  let J := R.filter fun i => y i ≤ -c
  let O := R.filter fun i => ¬ y i ≤ -c
  have hJ : (Finset.univ.filter fun i => ⟪d i, u⟫_ℝ ≤ -c) = J := by
    ext i
    simp only [J, R, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨fun hi => ⟨by change ¬ c ≤ ⟪d i, u⟫_ℝ; linarith, hi⟩, fun hi => hi.2⟩
  rw [hJ]
  change (K.card : ℤ) ≤ _
  have cKR : K.card + R.card = Fintype.card ι := Finset.card_filter_add_card_filter_not _
  have cJO : J.card + O.card = R.card := Finset.card_filter_add_card_filter_not _
  have sKR : ∑ i ∈ K, y i + (∑ i ∈ J, y i + ∑ i ∈ O, y i) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not, sy]
  have sxKR : ∑ i ∈ K, x i + (∑ i ∈ J, x i + ∑ i ∈ O, x i) = 0 := by
    rw [Finset.sum_filter_add_sum_filter_not, Finset.sum_filter_add_sum_filter_not, sx]
  have hK : ∀ i ∈ K, c ≤ y i := fun i hi => (Finset.mem_filter.mp hi).2
  have hO : ∀ i ∈ O, -c < y i := fun i hi => not_le.mp (Finset.mem_filter.mp hi).2
  have bK : K.card * c ≤ ∑ i ∈ K, y i := by
    simpa using Finset.card_nsmul_le_sum K y c hK
  have bJ : -(J.card : ℝ) ≤ ∑ i ∈ J, y i := by
    simpa using Finset.card_nsmul_le_sum J y (-1) fun i _ => y1 i
  have bO : -(O.card * c) ≤ ∑ i ∈ O, y i := by
    simpa using Finset.card_nsmul_le_sum O y (-c) fun i hi => (hO i hi).le
  have bO' : 0 < O.card → -(O.card * c) < ∑ i ∈ O, y i := by
    intro h0
    simpa using Finset.sum_lt_sum_of_nonempty (Finset.card_pos.mp h0) (f := fun _ => -c) hO
  have h5 := h.card
  by_contra hno
  have hviol : 2 * J.card + O.card ≤ 3 := by omega
  have h203 : K.card = 2 ∧ J.card = 0 ∧ O.card = 3 := by
    by_contra hne
    rcases Nat.eq_zero_or_pos J.card with j0 | j0
    · have hk : (O.card : ℝ) + 1 ≤ K.card ∨ 0 < O.card ∧ (O.card : ℝ) ≤ K.card := by
        have : O.card + 1 ≤ K.card ∨ 0 < O.card ∧ O.card ≤ K.card := by omega
        exact_mod_cast this
      rw [j0] at bJ
      rcases hk with hk | ⟨h0, hk⟩
      · norm_num at bJ; nlinarith
      · have := bO' h0; norm_num at bJ; nlinarith
    · have hj : J.card = 1 := by omega
      rw [hj] at bJ
      rcases Nat.eq_zero_or_pos O.card with o0 | o0
      · have hk : (4 : ℝ) ≤ K.card := by exact_mod_cast (by omega : 4 ≤ K.card)
        rw [o0] at bO; norm_num at bJ bO; nlinarith
      · have ho : O.card = 1 := by omega
        have hk : (3 : ℝ) ≤ K.card := by exact_mod_cast (by omega : 3 ≤ K.card)
        have := bO' o0
        rw [ho] at this; norm_num at bJ this; nlinarith
  obtain ⟨k2, j0, o3⟩ := h203
  obtain ⟨p, q, hpq, eK⟩ := Finset.card_eq_two.mp k2
  obtain ⟨a, b, e, hab, hae, hbe, eO⟩ := Finset.card_eq_three.mp o3
  have eJ := Finset.card_eq_zero.mp j0
  rw [eK, eJ, eO, Finset.sum_pair hpq, Finset.sum_empty,
    Finset.sum_insert (by simp [hab, hae]), Finset.sum_pair hbe] at sKR sxKR
  refine dva_tri c (x p) (y p) (x q) (y q) (x a) (y a) (x b) (y b) (x e) (y e)
    (hxy _) (hxy _) (hxy _) (hxy _) (hxy _) (by linarith) (by linarith)
    (hK p (by simp [eK])) (hK q (by simp [eK])) (hO a (by simp [eO])) (hO b (by simp [eO]))
    (hO e (by simp [eO])) fun w z hwz => ?_
  obtain ⟨i, hi⟩ := gap w z hwz
  have hi' : i ∈ K ∨ i ∈ J ∨ i ∈ O := by
    simp only [K, J, O, R, Finset.mem_filter, Finset.mem_univ, true_and]; tauto
  rw [eK, eJ, eO] at hi'
  simp only [Finset.mem_insert, Finset.mem_singleton, Finset.notMem_empty, false_or] at hi'
  rcases hi' with (rfl | rfl) | rfl | rfl | rfl <;> tauto
end LemmaV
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
theorem polorovina (a : ℝ²) (u : ℝ²) : Convex ℝ {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} := by
  have : {x : ℝ² | ⟪x - a, u⟫_ℝ ≤ 0} = {x : ℝ² | ⟪u, x⟫_ℝ ≤ ⟪u, a⟫_ℝ} := by
    ext x; simp [inner_sub_left, real_inner_comm]
  rw [this]
  exact convex_halfSpace_le (innerₛₗ ℝ u).isLinear _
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
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
theorem soucet {α : Type*} (T M Z B : Finset α) (q : α → α) (ψ : α → ℝ) (N : α → Prop)
    (hT : ∀ x ∈ T, q x ∈ T) (hp : ∀ x ∈ T, q (q x) = x) (h1 : ∀ x ∈ T, -1 ≤ ψ x)
    (h2 : ∀ x ∈ T, ¬ N x → 0 ≤ ψ x)
    (h3 : ∀ x ∈ T, N x → x ∉ M → 1 ≤ ψ (q x) ∨ (q x ∈ Z ∧ 0 ≤ ψ (q x)) ∨ q x ∈ B) :
    -(2 * (M.card : ℝ) + Z.card + 2 * B.card) ≤ ∑ x ∈ T, ψ x := by
  let i : Finset α → α → ℝ := fun S x => if x ∈ S then 1 else 0
  have i0 : ∀ S x, 0 ≤ i S x := fun S x => by simp only [i]; split_ifs <;> norm_num
  have i1 : ∀ {S x}, x ∈ S → i S x = 1 := fun h => if_pos h
  let l : α → ℝ := fun x => 2 * i M x + i Z x + 2 * i B x
  have l0 : ∀ x, 0 ≤ l x := fun x => by have := i0 M x; have := i0 Z x; have := i0 B x; positivity
  have neg : ∀ x ∈ T, N x → -(l x + l (q x)) ≤ ψ x + ψ (q x) := by
    intro x hx hN
    have a := h1 x hx
    have b := h1 _ (hT x hx)
    have := l0 x; have := l0 (q x)
    have := i0 M x; have := i0 Z x; have := i0 B x
    have := i0 M (q x); have := i0 Z (q x); have := i0 B (q x)
    by_cases hM : x ∈ M
    · have := i1 hM; simp only [l]; linarith
    · rcases h3 x hx hN hM with h | ⟨h, h'⟩ | h
      · linarith
      · have := i1 h; simp only [l]; linarith
      · have := i1 h; simp only [l]; linarith
  have pt : ∀ x ∈ T, -(l x + l (q x)) ≤ ψ x + ψ (q x) := by
    intro x hx
    by_cases hN : N x
    · exact neg x hx hN
    · by_cases hN' : N (q x)
      · have := neg _ (hT x hx) hN'; rw [hp x hx] at this; linarith
      · linarith [h2 x hx hN, h2 _ (hT x hx) hN', l0 x, l0 (q x)]
  have inv : ∀ g : α → ℝ, ∑ x ∈ T, g (q x) = ∑ x ∈ T, g x := fun g =>
    Finset.sum_nbij' q q hT hT hp hp fun _ _ => rfl
  have s := Finset.sum_le_sum pt
  have s1 : ∑ x ∈ T, (l x + l (q x)) = 2 * ∑ x ∈ T, l x := by
    rw [Finset.sum_add_distrib, inv l]; ring
  have s2 : ∑ x ∈ T, (ψ x + ψ (q x)) = 2 * ∑ x ∈ T, ψ x := by
    rw [Finset.sum_add_distrib, inv ψ]; ring
  rw [Finset.sum_neg_distrib, s1, s2] at s
  have ci : ∀ S : Finset α, ∑ x ∈ T, i S x ≤ S.card := fun S => by
    simp only [i]
    rw [Finset.sum_boole]
    exact Nat.cast_le.mpr (Finset.card_le_card fun x hx => (Finset.mem_filter.mp hx).2)
  have e : ∑ x ∈ T, l x = 2 * ∑ x ∈ T, i M x + ∑ x ∈ T, i Z x + 2 * ∑ x ∈ T, i B x := by
    simp only [l, Finset.sum_add_distrib, Finset.mul_sum]
  linarith [ci M, ci Z, ci B]
section
variable {C : Finset ℝ²} (hsep : Sep C)
noncomputable def st (d : {z // z ∈ contactDarts C}) : Finset {z // z ∈ contactDarts C} :=
  orbitOf (CombMap.phi (mapa C hsep)) d
def Uraf (c : ℝ²) (a : ℝ) (f : Finset {z // z ∈ contactDarts C}) : Prop := ∃ d ∈ f, a ≤ dist d.1.1 c
noncomputable def rS (c : ℝ²) (a : ℝ) (f : Finset {z // z ∈ contactDarts C}) : ℝ² :=
  if h : Uraf c a f then rad c h.choose.1.1 else 0
noncomputable def vah (r : ℝ²) (w : ℝ) (d : {z // z ∈ contactDarts C}) : ℝ :=
  (if ‖norm d + r‖ ≤ w then 1 else 0) - if ‖norm d - r‖ ≤ w then 1 else 0
noncomputable def psi0 (c : ℝ²) (a L w : ℝ) (f : Finset {z // z ∈ contactDarts C})
    (d : {z // z ∈ contactDarts C}) : ℝ :=
  if L ≤ f.card then 1 else if Uraf c a f then vah (rS c a f) w d else 1 / 5
noncomputable def psi (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (a b L w : ℝ)
    (d : {z // z ∈ contactDarts C}) : ℝ :=
  if d ∈ O then -1 else psi0 c a L w (st hsep d) d - if dist (stred d) c < b then 1 / 5 else 0
end
theorem jedn {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) {w : ℝ} (hw : 0 ≤ w) :
    (‖u + v‖ ≤ w ↔ 1 - w ^ 2 / 2 ≤ ⟪u, -v⟫_ℝ) ∧ (‖u - v‖ ≤ w ↔ ⟪u, -v⟫_ℝ ≤ -(1 - w ^ 2 / 2)) := by
  have a := norm_add_sq_real u v
  have b := norm_sub_sq_real u v
  rw [hu, hv] at a b
  rw [inner_neg_right, ← pow_le_pow_iff_left₀ (norm_nonneg _) hw two_ne_zero,
    ← pow_le_pow_iff_left₀ (norm_nonneg (u - v)) hw two_ne_zero, a, b]
  constructor <;> constructor <;> intro h <;> linarith
variable {A V I C : Finset ℝ²} (h : Sit A V I C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
include htri hO
theorem hvezda_vaha {f : Finset {z // z ∈ contactDarts C}} (hf : f ∈ hvezdy h.sepC O) {c : ℝ²}
    {a L w : ℝ} (ha : 0 < a) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    ∑ d ∈ f, psi0 c a L w f d ≤ (f.card : ℝ) - 4 + if L ≤ f.card then 4 else 0 := by
  obtain ⟨f1, f2, f3⟩ := (mem_hvezdy h htri hO).mp hf
  have f5 : (5 : ℝ) ≤ f.card := by exact_mod_cast f3
  unfold psi0
  split_ifs with hL hu
  · simp
  · have hr : ‖rS c a f‖ = 1 := by
      rw [rS, dif_pos hu]; exact rad_norm (ha.trans_le hu.choose_spec.2)
    have V := LemmaV.lemmaV (Most.A5 h htri hO f1 f2 f3) (-rS c a f) (by rw [norm_neg, hr])
      (1 - w ^ 2 / 2) (by nlinarith)
    have V : ((Finset.univ.filter fun i : f => 1 - w ^ 2 / 2 ≤ ⟪norm i.1, -rS c a f⟫_ℝ).card : ℝ) ≤
      (Finset.univ.filter fun i : f => ⟪norm i.1, -rS c a f⟫_ℝ ≤ -(1 - w ^ 2 / 2)).card +
        Fintype.card f - 4 := by exact_mod_cast V
    rw [← Finset.sum_coe_sort f]
    simp only [vah, Finset.sum_sub_distrib, Finset.sum_boole]
    have j := fun i : f => jedn (u := norm i.1) (norma_nor i.1) hr hw
    simp only [fun i : f => (j i).1, fun i : f => (j i).2]
    rw [Fintype.card_coe] at V
    linarith
  · rw [Finset.sum_const, nsmul_eq_mul]; linarith
theorem ucet_hvezd {c : ℝ²} {a b L w : ℝ} (ha : 0 < a) (hL : 0 < L) (hw : 0 ≤ w) (hw1 : w ≤ 1) :
    (V.card : ℝ) - exc h.sepC O ≤ 4 * ((kon h.sepC O).card / L) - (strany h.sepC O c b : ℝ) / 5 -
      ∑ d with Konec h.sepC O d, psi h.sepC O c a b L w d := by
  have s1 : ∑ d with Konec h.sepC O d, psi h.sepC O c a b L w d =
      ∑ d ∈ kon h.sepC O, psi0 c a L w (st h.sepC d) d - (strany h.sepC O c b : ℝ) / 5 - V.card := by
    rw [← Finset.sum_filter_add_sum_filter_not _ (· ∈ O)]
    have e1 : (Finset.univ.filter fun d => Konec h.sepC O d).filter (· ∈ O) = O := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun x => x.2, fun x => ⟨fun k => k.1 x, x⟩⟩
    have e2 : (Finset.univ.filter fun d => Konec h.sepC O d).filter (· ∉ O) = kon h.sepC O := by
      rw [Finset.filter_filter]; rfl
    rw [e1, e2, Finset.sum_congr rfl fun d hd => show psi h.sepC O c a b L w d = -1 from if_pos hd,
      Finset.sum_congr rfl fun d hd => show psi h.sepC O c a b L w d = psi0 c a L w (st h.sepC d) d -
        (if dist (stred d) c < b then 1 / 5 else 0) from if_neg (mem_kon.mp hd).2,
      Finset.sum_sub_distrib, Finset.sum_const, hO.card, ← Finset.sum_filter, Finset.sum_const]
    have e3 : (kon h.sepC O).filter (fun d => dist (stred d) c < b) =
        Finset.univ.filter fun d => Konec h.sepC O d ∧ d ∉ O ∧ dist (stred d) c < b := by
      rw [kon, Finset.filter_filter]; simp only [and_assoc]
    rw [e3, strany, nsmul_eq_mul, nsmul_eq_mul]; ring
  have s2 : ∑ d ∈ kon h.sepC O, psi0 c a L w (st h.sepC d) d ≤
      exc h.sepC O + 4 * ((kon h.sepC O).card / L) := by
    rw [soucet_kon h htri hO, exc_eq h htri hO]
    have t : ∀ f ∈ hvezdy h.sepC O, ∑ d ∈ f, psi0 c a L w (st h.sepC d) d ≤
        ((f.card : ℝ) - 4) + 4 * (∑ d ∈ f, (1 : ℝ)) / L := fun f hf => by
      have e : ∑ d ∈ f, psi0 c a L w (st h.sepC d) d = ∑ d ∈ f, psi0 c a L w f d :=
        Finset.sum_congr rfl fun d hd => by
          rw [st, orb_eq ((mem_hvezdy h htri hO).mp hf).1 hd]
      rw [e, Finset.sum_const, nsmul_eq_mul, mul_one]
      refine (hvezda_vaha h htri hO hf ha hw hw1).trans (add_le_add le_rfl ?_)
      split_ifs with q
      · rw [le_div_iff₀ hL]; linarith
      · positivity
    refine (Finset.sum_le_sum t).trans_eq ?_
    rw [Finset.sum_add_distrib, ← Finset.sum_div, ← Finset.mul_sum,
      ← soucet_kon h htri hO fun _ => 1, Finset.sum_const, nsmul_eq_mul, mul_one, mul_div_assoc]
  linarith
theorem stena_mala {f : Finset {z // z ∈ contactDarts C}}
    (hf : f ∈ orbitsOf (CombMap.phi (mapa C h.sepC))) (hne : f ≠ O)
    {d g : {z // z ∈ contactDarts C}} (hd : d ∈ f) (hg : g ∈ f) : dist g.1.1 d.1.1 ≤ f.card := by
  obtain ⟨e, θ, he0, -, -, hsur, hφ, -⟩ := A6_od h htri hO hf hne hd
  obtain ⟨n, hn, rfl⟩ := hsur g hg
  have key : ∀ n : ℕ, dist (e n).1.1 (e 0).1.1 ≤ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have hp : (e n).1.1 = (e (n + 1)).1.2 := by rw [← hφ n]; exact phi1 h.sepC _
      have h1 := (H1Planar.mem_contactDarts.mp (e (n + 1)).2).2.2
      rw [← hp] at h1
      have := dist_triangle (e (n + 1)).1.1 (e n).1.1 (e 0).1.1
      push_cast; linarith
  rw [← he0]
  exact (key n).trans (by exact_mod_cast hn.le)
end VetaL
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most
open scoped Classical
variable {C : Finset ℝ²} {hsep : Sep C} {O : Finset {z // z ∈ contactDarts C}}
theorem sqrt3 : 1.73 < √3 := (lt_sqrt (by norm_num)).mpr (by norm_num)
theorem oblouk {a b a' b' t : ℝ} (ht1 : t ≤ 1 / 200) (ex : a ^ 2 + b ^ 2 = 1)
    (ey : a' ^ 2 + b' ^ 2 = 1) (x1 : 1 / 2 - t ≤ |a|) (x2 : |a| < 1 / 2) (y1 : 1 / 2 - t ≤ |a'|)
    (y2 : |a'| < 1 / 2) (ha : 0 ≤ a ↔ 0 ≤ a') (hb : 0 ≤ b ↔ 0 ≤ b') :
    (a - a') ^ 2 + (b - b') ^ 2 ≤ (2 * t) ^ 2 := by
  have da : |a - a'| ≤ t := by
    rcases le_or_gt 0 a with q | q
    · have q' := ha.mp q
      rw [abs_of_nonneg q] at x1 x2; rw [abs_of_nonneg q'] at y1 y2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
    · have q' : a' < 0 := not_le.mp fun h => absurd (ha.mpr h) (not_le.mpr q)
      rw [abs_of_neg q] at x1 x2; rw [abs_of_neg q'] at y1 y2
      exact abs_le.mpr ⟨by linarith, by linarith⟩
  have ab : |a ^ 2 - a' ^ 2| ≤ t := by
    rw [sq_sub_sq, abs_mul]
    have h1 : |a + a'| ≤ 1 := (abs_add_le a a').trans (by linarith)
    calc |a + a'| * |a - a'| ≤ 1 * t := mul_le_mul h1 da (abs_nonneg _) zero_le_one
      _ = t := one_mul t
  have qa : a ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith only [abs_nonneg a, x2]
  have qa' : a' ^ 2 < 1 / 4 := by rw [← sq_abs]; nlinarith only [abs_nonneg a', y2]
  have hbs : 1 ≤ |b + b'| := by
    rcases le_or_gt 0 b with q | q
    · have q' := hb.mp q
      have : 1 / 2 ≤ b := by nlinarith only [q, ex, qa]
      have : 1 / 2 ≤ b' := by nlinarith only [q', ey, qa']
      rw [abs_of_nonneg (by linarith)]; linarith
    · have q' : b' < 0 := not_le.mp fun h => absurd (hb.mpr h) (not_le.mpr q)
      have : b ≤ -(1 / 2) := by nlinarith only [q, ex, qa]
      have : b' ≤ -(1 / 2) := by nlinarith only [q', ey, qa']
      rw [abs_of_neg (by linarith)]; linarith
  have db : |b - b'| ≤ t := by
    have e : b ^ 2 - b' ^ 2 = -(a ^ 2 - a' ^ 2) := by linarith
    have h1 := ab
    rw [← abs_neg, ← e, sq_sub_sq, abs_mul] at h1
    exact (le_mul_of_one_le_left (abs_nonneg _) hbs).trans h1
  have h1 := sq_le_sq' (by linarith [abs_nonneg (a - a')]) da
  have h2 := sq_le_sq' (by linarith [abs_nonneg (b - b')]) db
  rw [sq_abs] at h1 h2
  nlinarith only [h1, h2, sq_nonneg t]
variable (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  (hO : O ∈ orbitsOf (CombMap.phi (mapa C hsep))) (h3 : A3h hsep O)
include htri hO h3
theorem svazek {S : Finset {z // z ∈ contactDarts C}} {n₀ q₀ : ℝ²} {ρ : ℝ} (hn : ‖n₀‖ = 1) (hρ : 0 ≤ ρ)
    (hS : ∀ d ∈ S, Konec hsep O d ∧ ‖norm d - n₀‖ ≤ 1 / 100 ∧ dist d.1.2 q₀ ≤ ρ ∧
      3 * ρ + 1 ≤ pocetK hsep O d) : (S.card : ℝ) ≤ 20 * (9 * ρ + 5) := by
  have s3 := sqrt3
  set e₀ : ℝ² := !₂[-(n₀ 1), n₀ 0] with he₀
  have he : ‖e₀‖ = 1 := by
    rw [Pasy.nc] at hn ⊢; simp only [he₀]; simp; linarith
  have hen : ⟪e₀, n₀⟫_ℝ = 0 := by rw [Pasy.ic]; simp [he₀]; ring
  set q := q₀ + ρ • n₀ with hq
  set L := 9 / 2 * ρ + 1 with hL
  have key := (B5_usecka htri hO h3 (S := S) (p := q - L • e₀) (q := q + L • e₀)
    (fun d hd => ⟨(hS d hd).1, ?_⟩) fun d hd hd' => ?_).1
  · have : dist (q - L • e₀) (q + L • e₀) = 9 * ρ + 2 := by
      rw [dist_eq_norm, show q - L • e₀ - (q + L • e₀) = (-(2 * L)) • e₀ by module, norm_smul, he,
        mul_one, Real.norm_eq_abs, abs_neg, abs_of_nonneg (by rw [hL]; positivity), hL]; ring
    rw [this] at key; linarith
  · obtain ⟨-, h1, h2, h4⟩ := hS d hd
    have hp := pas_pocetK (hsep := hsep) (O := O) d
    set k := pocetK hsep O d with hk
    have J := jePas htri hO h3 hp
    set P : ℕ → ℝ² := fun i => ((tau hsep)^[i] d).1.2 with hP
    have step : ∀ i < k, 0.85 ≤ ⟪P (i + 1) - P i, n₀⟫_ℝ := fun i hi => by
      have a := J.slozka hi
      have b := abs_real_inner_le_norm (P (i + 1) - P i) (norm d - n₀)
      rw [J.krok i hi, one_mul, inner_sub_right] at b
      have := (abs_le.mp b).2
      change √3 / 2 < ⟪P (i + 1) - P i, norm d⟫_ℝ at a
      linarith
    let f : ℕ → ℝ := fun i => ⟪P i - q, n₀⟫_ℝ
    have fs : ∀ i, f (i + 1) - f i = ⟪P (i + 1) - P i, n₀⟫_ℝ := fun i => by
      simp only [f]; rw [← inner_sub_left]; congr 1; abel
    have nn : ⟪n₀, n₀⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, hn, one_pow]
    have f0 : -2 * ρ ≤ f 0 ∧ f 0 ≤ 0 := by
      have b := abs_real_inner_le_norm (P 0 - q₀) n₀
      rw [hn, mul_one, ← dist_eq_norm] at b
      have b' := abs_le.mp (b.trans h2)
      have : f 0 = ⟪P 0 - q₀, n₀⟫_ℝ - ρ := by
        simp only [f, hq]
        rw [← sub_sub, inner_sub_left, real_inner_smul_left, nn, mul_one]
      constructor <;> linarith
    have fi : ∀ i ≤ k, f 0 + 0.85 * i ≤ f i := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ i ih =>
        intro hi
        have := ih (by omega)
        have := step i (by omega)
        have := fs i
        push_cast; linarith
    have ex : ∃ i, i ≤ k ∧ 0 < f i := ⟨k, le_rfl, by have := fi k le_rfl; linarith⟩
    obtain ⟨hik, hipos⟩ := Nat.find_spec ex
    have hmin := fun j (hj : j < Nat.find ex) => Nat.find_min ex hj
    cases hi : Nat.find ex with
    | zero => rw [hi] at hipos; linarith [f0.2]
    | succ j =>
      rw [hi] at hik hipos hmin
      have hj : j < k := hik
      have fj : f j ≤ 0 := by
        by_contra! hc; exact hmin j (Nat.lt_succ_self j) ⟨hj.le, hc⟩
      have hji : (j : ℝ) ≤ 2.4 * ρ := by have := fi j hj.le; linarith
      have hden : 0 < f (j + 1) - f j := by linarith
      set s := -f j / (f (j + 1) - f j) with hs
      have s0 : 0 ≤ s := div_nonneg (by linarith) hden.le
      have s1 : s ≤ 1 := (div_le_one hden).mpr (by linarith)
      set z := P j + s • (P (j + 1) - P j) with hz
      have zn : ⟪z - q, n₀⟫_ℝ = 0 := by
        have : z - q = (P j - q) + s • (P (j + 1) - P j) := by rw [hz]; abel
        rw [this, inner_add_left, real_inner_smul_left, ← fs, hs]
        change f j + _ = 0
        field_simp; ring
      have zd : ‖z - q‖ ≤ L := by
        have a1 := Pasy.delka J.krok (Nat.zero_le j) hj.le
        have a2 : ‖s • (P (j + 1) - P j)‖ ≤ 1 := by
          rw [norm_smul, J.krok j hj, mul_one, Real.norm_eq_abs, abs_of_nonneg s0]; exact s1
        have a3 : ‖P 0 - q₀‖ ≤ ρ := by rw [← dist_eq_norm]; exact h2
        have a4 : ‖ρ • n₀‖ = ρ := by rw [norm_smul, hn, mul_one, Real.norm_eq_abs, abs_of_nonneg hρ]
        have : z - q = (P j - P 0) + s • (P (j + 1) - P j) + (P 0 - q₀) - ρ • n₀ := by
          rw [hz, hq]; abel
        rw [this]
        have b1 := norm_sub_le ((P j - P 0) + s • (P (j + 1) - P j) + (P 0 - q₀)) (ρ • n₀)
        have b2 := norm_add_le ((P j - P 0) + s • (P (j + 1) - P j)) (P 0 - q₀)
        have b3 := norm_add_le (P j - P 0) (s • (P (j + 1) - P j))
        simp only [Nat.sub_zero] at a1
        rw [hL]; linarith
      refine ⟨j, hj, z, ?_, ?_⟩
      ·
        set r := ⟪z - q, e₀⟫_ℝ with hr
        have rl : |r| ≤ L := by
          have := abs_real_inner_le_norm (z - q) e₀
          rw [he, mul_one] at this; exact this.trans zd
        have L0 : 0 < L := by rw [hL]; positivity
        have ze : z - q = r • e₀ := by
          have h1' := (Pasy.nc n₀).mp hn
          have zn' := zn
          rw [Pasy.ic] at zn'
          ext i
          rw [hr, Pasy.ic]
          fin_cases i
          · simp [he₀] at zn' ⊢; linear_combination (-(z 0 - q 0)) * h1' + n₀ 0 * zn'
          · simp [he₀] at zn' ⊢; linear_combination (-(z 1 - q 1)) * h1' + n₀ 1 * zn'
        obtain ⟨r1, r2⟩ := abs_le.mp rl
        rw [segment_eq_image']
        refine ⟨(r + L) / (2 * L), ⟨div_nonneg (by linarith) (by linarith),
          (div_le_one (by linarith)).mpr (by linarith)⟩, ?_⟩
        have : z = q + r • e₀ := by rw [← ze]; abel
        rw [this]
        have c1 : (r + L) / (2 * L) * (2 * L) = r + L := by field_simp
        have : q + L • e₀ - (q - L • e₀) = (2 * L) • e₀ := by module
        simp only [this]
        rw [smul_smul, c1]; module
      · have v1 : P j ∈ obal hsep (CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d)) :=
          subset_convexHull ℝ _ ⟨_, .rfl, rfl⟩
        have v2 : P (j + 1) ∈ obal hsep (CombMap.alpha (mapa C hsep) ((tau hsep)^[j] d)) := by
          refine subset_convexHull ℝ _ ⟨CombMap.phi (mapa C hsep) ((tau hsep)^[j + 1] d), ?_,
            phi1 hsep _⟩
          rw [Function.iterate_succ_apply']
          exact Equiv.Perm.sameCycle_apply_right.mpr (Equiv.Perm.sameCycle_apply_right.mpr
            (Equiv.Perm.sameCycle_apply_right.mpr .rfl))
        exact (convex_convexHull ℝ _).add_smul_sub_mem v1 v2 ⟨s0, s1⟩
  · have a := (hS d hd).2.1
    have b := (hS _ hd').2.1
    have e : norm (druhy hsep O d) = -norm d := by
      ext i
      simp only [Most.norm, vek_druhy htri hO h3]
      fin_cases i <;> simp
    rw [e] at b
    have c1 := norm_add_le (norm d - n₀) (-norm d - n₀)
    have c2 : norm d - n₀ + (-norm d - n₀) = (-2 : ℝ) • n₀ := by module
    rw [c2, norm_smul, hn] at c1
    norm_num at c1
    linarith
noncomputable def kriz (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C})
    (x : {z // z ∈ contactDarts C}) (i : ℕ) : {z // z ∈ contactDarts C} :=
  druhy hsep O (CombMap.phi (mapa C hsep) (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] x)))
theorem kosy_phi {d : {z // z ∈ contactDarts C}} (hd : Kosy hsep O d) :
    Kosy hsep O (CombMap.phi (mapa C hsep) d) := by
  refine ⟨fun h' => hd.1 ((phi_mem hO _).mp h'), ?_⟩
  rw [← hd.2]
  exact congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl))
theorem pas_zpet {g : {z // z ∈ contactDarts C}} (hg : Kosy hsep O g) :
    Pas hsep O (druhy hsep O g) (pocetK hsep O g + 1) ∧
      CombMap.alpha (mapa C hsep) ((tau hsep)^[pocetK hsep O g] (druhy hsep O g)) = g := by
  have hp := pas_pocetK (hsep := hsep) (O := O) g
  set m := pocetK hsep O g with hm
  have z := fun j (hj : j ≤ m) => zpet hp hj
  have ks : ∀ p ≤ m, Kosy hsep O ((tau hsep)^[p] g) := by
    intro p hpm
    cases p with
    | zero => exact hg
    | succ p => rw [Function.iterate_succ_apply']; exact kosy_tau hO (hp p (by omega))
  constructor
  · intro j hj
    change Kosy hsep O (CombMap.alpha (mapa C hsep) ((tau hsep)^[j]
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[m] g))))
    rw [z j (by omega)]
    exact ks (m - j) (by omega)
  · change CombMap.alpha (mapa C hsep) ((tau hsep)^[m]
      (CombMap.alpha (mapa C hsep) ((tau hsep)^[m] g))) = g
    rw [z m le_rfl, Nat.sub_self]; rfl
theorem kriz_vek {x : {z // z ∈ contactDarts C}} {i : ℕ} (hi : i < pocetK hsep O x) :
    |⟪vek x, vek (kriz hsep O x i)⟫_ℝ| =
      |⟪vek (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] x)), vek (CombMap.phi (mapa C hsep)
        (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] x)))⟫_ℝ| ∧
    |⟪vek x, vek (kriz hsep O x i)⟫_ℝ| < 1 / 2 := by
  have hp := pas_pocetK (hsep := hsep) (O := O) x
  have e : |⟪vek x, vek (kriz hsep O x i)⟫_ℝ| =
      |⟪vek (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] x)), vek (CombMap.phi (mapa C hsep)
        (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] x)))⟫_ℝ| := by
    rw [kriz, vek_druhy htri hO h3, vek_alpha, vek_tau htri hO h3 hp hi.le, inner_neg_right,
      inner_neg_left]
  exact ⟨e, e ▸ (A4 htri hO h3 (hp i hi)).2.1⟩
theorem kriz_inj {x : {z // z ∈ contactDarts C}} {i j : ℕ} (hi : i < pocetK hsep O x)
    (hj : j < pocetK hsep O x) (e : kriz hsep O x i = kriz hsep O x j) : i = j := by
  have hp := pas_pocetK (hsep := hsep) (O := O) x
  obtain ⟨a1, a2⟩ := pas_zpet htri hO h3 (kosy_phi htri hO h3 (hp i hi))
  obtain ⟨b1, b2⟩ := pas_zpet htri hO h3 (kosy_phi htri hO h3 (hp j hj))
  have ho := (kriz_vek htri hO h3 hi).2
  change Pas hsep O (kriz hsep O x i) _ at a1
  change CombMap.alpha (mapa C hsep) ((tau hsep)^[_] (kriz hsep O x i)) = _ at a2
  change Pas hsep O (kriz hsep O x j) _ at b1
  change CombMap.alpha (mapa C hsep) ((tau hsep)^[_] (kriz hsep O x j)) = _ at b2
  rw [← e] at b1 b2
  generalize kriz hsep O x i = l at a1 a2 b1 b2 ho
  generalize pocetK hsep O (CombMap.phi (mapa C hsep)
    (CombMap.alpha (mapa C hsep) ((tau hsep)^[i] x))) = m at a1 a2
  generalize pocetK hsep O (CombMap.phi (mapa C hsep)
    (CombMap.alpha (mapa C hsep) ((tau hsep)^[j] x))) = m' at b1 b2
  have P : Pas hsep O l (max m m' + 1) := by
    rcases le_total m m' with q | q
    · rwa [max_eq_right q]
    · rwa [max_eq_left q]
  have nx : ⟪vek x, vek x⟫_ℝ = 1 := by rw [real_inner_self_eq_norm_sq, norma_vek, one_pow]
  refine (B3 htri hO h3 hp P (fun a ha b hb => ⟨fun q => ?_, fun q => ?_⟩) hi hj
    (i' := m) (j' := m') (by omega) (by omega) ?_ ?_).1
  · have := congrArg vek q
    rw [vek_tau htri hO h3 P hb.le, vek_tau htri hO h3 hp ha.le] at this
    rw [this, nx] at ho; norm_num at ho
  · have := congrArg vek q
    rw [vek_alpha, vek_tau htri hO h3 P hb.le, vek_tau htri hO h3 hp ha] at this
    rw [neg_eq_iff_eq_neg.mp this, inner_neg_right, nx] at ho; norm_num at ho
  · rw [a2]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
  · rw [b2]; exact Equiv.Perm.sameCycle_apply_right.mpr .rfl
theorem smery {M : Finset {z // z ∈ contactDarts C}} {c : ℝ²} {D ρ t K : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (ht : 0 < t) (ht1 : t ≤ 1 / 200) (hK : 3 * (ρ + D * t) + 1 ≤ K)
    (hM : ∀ x ∈ M, Konec hsep O x ∧ K ≤ pocetK hsep O x ∧ dist x.1.2 (c - (D / 2) • norm x) ≤ ρ)
    (l : {z // z ∈ contactDarts C}) :
    ((M.filter fun x => 1 / 2 - t ≤ |⟪vek x, vek l⟫_ℝ| ∧ |⟪vek x, vek l⟫_ℝ| < 1 / 2).card : ℝ) ≤
      80 * (9 * (ρ + D * t) + 5) := by
  set S := M.filter fun x => 1 / 2 - t ≤ |⟪vek x, vek l⟫_ℝ| ∧ |⟪vek x, vek l⟫_ℝ| < 1 / 2 with hS
  let s : {z // z ∈ contactDarts C} → Bool × Bool := fun x =>
    (decide (0 ≤ ⟪vek x, vek l⟫_ℝ), decide (0 ≤ ⟪vek x, norm l⟫_ℝ))
  have fib : ∀ b : Bool × Bool, ((S.filter fun x => s x = b).card : ℝ) ≤ 20 * (9 * (ρ + D * t) + 5) := by
    intro b
    rcases (S.filter fun x => s x = b).eq_empty_or_nonempty with e | ⟨y, hy⟩
    · rw [e, Finset.card_empty, Nat.cast_zero]; positivity
    obtain ⟨hy, yb⟩ := Finset.mem_filter.mp hy
    obtain ⟨hy, y1, y2⟩ := Finset.mem_filter.mp hy
    refine svazek htri hO h3 (n₀ := norm y) (q₀ := c - (D / 2) • norm y) (norma_nor y)
      (by positivity) fun x hx => ?_
    obtain ⟨hx, xb⟩ := Finset.mem_filter.mp hx
    obtain ⟨hx, x1, x2⟩ := Finset.mem_filter.mp hx
    obtain ⟨m1, m2, m3⟩ := hM x hx
    have dn : ‖norm x - norm y‖ ≤ 2 * t := by
      have nl := (Pasy.nc _).mp (norma_vek l)
      have nx := (Pasy.nc _).mp (norma_vek x)
      have ny := (Pasy.nc _).mp (norma_vek y)
      have hb := xb.trans yb.symm
      simp only [s, Prod.mk.injEq, decide_eq_decide] at hb
      set a := ⟪vek x, vek l⟫_ℝ with ha
      set a' := ⟪vek y, vek l⟫_ℝ with ha'
      set b := ⟪vek x, norm l⟫_ℝ with hbb
      set b' := ⟪vek y, norm l⟫_ℝ with hbb'
      have ex : a ^ 2 + b ^ 2 = 1 := by
        rw [ha, hbb, Pasy.ic, Pasy.ic]; simp only [Most.norm]; simp
        linear_combination (vek x 0 ^ 2 + vek x 1 ^ 2) * nl + nx
      have ey : a' ^ 2 + b' ^ 2 = 1 := by
        rw [ha', hbb', Pasy.ic, Pasy.ic]; simp only [Most.norm]; simp
        linear_combination (vek y 0 ^ 2 + vek y 1 ^ 2) * nl + ny
      have ed : ‖norm x - norm y‖ ^ 2 = (a - a') ^ 2 + (b - b') ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, ha, ha', hbb, hbb', Pasy.ic, Pasy.ic,
          Pasy.ic, Pasy.ic]
        simp only [Most.norm, Real.norm_eq_abs, sq_abs]; simp
        linear_combination (-((vek x 0 - vek y 0) ^ 2 + (vek x 1 - vek y 1) ^ 2)) * nl
      refine abs_le_of_sq_le_sq' ?_ (by positivity) |>.2
      rw [ed]
      exact oblouk ht1 ex ey x1 x2 y1 y2 hb.1 hb.2
    refine ⟨m1, by linarith, ?_, hK.trans m2⟩
    have e : dist (c - (D / 2) • norm x) (c - (D / 2) • norm y) ≤ D * t := by
      rw [dist_eq_norm, show c - (D / 2) • norm x - (c - (D / 2) • norm y) =
        (D / 2) • (norm y - norm x) by module, norm_smul, Real.norm_eq_abs,
        abs_of_nonneg (by positivity), norm_sub_rev]
      nlinarith
    exact (dist_triangle _ _ _).trans (add_le_add m3 e)
  have h1 := Finset.card_eq_sum_card_fiberwise (s := S) (t := Finset.univ) (f := s)
    fun _ _ => Finset.mem_coe.mpr (Finset.mem_univ _)
  rw [h1]
  push_cast
  refine (Finset.sum_le_sum fun b _ => fib b).trans_eq ?_
  rw [Finset.sum_const, nsmul_eq_mul]
  simp; ring
theorem cleny {M : Finset {z // z ∈ contactDarts C}} {c : ℝ²} {D ρ t K : ℝ} (hD : 0 ≤ D) (hρ : 0 ≤ ρ)
    (ht : 0 < t) (ht1 : t ≤ 1 / 200) (hK : 3 * (ρ + D * t) + 1 ≤ K)
    (hM : ∀ x ∈ M, Konec hsep O x ∧ K ≤ pocetK hsep O x ∧ dist x.1.2 (c - (D / 2) • norm x) ≤ ρ) :
    M.card * K ≤ (Finset.univ.filter fun d => Konec hsep O d).card * (80 * (9 * (ρ + D * t) + 5)) +
      (∑ d with Kosy hsep O d, (1 / 2 - |⟪vek d, vek (CombMap.phi (mapa C hsep) d)⟫_ℝ|)) / t := by
  set T := Finset.univ.filter fun d => Konec hsep O d
  let J : Finset ((_ : {z // z ∈ contactDarts C}) × ℕ) := M.sigma fun x => Finset.range (pocetK hsep O x)
  let g : ((_ : {z // z ∈ contactDarts C}) × ℕ) → {z // z ∈ contactDarts C} := fun p =>
    CombMap.alpha (mapa C hsep) ((tau hsep)^[p.2] p.1)
  let q : ((_ : {z // z ∈ contactDarts C}) × ℕ) → Prop := fun p =>
    1 / 2 - t ≤ |⟪vek p.1, vek (kriz hsep O p.1 p.2)⟫_ℝ|
  have mJ : ∀ p ∈ J, p.1 ∈ M ∧ p.2 < pocetK hsep O p.1 := fun p hp => by
    obtain ⟨a, b⟩ := Finset.mem_sigma.mp hp; exact ⟨a, Finset.mem_range.mp b⟩
  have lo : M.card * K ≤ J.card := by
    rw [Finset.card_sigma]; push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    exact Finset.sum_le_sum fun x hx => by rw [Finset.card_range]; exact (hM x hx).2.1
  have sp := Finset.card_filter_add_card_filter_not (s := J) q
  have far : ((J.filter fun p => ¬ q p).card : ℝ) ≤
      (∑ d with Kosy hsep O d, (1 / 2 - |⟪vek d, vek (CombMap.phi (mapa C hsep) d)⟫_ℝ|)) / t := by
    rw [le_div_iff₀ ht, ← nsmul_eq_mul, ← Finset.sum_const]
    have inj : Set.InjOn g (J.filter fun p => ¬ q p) := by
      rintro ⟨x, i⟩ hp ⟨y, j⟩ hp' e
      obtain ⟨a, a'⟩ := mJ _ (Finset.mem_filter.mp hp).1
      obtain ⟨b, b'⟩ := mJ _ (Finset.mem_filter.mp hp').1
      change x ∈ M at a
      change i < _ at a'
      change y ∈ M at b
      change j < _ at b'
      have e1 := (CombMap.alpha (mapa C hsep)).injective e
      obtain rfl : x = y := stejna_hrana hO (hM x a).1 (hM y b).1 a'.le b'.le e1
      obtain rfl : i = j := bez_opakovani htri hO h3 (pas_pocetK x) a' b' (by
        rw [show (tau hsep)^[i] x = (tau hsep)^[j] x from e1])
      rfl
    calc _ ≤ ∑ p ∈ J.filter (fun p => ¬ q p),
          (1 / 2 - |⟪vek (g p), vek (CombMap.phi (mapa C hsep) (g p))⟫_ℝ|) := by
          refine Finset.sum_le_sum fun p hp => ?_
          obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
          rw [← (kriz_vek htri hO h3 (mJ p hp).2).1]
          linarith [not_le.mp hq]
      _ = ∑ d ∈ (J.filter fun p => ¬ q p).image g,
          (1 / 2 - |⟪vek d, vek (CombMap.phi (mapa C hsep) d)⟫_ℝ|) :=
          (Finset.sum_image (f := fun d => 1 / 2 - |⟪vek d, vek (CombMap.phi (mapa C hsep) d)⟫_ℝ|)
            inj).symm
      _ ≤ _ := by
          refine Finset.sum_le_sum_of_subset_of_nonneg (fun d hd => ?_) fun d hd _ => ?_
          · obtain ⟨p, hp, rfl⟩ := Finset.mem_image.mp hd
            exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,
              pas_pocetK p.1 p.2 (mJ p (Finset.mem_filter.mp hp).1).2⟩
          · have := (A4 htri hO h3 (Finset.mem_filter.mp hd).2).2.1
            linarith
  have near : ((J.filter q).card : ℝ) ≤ T.card * (80 * (9 * (ρ + D * t) + 5)) := by
    rw [Finset.card_eq_sum_card_fiberwise (t := T) (f := fun p => kriz hsep O p.1 p.2) fun p _ =>
      Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, druhy_konec htri hO h3 _⟩)]
    push_cast
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun l _ => le_trans (Nat.cast_le.mpr ?_)
      (smery htri hO h3 hD hρ ht ht1 hK hM l)
    refine Finset.card_le_card_of_injOn (fun p => p.1) (fun p hp => ?_) ?_
    · obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp, hq⟩ := Finset.mem_filter.mp hp
      obtain ⟨a, b⟩ := mJ p hp
      have := (kriz_vek htri hO h3 b).2
      simp only [q] at hq
      change kriz hsep O p.1 p.2 = l at hl
      rw [hl] at this hq
      exact Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨a, hq, this⟩)
    · rintro ⟨x, i⟩ hp ⟨y, j⟩ hp' e
      obtain ⟨hp, hl⟩ := Finset.mem_filter.mp hp
      obtain ⟨hp', hl'⟩ := Finset.mem_filter.mp hp'
      obtain ⟨-, b⟩ := mJ _ (Finset.mem_filter.mp hp).1
      obtain ⟨-, b'⟩ := mJ _ (Finset.mem_filter.mp hp').1
      change x = y at e
      subst e
      change i < _ at b
      change j < _ at b'
      change kriz hsep O x i = l at hl
      change kriz hsep O x j = l at hl'
      obtain rfl := kriz_inj htri hO h3 b b' (hl.trans hl'.symm)
      rfl
  have sp' : ((J.filter q).card : ℝ) + (J.filter fun p => ¬ q p).card = J.card := by
    exact_mod_cast sp
  linarith
end VetaL
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
structure Par (D β h L H w s κ η : ℝ) : Prop where
  D0 : 0 < D
  h0 : 0 ≤ h
  L1 : 1 ≤ L
  b1 : β ≤ 1 / 100
  H0 : h + L + 1 ≤ H
  H1 : 100 * H ≤ β * D
  s0 : 84 * H ≤ s * D
  w0 : η + s ≤ w
  e0 : 0 ≤ η
  k0 : w + s ≤ κ
  k1 : κ ≤ 1 / 100
structure Geo {C : Finset ℝ²} (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (D H η : ℝ) : Prop where
  hor : ∀ p ∈ C, dist p c ≤ D / 2 + H
  dol : ∀ d ∈ O, D / 2 - H ≤ dist d.1.1 c ∧ D / 2 - H ≤ dist d.1.2 c
  nor : ∀ d ∈ O, ‖norm d - rad c d.1.1‖ ≤ η ∧ ‖norm d - rad c d.1.2‖ ≤ η
variable {A V I C : Finset ℝ²} (h : Sit A V I C)
  (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
  {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
  {c : ℝ²} {D β hh L H w s κ η : ℝ} (P : Par D β hh L H w s κ η) (G : Geo O c D H η)
def Zap (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (a L w : ℝ)
    (d : {z // z ∈ contactDarts C}) : Prop :=
  d ∈ O ∨ (d ∉ O ∧ ((st hsep d).card : ℝ) < L ∧ Uraf c a (st hsep d) ∧ ‖norm d - rS c a (st hsep d)‖ ≤ w)
noncomputable def Okraj (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (a w s : ℝ) :
    Finset {z // z ∈ contactDarts C} :=
  (kon hsep O).filter fun d => w < ‖norm d + rS c a (st hsep d)‖ ∧ ‖norm d + rS c a (st hsep d)‖ ≤ w + s
noncomputable def Mezi (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (b a : ℝ) :
    Finset {z // z ∈ contactDarts C} :=
  (kon hsep O).filter fun d => b ≤ dist (stred d) c ∧ dist (stred d) c < a
noncomputable def Clen (hsep : Sep C) (O : Finset {z // z ∈ contactDarts C}) (c : ℝ²) (a L w r : ℝ) :
    Finset {z // z ∈ contactDarts C} :=
  Finset.univ.filter fun d => Konec hsep O d ∧ Zap hsep O c a L w d ∧
    ∃ i ≤ pocetK hsep O d, dist ((tau hsep)^[i] d).1.2 c ≤ r
theorem stred_1 (d : {z // z ∈ contactDarts C}) (c : ℝ²) : dist d.1.1 c - 1 / 2 ≤ dist (stred d) c := by
  have h1 : dist d.1.1 (stred d) = 1 / 2 := by
    rw [stred, dist_left_midpoint, (H1Planar.mem_contactDarts.mp d.2).2.2]; norm_num
  have := dist_triangle d.1.1 (stred d) c
  linarith
include P in
theorem Par.bD : β * D ≤ D / 100 := by have := mul_le_mul_of_nonneg_right P.b1 P.D0.le; linarith
include htri hO P
theorem melka {d : {z // z ∈ contactDarts C}} (hd : d ∉ O) (hL : ((st h.sepC d).card : ℝ) < L)
    (hU : Uraf c (D / 2 - hh) (st h.sepC d)) :
    ‖rS c (D / 2 - hh) (st h.sepC d)‖ = 1 ∧
    ∀ p, p = d.1.1 ∨ p = d.1.2 → D / 2 - hh - L ≤ dist p c ∧
      ‖rS c (D / 2 - hh) (st h.sepC d) - rad c p‖ ≤ 8 * L / D := by
  have hD := P.D0
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  have hf : st h.sepC d ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) :=
    (H1Planar.mem_orbitsOf_iff _).mpr ⟨d, rfl⟩
  have hne : st h.sepC d ≠ O := fun e => hd (e ▸ self_orb h.sepC d)
  obtain ⟨v1, v2⟩ := hU.choose_spec
  have hr : rS c (D / 2 - hh) (st h.sepC d) = rad c hU.choose.1.1 := dif_pos hU
  set v := hU.choose with hv
  have v0 : 0 < dist v.1.1 c := by linarith
  refine ⟨by rw [hr]; exact rad_norm v0, fun p hp => ?_⟩
  have hpv : dist v.1.1 p ≤ L := by
    rcases hp with rfl | rfl
    · exact (stena_mala h htri hO hf hne (self_orb h.sepC d) v1).trans hL.le
    · rw [← phi1 h.sepC d]
      exact (stena_mala h htri hO hf hne (phi_ve_stene h.sepC hf (self_orb h.sepC d)) v1).trans hL.le
  have := dist_triangle v.1.1 p c
  have p0 : D / 2 - hh - L ≤ dist p c := by linarith
  refine ⟨p0, ?_⟩
  rw [hr]
  refine (rad_lip hD (by linarith) (by linarith)).trans ?_
  exact div_le_div_of_nonneg_right (by linarith) hD.le
theorem psi_ge (d : {z // z ∈ contactDarts C}) :
    -1 ≤ psi h.sepC O c (D / 2 - hh) ((1 / 2 - β) * D) L w d := by
  have hD := P.D0
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  unfold psi psi0
  split_ifs with h1 h2 h3 h4 h5 h6
  all_goals try norm_num
  · obtain ⟨-, m⟩ := melka h htri hO P h1 (not_le.mp h2) h4
    have := (m _ (.inl rfl)).1
    have := stred_1 d c
    linarith
  · unfold vah; split_ifs <;> norm_num
theorem psi_nezap {d : {z // z ∈ contactDarts C}} (hd : ¬ Zap h.sepC O c (D / 2 - hh) L w d) :
    0 ≤ psi h.sepC O c (D / 2 - hh) ((1 / 2 - β) * D) L w d := by
  have hD := P.D0
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  have h1 : d ∉ O := fun k => hd (.inl k)
  unfold psi psi0
  rw [if_neg h1]
  by_cases h2 : L ≤ (st h.sepC d).card
  · rw [if_pos h2]; split_ifs <;> norm_num
  by_cases h4 : Uraf c (D / 2 - hh) (st h.sepC d)
  · obtain ⟨-, m⟩ := melka h htri hO P h1 (not_le.mp h2) h4
    have := (m _ (.inl rfl)).1
    have := stred_1 d c
    rw [if_neg h2, if_pos h4, if_neg (by linarith), vah,
      if_neg fun k => hd (.inr ⟨h1, not_le.mp h2, h4, k⟩)]
    split_ifs <;> norm_num
  · rw [if_neg h2, if_neg h4]; split_ifs <;> norm_num
include G
theorem zap_geo {d : {z // z ∈ contactDarts C}} (hd : Zap h.sepC O c (D / 2 - hh) L w d) :
    |dist d.1.2 c - D / 2| ≤ H ∧ ‖norm d - rad c d.1.2‖ ≤ w + 8 * L / D := by
  have hD := P.D0
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  have a5 := P.w0
  have hL : 0 ≤ 8 * L / D := by positivity
  have hs : 0 ≤ s := by
    by_contra! hc
    have := P.s0; nlinarith
  have up := G.hor _ (H1Planar.mem_contactDarts.mp d.2).2.1
  rcases hd with hd | ⟨h1, h2, h3, h4⟩
  · exact ⟨abs_le.mpr ⟨by linarith [(G.dol d hd).2], by linarith⟩, by linarith [(G.nor d hd).2]⟩
  · obtain ⟨-, m⟩ := melka h htri hO P h1 h2 h3
    obtain ⟨m1, m2⟩ := m _ (.inr rfl)
    exact ⟨abs_le.mpr ⟨by linarith, by linarith⟩,
      (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add h4 m2)⟩
theorem cil {x : {z // z ∈ contactDarts C}} (hK : Konec h.sepC O x)
    (hx : Zap h.sepC O c (D / 2 - hh) L w x)
    (hM : x ∉ Clen h.sepC O c (D / 2 - hh) L w ((1 / 2 - β / 2) * D)) :
    1 ≤ psi h.sepC O c (D / 2 - hh) ((1 / 2 - β) * D) L w (druhy h.sepC O x) ∨
    (druhy h.sepC O x ∈ Mezi h.sepC O c ((1 / 2 - β) * D) (D / 2 - hh) ∧
      0 ≤ psi h.sepC O c (D / 2 - hh) ((1 / 2 - β) * D) L w (druhy h.sepC O x)) ∨
    druhy h.sepC O x ∈ Okraj h.sepC O c (D / 2 - hh) w s := by
  have hD := P.D0
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  have a5 := P.w0; have a6 := P.s0; have a7 := P.k0; have a8 := P.k1; have a9 := P.e0
  have h3 := h.a3h htri hO
  have hs : 0 ≤ s := by by_contra! hc; nlinarith
  have L8 : 8 * L / D ≤ s := by rw [div_le_iff₀ hD]; linarith
  obtain ⟨g1, g2⟩ := zap_geo h htri hO P G hx
  have J := jePas htri hO.1 h3 (pas_pocetK (hsep := h.sepC) (O := O) x)
  have ky : Konec h.sepC O (druhy h.sepC O x) := druhy_konec htri hO.1 h3 x
  have far : ∀ i ≤ pocetK h.sepC O x, (1 / 2 - β / 2) * D < dist ((tau h.sepC)^[i] x).1.2 c := by
    intro i hi
    by_contra! hc
    exact hM (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hK, hx, i, hi, hc⟩)
  have kr := kratky J hD P.b1 (by linarith) a2 g1 P.k1 (g2.trans (by linarith)) far _ le_rfl
  have pn := (posun_norm J (le_refl (pocetK h.sepC O x))).2
  have fk := far _ le_rfl
  have ny : norm (druhy h.sepC O x) = -norm x := by
    ext i
    simp only [Most.norm, vek_druhy htri hO.1 h3]
    fin_cases i <;> simp
  have y1 : (druhy h.sepC O x).1.1 = ((tau h.sepC)^[pocetK h.sepC O x] x).1.2 := rfl
  change ⟪((tau h.sepC)^[pocetK h.sepC O x] x).1.2 - x.1.2, norm x⟫_ℝ ≤ _ ∧
    dist ((tau h.sepC)^[pocetK h.sepC O x] x).1.2 c ≤
      dist x.1.2 c - 0.3 * ⟪((tau h.sepC)^[pocetK h.sepC O x] x).1.2 - x.1.2, norm x⟫_ℝ at kr
  change ‖((tau h.sepC)^[pocetK h.sepC O x] x).1.2 - x.1.2‖ ≤
    1.16 * ⟪((tau h.sepC)^[pocetK h.sepC O x] x).1.2 - x.1.2, norm x⟫_ℝ at pn
  rw [← y1] at kr pn fk
  set y := druhy h.sepC O x with hy
  set t := ⟪y.1.1 - x.1.2, norm x⟫_ℝ with ht
  obtain ⟨k1, k2⟩ := kr
  obtain ⟨g3, g4⟩ := abs_le.mp g1
  have ry : ‖rad c y.1.1 - rad c x.1.2‖ ≤ 8 * (1.16 * t) / D := by
    refine (rad_lip hD (by nlinarith) (by linarith)).trans ?_
    rw [dist_eq_norm]
    exact div_le_div_of_nonneg_right (by linarith) hD.le
  have nx : ‖norm x‖ = 1 := norma_nor x
  have nd : ¬ dist (stred y) c < (1 / 2 - β) * D := by
    have := stred_1 y c
    rw [not_lt]; nlinarith
  unfold psi psi0
  by_cases hyO : y ∈ O
  ·
    exfalso
    have e1 := (G.nor y hyO).1
    rw [ny] at e1
    have e2 : 8 * (1.16 * t) / D ≤ 0.2 := by rw [div_le_iff₀ hD]; nlinarith
    have e3 : (-2 : ℝ) • norm x =
        (-norm x - rad c y.1.1) + (rad c y.1.1 - rad c x.1.2) - (norm x - rad c x.1.2) := by module
    have e4 : (2 : ℝ) = ‖(-norm x - rad c y.1.1) + (rad c y.1.1 - rad c x.1.2) -
        (norm x - rad c x.1.2)‖ := by rw [← e3, norm_smul, nx]; norm_num
    have e5 := norm_sub_le ((-norm x - rad c y.1.1) + (rad c y.1.1 - rad c x.1.2))
      (norm x - rad c x.1.2)
    have e6 := norm_add_le (-norm x - rad c y.1.1) (rad c y.1.1 - rad c x.1.2)
    linarith
  rw [if_neg hyO, if_neg nd, sub_zero]
  by_cases hyL : L ≤ (st h.sepC y).card
  · rw [if_pos hyL]; exact .inl le_rfl
  rw [if_neg hyL]
  by_cases hyU : Uraf c (D / 2 - hh) (st h.sepC y)
  · rw [if_pos hyU]
    obtain ⟨m0, m⟩ := melka h htri hO P hyO (not_le.mp hyL) hyU
    obtain ⟨m1, m2⟩ := m _ (.inl rfl)
    set r := rS c (D / 2 - hh) (st h.sepC y) with hr
    have t7 : t ≤ 7 * H := by linarith
    have q : ‖norm y + r‖ ≤ w + s := by
      have e : norm y + r = (r - rad c y.1.1) + (rad c y.1.1 - rad c x.1.2) - (norm x - rad c x.1.2) := by
        rw [ny]; abel
      rw [e]
      have e5 := norm_sub_le ((r - rad c y.1.1) + (rad c y.1.1 - rad c x.1.2)) (norm x - rad c x.1.2)
      have e6 := norm_add_le (r - rad c y.1.1) (rad c y.1.1 - rad c x.1.2)
      have e7 : 8 * L / D + 8 * (1.16 * t) / D + 8 * L / D ≤ s := by
        rw [← add_div, ← add_div, div_le_iff₀ hD]; linarith
      linarith
    by_cases hq : ‖norm y + r‖ ≤ w
    · left
      have : ¬ ‖norm y - r‖ ≤ w := fun hc => by
        have e : (2 : ℝ) • r = (norm y + r) - (norm y - r) := by module
        have e4 : (2 : ℝ) = ‖(norm y + r) - (norm y - r)‖ := by rw [← e, norm_smul, m0]; norm_num
        have := norm_sub_le (norm y + r) (norm y - r)
        linarith
      rw [vah, if_pos hq, if_neg this, sub_zero]
    · exact .inr (.inr (Finset.mem_filter.mpr ⟨mem_kon.mpr ⟨ky, hyO⟩, not_le.mp hq, q⟩))
  · rw [if_neg hyU]
    refine .inr (.inl ⟨Finset.mem_filter.mpr ⟨mem_kon.mpr ⟨ky, hyO⟩, not_lt.mp nd, ?_⟩, by norm_num⟩)
    have hf : st h.sepC y ∈ orbitsOf (CombMap.phi (mapa C h.sepC)) :=
      (H1Planar.mem_orbitsOf_iff _).mpr ⟨y, rfl⟩
    unfold Uraf at hyU
    push Not at hyU
    have v1 := hyU y (self_orb h.sepC y)
    have v2 := hyU _ (phi_ve_stene h.sepC hf (self_orb h.sepC y))
    rw [phi1 h.sepC y] at v2
    exact mem_ball.mp ((convex_ball c (D / 2 - hh)).midpoint_mem (mem_ball.mpr v1) (mem_ball.mpr v2))
theorem ucet : (V.card : ℝ) - exc h.sepC O ≤ 4 * ((kon h.sepC O).card / L) -
    (strany h.sepC O c ((1 / 2 - β) * D) : ℝ) / 5 +
    (2 * (Clen h.sepC O c (D / 2 - hh) L w ((1 / 2 - β / 2) * D)).card +
      (Mezi h.sepC O c ((1 / 2 - β) * D) (D / 2 - hh)).card +
      2 * (Okraj h.sepC O c (D / 2 - hh) w s).card) := by
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  have a5 := P.w0; have a6 := P.s0; have a7 := P.k0; have a8 := P.k1; have a9 := P.e0
  have hD := P.D0
  have hs : 0 ≤ s := by by_contra! hc; nlinarith
  have h3 := h.a3h htri hO
  have mk : ∀ {x}, x ∈ (Finset.univ.filter fun d => Konec h.sepC O d) ↔ Konec h.sepC O x := by simp
  have u := ucet_hvezd h htri hO (c := c) (a := D / 2 - hh) (b := (1 / 2 - β) * D) (L := L) (w := w)
    (by linarith) (by linarith) (by linarith) (by linarith)
  have v := soucet (Finset.univ.filter fun d => Konec h.sepC O d)
    (Clen h.sepC O c (D / 2 - hh) L w ((1 / 2 - β / 2) * D))
    (Mezi h.sepC O c ((1 / 2 - β) * D) (D / 2 - hh)) (Okraj h.sepC O c (D / 2 - hh) w s)
    (druhy h.sepC O) (psi h.sepC O c (D / 2 - hh) ((1 / 2 - β) * D) L w)
    (Zap h.sepC O c (D / 2 - hh) L w) (fun x _ => mk.mpr (druhy_konec htri hO.1 h3 x))
    (fun x hx => (druhy_druhy hO.1 (mk.mp hx)).1) (fun x _ => psi_ge h htri hO P x)
    (fun x _ hx => psi_nezap h htri hO P hx)
    (fun x hx hz hm => cil h htri hO P G (mk.mp hx) hz hm)
  linarith
theorem clen_le {t : ℝ} (ht : 0 < t) (ht1 : t ≤ 1 / 200)
    (hK : 3 * (D / 2 * κ + H + D * t) + 1 ≤ β * D / 4) :
    (Clen h.sepC O c (D / 2 - hh) L w ((1 / 2 - β / 2) * D)).card * (β * D / 4) ≤
      (V.card + (kon h.sepC O).card) * (80 * (9 * (D / 2 * κ + H + D * t) + 5)) +
      (∑ d with Kosy h.sepC O d, (1 / 2 - |⟪vek d, vek (CombMap.phi (mapa C h.sepC) d)⟫_ℝ|)) / t := by
  have b := P.bD; have a1 := P.H0; have a2 := P.H1; have a3 := P.h0; have a4 := P.L1
  have a5 := P.w0; have a6 := P.s0; have a7 := P.k0; have a8 := P.k1; have a9 := P.e0
  have hD := P.D0
  have hs : 0 ≤ s := by by_contra! hc; nlinarith
  have L8 : 8 * L / D ≤ s := by rw [div_le_iff₀ hD]; linarith
  have h3 := h.a3h htri hO
  have ct : ((Finset.univ.filter fun d => Konec h.sepC O d).card : ℝ) = V.card + (kon h.sepC O).card := by
    have := Finset.card_filter_add_card_filter_not
      (s := Finset.univ.filter fun d => Konec h.sepC O d) (· ∈ O)
    have e1 : (Finset.univ.filter fun d => Konec h.sepC O d).filter (· ∈ O) = O := by
      ext d; simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      exact ⟨fun x => x.2, fun x => ⟨fun k => k.1 x, x⟩⟩
    have e2 : (Finset.univ.filter fun d => Konec h.sepC O d).filter (· ∉ O) = kon h.sepC O := by
      rw [Finset.filter_filter]; rfl
    rw [e1, e2, hO.card] at this
    exact_mod_cast this.symm
  rw [← ct]
  refine cleny htri hO.1 h3 (c := c) hD.le (by nlinarith) ht ht1 hK fun x hx => ?_
  obtain ⟨-, kx, zx, i, hi, hix⟩ := Finset.mem_filter.mp hx
  obtain ⟨g1, g2⟩ := zap_geo h htri hO P G zx
  obtain ⟨g3, g4⟩ := abs_le.mp g1
  refine ⟨kx, ?_, start_blizko hD.le (by linarith) g1 (g2.trans (by linarith))⟩
  have J := jePas htri hO.1 h3 (pas_pocetK (hsep := h.sepC) (O := O) x)
  have dl := Pasy.delka (p := fun i => ((tau h.sepC)^[i] x).1.2) J.krok (Nat.zero_le i) hi
  change ‖((tau h.sepC)^[i] x).1.2 - x.1.2‖ ≤ _ at dl
  rw [← dist_eq_norm, Nat.sub_zero] at dl
  have tr := dist_triangle x.1.2 ((tau h.sepC)^[i] x).1.2 c
  rw [dist_comm x.1.2 ((tau h.sepC)^[i] x).1.2] at tr
  have : (i : ℝ) ≤ pocetK h.sepC O x := by exact_mod_cast hi
  nlinarith
end VetaL
end
section
namespace Rafek
open Real MeasureTheory intervalIntegral Set
open scoped NNReal
variable {h : ℝ → ℝ} {K : ℝ≥0}
noncomputable def har (a b x : ℝ) : ℝ := a * cos x + b * sin x
theorem har_deriv (a b x : ℝ) : HasDerivAt (har a b) (har b (-a) x) x := by
  have := ((hasDerivAt_cos x).const_mul a).add ((hasDerivAt_sin x).const_mul b)
  have e : har b (-a) x = a * -sin x + b * cos x := by unfold har; ring
  rw [e]; exact this
end Rafek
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
open Set Metric EuclideanGeometry Filter MeasureTheory Real
open scoped InnerProductSpace Topology BigOperators ENNReal
open OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H1_R1 (inner_coord dist_sq)
open LemmaS (kriz)
namespace Sirka
noncomputable def pr (θ : ℝ) (p : ℝ²) : ℝ := p 0 * cos θ + p 1 * sin θ
theorem pr_eq_inner (θ : ℝ) (p : ℝ²) : pr θ p = ⟪p, !₂[cos θ, sin θ]⟫_ℝ := by
  rw [inner_coord]; simp [pr]
noncomputable def sirka (A : Finset ℝ²) (hA : A.Nonempty) (θ : ℝ) : ℝ := A.sup' hA (pr θ) - A.inf' hA (pr θ)
theorem bez_krizeni (a b x y : ℝ²) (u0 u1 t : ℝ)
    (h1 : 0 < kriz a b x) (h2 : 0 ≤ kriz a b y) (h3 : 0 < kriz x y a) (h4 : 0 ≤ kriz x y b)
    (ha : a 0 * u0 + a 1 * u1 < t) (hb : t < b 0 * u0 + b 1 * u1)
    (hx : x 0 * u0 + x 1 * u1 < t) (hy : t < y 0 * u0 + y 1 * u1) : False := by
  have key : (y 0 * u0 + y 1 * u1 - t) * kriz a b x + (t - (x 0 * u0 + x 1 * u1)) * kriz a b y
      + (b 0 * u0 + b 1 * u1 - t) * kriz x y a + (t - (a 0 * u0 + a 1 * u1)) * kriz x y b = 0 := by
    unfold kriz; ring
  have := mul_pos (sub_pos.mpr hy) h1
  have := mul_nonneg (sub_pos.mpr hx).le h2
  have := mul_pos (sub_pos.mpr hb) h3
  have := mul_nonneg (sub_pos.mpr ha).le h4
  linarith
theorem var_le (f : ℕ → ℝ) (m : ℕ) (mn mx : ℝ) (hb : ∀ i, mn ≤ f i ∧ f i ≤ mx)
    (hd : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f i < t → t < f (i + 1) → f j < t → t < f (j + 1) →
      False) :
    ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0 ≤ mx - mn := by
  have hmm : 0 ≤ mx - mn := sub_nonneg.mpr ((hb 0).1.trans (hb 0).2)
  have h1 : volume (⋃ i ∈ Finset.range m, Ioo (f i) (f (i + 1)))
      = ∑ i ∈ Finset.range m, volume (Ioo (f i) (f (i + 1))) :=
    measure_biUnion_finset (fun i hi j hj hij => Set.disjoint_left.mpr fun t h1 h2 =>
      hd i (Finset.mem_range.mp (Finset.mem_coe.mp hi)) j (Finset.mem_range.mp (Finset.mem_coe.mp hj))
        hij t h1.1 h1.2 h2.1 h2.2)
      (fun _ _ => measurableSet_Ioo)
  have h2 : volume (⋃ i ∈ Finset.range m, Ioo (f i) (f (i + 1))) ≤ volume (Icc mn mx) :=
    measure_mono (Set.iUnion₂_subset fun i _ x hx =>
      ⟨(hb i).1.trans hx.1.le, hx.2.le.trans (hb (i + 1)).2⟩)
  have h3 : ∀ x : ℝ, ENNReal.ofReal x = ENNReal.ofReal (max x 0) := fun x => by
    rcases le_total x 0 with h | h
    · rw [max_eq_right h, ENNReal.ofReal_of_nonpos h, ENNReal.ofReal_zero]
    · rw [max_eq_left h]
  have h4 : ∑ i ∈ Finset.range m, volume (Ioo (f i) (f (i + 1)))
      = ENNReal.ofReal (∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0) := by
    rw [ENNReal.ofReal_sum_of_nonneg (fun i _ => le_max_right _ _)]
    exact Finset.sum_congr rfl fun i _ => by rw [Real.volume_Ioo, h3]
  rw [h1, h4, Real.volume_Icc] at h2
  exact (ENNReal.ofReal_le_ofReal_iff hmm).mp h2
theorem var_abs_le (f : ℕ → ℝ) (m : ℕ) (mn mx : ℝ) (hb : ∀ i, mn ≤ f i ∧ f i ≤ mx)
    (hu : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f i < t → t < f (i + 1) → f j < t → t < f (j + 1) →
      False)
    (hdn : ∀ i < m, ∀ j < m, i ≠ j → ∀ t, f (i + 1) < t → t < f i → f (j + 1) < t → t < f j →
      False) :
    ∑ i ∈ Finset.range m, |f (i + 1) - f i| ≤ 2 * (mx - mn) := by
  have h1 := var_le f m mn mx hb hu
  have h2 : ∑ i ∈ Finset.range m, max (-f (i + 1) - -f i) 0 ≤ -mn - -mx :=
    var_le (fun i => -f i) m (-mx) (-mn)
      (fun i => ⟨neg_le_neg (hb i).2, neg_le_neg (hb i).1⟩)
      (fun i hi j hj hij t a b c d => hdn i hi j hj hij (-t) (by linarith) (by linarith)
        (by linarith) (by linarith))
  have h3 : ∀ x y : ℝ, |x - y| = max (x - y) 0 + max (-x - -y) 0 := fun x y => by
    rcases le_total (x - y) 0 with h | h
    · rw [abs_of_nonpos h, max_eq_right h, max_eq_left (by linarith)]; ring
    · rw [abs_of_nonneg h, max_eq_left h, max_eq_right (by linarith)]; ring
  calc ∑ i ∈ Finset.range m, |f (i + 1) - f i|
      = ∑ i ∈ Finset.range m, max (f (i + 1) - f i) 0
        + ∑ i ∈ Finset.range m, max (-f (i + 1) - -f i) 0 := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ => h3 _ _
    _ ≤ 2 * (mx - mn) := by linarith
theorem var_abs_ge (f : ℕ → ℝ) (m a b : ℕ) (hper : f m = f 0) (hab : a ≤ b) (hbm : b ≤ m) :
    2 * |f b - f a| ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := by
  have t : ∀ n, ∑ i ∈ Finset.range n, (f (i + 1) - f i) = f n - f 0 := Finset.sum_range_sub f
  have s1 : ∑ i ∈ Finset.Ico a b, |f (i + 1) - f i| = ∑ i ∈ Finset.range b, |f (i + 1) - f i|
      - ∑ i ∈ Finset.range a, |f (i + 1) - f i| := Finset.sum_Ico_eq_sub _ hab
  have s2 : ∑ i ∈ Finset.Ico b m, |f (i + 1) - f i| = ∑ i ∈ Finset.range m, |f (i + 1) - f i|
      - ∑ i ∈ Finset.range b, |f (i + 1) - f i| := Finset.sum_Ico_eq_sub _ hbm
  have t1 : ∑ i ∈ Finset.Ico a b, (f (i + 1) - f i) = f b - f a := by
    rw [Finset.sum_Ico_eq_sub _ hab, t, t]; ring
  have t2 : ∑ i ∈ Finset.Ico b m, (f (i + 1) - f i) = f 0 - f b := by
    rw [Finset.sum_Ico_eq_sub _ hbm, t, t, hper]; ring
  have a0 : |∑ i ∈ Finset.range a, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.range a, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have a1 : |∑ i ∈ Finset.Ico a b, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.Ico a b, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  have a2 : |∑ i ∈ Finset.Ico b m, (f (i + 1) - f i)| ≤ ∑ i ∈ Finset.Ico b m, |f (i + 1) - f i| :=
    Finset.abs_sum_le_sum_abs _ _
  rw [t] at a0
  rw [t1] at a1
  rw [t2] at a2
  have e : |f b - f a| ≤ |f a - f 0| + |f 0 - f b| := by
    rw [abs_sub_comm (f b) (f a)]
    calc |f a - f b| = |(f a - f 0) + (f 0 - f b)| := by congr 1; ring
      _ ≤ _ := abs_add_le _ _
  linarith
theorem int_abs_cos : ∫ θ in (0:ℝ)..π, |cos θ| = 2 := by
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun θ => |cos θ|) volume a b := fun a b =>
    (continuous_abs.comp continuous_cos).intervalIntegrable a b
  rw [← intervalIntegral.integral_add_adjacent_intervals (hi 0 (π / 2)) (hi (π / 2) π)]
  have h1 : ∫ θ in (0:ℝ)..π / 2, |cos θ| = ∫ θ in (0:ℝ)..π / 2, cos θ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by positivity)] at hx
      exact abs_of_nonneg (cos_nonneg_of_mem_Icc ⟨by linarith [hx.1, pi_pos], hx.2⟩)
  have h2 : ∫ θ in π / 2..π, |cos θ| = ∫ θ in π / 2..π, -cos θ :=
    intervalIntegral.integral_congr fun x hx => by
      rw [uIcc_of_le (by linarith [pi_pos])] at hx
      exact abs_of_nonpos (cos_nonpos_of_pi_div_two_le_of_le hx.1 (by linarith [hx.2, pi_pos]))
  rw [h1, h2, intervalIntegral.integral_neg, integral_cos, integral_cos]
  simp; norm_num
theorem int_abs_lin (a b : ℝ) (h : a ^ 2 + b ^ 2 = 1) :
    ∫ θ in (0:ℝ)..π, |a * cos θ + b * sin θ| = 2 := by
  obtain ⟨φ, hφ⟩ := (Complex.norm_eq_one_iff ⟨a, b⟩).mp (by
    rw [Complex.norm_eq_sqrt_sq_add_sq]
    show √(a ^ 2 + b ^ 2) = 1
    rw [h, Real.sqrt_one])
  have ha : a = cos φ := by
    have := congrArg Complex.re hφ
    rw [Complex.exp_ofReal_mul_I_re] at this; exact this.symm
  have hb : b = sin φ := by
    have := congrArg Complex.im hφ
    rw [Complex.exp_ofReal_mul_I_im] at this; exact this.symm
  have e : ∀ θ, |a * cos θ + b * sin θ| = (fun x => |cos x|) (θ - φ) := fun θ => by
    rw [ha, hb]; show _ = |cos (θ - φ)|; rw [cos_sub]; congr 1; ring
  have hp : Function.Periodic (fun x => |cos x|) π := fun x => by simp [cos_add_pi]
  simp_rw [e]
  rw [intervalIntegral.integral_comp_sub_right (fun x => |cos x|) φ]
  have := hp.intervalIntegral_add_eq (0 - φ) 0
  rw [show (0:ℝ) - φ + π = π - φ by ring, zero_add] at this
  rw [this]; exact int_abs_cos
theorem int_strana (a b : ℝ²) (h : dist a b = 1) : ∫ θ in (0:ℝ)..π, |pr θ b - pr θ a| = 2 := by
  have h2 := dist_sq a b
  rw [h] at h2
  have e : ∀ θ, |pr θ b - pr θ a| = |(b 0 - a 0) * cos θ + (b 1 - a 1) * sin θ| := fun θ => by
    unfold pr; congr 1; ring
  simp_rw [e]
  exact int_abs_lin _ _ (by nlinarith)
theorem sirka_le (A : Finset ℝ²) (hA : A.Nonempty) (θ : ℝ) :
    sirka A hA θ ≤ diam (A : Set ℝ²) := by
  obtain ⟨p, hp, h1⟩ := Finset.exists_mem_eq_sup' hA (pr θ)
  obtain ⟨q, hq, h2⟩ := Finset.exists_mem_eq_inf' hA (pr θ)
  unfold sirka
  rw [h1, h2]
  refine le_trans ?_ (dist_le_diam_of_mem A.finite_toSet.isBounded hp hq)
  have h3 := dist_sq p q
  have key : (p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2 - (pr θ p - pr θ q) ^ 2
      = ((p 0 - q 0) * sin θ - (p 1 - q 1) * cos θ) ^ 2 := by
    unfold pr
    linear_combination (-((p 0 - q 0) ^ 2 + (p 1 - q 1) ^ 2)) * sin_sq_add_cos_sq θ
  by_contra hlt
  push Not at hlt
  nlinarith [dist_nonneg (x := p) (y := q),
    sq_nonneg ((p 0 - q 0) * sin θ - (p 1 - q 1) * cos θ)]
theorem sirka_spojita (A : Finset ℝ²) (hA : A.Nonempty) : Continuous (sirka A hA) := by
  unfold sirka
  exact (Continuous.finset_sup'_apply hA fun p _ => by unfold pr; fun_prop).sub
    (Continuous.finset_inf'_apply hA fun p _ => by unfold pr; fun_prop)
theorem c_mem (A V : Finset ℝ²) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²) (hper : ∀ i, c (i + m) = c i)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A) (i : ℕ) : c i ∈ A := by
  have hp : ∀ k, c (i % m + k * m) = c (i % m) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.succ_mul, ← add_assoc, hper, ih]
  have := hp (i / m)
  rw [Nat.mod_add_div'] at this
  rw [this]
  exact hVA ((hV _).mpr ⟨_, Nat.mod_lt _ hm, rfl⟩)
theorem kriz_nonneg (A : Finset ℝ²) (a b r : ℝ²) (hr : r ∈ A)
    (h : ∀ r ∈ A, r ≠ a → r ≠ b → 0 < kriz a b r) : 0 ≤ kriz a b r := by
  by_cases h1 : r = a
  · rw [h1]; unfold kriz; nlinarith
  by_cases h2 : r = b
  · rw [h2]; unfold kriz; nlinarith
  exact (h r hr h1 h2).le
theorem dve_sirky (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²)
    (hper : ∀ i, c (i + m) = c i) (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A)
    (hull : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²))
    (hc : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r) (θ : ℝ) :
    ∑ i ∈ Finset.range m, |pr θ (c (i + 1)) - pr θ (c i)| = 2 * sirka A hA θ := by
  have hcA := c_mem A V m hm c hper hV hVA
  set f : ℕ → ℝ := fun i => pr θ (c i) with hf
  have hkn : ∀ i j, 0 ≤ kriz (c i) (c (i + 1)) (c j) := fun i j =>
    kriz_nonneg A _ _ _ (hcA j) (hc i)
  refine le_antisymm ?_ ?_
  ·
    refine var_abs_le f m _ _ (fun i => ⟨Finset.inf'_le (pr θ) (hcA i), Finset.le_sup' (pr θ) (hcA i)⟩) ?_ ?_
    · intro i hi j hj hij t a1 a2 b1 b2
      refine bez_krizeni (c i) (c (i + 1)) (c j) (c (j + 1)) (cos θ) (sin θ) t
        (hc i _ (hcA j) (fun h => hij (hinj j hj i hi h).symm) fun h => ?_) (hkn i (j + 1))
        (hc j _ (hcA i) (fun h => hij (hinj i hi j hj h)) fun h => ?_) (hkn j (i + 1))
        a1 a2 b1 b2
      · simp only [hf] at a2 b1; rw [h] at b1; linarith
      · simp only [hf] at a1 b2; rw [h] at a1; linarith
    · intro i hi j hj hij t a1 a2 b1 b2
      simp only [hf, pr] at a1 a2 b1 b2
      refine bez_krizeni (c i) (c (i + 1)) (c j) (c (j + 1)) (-cos θ) (-sin θ) (-t)
        (hc i _ (hcA j) (fun h => hij (hinj j hj i hi h).symm) fun h => ?_) (hkn i (j + 1))
        (hc j _ (hcA i) (fun h => hij (hinj i hi j hj h)) fun h => ?_) (hkn j (i + 1))
        (by linarith) (by linarith) (by linarith) (by linarith)
      · rw [h] at b2; linarith
      · rw [h] at a2; linarith
  ·
    have hne : (Finset.range m).Nonempty := Finset.nonempty_range_iff.mpr hm.ne'
    obtain ⟨ia, hia, hia'⟩ := Finset.exists_mem_eq_sup' hne f
    obtain ⟨ib, hib, hib'⟩ := Finset.exists_mem_eq_inf' hne f
    have hlin : IsLinearMap ℝ (pr θ) :=
      ⟨fun x y => by simp [pr]; ring, fun k x => by simp [pr]; ring⟩
    have hsup : A.sup' hA (pr θ) ≤ f ia := Finset.sup'_le _ _ fun p hp => by
      have hs : (V : Set ℝ²) ⊆ {x | pr θ x ≤ f ia} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (hV x).mp hx
        rw [← hia']; exact Finset.le_sup' f (Finset.mem_range.mpr hi)
      exact convexHull_min hs (convex_halfSpace_le hlin _) (hull hp)
    have hinf : f ib ≤ A.inf' hA (pr θ) := Finset.le_inf' _ _ fun p hp => by
      have hs : (V : Set ℝ²) ⊆ {x | f ib ≤ pr θ x} := fun x hx => by
        obtain ⟨i, hi, rfl⟩ := (hV x).mp hx
        rw [← hib']; exact Finset.inf'_le f (Finset.mem_range.mpr hi)
      exact convexHull_min hs (convex_halfSpace_ge hlin _) (hull hp)
    have hper0 : f m = f 0 := by
      have := hper 0
      rw [zero_add] at this
      simp only [hf, this]
    have hia2 := (Finset.mem_range.mp hia).le
    have hib2 := (Finset.mem_range.mp hib).le
    have hv : 2 * |f ia - f ib| ≤ ∑ i ∈ Finset.range m, |f (i + 1) - f i| := by
      rcases le_total ia ib with h | h
      · rw [abs_sub_comm]; exact var_abs_ge f m ia ib hper0 h hib2
      · exact var_abs_ge f m ib ia hper0 h hia2
    have := le_abs_self (f ia - f ib)
    unfold sirka
    linarith
theorem int_sirka (A V : Finset ℝ²) (hA : A.Nonempty) (m : ℕ) (hm : 0 < m) (c : ℕ → ℝ²)
    (hper : ∀ i, c (i + m) = c i) (hinj : ∀ i < m, ∀ j < m, c i = c j → i = j)
    (hV : ∀ x, x ∈ V ↔ ∃ i < m, c i = x) (hVA : V ⊆ A)
    (hull : (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²))
    (hc : ∀ i, ∀ r ∈ A, r ≠ c i → r ≠ c (i + 1) → 0 < kriz (c i) (c (i + 1)) r)
    (hd : ∀ i, dist (c i) (c (i + 1)) = 1) :
    ∫ θ in (0:ℝ)..π, sirka A hA θ = m := by
  have e : ∀ θ, sirka A hA θ
      = (1 / 2) * ∑ i ∈ Finset.range m, |pr θ (c (i + 1)) - pr θ (c i)| := fun θ => by
    rw [dve_sirky A V hA m hm c hper hinj hV hVA hull hc θ]; ring
  simp_rw [e]
  rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_finsetSum]
  · simp_rw [int_strana _ _ (hd _)]
    simp
    ring
  · intro i _
    exact Continuous.intervalIntegrable (by unfold pr; fun_prop) _ _
theorem sirka_schodek (A : Finset ℝ²) (hcard : 65 ≤ A.card) (hA : A.Nonempty) :
    let D := diam (A : Set ℝ²)
    let V := A.filter (∃ q ∈ A, dist · q=D)
    (∀ p∈A, ∀ q∈A, p≠q→1 ≤ dist p q)→
    (∀ v∈V, 2 ≤ (V.filter (dist v ·=1)).card)→
    (∀ θ, sirka A hA θ ≤ D) ∧ ∫ θ in (0:ℝ)..π, sirka A hA θ = V.card ∧
      (π * D - 1 < V.card → ∫ θ in (0:ℝ)..π, (D - sirka A hA θ) < 1) := by
  intro D V hsep hdeg
  obtain ⟨-, -, hull, -, h3, c, hper, hinj, hmem, hc⟩ := LemmaS.lemmaS A hcard hsep hdeg
  have hint := int_sirka A V hA V.card (lt_of_lt_of_le (by norm_num) h3) c hper hinj hmem (Finset.filter_subset _ _)
    hull (fun i => (hc i).2) (fun i => (hc i).1)
  refine ⟨sirka_le A hA, hint, fun h => ?_⟩
  rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
    ((sirka_spojita A hA).intervalIntegrable _ _), hint, intervalIntegral.integral_const]
  simp only [sub_zero, smul_eq_mul]
  linarith
end Sirka
end
section
namespace Rafek
open Real EuclideanGeometry Set
open scoped NNReal
open LemmaS (kriz)
open Sirka (pr)
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²}
variable (hA : A.Nonempty)
theorem pr_le_norm (x : ℝ) (p : ℝ²) : |pr x p| ≤ ‖p‖ := by
  rw [Sirka.pr_eq_inner]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [EuclideanSpace.norm_eq !₂[cos x, sin x]]; simp
theorem pr_diff (p : ℝ²) (x y : ℝ) : |pr x p - pr y p| ≤ ‖p‖ * |x - y| := by
  have hd : ∀ z, HasDerivAt (fun x => pr x p) (har (p 1) (-p 0) z) z := fun z => har_deriv _ _ z
  have hb : ∀ z ∈ univ, ‖deriv (fun x => pr x p) z‖ ≤ ‖p‖ := fun z _ => by
    rw [(hd z).deriv, Real.norm_eq_abs]
    have := pr_le_norm (z + π / 2) p
    rwa [show pr (z + π / 2) p = har (p 1) (-p 0) z by
      unfold pr har; rw [cos_add_pi_div_two, sin_add_pi_div_two]; ring] at this
  have := convex_univ.norm_image_sub_le_of_norm_deriv_le (fun z _ => (hd z).differentiableAt) hb
    (mem_univ y) (mem_univ x)
  simpa [Real.norm_eq_abs] using this
end Rafek
end
section
namespace Rafek
open Real Set MeasureTheory InnerProductGeometry
open scoped NNReal InnerProductSpace EuclideanGeometry
open LemmaS (kriz)
open Sirka (pr)
variable {A : Finset ℝ²} {m : ℕ} {c : ℕ → ℝ²} (hA : A.Nonempty)
theorem pr_sub (x : ℝ) (p z : ℝ²) : pr x (p - z) = pr x p - pr x z := by
  unfold pr; simp; ring
end Rafek
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²}
theorem male_int {g : ℝ → ℝ} {D : ℝ} (hD : 0 < D) (hc : Continuous g) (h0 : ∀ x, 0 ≤ g x)
    (h1 : ∀ x, g x ≤ D) (hl : ∀ x y, g x ≤ g y + D * |x - y|) (hi : ∫ x in (0:ℝ)..π, g x < 1)
    {t : ℝ} (ht : t ∈ Icc 0 π) : g t < 2 * √D := by
  by_contra! hG
  have hs := sqrt_pos.mpr hD
  have hs2 := sq_sqrt hD.le
  set G := g t with hGd
  have hG0 : 0 < G := by linarith
  set L := G / (2 * D) with hL
  have hLD : L * (2 * D) = G := by rw [hL]; field_simp
  have hL0 : 0 < L := by positivity
  have hL1 : L ≤ 1 / 2 := by have := h1 t; nlinarith
  have hp := pi_gt_three
  obtain ⟨a, ha0, ha1, ha⟩ : ∃ a, 0 ≤ a ∧ a + L ≤ π ∧ ∀ x ∈ Icc a (a + L), |t - x| ≤ L := by
    rcases le_total t (π / 2) with h | h
    · exact ⟨t, ht.1, by linarith, fun x hx => abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
    · exact ⟨t - L, by linarith, by linarith [ht.2],
        fun x hx => abs_le.mpr ⟨by linarith [hx.2], by linarith [hx.1]⟩⟩
  have i1 : ∫ x in a..(a + L), G / 2 ≤ ∫ x in a..(a + L), g x := by
    refine intervalIntegral.integral_mono_on (by linarith) (by simp) (hc.intervalIntegrable _ _)
      fun x hx => ?_
    have := hl t x
    have := mul_le_mul_of_nonneg_left (ha x hx) hD.le
    linarith
  have i2 : ∫ x in a..(a + L), g x ≤ ∫ x in (0:ℝ)..π, g x :=
    intervalIntegral.integral_mono_interval ha0 (by linarith) ha1
      (Filter.Eventually.of_forall h0) (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] at i1
  nlinarith
theorem sirka_lip (A : Finset ℝ²) (hA : A.Nonempty) (x y : ℝ) :
    Sirka.sirka A hA y ≤ Sirka.sirka A hA x + diam (A : Set ℝ²) * |x - y| := by
  obtain ⟨p, hp, h1⟩ := Finset.exists_mem_eq_sup' hA (Sirka.pr y)
  obtain ⟨q, hq, h2⟩ := Finset.exists_mem_eq_inf' hA (Sirka.pr y)
  have h3 := Finset.le_sup' (Sirka.pr x) hp
  have h4 := Finset.inf'_le (Sirka.pr x) hq
  have h5 := Rafek.pr_diff (p - q) y x
  have h6 : ‖p - q‖ ≤ diam (A : Set ℝ²) := by
    rw [← dist_eq_norm]; exact dist_le_diam_of_mem A.finite_toSet.isBounded hp hq
  have h7 := mul_le_mul_of_nonneg_right h6 (abs_nonneg (y - x))
  rw [Rafek.pr_sub, Rafek.pr_sub] at h5
  rw [abs_sub_comm x y]
  unfold Sirka.sirka
  rw [h1, h2]
  linarith [(abs_le.mp h5).2]
theorem uhel_pul {n : ℝ²} (hn : ‖n‖ = 1) : ∃ θ ∈ Icc 0 π,
    (∀ x, Sirka.pr θ x = ⟪x, n⟫_ℝ) ∨ ∀ x, Sirka.pr θ x = -⟪x, n⟫_ℝ := by
  have h1 := (Pasy.nc n).mp hn
  have h2 : |n 0| ≤ 1 := (sq_le_one_iff_abs_le_one _).mp (by nlinarith [sq_nonneg (n 1)])
  obtain ⟨h2, h3⟩ := abs_le.mp h2
  rcases le_total 0 (n 1) with h | h
  · refine ⟨arccos (n 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, .inl fun x => ?_⟩
    rw [Sirka.pr, cos_arccos h2 h3, sin_arccos, show 1 - n 0 ^ 2 = n 1 ^ 2 by linarith, sqrt_sq h,
      Pasy.ic]
  · refine ⟨arccos (-n 0), ⟨arccos_nonneg _, arccos_le_pi _⟩, .inr fun x => ?_⟩
    rw [Sirka.pr, cos_arccos (by linarith) (by linarith), sin_arccos,
      show 1 - (-n 0) ^ 2 = (-n 1) ^ 2 by linarith, sqrt_sq (by linarith), Pasy.ic]
    ring
theorem rafek (h : Sit A V I C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (h65 : 65 ≤ A.card) (hm : π * diam (A : Set ℝ²) - 1 < V.card) :
    (V.card : ℝ) ≤ π * diam (A : Set ℝ²) ∧ (A : Set ℝ²) ⊆ convexHull ℝ (V : Set ℝ²) ∧
    ∀ {c : ℝ²} {δ : ℝ}, Blizko V (diam (A : Set ℝ²)) δ c → ∀ d ∈ O,
      (1 / 2 - δ) * diam (A : Set ℝ²) - 2 * √(diam (A : Set ℝ²)) ≤ ⟪c - d.1.1, norm d⟫_ℝ := by
  have hA : A.Nonempty := Finset.card_pos.mp (by omega)
  have hD : 0 < diam (A : Set ℝ²) := by linarith [h.two_le]
  have s := Sirka.sirka_schodek A h65 hA
  have l := LemmaS.lemmaS A h65
  dsimp only at s l
  generalize hW : A.filter (fun x => ∃ q ∈ A, dist x q = diam (A : Set ℝ²)) = W at s l
  obtain rfl : W = V := by ext x; rw [← hW, Finset.mem_filter, h.hV]
  obtain ⟨s1, s2, s3⟩ := s h.sep h.deg
  have s3 := s3 hm
  have hull := (l h.sep h.deg).2.2.1
  refine ⟨?_, hull, fun {c δ} hc d hd => ?_⟩
  · have ic : IntervalIntegrable (fun _ => diam (A : Set ℝ²)) MeasureTheory.volume 0 π :=
      intervalIntegrable_const
    have := intervalIntegral.integral_mono_on pi_pos.le
      ((Sirka.sirka_spojita A hA).intervalIntegrable 0 π) ic fun x _ => s1 x
    rw [s2, intervalIntegral.integral_const, smul_eq_mul, sub_zero] at this
    exact this
  · have hn : ‖norm d‖ = 1 := norma_nor d
    obtain ⟨θ, hθ, hpr⟩ := uhel_pul hn
    have key := male_int (g := fun x => diam (A : Set ℝ²) - Sirka.sirka A hA x) hD
      (continuous_const.sub (Sirka.sirka_spojita A hA)) (fun x => sub_nonneg.mpr (s1 x))
      (fun x => by
        have : 0 ≤ Sirka.sirka A hA x := sub_nonneg.mpr
          ((Finset.inf'_le _ hA.choose_spec).trans (Finset.le_sup' _ hA.choose_spec))
        linarith)
      (fun x y => by have := sirka_lip A hA x y; linarith) s3 hθ
    have lo : ∀ x ∈ A, ⟪d.1.1, norm d⟫_ℝ ≤ ⟪x, norm d⟫_ℝ := fun x hx => by
      have := h.nor_rafek hO hd (convexHull_mono (fun v hv => h.VC v hv) (hull hx))
      rw [inner_sub_left] at this
      exact sub_nonneg.mp this
    have hi : ∀ x ∈ A, ⟪x, norm d⟫_ℝ ≤ ⟪c, norm d⟫_ℝ + (1 / 2 + δ) * diam (A : Set ℝ²) := by
      intro x hx
      have cv : Convex ℝ {x : ℝ² | ⟪x, norm d⟫_ℝ ≤ ⟪c, norm d⟫_ℝ + (1 / 2 + δ) * diam (A : Set ℝ²)} :=
        convex_halfSpace_le ⟨fun x y => inner_add_left x y _, fun r x => by
          rw [real_inner_smul_left]; rfl⟩ _
      refine convexHull_min (fun v hv => ?_) cv (hull hx)
      have h1 := real_inner_le_norm (v - c) (norm d)
      rw [hn, mul_one, ← dist_eq_norm, inner_sub_left] at h1
      have h2 := (abs_le.mp (hc v hv)).2
      show ⟪v, norm d⟫_ℝ ≤ _
      linarith
    have w : Sirka.sirka A hA θ ≤
        ⟪c, norm d⟫_ℝ + (1 / 2 + δ) * diam (A : Set ℝ²) - ⟪d.1.1, norm d⟫_ℝ := by
      unfold Sirka.sirka
      rcases hpr with hpr | hpr
      · have a := Finset.sup'_le hA (Sirka.pr θ) fun x hx => (hpr x).trans_le (hi x hx)
        have b := Finset.le_inf' hA (Sirka.pr θ) fun x hx => (lo x hx).trans_eq (hpr x).symm
        linarith
      · have a := Finset.sup'_le hA (Sirka.pr θ) fun x hx =>
          (hpr x).trans_le (neg_le_neg (lo x hx))
        have b := Finset.le_inf' hA (Sirka.pr θ) fun x hx =>
          (neg_le_neg (hi x hx)).trans_eq (hpr x).symm
        linarith
    rw [inner_sub_left]
    linarith
end VetaL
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
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha CombMap.sigma contactDarts det2
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²}
theorem odch_uhel {u v : ℝ²} (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) :
    1 / 2 - ⟪u, v⟫_ℝ ≤ |InnerProductGeometry.angle u v - π / 3| := by
  have h := InnerProductGeometry.cos_angle u v
  rw [hu, hv, mul_one, div_one] at h
  rw [← h, ← cos_pi_div_three, abs_sub_comm]
  have := abs_cos_sub_cos_le (π / 3) (InnerProductGeometry.angle u v)
  exact (le_abs_self _).trans this
theorem odchylky (h : Sit A V I C)
    (htri : ¬ ∃ p ∈ C, ∃ q ∈ C, ∃ r ∈ C, dist p q = 1 ∧ dist q r = 1 ∧ dist p r = 1)
    {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (hust : diam (A : Set ℝ²) < √(2 * √3 / π * A.card)) :
    ∑ d with Kosy h.sepC O d,
      (1 / 2 - |⟪vek d, vek (CombMap.phi (mapa C h.sepC) d)⟫_ℝ|) ≤
        4 * (32 * diam (A : Set ℝ²) + 19) := by
  set φ := CombMap.phi (mapa C h.sepC) with hφ
  let g : {z // z ∈ contactDarts C} → ℝ := fun d => 1 / 2 - |⟪vek d, vek (φ d)⟫_ℝ|
  let K : Finset {z // z ∈ contactDarts C} :=
    Finset.univ.filter fun d => Kosy h.sepC O d ∧ ⟪vek d, vek (φ d)⟫_ℝ ≤ 0
  have a4 := fun {d} (hd : Kosy h.sepC O d) => h.A4 htri hO hd
  have kφ : ∀ d, Kosy h.sepC O d → Kosy h.sepC O (φ d) := fun d hd => by
    refine ⟨fun h' => hd.1 ((phi_mem hO.1 _).mp h'), ?_⟩
    rw [← hd.2]
    exact congrArg _ ((H1Planar.orbitOf_eq_iff _).mpr (Equiv.Perm.sameCycle_apply_left.mpr .rfl))
  have gφ : ∀ d, Kosy h.sepC O d → ⟪vek (φ d), vek (φ (φ d))⟫_ℝ = -⟪vek d, vek (φ d)⟫_ℝ :=
    fun d hd => by rw [(a4 hd).1, inner_neg_right, real_inner_comm]
  have gK : ∀ d, Kosy h.sepC O d → 0 ≤ g d := fun d hd => by
    have := (a4 hd).2.1; simp only [g]; linarith
  have half : ∑ d with Kosy h.sepC O d, g d ≤ 2 * ∑ d ∈ K, g d := by
    rw [← Finset.sum_filter_add_sum_filter_not _ fun d => ⟪vek d, vek (φ d)⟫_ℝ ≤ 0,
      Finset.filter_filter, two_mul]
    refine add_le_add le_rfl ?_
    have e : ∑ d ∈ (Finset.univ.filter fun d => Kosy h.sepC O d).filter
        (fun d => ¬ ⟪vek d, vek (φ d)⟫_ℝ ≤ 0), g d =
        ∑ d ∈ ((Finset.univ.filter fun d => Kosy h.sepC O d).filter
        (fun d => ¬ ⟪vek d, vek (φ d)⟫_ℝ ≤ 0)).image φ, g d := by
      rw [Finset.sum_image fun _ _ _ _ e => φ.injective e]
      refine Finset.sum_congr rfl fun d hd => ?_
      have hd := (Finset.mem_filter.mp (Finset.mem_filter.mp hd).1).2
      simp only [g]; rw [gφ d hd, abs_neg]
    rw [e]
    refine Finset.sum_le_sum_of_subset_of_nonneg (fun x hx => ?_) fun x hx _ =>
      gK x (Finset.mem_filter.mp hx).2.1
    obtain ⟨d, hd, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hd, hn⟩ := Finset.mem_filter.mp hd
    have hd := (Finset.mem_filter.mp hd).2
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, kφ d hd, by rw [gφ d hd]; linarith⟩
  have inA : ∀ d : {z // z ∈ contactDarts C}, d.1.1 ∈ A ∧ d.1.2 ∈ A ∧ dist d.1.1 d.1.2 = 1 :=
    fun d => (h.mem_darts _).mp d.2
  have n1 : ∀ d : {z // z ∈ contactDarts C}, ‖vek d‖ = 1 := norma_vek
  have p1 : ∀ d, (φ d).1.1 = d.1.2 := phi1 h.sepC
  have va : ∀ d : {z // z ∈ contactDarts C}, d.1.1 - d.1.2 = -vek d := fun d => (neg_sub _ _).symm
  have vb : ∀ d, (φ d).1.2 - d.1.2 = vek (φ d) := fun d => by rw [vek, p1]
  have hn : π * diam (A : Set ℝ²) ^ 2 / 4 ≤ A.card * (√3 / 2) := by
    have h1 := (lt_sqrt diam_nonneg).mp hust
    have h2 := mul_lt_mul_of_pos_left h1 pi_pos
    have h3 : π * (2 * √3 / π * A.card) = 2 * √3 * A.card := by field_simp
    rw [h3] at h2
    linarith
  have dK : ∀ d ∈ K, Kosy h.sepC O d ∧ ⟪vek d, vek (φ d)⟫_ℝ ≤ 0 := fun d hd =>
    (Finset.mem_filter.mp hd).2
  have main := (Bunky.soucet_odchylek_cislo A h.sep (A : Set ℝ²) subset_rfl
    A.finite_toSet.isBounded _ le_rfl hn K (fun d => d.1.2) (fun d => d.1.1) (fun d => (φ d).1.2)
    (fun d hd => ?_) (fun d hd e he hne hc => ⟨fun ⟨x, _⟩ => hne (Subtype.ext (Prod.ext x hc)),
      fun ⟨x, y⟩ => ?_⟩)).1
  · have := (Finset.sum_le_sum fun d (hd : d ∈ K) => ?_ : ∑ d ∈ K, g d ≤ _).trans main
    · change ∑ d with Kosy h.sepC O d, g d ≤ _
      linarith
    · have o := odch_uhel (u := -vek d) (v := vek (φ d)) (by rw [norm_neg, n1]) (n1 _)
      have lo : π / 3 ≤ InnerProductGeometry.angle (-vek d) (vek (φ d)) := by
        by_contra! hlt
        have := cos_lt_cos_of_nonneg_of_le_pi (InnerProductGeometry.angle_nonneg _ _)
          (by linarith [pi_pos]) hlt
        rw [cos_pi_div_three, InnerProductGeometry.cos_angle, norm_neg, n1, n1, mul_one, div_one,
          inner_neg_left] at this
        have := (abs_lt.mp (a4 (dK d hd).1).2.1).1
        linarith
      rw [abs_of_nonneg (by linarith), inner_neg_left] at o
      simp only [va, vb, g]
      rw [abs_of_nonpos (dK d hd).2]
      exact o
  · have hk := dK d hd
    refine ⟨(inA d).2.1, (inA d).1, (inA _).2.1, (inA d).2.2, ?_, fun e => ?_, ?_⟩
    · have := (inA (φ d)).2.2; rwa [p1, dist_comm] at this
    · have : vek (φ d) = -vek d := by rw [← vb, ← va]; exact congrArg (· - d.1.2) e.symm
      have a := (a4 hk.1).2.1
      rw [this, inner_neg_right, real_inner_self_eq_norm_sq, n1] at a
      norm_num at a
    · rw [va, vb]
      rw [InnerProductGeometry.angle, norm_neg, n1, n1, mul_one, div_one, inner_neg_left]
      exact arccos_le_pi_div_two.mpr (by linarith [hk.2])
  ·
    have a := (a4 (dK d hd).1).2.2
    have b := (a4 (dK e he).1).2.2
    have e1 : vek (φ e) = -vek d := by rw [← va, ← vb, ← hc, ← x]
    have e2 : vek (φ d) = -vek e := by rw [← va, ← vb, hc, y]
    change det2 (vek d) (vek (φ d)) < 0 at a
    change det2 (vek e) (vek (φ e)) < 0 at b
    rw [e2] at a; rw [e1] at b
    simp only [det2, PiLp.neg_apply] at a b
    linarith
end VetaL
end
section
open Set Metric EuclideanGeometry Real
open scoped InnerProductSpace
open private orbitOf orbitsOf CombMap CombMap.phi CombMap.alpha contactDarts
  from OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1
namespace VetaL
open Most Kostra
open scoped Classical
variable {A V I C : Finset ℝ²}
theorem geo (h : Sit A V I C) {O : Finset {z // z ∈ contactDarts C}} (hO : Vnejsi V h.sepC O)
    (h65 : 65 ≤ A.card) (hm : π * diam (A : Set ℝ²) - 1 < V.card) {c : ℝ²} {δ η H : ℝ}
    (hc : Blizko V (diam (A : Set ℝ²)) δ c) (hδ0 : 0 ≤ δ) (hδ : δ ≤ 1 / 100) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hH : δ * diam (A : Set ℝ²) ≤ H)
    (hs : 8 * δ * diam (A : Set ℝ²) + 8 * √(diam (A : Set ℝ²)) ≤ η ^ 2 * diam (A : Set ℝ²)) :
    Geo O c (diam (A : Set ℝ²)) H η := by
  obtain ⟨-, hull, r⟩ := rafek h hO h65 hm
  have r := r hc
  set D := diam (A : Set ℝ²) with hD
  have hD2 := h.two_le
  have v : ∀ d ∈ O, d.1.1 ∈ V ∧ d.1.2 ∈ V := fun d hd =>
    ⟨hO.2.1 ▸ Finset.mem_image_of_mem (fun d => d.1.1) hd, (hO.2.2 d hd).1⟩
  have lo : ∀ p ∈ V, D / 2 - δ * D ≤ dist p c := fun p hp => by
    linarith [(abs_le.mp (hc p hp)).1]
  have up : ∀ p ∈ V, dist p c ≤ D / 2 + δ * D := fun p hp => by
    linarith [(abs_le.mp (hc p hp)).2]
  have nr : ∀ d ∈ O, ∀ p ∈ V, (1 / 2 - δ) * D - 2 * √D ≤ ⟪c - p, norm d⟫_ℝ →
      ‖norm d - rad c p‖ ≤ η := by
    intro d _ p hp hk
    have p0 : 0 < dist p c := by have := lo p hp; nlinarith
    rw [← rad_smul p0, real_inner_smul_left, real_inner_comm] at hk
    have e := norm_sub_sq_real (norm d) (rad c p)
    rw [rad_norm p0, show ‖norm d‖ = 1 from norma_nor d] at e
    refine abs_le_of_sq_le_sq' ?_ hη |>.2
    rw [e]
    by_contra! hlt
    have h1 : ⟪norm d, rad c p⟫_ℝ < 1 - η ^ 2 / 2 := by linarith
    have h2 := mul_lt_mul_of_pos_left h1 p0
    have h3 := up p hp
    have h4 := mul_le_mul_of_nonneg_right h3 (by nlinarith : 0 ≤ 1 - η ^ 2 / 2)
    nlinarith [mul_nonneg (mul_nonneg hδ0 (by linarith : 0 ≤ D)) (sq_nonneg η), sqrt_nonneg D]
  refine ⟨fun p hp => ?_, fun d hd => ⟨by linarith [lo _ (v d hd).1], by linarith [lo _ (v d hd).2]⟩,
    fun d hd => ⟨nr d hd _ (v d hd).1 (r d hd), nr d hd _ (v d hd).2 ?_⟩⟩
  · have : (A : Set ℝ²) ⊆ closedBall c (D / 2 + H) := hull.trans (convexHull_min (fun x hx =>
      mem_closedBall.mpr (by linarith [up x hx])) (convex_closedBall _ _))
    exact mem_closedBall.mp (this ((h.hC p).mp hp).1)
  · have e : ⟪c - d.1.2, norm d⟫_ℝ = ⟪c - d.1.1, norm d⟫_ℝ := by
      rw [show c - d.1.2 = (c - d.1.1) - vek d by rw [vek]; abel, inner_sub_left,
        show ⟪vek d, norm d⟫_ℝ = 0 by rw [Pasy.ic]; simp [Most.norm]; ring, sub_zero]
    rw [e]; exact r d hd
theorem mocniny {ε : ℝ} (hε : 0 < ε) (hε1 : ε ≤ 1 / 100) : ε ^ 5 ≤ 1 / 10 ^ 10 ∧
    ε ^ 6 ≤ 1 / 10 ^ 12 ∧ ε ^ 7 ≤ ε ^ 6 / 100 ∧ ε ^ 8 ≤ ε ^ 7 / 100 ∧ ε ^ 10 ≤ ε ^ 8 / 10000 := by
  have a : ∀ k, ε ^ (k + 1) ≤ ε ^ k / 100 := fun k => by
    rw [pow_succ]; have := mul_le_mul_of_nonneg_left hε1 (pow_pos hε k).le; linarith
  have a0 := a 0; have a1 := a 1; have a2 := a 2; have a3 := a 3; have a4 := a 4
  have a5 := a 5; have a6 := a 6; have a7 := a 7; have a8 := a 8; have a9 := a 9
  norm_num at *
  refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> linarith
set_option maxHeartbeats 1000000 in
theorem d5 : D5 := by
  intro ε β₁ z hε hε1 hβ hβ1 hz
  set n := ⌈1 / ε⌉₊ with hn
  have n1 : 1 / ε ≤ n := Nat.le_ceil _
  have n2 : (n : ℝ) ≤ 1 / ε + 1 := (Nat.ceil_lt_add_one (by positivity)).le
  have n1' : 1 ≤ ε * n := by rw [div_le_iff₀ hε] at n1; linarith
  have n2' : ε * n ≤ 2 := by
    have := mul_le_mul_of_nonneg_left n2 hε.le
    rw [mul_add, mul_one_div_cancel hε.ne'] at this; linarith
  have n0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with e | e
    · rw [e] at n1'; norm_num at n1'
    · exact e
  let b : ℕ → ℝ := fun k => ε ^ (10 * (k + 1)) * β₁
  have bpos : ∀ k, 0 < b k := fun k => by positivity
  have bs : ∀ k, b (k + 1) = ε ^ 10 * b k := fun k => by simp only [b]; ring
  have ba : Antitone b := antitone_nat_of_succ_le fun k => by
    rw [bs]
    exact mul_le_of_le_one_left (bpos k).le (pow_le_one₀ hε.le (by linarith))
  obtain ⟨η, hη⟩ : ∃ η, η = ε ^ 6 * b n / 2 := ⟨_, rfl⟩
  have bn := bpos n
  have η0 : 0 < η := by rw [hη]; positivity
  obtain ⟨δ, hδ⟩ : ∃ δ, δ = min (η ^ 2 / 16) (min (ε ^ 10 * b n) (1 / 100)) := ⟨_, rfl⟩
  have δ1 : δ ≤ η ^ 2 / 16 := hδ ▸ min_le_left _ _
  have δ2 : δ ≤ ε ^ 10 * b n := hδ ▸ (min_le_right _ _).trans (min_le_left _ _)
  have δ3 : δ ≤ 1 / 100 := hδ ▸ (min_le_right _ _).trans (min_le_right _ _)
  have δ0 : 0 < δ := by rw [hδ]; positivity
  refine ⟨δ, δ0, max (max ((1 / ε + 1) / (ε ^ 10 * b n)) ((16 / η ^ 2) ^ 2))
    (max 100 (100 / η ^ 2)), fun A V I C h O hv => ?_⟩
  intro D hD c hc hexc
  simp only [max_le_iff] at hD
  obtain ⟨⟨d1, d2⟩, d3, d4⟩ := hD
  have D0 : 0 < D := by linarith
  rw [div_le_iff₀ (by positivity)] at d1 d4
  have d2 : 8 * √D ≤ η ^ 2 / 2 * D := by
    have q := le_sqrt_of_sq_le d2
    rw [div_le_iff₀ (by positivity)] at q
    have := mul_le_mul_of_nonneg_right q (sqrt_nonneg D)
    have e : √D * η ^ 2 * √D = η ^ 2 * D := by rw [mul_right_comm, mul_self_sqrt D0.le, mul_comm]
    linarith
  have hust : D < √(2 * √3 / π * A.card) := by have := hv.hust; linarith
  have h65 : 65 ≤ A.card := by
    have q := (lt_sqrt D0.le).mp hust
    have s3 : √3 < 1.8 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
    have q2 : 2 * √3 / π ≤ 2 := by rw [div_le_iff₀ pi_pos]; linarith [pi_gt_three]
    have q3 := mul_le_mul_of_nonneg_right q2 (Nat.cast_nonneg (α := ℝ) A.card)
    have : (65 : ℝ) ≤ A.card := by nlinarith only [q, q3, d3]
    exact_mod_cast this
  have hO := hv.vne
  have tri := hv.tri
  have mD := (rafek h hO h65 hv.obvod).1
  have k1 := kon_le h tri hO
  have k2 : ((kon h.sepC O).card : ℝ) ≤ 10 * V.card := by
    have : (exc h.sepC O : ℝ) < 2 * V.card := by exact_mod_cast hexc
    linarith
  set m : ℝ := (V.card : ℝ) with hmdef
  have m0 : 0 ≤ m := Nat.cast_nonneg _
  have mD : m ≤ 3.15 * D := mD.trans (mul_le_mul_of_nonneg_right (by linarith [pi_lt_d2]) D0.le)
  obtain ⟨k, hk, hZ⟩ := holub (kon h.sepC O) n0
    (fun k => Mezi h.sepC O c ((1 / 2 - b k) * D) (D / 2 - b (k + 1) * D))
    (fun _ _ => Finset.filter_subset _ _) (by
      have key : ∀ i j, i < j → Disjoint
          (Mezi h.sepC O c ((1 / 2 - b i) * D) (D / 2 - b (i + 1) * D))
          (Mezi h.sepC O c ((1 / 2 - b j) * D) (D / 2 - b (j + 1) * D)) := fun i j hij => by
        rw [Finset.disjoint_left]
        intro d h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.2
        have a2 := (Finset.mem_filter.mp h2).2.1
        have := mul_le_mul_of_nonneg_right (ba (show i + 1 ≤ j from hij)) D0.le
        linarith
      intro i _ j _ hne
      rcases lt_or_gt_of_ne hne with q | q
      · exact key i j q
      · exact (key j i q).symm)
  obtain ⟨β, hβk⟩ : ∃ β, β = b k := ⟨_, rfl⟩
  have β0 : 0 < β := hβk ▸ bpos k
  have βn : b n ≤ β := hβk ▸ ba hk.le
  have β2 : β ≤ ε ^ 10 * β₁ := by
    rw [hβk]; exact (ba (Nat.zero_le k)).trans_eq (by simp only [b])
  rw [bs, ← hβk] at hZ
  obtain ⟨p5, p6, p7, p8, p10⟩ := mocniny hε hε1
  have β1 : β ≤ 1 / 100 := by
    have : ε ^ 10 ≤ 1 := pow_le_one₀ hε.le (by linarith)
    exact β2.trans ((mul_le_of_le_one_left hβ.le this).trans hβ1)
  have βD0 : 0 < β * D := by positivity
  have y6 := mul_le_mul_of_nonneg_right p6 βD0.le
  have y7 := mul_le_mul_of_nonneg_right p7 β0.le
  have y8 := mul_le_mul_of_nonneg_right p8 β0.le
  have z7 := mul_le_mul_of_nonneg_right p7 βD0.le
  have z8 := mul_le_mul_of_nonneg_right p8 βD0.le
  have z10 := mul_le_mul_of_nonneg_right p10 βD0.le
  have x10 : 1 / ε + 1 ≤ ε ^ 10 * (β * D) := by
    refine d1.trans ?_
    have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right βn D0.le) (pow_pos hε 10).le
    linarith
  have L100 : 100 ≤ 1 / ε := by rw [le_div_iff₀ hε]; linarith
  have η1 : η ≤ ε ^ 6 * β / 2 := by
    rw [hη]; have := mul_le_mul_of_nonneg_left βn (pow_pos hε 6).le; linarith
  have b6 : ε ^ 6 * β ≤ 1 / 10 ^ 12 :=
    (mul_le_of_le_one_right (pow_pos hε 6).le (by linarith)).trans p6
  have q6 := mul_pos (pow_pos hε 6) β0
  have q8 := mul_pos (pow_pos hε 8) β0
  obtain ⟨j, hj, hB⟩ := holub (kon h.sepC O) n0
    (fun j => Okraj h.sepC O c (D / 2 - ε ^ 10 * β * D) (ε ^ 6 * β + j * (ε ^ 8 * β)) (ε ^ 8 * β))
    (fun _ _ => Finset.filter_subset _ _) (by
      have key : ∀ i j : ℕ, i < j → Disjoint
          (Okraj h.sepC O c (D / 2 - ε ^ 10 * β * D) (ε ^ 6 * β + i * (ε ^ 8 * β)) (ε ^ 8 * β))
          (Okraj h.sepC O c (D / 2 - ε ^ 10 * β * D) (ε ^ 6 * β + j * (ε ^ 8 * β)) (ε ^ 8 * β)) :=
        fun i j hij => by
        rw [Finset.disjoint_left]
        intro d h1 h2
        have a1 := (Finset.mem_filter.mp h1).2.2
        have a2 := (Finset.mem_filter.mp h2).2.1
        have : (i : ℝ) + 1 ≤ j := by exact_mod_cast hij
        have := mul_le_mul_of_nonneg_right this q8.le
        linarith
      intro i _ j _ hne
      rcases lt_or_gt_of_ne hne with q | q
      · exact key i j q
      · exact (key j i q).symm)
  obtain ⟨w, hw⟩ : ∃ w, w = ε ^ 6 * β + j * (ε ^ 8 * β) := ⟨_, rfl⟩
  rw [← hw] at hB
  have w1 : ε ^ 6 * β ≤ w := by rw [hw]; have : (0:ℝ) ≤ j * (ε ^ 8 * β) := by positivity
                                linarith
  have w2 : w ≤ 2 * (ε ^ 6 * β) := by
    have a : (j : ℝ) ≤ n := by exact_mod_cast hj.le
    have a2 := mul_le_mul_of_nonneg_right a q8.le
    have a3 : (n : ℝ) * (ε ^ 8 * β) = (ε * n) * (ε ^ 7 * β) := by ring
    have a4 := mul_le_mul_of_nonneg_right n2' (mul_pos (pow_pos hε 7) β0).le
    rw [hw]; linarith
  have P : Par D β (ε ^ 10 * β * D) (1 / ε) (2 * (ε ^ 10 * (β * D))) w (ε ^ 8 * β)
      (4 * (ε ^ 6 * β)) η :=
    ⟨D0, by positivity, by linarith, β1, by linarith, by linarith, by linarith, by linarith, η0.le,
      by linarith, by linarith⟩
  have G : Geo O c D (2 * (ε ^ 10 * (β * D))) η := by
    refine geo h hO h65 hv.obvod hc δ0.le δ3 η0.le (by linarith) ?_ ?_
    · have := mul_le_mul_of_nonneg_right (δ2.trans (mul_le_mul_of_nonneg_left βn (pow_pos hε 10).le))
        D0.le
      have : 0 < ε ^ 10 * (β * D) := by positivity
      linarith
    · have := mul_le_mul_of_nonneg_right δ1 D0.le
      change 8 * δ * D + 8 * √D ≤ η ^ 2 * D
      linarith
  have U := ucet h tri hO P G
  have ηD : D * η ≤ ε ^ 6 * (β * D) / 2 := by
    have := mul_le_mul_of_nonneg_left η1 D0.le; linarith
  have cl := clen_le h tri hO P G (t := η) η0 (by linarith) (by linarith)
  have od := odchylky h tri hO hust
  have od2 := (div_le_div_iff_of_pos_right η0).mpr od
  have od3 : 4 * (32 * D + 19) / η ≤ ε ^ 6 * (β * D) * D := by
    rw [div_le_iff₀ η0]
    have a1 : 2 * η * D ≤ ε ^ 6 * (β * D) := by linarith
    have a2 := mul_le_mul_of_nonneg_right a1 (mul_pos D0 η0).le
    have a3 := mul_le_mul_of_nonneg_right d4 D0.le
    linarith
  set M : ℝ := ((Clen h.sepC O c (D / 2 - ε ^ 10 * β * D) (1 / ε) w ((1 / 2 - β / 2) * D)).card : ℝ) with hM
  have cM : M ≤ ε * D := by
    have a1 : 80 * (9 * (D / 2 * (4 * (ε ^ 6 * β)) + 2 * (ε ^ 10 * (β * D)) + D * η) + 5) ≤
        1920 * (ε ^ 6 * (β * D)) := by linarith
    have a2 : m + (kon h.sepC O).card ≤ 35 * D := by linarith
    have a3 := mul_le_mul a2 a1 (by positivity) (by positivity)
    have a4 : M * (β * D / 4) ≤ 67201 * (ε ^ 6 * (β * D) * D) :=
      cl.trans (by have := a3; have := od2.trans od3; linarith)
    have a5 : 67201 * (ε ^ 6 * (β * D) * D) ≤ ε * D * (β * D / 4) := by
      have e : 67201 * (ε ^ 6 * (β * D) * D) = 268804 * ε ^ 5 * (ε * D * (β * D / 4)) := by ring
      rw [e]
      exact mul_le_of_le_one_left (by positivity) (by linarith)
    exact le_of_mul_le_mul_right (a4.trans a5) (by positivity)
  have sm : ∀ S : ℕ, n * S ≤ (kon h.sepC O).card → (S : ℝ) ≤ 31.5 * (ε * D) := fun S hS => by
    have a1 : (n : ℝ) * S ≤ (kon h.sepC O).card := by exact_mod_cast hS
    have a2 := mul_le_mul_of_nonneg_left (a1.trans (k2.trans (by linarith : 10 * m ≤ 31.5 * D))) hε.le
    have a3 := mul_le_mul_of_nonneg_right n1' (Nat.cast_nonneg (α := ℝ) S)
    linarith
  have sZ := sm _ hZ
  have sB := sm _ hB
  have sL : ((kon h.sepC O).card : ℝ) / (1 / ε) ≤ 31.5 * (ε * D) := by
    rw [div_div_eq_mul_div, div_one]
    have := mul_le_mul_of_nonneg_right (k2.trans (by linarith : 10 * m ≤ 31.5 * D)) hε.le
    linarith
  refine ⟨β, β0, β2.trans ?_, ?_⟩
  · exact mul_le_mul_of_nonneg_right (pow_le_pow_of_le_one hε.le (by linarith) (by norm_num)) hβ.le
  · have zD : 0 < z * D := by positivity
    have εD : 0 < ε * D := by positivity
    linarith
end VetaL
end
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2_R1.H3 := by
  intro ε β₁ z a1 a2 a3 a4 a5
  obtain ⟨δ, hδ, D₁, hD⟩ := VetaL.d5 ε β₁ z a1 a2 a3 a4 a5
  refine ⟨δ, hδ, D₁, fun A V I C h O hv => ?_⟩
  have h0 : Most.Sit A V I C := by obtain ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩ := h; exact ⟨b1, b2, b3, b4, b5, b6, b7, b8⟩
  have hv0 : Kostra.Vst A V I C h0 O := by obtain ⟨c1, c2, c3, c4, c5⟩ := hv; exact ⟨c1, c2, c3, c4, c5⟩
  exact hD A V I C h0 O hv0
