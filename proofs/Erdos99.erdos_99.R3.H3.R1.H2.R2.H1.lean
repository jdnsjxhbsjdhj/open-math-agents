import OMAReductions.R_Erdos99_erdos_99_R3_H3_R1_H2_R2
import Mathlib

-- Credit: @Stratkoss

/-!
Put the diametral vertex `p` at the origin and let `d = q - p` for a diametral partner `q`.
Every other point `r` of `A` has `dist q r ≤ dist p q`, so `⟪r - p, d⟫ > 0`: the near neighbours
of `p` lie in an open half-plane. Cut that half-plane into four sectors of 45 degrees. Two points
of one sector have `2 * ⟪a, b⟫ ^ 2 ≥ |a| ^ 2 * |b| ^ 2`. With `1 ≤ |a| ^ 2, |b| ^ 2 < 4 / 3` this
gives `|a - b| ^ 2 < 1`, against the separation. So each sector holds at most one near neighbour.
-/

theorem OMA.E99.dist_sq (u v : EuclideanSpace ℝ (Fin 2)) :
    dist u v ^ 2 = (v 0 - u 0) ^ 2 + (v 1 - u 1) ^ 2 := by
  rw [EuclideanSpace.dist_eq, Real.sq_sqrt (Finset.sum_nonneg (fun i _ => sq_nonneg _)),
    Fin.sum_univ_two, Real.dist_eq, Real.dist_eq, sq_abs, sq_abs]
  ring

theorem OMA.E99.sector (x1 y1 x2 y2 : ℝ)
    (h : (if y1 ≤ -x1 then (0 : Fin 4) else if y1 ≤ 0 then 1 else if y1 ≤ x1 then 2 else 3) =
      (if y2 ≤ -x2 then (0 : Fin 4) else if y2 ≤ 0 then 1 else if y2 ≤ x2 then 2 else 3)) :
    (y1 ≤ -x1 ∧ y2 ≤ -x2) ∨ (-x1 < y1 ∧ y1 ≤ 0 ∧ -x2 < y2 ∧ y2 ≤ 0) ∨
      (0 < y1 ∧ y1 ≤ x1 ∧ 0 < y2 ∧ y2 ≤ x2) ∨ (x1 < y1 ∧ x2 < y2) := by
  by_cases a1 : y1 ≤ -x1 <;> by_cases a2 : y1 ≤ 0 <;> by_cases a3 : y1 ≤ x1 <;>
    by_cases b1 : y2 ≤ -x2 <;> by_cases b2 : y2 ≤ 0 <;> by_cases b3 : y2 ≤ x2 <;>
    simp only [a1, a2, a3, b1, b2, b3, if_true, if_false] at h <;>
    first
    | exact absurd h (by decide)
    | exact Or.inl ⟨a1, b1⟩
    | exact Or.inr (Or.inl ⟨lt_of_not_ge a1, a2, lt_of_not_ge b1, b2⟩)
    | exact Or.inr (Or.inr (Or.inl ⟨lt_of_not_ge a2, a3, lt_of_not_ge b2, b3⟩))
    | exact Or.inr (Or.inr (Or.inr ⟨lt_of_not_ge a3, lt_of_not_ge b3⟩))

theorem OMA.E99.cone (x1 y1 x2 y2 : ℝ) (hx1 : 0 < x1) (hx2 : 0 < x2)
    (h : (y1 ≤ -x1 ∧ y2 ≤ -x2) ∨ (-x1 < y1 ∧ y1 ≤ 0 ∧ -x2 < y2 ∧ y2 ≤ 0) ∨
      (0 < y1 ∧ y1 ≤ x1 ∧ 0 < y2 ∧ y2 ≤ x2) ∨ (x1 < y1 ∧ x2 < y2)) :
    0 ≤ x1 * x2 + y1 * y2 ∧
      (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) ≤ 2 * (x1 * x2 + y1 * y2) ^ 2 := by
  have hxx : 0 < x1 * x2 := mul_pos hx1 hx2
  have key : 0 ≤ y1 * y2 ∧ 0 ≤ (x1 ^ 2 - y1 ^ 2) * (x2 ^ 2 - y2 ^ 2) := by
    rcases h with ⟨h1, h2⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2, h3, h4⟩ | ⟨h1, h2⟩
    · refine ⟨mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith),
        mul_nonneg_of_nonpos_of_nonpos ?_ ?_⟩
      · nlinarith [mul_nonneg (by linarith : 0 ≤ -y1 - x1) (by linarith : 0 ≤ -y1 + x1)]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ -y2 - x2) (by linarith : 0 ≤ -y2 + x2)]
    · refine ⟨mul_nonneg_of_nonpos_of_nonpos h2 h4, mul_nonneg ?_ ?_⟩
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x1 + y1) (by linarith : 0 ≤ x1 - y1)]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x2 + y2) (by linarith : 0 ≤ x2 - y2)]
    · refine ⟨mul_nonneg h1.le h3.le, mul_nonneg ?_ ?_⟩
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x1 + y1) (by linarith : 0 ≤ x1 - y1)]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ x2 + y2) (by linarith : 0 ≤ x2 - y2)]
    · refine ⟨mul_nonneg (by linarith) (by linarith), mul_nonneg_of_nonpos_of_nonpos ?_ ?_⟩
      · nlinarith [mul_nonneg (by linarith : 0 ≤ y1 + x1) (by linarith : 0 ≤ y1 - x1)]
      · nlinarith [mul_nonneg (by linarith : 0 ≤ y2 + x2) (by linarith : 0 ≤ y2 - x2)]
  obtain ⟨hyy, hprod⟩ := key
  have h4 : 0 ≤ x1 * x2 * (y1 * y2) := mul_nonneg hxx.le hyy
  refine ⟨by linarith, ?_⟩
  have e : 2 * (x1 * x2 + y1 * y2) ^ 2 - (x1 ^ 2 + y1 ^ 2) * (x2 ^ 2 + y2 ^ 2) =
      (x1 ^ 2 - y1 ^ 2) * (x2 ^ 2 - y2 ^ 2) + 4 * (x1 * x2 * (y1 * y2)) := by ring
  linarith

theorem OMA.E99.num (A B S : ℝ) (hA1 : 1 ≤ A) (hA2 : A < 4 / 3) (hB1 : 1 ≤ B) (hB2 : B < 4 / 3)
    (hS : 0 ≤ S) (hAB : A * B ≤ 2 * S ^ 2) (hS2 : 2 * S ≤ A + B - 1) : False := by
  have h1 : 0 ≤ (A + B - 1 - 2 * S) * (A + B - 1 + 2 * S) :=
    mul_nonneg (by linarith) (by linarith)
  have h2 : 0 ≤ (A - 1) * (4 / 3 - A) := mul_nonneg (by linarith) (by linarith)
  have h3 : 0 ≤ (B - 1) * (4 / 3 - B) := mul_nonneg (by linarith) (by linarith)
  nlinarith [h1, h2, h3]

theorem OMA.E99.core (a0 a1 b0 b1 d0 d1 : ℝ)
    (hA1 : 1 ≤ a0 ^ 2 + a1 ^ 2) (hA2 : a0 ^ 2 + a1 ^ 2 < 4 / 3)
    (hB1 : 1 ≤ b0 ^ 2 + b1 ^ 2) (hB2 : b0 ^ 2 + b1 ^ 2 < 4 / 3)
    (hD : 0 < d0 ^ 2 + d1 ^ 2)
    (hc0 : 0 ≤ (a0 * d0 + a1 * d1) * (b0 * d0 + b1 * d1) +
      (a1 * d0 - a0 * d1) * (b1 * d0 - b0 * d1))
    (hc1 : ((a0 * d0 + a1 * d1) ^ 2 + (a1 * d0 - a0 * d1) ^ 2) *
        ((b0 * d0 + b1 * d1) ^ 2 + (b1 * d0 - b0 * d1) ^ 2) ≤
      2 * ((a0 * d0 + a1 * d1) * (b0 * d0 + b1 * d1) +
        (a1 * d0 - a0 * d1) * (b1 * d0 - b0 * d1)) ^ 2)
    (hsep : 1 ≤ (a0 - b0) ^ 2 + (a1 - b1) ^ 2) : False := by
  have i1 : (a0 * d0 + a1 * d1) * (b0 * d0 + b1 * d1) +
      (a1 * d0 - a0 * d1) * (b1 * d0 - b0 * d1) = (a0 * b0 + a1 * b1) * (d0 ^ 2 + d1 ^ 2) := by
    ring
  have i2 : (a0 * d0 + a1 * d1) ^ 2 + (a1 * d0 - a0 * d1) ^ 2 =
      (a0 ^ 2 + a1 ^ 2) * (d0 ^ 2 + d1 ^ 2) := by ring
  have i3 : (b0 * d0 + b1 * d1) ^ 2 + (b1 * d0 - b0 * d1) ^ 2 =
      (b0 ^ 2 + b1 ^ 2) * (d0 ^ 2 + d1 ^ 2) := by ring
  rw [i1] at hc0
  rw [i1, i2, i3] at hc1
  have hS : 0 ≤ a0 * b0 + a1 * b1 := by
    have h : 0 * (d0 ^ 2 + d1 ^ 2) ≤ (a0 * b0 + a1 * b1) * (d0 ^ 2 + d1 ^ 2) := by
      rw [zero_mul]
      exact hc0
    exact le_of_mul_le_mul_right h hD
  have hAB : (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) ≤ 2 * (a0 * b0 + a1 * b1) ^ 2 := by
    have h : (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) * (d0 ^ 2 + d1 ^ 2) ^ 2 ≤
        2 * (a0 * b0 + a1 * b1) ^ 2 * (d0 ^ 2 + d1 ^ 2) ^ 2 := by
      calc (a0 ^ 2 + a1 ^ 2) * (b0 ^ 2 + b1 ^ 2) * (d0 ^ 2 + d1 ^ 2) ^ 2
          = (a0 ^ 2 + a1 ^ 2) * (d0 ^ 2 + d1 ^ 2) * ((b0 ^ 2 + b1 ^ 2) * (d0 ^ 2 + d1 ^ 2)) := by
            ring
        _ ≤ 2 * ((a0 * b0 + a1 * b1) * (d0 ^ 2 + d1 ^ 2)) ^ 2 := hc1
        _ = 2 * (a0 * b0 + a1 * b1) ^ 2 * (d0 ^ 2 + d1 ^ 2) ^ 2 := by ring
    exact le_of_mul_le_mul_right h (pow_pos hD 2)
  have hS2 : 2 * (a0 * b0 + a1 * b1) ≤ (a0 ^ 2 + a1 ^ 2) + (b0 ^ 2 + b1 ^ 2) - 1 := by
    have e : (a0 - b0) ^ 2 + (a1 - b1) ^ 2 =
        (a0 ^ 2 + a1 ^ 2) + (b0 ^ 2 + b1 ^ 2) - 2 * (a0 * b0 + a1 * b1) := by ring
    linarith
  exact OMA.E99.num _ _ _ hA1 hA2 hB1 hB2 hS hAB hS2

set_option maxHeartbeats 0 in
theorem OMA.solution : OMA.R_Erdos99_erdos_99_R3_H3_R1_H2_R2.H1 := by
  intro A hsep hdiam p hp hq
  obtain ⟨q, hqA, hpq⟩ := hq
  classical
  by_contra hcon
  push Not at hcon
  have hD : 0 < (q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2 := by
    rw [← OMA.E99.dist_sq p q, hpq]
    exact pow_pos (by linarith) 2
  have hX : ∀ r ∈ (A.erase p).filter (fun r => dist p r < 2 / Real.sqrt 3),
      r ∈ A ∧ 1 ≤ (r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2 ∧ (r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2 < 4 / 3 ∧
      0 < (r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1) := by
    intro r hr
    obtain ⟨hr1, hr2⟩ := Finset.mem_filter.mp hr
    obtain ⟨hrp, hrA⟩ := Finset.mem_erase.mp hr1
    have h1 : 1 ≤ dist p r := hsep p hp r hrA (Ne.symm hrp)
    have h1' : 1 ≤ dist p r ^ 2 := one_le_pow₀ h1
    have h2 : dist p r ^ 2 < 4 / 3 := by
      have h3 : (2 / Real.sqrt 3) ^ 2 = 4 / 3 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      have h4 : dist p r ^ 2 < (2 / Real.sqrt 3) ^ 2 :=
        pow_lt_pow_left₀ hr2 dist_nonneg (by norm_num)
      rwa [h3] at h4
    have h5 : dist q r ≤ dist p q := by
      rw [hpq]
      exact Metric.dist_le_diam_of_mem A.finite_toSet.isBounded hqA hrA
    have h6 : dist q r ^ 2 ≤ dist p q ^ 2 := pow_le_pow_left₀ dist_nonneg h5 2
    rw [OMA.E99.dist_sq] at h1' h2 h6
    rw [OMA.E99.dist_sq p q] at h6
    refine ⟨hrA, h1', h2, ?_⟩
    have e1 : (r 0 - q 0) ^ 2 + (r 1 - q 1) ^ 2 = ((r 0 - p 0) ^ 2 + (r 1 - p 1) ^ 2) -
        2 * ((r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1)) +
        ((q 0 - p 0) ^ 2 + (q 1 - p 1) ^ 2) := by ring
    linarith [h1', h6, e1]
  obtain ⟨r, hr, s, hs, hrs, hf⟩ := Finset.exists_ne_map_eq_of_card_lt_of_maps_to
    (t := (Finset.univ : Finset (Fin 4))) (by simpa using hcon)
    (f := fun r : EuclideanSpace ℝ (Fin 2) =>
      if (r 1 - p 1) * (q 0 - p 0) - (r 0 - p 0) * (q 1 - p 1) ≤
          -((r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1)) then (0 : Fin 4)
      else if (r 1 - p 1) * (q 0 - p 0) - (r 0 - p 0) * (q 1 - p 1) ≤ 0 then 1
      else if (r 1 - p 1) * (q 0 - p 0) - (r 0 - p 0) * (q 1 - p 1) ≤
          (r 0 - p 0) * (q 0 - p 0) + (r 1 - p 1) * (q 1 - p 1) then 2 else 3)
    (fun _ _ => Finset.mem_univ _)
  have hsec := OMA.E99.sector _ _ _ _ hf
  obtain ⟨hrA, hA1, hA2, hXr⟩ := hX r hr
  obtain ⟨hsA, hB1, hB2, hXs⟩ := hX s hs
  obtain ⟨hc0, hc1⟩ := OMA.E99.cone _ _ _ _ hXr hXs hsec
  have hrs1 : 1 ≤ dist r s := hsep r hrA s hsA hrs
  have hrs2 : 1 ≤ dist r s ^ 2 := one_le_pow₀ hrs1
  rw [OMA.E99.dist_sq] at hrs2
  have hsep' : 1 ≤ ((r 0 - p 0) - (s 0 - p 0)) ^ 2 + ((r 1 - p 1) - (s 1 - p 1)) ^ 2 := by
    have e : ((r 0 - p 0) - (s 0 - p 0)) ^ 2 + ((r 1 - p 1) - (s 1 - p 1)) ^ 2 =
        (s 0 - r 0) ^ 2 + (s 1 - r 1) ^ 2 := by ring
    rw [e]
    exact hrs2
  exact OMA.E99.core (r 0 - p 0) (r 1 - p 1) (s 0 - p 0) (s 1 - p 1) (q 0 - p 0) (q 1 - p 1)
    hA1 hA2 hB1 hB2 hD hc0 hc1 hsep'
