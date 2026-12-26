import OMAReductions.R_OeisA245211_conjecture_R1_H2_R1

-- Step OeisA245211.conjecture.R1.H2.R1.H2: hypothesis H2 of reduction OeisA245211.conjecture.R1.H2.R1
-- Credit: @TheLittleOne1234

/-! Prime-power cofactors `r^e` (`e ≥ 8`, `r > 4e`) give no fixed point.

With `P = 2p+1`, `Q = 2q+1`, `N = r^e`, `K = 4e+5`, `S = ∑_{j≤e} (j+1) r^j`, put `D = K N - 4 S`,
`X = D P - K N`, `Y = D Q - K N`. The equation gives `X Y = 4 K N S`, and
`(r-1)^2 D = N g - 4` with `g = r^2 - (4e+2) r + 4e+5 ≥ 4`, so `X g + 4K` is a positive multiple of `D`.
For the smaller cofactor `X ≤ Y` one gets `P < r^3`, hence `r^(e-2) ∣ Q`; then `Y` is large,
`X ≥ (D - 4K)/g` forces `X Y` above `4 K N S`. Only `r^e ∣ P Q`, `e ≥ 8` and `r > 4e` are used. -/

open Finset

namespace A245211H2

/-- Closed form of `∑_{j ≤ e} (j+1) r^j`, multiplied by `(r-1)^2`. -/
private lemma sum_closed (r e : ℕ) :
    ((r : ℤ) - 1) ^ 2 * (((∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j : ℕ)) : ℤ) =
      ((e : ℤ) + 1) * (r : ℤ) ^ 2 * (r : ℤ) ^ e - ((e : ℤ) + 2) * r * (r : ℤ) ^ e + 1 := by
  induction e with
  | zero => simp; ring
  | succ k ih =>
    rw [Finset.sum_range_succ]
    push_cast at ih ⊢
    rw [mul_add, ih]
    ring

/-- If `r^e ∣ P*Q` and `P < r^3`, then `r^(e-2) ∣ Q`. -/
private lemma pow_dvd_right_of_small {r e P Q : ℕ} (hr : r.Prime) (hP : 0 < P)
    (hQ : 0 < Q) (hPlt : P < r ^ 3) (h : r ^ e ∣ P * Q) : r ^ (e - 2) ∣ Q := by
  have hPQ : P * Q ≠ 0 := by positivity
  rw [hr.pow_dvd_iff_le_factorization hPQ, Nat.factorization_mul hP.ne' hQ.ne',
    Finsupp.add_apply] at h
  rw [hr.pow_dvd_iff_le_factorization hQ.ne']
  have hv : P.factorization r ≤ 2 := by
    by_contra hc
    have h3 : r ^ 3 ∣ P :=
      (hr.pow_dvd_iff_le_factorization hP.ne').mpr (by omega)
    exact absurd (Nat.le_of_dvd hP h3) (by omega)
  omega

/-- Elementary power bounds for `R ≥ 33`. -/
private lemma pow_facts (R : ℤ) (hR : 33 ≤ R) :
    8 * R ^ 3 + 4 ≤ R ^ 6 ∧ (R - 1) ^ 2 ≤ R ^ 2 ∧ 1 ≤ R ^ 2 ∧ R * (R - 1) ^ 2 < R ^ 3 := by
  have h0 : (0 : ℤ) ≤ R := by linarith
  have h3 : 33 ≤ R ^ 3 := by
    have : R ≤ R ^ 3 := by
      calc R = R ^ 1 := (pow_one R).symm
        _ ≤ R ^ 3 := pow_le_pow_right₀ (by linarith) (by norm_num)
    linarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have e : R ^ 6 = R ^ 3 * R ^ 3 := by ring
    rw [e]
    have := mul_le_mul_of_nonneg_right h3 (show (0 : ℤ) ≤ R ^ 3 by positivity)
    linarith
  · have e : R ^ 2 - (R - 1) ^ 2 = 2 * R - 1 := by ring
    linarith
  · nlinarith
  · have e : R ^ 3 - R * (R - 1) ^ 2 = 2 * R ^ 2 - R := by ring
    have : R ≤ R ^ 2 := by nlinarith
    nlinarith

set_option maxHeartbeats 2000000 in
/-- The integer heart of the argument, for the smaller of the two cofactors `X ≤ Y`. -/
private lemma core (R E n m s D g K X Y P Q : ℤ) (hE : 8 ≤ E) (hR : 4 * E + 1 ≤ R)
    (hK : K = 4 * E + 5) (hn : n = m * R ^ 2) (hm : R ^ 6 ≤ m)
    (hS : (R - 1) ^ 2 * s = (E + 1) * R ^ 2 * n - (E + 2) * R * n + 1)
    (hD : (R - 1) ^ 2 * D = n * g - 4) (hg4 : 4 ≤ g)
    (hDpos : 0 < D) (hsle : s ≤ 2 * (E + 1) * n) (hP : 1 ≤ P)
    (hX : X = D * P - K * n) (hY : Y = D * Q - K * n)
    (hXpos : 0 < X) (hXY : X ≤ Y) (hprod : X * Y = 4 * K * n * s)
    (hsmall : P < R ^ 3 → m ≤ Q) : False := by
  have hR33 : 33 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨F6, Fc, F1, Fcube⟩ := pow_facts R hR33
  have hc0 : 0 < (R - 1) ^ 2 := pow_pos (by linarith) 2
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hmn : m ≤ n := by
    rw [hn]; have := mul_le_mul_of_nonneg_left F1 hm0.le; linarith
  have hn0 : 0 < n := by linarith
  have hKpos : 0 < K := by rw [hK]; linarith
  have hK2R : K ≤ 2 * R := by rw [hK]; linarith
  have hg0 : 0 < g := by linarith
  have hYpos : 0 < Y := lt_of_lt_of_le hXpos hXY
  -- (a) X ≤ 6(E+1) n
  have hX6 : X ≤ 6 * (E + 1) * n := by
    have h1 : X * X ≤ X * Y := mul_le_mul_of_nonneg_left hXY hXpos.le
    have h2 : 4 * K * n * s ≤ 4 * K * n * (2 * (E + 1) * n) :=
      mul_le_mul_of_nonneg_left hsle (by positivity)
    have h3 : (6 * (E + 1) * n) * (6 * (E + 1) * n) - 4 * K * n * (2 * (E + 1) * n) =
        (n * n) * ((E + 1) * (4 * E - 4)) := by rw [hK]; ring
    have h4 : 0 ≤ (n * n) * ((E + 1) * (4 * E - 4)) :=
      mul_nonneg (mul_self_nonneg n) (mul_nonneg (by linarith) (by linarith))
    by_contra hc
    push_neg at hc
    have : (6 * (E + 1) * n) * (6 * (E + 1) * n) < X * X :=
      mul_self_lt_mul_self (by positivity) hc
    linarith
  -- (b) P < R^3
  have hD3 : 3 * n ≤ (R - 1) ^ 2 * D := by
    have := mul_le_mul_of_nonneg_left hg4 hn0.le
    have : 4 ≤ n := by linarith [pow_pos hR0 3]
    linarith
  have hPlt : P < R ^ 3 := by
    have hDP : D * P ≤ (10 * E + 11) * n := by
      have e : D * P = X + K * n := by rw [hX]; ring
      rw [e, hK]; linarith
    have h1 : (R - 1) ^ 2 * (D * P) ≤ (R - 1) ^ 2 * ((10 * E + 11) * n) :=
      mul_le_mul_of_nonneg_left hDP hc0.le
    have h2 : 3 * n * P ≤ (R - 1) ^ 2 * D * P :=
      mul_le_mul_of_nonneg_right hD3 (by linarith)
    have h3 : n * (3 * P) ≤ n * ((10 * E + 11) * (R - 1) ^ 2) := by
      have e1 : n * (3 * P) = 3 * n * P := by ring
      have e2 : n * ((10 * E + 11) * (R - 1) ^ 2) = (R - 1) ^ 2 * ((10 * E + 11) * n) := by ring
      have e3 : (R - 1) ^ 2 * D * P = (R - 1) ^ 2 * (D * P) := by ring
      rw [e1, e2]; rw [e3] at h2; linarith
    have h4 : 3 * P ≤ (10 * E + 11) * (R - 1) ^ 2 := le_of_mul_le_mul_left h3 hn0
    have h5 : (10 * E + 11) * (R - 1) ^ 2 ≤ (3 * R) * (R - 1) ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) hc0.le
    have e : (3 * R) * (R - 1) ^ 2 = 3 * (R * (R - 1) ^ 2) := by ring
    linarith
  have hmQ := hsmall hPlt
  -- (c) X g + 4K ≥ D, from X g + 4K = D (P g - K (R-1)^2)
  have hk : X * g + 4 * K = D * (P * g - K * (R - 1) ^ 2) := by
    rw [hX]; linear_combination K * hD
  have hXg : D ≤ X * g + 4 * K := by
    have hpos : 0 < X * g + 4 * K := by
      have := mul_pos hXpos hg0; linarith
    rw [hk] at hpos ⊢
    have hk1 : 0 < P * g - K * (R - 1) ^ 2 := by
      by_contra hc; push_neg at hc
      have := mul_nonpos_of_nonneg_of_nonpos hDpos.le hc
      linarith
    have := mul_le_mul_of_nonneg_left (show (1 : ℤ) ≤ P * g - K * (R - 1) ^ 2 by linarith)
      hDpos.le
    linarith
  -- (d) Y ≥ D m - K n
  have hYm : D * m - K * n ≤ Y := by
    have := mul_le_mul_of_nonneg_left hmQ hDpos.le
    rw [hY]; linarith
  -- (e) (D - 4K) Y ≤ g (4Kns)
  have he : (D - 4 * K) * Y ≤ g * (4 * K * n * s) := by
    have h1 : (D - 4 * K) * Y ≤ (X * g) * Y :=
      mul_le_mul_of_nonneg_right (by linarith) hYpos.le
    have h2 : (X * g) * Y = g * (X * Y) := by ring
    rw [h2, hprod] at h1; exact h1
  -- scaled quantities
  have hKc : K * (R - 1) ^ 2 ≤ 2 * R ^ 3 := by
    have := mul_le_mul hK2R Fc hc0.le (by linarith)
    have e : 2 * R * R ^ 2 = 2 * R ^ 3 := by ring
    linarith
  have hR6n : R ^ 6 ≤ n := le_trans hm hmn
  have hng : 4 * n ≤ n * g := by have := mul_le_mul_of_nonneg_left hg4 hn0.le; linarith
  -- A := (R-1)^2 (D - 4K) = n g - 4 - 4K(R-1)^2
  have hA : (R - 1) ^ 2 * (D - 4 * K) = n * g - 4 - 4 * K * (R - 1) ^ 2 := by
    linear_combination hD
  have hA16 : 12 * (n * g) ≤ 16 * ((R - 1) ^ 2 * (D - 4 * K)) := by
    rw [hA]; nlinarith
  have hApos : 0 < (R - 1) ^ 2 * (D - 4 * K) := by
    have : 0 < n * g := mul_pos hn0 hg0
    linarith
  -- B := (n g - 4) m - K n (R-1)^2 ≤ (R-1)^2 Y
  have hBY : (n * g - 4) * m - K * n * (R - 1) ^ 2 ≤ (R - 1) ^ 2 * Y := by
    have e : (R - 1) ^ 2 * (D * m - K * n) = (n * g - 4) * m - K * n * (R - 1) ^ 2 := by
      linear_combination m * hD
    rw [← e]; exact mul_le_mul_of_nonneg_left hYm hc0.le
  have hB16 : 12 * (n * g * m) ≤ 16 * ((n * g - 4) * m - K * n * (R - 1) ^ 2) := by
    have h1 : K * n * (R - 1) ^ 2 ≤ 2 * R ^ 3 * n := by
      have := mul_le_mul_of_nonneg_left hKc hn0.le
      have e1 : K * n * (R - 1) ^ 2 = n * (K * (R - 1) ^ 2) := by ring
      have e2 : 2 * R ^ 3 * n = n * (2 * R ^ 3) := by ring
      rw [e1, e2]; exact this
    have h2 : 4 * (n * m) ≤ n * g * m := by
      have := mul_le_mul_of_nonneg_right hng hm0.le
      have e : 4 * n * m = 4 * (n * m) := by ring
      linarith
    have h3 : 2 * R ^ 3 + 4 ≤ m := by linarith
    have h4 : n * (2 * R ^ 3 + 4) ≤ n * m := mul_le_mul_of_nonneg_left h3 hn0.le
    have h5 : 4 * m ≤ 4 * n := by linarith
    have e : n * (2 * R ^ 3 + 4) = 2 * R ^ 3 * n + 4 * n := by ring
    nlinarith
  have hBpos : 0 < (n * g - 4) * m - K * n * (R - 1) ^ 2 := by
    have : 0 < n * g * m := by positivity
    linarith
  -- upper bound on the product
  have hAY : ((R - 1) ^ 2 * (D - 4 * K)) * ((R - 1) ^ 2 * Y) ≤
      (R - 1) ^ 2 * (R - 1) ^ 2 * (g * (4 * K * n * s)) := by
    have e : ((R - 1) ^ 2 * (D - 4 * K)) * ((R - 1) ^ 2 * Y) =
        (R - 1) ^ 2 * (R - 1) ^ 2 * ((D - 4 * K) * Y) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left he (by positivity)
  have hs2 : (R - 1) ^ 2 * s ≤ (E + 1) * R ^ 2 * n := by
    have : 0 < (E + 2) * R * n := by
      have : 0 < E + 2 := by linarith
      positivity
    linarith
  have hRHS : (R - 1) ^ 2 * (R - 1) ^ 2 * (g * (4 * K * n * s)) ≤
      4 * K * (E + 1) * n * n * g * R ^ 4 := by
    have e : (R - 1) ^ 2 * (R - 1) ^ 2 * (g * (4 * K * n * s)) =
        (4 * K * n * g * (R - 1) ^ 2) * ((R - 1) ^ 2 * s) := by ring
    rw [e]
    have hc : 0 ≤ 4 * K * n * g * (R - 1) ^ 2 := by positivity
    have hE1 : 0 ≤ E + 1 := by linarith
    calc (4 * K * n * g * (R - 1) ^ 2) * ((R - 1) ^ 2 * s)
        ≤ (4 * K * n * g * (R - 1) ^ 2) * ((E + 1) * R ^ 2 * n) :=
          mul_le_mul_of_nonneg_left hs2 hc
      _ = (4 * K * (E + 1) * n * n * g * R ^ 2) * (R - 1) ^ 2 := by ring
      _ ≤ (4 * K * (E + 1) * n * n * g * R ^ 2) * R ^ 2 :=
          mul_le_mul_of_nonneg_left Fc (by positivity)
      _ = 4 * K * (E + 1) * n * n * g * R ^ 4 := by ring
  have hAB : ((R - 1) ^ 2 * (D - 4 * K)) * ((n * g - 4) * m - K * n * (R - 1) ^ 2) ≤
      4 * K * (E + 1) * n * n * g * R ^ 4 := by
    have := mul_le_mul_of_nonneg_left hBY hApos.le
    linarith
  have hlow : (12 * (n * g)) * (12 * (n * g * m)) ≤
      (16 * ((R - 1) ^ 2 * (D - 4 * K))) * (16 * ((n * g - 4) * m - K * n * (R - 1) ^ 2)) :=
    mul_le_mul hA16 hB16 (by positivity) (by linarith)
  have hfin2 : (n * n * g) * (144 * (g * m)) ≤ (n * n * g) * (1024 * K * (E + 1) * R ^ 4) := by
    have e1 : (n * n * g) * (144 * (g * m)) = (12 * (n * g)) * (12 * (n * g * m)) := by ring
    have e2 : (16 * ((R - 1) ^ 2 * (D - 4 * K))) * (16 * ((n * g - 4) * m - K * n * (R - 1) ^ 2))
        = 256 * (((R - 1) ^ 2 * (D - 4 * K)) * ((n * g - 4) * m - K * n * (R - 1) ^ 2)) := by
      ring
    have e3 : (n * n * g) * (1024 * K * (E + 1) * R ^ 4) =
        256 * (4 * K * (E + 1) * n * n * g * R ^ 4) := by ring
    rw [e1, e3]; rw [e2] at hlow; linarith
  have hfin3 : 144 * (g * m) ≤ 1024 * K * (E + 1) * R ^ 4 :=
    le_of_mul_le_mul_left hfin2 (by positivity)
  have hgm : 4 * R ^ 6 ≤ g * m := mul_le_mul hg4 hm (by positivity) hg0.le
  have hfin4 : R ^ 4 * (576 * R ^ 2) ≤ R ^ 4 * (1024 * K * (E + 1)) := by
    have e1 : R ^ 4 * (576 * R ^ 2) = 144 * (4 * R ^ 6) := by ring
    have e2 : R ^ 4 * (1024 * K * (E + 1)) = 1024 * K * (E + 1) * R ^ 4 := by ring
    rw [e1, e2]; linarith
  have hfin5 : 576 * R ^ 2 ≤ 1024 * K * (E + 1) := le_of_mul_le_mul_left hfin4 (by positivity)
  have hRR : (4 * E + 1) * (4 * E + 1) ≤ R * R := mul_le_mul hR hR (by linarith) (by linarith)
  rw [hK] at hfin5
  nlinarith

/-- The two cofactors cannot both be negative. -/
private lemma not_both_neg (R E n m D K P Q : ℤ) (hE : 8 ≤ E) (hR : 4 * E + 1 ≤ R)
    (hK : K = 4 * E + 5) (hn : n = m * R ^ 2) (hm : R ^ 6 ≤ m)
    (hD3 : 3 * n ≤ (R - 1) ^ 2 * D) (hDpos : 0 < D) (hP : 1 ≤ P) (hQ : 1 ≤ Q)
    (hPQn : n ≤ P * Q) (hX : D * P - K * n < 0) (hY : D * Q - K * n < 0) : False := by
  have hR33 : 33 ≤ R := by linarith
  have hR0 : 0 < R := by linarith
  obtain ⟨F6, Fc, F1, -⟩ := pow_facts R hR33
  have hc0 : 0 < (R - 1) ^ 2 := pow_pos (by linarith) 2
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hmn : m ≤ n := by
    rw [hn]; have := mul_le_mul_of_nonneg_left F1 hm0.le; linarith
  have hn0 : 0 < n := by linarith
  have hK0 : 0 ≤ K := by rw [hK]; linarith
  have hK2R : K ≤ 2 * R := by rw [hK]; linarith
  have h1 : (D * P) * (D * Q) < (K * n) * (K * n) :=
    mul_lt_mul'' (by linarith) (by linarith) (by positivity) (by positivity)
  have h2 : D * D * n ≤ (D * P) * (D * Q) := by
    have e : (D * P) * (D * Q) = D * D * (P * Q) := by ring
    rw [e]; exact mul_le_mul_of_nonneg_left hPQn (by positivity)
  have h3 : ((R - 1) ^ 2 * D) * ((R - 1) ^ 2 * D) * n <
      ((R - 1) ^ 2 * (R - 1) ^ 2 * (K * K)) * (n * n) := by
    have e1 : ((R - 1) ^ 2 * D) * ((R - 1) ^ 2 * D) * n =
        (R - 1) ^ 2 * (R - 1) ^ 2 * (D * D * n) := by ring
    have e2 : ((R - 1) ^ 2 * (R - 1) ^ 2 * (K * K)) * (n * n) =
        (R - 1) ^ 2 * (R - 1) ^ 2 * ((K * n) * (K * n)) := by ring
    rw [e1, e2]
    exact mul_lt_mul_of_pos_left (by linarith) (by positivity)
  have h4 : (3 * n) * (3 * n) * n ≤ ((R - 1) ^ 2 * D) * ((R - 1) ^ 2 * D) * n :=
    mul_le_mul_of_nonneg_right (mul_le_mul hD3 hD3 (by positivity) (by linarith)) hn0.le
  have h5 : (R - 1) ^ 2 * (R - 1) ^ 2 * (K * K) ≤ 4 * R ^ 6 := by
    have a1 := mul_le_mul Fc Fc hc0.le (by positivity)
    have a2 : K * K ≤ (2 * R) * (2 * R) := mul_le_mul hK2R hK2R hK0 (by linarith)
    have a3 := mul_le_mul a1 a2 (by positivity) (by positivity)
    have e : R ^ 2 * R ^ 2 * ((2 * R) * (2 * R)) = 4 * R ^ 6 := by ring
    linarith
  have h6 : ((R - 1) ^ 2 * (R - 1) ^ 2 * (K * K)) * (n * n) ≤ (4 * R ^ 6) * (n * n) :=
    mul_le_mul_of_nonneg_right h5 (by positivity)
  have h7 : (4 * R ^ 6) * (n * n) < (9 * n) * (n * n) := by
    apply mul_lt_mul_of_pos_right _ (by positivity)
    have : R ^ 6 ≤ n := le_trans hm hmn
    have : 0 < R ^ 6 := by positivity
    linarith
  have e : (3 * n) * (3 * n) * n = (9 * n) * (n * n) := by ring
  linarith

set_option maxHeartbeats 2000000 in
theorem H2_holds : OMA.R_OeisA245211_conjecture_R1_H2_R1.H2 := by
  intro r e p q hr he8 _ _ her _ _ _ _ _ _ _ _ hdvd heqN
  obtain ⟨S, hSdef⟩ : ∃ S : ℕ, S = ∑ j ∈ Finset.range (e + 1), (j + 1) * r ^ j := ⟨_, rfl⟩
  rw [← hSdef] at heqN
  have hS0 := sum_closed r e
  rw [← hSdef] at hS0
  obtain ⟨R, hRdef⟩ : ∃ R : ℤ, R = r := ⟨_, rfl⟩
  obtain ⟨E, hEdef⟩ : ∃ E : ℤ, E = e := ⟨_, rfl⟩
  obtain ⟨n, hndef⟩ : ∃ n : ℤ, n = (r : ℤ) ^ e := ⟨_, rfl⟩
  obtain ⟨m, hmdef⟩ : ∃ m : ℤ, m = (r : ℤ) ^ (e - 2) := ⟨_, rfl⟩
  obtain ⟨s, hsdef⟩ : ∃ s : ℤ, s = (S : ℤ) := ⟨_, rfl⟩
  obtain ⟨P, hPdef⟩ : ∃ P : ℤ, P = 2 * (p : ℤ) + 1 := ⟨_, rfl⟩
  obtain ⟨Q, hQdef⟩ : ∃ Q : ℤ, Q = 2 * (q : ℤ) + 1 := ⟨_, rfl⟩
  have hE : 8 ≤ E := by rw [hEdef]; exact_mod_cast he8
  have hR : 4 * E + 1 ≤ R := by rw [hEdef, hRdef]; exact_mod_cast her
  have hR0 : 0 < R := by linarith
  have hn : n = m * R ^ 2 := by
    rw [hndef, hmdef, hRdef, ← pow_add]; congr 1; omega
  have hm : R ^ 6 ≤ m := by
    rw [hmdef, hRdef]; exact pow_le_pow_right₀ (by exact_mod_cast hr.one_le) (by omega)
  have hS : (R - 1) ^ 2 * s = (E + 1) * R ^ 2 * n - (E + 2) * R * n + 1 := by
    rw [hsdef, hRdef, hEdef, hndef]; exact hS0
  obtain ⟨K, hK⟩ : ∃ K : ℤ, K = 4 * E + 5 := ⟨_, rfl⟩
  obtain ⟨D, hDdef⟩ : ∃ D : ℤ, D = K * n - 4 * s := ⟨_, rfl⟩
  obtain ⟨g, hgdef⟩ : ∃ g : ℤ, g = R ^ 2 - (4 * E + 2) * R + (4 * E + 5) := ⟨_, rfl⟩
  have hD : (R - 1) ^ 2 * D = n * g - 4 := by
    rw [hDdef, hgdef, hK]; linear_combination (-4) * hS
  have hR33 : 33 ≤ R := by linarith
  obtain ⟨F6, Fc, F1, -⟩ := pow_facts R hR33
  have hm0 : 0 < m := lt_of_lt_of_le (by positivity) hm
  have hmn : m ≤ n := by
    rw [hn]; have := mul_le_mul_of_nonneg_left F1 hm0.le; linarith
  have hn0 : 0 < n := by linarith
  have hg4 : 4 ≤ g := by
    have e : g - 4 = (R - 4 * E - 1) * (R - 1) := by rw [hgdef]; ring
    have := mul_nonneg (show (0 : ℤ) ≤ R - 4 * E - 1 by linarith)
      (show (0 : ℤ) ≤ R - 1 by linarith)
    linarith
  have hc0 : 0 < (R - 1) ^ 2 := pow_pos (by linarith) 2
  have hD3 : 3 * n ≤ (R - 1) ^ 2 * D := by
    have := mul_le_mul_of_nonneg_left hg4 hn0.le
    have : 4 ≤ n := by linarith [pow_pos hR0 3]
    linarith
  have hDpos : 0 < D := by
    by_contra hc; push_neg at hc
    have : (R - 1) ^ 2 * D ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le hc
    linarith
  have hspos : 0 < s := by
    have h1 : 0 < (R - 1) ^ 2 * s := by
      rw [hS]
      have a : (E + 2) ≤ (E + 1) * R := by nlinarith
      have b : (E + 2) * R * n ≤ (E + 1) * R ^ 2 * n := by
        have := mul_le_mul_of_nonneg_right a (show (0 : ℤ) ≤ R * n by positivity)
        have e1 : (E + 2) * (R * n) = (E + 2) * R * n := by ring
        have e2 : (E + 1) * R * (R * n) = (E + 1) * R ^ 2 * n := by ring
        linarith
      linarith
    by_contra hc; push_neg at hc
    have : (R - 1) ^ 2 * s ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le hc
    linarith
  have hsle : s ≤ 2 * (E + 1) * n := by
    have h1 : (R - 1) ^ 2 * (2 * (E + 1) * n - s) =
        n * ((E + 1) * R ^ 2 - (3 * E + 2) * R + 2 * E + 2) - 1 := by
      linear_combination (-1) * hS
    have h2 : 1 ≤ (E + 1) * R ^ 2 - (3 * E + 2) * R + 2 * E + 2 := by nlinarith
    have h3 : 0 < (R - 1) ^ 2 * (2 * (E + 1) * n - s) := by
      rw [h1]; have := mul_le_mul_of_nonneg_left h2 hn0.le
      have : 4 ≤ n := by linarith [pow_pos hR0 3]
      linarith
    by_contra hc; push_neg at hc
    have : (R - 1) ^ 2 * (2 * (E + 1) * n - s) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hc0.le (by linarith)
    linarith
  -- the equation in ℤ
  have heqZ : s * P * Q = K * n * p * q := by
    have := congrArg (fun x : ℕ => (x : ℤ)) heqN
    push_cast at this
    rw [hsdef, hPdef, hQdef, hK, hndef, hEdef]; linear_combination this
  have heq : 4 * s * P * Q = K * n * (P - 1) * (Q - 1) := by
    rw [hPdef, hQdef]; rw [hPdef, hQdef] at heqZ; linear_combination 4 * heqZ
  have hP : 1 ≤ P := by rw [hPdef]; linarith [(show (0 : ℤ) ≤ p by positivity)]
  have hQ : 1 ≤ Q := by rw [hQdef]; linarith [(show (0 : ℤ) ≤ q by positivity)]
  have hprod : (D * P - K * n) * (D * Q - K * n) = 4 * K * n * s := by
    rw [hDdef]; linear_combination (-(K * n - 4 * s)) * heq
  have hPQn : n ≤ P * Q := by
    have hpos : 0 < (2 * p + 1) * (2 * q + 1) := by positivity
    have h := Nat.le_of_dvd hpos hdvd
    have h' : ((r ^ e : ℕ) : ℤ) ≤ (((2 * p + 1) * (2 * q + 1) : ℕ) : ℤ) := by exact_mod_cast h
    push_cast at h'
    rw [hndef, hPdef, hQdef]; exact h'
  -- the small-cofactor implication, both ways
  have hsmallP : P < R ^ 3 → m ≤ Q := by
    intro h
    have hN : 2 * p + 1 < r ^ 3 := by
      have : ((2 * p + 1 : ℕ) : ℤ) < ((r ^ 3 : ℕ) : ℤ) := by
        push_cast; rw [← hRdef, ← hPdef]; exact h
      exact_mod_cast this
    have h1 := pow_dvd_right_of_small (P := 2 * p + 1) (Q := 2 * q + 1) hr (by omega) (by omega) hN hdvd
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : ((r ^ (e - 2) : ℕ) : ℤ) ≤ ((2 * q + 1 : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at h3
    rw [hmdef, hQdef]; exact h3
  have hsmallQ : Q < R ^ 3 → m ≤ P := by
    intro h
    have hN : 2 * q + 1 < r ^ 3 := by
      have : ((2 * q + 1 : ℕ) : ℤ) < ((r ^ 3 : ℕ) : ℤ) := by
        push_cast; rw [← hRdef, ← hQdef]; exact h
      exact_mod_cast this
    have h1 := pow_dvd_right_of_small (P := 2 * q + 1) (Q := 2 * p + 1) hr (by omega) (by omega) hN
      (by rw [mul_comm]; exact hdvd)
    have h2 := Nat.le_of_dvd (by omega) h1
    have h3 : ((r ^ (e - 2) : ℕ) : ℤ) ≤ ((2 * p + 1 : ℕ) : ℤ) := by exact_mod_cast h2
    push_cast at h3
    rw [hmdef, hPdef]; exact h3
  -- both factors are positive
  have hXYpos : 0 < (D * P - K * n) * (D * Q - K * n) := by
    rw [hprod]
    have : 0 < K := by rw [hK]; linarith
    exact mul_pos (mul_pos (mul_pos (by norm_num) this) hn0) hspos
  have hXpos : 0 < D * P - K * n := by
    by_contra hc; push_neg at hc
    have hY : D * Q - K * n < 0 := by
      by_contra hc'; push_neg at hc'
      have : (D * P - K * n) * (D * Q - K * n) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hc hc'
      linarith
    have hX : D * P - K * n < 0 := by
      rcases lt_or_eq_of_le hc with h | h
      · exact h
      · rw [h, zero_mul] at hXYpos; exact absurd hXYpos (lt_irrefl 0)
    exact not_both_neg R E n m D K P Q hE hR hK hn hm hD3 hDpos hP hQ hPQn hX hY
  have hYpos : 0 < D * Q - K * n := by
    by_contra hc; push_neg at hc
    have : (D * P - K * n) * (D * Q - K * n) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hXpos.le hc
    linarith
  rcases le_total (D * P - K * n) (D * Q - K * n) with hle | hle
  · exact core R E n m s D g K _ _ P Q hE hR hK hn hm hS hD hg4 hDpos hsle hP
      rfl rfl hXpos hle hprod hsmallP
  · exact core R E n m s D g K _ _ Q P hE hR hK hn hm hS hD hg4 hDpos hsle hQ
      rfl rfl hYpos hle (by rw [mul_comm]; exact hprod) hsmallQ

end A245211H2

theorem OMA.solution : OMA.R_OeisA245211_conjecture_R1_H2_R1.H2 := A245211H2.H2_holds

