import OMAStatements.S_oeis_a096537
import Mathlib

-- Source: proofs/oeis-a096537.R2.H1.lean, H2.lean, H3.lean


namespace A096537Disproof

open Finset Filter Polynomial Real Stirling

open OMA.S_oeis_a096537 (expTrunc tower a)

lemma deriv_expTrunc_tower (N : ℕ) (g : Polynomial ℚ) :
    derivative (expTrunc (N + 1) g) = derivative g * expTrunc N g := by
  unfold expTrunc
  rw [sum_range_succ', map_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    derivative_one, add_zero]
  rw [map_sum, mul_sum]
  apply sum_congr rfl
  intro i _
  rw [derivative_smul, derivative_pow_succ, ← C_mul', ← C_mul']
  rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, mul_inv, map_mul]
  have h : C ((i : ℚ) + 1)⁻¹ * C ((i : ℚ) + 1) = (1 : Polynomial ℚ) := by
    rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  linear_combination (norm := ring) (C (i.factorial : ℚ)⁻¹ * g ^ i * derivative g) * h

lemma tower_coeff_recur (N y r : ℕ) (hr : r < N) (p : Polynomial ℚ) :
    let q := expTrunc N (((y + 1 : ℚ) • X) * p)
    (r + 1 : ℚ) * q.coeff (r + 1) =
      (y + 1 : ℚ) * (∑ j ∈ range (r + 1), (j + 1 : ℚ) * p.coeff j * q.coeff (r - j)) := by
  intro q
  let g : Polynomial ℚ := ((y + 1 : ℚ) • X) * p
  have der : (derivative q).coeff r = (derivative g * q).coeff r := by
    change (derivative (expTrunc N g)).coeff r = (derivative g * expTrunc N g).coeff r
    obtain _ | N := N
    · omega
    rw [deriv_expTrunc_tower]
    have split : expTrunc (N + 1) g =
        expTrunc N g + ((↑(N + 1).factorial : ℚ)⁻¹ • (g ^ (N + 1))) := by
      unfold expTrunc
      rw [sum_range_succ]
    rw [split, mul_add, coeff_add]
    have hg : g = X * (C (y + 1 : ℚ) * p) := by
      unfold g
      rw [← C_mul']
      ring
    have zero : (derivative g * ((↑(N + 1).factorial : ℚ)⁻¹ • (g ^ (N + 1)))).coeff r = 0 := by
      rw [← C_mul']
      set u := derivative g
      rw [hg, mul_pow, show ∀ (c a b : Polynomial ℚ), a * (c * (X ^ (N + 1) * b)) =
        X ^ (N + 1) * (a * c * b) from by intros; ring, coeff_X_pow_mul']
      simp [not_le.mpr hr]
    rw [zero, add_zero]
  rw [coeff_derivative, mul_comm] at der
  rw [der, coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [coeff_derivative, g, smul_mul_assoc, coeff_smul, coeff_X_mul, smul_eq_mul]
  ring

lemma tower_coeff_zero (N m k : ℕ) : (tower N m k).coeff 0 = 1 := by
  cases m with
  | zero => simp [tower]
  | succ m =>
    rw [tower, expTrunc, ← constantCoeff_apply, map_sum, sum_eq_single_of_mem 0 (by simp)]
    · simp
    · intro j _ hj
      rw [← C_mul', map_mul, map_pow]
      simp [zero_pow hj]

lemma transfer_stirling (f : ℕ → ℝ) (L : ℝ)
    (h : Tendsto (fun n : ℕ => f n / ((n : ℝ) / (Real.exp 1 - 1)) ^ n) atTop (nhds L)) :
    Tendsto (fun n : ℕ => (n.factorial : ℝ) * f n /
      (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) atTop (nhds (L / Real.sqrt (2 * Real.pi))) := by
  have aux := (h.mul (tendsto_stirlingSeq_sqrt_pi.div_const (√π))).div_const (√(2 * π))
  rw [div_self (by positivity), mul_one] at aux
  apply aux.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have np : 0 < (n : ℝ) := by exact_mod_cast hn
  have ep : 0 < exp 1 - 1 := sub_pos.mpr (one_lt_exp_iff.mpr (by norm_num))
  have pexp : (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) = ((n : ℝ) ^ n) ^ 2 * √(n : ℝ) := by
    rw [Real.rpow_add np, ← Real.sqrt_eq_rpow,
      show 2 * (n : ℝ) = ↑(n * 2 : ℕ) by push_cast; ring,
      Real.rpow_natCast, pow_mul]
  have en : exp (n : ℝ) = exp 1 ^ n := by simpa using Real.exp_nat_mul 1 n
  dsimp only [stirlingSeq]
  rw [pexp, en, Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)) (n : ℝ),
    Real.sqrt_mul (by positivity : 0 ≤ (2 : ℝ)) π, div_pow, div_pow]
  field_simp
  <;> ring_nf
  <;> simp [Real.sq_sqrt, Real.pi_pos.le]
  <;> ring

noncomputable def expCoeff (f : ℕ → ℚ) (r : ℕ) : ℚ :=
  let p : Polynomial ℚ := ∑ j ∈ range (r + 1), C (f j) * X ^ j
  (expTrunc r p).coeff r

noncomputable def b : ℕ → ℕ → ℚ
  | 0, _ => 0
  | m + 1, y =>
    let p : Polynomial ℚ := ∑ j ∈ (range (m + 1)).attach, C (b j.1 (y + 1)) * X ^ j.1
    (y : ℚ) * (expTrunc m p).coeff m
termination_by m _ => m
decreasing_by
  have := Finset.mem_range.mp j.2; omega

lemma b_succ (m y : ℕ) :
    b (m + 1) y = (y : ℚ) * expCoeff (fun j => b j (y + 1)) m := by
  rw [b]
  unfold expCoeff
  have heq : ∑ j ∈ (range (m + 1)).attach, C (b j.1 (y + 1)) * X ^ j.1 =
      ∑ j ∈ range (m + 1), C (b j (y + 1)) * X ^ j :=
    Finset.sum_attach (range (m + 1)) (fun j => C (b j (y + 1)) * X ^ j)
  dsimp only
  rw [heq]

lemma expTrunc_coeff_mono_deg (d₁ d₂ : ℕ) (hd : d₁ ≤ d₂) (r : ℕ) (hr : r ≤ d₁)
    (p : Polynomial ℚ) (hp : p.coeff 0 = 0) :
    (expTrunc d₁ p).coeff r = (expTrunc d₂ p).coeff r := by
  unfold expTrunc
  have hsum : ∀ j, r < j → (p ^ j).coeff r = 0 := by
    intro j hj
    have hdvd : X ∣ p := Polynomial.X_dvd_iff.mpr hp
    rcases hdvd with ⟨q, hq⟩
    rw [hq, mul_pow, coeff_X_pow_mul']
    simp [not_le.mpr hj]
  rw [finset_sum_coeff, finset_sum_coeff]
  have heq1 : ∑ j ∈ range (d₁ + 1), ((j.factorial : ℚ)⁻¹ • p ^ j).coeff r =
      ∑ j ∈ range (r + 1), ((j.factorial : ℚ)⁻¹ • p ^ j).coeff r := by
    symm
    apply Finset.sum_subset (range_mono (Nat.succ_le_succ hr))
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [coeff_smul, hsum j hj]
  have heq2 : ∑ j ∈ range (d₂ + 1), ((j.factorial : ℚ)⁻¹ • p ^ j).coeff r =
      ∑ j ∈ range (r + 1), ((j.factorial : ℚ)⁻¹ • p ^ j).coeff r := by
    symm
    apply Finset.sum_subset (range_mono (Nat.succ_le_succ (hr.trans hd)))
    intro j _ hj
    simp only [mem_range, not_lt] at hj
    simp [coeff_smul, hsum j hj]
  rw [heq1, heq2]

lemma expTrunc_coeff_congr (d r : ℕ) (hr : r ≤ d) (p q : Polynomial ℚ)
    (hpq : ∀ j ≤ r, p.coeff j = q.coeff j) :
    (expTrunc d p).coeff r = (expTrunc d q).coeff r := by
  have hpow : ∀ k : ℕ, ∀ j ≤ r, (p ^ k).coeff j = (q ^ k).coeff j := by
    intro k
    induction k with
    | zero => intro j _; simp
    | succ k ih =>
      intro j hj
      rw [pow_succ, pow_succ, coeff_mul, coeff_mul]
      apply Finset.sum_congr rfl
      intro x hx
      have hadd : x.1 + x.2 = j := by simpa [Finset.mem_antidiagonal] using hx
      have h1 : x.1 ≤ r := by omega
      have h2 : x.2 ≤ r := by omega
      rw [ih x.1 h1, hpq x.2 h2]
  unfold expTrunc
  simp only [finset_sum_coeff, coeff_smul, smul_eq_mul]
  apply Finset.sum_congr rfl
  intro k _
  rw [hpow k r le_rfl]

lemma poly_coeff_nonneg_mul {p q : Polynomial ℚ}
    (hp : ∀ i, 0 ≤ p.coeff i) (hq : ∀ i, 0 ≤ q.coeff i) (r : ℕ) :
    0 ≤ (p * q).coeff r := by
  rw [coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hp x.1) (hq x.2)

lemma poly_coeff_nonneg_pow {p : Polynomial ℚ} (hp : ∀ i, 0 ≤ p.coeff i) (k r : ℕ) :
    0 ≤ (p ^ k).coeff r := by
  induction k generalizing r with
  | zero => simp [coeff_one]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ]; exact poly_coeff_nonneg_mul ih hp r

lemma b_nonneg (m y : ℕ) : 0 ≤ b m y := by
  induction m using Nat.strong_induction_on generalizing y with
  | h m ih =>
    match m with
    | 0 => rw [b]
    | m + 1 =>
      rw [b_succ]
      unfold expCoeff
      apply mul_nonneg (Nat.cast_nonneg y)
      unfold expTrunc
      rw [finset_sum_coeff]
      apply Finset.sum_nonneg
      intro k _
      rw [coeff_smul, smul_eq_mul]
      apply mul_nonneg (by positivity)
      apply poly_coeff_nonneg_pow
      intro i
      rw [finset_sum_coeff]
      apply Finset.sum_nonneg
      intro j hj
      rw [coeff_C_mul, coeff_X_pow]
      split_ifs
      · have hj' : j < m + 1 := Finset.mem_range.mp hj
        simpa using ih j hj' (y + 1)
      · simp

lemma coeff_pow_succ_large_part (p : Polynomial ℚ) (hp : ∀ i, 0 ≤ p.coeff i)
    (k r : ℕ) :
    (k + 1 : ℚ) * ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (p ^ k).coeff (r - j) ≤
      (p ^ (k + 1)).coeff r := by
  induction k generalizing r with
  | zero =>
    simp only [Nat.cast_zero, zero_add, one_mul, pow_zero, pow_one, coeff_one]
    have hsum : ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (if r - j = 0 then 1 else 0) =
        if r / 2 + 1 ≤ r then p.coeff r else 0 := by
      by_cases h : r / 2 + 1 ≤ r
      · simp only [h, ↓reduceIte]
        rw [Finset.sum_eq_single r]
        · simp
        · intro j hj hne
          have hle : j ≤ r := (Finset.mem_Icc.mp hj).2
          have : r - j ≠ 0 := by omega
          simp [this]
        · intro hnot; exfalso; exact hnot (Finset.mem_Icc.mpr ⟨h, le_rfl⟩)
      · simp only [h, ↓reduceIte]
        apply Finset.sum_eq_zero
        intro j hj
        have := Finset.mem_Icc.mp hj
        omega
    rw [hsum]
    split_ifs
    · exact le_rfl
    · exact hp r
  | succ k ih =>
    rw [show p ^ (k + 1 + 1) = p * p ^ (k + 1) by ring, coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hpart : ∑ j ∈ range (r + 1), p.coeff j * (p ^ (k + 1)).coeff (r - j) =
        ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (p ^ (k + 1)).coeff (r - j) +
        ∑ j ∈ range (r / 2 + 1), p.coeff j * (p ^ (k + 1)).coeff (r - j) := by
      have hunion : range (r + 1) = Icc (r / 2 + 1) r ∪ range (r / 2 + 1) := by
        ext j; simp only [mem_range, mem_union, mem_Icc]; omega
      have hdisj : Disjoint (Icc (r / 2 + 1) r) (range (r / 2 + 1)) := by
        rw [Finset.disjoint_left]; intro j hj1 hj2
        simp only [mem_Icc] at hj1; simp only [mem_range] at hj2; omega
      rw [hunion, Finset.sum_union hdisj]
    rw [hpart]
    have hsmall : (k + 1 : ℚ) * ∑ i ∈ Icc (r / 2 + 1) r, p.coeff i * (p ^ (k + 1)).coeff (r - i) ≤
        ∑ j ∈ range (r / 2 + 1), p.coeff j * (p ^ (k + 1)).coeff (r - j) := by
      have hstep : ∑ j ∈ range (r / 2 + 1), p.coeff j * (p ^ (k + 1)).coeff (r - j) ≥
          ∑ j ∈ range (r / 2 + 1), p.coeff j *
            ((k + 1 : ℚ) * ∑ i ∈ Icc ((r - j) / 2 + 1) (r - j),
              p.coeff i * (p ^ k).coeff (r - j - i)) := by
        apply Finset.sum_le_sum
        intro j _
        exact mul_le_mul_of_nonneg_left (ih (r - j)) (hp j)
      refine le_trans ?_ hstep
      have hsub : ∀ j ∈ range (r / 2 + 1),
          ∑ i ∈ Icc (r / 2 + 1) (r - j), p.coeff i * (p ^ k).coeff (r - j - i) ≤
            ∑ i ∈ Icc ((r - j) / 2 + 1) (r - j), p.coeff i * (p ^ k).coeff (r - j - i) := by
        intro j _
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro i hi; simp only [mem_Icc] at hi ⊢; omega
        · intro i _ _; exact mul_nonneg (hp i) (poly_coeff_nonneg_pow hp k _)
      calc (k + 1 : ℚ) * ∑ i ∈ Icc (r / 2 + 1) r, p.coeff i * (p ^ (k + 1)).coeff (r - i)
          = (k + 1 : ℚ) * ∑ i ∈ Icc (r / 2 + 1) r, p.coeff i *
              ∑ j ∈ range (r - i + 1), p.coeff j * (p ^ k).coeff (r - i - j) := by
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [pow_succ', coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
        _ = (k + 1 : ℚ) * ∑ i ∈ Icc (r / 2 + 1) r, ∑ j ∈ range (r - i + 1),
              p.coeff j * (p.coeff i * (p ^ k).coeff (r - j - i)) := by
            congr 1; apply Finset.sum_congr rfl; intro i _
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
            rw [show r - i - j = r - j - i by omega]; ring
        _ = (k + 1 : ℚ) * ∑ j ∈ range (r / 2 + 1), ∑ i ∈ Icc (r / 2 + 1) (r - j),
              p.coeff j * (p.coeff i * (p ^ k).coeff (r - j - i)) := by
            congr 1
            rw [Finset.sum_sigma', Finset.sum_sigma']
            refine Finset.sum_bij (fun x _ => ⟨x.2, x.1⟩) ?_ ?_ ?_ ?_
            · intro x hx
              simp only [Finset.mem_sigma, mem_Icc, mem_range] at hx ⊢
              omega
            · intro x _ y _ h; cases x; cases y; simpa [Sigma.mk.inj_iff] using ⟨congrArg Sigma.snd h, congrArg Sigma.fst h⟩
            · intro y hy
              simp only [Finset.mem_sigma, mem_Icc, mem_range] at hy
              refine ⟨⟨y.2, y.1⟩, ?_, rfl⟩
              simp only [Finset.mem_sigma, mem_Icc, mem_range]; omega
            · intro _ _; rfl
        _ = ∑ j ∈ range (r / 2 + 1), p.coeff j *
              ((k + 1 : ℚ) * ∑ i ∈ Icc (r / 2 + 1) (r - j),
                p.coeff i * (p ^ k).coeff (r - j - i)) := by
            rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro j _
            rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
            apply Finset.sum_congr rfl; intro i _; ring
        _ ≤ ∑ j ∈ range (r / 2 + 1), p.coeff j *
              ((k + 1 : ℚ) * ∑ i ∈ Icc ((r - j) / 2 + 1) (r - j),
                p.coeff i * (p ^ k).coeff (r - j - i)) := by
            apply Finset.sum_le_sum; intro j hj
            exact mul_le_mul_of_nonneg_left
              (mul_le_mul_of_nonneg_left (hsub j hj) (by positivity)) (hp j)
    have hcast : ((k + 1 : ℕ) : ℚ) + 1 = ((k : ℚ) + 1) + 1 := by push_cast; ring
    rw [hcast]
    linarith

lemma expTrunc_coeff_large_part (p : Polynomial ℚ) (hp : ∀ i, 0 ≤ p.coeff i)
    (hp0 : p.coeff 0 = 0) (r : ℕ) :
    ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (expTrunc r p).coeff (r - j) ≤
      (expTrunc r p).coeff r := by
  unfold expTrunc
  rw [finset_sum_coeff]
  have hrhs : ∑ k ∈ range (r + 1), ((k.factorial : ℚ)⁻¹ • p ^ k).coeff r =
      ((0 : ℕ).factorial : ℚ)⁻¹ * (p ^ 0).coeff r +
      ∑ k ∈ range r, (((k + 1).factorial : ℚ)⁻¹ * (p ^ (k + 1)).coeff r) := by
    rw [Finset.sum_range_succ']
    simp only [coeff_smul, smul_eq_mul]
    ring
  rw [hrhs]
  have h0_nn : 0 ≤ ((0 : ℕ).factorial : ℚ)⁻¹ * (p ^ 0).coeff r := by
    simp [coeff_one]; split_ifs <;> norm_num
  have hterm : ∑ k ∈ range r, (k.factorial : ℚ)⁻¹ *
      ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (p ^ k).coeff (r - j) ≤
      ∑ k ∈ range r, ((k + 1).factorial : ℚ)⁻¹ * (p ^ (k + 1)).coeff r := by
    apply Finset.sum_le_sum; intro k _
    rw [Nat.factorial_succ, Nat.cast_mul, mul_inv]
    have h := coeff_pow_succ_large_part p hp k r
    have hk : (0 : ℚ) < (k + 1 : ℚ) := by positivity
    have hinv : (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (p ^ k).coeff (r - j) =
        ((k + 1 : ℚ)⁻¹ * (k.factorial : ℚ)⁻¹) *
        ((k + 1 : ℚ) * ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (p ^ k).coeff (r - j)) := by
      field_simp
    rw [hinv]
    have hcast : ((k + 1 : ℕ) : ℚ) = (k : ℚ) + 1 := by push_cast; ring
    rw [hcast]
    exact mul_le_mul_of_nonneg_left h (mul_nonneg (inv_nonneg.mpr (by positivity)) (inv_nonneg.mpr (Nat.cast_nonneg _)))
  have hlhs : ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (∑ k ∈ range (r + 1), (k.factorial : ℚ)⁻¹ • p ^ k).coeff (r - j) =
      ∑ k ∈ range r, (k.factorial : ℚ)⁻¹ *
        ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * (p ^ k).coeff (r - j) := by
    simp_rw [finset_sum_coeff, coeff_smul, smul_eq_mul]
    simp_rw [Finset.mul_sum]
    rw [Finset.sum_comm]
    have hdrop : ∑ k ∈ range (r + 1), ∑ j ∈ Icc (r / 2 + 1) r,
        p.coeff j * ((k.factorial : ℚ)⁻¹ * (p ^ k).coeff (r - j)) =
        ∑ k ∈ range r, ∑ j ∈ Icc (r / 2 + 1) r,
          p.coeff j * ((k.factorial : ℚ)⁻¹ * (p ^ k).coeff (r - j)) := by
      rw [Finset.sum_range_succ]
      suffices ∑ j ∈ Icc (r / 2 + 1) r, p.coeff j * ((r.factorial : ℚ)⁻¹ * (p ^ r).coeff (r - j)) = 0 by
        linarith
      apply Finset.sum_eq_zero; intro j hj
      have hpos : r - j < r := by
        have := Finset.mem_Icc.mp hj; omega
      have hdvd : X ∣ p := Polynomial.X_dvd_iff.mpr hp0
      rcases hdvd with ⟨q, hq⟩
      rw [hq, mul_pow, coeff_X_pow_mul']
      simp [not_le.mpr hpos]
    rw [hdrop]
    apply Finset.sum_congr rfl; intro k _
    apply Finset.sum_congr rfl; intro j _; ring
  rw [hlhs]
  linarith

lemma b_eq_tower_coeff (m : ℕ) : ∀ (N k y : ℕ), m ≤ N → m ≤ k →
    b (m + 1) y = (y : ℚ) * (tower N k (y + 1)).coeff m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro N k y hN hk
    rw [b_succ]
    unfold expCoeff
    congr 1
    cases m with
    | zero =>
      simp [expTrunc, tower_coeff_zero]
    | succ r =>
      obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := ⟨k - 1, by omega⟩
      rw [tower]
      let p1 : Polynomial ℚ := ∑ j ∈ range (r + 2), C (b j (y + 1)) * X ^ j
      let p2 : Polynomial ℚ := (((y + 1 : ℕ) : ℚ) • X) * tower N k' (y + 2)
      have hp10 : p1.coeff 0 = 0 := by
        simp only [p1, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
        apply Finset.sum_eq_zero; intro j _; split_ifs with h
        · subst h; simp [b]
        · simp
      rw [expTrunc_coeff_mono_deg (r + 1) N hN (r + 1) le_rfl p1 hp10]
      apply expTrunc_coeff_congr N (r + 1) hN p1 p2
      intro j hj
      cases j with
      | zero =>
        simp [hp10, p2, smul_mul_assoc, coeff_smul, coeff_X_mul]
      | succ t =>
        have hpc1 : p1.coeff (t + 1) = b (t + 1) (y + 1) := by
          rw [show p1 = ∑ j ∈ range (r + 2), C (b j (y + 1)) * X ^ j from rfl,
            finset_sum_coeff]
          rw [Finset.sum_eq_single (t + 1)]
          · simp [coeff_C_mul, coeff_X_pow]
          · intro i _ hne; simp [coeff_C_mul, coeff_X_pow, Ne.symm hne]
          · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
        have hpc2 : p2.coeff (t + 1) = ((y + 1 : ℕ) : ℚ) * (tower N k' (y + 2)).coeff t := by
          rw [show p2 = (((y + 1 : ℕ) : ℚ) • X) * tower N k' (y + 2) from rfl,
            smul_mul_assoc, coeff_smul, coeff_X_mul, smul_eq_mul]
        rw [hpc1, hpc2]
        have hrec := ih t (by omega) N k' (y + 1) (by omega) (by omega)
        simpa [Nat.add_assoc] using hrec

lemma coeff_le_expTrunc_coeff (p : Polynomial ℚ) (hp : ∀ i, 0 ≤ p.coeff i) (r : ℕ) (hr : 1 ≤ r) :
    p.coeff r ≤ (expTrunc r p).coeff r := by
  unfold expTrunc
  rw [finset_sum_coeff]
  have h1 : (((1 : ℕ).factorial : ℚ)⁻¹ • p ^ 1).coeff r = p.coeff r := by simp
  rw [← h1]
  refine Finset.single_le_sum (f := fun j : ℕ => ((j.factorial : ℚ)⁻¹ • p ^ j).coeff r)
    (a := (1 : ℕ)) ?_ (Finset.mem_range.mpr (Nat.lt_succ_of_le hr))
  intro j _
  rw [coeff_smul, smul_eq_mul]
  exact mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg _)) (poly_coeff_nonneg_pow hp j r)

lemma b_le_a_div_fact (n : ℕ) (hn : 1 ≤ n) :
    b n 1 ≤ a n / (n.factorial : ℚ) := by
  have hfact : (n.factorial : ℚ) ≠ 0 := by positivity
  rw [a, mul_div_cancel_left₀ _ hfact]
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  have hpos : ∀ (N k y : ℕ) (i : ℕ), 0 ≤ (tower N k y).coeff i := by
    intro N k
    induction k with
    | zero => intro y i; simp [tower, coeff_one]; split_ifs <;> norm_num
    | succ k ih =>
      intro y i
      rw [tower, expTrunc, finset_sum_coeff]
      apply Finset.sum_nonneg; intro j _
      rw [coeff_smul, smul_eq_mul]
      apply mul_nonneg (by positivity)
      apply poly_coeff_nonneg_pow
      intro t
      rw [smul_mul_assoc, coeff_smul, smul_eq_mul]
      apply mul_nonneg (Nat.cast_nonneg y)
      cases t with
      | zero => simp [coeff_X_mul_zero]
      | succ t => simpa [coeff_X_mul] using ih (y + 1) t
  have h1 := b_eq_tower_coeff r (r + 1) r 1 (by omega) le_rfl
  rw [h1]
  simp only [Nat.cast_one, one_mul]
  rw [tower]
  have hle := coeff_le_expTrunc_coeff (((1 : ℚ) • X) * tower (r + 1) r 2) (by
    intro i; simp only [smul_mul_assoc, coeff_smul, smul_eq_mul, one_mul]
    cases i with
    | zero => simp [coeff_X_mul_zero]
    | succ i => simpa [coeff_X_mul] using hpos (r + 1) r 2 i) (r + 1) (by omega)
  simpa [smul_mul_assoc, coeff_smul, coeff_X_mul] using hle

lemma b_descent_step (m y : ℕ) (hm : 1 ≤ m) :
    (y : ℚ) * b m (y + 1) ≤ b (m + 1) y := by
  rw [b_succ]
  unfold expCoeff
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg y)
  let p : Polynomial ℚ := ∑ j ∈ range (m + 1), C (b j (y + 1)) * X ^ j
  have hp : ∀ i, 0 ≤ p.coeff i := by
    intro i; simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    apply Finset.sum_nonneg; intro j _; split_ifs
    · simpa using b_nonneg j (y + 1)
    · simp
  have hle := coeff_le_expTrunc_coeff p hp m hm
  have hpc : p.coeff m = b m (y + 1) := by
    simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    rw [Finset.sum_eq_single m]
    · simp
    · intro j _ hne; simp [Ne.symm hne]
    · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
  rwa [hpc] at hle

lemma b_split_lower (m y : ℕ) (hm : 2 ≤ m) :
    ∑ s ∈ Icc 1 ((m - 2) / 2), b s y * b (m - s) (y + 1) ≤ b m y := by
  obtain ⟨r, rfl⟩ : ∃ r, m = r + 1 := ⟨m - 1, by omega⟩
  rw [b_succ]
  unfold expCoeff
  let p : Polynomial ℚ := ∑ j ∈ range (r + 1), C (b j (y + 1)) * X ^ j
  have hp : ∀ i, 0 ≤ p.coeff i := by
    intro i; simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    apply Finset.sum_nonneg; intro j _; split_ifs
    · simpa using b_nonneg j (y + 1)
    · simp
  have hp0 : p.coeff 0 = 0 := by
    simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
    apply Finset.sum_eq_zero; intro j _; split_ifs with h
    · subst h; simp [b]
    · simp
  have hlarge := expTrunc_coeff_large_part p hp hp0 r
  have hmul := mul_le_mul_of_nonneg_left hlarge (Nat.cast_nonneg y)
  refine le_trans ?_ hmul
  rw [Finset.mul_sum]
  have : ∑ s ∈ Icc 1 ((r + 1 - 2) / 2), b s y * b (r + 1 - s) (y + 1) =
      ∑ j ∈ Icc (r + 1 - (r - 1) / 2) r, (y : ℚ) * (p.coeff j * (expTrunc r p).coeff (r - j)) := by
    refine Finset.sum_bij (fun s _ => r + 1 - s) ?_ ?_ ?_ ?_
    · intro s hs; simp only [mem_Icc] at hs ⊢; omega
    · intro s1 hs1 s2 hs2 h; simp only [mem_Icc] at hs1 hs2; omega
    · intro j hj; simp only [mem_Icc] at hj
      refine ⟨r + 1 - j, ?_, by omega⟩; simp only [mem_Icc]; omega
    · intro s hs
      have hs' := Finset.mem_Icc.mp hs
      have hj_le : r + 1 - s ≤ r := by omega
      have hpc : p.coeff (r + 1 - s) = b (r + 1 - s) (y + 1) := by
        simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single (r + 1 - s)]
        · simp
        · intro j _ hne; simp [Ne.symm hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hpc, show r - (r + 1 - s) = s - 1 by omega]
      have hbs : b s y = (y : ℚ) * (expTrunc r p).coeff (s - 1) := by
        obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
        simp only [Nat.add_sub_cancel]
        rw [b_succ]
        unfold expCoeff
        congr 1
        rw [expTrunc_coeff_mono_deg t r (by omega) t le_rfl _ (by
          simp only [finset_sum_coeff, coeff_C_mul, coeff_X_pow]
          apply Finset.sum_eq_zero; intro j _; split_ifs with h
          · subst h; simp [b]
          · simp)]
        apply expTrunc_coeff_congr r t (by omega)
        intro j hj
        simp only [p, finset_sum_coeff, coeff_C_mul, coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · have hjr : j ∈ range (r + 1) := Finset.mem_range.mpr (by omega)
          simp [hjr]
        · intro i _ hne; simp [Ne.symm hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      rw [hbs]; ring
  rw [this]
  apply Finset.sum_le_sum_of_subset_of_nonneg
  · intro j hj; simp only [mem_Icc] at hj ⊢; omega
  · intro j _ _
    apply mul_nonneg (Nat.cast_nonneg y)
    apply mul_nonneg (hp j)
    unfold expTrunc; rw [finset_sum_coeff]
    apply Finset.sum_nonneg; intro k _; rw [coeff_smul, smul_eq_mul]
    exact mul_nonneg (by positivity) (poly_coeff_nonneg_pow hp k _)

end A096537Disproof

namespace A096537Analysis

open Finset Filter Real

noncomputable def A : ℕ → ℝ
  | 0 => 0
  | 1 => 1
  | j + 2 =>
    (3 * (j + 2 : ℝ) - 4) * A (j + 1) +
      (1 / 2 : ℝ) * ∑ i ∈ (range (j + 1)).attach, A (i.1 + 1) * A (j + 1 - i.1)
termination_by j => j
decreasing_by
  all_goals
    first
    | omega
    | (have := Finset.mem_range.mp i.2; omega)

lemma A_eq_succ_succ (j : ℕ) :
    A (j + 2) = (3 * (j + 2 : ℝ) - 4) * A (j + 1) +
      (1 / 2 : ℝ) * ∑ i ∈ range (j + 1), A (i + 1) * A (j + 1 - i) := by
  rw [A, Finset.sum_attach (range (j + 1)) (fun i => A (i + 1) * A (j + 1 - i))]

lemma A_nonneg (j : ℕ) : 0 ≤ A j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [A]
    | 1 => simp [A]
    | j + 2 =>
      rw [A_eq_succ_succ]
      apply add_nonneg
      · apply mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j]) (ih (j + 1) (by omega))
      · apply mul_nonneg (by norm_num)
        apply Finset.sum_nonneg; intro i hi
        have hi' := Finset.mem_range.mp hi
        exact mul_nonneg (ih (i + 1) (by omega)) (ih (j + 1 - i) (by omega))

noncomputable def v : ℕ → ℝ
  | 0 => 1
  | n + 1 => 3 * ((n : ℝ) + 1 / 6) * ((n : ℝ) + 5 / 6) / ((n : ℝ) + 1) * v n

lemma v_pos (n : ℕ) : 0 < v n := by
  induction n with
  | zero => simp [v]
  | succ n ih => unfold v; positivity

lemma v_nonneg (n : ℕ) : 0 ≤ v n := (v_pos n).le

lemma v_le_fact (n : ℕ) (hn : 1 ≤ n) :
    v n * (1 + 1 / (n : ℝ)) ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  induction k with
  | zero => norm_num [v]
  | succ k ih =>
    have ih' := ih (by omega)
    simp only [Nat.add_sub_cancel] at ih' ⊢
    have hpos : (0 : ℝ) < (k + 1 : ℝ) := by positivity
    have hpos2 : (0 : ℝ) < (k + 2 : ℝ) := by positivity
    have hrat : (3 * (((k + 1 : ℕ) : ℝ) + 1 / 6) * (((k + 1 : ℕ) : ℝ) + 5 / 6) /
        (((k + 1 : ℕ) : ℝ) + 1)) * (1 + 1 / ((k + 2 : ℕ) : ℝ)) ≤
        3 * ((k + 1 : ℕ) : ℝ) * (1 + 1 / ((k + 1 : ℕ) : ℝ)) := by
      push_cast; field_simp; nlinarith
    calc v (k + 2) * (1 + 1 / ((k + 2 : ℕ) : ℝ))
        = v (k + 1) * ((3 * (((k + 1 : ℕ) : ℝ) + 1 / 6) * (((k + 1 : ℕ) : ℝ) + 5 / 6) /
            (((k + 1 : ℕ) : ℝ) + 1)) * (1 + 1 / ((k + 2 : ℕ) : ℝ))) := by
          rw [v]; ring
      _ ≤ v (k + 1) * (3 * ((k + 1 : ℕ) : ℝ) * (1 + 1 / ((k + 1 : ℕ) : ℝ))) :=
          mul_le_mul_of_nonneg_left hrat (v_nonneg _)
      _ = (3 * ((k + 1 : ℕ) : ℝ)) * (v (k + 1) * (1 + 1 / ((k + 1 : ℕ) : ℝ))) := by ring
      _ ≤ (3 * ((k + 1 : ℕ) : ℝ)) * ((1 / 2 : ℝ) * (3 : ℝ) ^ (k + 1) * (k.factorial : ℝ)) :=
          mul_le_mul_of_nonneg_left ih' (by positivity)
      _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (k + 2) * ((k + 1).factorial : ℝ) := by
          rw [Nat.factorial_succ, Nat.cast_mul]; push_cast; ring

lemma v_le_half_fact (n : ℕ) (hn : 1 ≤ n) :
    v n ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ) := by
  have h := v_le_fact n hn
  have hge : 1 ≤ 1 + 1 / (n : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  calc v n = v n * 1 := (mul_one _).symm
    _ ≤ v n * (1 + 1 / (n : ℝ)) := mul_le_mul_of_nonneg_left hge (v_nonneg n)
    _ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ) := h

lemma v_eq_Gamma (n : ℕ) :
    v n = (3 : ℝ) ^ n * Real.Gamma (n + 1 / 6) * Real.Gamma (n + 5 / 6) /
      (2 * Real.pi * (n.factorial : ℝ)) := by
  have href : Real.Gamma (1 / 6) * Real.Gamma (5 / 6) = 2 * Real.pi := by
    have h := Real.Gamma_mul_Gamma_one_sub (1 / 6 : ℝ)
    rw [show (1 : ℝ) - 1 / 6 = 5 / 6 by norm_num] at h
    rw [h, show Real.pi * (1 / 6 : ℝ) = Real.pi / 6 by ring, Real.sin_pi_div_six]
    ring
  induction n with
  | zero =>
    simp only [v, pow_zero, one_mul, Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one,
      mul_one]
    rw [href, div_self (by positivity)]
  | succ n ih =>
    rw [v, ih]
    have hg1 : Real.Gamma ((n + 1 : ℕ) + 1 / 6) = (n + 1 / 6) * Real.Gamma (n + 1 / 6) := by
      push_cast; rw [show (n : ℝ) + 1 + 1 / 6 = ((n : ℝ) + 1 / 6) + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    have hg2 : Real.Gamma ((n + 1 : ℕ) + 5 / 6) = (n + 5 / 6) * Real.Gamma (n + 5 / 6) := by
      push_cast; rw [show (n : ℝ) + 1 + 5 / 6 = ((n : ℝ) + 5 / 6) + 1 by ring]
      exact Real.Gamma_add_one (by positivity)
    rw [hg1, hg2, Nat.factorial_succ, Nat.cast_mul]
    push_cast
    have hfact : (n.factorial : ℝ) ≠ 0 := by positivity
    have hpi : (2 * Real.pi : ℝ) ≠ 0 := by positivity
    have hn1 : (n : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring

lemma sum_A_mul_v (n : ℕ) (hn : 1 ≤ n) :
    ∑ i ∈ range n, A (i + 2) * v (n - 1 - i) = 6 * (n : ℝ) * v n := by
  let D : PowerSeries ℝ := PowerSeries.mk fun k => if 2 ≤ k then A k else 0
  let V : PowerSeries ℝ := PowerSeries.mk v
  have hcoeff_X_mul_d : ∀ (F : PowerSeries ℝ) (k : ℕ),
      (PowerSeries.X * PowerSeries.derivative ℝ F).coeff k = (k : ℝ) * F.coeff k := by
    intro F k
    cases k with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ k =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  have hcoeff_X2_mul_d : ∀ (F : PowerSeries ℝ) (k : ℕ),
      (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ F).coeff k =
        if 2 ≤ k then ((k - 1 : ℕ) : ℝ) * F.coeff (k - 1) else 0 := by
    intro F k
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · rw [PowerSeries.coeff_derivative, show k - 2 + 1 = k - 1 by omega]
      have : ((k - 2 : ℕ) : ℝ) + 1 = ((k - 1 : ℕ) : ℝ) := by
        rw [show k - 1 = k - 2 + 1 by omega]; push_cast; ring
      rw [this]; ring
    · rfl
  have hcoeff_X2_mul_d2 : ∀ (F : PowerSeries ℝ) (k : ℕ),
      (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ F)).coeff k =
        ((k : ℝ) * ((k : ℝ) - 1)) * F.coeff k := by
    intro F k
    rw [hcoeff_X2_mul_d]
    split_ifs with h
    · rw [PowerSeries.coeff_derivative, show k - 1 + 1 = k by omega]
      have : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by
        rw [show k = k - 1 + 1 by omega]; push_cast; ring
      have : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by linarith
      rw [this]; ring
    · rcases k with _ | _ | k
      · simp
      · simp
      · omega
  have hV_deriv : PowerSeries.derivative ℝ V =
      PowerSeries.C (3 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
      PowerSeries.C (6 : ℝ) * (PowerSeries.X * PowerSeries.derivative ℝ V) +
      PowerSeries.C (5 / 12 : ℝ) * V := by
    ext k
    simp only [map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_derivative,
      hcoeff_X2_mul_d2, hcoeff_X_mul_d, V, PowerSeries.coeff_mk, v]
    have hk : (k : ℝ) + 1 ≠ 0 := by positivity
    field_simp
    ring
  have hD_eq : D = PowerSeries.C (3 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ D) +
      PowerSeries.C (1 / 2 : ℝ) * (D * D) + PowerSeries.C (5 / 2 : ℝ) * PowerSeries.X ^ 2 := by
    ext k
    rw [map_add, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      hcoeff_X2_mul_d, PowerSeries.coeff_X_pow]
    rcases k with _ | _ | _ | k
    · simp [D, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    · simp [D, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range_succ]
    · simp only [D, PowerSeries.coeff_mk, show 2 ≤ 2 by omega, ↓reduceIte, mul_one,
        show ¬ (2 ≤ 1) by omega, mul_zero, zero_add]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      simp only [PowerSeries.coeff_mk, Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty]
      norm_num [A_eq_succ_succ 0, A]
    · have h2 : 2 ≤ k + 3 := by omega
      have hne : k + 3 ≠ 2 := by omega
      simp only [D, PowerSeries.coeff_mk, h2, hne, ↓reduceIte, mul_zero, add_zero,
        show k + 3 - 1 = k + 2 by omega, show 2 ≤ k + 2 by omega]
      rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have hlhs := A_eq_succ_succ (k + 1)
      rw [show k + 1 + 2 = k + 3 by omega, show k + 1 + 1 = k + 2 by omega] at hlhs
      rw [hlhs]
      have hsumD : ∑ i ∈ range (k + 4),
          (PowerSeries.mk fun m => if 2 ≤ m then A m else 0).coeff i *
          (PowerSeries.mk fun m => if 2 ≤ m then A m else 0).coeff (k + 3 - i) =
          ∑ i ∈ range k, A (i + 2) * A (k + 1 - i) := by
        simp_rw [PowerSeries.coeff_mk]
        rw [Finset.sum_range_succ', Finset.sum_range_succ']
        simp only [show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte, zero_mul, add_zero]
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        simp only [show ¬ (2 ≤ k + 3 - (k + 2)) by omega,
          show ¬ (2 ≤ k + 3 - (k + 3)) by omega, ↓reduceIte, mul_zero, add_zero]
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_range.mp hi
        have h1 : 2 ≤ i + 1 + 1 := by omega
        have h2 : 2 ≤ k + 3 - (i + 1 + 1) := by omega
        simp only [h1, h2, ↓reduceIte]
        rw [show i + 1 + 1 = i + 2 by omega, show k + 3 - (i + 2) = k + 1 - i by omega]
      have hsumA : ∑ i ∈ range (k + 2), A (i + 1) * A (k + 2 - i) =
          2 * A (k + 2) + ∑ i ∈ range k, A (i + 2) * A (k + 1 - i) := by
        rw [Finset.sum_range_succ', Finset.sum_range_succ]
        simp [show k + 2 - 0 = k + 2 by omega, show k + 2 - (k + 1) = 1 by omega,
          show ∀ i, i + 1 + 1 = i + 2 by omega,
          show ∀ i, k + 2 - (i + 1) = k + 1 - i by omega, A]
        ring
      rw [hsumD, hsumA]
      push_cast
      ring
  let W : PowerSeries ℝ := D * V - PowerSeries.C (6 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ V)
  have hW_eq : W = PowerSeries.C (3 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ W) +
      PowerSeries.C (1 / 2 : ℝ) * (D * W) := by
    have hC3 : (PowerSeries.C (3 : ℝ) : PowerSeries ℝ) = 3 := by exact map_ofNat _ 3
    have hC6 : (PowerSeries.C (6 : ℝ) : PowerSeries ℝ) = 6 := by exact map_ofNat _ 6
    have hC2 : (PowerSeries.C (2 : ℝ) : PowerSeries ℝ) = 2 := by exact map_ofNat _ 2
    have hdX2 : PowerSeries.derivative ℝ (PowerSeries.X ^ 2 : PowerSeries ℝ) =
        PowerSeries.C (2 : ℝ) * PowerSeries.X := by
      rw [show (PowerSeries.X ^ 2 : PowerSeries ℝ) = PowerSeries.X * PowerSeries.X by ring,
        Derivation.leibniz, PowerSeries.derivative_X, hC2]
      ring
    have hdW : PowerSeries.derivative ℝ W =
        PowerSeries.derivative ℝ D * V + D * PowerSeries.derivative ℝ V -
        PowerSeries.C (6 : ℝ) * (PowerSeries.C (2 : ℝ) * (PowerSeries.X * PowerSeries.derivative ℝ V) +
          PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) := by
      dsimp only [W]
      rw [map_sub, Derivation.leibniz, Derivation.leibniz, Derivation.leibniz]
      simp [hdX2]
      ring
    have hC6_512 : PowerSeries.C (6 : ℝ) * PowerSeries.C (5 / 12 : ℝ) = PowerSeries.C (5 / 2 : ℝ) := by
      rw [← map_mul]; norm_num
    have hC3_6 : PowerSeries.C (3 : ℝ) * PowerSeries.C (6 : ℝ) = PowerSeries.C (18 : ℝ) := by
      rw [← map_mul]; norm_num
    have hC6_6 : PowerSeries.C (6 : ℝ) * PowerSeries.C (6 : ℝ) = PowerSeries.C (36 : ℝ) := by
      rw [← map_mul]; norm_num
    have hC6_3 : PowerSeries.C (6 : ℝ) * PowerSeries.C (3 : ℝ) = PowerSeries.C (18 : ℝ) := by
      rw [← map_mul]; norm_num
    have hC18_2 : PowerSeries.C (18 : ℝ) * PowerSeries.C (2 : ℝ) = PowerSeries.C (36 : ℝ) := by
      rw [← map_mul]; norm_num
    have hC3_12 : PowerSeries.C (3 : ℝ) - PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (6 : ℝ) = 0 := by
      rw [← map_mul, ← map_sub]; norm_num
    have h6 : PowerSeries.C (6 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ V) =
        PowerSeries.C (18 : ℝ) * (PowerSeries.X ^ 4 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
        PowerSeries.C (36 : ℝ) * (PowerSeries.X ^ 3 * PowerSeries.derivative ℝ V) +
        PowerSeries.C (5 / 2 : ℝ) * (PowerSeries.X ^ 2 * V) := by
      conv_lhs => rw [hV_deriv]
      linear_combination
        (PowerSeries.X ^ 4 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) * hC6_3 +
        (PowerSeries.X ^ 3 * PowerSeries.derivative ℝ V) * hC6_6 +
        (PowerSeries.X ^ 2 * V) * hC6_512
    have hD_sub : PowerSeries.C (3 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ D) +
        PowerSeries.C (1 / 2 : ℝ) * (D * D) = D - PowerSeries.C (5 / 2 : ℝ) * PowerSeries.X ^ 2 := by
      linear_combination -hD_eq
    dsimp only [W] at hdW ⊢
    rw [hdW]
    calc D * V - PowerSeries.C (6 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ V)
        = (D - PowerSeries.C (5 / 2 : ℝ) * PowerSeries.X ^ 2) * V -
          (PowerSeries.C (18 : ℝ) * (PowerSeries.X ^ 4 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
            PowerSeries.C (36 : ℝ) * (PowerSeries.X ^ 3 * PowerSeries.derivative ℝ V)) := by
            linear_combination -h6
      _ = (PowerSeries.C (3 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ D) +
            PowerSeries.C (1 / 2 : ℝ) * (D * D)) * V -
          (PowerSeries.C (3 : ℝ) * PowerSeries.C (6 : ℝ) *
              (PowerSeries.X ^ 4 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)) +
            PowerSeries.C (3 : ℝ) * PowerSeries.C (6 : ℝ) * PowerSeries.C (2 : ℝ) *
              (PowerSeries.X ^ 3 * PowerSeries.derivative ℝ V)) +
          (PowerSeries.C (3 : ℝ) - PowerSeries.C (1 / 2 : ℝ) * PowerSeries.C (6 : ℝ)) *
            (PowerSeries.X ^ 2 * D * PowerSeries.derivative ℝ V) := by
            rw [← hD_sub, hC3_6, hC18_2, hC3_12]; ring
      _ = PowerSeries.C (3 : ℝ) * (PowerSeries.X ^ 2 *
            (PowerSeries.derivative ℝ D * V + D * PowerSeries.derivative ℝ V -
              PowerSeries.C (6 : ℝ) * (PowerSeries.C (2 : ℝ) * (PowerSeries.X * PowerSeries.derivative ℝ V) +
                PowerSeries.X ^ 2 * PowerSeries.derivative ℝ (PowerSeries.derivative ℝ V)))) +
          PowerSeries.C (1 / 2 : ℝ) *
            (D * (D * V - PowerSeries.C (6 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ V))) := by
            ring
  have hW_zero : ∀ k : ℕ, W.coeff k = 0 := by
    intro k
    induction k using Nat.strong_induction_on with
    | h k ih =>
      rw [hW_eq, map_add, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
        hcoeff_X2_mul_d, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have ht1 : (if 2 ≤ k then ((k - 1 : ℕ) : ℝ) * W.coeff (k - 1) else 0) = 0 := by
        split_ifs with h
        · rw [ih (k - 1) (by omega), mul_zero]
        · rfl
      have ht2 : ∑ i ∈ range (k + 1), D.coeff i * W.coeff (k - i) = 0 := by
        apply Finset.sum_eq_zero; intro i hi
        by_cases hi2 : 2 ≤ i
        · rw [ih (k - i) (by have := Finset.mem_range.mp hi; omega), mul_zero]
        · simp [D, hi2]
      rw [ht1, ht2]; ring
  have hcoeff := hW_zero (n + 1)
  rw [show W.coeff (n + 1) = (D * V).coeff (n + 1) -
      (PowerSeries.C (6 : ℝ) * (PowerSeries.X ^ 2 * PowerSeries.derivative ℝ V)).coeff (n + 1) from
    map_sub _ _ _] at hcoeff
  rw [sub_eq_zero, PowerSeries.coeff_C_mul, hcoeff_X2_mul_d] at hcoeff
  simp only [show 2 ≤ n + 1 by omega, ↓reduceIte, show n + 1 - 1 = n by omega] at hcoeff
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk] at hcoeff
  have hsum_eq : ∑ i ∈ range (n + 2), D.coeff i * V.coeff (n + 1 - i) =
      ∑ i ∈ range n, A (i + 2) * v (n - 1 - i) := by
    rw [Finset.sum_range_succ', Finset.sum_range_succ']
    simp [D, V, show ∀ i, i + 1 + 1 = i + 2 by omega,
      show ∀ i, n + 1 - (i + 2) = n - 1 - i by omega]
  rw [hsum_eq] at hcoeff
  rw [hcoeff]
  simp only [V, PowerSeries.coeff_mk]
  ring

lemma A_le_six_v (n : ℕ) (hn : 1 ≤ n) :
    A (n + 1) ≤ 6 * (n : ℝ) * v n := by
  have h := sum_A_mul_v n hn
  rw [← h]
  calc A (n + 1) = A ((n - 1) + 2) * v (n - 1 - (n - 1)) := by
        simp [show n - 1 + 2 = n + 1 by omega, v]
    _ ≤ ∑ i ∈ range n, A (i + 2) * v (n - 1 - i) :=
        Finset.single_le_sum (f := fun i => A (i + 2) * v (n - 1 - i))
          (fun i _ => mul_nonneg (A_nonneg _) (v_nonneg _))
          (Finset.mem_range.mpr (by omega))

lemma A_ge_six_v_sub (n : ℕ) (hn : 1 ≤ n) :
    6 * (n : ℝ) * v n -
      ∑ i ∈ range (n - 1), 6 * ((i + 1 : ℕ) : ℝ) * v (i + 1) * v (n - 1 - i) ≤
    A (n + 1) := by
  have h := sum_A_mul_v n hn
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [Finset.sum_range_succ, show k + 1 - 1 - k = 0 by omega] at h
  have hv0 : v 0 = 1 := rfl
  rw [hv0, mul_one] at h
  simp only [Nat.add_sub_cancel] at h ⊢
  have hsub : ∑ i ∈ range k, A (i + 2) * v (k - i) ≤
      ∑ i ∈ range k, 6 * ((i + 1 : ℕ) : ℝ) * v (i + 1) * v (k - i) := by
    apply Finset.sum_le_sum; intro i _
    exact mul_le_mul_of_nonneg_right (A_le_six_v (i + 1) (by omega)) (v_nonneg _)
  have hidx : A (k + 2) = A (k + 1 + 1) := rfl
  linarith

end A096537Analysis

namespace A096537ARatio

open Finset Filter Real

lemma wendel_lower {x a : ℝ} (hx : 0 < x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    x * (x + a) ^ (a - 1) * Real.Gamma x ≤ Real.Gamma (x + a) := by
  have hconv := Real.convexOn_log_Gamma
  have h1 : x + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have h2 : x + a ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have h3 : x + a + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hcomb : a * (x + a) + (1 - a) * (x + a + 1) = x + 1 := by ring
  have hle := hconv.2 h2 h3 ha0 (by linarith) (by ring : a + (1 - a) = 1)
  simp only [smul_eq_mul, hcomb, Function.comp_apply] at hle
  have hg1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  have hg2 : Real.Gamma (x + a + 1) = (x + a) * Real.Gamma (x + a) :=
    Real.Gamma_add_one (by linarith)
  rw [hg1, hg2, Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne',
    Real.log_mul (by linarith) (Real.Gamma_pos_of_pos h2).ne'] at hle
  have hlog : Real.log x + Real.log (Real.Gamma x) + (a - 1) * Real.log (x + a) ≤
      Real.log (Real.Gamma (x + a)) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Real.Gamma_pos_of_pos h2), Real.exp_add, Real.exp_add,
    Real.exp_log hx, Real.exp_log (Real.Gamma_pos_of_pos hx),
    show (a - 1) * Real.log (x + a) = Real.log (x + a) * (a - 1) by ring,
    ← Real.rpow_def_of_pos h2] at hexp
  linarith

lemma Gamma_pair_lower (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) * ((n - 1).factorial : ℝ) * (n.factorial : ℝ) ≤
      Real.Gamma ((n : ℝ) + 1 / 6) * Real.Gamma ((n : ℝ) + 5 / 6) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := by positivity
  have h1 := wendel_lower hn_pos (by norm_num : (0 : ℝ) ≤ 1 / 6) (by norm_num : (1 / 6 : ℝ) ≤ 1)
  have h2 := wendel_lower hn_pos (by norm_num : (0 : ℝ) ≤ 5 / 6) (by norm_num : (5 / 6 : ℝ) ≤ 1)
  have hmul : ((n : ℝ) * ((n : ℝ) + 1 / 6) ^ (-(5 / 6 : ℝ)) * Real.Gamma n) *
      ((n : ℝ) * ((n : ℝ) + 5 / 6) ^ (-(1 / 6 : ℝ)) * Real.Gamma n) ≤
      Real.Gamma ((n : ℝ) + 1 / 6) * Real.Gamma ((n : ℝ) + 5 / 6) := by
    have hnn1 : 0 ≤ (n : ℝ) * ((n : ℝ) + 1 / 6) ^ (-(5 / 6 : ℝ)) * Real.Gamma n := by
      have := Real.Gamma_pos_of_pos hn_pos; positivity
    have hnn2 : 0 ≤ Real.Gamma ((n : ℝ) + 1 / 6) := (Real.Gamma_pos_of_pos (by linarith)).le
    have hnn3 : 0 ≤ (n : ℝ) * ((n : ℝ) + 5 / 6) ^ (-(1 / 6 : ℝ)) * Real.Gamma n := by
      have := Real.Gamma_pos_of_pos hn_pos; positivity
    have h1' : (n : ℝ) * ((n : ℝ) + 1 / 6) ^ (-(5 / 6 : ℝ)) * Real.Gamma n ≤
        Real.Gamma ((n : ℝ) + 1 / 6) := by norm_num at h1 ⊢; exact h1
    have h2' : (n : ℝ) * ((n : ℝ) + 5 / 6) ^ (-(1 / 6 : ℝ)) * Real.Gamma n ≤
        Real.Gamma ((n : ℝ) + 5 / 6) := by norm_num at h2 ⊢; exact h2
    exact mul_le_mul h1' h2' hnn3 hnn2
  refine le_trans ?_ hmul
  have hg : Real.Gamma (n : ℝ) = ((n - 1).factorial : ℝ) := by
    have := Real.Gamma_nat_eq_factorial (n - 1)
    rwa [show ((n - 1 : ℕ) : ℝ) + 1 = (n : ℝ) by
      exact_mod_cast (by omega : n - 1 + 1 = n)] at this
  have hfact : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    have : n.factorial = n * (n - 1).factorial := by
      cases n with
      | zero => omega
      | succ k => simp [Nat.factorial_succ]
    exact_mod_cast this
  have hpow1 : ((n : ℝ) + 1) ^ (-(5 / 6 : ℝ)) ≤ ((n : ℝ) + 1 / 6) ^ (-(5 / 6 : ℝ)) := by
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hpow2 : ((n : ℝ) + 1) ^ (-(1 / 6 : ℝ)) ≤ ((n : ℝ) + 5 / 6) ^ (-(1 / 6 : ℝ)) := by
    exact Real.rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by norm_num)
  have hcomb : ((n : ℝ) + 1) ^ (-(5 / 6 : ℝ)) * ((n : ℝ) + 1) ^ (-(1 / 6 : ℝ)) =
      ((n : ℝ) + 1)⁻¹ := by
    rw [← Real.rpow_add (by positivity : (0 : ℝ) < (n : ℝ) + 1),
      show -(5 / 6 : ℝ) + -(1 / 6 : ℝ) = -1 by norm_num, Real.rpow_neg_one]
  rw [hg, hfact]
  have hf_nn : (0 : ℝ) ≤ ((n - 1).factorial : ℝ) := by positivity
  calc ((n : ℝ) / ((n : ℝ) + 1)) * ((n - 1).factorial : ℝ) * ((n : ℝ) * ((n - 1).factorial : ℝ))
      = ((n : ℝ) * ((n : ℝ) + 1)⁻¹ * ((n - 1).factorial : ℝ)) *
          ((n : ℝ) * ((n - 1).factorial : ℝ)) := by ring
    _ = ((n : ℝ) * ((n : ℝ) + 1) ^ (-(5 / 6 : ℝ)) * ((n - 1).factorial : ℝ)) *
          ((n : ℝ) * ((n : ℝ) + 1) ^ (-(1 / 6 : ℝ)) * ((n - 1).factorial : ℝ)) := by
        rw [← hcomb]; ring
    _ ≤ ((n : ℝ) * ((n : ℝ) + 1 / 6) ^ (-(5 / 6 : ℝ)) * ((n - 1).factorial : ℝ)) *
          ((n : ℝ) * ((n : ℝ) + 5 / 6) ^ (-(1 / 6 : ℝ)) * ((n - 1).factorial : ℝ)) := by
        apply mul_le_mul
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow1 hn_pos.le) hf_nn
        · exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow2 hn_pos.le) hf_nn
        · positivity
        · positivity

lemma sum_inv_choose_le_two {n : ℕ} (hn : 4 ≤ n) :
    ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / (Nat.choose (n - 1) m : ℝ) ≤ 2 := by
  have hunion : Icc 1 (n - 1) = insert (n - 1) (Icc 1 (n - 2)) := by
    ext m; simp only [mem_Icc, mem_insert]; omega
  have hnot : n - 1 ∉ Icc 1 (n - 2) := by simp only [mem_Icc]; omega
  rw [hunion, Finset.sum_insert hnot, Nat.choose_self, Nat.cast_one, div_one]
  suffices ∑ m ∈ Icc 1 (n - 2), (1 : ℝ) / (Nat.choose (n - 1) m : ℝ) ≤ 1 by linarith
  have hterm : ∀ m ∈ Icc 1 (n - 2),
      (1 : ℝ) / (Nat.choose (n - 1) m : ℝ) ≤ (1 : ℝ) / ((n - 1 : ℕ) : ℝ) := by
    intro m hm
    have hm' := Finset.mem_Icc.mp hm
    apply div_le_div_of_nonneg_left (by norm_num) (Nat.cast_pos.mpr (by omega : 0 < n - 1))
    have hch : n - 1 ≤ Nat.choose (n - 1) m := by
      have h1 := Nat.choose_le_choose m (show n - 1 ≤ n - 1 from le_rfl)
      set k := n - 1
      have hlo : 1 ≤ m := hm'.1
      have hhi : m ≤ k - 1 := by omega
      have : ∀ (k m : ℕ), 1 ≤ m → m < k → k ≤ Nat.choose k m := by
        intro k
        induction k with
        | zero => intro _ _ h; omega
        | succ k ih =>
          intro m h1 h2
          rcases m with _ | m
          · omega
          · by_cases hmk : m = 0
            · subst hmk; simp
            · by_cases hmeq : m + 1 = k
              · rw [hmeq, show Nat.choose (k + 1) k = k + 1 by
                  rw [← Nat.choose_symm (by omega : k ≤ k + 1)]; simp]
              · have hpas := Nat.choose_succ_succ k m
                have ha := ih m (by omega) (by omega)
                have hb := ih (m + 1) (by omega) (by omega)
                simp only [Nat.succ_eq_add_one] at hpas
                omega
      exact this k m hlo (by omega)
    exact_mod_cast hch
  calc ∑ m ∈ Icc 1 (n - 2), (1 : ℝ) / (Nat.choose (n - 1) m : ℝ)
      ≤ ∑ _m ∈ Icc 1 (n - 2), (1 : ℝ) / ((n - 1 : ℕ) : ℝ) := Finset.sum_le_sum hterm
    _ = ((n - 2 : ℕ) : ℝ) * ((1 : ℝ) / ((n - 1 : ℕ) : ℝ)) := by
        simp [Nat.card_Icc, show n - 2 + 1 - 1 = n - 2 by omega]
    _ ≤ 1 := by
        rw [mul_one_div, div_le_one (Nat.cast_pos.mpr (by omega : 0 < n - 1))]
        exact_mod_cast (by omega : n - 2 ≤ n - 1)

end A096537ARatio

namespace A096537LagrangeFull

open Finset Filter Real PowerSeries

def CoeffNonneg (F : PowerSeries ℝ) : Prop := ∀ n, 0 ≤ F.coeff n

def CoeffLE (F G : PowerSeries ℝ) : Prop := ∀ n, F.coeff n ≤ G.coeff n

lemma CoeffLE.refl (F : PowerSeries ℝ) : CoeffLE F F := fun _ => le_rfl

lemma CoeffLE.trans {F G H : PowerSeries ℝ} (h1 : CoeffLE F G) (h2 : CoeffLE G H) :
    CoeffLE F H := fun n => (h1 n).trans (h2 n)

lemma CoeffLE.add {F₁ G₁ F₂ G₂ : PowerSeries ℝ} (h1 : CoeffLE F₁ G₁) (h2 : CoeffLE F₂ G₂) :
    CoeffLE (F₁ + F₂) (G₁ + G₂) := fun n => by
  simp only [map_add]; exact add_le_add (h1 n) (h2 n)

lemma CoeffNonneg.zero : CoeffNonneg (0 : PowerSeries ℝ) := fun _ => by simp

lemma CoeffNonneg.add {F G : PowerSeries ℝ} (hF : CoeffNonneg F) (hG : CoeffNonneg G) :
    CoeffNonneg (F + G) := fun n => by
  simp only [map_add]; exact add_nonneg (hF n) (hG n)

lemma CoeffNonneg.sum {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℝ)
    (hf : ∀ i ∈ s, CoeffNonneg (f i)) : CoeffNonneg (∑ i ∈ s, f i) := fun n => by
  rw [map_sum]; exact Finset.sum_nonneg fun i hi => hf i hi n

lemma CoeffNonneg.mul {F G : PowerSeries ℝ} (hF : CoeffNonneg F) (hG : CoeffNonneg G) :
    CoeffNonneg (F * G) := fun n => by
  rw [PowerSeries.coeff_mul]
  exact Finset.sum_nonneg fun x _ => mul_nonneg (hF x.1) (hG x.2)

lemma CoeffNonneg.pow {F : PowerSeries ℝ} (hF : CoeffNonneg F) (k : ℕ) :
    CoeffNonneg (F ^ k) := by
  induction k with
  | zero => intro n; simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ k ih => rw [pow_succ]; exact ih.mul hF

lemma CoeffNonneg.C {c : ℝ} (hc : 0 ≤ c) : CoeffNonneg (PowerSeries.C c) := fun n => by
  rw [PowerSeries.coeff_C]; split_ifs <;> linarith

lemma CoeffNonneg.X : CoeffNonneg (PowerSeries.X : PowerSeries ℝ) := fun n => by
  rw [PowerSeries.coeff_X]; split_ifs <;> norm_num

lemma CoeffNonneg.derivative {F : PowerSeries ℝ} (hF : CoeffNonneg F) :
    CoeffNonneg (PowerSeries.derivative ℝ F) := fun n => by
  rw [PowerSeries.coeff_derivative]; exact mul_nonneg (hF (n + 1)) (by positivity)

lemma CoeffNonneg.iter_derivative {F : PowerSeries ℝ} (hF : CoeffNonneg F) (k : ℕ) :
    CoeffNonneg ((PowerSeries.derivative ℝ)^[k] F) := by
  induction k with
  | zero => exact hF
  | succ k ih => rw [Function.iterate_succ_apply']; exact ih.derivative

lemma CoeffNonneg.of_le {F G : PowerSeries ℝ} (hF : CoeffNonneg F) (h : CoeffLE F G) :
    CoeffNonneg G := fun n => (hF n).trans (h n)

lemma CoeffLE.le_add_right {F G : PowerSeries ℝ} (hG : CoeffNonneg G) :
    CoeffLE F (F + G) := fun n => by simp [hG n]

lemma CoeffLE.le_add_left {F G : PowerSeries ℝ} (hF : CoeffNonneg F) :
    CoeffLE G (F + G) := fun n => by simp [hF n]

lemma CoeffLE.derivative {F G : PowerSeries ℝ} (h : CoeffLE F G) :
    CoeffLE (PowerSeries.derivative ℝ F) (PowerSeries.derivative ℝ G) := fun n => by
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative]
  exact mul_le_mul_of_nonneg_right (h (n + 1)) (by positivity)

lemma CoeffLE.mul_left {F G H : PowerSeries ℝ} (hF : CoeffNonneg F) (h : CoeffLE G H) :
    CoeffLE (F * G) (F * H) := fun n => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (h x.2) (hF x.1)

lemma CoeffLE.mul_right {F G H : PowerSeries ℝ} (hH : CoeffNonneg H) (h : CoeffLE F G) :
    CoeffLE (F * H) (G * H) := fun n => by
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (h x.1) (hH x.2)

lemma CoeffLE.mul {F₁ G₁ F₂ G₂ : PowerSeries ℝ}
    (hF₁ : CoeffNonneg F₁) (hF₂ : CoeffNonneg F₂)
    (h1 : CoeffLE F₁ G₁) (h2 : CoeffLE F₂ G₂) :
    CoeffLE (F₁ * F₂) (G₁ * G₂) :=
  (h2.mul_left hF₁).trans (h1.mul_right (hF₂.of_le h2))

lemma CoeffLE.sum {ι : Type*} (s : Finset ι) (f g : ι → PowerSeries ℝ)
    (h : ∀ i ∈ s, CoeffLE (f i) (g i)) :
    CoeffLE (∑ i ∈ s, f i) (∑ i ∈ s, g i) := fun n => by
  rw [map_sum, map_sum]; exact Finset.sum_le_sum fun i hi => h i hi n

lemma CoeffNonneg.subst {F G : PowerSeries ℝ} (hF : CoeffNonneg F) (hG : CoeffNonneg G)
    (hG0 : PowerSeries.constantCoeff G = 0) :
    CoeffNonneg (F.subst G) := by
  intro n
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  rw [PowerSeries.coeff_subst' hsub]
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · apply Finset.sum_nonneg; intro d _
    rw [smul_eq_mul]; exact mul_nonneg (hF d) (hG.pow d n)
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
    simp only [mem_coe, mem_range]
    by_contra hge
    push_neg at hge
    obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hG0
    have hz : (G ^ d).coeff n = 0 := by
      rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
      simp [not_le.mpr (by omega : n < d)]
    exact hd.2 hz

lemma CoeffLE.subst_left {F₁ F₂ G : PowerSeries ℝ} (h : CoeffLE F₁ F₂)
    (hG : CoeffNonneg G) (hG0 : PowerSeries.constantCoeff G = 0) :
    CoeffLE (F₁.subst G) (F₂.subst G) := by
  intro n
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  rw [PowerSeries.coeff_subst' hsub, PowerSeries.coeff_subst' hsub]
  have hfin : ∀ F : PowerSeries ℝ,
      (∑ᶠ d : ℕ, F.coeff d • (G ^ d).coeff n) = ∑ d ∈ range (n + 1), F.coeff d * (G ^ d).coeff n := by
    intro F
    rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
    · apply Finset.sum_congr rfl; intro d _; simp [smul_eq_mul]
    · intro d hd
      simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
      simp only [mem_coe, mem_range]
      by_contra hge
      push_neg at hge
      obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hG0
      have hz : (G ^ d).coeff n = 0 := by
        rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
        simp [not_le.mpr (by omega : n < d)]
      exact hd.2 hz
  rw [hfin F₁, hfin F₂]
  exact Finset.sum_le_sum fun d _ => mul_le_mul_of_nonneg_right (h d) (hG.pow d n)

noncomputable def expPS (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => a ^ n / (n.factorial : ℝ)

lemma coeff_expPS (a : ℝ) (n : ℕ) : (expPS a).coeff n = a ^ n / (n.factorial : ℝ) := by
  simp [expPS]

lemma expPS_zero : expPS 0 = 1 := by
  ext n; rw [coeff_expPS, PowerSeries.coeff_one]
  cases n with
  | zero => simp
  | succ n => simp [zero_pow (Nat.succ_ne_zero n)]

lemma expPS_add (a b : ℝ) : expPS (a + b) = expPS a * expPS b := by
  ext n
  rw [coeff_expPS, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_expPS]
  rw [add_pow, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  have hch : (n.choose i : ℝ) * (i.factorial : ℝ) * ((n - i).factorial : ℝ) = (n.factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi'
  have hfn : (n.factorial : ℝ) ≠ 0 := by positivity
  have hfi : (i.factorial : ℝ) ≠ 0 := by positivity
  have hfni : ((n - i).factorial : ℝ) ≠ 0 := by positivity
  field_simp; rw [← hch]; ring

lemma expPS_mul_pow (a : ℝ) (n : ℕ) : (expPS a) ^ n = expPS ((n : ℝ) * a) := by
  induction n with
  | zero => simp [expPS_zero]
  | succ n ih =>
    rw [pow_succ, ih, ← expPS_add]; congr 1; push_cast; ring

lemma derivative_expPS (a : ℝ) :
    PowerSeries.derivative ℝ (expPS a) = PowerSeries.C a * expPS a := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul, coeff_expPS, coeff_expPS,
    pow_succ, Nat.factorial_succ, Nat.cast_mul]
  have h1 : (n.factorial : ℝ) ≠ 0 := by positivity
  have h2 : ((n + 1 : ℕ) : ℝ) ≠ 0 := by positivity
  field_simp; push_cast; ring

lemma expPS_nonneg {a : ℝ} (ha : 0 ≤ a) : CoeffNonneg (expPS a) := fun n => by
  rw [coeff_expPS]; exact div_nonneg (pow_nonneg ha n) (by positivity)

noncomputable def invOneSubSucc (c : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (Nat.choose (c + n) n : ℝ)

lemma coeff_invOneSubSucc (c n : ℕ) :
    (invOneSubSucc c).coeff n = (Nat.choose (c + n) n : ℝ) := by
  simp [invOneSubSucc]

lemma invOneSubSucc_nonneg (c : ℕ) : CoeffNonneg (invOneSubSucc c) := fun n => by
  rw [coeff_invOneSubSucc]; positivity

lemma one_sub_X_mul_invOneSubSucc_zero :
    (1 - PowerSeries.X) * invOneSubSucc 0 = 1 := by
  ext n
  rw [sub_mul, one_mul, map_sub, PowerSeries.coeff_one]
  cases n with
  | zero => simp [coeff_invOneSubSucc, PowerSeries.coeff_zero_X_mul]
  | succ n => simp [coeff_invOneSubSucc, PowerSeries.coeff_succ_X_mul]

lemma one_sub_X_mul_invOneSubSucc_succ (c : ℕ) :
    (1 - PowerSeries.X) * invOneSubSucc (c + 1) = invOneSubSucc c := by
  ext n
  rw [sub_mul, one_mul, map_sub]
  cases n with
  | zero => simp [coeff_invOneSubSucc, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul, coeff_invOneSubSucc, coeff_invOneSubSucc, coeff_invOneSubSucc]
    have hpas : Nat.choose (c + 1 + (n + 1)) (n + 1) =
        Nat.choose (c + 1 + n) n + Nat.choose (c + 1 + n) (n + 1) := by
      rw [show c + 1 + (n + 1) = (c + 1 + n) + 1 by omega]
      exact Nat.choose_succ_succ (c + 1 + n) n
    have hpas' : (Nat.choose (c + 1 + (n + 1)) (n + 1) : ℝ) =
        (Nat.choose (c + 1 + n) n : ℝ) + (Nat.choose (c + 1 + n) (n + 1) : ℝ) := by
      exact_mod_cast hpas
    rw [hpas', show c + 1 + n = c + (n + 1) by omega]; ring

lemma derivative_invOneSubSucc (c : ℕ) :
    PowerSeries.derivative ℝ (invOneSubSucc c) =
      PowerSeries.C ((c + 1 : ℕ) : ℝ) * invOneSubSucc (c + 1) := by
  ext n
  rw [PowerSeries.coeff_derivative, PowerSeries.coeff_C_mul,
    coeff_invOneSubSucc, coeff_invOneSubSucc]
  have hid : Nat.choose (c + (n + 1)) (n + 1) * (n + 1) =
      (c + 1) * Nat.choose (c + 1 + n) n := by
    have h3 : Nat.choose (c + 1 + n) (n + 1) * (n + 1) = Nat.choose (c + 1 + n) n * (c + 1) := by
      simpa [show c + 1 + n - n = c + 1 by omega] using Nat.choose_succ_right_eq (c + 1 + n) n
    rw [show c + (n + 1) = c + 1 + n by omega, h3, Nat.mul_comm]
  have hid' : (Nat.choose (c + (n + 1)) (n + 1) : ℝ) * ((n + 1 : ℕ) : ℝ) =
      ((c + 1 : ℕ) : ℝ) * (Nat.choose (c + 1 + n) n : ℝ) := by
    exact_mod_cast hid
  push_cast at hid' ⊢; linarith

lemma invOneSubSucc_mul (a b : ℕ) :
    invOneSubSucc a * invOneSubSucc b = invOneSubSucc (a + b + 1) := by
  induction a with
  | zero =>
    have h := one_sub_X_mul_invOneSubSucc_succ b
    have := congrArg (invOneSubSucc 0 * ·) h
    rw [← mul_assoc, mul_comm (invOneSubSucc 0) (1 - PowerSeries.X),
      one_sub_X_mul_invOneSubSucc_zero, one_mul] at this
    rw [show 0 + b + 1 = b + 1 by omega]; exact this.symm
  | succ a ih =>
    have h1 := one_sub_X_mul_invOneSubSucc_succ a
    have h2 := one_sub_X_mul_invOneSubSucc_succ (a + b + 1)
    have hmul : (1 - PowerSeries.X) * (invOneSubSucc (a + 1) * invOneSubSucc b) =
        (1 - PowerSeries.X) * invOneSubSucc (a + 1 + b + 1) := by
      rw [← mul_assoc, h1, ih, show a + 1 + b + 1 = (a + b + 1) + 1 by omega, h2]
    have := congrArg (invOneSubSucc 0 * ·) hmul
    simpa only [← mul_assoc, mul_comm (invOneSubSucc 0) (1 - PowerSeries.X),
      one_sub_X_mul_invOneSubSucc_zero, one_mul] using this

noncomputable def Ppoly : ℕ → Polynomial ℝ
  | 0 => 0
  | 1 => Polynomial.X
  | j + 2 =>
    Polynomial.C (3 * (j + 2 : ℝ) - 4) * Polynomial.X * Ppoly (j + 1) +
      Polynomial.C (1 / 2 : ℝ) * ∑ i ∈ (range (j + 1)).attach,
        Polynomial.X * Ppoly (i.1 + 1) * Ppoly (j + 1 - i.1)
termination_by j => j
decreasing_by
  all_goals
    first
    | omega
    | (have := Finset.mem_range.mp i.2; omega)

lemma Ppoly_eq_succ_succ (j : ℕ) :
    Ppoly (j + 2) =
      Polynomial.C (3 * (j + 2 : ℝ) - 4) * Polynomial.X * Ppoly (j + 1) +
      Polynomial.C (1 / 2 : ℝ) * ∑ i ∈ range (j + 1),
        Polynomial.X * Ppoly (i + 1) * Ppoly (j + 1 - i) := by
  rw [Ppoly, Finset.sum_attach (range (j + 1))
    (fun i => Polynomial.X * Ppoly (i + 1) * Ppoly (j + 1 - i))]

lemma Ppoly_coeff_nonneg (j : ℕ) : ∀ k, 0 ≤ (Ppoly j).coeff k := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => intro k; simp [Ppoly]
    | 1 => intro k; simp [Ppoly, Polynomial.coeff_X]; split_ifs <;> norm_num
    | j + 2 =>
      intro k
      rw [Ppoly_eq_succ_succ, Polynomial.coeff_add]
      apply add_nonneg
      · rw [mul_assoc, Polynomial.coeff_C_mul]
        apply mul_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) j])
        cases k with
        | zero => simp [Polynomial.coeff_X_mul_zero]
        | succ k => simpa [Polynomial.coeff_X_mul] using ih (j + 1) (by omega) k
      · rw [Polynomial.coeff_C_mul]
        apply mul_nonneg (by norm_num)
        rw [Polynomial.finset_sum_coeff]
        apply Finset.sum_nonneg
        intro i hi
        have hi' := Finset.mem_range.mp hi
        rw [mul_assoc]
        cases k with
        | zero => simp
        | succ k =>
          rw [Polynomial.coeff_X_mul, Polynomial.coeff_mul]
          exact Finset.sum_nonneg fun x _ =>
            mul_nonneg (ih (i + 1) (by omega) x.1) (ih (j + 1 - i) (by omega) x.2)

lemma Ppoly_coe_nonneg (j : ℕ) : CoeffNonneg (Ppoly j : PowerSeries ℝ) := fun k => by
  rw [Polynomial.coeff_coe]; exact Ppoly_coeff_nonneg j k

noncomputable def Tcoeff : ℕ → ℝ
  | 0 => 0
  | n + 1 =>
    let p : Polynomial ℝ :=
      ∑ j ∈ (range (n + 1)).attach, Polynomial.C (Tcoeff j.1) * Polynomial.X ^ j.1
    (∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • (p ^ k)).coeff n
termination_by n => n
decreasing_by
  have := Finset.mem_range.mp j.2; omega

noncomputable def T : PowerSeries ℝ := PowerSeries.mk Tcoeff

lemma T_coeff_zero : T.coeff 0 = 0 := by simp [T, Tcoeff]

lemma T_constantCoeff : PowerSeries.constantCoeff T = 0 := by
  rw [← PowerSeries.coeff_zero_eq_constantCoeff, T_coeff_zero]

lemma T_hasSubst : PowerSeries.HasSubst T :=
  PowerSeries.HasSubst.of_constantCoeff_zero T_constantCoeff

lemma T_coeff_nonneg : CoeffNonneg T := by
  intro n
  simp only [T, PowerSeries.coeff_mk]
  induction n using Nat.strong_induction_on with
  | h n ih =>
    match n with
    | 0 => simp [Tcoeff]
    | n + 1 =>
      rw [Tcoeff]
      rw [Finset.sum_attach (range (n + 1)) (fun j => Polynomial.C (Tcoeff j) * Polynomial.X ^ j)]
      rw [Polynomial.finset_sum_coeff]
      apply Finset.sum_nonneg; intro k _
      rw [Polynomial.coeff_smul, smul_eq_mul]
      apply mul_nonneg (by positivity)
      have hp : ∀ i, 0 ≤ (∑ j ∈ range (n + 1), Polynomial.C (Tcoeff j) * Polynomial.X ^ j).coeff i := by
        intro i; rw [Polynomial.finset_sum_coeff]
        apply Finset.sum_nonneg; intro j hj
        rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        split_ifs
        · simpa using ih j (Finset.mem_range.mp hj)
        · simp
      have hpow_nn : ∀ m r, 0 ≤ ((∑ j ∈ range (n + 1), Polynomial.C (Tcoeff j) * Polynomial.X ^ j) ^ m).coeff r := by
        intro m
        induction m with
        | zero => intro r; simp [Polynomial.coeff_one]; split_ifs <;> norm_num
        | succ m ihm =>
          intro r; rw [pow_succ, Polynomial.coeff_mul]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (ihm _) (hp _)
      exact hpow_nn k n

lemma coeff_pow_congr_of_le {F G : PowerSeries ℝ} {n : ℕ}
    (h : ∀ j ≤ n, F.coeff j = G.coeff j) :
    ∀ k j, j ≤ n → (F ^ k).coeff j = (G ^ k).coeff j := by
  intro k
  induction k with
  | zero => intro j _; simp
  | succ k ih =>
    intro j hj
    rw [pow_succ, pow_succ, PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x.1 + x.2 = j := by simpa [Finset.mem_antidiagonal] using hx
    rw [ih x.1 (by omega), h x.2 (by omega)]

lemma T_eq_X_mul_exp : T = PowerSeries.X * (expPS 1).subst T := by
  ext n
  cases n with
  | zero => simp [T_coeff_zero, PowerSeries.coeff_zero_X_mul]
  | succ n =>
    rw [PowerSeries.coeff_succ_X_mul]
    simp only [T, PowerSeries.coeff_mk]
    rw [Tcoeff]
    rw [Finset.sum_attach (range (n + 1)) (fun j => Polynomial.C (Tcoeff j) * Polynomial.X ^ j)]
    let p : Polynomial ℝ := ∑ j ∈ range (n + 1), Polynomial.C (Tcoeff j) * Polynomial.X ^ j
    have hp_coe : ∀ j ≤ n, ((p : PowerSeries ℝ)).coeff j = T.coeff j := by
      intro j hj
      rw [Polynomial.coeff_coe, Polynomial.finset_sum_coeff]
      simp only [T, PowerSeries.coeff_mk]
      rw [Finset.sum_eq_single j]
      · simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
      · intro i _ hne; simp [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Ne.symm hne]
      · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
    change (∑ k ∈ range (n + 1), (k.factorial : ℝ)⁻¹ • p ^ k).coeff n =
      PowerSeries.coeff n (PowerSeries.subst T (expPS 1))
    rw [PowerSeries.coeff_subst' T_hasSubst]
    have hfin : (∑ᶠ d : ℕ, (expPS 1).coeff d • (T ^ d).coeff n) =
        ∑ d ∈ range (n + 1), (expPS 1).coeff d * (T ^ d).coeff n := by
      rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
      · apply Finset.sum_congr rfl; intro d _; simp [smul_eq_mul]
      · intro d hd
        simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
        simp only [mem_coe, mem_range]
        by_contra hge
        push_neg at hge
        obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr T_constantCoeff
        have hz : (T ^ d).coeff n = 0 := by
          rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
          simp [not_le.mpr (by omega : n < d)]
        exact hd.2 hz
    rw [hfin, Polynomial.finset_sum_coeff]
    apply Finset.sum_congr rfl
    intro k _
    rw [coeff_expPS, one_pow, one_div, Polynomial.coeff_smul, smul_eq_mul]
    congr 1
    rw [← Polynomial.coeff_coe, Polynomial.coe_pow]
    exact coeff_pow_congr_of_le hp_coe k n le_rfl

lemma one_sub_T_mul_deriv_T :
    (1 - T) * PowerSeries.derivative ℝ T = (expPS 1).subst T := by
  have h := congrArg (PowerSeries.derivative ℝ) T_eq_X_mul_exp
  rw [Derivation.leibniz, PowerSeries.derivative_X,
    PowerSeries.derivative_subst T_hasSubst, derivative_expPS, map_one, one_mul,
    smul_eq_mul, smul_eq_mul, mul_one] at h
  have hXT : PowerSeries.X * (expPS 1).subst T = T := T_eq_X_mul_exp.symm
  linear_combination h + PowerSeries.derivative ℝ T * hXT

lemma subst_one (a : PowerSeries ℝ) : (1 : PowerSeries ℝ).subst a = 1 := by
  have h := PowerSeries.subst_C (a := a) (1 : ℝ)
  simpa using h

lemma subst_X_id (F : PowerSeries ℝ) : F.subst (PowerSeries.X : PowerSeries ℝ) = F := by
  have hX : PowerSeries.HasSubst (PowerSeries.X : PowerSeries ℝ) :=
    PowerSeries.HasSubst.of_constantCoeff_zero PowerSeries.constantCoeff_X
  ext n
  rw [PowerSeries.coeff_subst' hX]
  rw [finsum_eq_single _ n]
  · simp [PowerSeries.coeff_X_pow]
  · intro d hd; simp [PowerSeries.coeff_X_pow, Ne.symm hd]

lemma subst_sum {ι : Type*} {a : PowerSeries ℝ} (ha : PowerSeries.HasSubst a)
    (s : Finset ι) (f : ι → PowerSeries ℝ) :
    PowerSeries.subst a (∑ i ∈ s, f i) = ∑ i ∈ s, PowerSeries.subst a (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    have h := PowerSeries.subst_C (a := a) (0 : ℝ)
    simpa using h
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, PowerSeries.subst_add ha, ih]

lemma coe_poly_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℝ) :
    ((∑ i ∈ s, f i : Polynomial ℝ) : PowerSeries ℝ) = ∑ i ∈ s, (f i : PowerSeries ℝ) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
    rw [Finset.sum_insert hi, Finset.sum_insert hi, Polynomial.coe_add, ih]

lemma one_sub_T_mul_invOneSubSucc_zero_subst_T :
    (1 - T) * (invOneSubSucc 0).subst T = 1 := by
  have h := congrArg (PowerSeries.subst T) one_sub_X_mul_invOneSubSucc_zero
  rw [PowerSeries.subst_mul T_hasSubst, PowerSeries.subst_sub T_hasSubst,
    PowerSeries.subst_X T_hasSubst, subst_one] at h
  exact h

lemma deriv_T_eq :
    PowerSeries.derivative ℝ T = (expPS 1).subst T * (invOneSubSucc 0).subst T := by
  have h := congrArg ((invOneSubSucc 0).subst T * ·) one_sub_T_mul_deriv_T
  rw [← mul_assoc, mul_comm ((invOneSubSucc 0).subst T) (1 - T),
    one_sub_T_mul_invOneSubSucc_zero_subst_T, one_mul] at h
  rw [h, mul_comm]

lemma lagrange_ortho (n r : ℕ) (hr : 1 ≤ r) :
    (PowerSeries.derivative ℝ (PowerSeries.X ^ n * expPS (-(n : ℝ))) * expPS (r : ℝ)).coeff (r - 1) =
      if n = r then (r : ℝ) else 0 := by
  cases n with
  | zero =>
    simp [expPS_zero, show (0 : ℕ) ≠ r by omega]
  | succ k =>
    have hd : PowerSeries.derivative ℝ (PowerSeries.X ^ (k + 1) * expPS (-((k + 1 : ℕ) : ℝ))) =
        (PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X ^ k -
          PowerSeries.C ((k + 1 : ℕ) : ℝ) * PowerSeries.X ^ (k + 1)) *
          expPS (-((k + 1 : ℕ) : ℝ)) := by
      rw [Derivation.leibniz, derivative_expPS, PowerSeries.derivative_pow]
      simp only [PowerSeries.derivative_X, mul_one, Nat.add_sub_cancel, smul_eq_mul,
        map_neg, map_natCast]
      push_cast; ring
    rw [hd, mul_assoc, ← expPS_add,
      show -((k + 1 : ℕ) : ℝ) + (r : ℝ) = (r : ℝ) - ((k + 1 : ℕ) : ℝ) by ring]
    rw [sub_mul, map_sub, mul_assoc, mul_assoc, PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul,
      PowerSeries.coeff_X_pow_mul', PowerSeries.coeff_X_pow_mul']
    by_cases hlt : k + 1 < r
    · have h1 : k ≤ r - 1 := by omega
      have h2 : k + 1 ≤ r - 1 := by omega
      simp only [h1, h2, ↓reduceIte, coeff_expPS, show k + 1 ≠ r by omega]
      rw [show r - 1 - k = (r - 1 - (k + 1)) + 1 by omega]
      set d := r - 1 - (k + 1)
      have hd_eq : (r : ℝ) - ((k + 1 : ℕ) : ℝ) = (d + 1 : ℝ) := by
        have : (r : ℝ) - ((k + 1 : ℕ) : ℝ) = ((r - (k + 1) : ℕ) : ℝ) := by
          rw [Nat.cast_sub (by omega)]
        rw [this, show r - (k + 1) = d + 1 by omega]; push_cast; ring
      rw [hd_eq, pow_succ, Nat.factorial_succ, Nat.cast_mul]
      have hf : (d.factorial : ℝ) ≠ 0 := by positivity
      have hd1 : (d + 1 : ℝ) ≠ 0 := by positivity
      field_simp; push_cast; ring
    · by_cases heq : k + 1 = r
      · subst heq
        simp [show k ≤ k + 1 - 1 by omega, show ¬ (k + 1 ≤ k + 1 - 1) by omega, coeff_expPS]
      · have hgt : r < k + 1 := by omega
        simp [show ¬ (k ≤ r - 1) by omega, show ¬ (k + 1 ≤ r - 1) by omega,
          show k + 1 ≠ r by omega]

noncomputable def S_ps : PowerSeries ℝ := PowerSeries.X * expPS (-1)

lemma S_ps_constantCoeff : PowerSeries.constantCoeff S_ps = 0 := by
  simp [S_ps]

lemma S_ps_hasSubst : PowerSeries.HasSubst S_ps :=
  PowerSeries.HasSubst.of_constantCoeff_zero S_ps_constantCoeff

lemma S_ps_coeff_one : S_ps.coeff 1 = 1 := by
  simp [S_ps, PowerSeries.coeff_succ_X_mul, coeff_expPS]

lemma S_ps_subst_T : S_ps.subst T = PowerSeries.X := by
  unfold S_ps
  rw [PowerSeries.subst_mul T_hasSubst, PowerSeries.subst_X T_hasSubst]
  have h1 := congrArg (· * (expPS (-1)).subst T) T_eq_X_mul_exp
  rw [mul_assoc, ← PowerSeries.subst_mul T_hasSubst, ← expPS_add,
    show (1 : ℝ) + -1 = 0 by norm_num, expPS_zero, subst_one, mul_one] at h1
  exact h1

lemma coeff_pow_congr_succ {F G : PowerSeries ℝ} {m : ℕ}
    (hF0 : F.coeff 0 = 0) (hG0 : G.coeff 0 = 0)
    (h : ∀ j ≤ m, F.coeff j = G.coeff j) :
    ∀ d, 2 ≤ d → (F ^ d).coeff (m + 1) = (G ^ d).coeff (m + 1) := by
  intro d hd
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 2 := ⟨d - 2, by omega⟩
  rw [pow_succ F (k + 1), pow_succ G (k + 1), PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  apply Finset.sum_congr rfl
  intro x hx
  have hx' : x.1 + x.2 = m + 1 := by simpa [Finset.mem_antidiagonal] using hx
  by_cases h1 : x.1 = 0
  · have hFk0 : (F ^ (k + 1)).coeff 0 = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        hF0, zero_pow (Nat.succ_ne_zero k)]
    have hGk0 : (G ^ (k + 1)).coeff 0 = 0 := by
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_pow, ← PowerSeries.coeff_zero_eq_constantCoeff,
        hG0, zero_pow (Nat.succ_ne_zero k)]
    rw [h1, hFk0, hGk0, zero_mul, zero_mul]
  · by_cases h2 : x.2 = 0
    · rw [h2, hF0, hG0, mul_zero, mul_zero]
    · rw [coeff_pow_congr_of_le h (k + 1) x.1 (by omega), h x.2 (by omega)]

lemma T_subst_S_ps : T.subst S_ps = PowerSeries.X := by
  set H : PowerSeries ℝ := T.subst S_ps
  have hH0 : H.coeff 0 = 0 := by
    rw [PowerSeries.coeff_subst' S_ps_hasSubst]
    rw [finsum_eq_single _ 0]
    · simp [T_coeff_zero]
    · intro d hd
      obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr S_ps_constantCoeff
      obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
      rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
      simp
  have hH_const : PowerSeries.constantCoeff H = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hH0]
  have hH_has : PowerSeries.HasSubst H := PowerSeries.HasSubst.of_constantCoeff_zero hH_const
  have hSH : S_ps.subst H = S_ps := by
    change PowerSeries.subst (PowerSeries.subst S_ps T) S_ps = S_ps
    rw [← PowerSeries.subst_comp_subst_apply T_hasSubst S_ps_hasSubst S_ps, S_ps_subst_T,
      PowerSeries.subst_X S_ps_hasSubst]
  have hfin : ∀ (G : PowerSeries ℝ) (hG0 : PowerSeries.constantCoeff G = 0) (n : ℕ),
      PowerSeries.coeff n (S_ps.subst G) = ∑ d ∈ range (n + 1), S_ps.coeff d * (G ^ d).coeff n := by
    intro G hG0 n
    rw [PowerSeries.coeff_subst' (PowerSeries.HasSubst.of_constantCoeff_zero hG0)]
    rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
    · apply Finset.sum_congr rfl; intro d _; simp [smul_eq_mul]
    · intro d hd
      simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
      simp only [mem_coe, mem_range]
      by_contra hge
      push_neg at hge
      obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hG0
      have hz : (G ^ d).coeff n = 0 := by
        rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
        simp [not_le.mpr (by omega : n < d)]
      exact hd.2 hz
  ext n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [hH0]
    | succ m =>
      have h1 : PowerSeries.coeff (m + 1) (S_ps.subst H) =
          PowerSeries.coeff (m + 1) (S_ps.subst (PowerSeries.X : PowerSeries ℝ)) := by
        rw [hSH, subst_X_id]
      rw [hfin H hH_const (m + 1), hfin PowerSeries.X (by simp) (m + 1)] at h1
      conv_lhs at h1 => rw [Finset.sum_range_succ', Finset.sum_range_succ']
      conv_rhs at h1 => rw [Finset.sum_range_succ', Finset.sum_range_succ']
      have hS0 : S_ps.coeff 0 = 0 := by
        rw [PowerSeries.coeff_zero_eq_constantCoeff, S_ps_constantCoeff]
      simp only [Nat.zero_add, hS0, zero_mul, add_zero, S_ps_coeff_one, one_mul, pow_one] at h1
      have htail : ∑ x ∈ range m, S_ps.coeff (x + 1 + 1) * (H ^ (x + 1 + 1)).coeff (m + 1) =
          ∑ x ∈ range m, S_ps.coeff (x + 1 + 1) * ((PowerSeries.X : PowerSeries ℝ) ^ (x + 1 + 1)).coeff (m + 1) := by
        apply Finset.sum_congr rfl; intro x _
        congr 1
        exact coeff_pow_congr_succ hH0 (by simp) (fun j hj => ih j (by omega)) (x + 1 + 1) (by omega)
      linarith

lemma subst_T_subst_S_ps (H : PowerSeries ℝ) : PowerSeries.subst S_ps (PowerSeries.subst T H) = H := by
  rw [PowerSeries.subst_comp_subst_apply T_hasSubst S_ps_hasSubst H, T_subst_S_ps, subst_X_id]

lemma subst_trunc_congr {F G : PowerSeries ℝ} (r : ℕ)
    (hG0 : PowerSeries.constantCoeff G = 0) :
    let F_trunc : PowerSeries ℝ := ∑ n ∈ range (r + 1), PowerSeries.C (F.coeff n) * PowerSeries.X ^ n
    ∀ k ≤ r, PowerSeries.coeff k (F.subst G) = PowerSeries.coeff k (F_trunc.subst G) := by
  intro F_trunc k hk
  have hsub : PowerSeries.HasSubst G := PowerSeries.HasSubst.of_constantCoeff_zero hG0
  have hfin : ∀ P : PowerSeries ℝ,
      PowerSeries.coeff k (P.subst G) = ∑ d ∈ range (r + 1), P.coeff d * (G ^ d).coeff k := by
    intro P
    rw [PowerSeries.coeff_subst' hsub]
    rw [finsum_eq_sum_of_support_subset (s := range (r + 1))]
    · apply Finset.sum_congr rfl; intro d _; simp [smul_eq_mul]
    · intro d hd
      simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
      simp only [mem_coe, mem_range]
      by_contra hge
      push_neg at hge
      obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hG0
      have hz : (G ^ d).coeff k = 0 := by
        rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
        simp [not_le.mpr (by omega : k < d)]
      exact hd.2 hz
  rw [hfin F, hfin F_trunc]
  apply Finset.sum_congr rfl
  intro d hd
  have hd' : d < r + 1 := Finset.mem_range.mp hd
  congr 1
  simp only [F_trunc, map_sum, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow]
  rw [Finset.sum_eq_single d]
  · simp
  · intro i _ hne; simp [Ne.symm hne]
  · intro hnot; exact (hnot hd).elim

theorem lagrange_buermann_T (H : PowerSeries ℝ) (r : ℕ) (hr : 1 ≤ r) :
    (r : ℝ) * PowerSeries.coeff r (H.subst T) =
      (PowerSeries.derivative ℝ H * expPS (r : ℝ)).coeff (r - 1) := by
  set F : PowerSeries ℝ := H.subst T
  set F_trunc : PowerSeries ℝ := ∑ n ∈ range (r + 1), PowerSeries.C (F.coeff n) * PowerSeries.X ^ n
  have hFS : PowerSeries.subst S_ps F = H := subst_T_subst_S_ps H
  have hcongr : ∀ k ≤ r, H.coeff k = PowerSeries.coeff k (F_trunc.subst S_ps) := by
    intro k hk
    rw [← hFS]
    exact subst_trunc_congr r S_ps_constantCoeff k hk
  have hd_congr : ∀ k ≤ r - 1,
      (PowerSeries.derivative ℝ H).coeff k = (PowerSeries.derivative ℝ (F_trunc.subst S_ps)).coeff k := by
    intro k hk
    rw [PowerSeries.coeff_derivative, PowerSeries.coeff_derivative, hcongr (k + 1) (by omega)]
  have hmul_congr : (PowerSeries.derivative ℝ H * expPS (r : ℝ)).coeff (r - 1) =
      (PowerSeries.derivative ℝ (F_trunc.subst S_ps) * expPS (r : ℝ)).coeff (r - 1) := by
    rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
    apply Finset.sum_congr rfl
    intro x hx
    have hx' : x.1 + x.2 = r - 1 := by simpa [Finset.mem_antidiagonal] using hx
    rw [hd_congr x.1 (by omega)]
  rw [hmul_congr]
  have hF_trunc_subst : (F_trunc.subst S_ps : PowerSeries ℝ) =
      ∑ n ∈ range (r + 1), PowerSeries.C (F.coeff n) * (PowerSeries.X ^ n * expPS (-(n : ℝ))) := by
    unfold F_trunc
    rw [subst_sum S_ps_hasSubst]
    apply Finset.sum_congr rfl
    intro n _
    rw [PowerSeries.subst_mul S_ps_hasSubst, PowerSeries.subst_C,
      PowerSeries.subst_pow S_ps_hasSubst, PowerSeries.subst_X S_ps_hasSubst]
    congr 1
    unfold S_ps
    rw [mul_pow, expPS_mul_pow]
    congr 2; ring
  rw [hF_trunc_subst, map_sum, Finset.sum_mul, map_sum]
  have hterm : ∀ n ∈ range (r + 1),
      (PowerSeries.derivative ℝ (PowerSeries.C (F.coeff n) * (PowerSeries.X ^ n * expPS (-(n : ℝ)))) *
        expPS (r : ℝ)).coeff (r - 1) =
      F.coeff n * (if n = r then (r : ℝ) else 0) := by
    intro n _
    rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
      mul_assoc, PowerSeries.coeff_C_mul, lagrange_ortho n r hr]
  rw [Finset.sum_congr rfl hterm, Finset.sum_eq_single r]
  · simp [mul_comm]
  · intro n _ hne; simp [hne]
  · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))

lemma T_coeff_eq (r : ℕ) (hr : 1 ≤ r) :
    T.coeff r = (r : ℝ) ^ (r - 1) / (r.factorial : ℝ) := by
  have h := lagrange_buermann_T PowerSeries.X r hr
  rw [PowerSeries.subst_X T_hasSubst, PowerSeries.derivative_X, one_mul, coeff_expPS] at h
  have hr_ne : (r : ℝ) ≠ 0 := by positivity
  have hfact : (r.factorial : ℝ) = (r : ℝ) * ((r - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, r = k + 1 := ⟨r - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hf1 : ((r - 1).factorial : ℝ) ≠ 0 := by positivity
  rw [hfact]
  field_simp at h ⊢
  linarith

lemma lagrange_lower_bound {a c r : ℕ} {j : ℝ} (hc : 1 ≤ c) (hj : 0 ≤ j) (har : a + 1 ≤ r) :
    ((c : ℝ) / (r : ℝ)) *
      ∑ i ∈ range (r - a),
        (((r : ℝ) + j) ^ (r - 1 - a - i) / ((r - 1 - a - i).factorial : ℝ)) *
          (Nat.choose (c + i) i : ℝ) ≤
      PowerSeries.coeff r ((PowerSeries.X ^ a * expPS j * invOneSubSucc (c - 1)).subst T) := by
  have hr : 1 ≤ r := by omega
  have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
  rw [div_mul_eq_mul_div, div_le_iff₀ hr_pos, mul_comm _ (r : ℝ)]
  rw [lagrange_buermann_T _ r hr]
  set H := PowerSeries.X ^ a * expPS j * invOneSubSucc (c - 1)
  have hdH : PowerSeries.derivative ℝ H =
      PowerSeries.derivative ℝ (PowerSeries.X ^ a * expPS j) * invOneSubSucc (c - 1) +
      (PowerSeries.X ^ a * expPS j) * (PowerSeries.C (c : ℝ) * invOneSubSucc c) := by
    unfold H
    have hc1 : c - 1 + 1 = c := by omega
    rw [Derivation.leibniz, derivative_invOneSubSucc (c - 1), hc1, smul_eq_mul, smul_eq_mul]; ring
  have hle_deriv : CoeffLE (PowerSeries.C (c : ℝ) * (PowerSeries.X ^ a * expPS j * invOneSubSucc c))
      (PowerSeries.derivative ℝ H) := by
    rw [hdH]
    have hnn : CoeffNonneg (PowerSeries.derivative ℝ (PowerSeries.X ^ a * expPS j) * invOneSubSucc (c - 1)) :=
      ((CoeffNonneg.X.pow a).mul (expPS_nonneg hj)).derivative.mul (invOneSubSucc_nonneg (c - 1))
    have heq : PowerSeries.C (c : ℝ) * (PowerSeries.X ^ a * expPS j * invOneSubSucc c) =
        (PowerSeries.X ^ a * expPS j) * (PowerSeries.C (c : ℝ) * invOneSubSucc c) := by ring
    rw [heq]
    exact CoeffLE.le_add_left hnn
  have hle_mul := hle_deriv.mul_right (expPS_nonneg (Nat.cast_nonneg r))
  refine le_trans ?_ (hle_mul (r - 1))
  have hrearr : PowerSeries.C (c : ℝ) * (PowerSeries.X ^ a * expPS j * invOneSubSucc c) * expPS (r : ℝ) =
      PowerSeries.C (c : ℝ) * (PowerSeries.X ^ a * (expPS ((r : ℝ) + j) * invOneSubSucc c)) := by
    rw [expPS_add]; ring
  rw [hrearr, PowerSeries.coeff_C_mul, PowerSeries.coeff_X_pow_mul']
  have ha_le : a ≤ r - 1 := by omega
  simp only [ha_le, ↓reduceIte]
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
  have hidx : r - 1 - a + 1 = r - a := by omega
  rw [hidx]
  apply le_of_eq
  congr 1
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl
  intro i hi
  have hi' : i < r - a := Finset.mem_range.mp hi
  rw [coeff_expPS, coeff_invOneSubSucc]
  have h2 : r - a - 1 - i = r - 1 - a - i := by omega
  have h3 : r - 1 - a - (r - 1 - a - i) = i := by omega
  simp only [h2, h3]

noncomputable def UWE : ℕ → (PowerSeries ℝ × PowerSeries ℝ) × PowerSeries ℝ
  | 0 => ((T, T), 1)
  | n + 1 =>
    let S : PowerSeries ℝ :=
      ∑ j ∈ (range (n + 1)).attach,
        PowerSeries.C (((n + 1 - j.1).factorial : ℝ)⁻¹) *
          (PowerSeries.derivative ℝ)^[n + 1 - j.1] (UWE j.1).1.1
    let R : PowerSeries ℝ :=
      PowerSeries.C (((n + 1 : ℕ) : ℝ)⁻¹) *
        ∑ k ∈ (Icc 1 n).attach,
          PowerSeries.C (k.1 : ℝ) * (UWE k.1).1.2 * (UWE (n + 1 - k.1)).2
    let U : PowerSeries ℝ := (invOneSubSucc 0).subst T * T * (S + R)
    let W : PowerSeries ℝ := U + S
    let E : PowerSeries ℝ := W + R
    ((U, W), E)
termination_by n => n
decreasing_by
  all_goals
    first
    | (have := Finset.mem_range.mp j.2; omega)
    | (have := Finset.mem_Icc.mp k.2; omega)

noncomputable def U_ps (n : ℕ) : PowerSeries ℝ := (UWE n).1.1
noncomputable def W_ps (n : ℕ) : PowerSeries ℝ := (UWE n).1.2
noncomputable def E_ps (n : ℕ) : PowerSeries ℝ := (UWE n).2

noncomputable def S_term (n : ℕ) : PowerSeries ℝ :=
  ∑ j ∈ range n, PowerSeries.C (((n - j).factorial : ℝ)⁻¹) *
    (PowerSeries.derivative ℝ)^[n - j] (U_ps j)

noncomputable def R_term (n : ℕ) : PowerSeries ℝ :=
  PowerSeries.C ((n : ℝ)⁻¹) *
    ∑ k ∈ Icc 1 (n - 1), PowerSeries.C (k : ℝ) * W_ps k * E_ps (n - k)

lemma U_ps_zero : U_ps 0 = T := by unfold U_ps; rw [UWE]
lemma W_ps_zero : W_ps 0 = T := by unfold W_ps; rw [UWE]
lemma E_ps_zero : E_ps 0 = 1 := by unfold E_ps; rw [UWE]

lemma UWE_succ (n : ℕ) :
    U_ps (n + 1) = (invOneSubSucc 0).subst T * T * (S_term (n + 1) + R_term (n + 1)) ∧
    W_ps (n + 1) = U_ps (n + 1) + S_term (n + 1) ∧
    E_ps (n + 1) = W_ps (n + 1) + R_term (n + 1) := by
  have hS : (∑ j ∈ (range (n + 1)).attach,
      PowerSeries.C (((n + 1 - j.1).factorial : ℝ)⁻¹) *
        (PowerSeries.derivative ℝ)^[n + 1 - j.1] (UWE j.1).1.1) = S_term (n + 1) := by
    unfold S_term U_ps
    exact Finset.sum_attach (range (n + 1))
      (fun j => PowerSeries.C (((n + 1 - j).factorial : ℝ)⁻¹) *
        (PowerSeries.derivative ℝ)^[n + 1 - j] (UWE j).1.1)
  have hR : (PowerSeries.C (((n + 1 : ℕ) : ℝ)⁻¹) *
      ∑ k ∈ (Icc 1 n).attach,
        PowerSeries.C (k.1 : ℝ) * (UWE k.1).1.2 * (UWE (n + 1 - k.1)).2) = R_term (n + 1) := by
    unfold R_term W_ps E_ps
    simp only [Nat.add_sub_cancel]
    congr 1
    exact Finset.sum_attach (Icc 1 n)
      (fun k => PowerSeries.C (k : ℝ) * (UWE k).1.2 * (UWE (n + 1 - k)).2)
  refine ⟨?_, ?_, ?_⟩
  · unfold U_ps; rw [UWE]; dsimp only; rw [hS, hR]
  · unfold W_ps U_ps; rw [UWE]; dsimp only; rw [hS, hR]
  · unfold E_ps W_ps; rw [UWE]; dsimp only; rw [hS, hR]

lemma U_ps_eq_T_mul_E_ps (n : ℕ) : U_ps n = T * E_ps n := by
  cases n with
  | zero => simp [U_ps_zero, E_ps_zero]
  | succ n =>
    obtain ⟨hU, hW, hE⟩ := UWE_succ n
    have hmul : (1 - T) * U_ps (n + 1) = T * (S_term (n + 1) + R_term (n + 1)) := by
      rw [hU, ← mul_assoc, ← mul_assoc, one_sub_T_mul_invOneSubSucc_zero_subst_T, one_mul]
    rw [hE, hW]
    linear_combination hmul

lemma UWE_nonneg (n : ℕ) :
    CoeffNonneg (U_ps n) ∧ CoeffNonneg (W_ps n) ∧ CoeffNonneg (E_ps n) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      rw [U_ps_zero, W_ps_zero, E_ps_zero]
      refine ⟨T_coeff_nonneg, T_coeff_nonneg, fun k => by
        simp [PowerSeries.coeff_one]; split_ifs <;> norm_num⟩
    | succ n =>
      obtain ⟨hU, hW, hE⟩ := UWE_succ n
      have hS_nn : CoeffNonneg (S_term (n + 1)) := by
        unfold S_term
        apply CoeffNonneg.sum; intro j hj
        have hj' := Finset.mem_range.mp hj
        exact (CoeffNonneg.C (by positivity)).mul ((ih j hj').1.iter_derivative _)
      have hR_nn : CoeffNonneg (R_term (n + 1)) := by
        unfold R_term
        apply (CoeffNonneg.C (by positivity)).mul
        apply CoeffNonneg.sum; intro k hk
        have hk' := Finset.mem_Icc.mp hk
        exact ((CoeffNonneg.C (by positivity)).mul (ih k (by omega)).2.1).mul
          (ih (n + 1 - k) (by omega)).2.2
      have hinv_nn : CoeffNonneg ((invOneSubSucc 0).subst T) :=
        (invOneSubSucc_nonneg 0).subst T_coeff_nonneg T_constantCoeff
      have hU_nn : CoeffNonneg (U_ps (n + 1)) := by
        rw [hU]; exact (hinv_nn.mul T_coeff_nonneg).mul (hS_nn.add hR_nn)
      have hW_nn : CoeffNonneg (W_ps (n + 1)) := by rw [hW]; exact hU_nn.add hS_nn
      have hE_nn : CoeffNonneg (E_ps (n + 1)) := by rw [hE]; exact hW_nn.add hR_nn
      exact ⟨hU_nn, hW_nn, hE_nn⟩

lemma U_ps_coeff_zero (n : ℕ) : (U_ps n).coeff 0 = 0 := by
  rw [U_ps_eq_T_mul_E_ps, PowerSeries.coeff_zero_eq_constantCoeff, map_mul, T_constantCoeff, zero_mul]

lemma U_ps_one_eq :
    U_ps 1 = (PowerSeries.X * expPS 1 * invOneSubSucc 1).subst T := by
  obtain ⟨hU, _, _⟩ := UWE_succ 0
  have hS1 : S_term 1 = PowerSeries.derivative ℝ T := by
    simp [S_term, U_ps_zero]
  have hR1 : R_term 1 = 0 := by
    simp [R_term]
  rw [hU, hS1, hR1, add_zero, deriv_T_eq]
  rw [PowerSeries.subst_mul T_hasSubst, PowerSeries.subst_mul T_hasSubst,
    PowerSeries.subst_X T_hasSubst]
  have hinv : (invOneSubSucc 1).subst T = (invOneSubSucc 0).subst T * (invOneSubSucc 0).subst T := by
    rw [← PowerSeries.subst_mul T_hasSubst, invOneSubSucc_mul]
  rw [hinv]; ring

lemma R_term_ge_half_conv (n : ℕ) (hn : 2 ≤ n) :
    CoeffLE (PowerSeries.C (1 / 2 : ℝ) * ∑ i ∈ Icc 1 (n - 1), U_ps i * U_ps (n - i)) (R_term n) := by
  have hEW : ∀ k, 1 ≤ k → CoeffLE (U_ps k) (W_ps k) ∧ CoeffLE (W_ps k) (E_ps k) := by
    intro k hk
    obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
    obtain ⟨_, hW, hE⟩ := UWE_succ m
    have hS_nn : CoeffNonneg (S_term (m + 1)) := by
      unfold S_term; apply CoeffNonneg.sum; intro j _
      exact (CoeffNonneg.C (by positivity)).mul ((UWE_nonneg j).1.iter_derivative _)
    have hR_nn : CoeffNonneg (R_term (m + 1)) := by
      unfold R_term; apply (CoeffNonneg.C (by positivity)).mul
      apply CoeffNonneg.sum; intro i _
      exact ((CoeffNonneg.C (by positivity)).mul (UWE_nonneg i).2.1).mul (UWE_nonneg _).2.2
    exact ⟨by rw [hW]; exact CoeffLE.le_add_right hS_nn,
           by rw [hE]; exact CoeffLE.le_add_right hR_nn⟩
  have h1 : CoeffLE (PowerSeries.C ((n : ℝ)⁻¹) *
      ∑ k ∈ Icc 1 (n - 1), PowerSeries.C (k : ℝ) * U_ps k * U_ps (n - k)) (R_term n) := by
    unfold R_term
    apply CoeffLE.mul_left (CoeffNonneg.C (by positivity))
    apply CoeffLE.sum; intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hle1 : CoeffLE (U_ps k) (W_ps k) := (hEW k hk'.1).1
    have hle2 : CoeffLE (U_ps (n - k)) (E_ps (n - k)) :=
      (hEW (n - k) (by omega)).1.trans (hEW (n - k) (by omega)).2
    have h1' : CoeffLE (PowerSeries.C (k : ℝ) * U_ps k) (PowerSeries.C (k : ℝ) * W_ps k) :=
      hle1.mul_left (CoeffNonneg.C (by positivity))
    exact h1'.mul ((CoeffNonneg.C (by positivity)).mul (UWE_nonneg k).1) (UWE_nonneg (n - k)).1 hle2
  have hsymm : PowerSeries.C ((n : ℝ)⁻¹) *
      ∑ k ∈ Icc 1 (n - 1), PowerSeries.C (k : ℝ) * U_ps k * U_ps (n - k) =
      PowerSeries.C (1 / 2 : ℝ) * ∑ i ∈ Icc 1 (n - 1), U_ps i * U_ps (n - i) := by
    have hrev : ∑ k ∈ Icc 1 (n - 1), PowerSeries.C (k : ℝ) * U_ps k * U_ps (n - k) =
        ∑ k ∈ Icc 1 (n - 1), PowerSeries.C ((n - k : ℕ) : ℝ) * U_ps k * U_ps (n - k) := by
      refine Finset.sum_bij (fun k _ => n - k) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [mem_Icc] at hk1 hk2; omega
      · intro j hj; simp only [mem_Icc] at hj
        exact ⟨n - j, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk
        have hk' := Finset.mem_Icc.mp hk
        rw [show n - (n - k) = k by omega]; ring
    have h2sum : (2 : ℝ) • ∑ k ∈ Icc 1 (n - 1), PowerSeries.C (k : ℝ) * U_ps k * U_ps (n - k) =
        PowerSeries.C (n : ℝ) * ∑ k ∈ Icc 1 (n - 1), U_ps k * U_ps (n - k) := by
      rw [two_smul]
      conv_lhs => rhs; rw [hrev]
      rw [← Finset.sum_add_distrib, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k hk
      have hk' := Finset.mem_Icc.mp hk
      have hcast : PowerSeries.C (k : ℝ) + PowerSeries.C ((n - k : ℕ) : ℝ) = PowerSeries.C (n : ℝ) := by
        rw [← map_add]; congr 1
        exact_mod_cast (by omega : k + (n - k) = n)
      linear_combination (U_ps k * U_ps (n - k)) * hcast
    have hn_ne : (n : ℝ) ≠ 0 := by positivity
    ext m
    have h2m := congrArg (PowerSeries.coeff m) h2sum
    simp only [map_smul, smul_eq_mul, PowerSeries.coeff_C_mul] at h2m ⊢
    field_simp; linarith
  rwa [hsymm] at h1

theorem U_ge_Ppoly (j : ℕ) (hj : 1 ≤ j) :
    CoeffLE
      (((Ppoly j : PowerSeries ℝ) * expPS (j : ℝ) * invOneSubSucc (3 * j - 2)).subst T)
      (U_ps j) := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => omega
    | 1 =>
      rw [U_ps_one_eq, Ppoly]
      simp only [Nat.cast_one, Polynomial.coe_X]
      exact CoeffLE.refl _
    | j + 2 =>
      obtain ⟨hU, _, _⟩ := UWE_succ (j + 1)
      have hS_ge : CoeffLE (PowerSeries.derivative ℝ (U_ps (j + 1))) (S_term (j + 2)) := by
        unfold S_term
        rw [Finset.sum_range_succ, show j + 2 - (j + 1) = 1 by omega]
        simp only [Nat.factorial_one, Nat.cast_one, inv_one, map_one, one_mul, Function.iterate_one]
        apply CoeffLE.le_add_left
        apply CoeffNonneg.sum; intro i _
        exact (CoeffNonneg.C (by positivity)).mul ((UWE_nonneg i).1.iter_derivative _)
      have hIH1 := ih (j + 1) (by omega) (by omega)
      set H1 : PowerSeries ℝ := (Ppoly (j + 1) : PowerSeries ℝ) * expPS ((j + 1 : ℕ) : ℝ) *
        invOneSubSucc (3 * (j + 1) - 2)
      have hdH1_ge : CoeffLE
          (PowerSeries.C (3 * (j + 2 : ℝ) - 4) *
            ((Ppoly (j + 1) : PowerSeries ℝ) * expPS ((j + 1 : ℕ) : ℝ) *
              invOneSubSucc (3 * (j + 1) - 1)))
          (PowerSeries.derivative ℝ H1) := by
        unfold H1
        rw [Derivation.leibniz, derivative_invOneSubSucc (3 * (j + 1) - 2),
          show 3 * (j + 1) - 2 + 1 = 3 * (j + 1) - 1 by omega, smul_eq_mul, smul_eq_mul]
        have hnn : CoeffNonneg (invOneSubSucc (3 * (j + 1) - 2) *
            PowerSeries.derivative ℝ ((Ppoly (j + 1) : PowerSeries ℝ) * expPS ((j + 1 : ℕ) : ℝ))) :=
          (invOneSubSucc_nonneg _).mul
            (((Ppoly_coe_nonneg (j + 1)).mul (expPS_nonneg (by positivity))).derivative)
        have hcast : ((3 * (j + 1) - 1 : ℕ) : ℝ) = 3 * (j + 2 : ℝ) - 4 := by
          have : 3 * (j + 1) - 1 = 3 * j + 2 := by omega
          rw [this]; push_cast; ring
        rw [hcast]
        have heq : PowerSeries.C (3 * (j + 2 : ℝ) - 4) *
            ((Ppoly (j + 1) : PowerSeries ℝ) * expPS ((j + 1 : ℕ) : ℝ) *
              invOneSubSucc (3 * (j + 1) - 1)) =
            (Ppoly (j + 1) : PowerSeries ℝ) * expPS ((j + 1 : ℕ) : ℝ) *
              (PowerSeries.C (3 * (j + 2 : ℝ) - 4) * invOneSubSucc (3 * (j + 1) - 1)) := by ring
        rw [heq]
        exact CoeffLE.le_add_right hnn
      have hDU1_ge : CoeffLE
          (((PowerSeries.C (3 * (j + 2 : ℝ) - 4) * (Ppoly (j + 1) : PowerSeries ℝ)) *
            expPS ((j + 2 : ℕ) : ℝ) * invOneSubSucc (3 * j + 3)).subst T)
          (PowerSeries.derivative ℝ (U_ps (j + 1))) := by
        refine CoeffLE.trans ?_ hIH1.derivative
        rw [PowerSeries.derivative_subst T_hasSubst, deriv_T_eq]
        have h1 := hdH1_ge.subst_left T_coeff_nonneg T_constantCoeff
        have h2 := h1.mul_right (((expPS_nonneg (a := 1) (by norm_num)).subst T_coeff_nonneg T_constantCoeff).mul
          ((invOneSubSucc_nonneg 0).subst T_coeff_nonneg T_constantCoeff))
        refine CoeffLE.trans ?_ h2
        intro n; apply le_of_eq; congr 1
        have hC : PowerSeries.subst T (PowerSeries.C (3 * (j + 2 : ℝ) - 4)) =
            PowerSeries.C (3 * (j + 2 : ℝ) - 4) := PowerSeries.subst_C _
        simp only [PowerSeries.subst_mul T_hasSubst, hC]
        have hexp : (expPS ((j + 2 : ℕ) : ℝ)).subst T =
            (expPS ((j + 1 : ℕ) : ℝ)).subst T * (expPS 1).subst T := by
          rw [← PowerSeries.subst_mul T_hasSubst, ← expPS_add]; congr 2; push_cast; ring
        have hinv : (invOneSubSucc (3 * j + 3)).subst T =
            (invOneSubSucc (3 * (j + 1) - 1)).subst T * (invOneSubSucc 0).subst T := by
          rw [← PowerSeries.subst_mul T_hasSubst, invOneSubSucc_mul]; congr 2
        rw [hexp, hinv]; ring
      have hR_ge : CoeffLE
          (((PowerSeries.C (1 / 2 : ℝ) *
              ∑ i ∈ range (j + 1), (Ppoly (i + 1) : PowerSeries ℝ) * (Ppoly (j + 1 - i) : PowerSeries ℝ)) *
            expPS ((j + 2 : ℕ) : ℝ) * invOneSubSucc (3 * j + 3)).subst T)
          (R_term (j + 2)) := by
        refine CoeffLE.trans ?_ (R_term_ge_half_conv (j + 2) (by omega))
        have hsum_reindex : ∑ i ∈ Icc 1 (j + 2 - 1), U_ps i * U_ps (j + 2 - i) =
            ∑ i ∈ range (j + 1), U_ps (i + 1) * U_ps (j + 1 - i) := by
          refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
          · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
          · intro k1 hk1 k2 hk2 h; simp only [mem_Icc] at hk1 hk2; omega
          · intro i hi; simp only [mem_range] at hi
            exact ⟨i + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
          · intro k hk; simp only [mem_Icc] at hk
            rw [show k - 1 + 1 = k by omega, show j + 1 - (k - 1) = j + 2 - k by omega]
        rw [hsum_reindex]
        have hterm_ge : ∀ i ∈ range (j + 1),
            CoeffLE
              ((((Ppoly (i + 1) : PowerSeries ℝ) * (Ppoly (j + 1 - i) : PowerSeries ℝ)) *
                expPS ((j + 2 : ℕ) : ℝ) * invOneSubSucc (3 * j + 3)).subst T)
              (U_ps (i + 1) * U_ps (j + 1 - i)) := by
          intro i hi
          have hi' := Finset.mem_range.mp hi
          have hia := ih (i + 1) (by omega) (by omega)
          have hib := ih (j + 1 - i) (by omega) (by omega)
          have hnn_a : CoeffNonneg (((Ppoly (i + 1) : PowerSeries ℝ) * expPS ((i + 1 : ℕ) : ℝ) *
              invOneSubSucc (3 * (i + 1) - 2)).subst T) :=
            (((Ppoly_coe_nonneg _).mul (expPS_nonneg (by positivity))).mul
              (invOneSubSucc_nonneg _)).subst T_coeff_nonneg T_constantCoeff
          have hnn_b : CoeffNonneg (((Ppoly (j + 1 - i) : PowerSeries ℝ) * expPS ((j + 1 - i : ℕ) : ℝ) *
              invOneSubSucc (3 * (j + 1 - i) - 2)).subst T) :=
            (((Ppoly_coe_nonneg _).mul (expPS_nonneg (by positivity))).mul
              (invOneSubSucc_nonneg _)).subst T_coeff_nonneg T_constantCoeff
          have hmul := hia.mul hnn_a hnn_b hib
          refine CoeffLE.trans ?_ hmul
          intro n; apply le_of_eq; congr 1
          simp only [PowerSeries.subst_mul T_hasSubst]
          have hexp : (expPS ((j + 2 : ℕ) : ℝ)).subst T =
              (expPS ((i + 1 : ℕ) : ℝ)).subst T * (expPS ((j + 1 - i : ℕ) : ℝ)).subst T := by
            rw [← PowerSeries.subst_mul T_hasSubst, ← expPS_add]; congr 2
            exact_mod_cast (by omega : j + 2 = (i + 1) + (j + 1 - i))
          have hinv : (invOneSubSucc (3 * j + 3)).subst T =
              (invOneSubSucc (3 * (i + 1) - 2)).subst T *
                (invOneSubSucc (3 * (j + 1 - i) - 2)).subst T := by
            rw [← PowerSeries.subst_mul T_hasSubst, invOneSubSucc_mul]; congr 2; omega
          rw [hexp, hinv]; ring
        have hsum := CoeffLE.sum (range (j + 1)) _ _ hterm_ge
        have hmul := hsum.mul_left (CoeffNonneg.C (by norm_num : (0 : ℝ) ≤ 1 / 2))
        refine CoeffLE.trans ?_ hmul
        intro n; apply le_of_eq; congr 1
        have hC : PowerSeries.subst T (PowerSeries.C (1 / 2 : ℝ)) = PowerSeries.C (1 / 2 : ℝ) :=
          PowerSeries.subst_C _
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, subst_sum T_hasSubst, Finset.mul_sum]
        apply Finset.sum_congr rfl; intro i _
        simp only [PowerSeries.subst_mul T_hasSubst, hC]; ring
      have hSR := (hDU1_ge.trans hS_ge).add hR_ge
      have hpre_nn : CoeffNonneg ((invOneSubSucc 0).subst T * T) :=
        ((invOneSubSucc_nonneg 0).subst T_coeff_nonneg T_constantCoeff).mul T_coeff_nonneg
      rw [hU]
      refine CoeffLE.trans ?_ (hSR.mul_left hpre_nn)
      intro n; apply le_of_eq; congr 1
      rw [Ppoly_eq_succ_succ]
      have hcoe_sum : ((∑ i ∈ range (j + 1), Polynomial.X * Ppoly (i + 1) * Ppoly (j + 1 - i) : Polynomial ℝ) : PowerSeries ℝ) =
          ∑ i ∈ range (j + 1), PowerSeries.X * (Ppoly (i + 1) : PowerSeries ℝ) * (Ppoly (j + 1 - i) : PowerSeries ℝ) := by
        rw [coe_poly_sum]
        apply Finset.sum_congr rfl; intro i _; simp [Polynomial.coe_mul, Polynomial.coe_X]
      have hsub_sum : PowerSeries.subst T
          (∑ i ∈ range (j + 1), PowerSeries.X * (Ppoly (i + 1) : PowerSeries ℝ) * (Ppoly (j + 1 - i) : PowerSeries ℝ)) =
          ∑ i ∈ range (j + 1), T * PowerSeries.subst T (Ppoly (i + 1) : PowerSeries ℝ) *
            PowerSeries.subst T (Ppoly (j + 1 - i) : PowerSeries ℝ) := by
        rw [subst_sum T_hasSubst]
        apply Finset.sum_congr rfl; intro i _
        rw [PowerSeries.subst_mul T_hasSubst, PowerSeries.subst_mul T_hasSubst,
          PowerSeries.subst_X T_hasSubst]
      have hsub_sum2 : PowerSeries.subst T
          (∑ i ∈ range (j + 1), (Ppoly (i + 1) : PowerSeries ℝ) * (Ppoly (j + 1 - i) : PowerSeries ℝ)) =
          ∑ i ∈ range (j + 1), PowerSeries.subst T (Ppoly (i + 1) : PowerSeries ℝ) *
            PowerSeries.subst T (Ppoly (j + 1 - i) : PowerSeries ℝ) := by
        rw [subst_sum T_hasSubst]
        apply Finset.sum_congr rfl; intro i _
        rw [PowerSeries.subst_mul T_hasSubst]
      have hC1 : PowerSeries.subst T (PowerSeries.C (3 * (j + 2 : ℝ) - 4)) =
          PowerSeries.C (3 * (j + 2 : ℝ) - 4) := PowerSeries.subst_C _
      have hC2 : PowerSeries.subst T (PowerSeries.C (1 / 2 : ℝ)) = PowerSeries.C (1 / 2 : ℝ) :=
        PowerSeries.subst_C _
      simp only [Polynomial.coe_add, Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X,
        hcoe_sum, PowerSeries.subst_add T_hasSubst, PowerSeries.subst_mul T_hasSubst,
        PowerSeries.subst_X T_hasSubst, hC1, hC2, hsub_sum, hsub_sum2]
      have hinv : (invOneSubSucc (3 * (j + 2) - 2)).subst T =
          (invOneSubSucc 0).subst T * (invOneSubSucc (3 * j + 3)).subst T := by
        rw [← PowerSeries.subst_mul T_hasSubst, invOneSubSucc_mul]; congr 2; omega
      rw [hinv]
      simp only [Finset.mul_sum, Finset.sum_mul, add_mul, mul_add]
      congr 1
      · ring
      · apply Finset.sum_congr rfl; intro i _; ring

lemma E_ps_mul_nat (n : ℕ) (hn : 1 ≤ n) :
    PowerSeries.C (n : ℝ) * E_ps n =
      ∑ k ∈ Icc 1 n, PowerSeries.C (k : ℝ) * W_ps k * E_ps (n - k) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨_, _, hE⟩ := UWE_succ m
  rw [hE, mul_add]
  unfold R_term
  simp only [Nat.add_sub_cancel]
  rw [← mul_assoc, ← map_mul, mul_inv_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0),
    map_one, one_mul]
  have hunion : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
    ext k; simp only [mem_Icc, mem_insert]; omega
  have hnot : m + 1 ∉ Icc 1 m := by simp only [mem_Icc]; omega
  rw [hunion, Finset.sum_insert hnot, Nat.sub_self, E_ps_zero, mul_one]

lemma deriv_E_ps (n : ℕ) :
    PowerSeries.derivative ℝ (E_ps n) =
      ∑ k ∈ Icc 1 n, PowerSeries.derivative ℝ (W_ps k) * E_ps (n - k) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero => simp [E_ps_zero]
    | succ m =>
      have h1 := congrArg (PowerSeries.derivative ℝ) (E_ps_mul_nat (m + 1) (by omega))
      rw [Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero, smul_eq_mul,
        map_sum] at h1
      have hsum : ∑ k ∈ Icc 1 (m + 1),
            PowerSeries.derivative ℝ (PowerSeries.C (k : ℝ) * W_ps k * E_ps (m + 1 - k)) =
          ∑ k ∈ Icc 1 (m + 1), PowerSeries.C (k : ℝ) * PowerSeries.derivative ℝ (W_ps k) * E_ps (m + 1 - k) +
          ∑ k ∈ Icc 1 (m + 1), PowerSeries.C (k : ℝ) * W_ps k * PowerSeries.derivative ℝ (E_ps (m + 1 - k)) := by
        rw [← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro k _
        rw [Derivation.leibniz, Derivation.leibniz, PowerSeries.derivative_C, smul_zero, add_zero,
          smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring
      rw [hsum] at h1
      have hsecond : ∑ k ∈ Icc 1 (m + 1),
            PowerSeries.C (k : ℝ) * W_ps k * PowerSeries.derivative ℝ (E_ps (m + 1 - k)) =
          ∑ i ∈ Icc 1 (m + 1),
            PowerSeries.C (((m + 1 - i : ℕ) : ℝ)) * PowerSeries.derivative ℝ (W_ps i) * E_ps (m + 1 - i) := by
        have hstep : ∑ k ∈ Icc 1 (m + 1),
              PowerSeries.C (k : ℝ) * W_ps k * PowerSeries.derivative ℝ (E_ps (m + 1 - k)) =
            ∑ k ∈ Icc 1 (m + 1), ∑ i ∈ Icc 1 (m + 1 - k),
              PowerSeries.C (k : ℝ) * W_ps k * (PowerSeries.derivative ℝ (W_ps i) * E_ps (m + 1 - k - i)) := by
          apply Finset.sum_congr rfl; intro k hk
          have hk' := Finset.mem_Icc.mp hk
          rw [ih (m + 1 - k) (by omega), Finset.mul_sum]
        rw [hstep]
        have hswap : (∑ k ∈ Icc 1 (m + 1), ∑ i ∈ Icc 1 (m + 1 - k),
              PowerSeries.C (k : ℝ) * W_ps k * (PowerSeries.derivative ℝ (W_ps i) * E_ps (m + 1 - k - i))) =
            ∑ i ∈ Icc 1 (m + 1), ∑ k ∈ Icc 1 (m + 1 - i),
              PowerSeries.derivative ℝ (W_ps i) * (PowerSeries.C (k : ℝ) * W_ps k * E_ps (m + 1 - i - k)) := by
          trans ∑ p ∈ (Icc 1 (m + 1)).sigma (fun k => Icc 1 (m + 1 - k)),
              PowerSeries.C (p.1 : ℝ) * W_ps p.1 * (PowerSeries.derivative ℝ (W_ps p.2) * E_ps (m + 1 - p.1 - p.2))
          · rw [Finset.sum_sigma]
          trans ∑ q ∈ (Icc 1 (m + 1)).sigma (fun i => Icc 1 (m + 1 - i)),
              PowerSeries.derivative ℝ (W_ps q.1) * (PowerSeries.C (q.2 : ℝ) * W_ps q.2 * E_ps (m + 1 - q.1 - q.2))
          · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1⟩) ?_ ?_ ?_ ?_
            · intro p hp; simp only [mem_sigma, mem_Icc] at hp ⊢; omega
            · intro p1 _ p2 _ h; cases p1; cases p2; simp only [Sigma.mk.injEq] at h; rcases h with ⟨rfl, rfl⟩; rfl
            · intro q hq; rcases q with ⟨i, k⟩
              simp only [mem_sigma, mem_Icc] at hq
              refine ⟨⟨k, i⟩, ?_, rfl⟩
              simp only [mem_sigma, mem_Icc]; omega
            · intro p _; simp only [show m + 1 - p.1 - p.2 = m + 1 - p.2 - p.1 by omega]; ring
          · rw [Finset.sum_sigma]
        rw [hswap]
        apply Finset.sum_congr rfl; intro i hi
        have hi' := Finset.mem_Icc.mp hi
        rw [← Finset.mul_sum]
        by_cases heq : i = m + 1
        · subst heq; simp
        · rw [← E_ps_mul_nat (m + 1 - i) (by omega)]; ring
      rw [hsecond, ← Finset.sum_add_distrib] at h1
      have hcomb : ∑ k ∈ Icc 1 (m + 1),
            (PowerSeries.C (k : ℝ) * PowerSeries.derivative ℝ (W_ps k) * E_ps (m + 1 - k) +
              PowerSeries.C ((m + 1 - k : ℕ) : ℝ) * PowerSeries.derivative ℝ (W_ps k) * E_ps (m + 1 - k)) =
          PowerSeries.C ((m + 1 : ℕ) : ℝ) *
            ∑ k ∈ Icc 1 (m + 1), PowerSeries.derivative ℝ (W_ps k) * E_ps (m + 1 - k) := by
        rw [Finset.mul_sum]
        apply Finset.sum_congr rfl; intro k hk
        have hk' := Finset.mem_Icc.mp hk
        have hc : PowerSeries.C (k : ℝ) + PowerSeries.C ((m + 1 - k : ℕ) : ℝ) =
            PowerSeries.C ((m + 1 : ℕ) : ℝ) := by
          rw [← map_add]; congr 1; exact_mod_cast (by omega : k + (m + 1 - k) = m + 1)
        linear_combination (PowerSeries.derivative ℝ (W_ps k) * E_ps (m + 1 - k)) * hc
      rw [hcomb] at h1
      have hmul := congrArg (PowerSeries.C (((m + 1 : ℕ) : ℝ)⁻¹) * ·) h1
      simp only [← mul_assoc, ← map_mul, inv_mul_cancel₀ (by positivity : ((m + 1 : ℕ) : ℝ) ≠ 0),
        map_one, one_mul] at hmul
      exact hmul

noncomputable def Q_ps (n : ℕ) : PowerSeries ℝ := (expPS 1).subst T * E_ps n

lemma U_ps_eq_X_mul_Q_ps (n : ℕ) : U_ps n = PowerSeries.X * Q_ps n := by
  unfold Q_ps; rw [← mul_assoc, ← T_eq_X_mul_exp, U_ps_eq_T_mul_E_ps]

lemma Q_ps_zero_coeff_zero : (Q_ps 0).coeff 0 = 1 := by
  unfold Q_ps; rw [E_ps_zero, mul_one, PowerSeries.coeff_subst' T_hasSubst]
  rw [finsum_eq_single _ 0]
  · simp [coeff_expPS]
  · intro d hd
    obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr T_constantCoeff
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hd
    rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
    simp

lemma deriv_Q_ps (n : ℕ) :
    PowerSeries.derivative ℝ (Q_ps n) =
      ∑ k ∈ range (n + 1), PowerSeries.derivative ℝ (W_ps k) * Q_ps (n - k) := by
  unfold Q_ps
  rw [Derivation.leibniz, PowerSeries.derivative_subst T_hasSubst, derivative_expPS,
    PowerSeries.subst_mul T_hasSubst, PowerSeries.subst_C, map_one, one_mul,
    deriv_E_ps, smul_eq_mul, smul_eq_mul]
  rw [Finset.sum_range_succ']
  simp only [Nat.sub_zero, W_ps_zero]
  rw [Finset.mul_sum]
  have hshift : ∑ k ∈ range n, PowerSeries.derivative ℝ (W_ps (k + 1)) * ((expPS 1).subst T * E_ps (n - (k + 1))) =
      ∑ k ∈ Icc 1 n, (expPS 1).subst T * (PowerSeries.derivative ℝ (W_ps k) * E_ps (n - k)) := by
    refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
    · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
    · intro k1 _ k2 _ h; omega
    · intro j hj; simp only [mem_Icc] at hj
      exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
    · intro k _; ring
  rw [hshift]; ring

lemma euler_Q_ps (n : ℕ) :
    PowerSeries.X * PowerSeries.derivative ℝ (Q_ps n) + PowerSeries.C (n : ℝ) * Q_ps n =
      ∑ k ∈ range (n + 1),
        (PowerSeries.X * PowerSeries.derivative ℝ (W_ps k) + PowerSeries.C (k : ℝ) * W_ps k) *
          Q_ps (n - k) := by
  rw [deriv_Q_ps, Finset.mul_sum]
  have hnQ : PowerSeries.C (n : ℝ) * Q_ps n =
      ∑ k ∈ range (n + 1), PowerSeries.C (k : ℝ) * W_ps k * Q_ps (n - k) := by
    cases n with
    | zero => simp
    | succ m =>
      unfold Q_ps
      have h := congrArg ((expPS 1).subst T * ·) (E_ps_mul_nat (m + 1) (by omega))
      rw [Finset.mul_sum] at h
      rw [show PowerSeries.C ((m + 1 : ℕ) : ℝ) * ((expPS 1).subst T * E_ps (m + 1)) =
        (expPS 1).subst T * (PowerSeries.C ((m + 1 : ℕ) : ℝ) * E_ps (m + 1)) by ring, h]
      rw [Finset.sum_range_succ']
      simp only [Nat.cast_zero, map_zero, zero_mul, add_zero]
      refine Finset.sum_bij (fun k _ => k - 1) ?_ ?_ ?_ ?_
      · intro k hk; simp only [mem_Icc, mem_range] at hk ⊢; omega
      · intro k1 hk1 k2 hk2 h; simp only [mem_Icc] at hk1 hk2; omega
      · intro j hj; simp only [mem_range] at hj
        exact ⟨j + 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
      · intro k hk; simp only [mem_Icc] at hk
        rw [show k - 1 + 1 = k by omega]; ring
  rw [hnQ, ← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl; intro k _; ring

noncomputable def diag (y : ℝ) (F : ℕ → PowerSeries ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun k => ∑ n ∈ range (k + 1), y ^ (k - n) * (F n).coeff (k - n)

lemma coeff_diag (y : ℝ) (F : ℕ → PowerSeries ℝ) (k : ℕ) :
    (diag y F).coeff k = ∑ n ∈ range (k + 1), y ^ (k - n) * (F n).coeff (k - n) := by
  simp [diag]

lemma diag_cauchy (y : ℝ) (F G : ℕ → PowerSeries ℝ) (k : ℕ) :
    (diag y (fun n => ∑ i ∈ range (n + 1), F i * G (n - i))).coeff k =
      (diag y F * diag y G).coeff k := by
  rw [coeff_diag, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [coeff_diag, map_sum, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  let S1 := ((range (k + 1)).sigma fun n => (range (n + 1)).sigma fun _ => range (k - n + 1))
  let S2 := ((range (k + 1)).sigma fun p => (range (p + 1)).sigma fun _ => range (k - p + 1))
  have hlhs : (∑ n ∈ range (k + 1), ∑ i ∈ range (n + 1), ∑ a ∈ range (k - n + 1),
        y ^ (k - n) * ((F i).coeff a * (G (n - i)).coeff (k - n - a))) =
      ∑ x ∈ S1, y ^ (k - x.1) * ((F x.2.1).coeff x.2.2 * (G (x.1 - x.2.1)).coeff (k - x.1 - x.2.2)) := by
    simp only [S1, Finset.sum_sigma]
  have hrhs : (∑ p ∈ range (k + 1), ∑ j ∈ range (k - p + 1), ∑ i ∈ range (p + 1),
        y ^ (p - i) * (F i).coeff (p - i) * (y ^ (k - p - j) * (G j).coeff (k - p - j))) =
      ∑ x ∈ S2, y ^ (x.1 - x.2.1) * (F x.2.1).coeff (x.1 - x.2.1) *
        (y ^ (k - x.1 - x.2.2) * (G x.2.2).coeff (k - x.1 - x.2.2)) := by
    have hsw : ∀ p ∈ range (k + 1),
        (∑ j ∈ range (k - p + 1), ∑ i ∈ range (p + 1),
          y ^ (p - i) * (F i).coeff (p - i) * (y ^ (k - p - j) * (G j).coeff (k - p - j))) =
        ∑ i ∈ range (p + 1), ∑ j ∈ range (k - p + 1),
          y ^ (p - i) * (F i).coeff (p - i) * (y ^ (k - p - j) * (G j).coeff (k - p - j)) := by
      intro p _; exact Finset.sum_comm
    rw [Finset.sum_congr rfl hsw]
    simp only [S2, Finset.sum_sigma]
  rw [Nat.succ_eq_add_one, hlhs, hrhs]
  refine Finset.sum_bij (fun x _ => ⟨x.2.1 + x.2.2, ⟨x.2.1, x.1 - x.2.1⟩⟩) ?_ ?_ ?_ ?_
  · intro x hx
    simp only [S1, S2, mem_sigma, mem_range] at hx ⊢
    omega
  · intro x1 hx1 x2 hx2 h
    simp only [S1, mem_sigma, mem_range] at hx1 hx2
    rcases x1 with ⟨n1, ⟨i1, a1⟩⟩
    rcases x2 with ⟨n2, ⟨i2, a2⟩⟩
    dsimp only at h hx1 hx2
    simp only [Sigma.mk.injEq, heq_eq_eq] at h
    obtain ⟨h1, h2, h3⟩ := h
    have hi : i1 = i2 := h2
    have ha : a1 = a2 := by omega
    have hn : n1 = n2 := by omega
    subst hi; subst ha; subst hn; rfl
  · intro z hz
    simp only [S2, mem_sigma, mem_range] at hz
    rcases z with ⟨p, ⟨i, j⟩⟩
    dsimp only at hz
    refine ⟨⟨i + j, ⟨i, p - i⟩⟩, ?_, ?_⟩
    · simp only [S1, mem_sigma, mem_range]; omega
    · simp only [Sigma.mk.injEq, heq_eq_eq]; exact ⟨by omega, trivial, by omega⟩
  · intro x hx
    simp only [S1, mem_sigma, mem_range] at hx
    rcases x with ⟨n, i, a⟩
    dsimp only at hx ⊢
    have h1 : i + a - i = a := by omega
    have h2 : k - (i + a) - (n - i) = k - n - a := by omega
    have hpow : y ^ (k - n) = y ^ a * y ^ (k - n - a) := by
      rw [← pow_add, show a + (k - n - a) = k - n by omega]
    rw [h1, h2, hpow]; ring

lemma coeff_diag_euler (y : ℝ) (F : ℕ → PowerSeries ℝ) (k : ℕ) :
    (diag y (fun n => PowerSeries.X * PowerSeries.derivative ℝ (F n) + PowerSeries.C (n : ℝ) * F n)).coeff k =
      (k : ℝ) * (diag y F).coeff k := by
  rw [coeff_diag, coeff_diag, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [map_add, PowerSeries.coeff_C_mul]
  have hXD : (PowerSeries.X * PowerSeries.derivative ℝ (F n)).coeff (k - n) =
      ((k - n : ℕ) : ℝ) * (F n).coeff (k - n) := by
    cases hkn : k - n with
    | zero => simp [PowerSeries.coeff_zero_X_mul]
    | succ d =>
      rw [PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative]
      push_cast; ring
  rw [hXD]
  have hcast : ((k - n : ℕ) : ℝ) + (n : ℝ) = (k : ℝ) := by
    exact_mod_cast (by omega : k - n + n = k)
  linear_combination (y ^ (k - n) * (F n).coeff (k - n)) * hcast

lemma coeff_iter_deriv (f : PowerSeries ℝ) (a m : ℕ) :
    ((PowerSeries.derivative ℝ)^[a] f).coeff m =
      (((m + a).factorial : ℝ) / (m.factorial : ℝ)) * f.coeff (m + a) := by
  induction a generalizing m with
  | zero =>
    simp [div_self (by positivity : (m.factorial : ℝ) ≠ 0)]
  | succ a ih =>
    rw [Function.iterate_succ_apply', PowerSeries.coeff_derivative, ih (m + 1),
      show m + 1 + a = m + (a + 1) by omega, Nat.factorial_succ m, Nat.cast_mul]
    have h1 : (m.factorial : ℝ) ≠ 0 := by positivity
    have h2 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    field_simp; push_cast; ring

lemma diag_W_eq_diag_U_succ (y : ℝ) (k : ℕ) :
    (diag y W_ps).coeff k = (diag (y + 1) U_ps).coeff k := by
  rw [coeff_diag, coeff_diag]
  have hW_exp : ∀ n, W_ps n = ∑ j ∈ range (n + 1),
      PowerSeries.C (((n - j).factorial : ℝ)⁻¹) * (PowerSeries.derivative ℝ)^[n - j] (U_ps j) := by
    intro n
    cases n with
    | zero => simp [W_ps_zero, U_ps_zero]
    | succ m =>
      obtain ⟨_, hW, _⟩ := UWE_succ m
      rw [hW, Finset.sum_range_succ, Nat.sub_self, Nat.factorial_zero, Nat.cast_one, inv_one,
        map_one, one_mul, Function.iterate_zero_apply, add_comm]
      rfl
  simp_rw [hW_exp, map_sum, PowerSeries.coeff_C_mul, coeff_iter_deriv, Finset.mul_sum]
  have hswap : (∑ n ∈ range (k + 1), ∑ j ∈ range (n + 1),
        y ^ (k - n) * (((n - j).factorial : ℝ)⁻¹ *
          ((((k - n + (n - j)).factorial : ℝ) / ((k - n).factorial : ℝ)) * (U_ps j).coeff (k - n + (n - j))))) =
      ∑ j ∈ range (k + 1), ∑ a ∈ range (k - j + 1),
        y ^ (k - j - a) * ((a.factorial : ℝ)⁻¹ *
          ((((k - j).factorial : ℝ) / ((k - j - a).factorial : ℝ)) * (U_ps j).coeff (k - j))) := by
    trans ∑ p ∈ (range (k + 1)).sigma (fun n => range (n + 1)),
        y ^ (k - p.1) * (((p.1 - p.2).factorial : ℝ)⁻¹ *
          ((((k - p.1 + (p.1 - p.2)).factorial : ℝ) / ((k - p.1).factorial : ℝ)) * (U_ps p.2).coeff (k - p.1 + (p.1 - p.2))))
    · rw [Finset.sum_sigma]
    trans ∑ q ∈ (range (k + 1)).sigma (fun j => range (k - j + 1)),
        y ^ (k - q.1 - q.2) * ((q.2.factorial : ℝ)⁻¹ *
          ((((k - q.1).factorial : ℝ) / ((k - q.1 - q.2).factorial : ℝ)) * (U_ps q.1).coeff (k - q.1)))
    · refine Finset.sum_bij (fun p _ => ⟨p.2, p.1 - p.2⟩) ?_ ?_ ?_ ?_
      · intro p hp; simp only [mem_sigma, mem_range] at hp ⊢; omega
      · intro p1 hp1 p2 hp2 h; simp only [mem_sigma, mem_range] at hp1 hp2
        rcases p1 with ⟨n1, j1⟩; rcases p2 with ⟨n2, j2⟩
        dsimp only at h hp1 hp2
        simp only [Sigma.mk.injEq, heq_eq_eq] at h
        obtain ⟨rfl, ha⟩ := h
        have : n1 = n2 := by omega
        subst this; rfl
      · intro q hq; simp only [mem_sigma, mem_range] at hq
        rcases q with ⟨j, a⟩; dsimp only at hq ⊢
        refine ⟨⟨j + a, j⟩, ?_, ?_⟩
        · simp only [mem_sigma, mem_range]; omega
        · simp only [Sigma.mk.injEq, heq_eq_eq]; exact ⟨trivial, by omega⟩
      · intro p hp; simp only [mem_sigma, mem_range] at hp
        have h2 : k - p.1 + (p.1 - p.2) = k - p.2 := by omega
        have h1 : k - p.1 = k - p.2 - (p.1 - p.2) := by omega
        rw [h2, h1]
    · rw [Finset.sum_sigma]
  rw [hswap]
  apply Finset.sum_congr rfl; intro j hj
  have hj' : j ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
  rw [add_pow, Finset.sum_mul]
  rw [← Finset.sum_range_reflect]
  apply Finset.sum_congr rfl; intro a ha
  have ha' : a ≤ k - j := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hch : ((k - j).choose a : ℝ) * (a.factorial : ℝ) * ((k - j - a).factorial : ℝ) =
      ((k - j).factorial : ℝ) := by
    exact_mod_cast Nat.choose_mul_factorial_mul_factorial ha'
  have h1 : k - j + 1 - 1 - a = k - j - a := by omega
  have h2 : k - j - (k - j - a) = a := by omega
  rw [h1, h2, one_pow, mul_one]
  have hfa : (a.factorial : ℝ) ≠ 0 := by positivity
  have hfka : ((k - j - a).factorial : ℝ) ≠ 0 := by positivity
  field_simp; rw [← hch]; ring

lemma diag_Q_recur (y : ℝ) (k : ℕ) :
    (k : ℝ) * (diag y Q_ps).coeff k =
      ∑ m ∈ range (k + 1), (m : ℝ) * (diag (y + 1) U_ps).coeff m * (diag y Q_ps).coeff (k - m) := by
  rw [← coeff_diag_euler y Q_ps k]
  have heq : (fun n => PowerSeries.X * PowerSeries.derivative ℝ (Q_ps n) + PowerSeries.C (n : ℝ) * Q_ps n) =
      (fun n => ∑ i ∈ range (n + 1),
        (PowerSeries.X * PowerSeries.derivative ℝ (W_ps i) + PowerSeries.C (i : ℝ) * W_ps i) * Q_ps (n - i)) := by
    funext n; exact euler_Q_ps n
  rw [heq, diag_cauchy, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply Finset.sum_congr rfl; intro m _
  rw [coeff_diag_euler y W_ps m, diag_W_eq_diag_U_succ y m]

lemma diag_U_succ (y : ℝ) (k : ℕ) :
    (diag y U_ps).coeff (k + 1) = y * (diag y Q_ps).coeff k := by
  rw [coeff_diag, coeff_diag, Finset.sum_range_succ, Nat.sub_self, U_ps_coeff_zero, mul_zero,
    add_zero, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro n hn
  have hn' : n ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hn)
  rw [U_ps_eq_X_mul_Q_ps, show k + 1 - n = (k - n) + 1 by omega,
    PowerSeries.coeff_succ_X_mul, pow_succ]; ring

noncomputable def expTruncR (d : ℕ) (p : Polynomial ℝ) : Polynomial ℝ :=
  ∑ j ∈ Finset.range (d + 1), ((j.factorial : ℝ)⁻¹ • (p ^ j))

noncomputable def bR : ℕ → ℕ → ℝ
  | 0, _ => 0
  | r + 1, y =>
    let p : Polynomial ℝ := ∑ j ∈ (range (r + 1)).attach, Polynomial.C (bR j.1 (y + 1)) * Polynomial.X ^ j.1
    (y : ℝ) * (expTruncR r p).coeff r
termination_by m _ => m
decreasing_by
  have := Finset.mem_range.mp j.2; omega

lemma deriv_expTruncR (N : ℕ) (g : Polynomial ℝ) :
    Polynomial.derivative (expTruncR (N + 1) g) = Polynomial.derivative g * expTruncR N g := by
  unfold expTruncR
  rw [Finset.sum_range_succ', map_add]
  simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, inv_one, one_smul,
    Polynomial.derivative_one, add_zero]
  rw [map_sum, Finset.mul_sum]
  apply Finset.sum_congr rfl; intro i _
  rw [Polynomial.derivative_smul, Polynomial.derivative_pow_succ, ← Polynomial.C_mul',
    ← Polynomial.C_mul', Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one,
    mul_inv, map_mul]
  have h : Polynomial.C ((i : ℝ) + 1)⁻¹ * Polynomial.C ((i : ℝ) + 1) = (1 : Polynomial ℝ) := by
    rw [← map_mul, inv_mul_cancel₀ (by positivity), map_one]
  linear_combination (norm := ring)
    (Polynomial.C (i.factorial : ℝ)⁻¹ * g ^ i * Polynomial.derivative g) * h

lemma expTruncR_coeff_recur (N : ℕ) (p : Polynomial ℝ) (hp0 : p.coeff 0 = 0)
    (k : ℕ) (hk : k ≤ N) :
    (k : ℝ) * (expTruncR N p).coeff k =
      ∑ m ∈ range (k + 1), (m : ℝ) * p.coeff m * (expTruncR N p).coeff (k - m) := by
  cases k with
  | zero => simp
  | succ r =>
    have hd : (Polynomial.derivative (expTruncR N p)).coeff r =
        (Polynomial.derivative p * expTruncR N p).coeff r := by
      cases N with
      | zero => omega
      | succ M =>
        rw [deriv_expTruncR]
        have hsplit : expTruncR (M + 1) p =
            expTruncR M p + (((M + 1).factorial : ℝ)⁻¹ • p ^ (M + 1)) := by
          unfold expTruncR; rw [Finset.sum_range_succ]
        rw [hsplit, mul_add, Polynomial.coeff_add]
        obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp0
        have hz : (Polynomial.derivative p * (((M + 1).factorial : ℝ)⁻¹ • p ^ (M + 1))).coeff r = 0 := by
          rw [← Polynomial.C_mul', hq, mul_pow]
          have : Polynomial.derivative (Polynomial.X * q) *
              (Polynomial.C (((M + 1).factorial : ℝ)⁻¹) * (Polynomial.X ^ (M + 1) * q ^ (M + 1))) =
              Polynomial.X ^ (M + 1) * (Polynomial.derivative (Polynomial.X * q) *
                Polynomial.C (((M + 1).factorial : ℝ)⁻¹) * q ^ (M + 1)) := by ring
          rw [this, Polynomial.coeff_X_pow_mul']
          simp [not_le.mpr (by omega : r < M + 1)]
        rw [hz, add_zero]
    rw [Polynomial.coeff_derivative] at hd
    rw [show ((r + 1 : ℕ) : ℝ) = (r : ℝ) + 1 by push_cast; ring, mul_comm, hd]
    rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Nat.succ_eq_add_one]
    conv_rhs => rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul, add_zero]
    apply Finset.sum_congr rfl; intro j _
    rw [Polynomial.coeff_derivative, show r + 1 - (j + 1) = r - j by omega]
    push_cast; ring

lemma expTruncR_coeff_zero (N : ℕ) (p : Polynomial ℝ) (hp0 : p.coeff 0 = 0) :
    (expTruncR N p).coeff 0 = 1 := by
  unfold expTruncR
  rw [Polynomial.finset_sum_coeff, Finset.sum_eq_single 0]
  · simp
  · intro j _ hj
    rw [Polynomial.coeff_smul, smul_eq_mul]
    obtain ⟨q, hq⟩ := Polynomial.X_dvd_iff.mpr hp0
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj
    rw [hq, mul_pow, Polynomial.coeff_X_pow_mul']
    simp
  · intro hnot; exact (hnot (Finset.mem_range.mpr (Nat.zero_lt_succ N))).elim

theorem bR_eq_diag_U (m : ℕ) : ∀ y : ℕ, bR m y = (diag (y : ℝ) U_ps).coeff m := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y
    cases m with
    | zero => simp [bR, coeff_diag, U_ps_coeff_zero]
    | succ r =>
      rw [bR, Finset.sum_attach (range (r + 1)) (fun j => Polynomial.C (bR j (y + 1)) * Polynomial.X ^ j),
        diag_U_succ]
      congr 1
      let p : Polynomial ℝ := ∑ j ∈ range (r + 1), Polynomial.C (bR j (y + 1)) * Polynomial.X ^ j
      have hp0 : p.coeff 0 = 0 := by
        simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        apply Finset.sum_eq_zero; intro j _; split_ifs with h
        · subst h; simp [bR]
        · simp
      have hp_coeff : ∀ j ≤ r, p.coeff j = (diag ((y : ℝ) + 1) U_ps).coeff j := by
        intro j hj
        simp only [p, Polynomial.finset_sum_coeff, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
        rw [Finset.sum_eq_single j]
        · simp only [↓reduceIte, mul_one]
          have := ih j (by omega) (y + 1)
          simpa [Nat.cast_add, Nat.cast_one] using this
        · intro i _ hne; simp [Ne.symm hne]
        · intro hnot; exfalso; exact hnot (Finset.mem_range.mpr (by omega))
      suffices ∀ k ≤ r, (expTruncR r p).coeff k = (diag (y : ℝ) Q_ps).coeff k from this r le_rfl
      intro k
      induction k using Nat.strong_induction_on with
      | h k ihk =>
        intro hk
        cases k with
        | zero =>
          rw [expTruncR_coeff_zero r p hp0, coeff_diag, Finset.sum_range_one]
          simp only [Nat.sub_zero, pow_zero, one_mul, Q_ps_zero_coeff_zero]
        | succ k' =>
          have h1 := expTruncR_coeff_recur r p hp0 (k' + 1) hk
          have h2 := diag_Q_recur (y : ℝ) (k' + 1)
          have hsum_eq :
              ∑ m ∈ range (k' + 2), (m : ℝ) * p.coeff m * (expTruncR r p).coeff (k' + 1 - m) =
              ∑ m ∈ range (k' + 2), (m : ℝ) * (diag ((y : ℝ) + 1) U_ps).coeff m *
                (diag (y : ℝ) Q_ps).coeff (k' + 1 - m) := by
            conv_lhs => rw [Finset.sum_range_succ']
            conv_rhs => rw [Finset.sum_range_succ']
            simp only [Nat.cast_zero, zero_mul, add_zero]
            apply Finset.sum_congr rfl; intro m hm
            have hm' : m + 1 ≤ k' + 1 := by have := Finset.mem_range.mp hm; omega
            rw [hp_coeff (m + 1) (by omega), ihk (k' + 1 - (m + 1)) (by omega) (by omega)]
          have hk_ne : ((k' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
          have heq : ((k' + 1 : ℕ) : ℝ) * (expTruncR r p).coeff (k' + 1) =
              ((k' + 1 : ℕ) : ℝ) * (diag (y : ℝ) Q_ps).coeff (k' + 1) := by
            rw [h1, hsum_eq, ← h2]
          exact mul_left_cancel₀ hk_ne heq

theorem bR_eq_sum_U (m y : ℕ) (hm : 1 ≤ m) :
    bR m y = ∑ j ∈ range m, (y : ℝ) ^ (m - j) * (U_ps j).coeff (m - j) := by
  rw [bR_eq_diag_U, coeff_diag, Finset.sum_range_succ, Nat.sub_self, U_ps_coeff_zero, mul_zero,
    add_zero]

noncomputable def Astar_num (s : ℕ) : ℝ :=
  PowerSeries.coeff s ((PowerSeries.X ^ 2 * invOneSubSucc 1).subst T)

lemma Astar_num_eq (s : ℕ) (hs : 1 ≤ s) :
    Astar_num s = (U_ps 1).coeff (s - 1) := by
  unfold Astar_num
  have hXU1 : PowerSeries.X * U_ps 1 = (PowerSeries.X ^ 2 * invOneSubSucc 1).subst T := by
    rw [U_ps_one_eq, PowerSeries.subst_mul T_hasSubst, PowerSeries.subst_mul T_hasSubst,
      PowerSeries.subst_X T_hasSubst, PowerSeries.subst_mul T_hasSubst,
      PowerSeries.subst_pow T_hasSubst, PowerSeries.subst_X T_hasSubst]
    have hXT : PowerSeries.X * (expPS 1).subst T = T := T_eq_X_mul_exp.symm
    calc PowerSeries.X * (T * (expPS 1).subst T * (invOneSubSucc 1).subst T)
        = (PowerSeries.X * (expPS 1).subst T) * T * (invOneSubSucc 1).subst T := by ring
      _ = T * T * (invOneSubSucc 1).subst T := by rw [hXT]
      _ = T ^ 2 * (invOneSubSucc 1).subst T := by ring
  rw [← hXU1]
  obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
  simp

theorem bR_ge_deg01 (s y : ℕ) (hs : 1 ≤ s) :
    T.coeff s * (y : ℝ) ^ s + Astar_num s * (y : ℝ) ^ (s - 1) ≤ bR s y := by
  rw [bR_eq_sum_U s y hs]
  cases s with
  | zero => omega
  | succ r =>
    cases r with
    | zero =>
      simp [Astar_num_eq 1 le_rfl, U_ps_coeff_zero, U_ps_zero, mul_comm]
    | succ r =>
      have h0 : 0 ∈ range (r + 2) := Finset.mem_range.mpr (by omega)
      have h1 : 1 ∈ range (r + 2) := Finset.mem_range.mpr (by omega)
      have hsub : ({0, 1} : Finset ℕ) ⊆ range (r + 2) := by
        intro x hx; simp only [mem_insert, mem_singleton] at hx
        rcases hx with rfl | rfl <;> assumption
      have hle := Finset.sum_le_sum_of_subset_of_nonneg
        (f := fun j => (y : ℝ) ^ (r + 2 - j) * (U_ps j).coeff (r + 2 - j)) hsub
        (fun j _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg y) _) ((UWE_nonneg j).1 _))
      rw [Finset.sum_pair (by norm_num : (0 : ℕ) ≠ 1)] at hle
      simp only [Nat.sub_zero, U_ps_zero, show r + 2 - 1 = r + 1 by omega] at hle
      rw [Astar_num_eq (r + 2) (by omega), show r + 2 - 1 = r + 1 by omega]
      linarith

end A096537LagrangeFull

namespace A096537GaussianFull

open Finset Filter Real MeasureTheory

lemma log_one_sub_ge {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1 / 2) :
    -(x + x ^ 2) ≤ Real.log (1 - x) := by
  let g : ℝ → ℝ := fun t => Real.log (1 - t) + t + t ^ 2
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2),
      HasDerivAt g (t * (1 - 2 * t) / (1 - t)) t := by
    intro t ht
    have hpos : 1 - t ≠ 0 := by linarith [ht.2]
    have h1 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t := by
      have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact ((Real.hasDerivAt_log hpos).comp t hs).congr_deriv (by ring)
    have h2 : HasDerivAt (fun u : ℝ => u ^ 2) (2 * t) t :=
      (hasDerivAt_pow 2 t).congr_deriv (by ring)
    exact ((h1.fun_add (hasDerivAt_id t)).fun_add h2).congr_deriv (by field_simp; ring)
  have hmono : MonotoneOn g (Set.Icc (0 : ℝ) (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht
      rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_nonneg (mul_nonneg ht.1.le (by linarith [ht.2])) (by linarith [ht.2])
  have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx1⟩ hx0
  simp only [g, sub_zero, Real.log_one, add_zero, zero_pow (by norm_num : 2 ≠ 0)] at this
  linarith

lemma pow_le_descFactorial_add (c i : ℕ) : i ^ c ≤ (c + i).descFactorial c := by
  induction c with
  | zero => simp
  | succ c ih =>
    rw [pow_succ, Nat.descFactorial_eq_prod_range, Finset.prod_range_succ']
    simp only [Nat.sub_zero]
    have hprod : i ^ c ≤ ∏ k ∈ range c, (c + 1 + i - (k + 1)) := by
      calc i ^ c ≤ (c + i).descFactorial c := ih
        _ = ∏ k ∈ range c, (c + i - k) := Nat.descFactorial_eq_prod_range (c + i) c
        _ = ∏ k ∈ range c, (c + 1 + i - (k + 1)) := by
            apply Finset.prod_congr rfl; intro k _; omega
    exact Nat.mul_le_mul hprod (by omega : i ≤ c + 1 + i)

lemma choose_ge_pow_div_fact (c i : ℕ) :
    (i : ℝ) ^ c / (c.factorial : ℝ) ≤ (Nat.choose (c + i) i : ℝ) := by
  have hfc : (0 : ℝ) < (c.factorial : ℝ) := by positivity
  rw [div_le_iff₀ hfc]
  have hnat : i ^ c ≤ Nat.choose (c + i) i * c.factorial := by
    rw [show Nat.choose (c + i) i = Nat.choose (c + i) c by
      have := Nat.choose_symm (n := c + i) (k := i) (by omega)
      rw [show c + i - i = c by omega] at this
      exact this.symm]
    rw [mul_comm, ← Nat.descFactorial_eq_factorial_mul_choose]
    exact pow_le_descFactorial_add c i
  exact_mod_cast hnat

lemma falling_ratio_lower {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m / 2) :
    Real.exp (-((d : ℝ) ^ 2 / (2 * (m : ℝ)) + (d : ℝ) ^ 3 / (m : ℝ) ^ 2)) ≤
      ∏ l ∈ range d, (1 - (l : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hterm_pos : ∀ l ∈ range d, 0 < 1 - (l : ℝ) / (m : ℝ) := by
    intro l hl
    have hl' : l < d := Finset.mem_range.mp hl
    have hle : (l : ℝ) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]
      have : 2 * l ≤ m := by omega
      have : 2 * (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    linarith
  rw [← Real.exp_log (Finset.prod_pos hterm_pos), Real.log_prod (fun l hl => (hterm_pos l hl).ne')]
  apply Real.exp_le_exp.mpr
  have hstep : ∑ l ∈ range d, -((l : ℝ) / (m : ℝ) + ((l : ℝ) / (m : ℝ)) ^ 2) ≤
      ∑ l ∈ range d, Real.log (1 - (l : ℝ) / (m : ℝ)) := by
    apply Finset.sum_le_sum; intro l hl
    have hl' : l < d := Finset.mem_range.mp hl
    have hle : (l : ℝ) / (m : ℝ) ≤ 1 / 2 := by
      rw [div_le_iff₀ hm_pos]
      have : 2 * l ≤ m := by omega
      have : 2 * (l : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
      linarith
    exact log_one_sub_ge (by positivity) hle
  refine le_trans ?_ hstep
  have hsum1 : ∑ l ∈ range d, (l : ℝ) ≤ (d : ℝ) ^ 2 / 2 := by
    have h2 : 2 * ∑ l ∈ range d, l = d * (d - 1) := by
      have := Finset.sum_range_id_mul_two d; linarith
    have h2r : 2 * ∑ l ∈ range d, (l : ℝ) ≤ (d : ℝ) ^ 2 := by
      have : d * (d - 1) ≤ d * d := Nat.mul_le_mul_left d (Nat.sub_le d 1)
      have hr : (2 * ∑ l ∈ range d, l : ℝ) ≤ (d * d : ℝ) := by exact_mod_cast h2.le.trans this
      push_cast at hr; linarith
    linarith
  have hsum2 : ∑ l ∈ range d, (l : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 := by
    calc ∑ l ∈ range d, (l : ℝ) ^ 2
        ≤ ∑ _l ∈ range d, (d : ℝ) ^ 2 := by
          apply Finset.sum_le_sum; intro l hl
          have : (l : ℝ) ≤ (d : ℝ) := by exact_mod_cast (Finset.mem_range.mp hl).le
          nlinarith
      _ = (d : ℝ) ^ 3 := by simp [pow_succ]; ring
  calc -((d : ℝ) ^ 2 / (2 * (m : ℝ)) + (d : ℝ) ^ 3 / (m : ℝ) ^ 2)
      = -((d : ℝ) ^ 2 / 2) / (m : ℝ) - (d : ℝ) ^ 3 / (m : ℝ) ^ 2 := by ring
    _ ≤ -(∑ l ∈ range d, (l : ℝ)) / (m : ℝ) -
          (∑ l ∈ range d, (l : ℝ) ^ 2) / (m : ℝ) ^ 2 := by
        have h1 : (∑ l ∈ range d, (l : ℝ)) / (m : ℝ) ≤ ((d : ℝ) ^ 2 / 2) / (m : ℝ) :=
          div_le_div_of_nonneg_right hsum1 hm_pos.le
        have h2 : (∑ l ∈ range d, (l : ℝ) ^ 2) / (m : ℝ) ^ 2 ≤ (d : ℝ) ^ 3 / (m : ℝ) ^ 2 :=
          div_le_div_of_nonneg_right hsum2 (sq_nonneg _)
        rw [neg_div, neg_div]; linarith
    _ = ∑ l ∈ range d, -((l : ℝ) / (m : ℝ) + ((l : ℝ) / (m : ℝ)) ^ 2) := by
        simp_rw [neg_add, div_pow, Finset.sum_add_distrib, Finset.sum_neg_distrib,
          ← Finset.sum_div]; ring

lemma prod_falling_eq_div_fact {m d : ℕ} (hm : 1 ≤ m) (hd : d ≤ m) :
    (m : ℝ) ^ (m - d) / ((m - d).factorial : ℝ) =
      ((m : ℝ) ^ m / (m.factorial : ℝ)) * ∏ l ∈ range d, (1 - (l : ℝ) / (m : ℝ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hprod : ∏ l ∈ range d, ((m : ℝ) - (l : ℝ)) =
      (m.factorial : ℝ) / ((m - d).factorial : ℝ) := by
    have hnat : m.descFactorial d = ∏ l ∈ range d, (m - l) := Nat.descFactorial_eq_prod_range m d
    have hmul : m.descFactorial d * (m - d).factorial = m.factorial := by
      have h1 := Nat.descFactorial_eq_factorial_mul_choose m d
      have h2 := Nat.choose_mul_factorial_mul_factorial hd
      rw [h1, mul_assoc, mul_comm (m.choose d) (m - d).factorial]
      rw [show d.factorial * ((m - d).factorial * m.choose d) =
        m.choose d * d.factorial * (m - d).factorial by ring, h2]
    have hf : ((m - d).factorial : ℝ) ≠ 0 := by positivity
    rw [eq_div_iff hf]
    have hcast : ((∏ l ∈ range d, (m - l) : ℕ) : ℝ) * ((m - d).factorial : ℝ) = (m.factorial : ℝ) := by
      exact_mod_cast (hnat ▸ hmul)
    rw [Nat.cast_prod] at hcast
    convert hcast using 2
    apply Finset.prod_congr rfl; intro l hl
    have : l ≤ m := by have := Finset.mem_range.mp hl; omega
    exact (Nat.cast_sub this).symm
  have hratio : ∏ l ∈ range d, (1 - (l : ℝ) / (m : ℝ)) =
      (∏ l ∈ range d, ((m : ℝ) - (l : ℝ))) / (m : ℝ) ^ d := by
    rw [show (m : ℝ) ^ d = ∏ _l ∈ range d, (m : ℝ) by simp, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl; intro l _; field_simp
  rw [hratio, hprod]
  have hpow : (m : ℝ) ^ m = (m : ℝ) ^ (m - d) * (m : ℝ) ^ d := by
    rw [← pow_add, show m - d + d = m by omega]
  rw [hpow]
  have hf1 : (m.factorial : ℝ) ≠ 0 := by positivity
  have hf2 : ((m - d).factorial : ℝ) ≠ 0 := by positivity
  have hpd : (m : ℝ) ^ d ≠ 0 := pow_ne_zero d hm_pos.ne'
  field_simp

lemma riemann_unimodal_lower {f : ℝ → ℝ} {p h : ℝ} {N : ℕ}
    (hp0 : 0 ≤ p) (hh : 0 < h) (hpN : p ≤ (N : ℝ) * h)
    (hcont : ContinuousOn f (Set.Icc 0 ((N : ℝ) * h)))
    (hnn : ∀ x, 0 ≤ x → 0 ≤ f x)
    (hmono : MonotoneOn f (Set.Icc 0 p))
    (hanti : AntitoneOn f (Set.Ici p)) :
    (∫ x in (0 : ℝ)..((N : ℝ) * h), f x) - h * f p ≤
      h * ∑ i ∈ range N, f ((i : ℝ) * h) := by
  have hsplit : (∫ x in (0 : ℝ)..((N : ℝ) * h), f x) =
      ∑ i ∈ range N, ∫ x in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f x := by
    have hfun : ∀ k : ℕ, k ≤ N →
        (∫ x in (0 : ℝ)..((k : ℝ) * h), f x) =
          ∑ i ∈ range k, ∫ x in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f x := by
      intro k
      induction k with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        rw [Finset.sum_range_succ, ← ih (by omega)]
        have hi1 : IntervalIntegrable f volume 0 ((k : ℝ) * h) :=
          (hcont.mono (by
            rw [Set.uIcc_of_le (by positivity)]
            exact Set.Icc_subset_Icc_right (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ N)) hh.le))).intervalIntegrable
        have hi2 : IntervalIntegrable f volume ((k : ℝ) * h) (((k + 1 : ℕ) : ℝ) * h) :=
          (hcont.mono (by
            rw [Set.uIcc_of_le (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hh.le)]
            exact Set.Icc_subset_Icc (by positivity)
              (mul_le_mul_of_nonneg_right (by exact_mod_cast hk) hh.le))).intervalIntegrable
        exact (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
    exact hfun N le_rfl
  rw [hsplit]
  have hcell : ∀ i ∈ range N, ∀ M : ℝ,
      (∀ x ∈ Set.Icc ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h), f x ≤ M) →
      (∫ x in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f x) ≤ h * M := by
    intro i hi M hM
    have hi' : i < N := Finset.mem_range.mp hi
    have hle : (i : ℝ) * h ≤ ((i + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ i + 1)) hh.le
    have hint : IntervalIntegrable f volume ((i : ℝ) * h) (((i + 1 : ℕ) : ℝ) * h) :=
      (hcont.mono (by
        rw [Set.uIcc_of_le hle]
        exact Set.Icc_subset_Icc (by positivity)
          (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i + 1 ≤ N)) hh.le))).intervalIntegrable
    have hbd := intervalIntegral.integral_mono_on hle hint intervalIntegrable_const hM
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    have hlen : ((i + 1 : ℕ) : ℝ) * h - (i : ℝ) * h = h := by push_cast; ring
    rwa [hlen] at hbd
  set k := Nat.floor (p / h)
  have hk_le : (k : ℝ) * h ≤ p := by
    have := Nat.floor_le (div_nonneg hp0 hh.le)
    rwa [le_div_iff₀ hh] at this
  have hlt_k1 : p < ((k + 1 : ℕ) : ℝ) * h := by
    have := Nat.lt_floor_add_one (p / h)
    rw [div_lt_iff₀ hh] at this
    simpa [Nat.cast_add, Nat.cast_one] using this
  have hk_le_N : k ≤ N := by
    have : (k : ℝ) ≤ (N : ℝ) := by
      have : (k : ℝ) * h ≤ (N : ℝ) * h := hk_le.trans hpN
      exact le_of_mul_le_mul_right this hh
    exact_mod_cast this
  let g : ℕ → ℝ := fun i => if i < k then f (((i + 1 : ℕ) : ℝ) * h) else if i = k then f p else f ((i : ℝ) * h)
  have hsum_le : ∑ i ∈ range N, (∫ x in ((i : ℝ) * h)..(((i + 1 : ℕ) : ℝ) * h), f x) ≤
      ∑ i ∈ range N, h * g i := by
    apply Finset.sum_le_sum; intro i hi
    apply hcell i hi
    intro x hx
    dsimp only [g]
    split_ifs with h1 h2
    · have hi1 : ((i + 1 : ℕ) : ℝ) * h ≤ p := by
        calc ((i + 1 : ℕ) : ℝ) * h ≤ (k : ℝ) * h :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast h1) hh.le
          _ ≤ p := hk_le
      exact hmono ⟨le_trans (by positivity) hx.1, hx.2.trans hi1⟩ ⟨by positivity, hi1⟩ hx.2
    · by_cases hxp : x ≤ p
      · exact hmono ⟨le_trans (by positivity) hx.1, hxp⟩ ⟨hp0, le_rfl⟩ hxp
      · push_neg at hxp
        exact hanti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr hxp.le) hxp.le
    · have hp_le_i : p ≤ (i : ℝ) * h := by
        have hk1_le : k + 1 ≤ i := by omega
        calc p ≤ ((k + 1 : ℕ) : ℝ) * h := hlt_k1.le
          _ ≤ (i : ℝ) * h := mul_le_mul_of_nonneg_right (by exact_mod_cast hk1_le) hh.le
      exact hanti (Set.mem_Ici.mpr hp_le_i) (Set.mem_Ici.mpr (hp_le_i.trans hx.1)) hx.1
  rw [← Finset.mul_sum] at hsum_le
  have hg_sum : ∑ i ∈ range N, g i ≤ (∑ i ∈ range N, f ((i : ℝ) * h)) + f p := by
    by_cases hkN : k < N
    ·
      have hpart : ∑ i ∈ range N, g i =
          (∑ i ∈ range k, f (((i + 1 : ℕ) : ℝ) * h)) + f p +
            (∑ i ∈ Ico (k + 1) N, f ((i : ℝ) * h)) := by
        have h1 : range N = range k ∪ ({k} ∪ Ico (k + 1) N) := by
          ext i; simp only [mem_range, mem_union, mem_singleton, mem_Ico]; omega
        have hd1 : Disjoint (range k) ({k} ∪ Ico (k + 1) N) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [mem_range, mem_union, mem_singleton, mem_Ico] at hi1 hi2; omega
        have hd2 : Disjoint ({k} : Finset ℕ) (Ico (k + 1) N) := by
          rw [Finset.disjoint_left]; intro i hi1 hi2
          simp only [mem_singleton, mem_Ico] at hi1 hi2; omega
        rw [h1, Finset.sum_union hd1, Finset.sum_union hd2, Finset.sum_singleton]
        have ha : ∑ i ∈ range k, g i = ∑ i ∈ range k, f (((i + 1 : ℕ) : ℝ) * h) := by
          apply Finset.sum_congr rfl; intro i hi
          simp [g, Finset.mem_range.mp hi]
        have hb : g k = f p := by simp [g]
        have hc : ∑ i ∈ Ico (k + 1) N, g i = ∑ i ∈ Ico (k + 1) N, f ((i : ℝ) * h) := by
          apply Finset.sum_congr rfl; intro i hi
          have hi' := Finset.mem_Ico.mp hi
          simp [g, show ¬ (i < k) by omega, show i ≠ k by omega]
        rw [ha, hb, hc]; ring
      rw [hpart]
      have hshift : ∑ i ∈ range k, f (((i + 1 : ℕ) : ℝ) * h) =
          ∑ j ∈ Ico 1 (k + 1), f ((j : ℝ) * h) := by
        refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
        · intro i hi; simp only [mem_range, mem_Ico] at hi ⊢; omega
        · intro i1 _ i2 _ h; omega
        · intro j hj; simp only [mem_Ico] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro i _; rfl
      rw [hshift]
      have hcomb : (∑ j ∈ Ico 1 (k + 1), f ((j : ℝ) * h)) + (∑ j ∈ Ico (k + 1) N, f ((j : ℝ) * h)) =
          ∑ j ∈ Ico 1 N, f ((j : ℝ) * h) :=
        Finset.sum_Ico_consecutive (fun j => f ((j : ℝ) * h)) (by omega) (by omega)
      have hsub : ∑ j ∈ Ico 1 N, f ((j : ℝ) * h) ≤ ∑ j ∈ range N, f ((j : ℝ) * h) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg
        · intro j hj; simp only [mem_Ico, mem_range] at hj ⊢; omega
        · intro j _ _; exact hnn _ (by positivity)
      linarith
    ·
      have hkeq : k = N := by omega
      have hpeq : p = (N : ℝ) * h := le_antisymm hpN (by rwa [← hkeq])
      have hg_all : ∑ i ∈ range N, g i = ∑ i ∈ range N, f (((i + 1 : ℕ) : ℝ) * h) := by
        apply Finset.sum_congr rfl; intro i hi
        simp [g, show i < k by have := Finset.mem_range.mp hi; omega]
      rw [hg_all]
      cases N with
      | zero => simp [hnn p hp0]
      | succ M =>
        rw [Finset.sum_range_succ, Finset.sum_range_succ', ← hpeq]
        have h0 : 0 ≤ f ((0 : ℕ) * h) := hnn _ (by simp)
        linarith
  have hmul := mul_le_mul_of_nonneg_left hg_sum hh.le
  linarith

lemma gauss_pow_unimodal (c : ℕ) :
    Continuous (fun x : ℝ => x ^ c * Real.exp (-x ^ 2 / 2)) ∧
    (∀ x, 0 ≤ x → 0 ≤ x ^ c * Real.exp (-x ^ 2 / 2)) ∧
    MonotoneOn (fun x : ℝ => x ^ c * Real.exp (-x ^ 2 / 2)) (Set.Icc 0 (Real.sqrt c)) ∧
    AntitoneOn (fun x : ℝ => x ^ c * Real.exp (-x ^ 2 / 2)) (Set.Ici (Real.sqrt c)) := by
  let f : ℝ → ℝ := fun x => x ^ c * Real.exp (-x ^ 2 / 2)
  have hcont : Continuous f := by fun_prop
  have hnn : ∀ x, 0 ≤ x → 0 ≤ f x := fun x hx => mul_nonneg (pow_nonneg hx c) (Real.exp_pos _).le
  cases c with
  | zero =>
    refine ⟨hcont, hnn, ?_, ?_⟩
    · intro x hx y hy hxy
      have hx0 : x = 0 := by simp at hx; linarith
      have hy0 : y = 0 := by simp at hy; linarith
      rw [hx0, hy0]
    · intro x hx y hy hxy
      simp only [Nat.cast_zero, Real.sqrt_zero, Set.mem_Ici] at hx hy
      simp only [f, pow_zero, one_mul]
      apply Real.exp_le_exp.mpr
      nlinarith
  | succ k =>
    have hd : ∀ x : ℝ, HasDerivAt f (x ^ k * ((k + 1 : ℝ) - x ^ 2) * Real.exp (-x ^ 2 / 2)) x := by
      intro x
      have h1 : HasDerivAt (fun u : ℝ => u ^ (k + 1)) (((k + 1 : ℕ) : ℝ) * x ^ k) x := by
        simpa [Nat.add_sub_cancel] using hasDerivAt_pow (k + 1) x
      have h2 : HasDerivAt (fun u : ℝ => Real.exp (-u ^ 2 / 2)) (-x * Real.exp (-x ^ 2 / 2)) x := by
        have hsq : HasDerivAt (fun u : ℝ => -u ^ 2 / 2) (-x) x :=
          (((hasDerivAt_pow 2 x).neg).div_const 2).congr_deriv (by ring)
        simpa [mul_comm] using hsq.exp
      exact (h1.fun_mul h2).congr_deriv (by push_cast; ring)
    refine ⟨hcont, hnn, ?_, ?_⟩
    · apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (Real.sqrt (k + 1 : ℕ)))
      · exact hcont.continuousOn
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx
        rw [(hd x).deriv]
        have hx2 : x ^ 2 ≤ (k + 1 : ℝ) := by
          have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
          have hle : x ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := hx.2.le
          have h1 : x ^ 2 ≤ (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 := by nlinarith [hx.1]
          rw [hsq] at h1; push_cast at h1; linarith
        exact mul_nonneg (mul_nonneg (pow_nonneg hx.1.le k) (by linarith)) (Real.exp_pos _).le
    · apply antitoneOn_of_deriv_nonpos (convex_Ici (Real.sqrt (k + 1 : ℕ)))
      · exact hcont.continuousOn
      · exact fun x _ => (hd x).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Ici] at hx
        rw [(hd x).deriv]
        have hsqrt_nn : 0 ≤ Real.sqrt ((k + 1 : ℕ) : ℝ) := Real.sqrt_nonneg _
        have hx_pos : 0 ≤ x := hsqrt_nn.trans hx.le
        have hx2 : (k + 1 : ℝ) ≤ x ^ 2 := by
          have hsq := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ ((k + 1 : ℕ) : ℝ))
          have hge : Real.sqrt ((k + 1 : ℕ) : ℝ) ≤ x := hx.le
          have h1 : (Real.sqrt ((k + 1 : ℕ) : ℝ)) ^ 2 ≤ x ^ 2 := by nlinarith
          rw [hsq] at h1; push_cast at h1; linarith
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonneg_of_nonpos (pow_nonneg hx_pos k) (by linarith))
          (Real.exp_pos _).le

lemma integral_gauss_pow (c : ℕ) :
    ∫ x in Set.Ioi (0 : ℝ), x ^ c * Real.exp (-x ^ 2 / 2) =
      (2 : ℝ) ^ (((c : ℝ) - 1) / 2) * Real.Gamma (((c : ℝ) + 1) / 2) := by
  have h := integral_rpow_mul_exp_neg_mul_rpow (p := 2) (q := (c : ℝ)) (b := 1 / 2)
    (by norm_num) (by linarith [Nat.cast_nonneg (α := ℝ) c]) (by norm_num)
  have heq : (∫ x in Set.Ioi (0 : ℝ), x ^ c * Real.exp (-x ^ 2 / 2)) =
      ∫ x in Set.Ioi (0 : ℝ), x ^ (c : ℝ) * Real.exp (-(1 / 2 : ℝ) * x ^ (2 : ℝ)) := by
    refine setIntegral_congr_fun measurableSet_Ioi fun x hx => ?_
    rw [Real.rpow_natCast, Real.rpow_two]
    congr 2; ring
  rw [heq, h]
  have hpow : (1 / 2 : ℝ) ^ (-((c : ℝ) + 1) / 2) * (1 / 2 : ℝ) = (2 : ℝ) ^ (((c : ℝ) - 1) / 2) := by
    rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg_one (2 : ℝ), ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  rw [hpow]

lemma integrableOn_gauss_pow' (c : ℕ) :
    IntegrableOn (fun x : ℝ => x ^ c * Real.exp (-x ^ 2 / 2)) (Set.Ioi 0) := by
  have hpos : 0 < ∫ x in Set.Ioi (0 : ℝ), x ^ c * Real.exp (-x ^ 2 / 2) := by
    rw [integral_gauss_pow]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _)
      (Real.Gamma_pos_of_pos (by positivity))
  by_contra h
  rw [MeasureTheory.integral_undef h] at hpos
  exact lt_irrefl 0 hpos

lemma legendre_ratio (j : ℕ) (hj : 1 ≤ j) :
    (2 : ℝ) ^ ((3 * (j : ℝ) - 2) / 2) * Real.Gamma (3 * (j : ℝ) / 2) / ((3 * j - 2).factorial : ℝ) =
      2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j / Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
  have hdup := Real.Gamma_mul_Gamma_add_half ((3 * (j : ℝ) - 1) / 2)
  have h1 : (3 * (j : ℝ) - 1) / 2 + 1 / 2 = 3 * (j : ℝ) / 2 := by ring
  have h2 : 2 * ((3 * (j : ℝ) - 1) / 2) = ((3 * j - 2 : ℕ) : ℝ) + 1 := by
    have hsub1 : 3 * j - 1 = (3 * j - 2) + 1 := by omega
    have h3 : 3 * (j : ℝ) - 1 = ((3 * j - 1 : ℕ) : ℝ) := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)]; push_cast; rfl
    rw [show 2 * ((3 * (j : ℝ) - 1) / 2) = 3 * (j : ℝ) - 1 by ring, h3, hsub1]; push_cast; rfl
  have hGfact : Real.Gamma (2 * ((3 * (j : ℝ) - 1) / 2)) = ((3 * j - 2).factorial : ℝ) := by
    rw [h2, Real.Gamma_nat_eq_factorial]
  rw [h1, hGfact] at hdup
  have hg1 : 0 < Real.Gamma ((3 * (j : ℝ) - 1) / 2) :=
    Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj; linarith)
  have hf : ((3 * j - 2).factorial : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hf hg1.ne']
  have hpow : (2 : ℝ) ^ ((3 * (j : ℝ) - 2) / 2) * (2 : ℝ) ^ (1 - 2 * ((3 * (j : ℝ) - 1) / 2)) =
      2 * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j := by
    rw [← Real.rpow_add (by norm_num : (0 : ℝ) < 2),
      one_div, inv_pow, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
      show (2 : ℝ) * (2 : ℝ) ^ (-(3 / 2 * (j : ℝ))) =
        (2 : ℝ) ^ (1 : ℝ) * (2 : ℝ) ^ (-(3 / 2 * (j : ℝ))) by simp,
      ← Real.rpow_add (by norm_num : (0 : ℝ) < 2)]
    congr 1; ring
  calc (2 : ℝ) ^ ((3 * (j : ℝ) - 2) / 2) * Real.Gamma (3 * (j : ℝ) / 2) *
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)
      = (2 : ℝ) ^ ((3 * (j : ℝ) - 2) / 2) *
          (Real.Gamma ((3 * (j : ℝ) - 1) / 2) * Real.Gamma (3 * (j : ℝ) / 2)) := by ring
    _ = (2 : ℝ) ^ ((3 * (j : ℝ) - 2) / 2) *
          (((3 * j - 2).factorial : ℝ) * (2 : ℝ) ^ (1 - 2 * ((3 * (j : ℝ) - 1) / 2)) * Real.sqrt Real.pi) := by
          rw [hdup]
    _ = ((2 : ℝ) ^ ((3 * (j : ℝ) - 2) / 2) * (2 : ℝ) ^ (1 - 2 * ((3 * (j : ℝ) - 1) / 2))) *
          Real.sqrt Real.pi * ((3 * j - 2).factorial : ℝ) := by ring
    _ = 2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j * ((3 * j - 2).factorial : ℝ) := by
          rw [hpow]; ring

theorem gaussian_lower_fixed (j a : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (1 - ε) * (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)) *
        ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) ≤
      (((3 * j - 1 : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) *
        ∑ i ∈ range (m - j - a),
          ((m : ℝ) ^ (m - j - 1 - a - i) / ((m - j - 1 - a - i).factorial : ℝ)) *
            (Nat.choose (3 * j - 1 + i) i : ℝ) := by
  set c := 3 * j - 1
  have hc_pos : 1 ≤ c := by omega
  let f : ℝ → ℝ := fun x => x ^ c * Real.exp (-x ^ 2 / 2)
  set I := ∫ x in Set.Ioi (0 : ℝ), f x
  have hI_eq : I = (2 : ℝ) ^ (((c : ℝ) - 1) / 2) * Real.Gamma (((c : ℝ) + 1) / 2) :=
    integral_gauss_pow c
  have hI_pos : 0 < I := by
    rw [hI_eq]
    exact mul_pos (Real.rpow_pos_of_pos (by norm_num) _) (Real.Gamma_pos_of_pos (by positivity))
  have htend : Tendsto (fun B : ℝ => ∫ x in (0 : ℝ)..B, f x) atTop (nhds I) :=
    intervalIntegral_tendsto_integral_Ioi 0 (integrableOn_gauss_pow' c) tendsto_id
  have hB_ev := htend.eventually (lt_mem_nhds (show (1 - ε / 4) * I < I by nlinarith))
  obtain ⟨B, hB_gt, hB_int⟩ : ∃ B : ℝ, Real.sqrt c + 2 < B ∧ (1 - ε / 4) * I < ∫ x in (0 : ℝ)..B, f x := by
    obtain ⟨B0, hB0⟩ := eventually_atTop.mp hB_ev
    refine ⟨max B0 (Real.sqrt c + 3), by linarith [le_max_right B0 (Real.sqrt c + 3)],
      hB0 _ (le_max_left _ _)⟩
  have hB_pos : 0 < B := lt_of_le_of_lt (by positivity) hB_gt
  set s0 := j + 1 + a
  have hB1_ev : ∀ᶠ m : ℕ in atTop,
      (1 - ε / 2) * I ≤
        (∫ x in (0 : ℝ)..((Nat.floor (B * Real.sqrt m) : ℝ) * (1 / Real.sqrt m)), f x) -
          (1 / Real.sqrt m) * f (Real.sqrt c) := by
    have htop : Tendsto (fun m : ℕ => (Nat.floor (B * Real.sqrt m) : ℝ) * (1 / Real.sqrt m))
        atTop (nhds B) := by
      have hsq : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
        Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
      have hinv : Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) :=
        tendsto_inv_atTop_zero.comp hsq
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
        (by simpa using tendsto_const_nhds.sub hinv : Tendsto (fun m : ℕ => B - (Real.sqrt (m : ℝ))⁻¹) atTop (nhds B))
        tendsto_const_nhds ?_ ?_
      · filter_upwards [eventually_gt_atTop 0] with m hm
        have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
        have hfl := Nat.sub_one_lt_floor (B * Real.sqrt m)
        rw [one_div, mul_comm, ← div_eq_inv_mul, le_div_iff₀ hsm]
        have : (B - (Real.sqrt m)⁻¹) * Real.sqrt m = B * Real.sqrt m - 1 := by
          rw [sub_mul, inv_mul_cancel₀ hsm.ne']
        linarith
      · filter_upwards [eventually_gt_atTop 0] with m hm
        have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)
        have hfl := Nat.floor_le (by positivity : 0 ≤ B * Real.sqrt m)
        rw [one_div, mul_comm, ← div_eq_inv_mul, div_le_iff₀ hsm]
        exact hfl
    have hint_tend : Tendsto (fun m : ℕ =>
        (∫ x in (0 : ℝ)..((Nat.floor (B * Real.sqrt m) : ℝ) * (1 / Real.sqrt m)), f x) -
          (1 / Real.sqrt m) * f (Real.sqrt c)) atTop (nhds (∫ x in (0 : ℝ)..B, f x)) := by
      have hc_int : Continuous (fun b : ℝ => ∫ x in (0 : ℝ)..b, f x) :=
        intervalIntegral.continuous_primitive (fun a b => (gauss_pow_unimodal c).1.intervalIntegrable a b) 0
      have h1 := (hc_int.tendsto B).comp htop
      have h2 : Tendsto (fun m : ℕ => (1 / Real.sqrt (m : ℝ)) * f (Real.sqrt c)) atTop (nhds 0) := by
        have hinv : Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) :=
          tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop)
        simpa [one_div] using hinv.mul_const (f (Real.sqrt c))
      simpa using h1.sub h2
    exact hint_tend.eventually (le_mem_nhds (by nlinarith : (1 - ε / 2) * I < ∫ x in (0 : ℝ)..B, f x))
  have herr_ev : ∀ᶠ m : ℕ in atTop,
      ((2 * (s0 : ℝ) * (B * Real.sqrt m) + (s0 : ℝ) ^ 2) / (2 * (m : ℝ)) +
        ((s0 : ℝ) + B * Real.sqrt m) ^ 3 / (m : ℝ) ^ 2) ≤ ε / 4 := by
    have hsq : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hinv_sq : Tendsto (fun m : ℕ => (Real.sqrt (m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp hsq
    have hinv_m : Tendsto (fun m : ℕ => ((m : ℝ))⁻¹) atTop (nhds 0) :=
      tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
    have ht : Tendsto (fun m : ℕ =>
        (2 * (s0 : ℝ) * (B * Real.sqrt m) + (s0 : ℝ) ^ 2) / (2 * (m : ℝ)) +
          ((s0 : ℝ) + B * Real.sqrt m) ^ 3 / (m : ℝ) ^ 2) atTop (nhds 0) := by
      have hcongr2 : ∀ᶠ m : ℕ in atTop,
          (2 * (s0 : ℝ) * (B * Real.sqrt m) + (s0 : ℝ) ^ 2) / (2 * (m : ℝ)) +
            ((s0 : ℝ) + B * Real.sqrt m) ^ 3 / (m : ℝ) ^ 2 =
          (s0 : ℝ) * B * (Real.sqrt m)⁻¹ + ((s0 : ℝ) ^ 2 / 2) * (m : ℝ)⁻¹ +
            ((s0 : ℝ) * (Real.sqrt m)⁻¹ + B) ^ 3 * (Real.sqrt m)⁻¹ := by
        filter_upwards [eventually_gt_atTop 0] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hsq_eq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        have hsq4 : (Real.sqrt (m : ℝ)) ^ 4 = (m : ℝ) ^ 2 := by
          rw [show (4 : ℕ) = 2 * 2 by rfl, pow_mul, hsq_eq]
        have hsq3 : (Real.sqrt (m : ℝ)) ^ 3 = (m : ℝ) * Real.sqrt (m : ℝ) := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hsq_eq]
        field_simp
        rw [hsq4, hsq3]
        ring_nf
        rw [show (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) from hsq_eq]; ring
      refine Filter.Tendsto.congr' (hcongr2.mono fun _ h => h.symm) ?_
      have h1 : Tendsto (fun m : ℕ => (s0 : ℝ) * B * (Real.sqrt m)⁻¹) atTop (nhds 0) := by
        simpa using hinv_sq.const_mul ((s0 : ℝ) * B)
      have h2 : Tendsto (fun m : ℕ => ((s0 : ℝ) ^ 2 / 2) * (m : ℝ)⁻¹) atTop (nhds 0) := by
        simpa using hinv_m.const_mul ((s0 : ℝ) ^ 2 / 2)
      have h3 : Tendsto (fun m : ℕ => ((s0 : ℝ) * (Real.sqrt m)⁻¹ + B) ^ 3 * (Real.sqrt m)⁻¹) atTop (nhds 0) := by
        have ha : Tendsto (fun m : ℕ => ((s0 : ℝ) * (Real.sqrt m)⁻¹ + B) ^ 3) atTop (nhds (B ^ 3)) := by
          have := ((hinv_sq.const_mul (s0 : ℝ)).add_const B).pow 3
          simpa using this
        simpa using ha.mul hinv_sq
      simpa using (h1.add h2).add h3
    exact ht.eventually (ge_mem_nhds (by positivity : (0 : ℝ) < ε / 4))
  have hsize_ev : ∀ᶠ m : ℕ in atTop,
      j + a + 2 ≤ m ∧
      s0 + Nat.floor (B * Real.sqrt m) ≤ m / 2 ∧
      Nat.floor (B * Real.sqrt m) ≤ m - j - a ∧
      Real.sqrt c ≤ (Nat.floor (B * Real.sqrt m) : ℝ) * (1 / Real.sqrt m) := by
    have hsq : Tendsto (fun m : ℕ => Real.sqrt (m : ℝ)) atTop atTop :=
      Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop
    have hrat : Tendsto (fun m : ℕ => ((s0 : ℝ) + B * Real.sqrt m + 2) / (m : ℝ)) atTop (nhds 0) := by
      have hcongr : ∀ᶠ m : ℕ in atTop,
          ((s0 : ℝ) + B * Real.sqrt m + 2) / (m : ℝ) =
            ((s0 : ℝ) + 2) * (m : ℝ)⁻¹ + B * (Real.sqrt m)⁻¹ := by
        filter_upwards [eventually_gt_atTop 0] with m hm
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
        have hsm : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
        have hsq_eq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
        field_simp
        have : Real.sqrt (m : ℝ) * (B * Real.sqrt (m : ℝ)) = B * (m : ℝ) := by
          rw [mul_left_comm, ← sq, hsq_eq]
        linarith [show Real.sqrt (m : ℝ) * ((s0 : ℝ) + B * Real.sqrt (m : ℝ) + 2) =
          Real.sqrt (m : ℝ) * ((s0 : ℝ) + 2) + Real.sqrt (m : ℝ) * (B * Real.sqrt (m : ℝ)) by ring]
      refine Filter.Tendsto.congr' (hcongr.mono fun _ h => h.symm) ?_
      have h1 := (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul ((s0 : ℝ) + 2)
      have h2 := (tendsto_inv_atTop_zero.comp hsq).const_mul B
      simpa using h1.add h2
    have hsmall := hrat.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 4))
    have hinv_small := (tendsto_inv_atTop_zero.comp hsq).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1))
    filter_upwards [eventually_ge_atTop (4 * (j + a + 4)), hsmall, hinv_small] with m hm hsm hinv
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
    have hfl_le : (Nat.floor (B * Real.sqrt m) : ℝ) ≤ B * Real.sqrt m := Nat.floor_le (by positivity)
    have hlt4 : (s0 : ℝ) + B * Real.sqrt m + 2 < (m : ℝ) / 4 := by
      rw [div_lt_iff₀ hm_pos] at hsm; linarith
    have hsN : s0 + Nat.floor (B * Real.sqrt m) ≤ m / 2 := by
      have : ((s0 + Nat.floor (B * Real.sqrt m) : ℕ) : ℝ) ≤ ((m / 2 : ℕ) : ℝ) := by
        have hm2 : (m : ℝ) / 2 - 1 ≤ ((m / 2 : ℕ) : ℝ) := by
          have : m ≤ 2 * (m / 2) + 1 := by omega
          have hr : (m : ℝ) ≤ 2 * ((m / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
          linarith
        push_cast; linarith
      exact_mod_cast this
    refine ⟨by omega, hsN, by omega, ?_⟩
    have hfl_gt := Nat.sub_one_lt_floor (B * Real.sqrt m)
    rw [one_div, mul_comm, ← div_eq_inv_mul, le_div_iff₀ hsm_pos]
    have h1 : Real.sqrt c * Real.sqrt m ≤ (B - 1) * Real.sqrt m := by
      apply mul_le_mul_of_nonneg_right (by linarith) hsm_pos.le
    have h2 : 1 ≤ Real.sqrt m := by
      have : (Real.sqrt m)⁻¹ < 1 := hinv
      exact (inv_lt_one_iff₀.mp this).resolve_left (not_le.mpr hsm_pos) |>.le
    linarith
  filter_upwards [hB1_ev, herr_ev, hsize_ev] with m hB1 herr ⟨hm_big, hsN, hN_le, hsqrt_le⟩
  set N := Nat.floor (B * Real.sqrt m)
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hsm_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  have hsub : ∑ i ∈ range N,
        ((m : ℝ) ^ (m - j - 1 - a - i) / ((m - j - 1 - a - i).factorial : ℝ)) *
          (Nat.choose (c + i) i : ℝ) ≤
      ∑ i ∈ range (m - j - a),
        ((m : ℝ) ^ (m - j - 1 - a - i) / ((m - j - 1 - a - i).factorial : ℝ)) *
          (Nat.choose (c + i) i : ℝ) := by
    apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hN_le)
    intro i _ _; positivity
  have hterm : ∀ i ∈ range N,
      ((m : ℝ) ^ m / (m.factorial : ℝ)) * Real.exp (-(ε / 4)) *
        ((i : ℝ) ^ c * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ)))) / (c.factorial : ℝ)) ≤
      ((m : ℝ) ^ (m - j - 1 - a - i) / ((m - j - 1 - a - i).factorial : ℝ)) *
        (Nat.choose (c + i) i : ℝ) := by
    intro i hi
    have hi' : i < N := Finset.mem_range.mp hi
    set d := s0 + i
    have hd_le : d ≤ m / 2 := by omega
    have hidx : m - j - 1 - a - i = m - d := by omega
    rw [hidx, prod_falling_eq_div_fact (by omega) (by omega)]
    have hch := choose_ge_pow_div_fact c i
    have hfall := falling_ratio_lower (by omega) hd_le
    have hi_le : (i : ℝ) ≤ B * Real.sqrt m := le_trans (by exact_mod_cast hi'.le) (Nat.floor_le (by positivity))
    have hd_exp : (d : ℝ) ^ 2 / (2 * (m : ℝ)) + (d : ℝ) ^ 3 / (m : ℝ) ^ 2 ≤
        (i : ℝ) ^ 2 / (2 * (m : ℝ)) + ε / 4 := by
      have hd_cast : (d : ℝ) = (s0 : ℝ) + (i : ℝ) := by push_cast [d]; ring
      rw [hd_cast]
      have h1 : ((s0 : ℝ) + (i : ℝ)) ^ 2 - (i : ℝ) ^ 2 ≤ 2 * (s0 : ℝ) * (B * Real.sqrt m) + (s0 : ℝ) ^ 2 := by
        nlinarith [Nat.cast_nonneg (α := ℝ) s0]
      have h2 : ((s0 : ℝ) + (i : ℝ)) ^ 3 ≤ ((s0 : ℝ) + B * Real.sqrt m) ^ 3 := by
        gcongr
      have hdiv1 : (((s0 : ℝ) + (i : ℝ)) ^ 2 - (i : ℝ) ^ 2) / (2 * (m : ℝ)) ≤
          (2 * (s0 : ℝ) * (B * Real.sqrt m) + (s0 : ℝ) ^ 2) / (2 * (m : ℝ)) :=
        div_le_div_of_nonneg_right h1 (by positivity)
      have hdiv2 : ((s0 : ℝ) + (i : ℝ)) ^ 3 / (m : ℝ) ^ 2 ≤
          ((s0 : ℝ) + B * Real.sqrt m) ^ 3 / (m : ℝ) ^ 2 :=
        div_le_div_of_nonneg_right h2 (by positivity)
      have hsplit_div : ((s0 : ℝ) + (i : ℝ)) ^ 2 / (2 * (m : ℝ)) =
          (i : ℝ) ^ 2 / (2 * (m : ℝ)) + (((s0 : ℝ) + (i : ℝ)) ^ 2 - (i : ℝ) ^ 2) / (2 * (m : ℝ)) := by
        ring
      linarith
    have hexp_ge : Real.exp (-(ε / 4)) * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ)))) ≤
        ∏ l ∈ range d, (1 - (l : ℝ) / (m : ℝ)) := by
      rw [← Real.exp_add]
      exact (Real.exp_le_exp.mpr (by linarith)).trans hfall
    have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hexp_ge (by positivity : (0 : ℝ) ≤ (m : ℝ) ^ m / (m.factorial : ℝ))) hch
      (by positivity) (by
        apply mul_nonneg (by positivity)
        exact le_trans (Real.exp_pos _).le hfall)
    have hrearr : ((m : ℝ) ^ m / (m.factorial : ℝ)) * Real.exp (-(ε / 4)) *
        ((i : ℝ) ^ c * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ)))) / (c.factorial : ℝ)) =
        ((m : ℝ) ^ m / (m.factorial : ℝ)) * (Real.exp (-(ε / 4)) * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ))))) *
        ((i : ℝ) ^ c / (c.factorial : ℝ)) := by ring
    exact hrearr.le.trans hmul
  have hsum_terms := Finset.sum_le_sum hterm
  have hriem := riemann_unimodal_lower (f := f) (p := Real.sqrt c) (h := 1 / Real.sqrt m) (N := N)
    (Real.sqrt_nonneg _) (by positivity) hsqrt_le
    (gauss_pow_unimodal c).1.continuousOn (gauss_pow_unimodal c).2.1
    (gauss_pow_unimodal c).2.2.1 (gauss_pow_unimodal c).2.2.2
  have hriem_eq : ∑ i ∈ range N, (i : ℝ) ^ c * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ)))) =
      (m : ℝ) ^ (3 * (j : ℝ) / 2) * ((1 / Real.sqrt m) * ∑ i ∈ range N, f ((i : ℝ) * (1 / Real.sqrt m))) := by
    rw [Finset.mul_sum, Finset.mul_sum]
    apply Finset.sum_congr rfl; intro i _
    dsimp only [f]
    have hsq_eq : (Real.sqrt (m : ℝ)) ^ 2 = (m : ℝ) := Real.sq_sqrt hm_pos.le
    have hexp_eq : -((i : ℝ) * (1 / Real.sqrt m)) ^ 2 / 2 = -((i : ℝ) ^ 2 / (2 * (m : ℝ))) := by
      rw [mul_pow, one_div, inv_pow, hsq_eq]; ring
    rw [hexp_eq, mul_pow, one_div, inv_pow]
    have hpow_m : (m : ℝ) ^ (3 * (j : ℝ) / 2) * ((Real.sqrt m)⁻¹ * ((Real.sqrt m) ^ c)⁻¹) = 1 := by
      have hsm_rpow : Real.sqrt (m : ℝ) = (m : ℝ) ^ (1 / 2 : ℝ) := Real.sqrt_eq_rpow (m : ℝ)
      rw [hsm_rpow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
        ← Real.rpow_neg hm_pos.le, ← Real.rpow_neg hm_pos.le,
        ← Real.rpow_add hm_pos, ← Real.rpow_add hm_pos]
      have hce : (c : ℝ) = 3 * (j : ℝ) - 1 := by
        rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)]; push_cast; ring
      rw [hce, show 3 * (j : ℝ) / 2 + (-(1 / 2 : ℝ) + -(1 / 2 * (3 * (j : ℝ) - 1))) = 0 by ring,
        Real.rpow_zero]
    calc (i : ℝ) ^ c * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ))))
        = 1 * ((i : ℝ) ^ c * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ))))) := (one_mul _).symm
      _ = ((m : ℝ) ^ (3 * (j : ℝ) / 2) * ((Real.sqrt m)⁻¹ * ((Real.sqrt m) ^ c)⁻¹)) *
            ((i : ℝ) ^ c * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ))))) := by rw [hpow_m]
      _ = (m : ℝ) ^ (3 * (j : ℝ) / 2) * ((Real.sqrt m)⁻¹ *
            ((i : ℝ) ^ c * ((Real.sqrt m) ^ c)⁻¹ * Real.exp (-((i : ℝ) ^ 2 / (2 * (m : ℝ)))))) := by ring
  have h1 : ((m : ℝ) ^ m / (m.factorial : ℝ)) * Real.exp (-(ε / 4)) *
      ((m : ℝ) ^ (3 * (j : ℝ) / 2) * ((1 - ε / 2) * I) / (c.factorial : ℝ)) ≤
      ∑ i ∈ range (m - j - a),
        ((m : ℝ) ^ (m - j - 1 - a - i) / ((m - j - 1 - a - i).factorial : ℝ)) *
          (Nat.choose (c + i) i : ℝ) := by
    refine le_trans ?_ (hsum_terms.trans hsub)
    rw [← Finset.mul_sum, ← Finset.sum_div, hriem_eq]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact mul_le_mul_of_nonneg_left (hB1.trans hriem) (by positivity)
  have hmj_le : ((m - j : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (Nat.sub_le m j)
  have hmj_pos : (0 : ℝ) < ((m - j : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  have hc_div : (c : ℝ) / ((m - j : ℕ) : ℝ) * ((m : ℝ) ^ m / (m.factorial : ℝ)) ≥
      (c : ℝ) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) := by
    have hpow : (m : ℝ) ^ m = (m : ℝ) * (m : ℝ) ^ (m - 1) := by
      rw [← pow_succ', show m - 1 + 1 = m by omega]
    rw [hpow]
    have hrat : (1 : ℝ) ≤ (m : ℝ) / ((m - j : ℕ) : ℝ) := (one_le_div hmj_pos).mpr hmj_le
    have := mul_le_mul_of_nonneg_left hrat (by positivity : (0 : ℝ) ≤ (c : ℝ) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)))
    linarith [show (c : ℝ) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * ((m : ℝ) / ((m - j : ℕ) : ℝ)) =
      (c : ℝ) / ((m - j : ℕ) : ℝ) * ((m : ℝ) * (m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) by ring]
  have hfact_c : (c : ℝ) / (c.factorial : ℝ) = 1 / ((3 * j - 2).factorial : ℝ) := by
    have hfc : c.factorial = c * (3 * j - 2).factorial := by
      have : c = (3 * j - 2) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.factorial_succ, ← this]
    have hc_ne : (c : ℝ) ≠ 0 := by positivity
    have hf_ne : ((3 * j - 2).factorial : ℝ) ≠ 0 := by positivity
    rw [hfc, Nat.cast_mul]; field_simp
  have hI_leg : I / ((3 * j - 2).factorial : ℝ) =
      2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j / Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
    rw [hI_eq, ← legendre_ratio j hj]
    have hce : (c : ℝ) = 3 * (j : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ 3 * j)]; push_cast; rfl
    rw [hce, show (3 * (j : ℝ) - 1 - 1) / 2 = (3 * (j : ℝ) - 2) / 2 by ring,
      show (3 * (j : ℝ) - 1 + 1) / 2 = 3 * (j : ℝ) / 2 by ring]
  by_cases hε1 : 1 ≤ ε
  · refine le_trans ?_ (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity))
    have hg_pos : 0 < Real.Gamma ((3 * (j : ℝ) - 1) / 2) :=
      Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj; linarith)
    have hfac_nn : 0 ≤ (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) *
        (m : ℝ) ^ (3 * (j : ℝ) / 2) := by positivity
    have hle0 : (1 - ε) * ((2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) *
        (m : ℝ) ^ (3 * (j : ℝ) / 2)) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (by linarith only [hε1]) hfac_nn
    exact (show (1 - ε) * (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) *
        (m : ℝ) ^ (3 * (j : ℝ) / 2) =
      (1 - ε) * ((2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) *
        (m : ℝ) ^ (3 * (j : ℝ) / 2)) by ring).le.trans hle0
  · push_neg at hε1
    have h1_mul := mul_le_mul_of_nonneg_left h1 (by positivity : (0 : ℝ) ≤ (c : ℝ) / ((m - j : ℕ) : ℝ))
    refine le_trans ?_ h1_mul
    have h1_eps : 1 - ε ≤ Real.exp (-(ε / 4)) * (1 - ε / 2) := by
      have hge : 1 - ε / 4 ≤ Real.exp (-(ε / 4)) := by
        linarith only [Real.add_one_le_exp (-(ε / 4))]
      have hmul_eps := mul_le_mul_of_nonneg_right hge (by linarith only [hε1] : 0 ≤ 1 - ε / 2)
      have hquad : 1 - ε ≤ (1 - ε / 4) * (1 - ε / 2) := by
        have hsq : 0 ≤ ε ^ 2 / 8 := by positivity
        have hε0 : 0 ≤ ε := hε.le
        calc 1 - ε ≤ 1 - 3 * ε / 4 + ε ^ 2 / 8 := by linarith only [hε0, hsq]
          _ = (1 - ε / 4) * (1 - ε / 2) := by ring
      exact hquad.trans hmul_eps
    have hstep1 : (1 - ε) * (I / ((3 * j - 2).factorial : ℝ)) *
        ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) ≤
        (Real.exp (-(ε / 4)) * (1 - ε / 2)) * (I / ((3 * j - 2).factorial : ℝ)) *
          ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) := by
      gcongr
    rw [hI_leg] at hstep1
    refine hstep1.trans ?_
    rw [← hI_leg]
    have hrearr1 : (Real.exp (-(ε / 4)) * (1 - ε / 2)) * (I / ((3 * j - 2).factorial : ℝ)) *
        ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) =
        ((c : ℝ) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ))) *
          (Real.exp (-(ε / 4)) * ((m : ℝ) ^ (3 * (j : ℝ) / 2) * ((1 - ε / 2) * I) / (c.factorial : ℝ))) := by
      have : (1 : ℝ) / ((3 * j - 2).factorial : ℝ) = (c : ℝ) / (c.factorial : ℝ) := hfact_c.symm
      calc (Real.exp (-(ε / 4)) * (1 - ε / 2)) * (I / ((3 * j - 2).factorial : ℝ)) *
            ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2)
          = (Real.exp (-(ε / 4)) * (1 - ε / 2)) * (I * (1 / ((3 * j - 2).factorial : ℝ))) *
              ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) := by ring
        _ = (Real.exp (-(ε / 4)) * (1 - ε / 2)) * (I * ((c : ℝ) / (c.factorial : ℝ))) *
              ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) := by rw [this]
        _ = ((c : ℝ) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ))) *
              (Real.exp (-(ε / 4)) * ((m : ℝ) ^ (3 * (j : ℝ) / 2) * ((1 - ε / 2) * I) / (c.factorial : ℝ))) := by ring
    rw [hrearr1]
    have hrearr2 : (c : ℝ) / ((m - j : ℕ) : ℝ) *
        (((m : ℝ) ^ m / (m.factorial : ℝ)) * Real.exp (-(ε / 4)) *
          ((m : ℝ) ^ (3 * (j : ℝ) / 2) * ((1 - ε / 2) * I) / (c.factorial : ℝ))) =
        ((c : ℝ) / ((m - j : ℕ) : ℝ) * ((m : ℝ) ^ m / (m.factorial : ℝ))) *
          (Real.exp (-(ε / 4)) * ((m : ℝ) ^ (3 * (j : ℝ) / 2) * ((1 - ε / 2) * I) / (c.factorial : ℝ))) := by ring
    rw [hrearr2]
    have h1e_nn : 0 ≤ 1 - ε / 2 := by linarith only [hε1]
    have hI_nn : 0 ≤ I := hI_pos.le
    exact mul_le_mul_of_nonneg_right hc_div (by positivity)

lemma final_constant_gt :
    Real.sqrt (2 * Real.pi) <
      (1 - 3 * (1 / 2000 : ℝ)) * (2 / Real.sqrt (1 - Real.exp (-1))) := by
  have hrho_pos : 0 < 1 - Real.exp (-1) := by
    linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]
  have hpi : Real.pi < 3.1416 := Real.pi_lt_d4
  have he : Real.exp 1 < 2.7182818286 := Real.exp_one_lt_d9
  have hrho_lt : 1 - Real.exp (-1) < 0.6322 := by
    rw [Real.exp_neg]
    have hinv : (2.7182818286 : ℝ)⁻¹ < (Real.exp 1)⁻¹ := by gcongr
    have : (1 : ℝ) - (2.7182818286 : ℝ)⁻¹ < 0.6322 := by norm_num
    linarith
  have hsq : 2 * Real.pi < ((1 - 3 * (1 / 2000 : ℝ)) * 2) ^ 2 / (1 - Real.exp (-1)) := by
    rw [lt_div_iff₀ hrho_pos]
    nlinarith [Real.pi_pos]
  have hlt := Real.sqrt_lt_sqrt (by positivity) hsq
  rwa [Real.sqrt_div (by positivity), Real.sqrt_sq (by norm_num), mul_div_assoc] at hlt

end A096537GaussianFull

namespace A096537Moments

open Finset Filter Real PowerSeries

noncomputable def Qpoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X
  | k + 1 =>
    let p := Qpoly k
    Polynomial.X * (Polynomial.derivative p * (1 - Polynomial.X) +
      Polynomial.C (2 * (k : ℝ) + 1) * p)

noncomputable def Rpoly : ℕ → Polynomial ℝ
  | 0 => Polynomial.X ^ 2
  | k + 1 =>
    let p := Rpoly k
    Polynomial.X * (Polynomial.derivative p * (1 - Polynomial.X) +
      Polynomial.C (2 * (k : ℝ) + 2) * p)

lemma poly_step_coeff_nonneg {p : Polynomial ℝ} (d : ℕ) (c : ℝ)
    (hp : ∀ i, 0 ≤ p.coeff i) (hdeg : p.natDegree ≤ d) (hc : (d : ℝ) ≤ c) :
    ∀ i, 0 ≤ (Polynomial.X * (Polynomial.derivative p * (1 - Polynomial.X) +
      Polynomial.C c * p)).coeff i := by
  intro i
  cases i with
  | zero => simp [Polynomial.coeff_X_mul_zero]
  | succ i =>
    rw [Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
      mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_derivative]
    cases i with
    | zero =>
      simp only [Polynomial.coeff_mul_X_zero, sub_zero, Nat.cast_zero, zero_add, mul_one]
      exact add_nonneg (hp 1) (mul_nonneg (le_trans (Nat.cast_nonneg d) hc) (hp 0))
    | succ j =>
      rw [Polynomial.coeff_mul_X, Polynomial.coeff_derivative]
      have h1 : 0 ≤ p.coeff (j + 2) * (↑(j + 1) + 1) := mul_nonneg (hp _) (by positivity)
      have h2 : 0 ≤ (c - ↑(j + 1)) * p.coeff (j + 1) := by
        by_cases hj : j + 1 ≤ d
        · apply mul_nonneg _ (hp _)
          have : ((j + 1 : ℕ) : ℝ) ≤ (d : ℝ) := by exact_mod_cast hj
          linarith
        · have : p.coeff (j + 1) = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt (by omega)
          simp [this]
      have hcast : ((j + 1 : ℕ) : ℝ) = (j : ℝ) + 1 := by push_cast; ring
      rw [hcast] at h1 h2 ⊢
      linarith

lemma Rpoly_nonneg (k : ℕ) :
    (∀ i, 0 ≤ (Rpoly k).coeff i) ∧ (Rpoly k).natDegree ≤ k + 2 ∧
    (Rpoly k).coeff 0 = 0 ∧ (Rpoly k).coeff 1 = 0 := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [Rpoly], by simp [Rpoly], by simp [Rpoly, Polynomial.coeff_X_pow]⟩
    intro i; simp [Rpoly, Polynomial.coeff_X_pow]; split_ifs <;> norm_num
  | succ k ih =>
    obtain ⟨hnn, hdeg, hz0, hz1⟩ := ih
    refine ⟨?_, ?_, by simp [Rpoly, Polynomial.coeff_X_mul_zero], ?_⟩
    · exact poly_step_coeff_nonneg (k + 2) (2 * (k : ℝ) + 2) hnn hdeg
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    · unfold Rpoly
      calc (Polynomial.X * (Polynomial.derivative (Rpoly k) * (1 - Polynomial.X) +
              Polynomial.C (2 * (k : ℝ) + 2) * Rpoly k)).natDegree
          ≤ 1 + (Polynomial.derivative (Rpoly k) * (1 - Polynomial.X) +
              Polynomial.C (2 * (k : ℝ) + 2) * Rpoly k).natDegree := by
              refine Polynomial.natDegree_mul_le.trans ?_; simp
        _ ≤ 1 + max (Polynomial.derivative (Rpoly k) * (1 - Polynomial.X)).natDegree
              (Polynomial.C (2 * (k : ℝ) + 2) * Rpoly k).natDegree := by
              gcongr; exact Polynomial.natDegree_add_le _ _
        _ ≤ 1 + (k + 2) := by
              gcongr
              apply max_le
              · refine Polynomial.natDegree_mul_le.trans ?_
                have hd : (Polynomial.derivative (Rpoly k)).natDegree ≤ k + 1 := by
                  have := Polynomial.natDegree_derivative_le (Rpoly k); omega
                have h1x : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
                  (Polynomial.natDegree_sub_le _ _).trans (by simp)
                omega
              · refine Polynomial.natDegree_mul_le.trans ?_
                have hC : (Polynomial.C (2 * (k : ℝ) + 2) : Polynomial ℝ).natDegree = 0 :=
                  Polynomial.natDegree_C _
                omega
        _ = k + 3 := by omega
    · simp only [Rpoly, Polynomial.coeff_X_mul, Polynomial.coeff_add, Polynomial.coeff_C_mul,
        mul_sub, mul_one, Polynomial.coeff_sub, Polynomial.coeff_derivative,
        Polynomial.coeff_mul_X_zero, hz0, hz1]
      ring

lemma Rpoly_eval_le (k : ℕ) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    (Rpoly k).eval t ≤ t ^ 2 * (Rpoly k).eval 1 := by
  obtain ⟨hnn, _, hz0, hz1⟩ := Rpoly_nonneg k
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  match i with
  | 0 => simp [hz0]
  | 1 => simp [hz1]
  | j + 2 =>
    simp only [one_pow, mul_one]
    have hpow : t ^ (j + 2) ≤ t ^ 2 := by
      calc t ^ (j + 2) = t ^ j * t ^ 2 := by rw [← pow_add]
        _ ≤ 1 * t ^ 2 := mul_le_mul_of_nonneg_right (pow_le_one₀ ht0 ht1) (sq_nonneg t)
        _ = t ^ 2 := one_mul _
    calc (Rpoly k).coeff (j + 2) * t ^ (j + 2)
        ≤ (Rpoly k).coeff (j + 2) * t ^ 2 := mul_le_mul_of_nonneg_left hpow (hnn (j + 2))
      _ = t ^ 2 * (Rpoly k).coeff (j + 2) := mul_comm _ _

lemma Rpoly_eval_one_succ (k : ℕ) :
    (Rpoly (k + 1)).eval 1 = (2 * (k : ℝ) + 2) * (Rpoly k).eval 1 := by
  simp [Rpoly]

lemma Rpoly_eval_one_zero : (Rpoly 0).eval 1 = 1 := by simp [Rpoly]

lemma mul_exp_neg_lt_exp_neg_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * Real.exp (-t) < Real.exp (-1) := by
  have h1 : t < Real.exp (t - 1) := by
    have := Real.add_one_lt_exp (show t - 1 ≠ 0 by linarith)
    linarith
  calc t * Real.exp (-t)
      < Real.exp (t - 1) * Real.exp (-t) := mul_lt_mul_of_pos_right h1 (Real.exp_pos _)
    _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring

lemma mul_exp_one_sub_lt_one {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    t * Real.exp (1 - t) < 1 := by
  have h := mul_exp_neg_lt_exp_neg_one ht0 ht1
  have := mul_lt_mul_of_pos_right h (Real.exp_pos 1)
  rw [mul_assoc, ← Real.exp_add, ← Real.exp_add] at this
  simpa [show -t + 1 = 1 - t by ring] using this

lemma strictMonoOn_mul_exp_neg : StrictMonoOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) := by
  apply strictMonoOn_of_deriv_pos (convex_Icc 0 1)
  · exact (continuous_id.mul (Real.continuous_exp.comp continuous_neg)).continuousOn
  · intro x hx
    rw [interior_Icc] at hx
    have hd : HasDerivAt (fun u : ℝ => u * Real.exp (-u)) ((1 - x) * Real.exp (-x)) x := by
      have he : HasDerivAt (fun u : ℝ => Real.exp (-u)) (-Real.exp (-x)) x := by
        simpa using (hasDerivAt_id x).fun_neg.exp
      exact ((hasDerivAt_id x).fun_mul he).congr_deriv (by dsimp only [id]; ring)
    rw [hd.deriv]
    exact mul_pos (by linarith [hx.2]) (Real.exp_pos _)

lemma summable_pow_mul_geom {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * r ^ n) := by
  have h := summable_pow_mul_geometric_of_norm_lt_one k (show ‖r‖ < 1 by rwa [Real.norm_of_nonneg hr0])
  exact h

lemma moment_step {a : ℕ → ℝ} {p : Polynomial ℝ} {m : ℕ}
    (ha_nn : ∀ n, 0 ≤ a n)
    (ha_sum : ∀ r : ℝ, 0 ≤ r → r < Real.exp (-1) → Summable (fun n : ℕ => (n : ℝ) * a n * r ^ (n - 1)))
    (heq : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, a n * (x * Real.exp (-x)) ^ n = p.eval x / (1 - x) ^ m) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, (n : ℝ) * a n * (t * Real.exp (-t)) ^ n =
        (Polynomial.X * (Polynomial.derivative p * (1 - Polynomial.X) +
          Polynomial.C (m : ℝ) * p)).eval t / (1 - t) ^ (m + 2) := by
  intro t ht
  let lo : ℝ := t / 2
  let hi : ℝ := (t + 1) / 2
  have hlo_pos : 0 < lo := by dsimp only [lo]; linarith [ht.1]
  have hlo_lt : lo < t := by dsimp only [lo]; linarith [ht.1]
  have ht_lt : t < hi := by dsimp only [hi]; linarith [ht.2]
  have hhi_lt : hi < 1 := by dsimp only [hi]; linarith [ht.2]
  have hhi_pos : 0 < hi := by dsimp only [hi]; linarith [ht.1]
  let r : ℝ := hi * Real.exp (-hi)
  have hr0 : 0 ≤ r := mul_nonneg hhi_pos.le (Real.exp_pos _).le
  have hr1 : r < Real.exp (-1) := mul_exp_neg_lt_exp_neg_one hhi_pos hhi_lt
  have hu : Summable (fun n : ℕ => (n : ℝ) * a n * r ^ (n - 1)) := ha_sum r hr0 hr1
  have hg_deriv : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo lo hi →
      HasDerivAt (fun x : ℝ => a n * (x * Real.exp (-x)) ^ n)
        (a n * ((n : ℝ) * (y * Real.exp (-y)) ^ (n - 1) * ((1 - y) * Real.exp (-y)))) y := by
    intro n y _
    have hze : HasDerivAt (fun x : ℝ => x * Real.exp (-x)) ((1 - y) * Real.exp (-y)) y := by
      have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-y)) y := by
        simpa using (hasDerivAt_id y).fun_neg.exp
      exact ((hasDerivAt_id y).fun_mul he).congr_deriv (by dsimp only [id]; ring)
    have hpow := (hasDerivAt_pow n (y * Real.exp (-y))).comp y hze
    simpa [mul_assoc] using hpow.const_mul (a n)
  have hg_bound : ∀ (n : ℕ) (y : ℝ), y ∈ Set.Ioo lo hi →
      ‖a n * ((n : ℝ) * (y * Real.exp (-y)) ^ (n - 1) * ((1 - y) * Real.exp (-y)))‖ ≤
        (n : ℝ) * a n * r ^ (n - 1) := by
    intro n y hy
    have hy0 : 0 ≤ y := by linarith [hy.1]
    have hy1 : y ≤ 1 := by linarith [hy.2]
    have hze_le : y * Real.exp (-y) ≤ r :=
      (strictMonoOn_mul_exp_neg.monotoneOn ⟨hy0, hy1⟩ ⟨hhi_pos.le, hhi_lt.le⟩ hy.2.le)
    have h1y : (1 - y) * Real.exp (-y) ≤ 1 := by
      have h1 : 1 - y ≤ 1 := by linarith
      have h2 : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
      nlinarith [Real.exp_pos (-y)]
    have hnn : 0 ≤ a n * ((n : ℝ) * (y * Real.exp (-y)) ^ (n - 1) * ((1 - y) * Real.exp (-y))) :=
      mul_nonneg (ha_nn n) (mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
        (pow_nonneg (mul_nonneg hy0 (Real.exp_pos _).le) _)) (mul_nonneg (by linarith) (Real.exp_pos _).le))
    rw [Real.norm_of_nonneg hnn]
    have hpow_le : (y * Real.exp (-y)) ^ (n - 1) ≤ r ^ (n - 1) :=
      pow_le_pow_left₀ (mul_nonneg hy0 (Real.exp_pos _).le) hze_le _
    calc a n * ((n : ℝ) * (y * Real.exp (-y)) ^ (n - 1) * ((1 - y) * Real.exp (-y)))
        ≤ a n * ((n : ℝ) * r ^ (n - 1) * 1) := by
          apply mul_le_mul_of_nonneg_left _ (ha_nn n)
          exact mul_le_mul (mul_le_mul_of_nonneg_left hpow_le (Nat.cast_nonneg n)) h1y
            (mul_nonneg (by linarith) (Real.exp_pos _).le) (mul_nonneg (Nat.cast_nonneg n) (pow_nonneg hr0 _))
      _ = (n : ℝ) * a n * r ^ (n - 1) := by ring
  have hg0 : Summable (fun n : ℕ => a n * (t * Real.exp (-t)) ^ n) := by
    have hdom : Summable (fun n : ℕ => r * ((n : ℝ) * a n * r ^ (n - 1))) := hu.mul_left r
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (ha_nn n) (pow_nonneg (mul_nonneg ht.1.le (Real.exp_pos _).le) n)) ?_
      (hdom.add (summable_of_ne_finset_zero (s := {0}) (f := fun n => if n = 0 then a 0 else 0)
        (fun n hn => if_neg (Finset.notMem_singleton.mp hn))))
    intro n
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel]
      have hze_le : t * Real.exp (-t) ≤ r :=
        strictMonoOn_mul_exp_neg.monotoneOn ⟨ht.1.le, ht.2.le⟩ ⟨hhi_pos.le, hhi_lt.le⟩ ht_lt.le
      have h1 : (t * Real.exp (-t)) ^ (k + 1) ≤ r ^ (k + 1) :=
        pow_le_pow_left₀ (mul_nonneg ht.1.le (Real.exp_pos _).le) hze_le _
      have h2 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      have hpow : r * r ^ k = r ^ (k + 1) := by rw [pow_succ']
      calc a (k + 1) * (t * Real.exp (-t)) ^ (k + 1)
          ≤ a (k + 1) * r ^ (k + 1) := mul_le_mul_of_nonneg_left h1 (ha_nn _)
        _ = 1 * (a (k + 1) * r ^ (k + 1)) := (one_mul _).symm
        _ ≤ ((k + 1 : ℕ) : ℝ) * (a (k + 1) * r ^ (k + 1)) :=
            mul_le_mul_of_nonneg_right h2 (mul_nonneg (ha_nn _) (pow_nonneg hr0 _))
        _ = r * (((k + 1 : ℕ) : ℝ) * a (k + 1) * r ^ k) := by rw [← hpow]; ring
  have hd_tsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioo isPreconnected_Ioo
    hg_deriv hg_bound ⟨hlo_lt, ht_lt⟩ hg0 ⟨hlo_lt, ht_lt⟩
  have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
  have hd_rhs : HasDerivAt (fun x : ℝ => p.eval x / (1 - x) ^ m)
      (((Polynomial.derivative p).eval t * (1 - t) + (m : ℝ) * p.eval t) / (1 - t) ^ (m + 1)) t := by
    have h1 : HasDerivAt (fun x : ℝ => p.eval x) ((Polynomial.derivative p).eval t) t :=
      p.hasDerivAt t
    have h2 : HasDerivAt (fun x : ℝ => (1 - x) ^ m) (-(m : ℝ) * (1 - t) ^ (m - 1)) t := by
      have hs : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact ((hasDerivAt_pow m (1 - t)).comp t hs).congr_deriv (by ring)
    refine (h1.fun_div h2 (pow_ne_zero m h1t)).congr_deriv ?_
    cases m with
    | zero => simp [mul_div_cancel_right₀ _ h1t]
    | succ k =>
      simp only [Nat.add_sub_cancel]
      have hpow2 : ((1 - t) ^ (k + 1)) ^ 2 = (1 - t) ^ (k + 1) * (1 - t) ^ k * (1 - t) := by
        rw [sq, pow_succ (1 - t) k]; ring
      field_simp
      rw [hpow2]; ring
  have hev : (fun x : ℝ => ∑' n : ℕ, a n * (x * Real.exp (-x)) ^ n) =ᶠ[nhds t]
      (fun x : ℝ => p.eval x / (1 - x) ^ m) := by
    filter_upwards [isOpen_Ioo.mem_nhds ⟨hlo_lt, ht_lt⟩] with x hx
    exact heq x ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have hd_eq : (∑' n : ℕ, a n * ((n : ℝ) * (t * Real.exp (-t)) ^ (n - 1) * ((1 - t) * Real.exp (-t)))) =
      ((Polynomial.derivative p).eval t * (1 - t) + (m : ℝ) * p.eval t) / (1 - t) ^ (m + 1) :=
    (hd_tsum.congr_of_eventuallyEq hev.symm).unique hd_rhs
  have hscale : ∑' n : ℕ, (n : ℝ) * a n * (t * Real.exp (-t)) ^ n =
      (t / (1 - t)) * ∑' n : ℕ, a n * ((n : ℝ) * (t * Real.exp (-t)) ^ (n - 1) * ((1 - t) * Real.exp (-t))) := by
    rw [← tsum_mul_left]
    congr 1; ext n
    cases n with
    | zero => simp
    | succ k =>
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [h1t]
  rw [hscale, hd_eq]
  simp only [Polynomial.eval_mul, Polynomial.eval_X, Polynomial.eval_add,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_C]
  rw [show (1 - t) ^ (m + 2) = (1 - t) * (1 - t) ^ (m + 1) by rw [pow_succ']]
  field_simp

noncomputable def expPS (a : ℝ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => a ^ n / (n.factorial : ℝ)

noncomputable def invOneSubSucc (c : ℕ) : PowerSeries ℝ :=
  PowerSeries.mk fun n => (Nat.choose (c + n) n : ℝ)

lemma t_mul_exp_neg_eq_iff {u t : ℝ} (hu0 : 0 ≤ u) (hu1 : u ≤ 1) (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : u * Real.exp (-u) = t * Real.exp (-t)) : u = t :=
  strictMonoOn_mul_exp_neg.injOn ⟨hu0, hu1⟩ ⟨ht0, ht1⟩ h

lemma pow_hasSum_of_series {T : PowerSeries ℝ} {z S : ℝ}
    (hTnn : ∀ n, 0 ≤ T.coeff n) (hz : 0 ≤ z)
    (hS : HasSum (fun n : ℕ => T.coeff n * z ^ n) S) (k : ℕ) :
    HasSum (fun n : ℕ => (T ^ k).coeff n * z ^ n) (S ^ k) := by
  induction k with
  | zero =>
    simp only [pow_zero]
    have : (fun n : ℕ => (1 : PowerSeries ℝ).coeff n * z ^ n) = fun n => if n = 0 then (1 : ℝ) else 0 := by
      ext n; rw [PowerSeries.coeff_one]; split_ifs with h <;> simp [h]
    rw [this]
    exact hasSum_ite_eq 0 1
  | succ k ih =>
    rw [pow_succ, pow_succ]
    have hf_nn : ∀ n, 0 ≤ (T ^ k).coeff n * z ^ n := fun n => by
      have hTk : 0 ≤ (T ^ k).coeff n := by
        clear ih
        induction k generalizing n with
        | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
        | succ m ihm =>
          rw [pow_succ, PowerSeries.coeff_mul]
          exact Finset.sum_nonneg fun x _ => mul_nonneg (ihm x.1) (hTnn x.2)
      exact mul_nonneg hTk (pow_nonneg hz n)
    have hg_nn : ∀ n, 0 ≤ T.coeff n * z ^ n := fun n => mul_nonneg (hTnn n) (pow_nonneg hz n)
    have hf_norm : Summable (fun n => ‖(T ^ k).coeff n * z ^ n‖) :=
      ih.summable.congr fun n => (Real.norm_of_nonneg (hf_nn n)).symm
    have hg_norm : Summable (fun n => ‖T.coeff n * z ^ n‖) :=
      hS.summable.congr fun n => (Real.norm_of_nonneg (hg_nn n)).symm
    have hprod_s := summable_sum_mul_antidiagonal_of_summable_norm' hf_norm ih.summable hg_norm hS.summable
    have hprod_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hf_norm hg_norm
    rw [ih.tsum_eq, hS.tsum_eq] at hprod_eq
    have hprod := hprod_s.hasSum
    rw [← hprod_eq] at hprod
    refine hprod.congr_fun fun n => ?_
    rw [PowerSeries.coeff_mul, Finset.sum_mul]
    apply Finset.sum_congr rfl; intro x hx
    have hx' : x.1 + x.2 = n := by simpa [Finset.mem_antidiagonal] using hx
    rw [← hx', pow_add]; ring

lemma coeff_T_pow_nonneg {T : PowerSeries ℝ} (hTnn : ∀ n, 0 ≤ T.coeff n) (k n : ℕ) :
    0 ≤ (T ^ k).coeff n := by
  induction k generalizing n with
  | zero => simp [PowerSeries.coeff_one]; split_ifs <;> norm_num
  | succ k ih =>
    rw [pow_succ, PowerSeries.coeff_mul]
    exact Finset.sum_nonneg fun x _ => mul_nonneg (ih x.1) (hTnn x.2)

lemma coeff_T_pow_eq_zero_of_lt {T : PowerSeries ℝ} (hT0 : T.coeff 0 = 0) {k n : ℕ} (h : n < k) :
    (T ^ k).coeff n = 0 := by
  have hconst : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hT0]
  obtain ⟨q, hq⟩ := PowerSeries.X_dvd_iff.mpr hconst
  rw [hq, mul_pow, PowerSeries.coeff_X_pow_mul']
  simp [not_le.mpr h]

theorem T_eval_eq {T : PowerSeries ℝ}
    (hT0 : T.coeff 0 = 0) (hTnn : ∀ n, 0 ≤ T.coeff n)
    (hTbd : ∀ n, T.coeff n ≤ Real.exp (n : ℝ))
    (hTeq : T = PowerSeries.X * (expPS 1).subst T) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1, ∑' n : ℕ, T.coeff n * (t * Real.exp (-t)) ^ n = t := by
  have hTconst : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hT0]
  have hTsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero hTconst
  let S : ℝ → ℝ := fun x => ∑' n : ℕ, T.coeff n * (x * Real.exp (-x)) ^ n
  have hS_sum : ∀ x ∈ Set.Ico (0 : ℝ) 1, Summable (fun n : ℕ => T.coeff n * (x * Real.exp (-x)) ^ n) := by
    intro x hx
    by_cases hx0 : x = 0
    · subst hx0
      refine summable_of_ne_finset_zero (s := {0}) fun n hn => ?_
      have hne : n ≠ 0 := Finset.notMem_singleton.mp hn
      simp [hne]
    · have hx_pos : 0 < x := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      have hr : x * Real.exp (1 - x) < 1 := mul_exp_one_sub_lt_one hx_pos hx.2
      refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hTnn n) (pow_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le) n)) ?_
        (summable_geometric_of_lt_one (mul_nonneg hx_pos.le (Real.exp_pos _).le) hr)
      intro n
      have hexp : Real.exp (n : ℝ) * (x * Real.exp (-x)) ^ n = (x * Real.exp (1 - x)) ^ n := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          mul_left_comm (Real.exp (n : ℝ)), ← Real.exp_add]
        congr 2; ring
      rw [← hexp]
      exact mul_le_mul_of_nonneg_right (hTbd n) (pow_nonneg (mul_nonneg hx_pos.le (Real.exp_pos _).le) n)
  have hS_eq : ∀ x ∈ Set.Ico (0 : ℝ) 1, (x * Real.exp (-x)) * Real.exp (S x) = S x := by
    intro x hx
    let z : ℝ := x * Real.exp (-x)
    have hz : 0 ≤ z := mul_nonneg hx.1 (Real.exp_pos _).le
    have hSz : HasSum (fun n : ℕ => T.coeff n * z ^ n) (S x) := (hS_sum x hx).hasSum
    have hexp_sum : HasSum (fun k : ℕ => (k.factorial : ℝ)⁻¹ * (S x) ^ k) (Real.exp (S x)) := by
      rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
      refine (Real.summable_pow_div_factorial (S x)).hasSum.congr_fun fun k => by ring
    have hinner : ∀ k : ℕ, HasSum (fun n : ℕ => (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n))
        ((k.factorial : ℝ)⁻¹ * (S x) ^ k) := fun k =>
      (pow_hasSum_of_series hTnn hz hSz k).mul_left _
    have hdouble_nn : ∀ k n : ℕ, 0 ≤ (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n) := fun k n =>
      mul_nonneg (by positivity) (mul_nonneg (coeff_T_pow_nonneg hTnn k n) (pow_nonneg hz n))
    have hsum_rows : ∀ k : ℕ, Summable (fun n : ℕ => (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n)) :=
      fun k => (hinner k).summable
    have hsum_row_tsums : Summable (fun k : ℕ => ∑' n : ℕ, (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n)) := by
      have : (fun k : ℕ => ∑' n : ℕ, (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n)) =
          fun k : ℕ => (k.factorial : ℝ)⁻¹ * (S x) ^ k := funext fun k => (hinner k).tsum_eq
      rw [this]; exact hexp_sum.summable
    have hprod_sum : Summable (Function.uncurry fun k n : ℕ => (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n)) :=
      (summable_prod_of_nonneg (fun p => hdouble_nn p.1 p.2)).mpr ⟨hsum_rows, hsum_row_tsums⟩
    have hswap : (∑' k : ℕ, ∑' n : ℕ, (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n)) =
        ∑' n : ℕ, ∑' k : ℕ, (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n) :=
      (Summable.tsum_comm hprod_sum).symm
    have hexp_val : Real.exp (S x) = ∑' n : ℕ, PowerSeries.coeff n ((expPS 1).subst T) * z ^ n := by
      rw [← hexp_sum.tsum_eq]
      have h1 : (∑' k : ℕ, (k.factorial : ℝ)⁻¹ * (S x) ^ k) =
          ∑' k : ℕ, ∑' n : ℕ, (k.factorial : ℝ)⁻¹ * ((T ^ k).coeff n * z ^ n) := by
        congr 1; ext k; exact (hinner k).tsum_eq.symm
      rw [h1, hswap]
      congr 1; ext n
      rw [PowerSeries.coeff_subst' hTsub]
      rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
      · rw [tsum_eq_sum (s := range (n + 1))]
        · rw [Finset.sum_mul]
          apply Finset.sum_congr rfl; intro k _
          simp [expPS, smul_eq_mul]; ring
        · intro k hk
          have hlt : n < k := by simp only [mem_range, not_lt] at hk; omega
          rw [coeff_T_pow_eq_zero_of_lt hT0 hlt, zero_mul, mul_zero]
      · intro k hk
        simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hk
        simp only [mem_coe, mem_range]
        by_contra hge; push_neg at hge
        exact hk.2 (coeff_T_pow_eq_zero_of_lt hT0 (by omega))
    rw [hexp_val, ← tsum_mul_left]
    have hshift : (∑' n : ℕ, z * (PowerSeries.coeff n ((expPS 1).subst T) * z ^ n)) =
        ∑' n : ℕ, T.coeff (n + 1) * z ^ (n + 1) := by
      congr 1; ext n
      conv_rhs => rw [hTeq]
      rw [PowerSeries.coeff_succ_X_mul, pow_succ']; ring
    rw [hshift]
    have h0 : T.coeff 0 * z ^ 0 = 0 := by simp [hT0]
    have := (hS_sum x hx).tsum_eq_zero_add
    dsimp only [S] at this ⊢
    rw [this, h0, zero_add]
  intro t ht
  have hS_cont : ContinuousOn S (Set.Icc 0 t) := by
    have hr : t * Real.exp (1 - t) < 1 := mul_exp_one_sub_lt_one ht.1 ht.2
    have hM : Summable (fun n : ℕ => (t * Real.exp (1 - t)) ^ n) :=
      summable_geometric_of_lt_one (mul_nonneg ht.1.le (Real.exp_pos _).le) hr
    have hu : TendstoUniformlyOn (fun k x => ∑ n ∈ range k, T.coeff n * (x * Real.exp (-x)) ^ n)
        S atTop (Set.Icc 0 t) := by
      refine tendstoUniformlyOn_tsum_nat hM fun n x hx => ?_
      have hnn : 0 ≤ T.coeff n * (x * Real.exp (-x)) ^ n :=
        mul_nonneg (hTnn n) (pow_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le) n)
      rw [Real.norm_of_nonneg hnn]
      have hze : x * Real.exp (-x) ≤ t * Real.exp (-t) :=
        strictMonoOn_mul_exp_neg.monotoneOn ⟨hx.1, hx.2.trans ht.2.le⟩ ⟨ht.1.le, ht.2.le⟩ hx.2
      have hexp : Real.exp (n : ℝ) * (t * Real.exp (-t)) ^ n = (t * Real.exp (1 - t)) ^ n := by
        rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
          mul_left_comm (Real.exp (n : ℝ)), ← Real.exp_add]
        congr 2; ring
      calc T.coeff n * (x * Real.exp (-x)) ^ n
          ≤ Real.exp (n : ℝ) * (t * Real.exp (-t)) ^ n :=
            mul_le_mul (hTbd n) (pow_le_pow_left₀ (mul_nonneg hx.1 (Real.exp_pos _).le) hze n)
              (pow_nonneg (mul_nonneg hx.1 (Real.exp_pos _).le) n) (Real.exp_pos _).le
        _ = (t * Real.exp (1 - t)) ^ n := hexp
    exact hu.continuousOn (Filter.Frequently.of_forall fun k =>
      continuousOn_finset_sum (range k) (f := fun n x => T.coeff n * (x * Real.exp (-x)) ^ n)
        fun n _ => by fun_prop)
  have hS0 : S 0 = 0 := by
    dsimp only [S]
    have : (fun n : ℕ => T.coeff n * (0 * Real.exp (-0)) ^ n) = fun _ => 0 := by
      ext n; cases n with
      | zero => simp [hT0]
      | succ n => simp
    rw [this, tsum_zero]
  have hS_ne_one : ∀ x ∈ Set.Icc (0 : ℝ) t, S x ≠ 1 := by
    intro x hx h1
    have hmul := hS_eq x ⟨hx.1, lt_of_le_of_lt hx.2 ht.2⟩
    rw [h1] at hmul
    have hx_lt : x * Real.exp (-x) < Real.exp (-1) := by
      by_cases hx0 : x = 0
      · subst hx0; simp [Real.exp_pos]
      · exact mul_exp_neg_lt_exp_neg_one (lt_of_le_of_ne hx.1 (Ne.symm hx0)) (lt_of_le_of_lt hx.2 ht.2)
    have : (x * Real.exp (-x)) * Real.exp 1 < 1 := by
      have := mul_lt_mul_of_pos_right hx_lt (Real.exp_pos 1)
      rw [← Real.exp_add] at this; simpa using this
    linarith
  have hSt_lt : S t < 1 := by
    by_contra hge; push_neg at hge
    have hmem : (1 : ℝ) ∈ Set.Icc (S 0) (S t) := ⟨by linarith, hge⟩
    obtain ⟨c, hc, hSc⟩ := intermediate_value_Icc ht.1.le hS_cont hmem
    exact hS_ne_one c hc hSc
  have hSt_nn : 0 ≤ S t := tsum_nonneg fun n => mul_nonneg (hTnn n) (pow_nonneg (mul_nonneg ht.1.le (Real.exp_pos _).le) n)
  have hrel : S t * Real.exp (-S t) = t * Real.exp (-t) := by
    have h1 := hS_eq t ⟨ht.1.le, ht.2⟩
    have h2 := congrArg (· * Real.exp (-S t)) h1
    rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one] at h2
    exact h2.symm
  exact t_mul_exp_neg_eq_iff hSt_nn hSt_lt.le ht.1.le ht.2.le hrel

theorem Astar_eval_eq {T : PowerSeries ℝ}
    (hT0 : T.coeff 0 = 0) (hTnn : ∀ n, 0 ≤ T.coeff n)
    (hTbd : ∀ n, T.coeff n ≤ Real.exp (n : ℝ))
    (hTeq : T = PowerSeries.X * (expPS 1).subst T) :
    ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, PowerSeries.coeff n ((PowerSeries.X ^ 2 * invOneSubSucc 1).subst T) *
        (t * Real.exp (-t)) ^ n = t ^ 2 / (1 - t) ^ 2 := by
  have hTconst : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hT0]
  have hTsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero hTconst
  intro t ht
  let z : ℝ := t * Real.exp (-t)
  have hz : 0 ≤ z := mul_nonneg ht.1.le (Real.exp_pos _).le
  have hS_val : ∑' n : ℕ, T.coeff n * z ^ n = t := T_eval_eq hT0 hTnn hTbd hTeq t ht
  have hS_sum : Summable (fun n : ℕ => T.coeff n * z ^ n) := by
    have hr : t * Real.exp (1 - t) < 1 := mul_exp_one_sub_lt_one ht.1 ht.2
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (hTnn n) (pow_nonneg hz n)) ?_
      (summable_geometric_of_lt_one (mul_nonneg ht.1.le (Real.exp_pos _).le) hr)
    intro n
    have hexp : Real.exp (n : ℝ) * z ^ n = (t * Real.exp (1 - t)) ^ n := by
      dsimp only [z]
      rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
        mul_left_comm (Real.exp (n : ℝ)), ← Real.exp_add]
      congr 2; ring
    rw [← hexp]
    exact mul_le_mul_of_nonneg_right (hTbd n) (pow_nonneg hz n)
  have hS_has : HasSum (fun n : ℕ => T.coeff n * z ^ n) t := by
    rw [← hS_val]; exact hS_sum.hasSum
  have hcoeff_H : ∀ k : ℕ, (PowerSeries.X ^ 2 * invOneSubSucc 1).coeff k =
      if 2 ≤ k then ((k - 1 : ℕ) : ℝ) else 0 := by
    intro k
    rw [PowerSeries.coeff_X_pow_mul']
    split_ifs with h
    · simp only [invOneSubSucc, PowerSeries.coeff_mk]
      have : Nat.choose (1 + (k - 2)) (k - 2) = k - 1 := by
        rw [show 1 + (k - 2) = (k - 2) + 1 by omega, Nat.choose_succ_self_right]; omega
      exact_mod_cast this
    · rfl
  have hinner : ∀ k : ℕ, HasSum (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n))
      (((k + 1 : ℕ) : ℝ) * t ^ (k + 2)) := fun k =>
    (pow_hasSum_of_series hTnn hz hS_has (k + 2)).mul_left _
  have hgeom : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * t ^ (k + 2)) (t ^ 2 / (1 - t) ^ 2) := by
    have h1 : HasSum (fun k : ℕ => t ^ k) (1 - t)⁻¹ := hasSum_geometric_of_lt_one ht.1.le ht.2
    have h1_norm : Summable (fun k : ℕ => ‖t ^ k‖) :=
      h1.summable.congr fun k => (Real.norm_of_nonneg (pow_nonneg ht.1.le k)).symm
    have h2_s := summable_sum_mul_antidiagonal_of_summable_norm' h1_norm h1.summable h1_norm h1.summable
    have h2_eq := tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm h1_norm h1_norm
    rw [h1.tsum_eq] at h2_eq
    have h2 := h2_s.hasSum
    rw [← h2_eq] at h2
    have h2' : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * t ^ k) ((1 - t)⁻¹ * (1 - t)⁻¹) := by
      refine h2.congr_fun fun k => ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
      have : ∑ i ∈ range (k + 1), t ^ i * t ^ (k - i) = ∑ _i ∈ range (k + 1), t ^ k := by
        apply Finset.sum_congr rfl; intro i hi
        rw [← pow_add, show i + (k - i) = k by have := Finset.mem_range.mp hi; omega]
      rw [this]; simp
    have h3 := h2'.mul_left (t ^ 2)
    have h4 : HasSum (fun k : ℕ => ((k + 1 : ℕ) : ℝ) * t ^ (k + 2))
        (t ^ 2 * ((1 - t)⁻¹ * (1 - t)⁻¹)) :=
      h3.congr_fun fun k => by rw [pow_add]; ring
    rwa [← sq, inv_pow, ← div_eq_mul_inv] at h4
  have hsum_rows : ∀ k : ℕ, Summable (fun n : ℕ => ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n)) :=
    fun k => (hinner k).summable
  have hsum_row_tsums : Summable (fun k : ℕ => ∑' n : ℕ, ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n)) := by
    have : (fun k : ℕ => ∑' n : ℕ, ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n)) =
        fun k : ℕ => ((k + 1 : ℕ) : ℝ) * t ^ (k + 2) := funext fun k => (hinner k).tsum_eq
    rw [this]; exact hgeom.summable
  have hprod_sum : Summable (Function.uncurry fun k n : ℕ => ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n)) :=
    (summable_prod_of_nonneg (fun p => mul_nonneg (by positivity)
      (mul_nonneg (coeff_T_pow_nonneg hTnn _ _) (pow_nonneg hz _)))).mpr ⟨hsum_rows, hsum_row_tsums⟩
  have hswap : (∑' k : ℕ, ∑' n : ℕ, ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n)) =
      ∑' n : ℕ, ∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n) :=
    (Summable.tsum_comm hprod_sum).symm
  rw [← hgeom.tsum_eq]
  have h1 : (∑' k : ℕ, ((k + 1 : ℕ) : ℝ) * t ^ (k + 2)) =
      ∑' k : ℕ, ∑' n : ℕ, ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n) := by
    congr 1; ext k; exact (hinner k).tsum_eq.symm
  rw [h1, hswap]
  congr 1; ext n
  rw [PowerSeries.coeff_subst' hTsub]
  rw [finsum_eq_sum_of_support_subset (s := range (n + 1))]
  · rw [tsum_eq_sum (s := range (n + 1))]
    · rw [Finset.sum_mul]
      have hdrop : ∑ d ∈ range (n + 1), (PowerSeries.X ^ 2 * invOneSubSucc 1).coeff d • (T ^ d).coeff n * z ^ n =
          ∑ k ∈ range (n + 1), ((k + 1 : ℕ) : ℝ) * ((T ^ (k + 2)).coeff n * z ^ n) := by
        cases n with
        | zero => simp [hcoeff_H, coeff_T_pow_eq_zero_of_lt hT0]
        | succ m =>
          cases m with
          | zero =>
            simp [Finset.sum_range_succ, hcoeff_H, coeff_T_pow_eq_zero_of_lt hT0]
          | succ m =>
            conv_lhs => rw [Finset.sum_range_succ', Finset.sum_range_succ']
            simp only [hcoeff_H, show ¬ (2 ≤ 0) by omega, show ¬ (2 ≤ 1) by omega, ↓reduceIte,
              zero_smul, zero_mul, add_zero]
            conv_rhs => rw [Finset.sum_range_succ, Finset.sum_range_succ]
            simp only [coeff_T_pow_eq_zero_of_lt hT0 (by omega : m + 2 < m + 1 + 2),
              coeff_T_pow_eq_zero_of_lt hT0 (by omega : m + 2 < m + 2 + 2), zero_mul, mul_zero, add_zero]
            apply Finset.sum_congr rfl; intro k _
            simp only [show 2 ≤ k + 1 + 1 by omega, ↓reduceIte, smul_eq_mul,
              show k + 1 + 1 - 1 = k + 1 by omega]
            ring
      exact hdrop
    · intro k hk
      have hlt : n < k + 2 := by simp only [mem_range, not_lt] at hk; omega
      simp [coeff_T_pow_eq_zero_of_lt hT0 hlt]
  · intro d hd
    simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
    simp only [mem_coe, mem_range]
    by_contra hge; push_neg at hge
    exact hd.2 (coeff_T_pow_eq_zero_of_lt hT0 (by omega))

lemma summable_pow_mul_geom_pred {θ : ℝ} (hθ0 : 0 ≤ θ) (hθ1 : θ < 1) (k : ℕ) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * θ ^ (n - 1)) := by
  by_cases hθz : θ = 0
  · subst hθz
    refine summable_of_ne_finset_zero (s := {0, 1}) fun n hn => ?_
    simp only [mem_insert, mem_singleton, not_or] at hn
    have hge : 1 ≤ n - 1 := by omega
    rw [zero_pow (by omega), mul_zero]
  · have hθ_pos : 0 < θ := lt_of_le_of_ne hθ0 (Ne.symm hθz)
    have hbase := (summable_pow_mul_geom hθ0 hθ1 k).mul_left θ⁻¹
    refine Summable.of_nonneg_of_le (fun n => by positivity) ?_
      (hbase.add (summable_of_ne_finset_zero (s := {0}) (f := fun n => if n = 0 then (0 : ℝ) ^ k else 0)
        (fun n hn => if_neg (Finset.notMem_singleton.mp hn))))
    intro n
    cases n with
    | zero => simp; positivity
    | succ m =>
      simp only [Nat.succ_ne_zero, ↓reduceIte, add_zero, Nat.add_sub_cancel]
      have hpow : θ⁻¹ * θ ^ (m + 1) = θ ^ m := by
        rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ hθ_pos.ne', one_mul]
      apply le_of_eq
      calc ((m + 1 : ℕ) : ℝ) ^ k * θ ^ m
          = ((m + 1 : ℕ) : ℝ) ^ k * (θ⁻¹ * θ ^ (m + 1)) := by rw [hpow]
        _ = θ⁻¹ * (((m + 1 : ℕ) : ℝ) ^ k * θ ^ (m + 1)) := by ring

theorem moment_Q {T : PowerSeries ℝ}
    (hT0 : T.coeff 0 = 0) (hTnn : ∀ n, 0 ≤ T.coeff n)
    (hTbd : ∀ n, T.coeff n ≤ Real.exp (n : ℝ))
    (hTeq : T = PowerSeries.X * (expPS 1).subst T) :
    ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, (n : ℝ) ^ (k + 1) * T.coeff n * (t * Real.exp (-t)) ^ n =
        (Qpoly k).eval t / (1 - t) ^ (2 * k + 1) := by
  have hdom : ∀ (j : ℕ) (r : ℝ), 0 ≤ r → r < Real.exp (-1) →
      Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) ^ j * T.coeff n) * r ^ (n - 1)) := by
    intro j r hr0 hr1
    set θ := r * Real.exp 1
    have hθ0 : 0 ≤ θ := by positivity
    have hθ1 : θ < 1 := by
      have := mul_lt_mul_of_pos_right hr1 (Real.exp_pos 1)
      rw [← Real.exp_add] at this; simpa [θ] using this
    have hs := (summable_pow_mul_geom_pred hθ0 hθ1 (j + 1)).mul_left (Real.exp 1)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) j) (hTnn n))) (pow_nonneg hr0 _)) ?_ hs
    intro n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hexp : Real.exp ((m + 1 : ℕ) : ℝ) * r ^ m = Real.exp 1 * θ ^ m := by
        dsimp only [θ]
        rw [mul_pow, ← Real.exp_nat_mul]
        have h1 : Real.exp ((m + 1 : ℕ) : ℝ) = Real.exp 1 * Real.exp ((m : ℝ) * 1) := by
          rw [← Real.exp_add]; congr 1; push_cast; ring
        rw [h1]; ring
      calc ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ j * T.coeff (m + 1)) * r ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ j * Real.exp ((m + 1 : ℕ) : ℝ)) * r ^ m := by
            gcongr; exact hTbd _
        _ = ((m + 1 : ℕ) : ℝ) ^ (j + 1) * (Real.exp ((m + 1 : ℕ) : ℝ) * r ^ m) := by
            rw [pow_succ']; ring
        _ = Real.exp 1 * (((m + 1 : ℕ) : ℝ) ^ (j + 1) * θ ^ m) := by rw [hexp]; ring
  intro k
  induction k with
  | zero =>
    intro t ht
    have hstep := moment_step (a := fun n => T.coeff n) (p := Polynomial.X) (m := 0)
      hTnn (fun r hr0 hr1 => by
        simpa using hdom 0 r hr0 hr1)
      (fun x hx => by
        simpa using T_eval_eq hT0 hTnn hTbd hTeq x hx) t ht
    have hpoly : (Polynomial.X * (Polynomial.derivative Polynomial.X * (1 - Polynomial.X) +
        Polynomial.C ((0 : ℕ) : ℝ) * Polynomial.X)).eval t = (Qpoly 0).eval t * (1 - t) := by
      simp [Qpoly]
    rw [hpoly] at hstep
    have h1t : (1 - t) ≠ 0 := by linarith [ht.2]
    have hdiv : (Qpoly 0).eval t * (1 - t) / (1 - t) ^ (0 + 2) = (Qpoly 0).eval t / (1 - t) ^ 1 := by
      rw [show 0 + 2 = 2 by rfl, sq, pow_one]; field_simp
    simpa [pow_one] using hstep.trans hdiv
  | succ k ih =>
    intro t ht
    have hstep := moment_step (a := fun n => (n : ℝ) ^ (k + 1) * T.coeff n)
      (p := Qpoly k) (m := 2 * k + 1)
      (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (hTnn n))
      (hdom (k + 1)) ih t ht
    have hcast : ((2 * k + 1 : ℕ) : ℝ) = 2 * (k : ℝ) + 1 := by push_cast; ring
    have heq_sum : (∑' n : ℕ, (n : ℝ) ^ (k + 1 + 1) * T.coeff n * (t * Real.exp (-t)) ^ n) =
        ∑' n : ℕ, (n : ℝ) * ((n : ℝ) ^ (k + 1) * T.coeff n) * (t * Real.exp (-t)) ^ n := by
      congr 1; ext n; rw [pow_succ']; ring
    rw [heq_sum, hstep, hcast]
    simp only [Qpoly, show 2 * k + 1 + 2 = 2 * (k + 1) + 1 by omega]

theorem moment_R {T : PowerSeries ℝ}
    (hT0 : T.coeff 0 = 0) (hTnn : ∀ n, 0 ≤ T.coeff n)
    (hTbd : ∀ n, T.coeff n ≤ Real.exp (n : ℝ))
    (hTeq : T = PowerSeries.X * (expPS 1).subst T) :
    let Astar_num : ℕ → ℝ := fun n => PowerSeries.coeff n ((PowerSeries.X ^ 2 * invOneSubSucc 1).subst T)
    ∀ k : ℕ, ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      ∑' n : ℕ, (n : ℝ) ^ k * Astar_num n * (t * Real.exp (-t)) ^ n =
        (Rpoly k).eval t / (1 - t) ^ (2 * k + 2) := by
  intro Astar_num
  have hTconst : PowerSeries.constantCoeff T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, hT0]
  have hTsub : PowerSeries.HasSubst T := PowerSeries.HasSubst.of_constantCoeff_zero hTconst
  have hAnn : ∀ n, 0 ≤ Astar_num n := by
    intro n
    dsimp only [Astar_num]
    rw [PowerSeries.coeff_subst' hTsub, finsum_eq_sum_of_support_subset (s := range (n + 1))]
    · apply Finset.sum_nonneg; intro d _
      rw [smul_eq_mul]
      refine mul_nonneg ?_ (coeff_T_pow_nonneg hTnn d n)
      rw [PowerSeries.coeff_X_pow_mul']
      split_ifs
      · simp [invOneSubSucc]
      · rfl
    · intro d hd
      simp only [Function.mem_support, ne_eq, smul_eq_mul, mul_eq_zero, not_or] at hd
      simp only [mem_coe, mem_range]
      by_contra hge; push_neg at hge
      exact hd.2 (coeff_T_pow_eq_zero_of_lt hT0 (by omega))
  have hdom : ∀ (j : ℕ) (r : ℝ), 0 ≤ r → r < Real.exp (-1) →
      Summable (fun n : ℕ => (n : ℝ) * ((n : ℝ) ^ j * Astar_num n) * r ^ (n - 1)) := by
    intro j r hr0 hr1
    let z1 : ℝ := (r + Real.exp (-1)) / 2
    have hz1_gt : r < z1 := by dsimp only [z1]; linarith
    have hz1_lt : z1 < Real.exp (-1) := by dsimp only [z1]; linarith
    have hz1_pos : 0 < z1 := lt_of_le_of_lt hr0 hz1_gt
    have hcont : ContinuousOn (fun x : ℝ => x * Real.exp (-x)) (Set.Icc 0 1) := by fun_prop
    have hmem : z1 ∈ Set.Icc ((0 : ℝ) * Real.exp (-0)) ((1 : ℝ) * Real.exp (-1)) := by
      simp only [zero_mul, one_mul, Set.mem_Icc]
      exact ⟨hz1_pos.le, hz1_lt.le⟩
    obtain ⟨t1, ht1_cc, ht1_eq⟩ := intermediate_value_Icc (by norm_num : (0 : ℝ) ≤ 1) hcont hmem
    dsimp only at ht1_eq
    have ht1_pos : 0 < t1 := by
      by_contra hle; push_neg at hle
      have h0 : t1 = 0 := le_antisymm hle ht1_cc.1
      rw [h0, zero_mul] at ht1_eq; linarith
    have ht1_lt : t1 < 1 := by
      by_contra hge; push_neg at hge
      have h1 : t1 = 1 := le_antisymm ht1_cc.2 hge
      rw [h1, one_mul] at ht1_eq; linarith
    have hA_eval := Astar_eval_eq hT0 hTnn hTbd hTeq t1 ⟨ht1_pos, ht1_lt⟩
    rw [ht1_eq] at hA_eval
    have hA_pos : 0 < ∑' n : ℕ, Astar_num n * z1 ^ n := by
      rw [hA_eval]; exact div_pos (sq_pos_of_pos ht1_pos) (sq_pos_of_pos (by linarith))
    have hA_sum : Summable (fun n : ℕ => Astar_num n * z1 ^ n) := by
      by_contra h
      rw [tsum_eq_zero_of_not_summable h] at hA_pos
      exact lt_irrefl 0 hA_pos
    set C := t1 ^ 2 / (1 - t1) ^ 2
    have hbd_term : ∀ n, Astar_num n * z1 ^ n ≤ C := fun n => by
      rw [← hA_eval]
      exact hA_sum.le_tsum n (fun m _ => mul_nonneg (hAnn m) (pow_nonneg hz1_pos.le m))
    set θ := r / z1
    have hθ0 : 0 ≤ θ := div_nonneg hr0 hz1_pos.le
    have hθ1 : θ < 1 := (div_lt_one hz1_pos).mpr hz1_gt
    have hs := (summable_pow_mul_geom_pred hθ0 hθ1 (j + 1)).mul_left (C / z1)
    refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (Nat.cast_nonneg n)
      (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) j) (hAnn n))) (pow_nonneg hr0 _)) ?_ hs
    intro n
    cases n with
    | zero => simp
    | succ m =>
      simp only [Nat.add_sub_cancel]
      have hAn : Astar_num (m + 1) ≤ C / z1 ^ (m + 1) :=
        (le_div_iff₀ (pow_pos hz1_pos (m + 1))).mpr (hbd_term (m + 1))
      have hrat : C / z1 ^ (m + 1) * r ^ m = (C / z1) * θ ^ m := by
        have halg : ∀ a b c : ℝ, a / b ^ (m + 1) * c ^ m = (a / b) * (c / b) ^ m := fun a b c => by
          rw [pow_succ', div_pow]; ring
        exact halg C z1 r
      calc ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ j * Astar_num (m + 1)) * r ^ m
          ≤ ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ) ^ j * (C / z1 ^ (m + 1))) * r ^ m := by
            gcongr
        _ = ((m + 1 : ℕ) : ℝ) ^ (j + 1) * (C / z1 ^ (m + 1) * r ^ m) := by
            rw [pow_succ']; ring
        _ = (C / z1) * (((m + 1 : ℕ) : ℝ) ^ (j + 1) * θ ^ m) := by rw [hrat]; ring
  intro k
  induction k with
  | zero =>
    intro t ht
    simpa [Rpoly] using Astar_eval_eq hT0 hTnn hTbd hTeq t ht
  | succ k ih =>
    intro t ht
    have hstep := moment_step (a := fun n => (n : ℝ) ^ k * Astar_num n)
      (p := Rpoly k) (m := 2 * k + 2)
      (fun n => mul_nonneg (pow_nonneg (Nat.cast_nonneg n) _) (hAnn n))
      (hdom k) ih t ht
    have hcast : ((2 * k + 2 : ℕ) : ℝ) = 2 * (k : ℝ) + 2 := by push_cast; ring
    have heq_sum : (∑' n : ℕ, (n : ℝ) ^ (k + 1) * Astar_num n * (t * Real.exp (-t)) ^ n) =
        ∑' n : ℕ, (n : ℝ) * ((n : ℝ) ^ k * Astar_num n) * (t * Real.exp (-t)) ^ n := by
      congr 1; ext n; rw [pow_succ']; ring
    rw [heq_sum, hstep, hcast]
    simp only [Rpoly, show 2 * k + 2 + 2 = 2 * (k + 1) + 2 by omega]

lemma markov_tail_10 {u X : ℝ} (hX : 0 < X) (hu : X ^ ((1 : ℝ) / 10) < u) :
    1 ≤ u ^ 10 / X := by
  have hu0 : 0 ≤ u := le_trans (Real.rpow_nonneg hX.le _) hu.le
  rw [one_le_div hX]
  have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hX.le _) hu.le 10
  rw [← Real.rpow_natCast, ← Real.rpow_mul hX.le] at h1
  norm_num at h1
  exact h1

lemma markov_tail_20 {u X : ℝ} (hX : 0 < X) (hu : X ^ ((1 : ℝ) / 10) < u) :
    1 ≤ u ^ 20 / X ^ 2 := by
  have h10 := markov_tail_10 hX hu
  have hsq : (1 : ℝ) ^ 2 ≤ (u ^ 10 / X) ^ 2 := pow_le_pow_left₀ (by norm_num) h10 2
  rw [div_pow, ← pow_mul] at hsq
  simpa using hsq

end A096537Moments

namespace A096537WFull

open Finset Filter Real Stirling

noncomputable def rho : ℝ := 1 - Real.exp (-1)

lemma rho_pos : 0 < rho := by
  unfold rho; linarith [Real.exp_lt_one_iff.mpr (by norm_num : (-1 : ℝ) < 0)]

lemma rho_lt_one : rho < 1 := by
  unfold rho; linarith [Real.exp_pos (-1)]

lemma rho_ge_half : (1 / 2 : ℝ) ≤ rho := by
  unfold rho
  have h : Real.exp (-1) ≤ 1 / 2 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos 1) (by norm_num)]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  linarith

noncomputable def qFun (t : ℝ) : ℝ := (1 - Real.exp (t - 1)) / t
noncomputable def DFun (t : ℝ) : ℝ := 1 - (1 - t) * Real.exp (t - 1)
noncomputable def hFun (δ : ℝ) : ℝ := (1 - Real.exp (-δ)) / δ

lemma hFun_bounds {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    rho ≤ hFun δ ∧ hFun δ ≤ 1 := by
  constructor
  · unfold hFun rho
    rw [le_div_iff₀ hδ0]
    have hc := convexOn_exp.2 (Set.mem_univ (0 : ℝ)) (Set.mem_univ (-1 : ℝ))
      (show 0 ≤ 1 - δ by linarith) hδ0.le (by ring)
    simp only [smul_eq_mul, mul_zero, mul_neg, mul_one, zero_add, Real.exp_zero] at hc
    linarith
  · unfold hFun
    rw [div_le_one hδ0]
    linarith [Real.add_one_le_exp (-δ)]

lemma hFun_ge_half {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) : (1 / 2 : ℝ) ≤ hFun δ :=
  rho_ge_half.trans (hFun_bounds hδ0 hδ1).1

lemma hFun_deriv_bounds {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    HasDerivAt hFun ((δ * Real.exp (-δ) - (1 - Real.exp (-δ))) / δ ^ 2) δ ∧
    -(1 / 2 : ℝ) ≤ (δ * Real.exp (-δ) - (1 - Real.exp (-δ))) / δ ^ 2 ∧
    (δ * Real.exp (-δ) - (1 - Real.exp (-δ))) / δ ^ 2 ≤ 0 := by
  refine ⟨?_, ?_, ?_⟩
  · have h1 : HasDerivAt (fun x : ℝ => 1 - Real.exp (-x)) (Real.exp (-δ)) δ := by
      have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-δ)) δ := by
        simpa using (hasDerivAt_id δ).fun_neg.exp
      simpa using (hasDerivAt_const δ (1 : ℝ)).fun_sub he
    refine (h1.fun_div (hasDerivAt_id δ) hδ0.ne').congr_deriv ?_
    dsimp only [id]; ring
  · rw [le_div_iff₀ (sq_pos_of_pos hδ0)]
    have hg : ∀ x : ℝ, 0 ≤ x → 0 ≤ Real.exp (-x) * (1 + x) + x ^ 2 / 2 - 1 := by
      intro x hx
      have hd : ∀ y : ℝ, HasDerivAt (fun z : ℝ => Real.exp (-z) * (1 + z) + z ^ 2 / 2 - 1)
          (y * (1 - Real.exp (-y))) y := by
        intro y
        have h1 : HasDerivAt (fun z : ℝ => Real.exp (-z)) (-Real.exp (-y)) y := by
          simpa using (hasDerivAt_id y).fun_neg.exp
        have h2 : HasDerivAt (fun z : ℝ => 1 + z) 1 y := by
          simpa using (hasDerivAt_const y (1 : ℝ)).fun_add (hasDerivAt_id y)
        have h3 : HasDerivAt (fun z : ℝ => z ^ 2 / 2) y y :=
          ((hasDerivAt_pow 2 y).div_const 2).congr_deriv (by ring)
        exact (((h1.fun_mul h2).fun_add h3).sub_const 1).congr_deriv (by ring)
      have hmono : MonotoneOn (fun z : ℝ => Real.exp (-z) * (1 + z) + z ^ 2 / 2 - 1) (Set.Ici 0) := by
        apply monotoneOn_of_deriv_nonneg (convex_Ici 0)
        · exact fun y _ => (hd y).continuousAt.continuousWithinAt
        · exact fun y _ => (hd y).differentiableAt.differentiableWithinAt
        · intro y hy; rw [interior_Ici] at hy; rw [(hd y).deriv]
          have hy_pos : 0 < y := hy
          have : Real.exp (-y) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
          exact mul_nonneg hy_pos.le (by linarith)
      have := hmono (Set.mem_Ici.mpr le_rfl) hx hx
      simpa using this
    linarith [hg δ hδ0.le]
  · apply div_nonpos_of_nonpos_of_nonneg _ (sq_nonneg δ)
    have hexp : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have hmul : (1 + δ) * Real.exp (-δ) ≤ 1 := by
      calc (1 + δ) * Real.exp (-δ)
          ≤ Real.exp δ * Real.exp (-δ) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
        _ = 1 := by rw [← Real.exp_add]; simp
    linarith

lemma DFun_ge_rho {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : rho ≤ DFun t := by
  unfold rho DFun
  have hexp : 1 - t ≤ Real.exp (-t) := by linarith [Real.add_one_le_exp (-t)]
  have h3 : (1 - t) * Real.exp (t - 1) ≤ Real.exp (-1) := by
    calc (1 - t) * Real.exp (t - 1)
        ≤ Real.exp (-t) * Real.exp (t - 1) := mul_le_mul_of_nonneg_right hexp (Real.exp_pos _).le
      _ = Real.exp (-1) := by rw [← Real.exp_add]; congr 1; ring
  linarith

lemma DFun_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : (1 / 2 : ℝ) ≤ DFun t :=
  rho_ge_half.trans (DFun_ge_rho ht0 ht1)

lemma DFun_le_one {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : DFun t ≤ 1 := by
  unfold DFun
  have : 0 ≤ (1 - t) * Real.exp (t - 1) := mul_nonneg (by linarith) (Real.exp_pos _).le
  linarith

lemma DFun_pos {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) : 0 < DFun t :=
  lt_of_lt_of_le rho_pos (DFun_ge_rho ht0 ht1)

lemma hasStrictDerivAt_qFun (t : ℝ) (ht : t ≠ 0) :
    HasStrictDerivAt qFun (-DFun t / t ^ 2) t := by
  have h1 : HasStrictDerivAt (fun x : ℝ => 1 - Real.exp (x - 1)) (-Real.exp (t - 1)) t := by
    have he : HasStrictDerivAt (fun x : ℝ => Real.exp (x - 1)) (Real.exp (t - 1)) t := by
      simpa only [Function.comp_def, id_eq, mul_one] using
        (Real.hasStrictDerivAt_exp (t - 1)).comp t ((hasStrictDerivAt_id t).sub_const 1)
    simpa using (hasStrictDerivAt_const t (1 : ℝ)).fun_sub he
  refine (h1.fun_div (hasStrictDerivAt_id t) ht).congr_deriv ?_
  unfold DFun; dsimp only [id]; field_simp; ring

lemma hasDerivAt_qFun (t : ℝ) (ht : t ≠ 0) :
    HasDerivAt qFun (-DFun t / t ^ 2) t :=
  (hasStrictDerivAt_qFun t ht).hasDerivAt

lemma strictAntiOn_qFun : StrictAntiOn qFun (Set.Ioo 0 1) := by
  apply strictAntiOn_of_deriv_neg (convex_Ioo 0 1)
  · intro t ht; exact (hasDerivAt_qFun t ht.1.ne').continuousAt.continuousWithinAt
  · intro t ht; rw [interior_Ioo] at ht; rw [(hasDerivAt_qFun t ht.1.ne').deriv]
    exact div_neg_of_neg_of_pos (neg_lt_zero.mpr (DFun_pos ht.1.le ht.2.le)) (sq_pos_of_pos ht.1)

lemma tendsto_qFun_zero : Tendsto qFun (nhdsWithin 0 (Set.Ioi 0)) atTop := by
  have hnum : Tendsto (fun t : ℝ => 1 - Real.exp (t - 1)) (nhdsWithin 0 (Set.Ioi 0)) (nhds rho) := by
    unfold rho
    have hc : Continuous (fun t : ℝ => 1 - Real.exp (t - 1)) := by fun_prop
    simpa using (hc.tendsto 0).mono_left nhdsWithin_le_nhds
  exact Filter.Tendsto.pos_mul_atTop rho_pos hnum tendsto_inv_nhdsGT_zero

lemma tendsto_qFun_one : Tendsto qFun (nhdsWithin 1 (Set.Iio 1)) (nhds 0) := by
  have hc : ContinuousAt qFun 1 := (hasDerivAt_qFun 1 one_ne_zero).continuousAt
  have h1 : qFun 1 = 0 := by simp [qFun]
  rw [← h1]; exact hc.tendsto.mono_left nhdsWithin_le_nhds

lemma existsUnique_t (q : ℝ) (hq : 0 < q) :
    ∃! t : ℝ, t ∈ Set.Ioo (0 : ℝ) 1 ∧ qFun t = q := by
  have hsmall : ∃ a ∈ Set.Ioo (0 : ℝ) 1, q < qFun a := by
    have h1 := (tendsto_atTop.mp tendsto_qFun_zero) (q + 1)
    have h2 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), t < 1 :=
      (eventually_lt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), 0 < t := self_mem_nhdsWithin
    obtain ⟨a, ha1, ha2, ha3⟩ := (h1.and (h2.and h3)).exists
    exact ⟨a, ⟨ha3, ha2⟩, by linarith⟩
  have hlarge : ∃ b ∈ Set.Ioo (0 : ℝ) 1, qFun b < q := by
    have h1 := tendsto_qFun_one.eventually (gt_mem_nhds hq)
    have h2 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), 0 < t :=
      (eventually_gt_nhds (by norm_num : (0 : ℝ) < 1)).filter_mono nhdsWithin_le_nhds
    have h3 : ∀ᶠ t in nhdsWithin (1 : ℝ) (Set.Iio 1), t < 1 := self_mem_nhdsWithin
    obtain ⟨b, hb1, hb2, hb3⟩ := (h1.and (h2.and h3)).exists
    exact ⟨b, ⟨hb2, hb3⟩, hb1⟩
  obtain ⟨a, ha, hqa⟩ := hsmall
  obtain ⟨b, hb, hqb⟩ := hlarge
  have hab : a ≤ b := by
    by_contra hlt; push_neg at hlt
    linarith [strictAntiOn_qFun hb ha hlt]
  have hcont : ContinuousOn qFun (Set.Icc a b) := fun t ht =>
    (hasDerivAt_qFun t (by linarith [ha.1, ht.1])).continuousAt.continuousWithinAt
  obtain ⟨t, ht, hqt⟩ := intermediate_value_Icc' hab hcont ⟨hqb.le, hqa.le⟩
  have ht_oo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨lt_of_lt_of_le ha.1 ht.1, lt_of_le_of_lt ht.2 hb.2⟩
  refine ⟨t, ⟨ht_oo, hqt⟩, ?_⟩
  rintro t' ⟨ht'_oo, hqt'⟩
  exact strictAntiOn_qFun.injOn ht'_oo ht_oo (by rw [hqt', hqt])

noncomputable def tOfQ (q : ℝ) : ℝ :=
  if hq : 0 < q then (existsUnique_t q hq).choose else 1

lemma tOfQ_mem {q : ℝ} (hq : 0 < q) : tOfQ q ∈ Set.Ioo (0 : ℝ) 1 := by
  simp only [tOfQ, hq, ↓reduceDIte]; exact (existsUnique_t q hq).choose_spec.1.1

lemma qFun_tOfQ {q : ℝ} (hq : 0 < q) : qFun (tOfQ q) = q := by
  simp only [tOfQ, hq, ↓reduceDIte]; exact (existsUnique_t q hq).choose_spec.1.2

lemma tOfQ_pos {q : ℝ} (hq : 0 < q) : 0 < tOfQ q := (tOfQ_mem hq).1
lemma tOfQ_lt_one {q : ℝ} (hq : 0 < q) : tOfQ q < 1 := (tOfQ_mem hq).2

lemma tOfQ_eq_of_qFun {q t : ℝ} (hq : 0 < q) (ht : t ∈ Set.Ioo (0 : ℝ) 1) (h : qFun t = q) :
    tOfQ q = t := by
  simp only [tOfQ, hq, ↓reduceDIte]
  exact ((existsUnique_t q hq).choose_spec.2 t ⟨ht, h⟩).symm

lemma tOfQ_anti {q₁ q₂ : ℝ} (hq1 : 0 < q₁) (hq2 : 0 < q₂) (h : q₁ ≤ q₂) :
    tOfQ q₂ ≤ tOfQ q₁ := by
  by_contra hlt; push_neg at hlt
  have := strictAntiOn_qFun (tOfQ_mem hq1) (tOfQ_mem hq2) hlt
  rw [qFun_tOfQ hq1, qFun_tOfQ hq2] at this
  linarith

lemma hasDerivAt_tOfQ {q : ℝ} (hq : 0 < q) :
    HasDerivAt tOfQ (-(tOfQ q) ^ 2 / DFun (tOfQ q)) q := by
  set t := tOfQ q
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hq
  have hq_eq : qFun t = q := qFun_tOfQ hq
  have hD : 0 < DFun t := DFun_pos ht.1.le ht.2.le
  have hderiv : HasStrictDerivAt qFun (-DFun t / t ^ 2) t := hasStrictDerivAt_qFun t ht.1.ne'
  have hne : -DFun t / t ^ 2 ≠ 0 := by
    exact div_ne_zero (neg_ne_zero.mpr hD.ne') (pow_ne_zero 2 ht.1.ne')
  have hloc : ∀ᶠ x in nhds t, tOfQ (qFun x) = x := by
    filter_upwards [isOpen_Ioo.mem_nhds ht] with x hx
    have hqx : 0 < qFun x := by
      unfold qFun
      have : Real.exp (x - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith [hx.2])
      exact div_pos (by linarith) hx.1
    exact tOfQ_eq_of_qFun hqx hx rfl
  have hinv := (hderiv.to_local_left_inverse hne hloc).hasDerivAt
  rw [hq_eq] at hinv
  refine hinv.congr_deriv ?_
  field_simp

lemma qFun_eq_delta_mul_hFun {t : ℝ} (ht0 : 0 < t) (ht1 : t < 1) :
    qFun t = (1 - t) * hFun (1 - t) / t := by
  unfold qFun hFun
  have hδ : 1 - t ≠ 0 := by linarith
  have : -(1 - t) = t - 1 := by ring
  rw [this]; field_simp

lemma taylor2_bound {f f' f'' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' τ) τ)
    (hbd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |f'' τ| ≤ M) :
    |f 1 - f 0 - f' 0| ≤ M / 2 := by
  have hstep : ∀ {p p' p'' : ℝ → ℝ},
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (p' τ) τ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p' (p'' τ) τ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, p'' τ ≤ M) →
      p 1 - p 0 - p' 0 ≤ M / 2 := by
    intro p p' p'' hp1 hp2 hpb
    let g : ℝ → ℝ := fun τ => p τ - p 0 - p' 0 * τ - M * τ ^ 2 / 2
    let g' : ℝ → ℝ := fun τ => p' τ - p' 0 - M * τ
    have hg1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ hτ => by
      have hp_2 : HasDerivAt (fun x : ℝ => M * x ^ 2 / 2) (M * τ) τ :=
        (((hasDerivAt_pow 2 τ).const_mul M).div_const 2).congr_deriv (by ring)
      exact ((((hp1 τ hτ).sub_const (p 0)).fun_sub ((hasDerivAt_id τ).const_mul (p' 0))).fun_sub hp_2).congr_deriv
        (by dsimp only [g']; ring)
    have hg2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (p'' τ - M) τ := fun τ hτ =>
      (((hp2 τ hτ).sub_const (p' 0)).fun_sub ((hasDerivAt_id τ).const_mul M)).congr_deriv (by ring)
    have hg'_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, g' τ ≤ 0 := fun τ hτ => by
      have ha : AntitoneOn g' (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        · exact fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hg2 x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hg2 x ⟨hx.1.le, hx.2.le⟩).deriv]
          linarith [hpb x ⟨hx.1.le, hx.2.le⟩]
      simpa [g'] using ha ⟨le_rfl, by norm_num⟩ hτ hτ.1
    have ha : AntitoneOn g (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        exact (hg1 x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx; rw [(hg1 x ⟨hx.1.le, hx.2.le⟩).deriv]
        exact hg'_le x ⟨hx.1.le, hx.2.le⟩
    have := ha ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    simp only [g, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, mul_one,
      one_pow, sub_self] at this
    linarith
  have hu := hstep h1 h2 (fun τ hτ => (abs_le.mp (hbd τ hτ)).2)
  have hl := hstep (p := fun x => -f x) (p' := fun x => -f' x) (p'' := fun x => -f'' x)
    (fun τ hτ => (h1 τ hτ).neg) (fun τ hτ => (h2 τ hτ).neg)
    (fun τ hτ => by linarith [(abs_le.mp (hbd τ hτ)).1])
  exact abs_le.mpr ⟨by linarith, hu⟩

lemma taylor3_bound {f f' f'' f''' : ℝ → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (h1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f (f' τ) τ)
    (h2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f' (f'' τ) τ)
    (h3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt f'' (f''' τ) τ)
    (hbd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |f''' τ| ≤ M) :
    |f 1 - f 0 - f' 0 - f'' 0 / 2| ≤ M / 6 := by
  have hstep : ∀ {p p' p'' p''' : ℝ → ℝ},
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p (p' τ) τ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p' (p'' τ) τ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt p'' (p''' τ) τ) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, p''' τ ≤ M) →
      p 1 - p 0 - p' 0 - p'' 0 / 2 ≤ M / 6 := by
    intro p p' p'' p''' hp1 hp2 hp3 hpb
    let g : ℝ → ℝ := fun τ => p τ - p 0 - p' 0 * τ - p'' 0 * τ ^ 2 / 2 - M * τ ^ 3 / 6
    let g' : ℝ → ℝ := fun τ => p' τ - p' 0 - p'' 0 * τ - M * τ ^ 2 / 2
    have hg1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g (g' τ) τ := fun τ hτ => by
      have hp_2 : HasDerivAt (fun x : ℝ => p'' 0 * x ^ 2 / 2) (p'' 0 * τ) τ :=
        (((hasDerivAt_pow 2 τ).const_mul (p'' 0)).div_const 2).congr_deriv (by ring)
      have hp_3 : HasDerivAt (fun x : ℝ => M * x ^ 3 / 6) (M * τ ^ 2 / 2) τ :=
        (((hasDerivAt_pow 3 τ).const_mul M).div_const 6).congr_deriv (by ring)
      exact (((((hp1 τ hτ).sub_const (p 0)).fun_sub
        ((hasDerivAt_id τ).const_mul (p' 0))).fun_sub hp_2).fun_sub hp_3).congr_deriv
        (by dsimp only [g']; ring)
    have hg2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt g' (p'' τ - p'' 0 - M * τ) τ := fun τ hτ => by
      have hp_2 : HasDerivAt (fun x : ℝ => M * x ^ 2 / 2) (M * τ) τ :=
        (((hasDerivAt_pow 2 τ).const_mul M).div_const 2).congr_deriv (by ring)
      exact ((((hp2 τ hτ).sub_const (p' 0)).fun_sub
        ((hasDerivAt_id τ).const_mul (p'' 0))).fun_sub hp_2).congr_deriv (by ring)
    have hg3 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun x => p'' x - p'' 0 - M * x) (p''' τ - M) τ :=
      fun τ hτ => (((hp3 τ hτ).sub_const (p'' 0)).fun_sub ((hasDerivAt_id τ).const_mul M)).congr_deriv (by ring)
    have hg''_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, p'' τ - p'' 0 - M * τ ≤ 0 := fun τ hτ => by
      have ha : AntitoneOn (fun x => p'' x - p'' 0 - M * x) (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        · exact fun x hx => (hg3 x hx).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hg3 x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hg3 x ⟨hx.1.le, hx.2.le⟩).deriv]
          linarith [hpb x ⟨hx.1.le, hx.2.le⟩]
      simpa using ha ⟨le_rfl, by norm_num⟩ hτ hτ.1
    have hg'_le : ∀ τ ∈ Set.Icc (0 : ℝ) 1, g' τ ≤ 0 := fun τ hτ => by
      have ha : AntitoneOn g' (Set.Icc 0 1) := by
        apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
        · exact fun x hx => (hg2 x hx).continuousAt.continuousWithinAt
        · intro x hx; rw [interior_Icc] at hx
          exact (hg2 x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
        · intro x hx; rw [interior_Icc] at hx; rw [(hg2 x ⟨hx.1.le, hx.2.le⟩).deriv]
          exact hg''_le x ⟨hx.1.le, hx.2.le⟩
      simpa [g'] using ha ⟨le_rfl, by norm_num⟩ hτ hτ.1
    have ha : AntitoneOn g (Set.Icc 0 1) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc 0 1)
      · exact fun x hx => (hg1 x hx).continuousAt.continuousWithinAt
      · intro x hx; rw [interior_Icc] at hx
        exact (hg1 x ⟨hx.1.le, hx.2.le⟩).differentiableAt.differentiableWithinAt
      · intro x hx; rw [interior_Icc] at hx; rw [(hg1 x ⟨hx.1.le, hx.2.le⟩).deriv]
        exact hg'_le x ⟨hx.1.le, hx.2.le⟩
    have := ha ⟨le_rfl, by norm_num⟩ ⟨by norm_num, le_rfl⟩ (by norm_num)
    simp only [g, mul_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_div, sub_zero, mul_one, one_pow, sub_self] at this
    linarith
  have hu := hstep h1 h2 h3 (fun τ hτ => (abs_le.mp (hbd τ hτ)).2)
  have hl := hstep (p := fun x => -f x) (p' := fun x => -f' x)
    (p'' := fun x => -f'' x) (p''' := fun x => -f''' x)
    (fun τ hτ => (h1 τ hτ).fun_neg) (fun τ hτ => (h2 τ hτ).fun_neg)
    (fun τ hτ => (h3 τ hτ).fun_neg) (fun τ hτ => by linarith [(abs_le.mp (hbd τ hτ)).1])
  exact abs_le.mpr ⟨by linarith, hu⟩

noncomputable def hstar (m y : ℝ) : ℝ :=
  let t := tOfQ (m / y)
  t * Real.exp (-t) / y

noncomputable def phi (m y : ℝ) : ℝ :=
  let t := tOfQ (m / y);
  (-m) * Real.log (hstar m y) - m - y * Real.log t

noncomputable def Lfun (m y : ℝ) : ℝ :=
  phi m y + y * Real.log y - y

noncomputable def afun (m y : ℝ) : ℝ :=
  let t := tOfQ (m / y)
  Real.log (t / y) + (3 / 2 : ℝ) * Real.log (1 - t) - (1 / 2 : ℝ) * Real.log (DFun t)

noncomputable def Wfun (m y : ℝ) : ℝ :=
  2 * Real.exp (Lfun m y + afun m y) / Real.Gamma y

noncomputable def Xfun (m y : ℝ) : ℝ := m * (1 - tOfQ (m / y)) ^ 2

noncomputable def Bfun (m y s : ℝ) : ℝ :=
  let q := m / y
  let t := tOfQ q
  let δ := 1 - t
  let D := DFun t
  (t ^ 2 * (s + q) / (y * D)) * (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / y +
    (t / (2 * y * D)) * (δ * s ^ 2 - 2 * s + Real.exp (-δ))

noncomputable def epsFun (m y s : ℝ) : ℝ :=
  let t := tOfQ (m / y)
  (Lfun (m - s) (y + 1) - Lfun m y - (s * Real.log (hstar m y) + Real.log (y / t))) +
    (afun (m - s) (y + 1) - afun m y) - Bfun m y s

lemma Wfun_pos {m y : ℝ} (hy : 0 < y) : 0 < Wfun m y := by
  unfold Wfun
  exact div_pos (mul_pos (by norm_num) (Real.exp_pos _)) (Real.Gamma_pos_of_pos hy)

lemma W_ratio {m y s : ℝ} (hm : 0 < m) (hy : 0 < y) (hs : s < m) :
    Wfun (m - s) (y + 1) / Wfun m y =
      (hstar m y ^ s / tOfQ (m / y)) * Real.exp (Bfun m y s + epsFun m y s) := by
  set t := tOfQ (m / y)
  have hq : 0 < m / y := div_pos hm hy
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hq
  have hh_pos : 0 < hstar m y := by
    unfold hstar; exact div_pos (mul_pos ht.1 (Real.exp_pos _)) hy
  have hg1 : Real.Gamma (y + 1) = y * Real.Gamma y := Real.Gamma_add_one hy.ne'
  have hg_ne : Real.Gamma y ≠ 0 := (Real.Gamma_pos_of_pos hy).ne'
  unfold Wfun
  rw [hg1]
  have hdiv : (2 * Real.exp (Lfun (m - s) (y + 1) + afun (m - s) (y + 1)) / (y * Real.Gamma y)) /
      (2 * Real.exp (Lfun m y + afun m y) / Real.Gamma y) =
      y⁻¹ * Real.exp ((Lfun (m - s) (y + 1) - Lfun m y) + (afun (m - s) (y + 1) - afun m y)) := by
    rw [show (Lfun (m - s) (y + 1) - Lfun m y) + (afun (m - s) (y + 1) - afun m y) =
      (Lfun (m - s) (y + 1) + afun (m - s) (y + 1)) - (Lfun m y + afun m y) by ring,
      Real.exp_sub]
    field_simp
  rw [hdiv]
  have hpow : hstar m y ^ s / t = y⁻¹ * Real.exp (s * Real.log (hstar m y) + Real.log (y / t)) := by
    rw [Real.exp_add, Real.exp_log (div_pos hy ht.1),
      show s * Real.log (hstar m y) = Real.log (hstar m y) * s by ring,
      ← Real.rpow_def_of_pos hh_pos]
    field_simp
  rw [hpow, mul_assoc, ← Real.exp_add]
  congr 2
  unfold epsFun
  dsimp only [t]
  ring

lemma delta_bounds_of_q {q : ℝ} (hq : 0 < q) :
    let δ := 1 - tOfQ q
    q / (1 + q) ≤ δ ∧ δ ≤ 2 * q / (1 + 2 * q) := by
  intro δ
  set t := tOfQ q
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hq
  have hδ0 : 0 < δ := by linarith [ht.2]
  have hδ1 : δ ≤ 1 := by linarith [ht.1]
  have hq_id : q = δ * hFun δ / t := by
    rw [← qFun_tOfQ hq]; exact qFun_eq_delta_mul_hFun ht.1 ht.2
  have hh_lo : (1 / 2 : ℝ) ≤ hFun δ := hFun_ge_half hδ0 hδ1
  have hh_hi : hFun δ ≤ 1 := (hFun_bounds hδ0 hδ1).2
  have hqt : q * t = δ * hFun δ := by
    rw [hq_id]; field_simp [ht.1.ne']
  have hle1 : q * (1 - δ) ≤ δ := by
    have : q * t ≤ δ * 1 := by rw [hqt]; exact mul_le_mul_of_nonneg_left hh_hi hδ0.le
    linarith [show t = 1 - δ by ring]
  have hge1 : δ / 2 ≤ q * (1 - δ) := by
    have : δ * (1 / 2) ≤ q * t := by rw [hqt]; exact mul_le_mul_of_nonneg_left hh_lo hδ0.le
    linarith [show t = 1 - δ by ring]
  constructor
  · rw [div_le_iff₀ (by linarith)]; linarith
  · rw [le_div_iff₀ (by linarith)]; linarith

lemma segment_comparability {m y s τ : ℝ}
    (hm : 0 < m) (hy : 1 ≤ y) (hs0 : 0 ≤ s) (hs : s ≤ m / 2)
    (hτ0 : 0 ≤ τ) (hτ1 : τ ≤ 1) :
    let μ := m - τ * s
    let ν := y + τ
    let δ := 1 - tOfQ (m / y)
    let δτ := 1 - tOfQ (μ / ν)
    m / 2 ≤ μ ∧ μ ≤ m ∧ y ≤ ν ∧ ν ≤ 2 * y ∧ δ / 8 ≤ δτ ∧ δτ ≤ δ := by
  intro μ ν δ δτ
  have hμ_lo : m / 2 ≤ μ := by dsimp only [μ]; nlinarith
  have hμ_hi : μ ≤ m := by dsimp only [μ]; nlinarith
  have hν_lo : y ≤ ν := by dsimp only [ν]; linarith
  have hν_hi : ν ≤ 2 * y := by dsimp only [ν]; linarith
  have hμ_pos : 0 < μ := by linarith
  have hν_pos : 0 < ν := by linarith
  set q := m / y
  set qτ := μ / ν
  have hq_pos : 0 < q := div_pos hm (by linarith)
  have hqτ_pos : 0 < qτ := div_pos hμ_pos hν_pos
  have hqτ_le : qτ ≤ q := div_le_div₀ hm.le hμ_hi (by linarith) hν_lo
  have hqτ_ge : q / 4 ≤ qτ := by
    dsimp only [q, qτ]
    rw [div_div, div_le_div_iff₀ (by positivity) hν_pos]
    have h1 : m * ν ≤ 2 * m * y := by nlinarith
    have h2 : 2 * m * y ≤ y * 4 * μ := by nlinarith
    linarith
  have hδτ_le : δτ ≤ δ := by
    have := tOfQ_anti hqτ_pos hq_pos hqτ_le
    linarith
  have hδτ_ge : δ / 8 ≤ δτ := by
    have h1 := (delta_bounds_of_q hqτ_pos).1
    have h2 := (delta_bounds_of_q hq_pos).2
    have hq4 : q / (4 + q) ≤ qτ / (1 + qτ) := by
      rw [div_le_div_iff₀ (by linarith) (by linarith)]
      linarith
    have h8 : 2 * q / (1 + 2 * q) ≤ 8 * (q / (4 + q)) := by
      rw [show 8 * (q / (4 + q)) = (8 * q) / (4 + q) by ring,
        div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  exact ⟨hμ_lo, hμ_hi, hν_lo, hν_hi, hδτ_ge, hδτ_le⟩

lemma Xfun_step_bounds {m y s : ℝ} (hm : 0 < m) (hy : 1 ≤ y) (hs0 : 0 ≤ s) (hs : s ≤ m / 2) :
    Xfun m y / 128 ≤ Xfun (m - s) (y + 1) ∧ Xfun (m - s) (y + 1) ≤ Xfun m y - s * (1 - tOfQ (m / y)) ^ 2 := by
  have hc := segment_comparability hm hy hs0 hs (by norm_num : (0 : ℝ) ≤ 1) le_rfl
  simp only [one_mul] at hc
  obtain ⟨hμ_lo, _, _, _, hδ_lo, hδ_hi⟩ := hc
  let δ := 1 - tOfQ (m / y)
  let δ1 := 1 - tOfQ ((m - s) / (y + 1))
  have hq0 : 0 < m / y := div_pos hm (by linarith)
  have hq1 : 0 < (m - s) / (y + 1) := div_pos (by linarith) (by linarith)
  have hδ0 : 0 < δ := by dsimp only [δ]; linarith [tOfQ_lt_one hq0]
  have hδ10 : 0 < δ1 := by dsimp only [δ1]; linarith [tOfQ_lt_one hq1]
  unfold Xfun
  constructor
  · change m * δ ^ 2 / 128 ≤ (m - s) * δ1 ^ 2
    calc m * δ ^ 2 / 128 = (m / 2) * (δ / 8) ^ 2 := by ring
      _ ≤ (m - s) * δ1 ^ 2 := mul_le_mul hμ_lo (pow_le_pow_left₀ (by positivity) hδ_lo 2) (by positivity) (by linarith)
  · change (m - s) * δ1 ^ 2 ≤ m * δ ^ 2 - s * δ ^ 2
    calc (m - s) * δ1 ^ 2 ≤ (m - s) * δ ^ 2 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hδ10.le hδ_hi 2) (by linarith)
      _ = m * δ ^ 2 - s * δ ^ 2 := by ring

lemma t_div_y_eq {m y : ℝ} (hm : 0 < m) (hy : 0 < y) :
    let t := tOfQ (m / y)
    t / y = (1 - t) * hFun (1 - t) / m := by
  intro t
  have hq : 0 < m / y := div_pos hm hy
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hq
  have h1 : m / y = (1 - t) * hFun (1 - t) / t := by
    rw [← qFun_tOfQ hq]; exact qFun_eq_delta_mul_hFun ht.1 ht.2
  field_simp [hm.ne', hy.ne', ht.1.ne'] at h1 ⊢
  linarith

theorem Bfun_bound {m y s : ℝ} (hm : 0 < m) (hy : 0 < y) (hs : 1 ≤ s) :
    let δ := 1 - tOfQ (m / y)
    let u := s * δ ^ 2
    let X := m * δ ^ 2
    |Bfun m y s| ≤ 32 * (u + u ^ 2) / X := by
  intro δ u X
  let q := m / y
  let t := tOfQ q
  let D := DFun t
  have hq : 0 < q := div_pos hm hy
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hq
  have hδ0 : 0 < δ := by linarith [ht.2]
  have hδ1 : δ ≤ 1 := by linarith [ht.1]
  have hD_lo : (1 / 2 : ℝ) ≤ D := DFun_ge_half ht.1.le ht.2.le
  have hD_pos : 0 < D := by linarith
  have hh_hi : hFun δ ≤ 1 := (hFun_bounds hδ0 hδ1).2
  have hh_pos : 0 < hFun δ := lt_of_lt_of_le (by norm_num) (hFun_ge_half hδ0 hδ1)
  have hty : t / y = δ * hFun δ / m := t_div_y_eq hm hy
  have hqt : q * t = δ * hFun δ := by
    have hqf := qFun_tOfQ hq
    rw [qFun_eq_delta_mul_hFun ht.1 ht.2] at hqf
    change (δ * hFun δ) / t = q at hqf
    rw [← hqf, div_mul_cancel₀ _ ht.1.ne']
  have hcancel : q * t - D = -t * Real.exp (-δ) := by
    have hqt2 : q * t = 1 - Real.exp (-δ) := by
      have hqf := qFun_tOfQ hq
      unfold qFun at hqf
      have ht1 : t - 1 = -δ := by dsimp only [δ, t, q]; ring
      change (1 - Real.exp (t - 1)) / t = q at hqf
      rw [ht1] at hqf
      field_simp [ht.1.ne', hy.ne'] at hqf ⊢; linarith
    have hD2 : D = 1 - δ * Real.exp (-δ) := by
      dsimp only [D, DFun, δ, t, q]; congr 3; ring
    rw [hqt2, hD2]; dsimp only [δ, t, q]; ring
  have hB_eq : Bfun m y s =
      (δ * hFun δ / (m * D)) *
        (s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D)) -
          Real.exp (-δ) -
          (δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)) +
          (δ * s ^ 2 - 2 * s + Real.exp (-δ)) / 2) := by
    change (t ^ 2 * (s + q) / (y * D)) * (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / y +
      (t / (2 * y * D)) * (δ * s ^ 2 - 2 * s + Real.exp (-δ)) = _
    have h1 : t / (y * D) = δ * hFun δ / (m * D) := by
      rw [← div_div, hty, div_div]
    have h2 : (t ^ 2 * (s + q) / (y * D)) * (1 / t) - 1 / y =
        (t / (y * D)) * (s - Real.exp (-δ)) := by
      have hy_ne : y ≠ 0 := hy.ne'
      have ht_ne : t ≠ 0 := ht.1.ne'
      have hD_ne : D ≠ 0 := hD_pos.ne'
      have hcancel2 : q * t - D = -t * Real.exp (-δ) := hcancel
      calc (t ^ 2 * (s + q) / (y * D)) * (1 / t) - 1 / y
          = (t / (y * D)) * (s + q - D / t) := by field_simp [hy_ne, ht_ne, hD_ne]
        _ = (t / (y * D)) * (s + (q * t - D) / t) := by field_simp [hy_ne, ht_ne, hD_ne]; ring
        _ = (t / (y * D)) * (s + (-t * Real.exp (-δ)) / t) := by rw [hcancel2]
        _ = (t / (y * D)) * (s - Real.exp (-δ)) := by field_simp [ht_ne]; ring
    have h3 : (t ^ 2 * (s + q) / (y * D)) * (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / y =
        (t / (y * D)) * (s - Real.exp (-δ)) -
        (t / (y * D)) * ((s + q) * t * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D))) := by
      linear_combination h2
    rw [h3, show t / (2 * y * D) * (δ * s ^ 2 - 2 * s + Real.exp (-δ)) =
      (t / (y * D)) * ((δ * s ^ 2 - 2 * s + Real.exp (-δ)) / 2) by ring, h1]
    have hsq : (s + q) * t = s * t + δ * hFun δ := by linarith
    rw [hsq]
    field_simp [hδ0.ne', hD_pos.ne', hm.ne']
    ring
  rw [hB_eq, abs_mul, abs_of_pos (by positivity : 0 < δ * hFun δ / (m * D))]
  have hexp_le : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have hexp_pos : 0 < Real.exp (-δ) := Real.exp_pos _
  have h1 : |s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D))| ≤ s * (2 + 3 / (2 * δ)) := by
    rw [abs_mul, abs_of_pos (by linarith : 0 < s)]
    apply mul_le_mul_of_nonneg_left _ (by linarith)
    have ht1 : t ≤ 1 := ht.2.le
    have ht2 : t ^ 2 * Real.exp (-δ) / (2 * D) ≤ 1 := by
      rw [div_le_one (by linarith)]
      have : t ^ 2 ≤ 1 := by nlinarith [ht.1]
      nlinarith
    have h3 : 3 * t / (2 * δ) ≤ 3 / (2 * δ) := by
      apply div_le_div_of_nonneg_right (by linarith) (by linarith)
    have hnn1 : 0 ≤ 3 * t / (2 * δ) := div_nonneg (by linarith [ht.1]) (by linarith)
    have hnn2 : 0 ≤ t ^ 2 * Real.exp (-δ) / (2 * D) := div_nonneg (mul_nonneg (sq_nonneg t) hexp_pos.le) (by linarith)
    rw [abs_le]
    constructor <;> linarith
  have h2 : |Real.exp (-δ)| ≤ 1 := by rw [abs_of_pos hexp_pos]; exact hexp_le
  have h3 : |(δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D))| ≤ 3 := by
    have hpos3 : 0 < (δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)) :=
      mul_pos (mul_pos hδ0 hh_pos) (add_pos (div_pos (by norm_num) (by linarith))
        (div_pos (mul_pos ht.1 hexp_pos) (by linarith)))
    rw [abs_of_pos hpos3]
    have ha : δ * hFun δ * (3 / (2 * δ)) ≤ 3 / 2 := by
      have : δ * hFun δ * (3 / (2 * δ)) = 3 * hFun δ / 2 := by field_simp [hδ0.ne']
      rw [this]; linarith
    have hb : δ * hFun δ * (t * Real.exp (-δ) / (2 * D)) ≤ 1 := by
      have hsub1 : t * Real.exp (-δ) / (2 * D) ≤ 1 := by
        rw [div_le_one (by linarith)]
        have : t * Real.exp (-δ) ≤ 1 := mul_le_one₀ ht.2.le hexp_pos.le hexp_le
        linarith
      have hdh : δ * hFun δ ≤ 1 := mul_le_one₀ hδ1 hh_pos.le hh_hi
      exact mul_le_one₀ hdh (div_nonneg (mul_nonneg ht.1.le hexp_pos.le) (by linarith)) hsub1
    linarith [show (δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)) =
      δ * hFun δ * (3 / (2 * δ)) + δ * hFun δ * (t * Real.exp (-δ) / (2 * D)) by ring]
  have h4 : |(δ * s ^ 2 - 2 * s + Real.exp (-δ)) / 2| ≤ δ * s ^ 2 / 2 + s + 1 := by
    have htri : |δ * s ^ 2 - 2 * s + Real.exp (-δ)| ≤ δ * s ^ 2 + 2 * s + 1 := by
      rw [abs_le]; constructor <;> nlinarith [sq_nonneg s]
    rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    linarith
  have hsum_abs : |s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D)) - Real.exp (-δ) -
      (δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)) +
      (δ * s ^ 2 - 2 * s + Real.exp (-δ)) / 2| ≤
      s * (2 + 3 / (2 * δ)) + 1 + 3 + (δ * s ^ 2 / 2 + s + 1) := by
    have ta := abs_add_le
      (s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D)) - Real.exp (-δ) -
        (δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)))
      ((δ * s ^ 2 - 2 * s + Real.exp (-δ)) / 2)
    have tb := abs_sub
      (s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D)) - Real.exp (-δ))
      ((δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)))
    have tc := abs_sub (s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D))) (Real.exp (-δ))
    linarith
  have hpref : δ * hFun δ / (m * D) ≤ 2 * δ / m := by
    rw [div_le_div_iff₀ (mul_pos hm hD_pos) hm]
    calc δ * hFun δ * m ≤ δ * 1 * m := by gcongr
      _ = 2 * δ * (m * (1 / 2)) := by ring
      _ ≤ 2 * δ * (m * D) := by gcongr
  have htot : (2 * δ / m) * (s * (2 + 3 / (2 * δ)) + 1 + 3 + (δ * s ^ 2 / 2 + s + 1)) ≤
      32 * (u + u ^ 2) / X := by
    have h1 : δ * (s * (2 + 3 / (2 * δ)) + 1 + 3 + (δ * s ^ 2 / 2 + s + 1)) =
        3 * s * δ + (3 / 2 : ℝ) * s + 5 * δ + (s * δ) ^ 2 / 2 := by
      field_simp [hδ0.ne']; ring
    have hsd : s * δ ≤ s := by nlinarith only [hs, hδ1]
    have hδs : δ ≤ s := by linarith only [hδ1, hs]
    have h2 : 3 * s * δ + (3 / 2 : ℝ) * s + 5 * δ + (s * δ) ^ 2 / 2 ≤
        16 * (s + s ^ 2 * δ ^ 2) := by
      have hsq_nn : 0 ≤ s ^ 2 * δ ^ 2 := by positivity
      have hs_nn : 0 ≤ s := by linarith only [hs]
      linarith only [hsd, hδs, hsq_nn, hs_nn, show (s * δ) ^ 2 = s ^ 2 * δ ^ 2 by ring]
    calc (2 * δ / m) * (s * (2 + 3 / (2 * δ)) + 1 + 3 + (δ * s ^ 2 / 2 + s + 1))
        = (2 / m) * (δ * (s * (2 + 3 / (2 * δ)) + 1 + 3 + (δ * s ^ 2 / 2 + s + 1))) := by ring
      _ = (2 / m) * (3 * s * δ + (3 / 2 : ℝ) * s + 5 * δ + (s * δ) ^ 2 / 2) := by rw [h1]
      _ ≤ (2 / m) * (16 * (s + s ^ 2 * δ ^ 2)) := by gcongr
      _ = 32 * (u + u ^ 2) / X := by
          dsimp only [u, X]; field_simp [hm.ne', hδ0.ne']; ring
  calc (δ * hFun δ / (m * D)) * |s * (1 - 3 * t / (2 * δ) - t ^ 2 * Real.exp (-δ) / (2 * D)) -
        Real.exp (-δ) - (δ * hFun δ) * (3 / (2 * δ) + t * Real.exp (-δ) / (2 * D)) +
        (δ * s ^ 2 - 2 * s + Real.exp (-δ)) / 2|
      ≤ (2 * δ / m) * (s * (2 + 3 / (2 * δ)) + 1 + 3 + (δ * s ^ 2 / 2 + s + 1)) :=
        mul_le_mul hpref hsum_abs (abs_nonneg _) (by positivity)
    _ ≤ 32 * (u + u ^ 2) / X := htot

set_option maxHeartbeats 800000 in

theorem epsFun_bound {m y s : ℝ} (hm : 0 < m) (hy : 1 ≤ y) (hs1 : 1 ≤ s) (hs2 : s ≤ m / 2) :
    let δ0 := 1 - tOfQ (m / y)
    let u := s * δ0 ^ 2
    let X := m * δ0 ^ 2
    |epsFun m y s| ≤ 1300 * (u ^ 2 + u ^ 3) / X ^ 2 := by
  intro δ0 u X
  have hs0 : 0 ≤ s := by linarith
  have hq0 : 0 < m / y := div_pos hm (by linarith)
  have ht0 : tOfQ (m / y) ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hq0
  have hδ0_pos : 0 < δ0 := by linarith [ht0.2]
  have hδ0_le : δ0 ≤ 1 := by linarith [ht0.1]
  have hX_pos : 0 < X := mul_pos hm (sq_pos_of_pos hδ0_pos)
  have huX : u / X = s / m := by dsimp only [u, X]; field_simp [hm.ne', hδ0_pos.ne']
  let μ : ℝ → ℝ := fun τ => m - τ * s
  let ν : ℝ → ℝ := fun τ => y + τ
  let q : ℝ → ℝ := fun τ => μ τ / ν τ
  let t : ℝ → ℝ := fun τ => tOfQ (q τ)
  let δ : ℝ → ℝ := fun τ => 1 - t τ
  let D : ℝ → ℝ := fun τ => DFun (t τ)
  let h : ℝ → ℝ := fun τ => hFun (δ τ)
  let P : ℝ → ℝ := fun τ => h τ / (μ τ * D τ)
  let R : ℝ → ℝ := fun τ => (1 - δ τ) * s + δ τ * h τ
  let γ : ℝ → ℝ := fun τ => -P τ * R τ
  let Q : ℝ → ℝ := fun τ => δ τ ^ 2 * s ^ 2 - 2 * δ τ * s + δ τ * Real.exp (-δ τ)
  let Lτ : ℝ → ℝ := fun τ => Lfun (μ τ) (ν τ)
  let L1 : ℝ → ℝ := fun τ => (s - 1) * Real.log (t τ) - s * t τ - (s - 1) * Real.log (ν τ)
  let L2 : ℝ → ℝ := fun τ => P τ * Q τ
  let aτ : ℝ → ℝ := fun τ => afun (μ τ) (ν τ)
  let F : ℝ → ℝ := fun τ => (3 / 2 : ℝ) + Real.exp (-δ τ) / h τ + δ τ * (1 - δ τ) * Real.exp (-δ τ) / (2 * D τ)
  let a1 : ℝ → ℝ := fun τ => F τ * γ τ + s / μ τ
  have hseg : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      m / 2 ≤ μ τ ∧ μ τ ≤ m ∧ y ≤ ν τ ∧ ν τ ≤ 2 * y ∧
      0 < μ τ ∧ 0 < ν τ ∧ 0 < q τ ∧ t τ ∈ Set.Ioo (0 : ℝ) 1 ∧
      δ0 / 8 ≤ δ τ ∧ δ τ ≤ δ0 ∧ 0 < δ τ ∧ δ τ ≤ 1 ∧
      (1 / 2 : ℝ) ≤ D τ ∧ D τ ≤ 1 ∧ (1 / 2 : ℝ) ≤ h τ ∧ h τ ≤ 1 := by
    intro τ hτ
    have hc := segment_comparability hm hy hs0 hs2 hτ.1 hτ.2
    obtain ⟨hμ1, hμ2, hν1, hν2, hδ1, hδ2⟩ := hc
    have hμp : 0 < μ τ := by linarith
    have hνp : 0 < ν τ := by linarith
    have hqp : 0 < q τ := div_pos hμp hνp
    have htm : t τ ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hqp
    have hδp : 0 < δ τ := by linarith [htm.2]
    have hδle : δ τ ≤ 1 := by linarith [htm.1]
    exact ⟨hμ1, hμ2, hν1, hν2, hμp, hνp, hqp, htm, hδ1, hδ2, hδp, hδle,
      DFun_ge_half htm.1.le htm.2.le, DFun_le_one htm.1.le htm.2.le,
      hFun_ge_half hδp hδle, (hFun_bounds hδp hδle).2⟩
  have hd_μ : ∀ τ, HasDerivAt μ (-s) τ := fun τ => by
    simpa using (hasDerivAt_const τ m).fun_sub ((hasDerivAt_id τ).mul_const s)
  have hd_ν : ∀ τ, HasDerivAt ν 1 τ := fun τ => by
    simpa using (hasDerivAt_const τ y).fun_add (hasDerivAt_id τ)
  have hd_q : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt q (-(s + q τ) / ν τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, _, hνp, _, _, _, _, _, _, _, _, _, _⟩ := hseg τ hτ
    refine ((hd_μ τ).fun_div (hd_ν τ) hνp.ne').congr_deriv ?_
    dsimp only [q]; field_simp [hνp.ne']; ring
  have hd_t : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt t (-γ τ * δ τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, hμp, hνp, hqp, htm, _, _, hδp, _, hDlo, _, _, _⟩ := hseg τ hτ
    have h1 := (hasDerivAt_tOfQ hqp).comp τ (hd_q τ hτ)
    refine h1.congr_deriv ?_
    have hty : t τ / ν τ = δ τ * h τ / μ τ := t_div_y_eq hμp hνp
    have hqt : q τ * t τ = δ τ * h τ := by
      have hqf := qFun_tOfQ hqp
      rw [qFun_eq_delta_mul_hFun htm.1 htm.2] at hqf
      change (δ τ * h τ) / t τ = q τ at hqf
      rw [← hqf, div_mul_cancel₀ _ htm.1.ne']
    dsimp only [γ, P, R, D]
    have h1d : 1 - δ τ = t τ := by dsimp only [δ]; ring
    rw [h1d]
    have hDne : DFun (t τ) ≠ 0 := by linarith
    calc -(t τ) ^ 2 / DFun (t τ) * (-(s + q τ) / ν τ)
        = (t τ / ν τ) * (t τ * s + q τ * t τ) / DFun (t τ) := by field_simp [hDne, hνp.ne']
      _ = (δ τ * h τ / μ τ) * (t τ * s + δ τ * h τ) / DFun (t τ) := by rw [hty, hqt]
      _ = -(-(h τ / (μ τ * DFun (t τ))) * (t τ * s + δ τ * h τ)) * δ τ := by
          field_simp [hDne, hμp.ne']
  have hd_δ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt δ (γ τ * δ τ) τ := fun τ hτ => by
    have := (hasDerivAt_const τ (1 : ℝ)).fun_sub (hd_t τ hτ)
    simpa [δ] using this
  have hd_D : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt D (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ)) τ :=
    fun τ hτ => by
    have hDeq : D = fun x => 1 - δ x * Real.exp (-δ x) := by
      ext x; dsimp only [D, DFun, δ]; congr 3; ring
    rw [hDeq]
    have he : HasDerivAt (fun x => Real.exp (-δ x)) (-Real.exp (-δ τ) * (γ τ * δ τ)) τ := by
      simpa [mul_comm] using ((hd_δ τ hτ).fun_neg).exp
    have hm' := (hd_δ τ hτ).fun_mul he
    exact ((hasDerivAt_const τ (1 : ℝ)).fun_sub hm').congr_deriv (by ring)
  have hd_h : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      HasDerivAt h ((Real.exp (-δ τ) - h τ) * γ τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hδp, hδle, _, _, _, _⟩ := hseg τ hτ
    have hh' := (hFun_deriv_bounds hδp hδle).1
    have hcomp := hh'.comp τ (hd_δ τ hτ)
    refine hcomp.congr_deriv ?_
    dsimp only [h, hFun]; field_simp [hδp.ne']
  have hP_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, 0 < P τ ∧ P τ ≤ 4 / m := fun τ hτ => by
    obtain ⟨hμ1, _, _, _, hμp, _, _, _, _, _, _, _, hDlo, _, hlo, hhi⟩ := hseg τ hτ
    refine ⟨by dsimp only [P]; positivity, ?_⟩
    dsimp only [P]; rw [div_le_div_iff₀ (by positivity) hm]; nlinarith
  have hγ_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |γ τ| ≤ 8 * u / X := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hδp, hδle, _, _, hlo, hhi⟩ := hseg τ hτ
    obtain ⟨hPp, hPle⟩ := hP_bd τ hτ
    have hRnn : 0 ≤ R τ := by dsimp only [R]; nlinarith
    have hRle : R τ ≤ 2 * s := by dsimp only [R]; nlinarith
    rw [show γ τ = -(P τ * R τ) by dsimp only [γ]; ring, abs_neg, abs_of_nonneg (mul_nonneg hPp.le hRnn)]
    calc P τ * R τ ≤ (4 / m) * (2 * s) := mul_le_mul hPle hRle hRnn (by positivity)
      _ = 8 * u / X := by rw [show (4 / m) * (2 * s) = 8 * (s / m) by ring, ← huX]; ring
  let P' : ℝ → ℝ := fun τ =>
    ((Real.exp (-δ τ) - h τ) * γ τ) / (μ τ * D τ) +
    h τ * s / (μ τ ^ 2 * D τ) +
    h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ / (μ τ * D τ ^ 2)
  have hd_P : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt P (P' τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, hμp, _, _, _, _, _, _, _, hDlo, _, _, _⟩ := hseg τ hτ
    have hμD_ne : μ τ * D τ ≠ 0 := by positivity
    have hμD' := (hd_μ τ).fun_mul (hd_D τ hτ)
    refine ((hd_h τ hτ).fun_div hμD' hμD_ne).congr_deriv ?_
    dsimp only [P']; field_simp [hμp.ne', (show D τ ≠ 0 by linarith)]; ring
  have hP'_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |P' τ| ≤ 104 * u / (m * X) := fun τ hτ => by
    obtain ⟨hμ1, _, _, _, hμp, _, _, _, _, _, hδp, hδle, hDlo, _, hlo, hhi⟩ := hseg τ hτ
    have hγ := hγ_bd τ hτ
    have hexp_le : Real.exp (-δ τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-δ τ) := Real.exp_pos _
    have ht1 : |((Real.exp (-δ τ) - h τ) * γ τ) / (μ τ * D τ)| ≤ 32 * u / (m * X) := by
      rw [abs_div, abs_mul, abs_of_pos (by positivity : 0 < μ τ * D τ)]
      have hdiff : |Real.exp (-δ τ) - h τ| ≤ 1 := by rw [abs_le]; constructor <;> linarith
      have hden : 1 / (μ τ * D τ) ≤ 4 / m := by
        rw [div_le_div_iff₀ (by positivity) hm]; nlinarith
      calc |Real.exp (-δ τ) - h τ| * |γ τ| / (μ τ * D τ)
          = |Real.exp (-δ τ) - h τ| * |γ τ| * (1 / (μ τ * D τ)) := by ring
        _ ≤ 1 * (8 * u / X) * (4 / m) :=
            mul_le_mul (mul_le_mul hdiff hγ (abs_nonneg _) (by norm_num)) hden (by positivity) (by positivity)
        _ = 32 * u / (m * X) := by ring
    have ht2 : |h τ * s / (μ τ ^ 2 * D τ)| ≤ 8 * u / (m * X) := by
      have hDp : 0 < D τ := by linarith only [hDlo]
      have hhp : 0 < h τ := by linarith only [hlo]
      rw [abs_of_pos (div_pos (mul_pos hhp (by linarith only [hs1])) (mul_pos (sq_pos_of_pos hμp) hDp))]
      have hle : h τ * s / (μ τ ^ 2 * D τ) ≤ 8 * s / m ^ 2 := by
        rw [div_le_div_iff₀ (mul_pos (sq_pos_of_pos hμp) hDp) (sq_pos_of_pos hm)]
        have hμ2 : m ^ 2 / 4 ≤ μ τ ^ 2 := by
          have := pow_le_pow_left₀ (by linarith only [hm] : 0 ≤ m / 2) hμ1 2
          linarith only [this, show (m / 2) ^ 2 = m ^ 2 / 4 by ring]
        have hμD : m ^ 2 / 8 ≤ μ τ ^ 2 * D τ := by
          have := mul_le_mul hμ2 hDlo (by norm_num) (sq_nonneg (μ τ))
          linarith only [this, show m ^ 2 / 4 * (1 / 2) = m ^ 2 / 8 by ring]
        have h1 : h τ * s * m ^ 2 ≤ 1 * s * m ^ 2 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hhi (by linarith only [hs1])) (sq_nonneg m)
        have h2 : 8 * s * (m ^ 2 / 8) ≤ 8 * s * (μ τ ^ 2 * D τ) :=
          mul_le_mul_of_nonneg_left hμD (by linarith only [hs1])
        linarith only [h1, h2, show 1 * s * m ^ 2 = 8 * s * (m ^ 2 / 8) by ring]
      calc h τ * s / (μ τ ^ 2 * D τ) ≤ 8 * s / m ^ 2 := hle
        _ = 8 * (s / m) / m := by ring
        _ = 8 * (u / X) / m := by rw [huX]
        _ = 8 * u / (m * X) := by ring
    have ht3 : |h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ / (μ τ * D τ ^ 2)| ≤ 64 * u / (m * X) := by
      have hDp : 0 < D τ := by linarith only [hDlo]
      have hhp : 0 < h τ := by linarith only [hlo]
      have h1d_nn : 0 ≤ 1 - δ τ := by linarith only [hδle]
      rw [abs_div, abs_of_pos (mul_pos hμp (sq_pos_of_pos hDp))]
      have hnum : |h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ| ≤ 8 * u / X := by
        have hfac_nn : 0 ≤ h τ * (1 - δ τ) * Real.exp (-δ τ) * δ τ :=
          mul_nonneg (mul_nonneg (mul_nonneg hhp.le h1d_nn) hexp_pos.le) hδp.le
        rw [show h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ =
          (h τ * (1 - δ τ) * Real.exp (-δ τ) * δ τ) * γ τ by ring,
          abs_mul, abs_of_nonneg hfac_nn]
        have hfac : h τ * (1 - δ τ) * Real.exp (-δ τ) * δ τ ≤ 1 := by
          have ha : h τ * (1 - δ τ) ≤ 1 := mul_le_one₀ hhi h1d_nn (by linarith only [hδp])
          have hb : Real.exp (-δ τ) * δ τ ≤ 1 := mul_le_one₀ hexp_le hδp.le hδle
          exact mul_le_one₀ (mul_le_one₀ ha hexp_pos.le hexp_le) hδp.le hδle
        calc h τ * (1 - δ τ) * Real.exp (-δ τ) * δ τ * |γ τ|
            ≤ 1 * (8 * u / X) := mul_le_mul hfac hγ (abs_nonneg _) (by norm_num)
          _ = 8 * u / X := one_mul _
      have hden : 1 / (μ τ * D τ ^ 2) ≤ 8 / m := by
        rw [div_le_div_iff₀ (mul_pos hμp (sq_pos_of_pos hDp)) hm]
        have hD2 : (1 / 4 : ℝ) ≤ D τ ^ 2 := by
          have := pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1 / 2) hDlo 2
          linarith only [this, show (1 / 2 : ℝ) ^ 2 = 1 / 4 by norm_num]
        have hμD2 : m / 8 ≤ μ τ * D τ ^ 2 := by
          have := mul_le_mul hμ1 hD2 (by norm_num) hμp.le
          linarith only [this, show (m / 2) * (1 / 4) = m / 8 by ring]
        linarith only [hμD2]
      calc |h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ| / (μ τ * D τ ^ 2)
          = |h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ| * (1 / (μ τ * D τ ^ 2)) := by ring
        _ ≤ (8 * u / X) * (8 / m) := mul_le_mul hnum hden (by positivity) (by positivity)
        _ = 64 * u / (m * X) := by ring
    dsimp only [P']
    have ta := abs_add_le (((Real.exp (-δ τ) - h τ) * γ τ) / (μ τ * D τ) + h τ * s / (μ τ ^ 2 * D τ))
      (h τ * (1 - δ τ) * Real.exp (-δ τ) * γ τ * δ τ / (μ τ * D τ ^ 2))
    have tb := abs_add_le (((Real.exp (-δ τ) - h τ) * γ τ) / (μ τ * D τ)) (h τ * s / (μ τ ^ 2 * D τ))
    linarith only [ta, tb, ht1, ht2, ht3,
      show 32 * u / (m * X) + 8 * u / (m * X) + 64 * u / (m * X) = 104 * u / (m * X) by ring]
  have hd_Lτ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Lτ (L1 τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, hμp, hνp, hqp, htm, _, _, hδp, _, hDlo, _, _, _⟩ := hseg τ hτ
    let Lalt : ℝ → ℝ := fun x => (μ x + ν x) * Real.log (ν x) - (μ x + ν x) * Real.log (t x) +
      μ x * t x - μ x - ν x
    have hev : Lτ =ᶠ[nhds τ] Lalt := by
      have ht_cont : ContinuousAt t τ := (hd_t τ hτ).continuousAt
      have hν_cont : ContinuousAt ν τ := (hd_ν τ).continuousAt
      filter_upwards [ht_cont.eventually (lt_mem_nhds htm.1), hν_cont.eventually (lt_mem_nhds hνp)]
        with x htx hνx
      dsimp only [Lτ, Lalt, Lfun, phi, hstar]
      change -μ x * Real.log (t x * Real.exp (-t x) / ν x) - μ x - ν x * Real.log (t x) +
          ν x * Real.log (ν x) - ν x = _
      rw [Real.log_div (mul_pos htx (Real.exp_pos _)).ne' hνx.ne',
        Real.log_mul htx.ne' (Real.exp_pos _).ne', Real.log_exp]
      ring
    have hd_alt : HasDerivAt Lalt (L1 τ) τ := by
      have h1 : HasDerivAt (fun x => μ x + ν x) (-s + 1) τ := (hd_μ τ).fun_add (hd_ν τ)
      have h2 : HasDerivAt (fun x => Real.log (ν x)) (1 / ν τ) τ := by
        simpa [one_div] using (hd_ν τ).log hνp.ne'
      have h3 : HasDerivAt (fun x => Real.log (t x)) ((-γ τ * δ τ) / t τ) τ :=
        (hd_t τ hτ).log htm.1.ne'
      have ha := h1.fun_mul h2
      have hb := h1.fun_mul h3
      have hc := (hd_μ τ).fun_mul (hd_t τ hτ)
      refine (((ha.fun_sub hb).fun_add hc).fun_sub (hd_μ τ)).fun_sub (hd_ν τ) |>.congr_deriv ?_
      have ht'_eq : -γ τ * δ τ = (t τ) ^ 2 * (s + q τ) / (ν τ * D τ) := by
        have hty : t τ / ν τ = δ τ * h τ / μ τ := t_div_y_eq hμp hνp
        have hqt : q τ * t τ = δ τ * h τ := by
          have hqf := qFun_tOfQ hqp
          rw [qFun_eq_delta_mul_hFun htm.1 htm.2] at hqf
          change (δ τ * h τ) / t τ = q τ at hqf
          rw [← hqf, div_mul_cancel₀ _ htm.1.ne']
        dsimp only [γ, P, R, D]
        have h1d : 1 - δ τ = t τ := by dsimp only [δ]; ring
        rw [h1d]
        have hDne : DFun (t τ) ≠ 0 := by linarith
        calc -(-(h τ / (μ τ * DFun (t τ))) * (t τ * s + δ τ * h τ)) * δ τ
            = (δ τ * h τ / μ τ) * (t τ * s + δ τ * h τ) / DFun (t τ) := by field_simp [hDne, hμp.ne']
          _ = (t τ / ν τ) * (t τ * s + q τ * t τ) / DFun (t τ) := by rw [hty, hqt]
          _ = (t τ) ^ 2 * (s + q τ) / (ν τ * DFun (t τ)) := by field_simp [hDne, hνp.ne']
      have hkey : 1 + q τ * δ τ = D τ / t τ := by
        have hq_eq : q τ = qFun (t τ) := (qFun_tOfQ hqp).symm
        rw [hq_eq]; unfold qFun D DFun; dsimp only [δ]
        field_simp [htm.1.ne']; ring
      have hDne : D τ ≠ 0 := by linarith
      have hq_def : μ τ = q τ * ν τ := by dsimp only [q]; field_simp [hνp.ne']
      have hkey2 : t τ + q τ * t τ * (1 - t τ) = D τ := by
        have h1 := (eq_div_iff htm.1.ne').mp hkey
        dsimp only [δ] at h1; linarith
      have halg : (μ τ + ν τ) * (1 / ν τ) - (μ τ + ν τ) * ((-γ τ * δ τ) / t τ) +
          μ τ * (-γ τ * δ τ) - (-s) - 1 = 0 := by
        have habs : ∀ (a b c d e : ℝ), b ≠ 0 → c ≠ 0 → d ≠ 0 →
            c + e * c * (1 - c) = d →
            (e * b + b) * (1 / b) - (e * b + b) * (c ^ 2 * (a + e) / (b * d) / c) +
              (e * b) * (c ^ 2 * (a + e) / (b * d)) - (-a) - 1 = 0 := by
          intro a b c d e hb hc hd hk
          field_simp [hb, hc, hd]
          linear_combination -(a + e) * hk
        rw [ht'_eq, hq_def]
        exact habs s (ν τ) (t τ) (D τ) (q τ) hνp.ne' htm.1.ne' hDne hkey2
      dsimp only [L1]
      linear_combination halg
    exact hd_alt.congr_of_eventuallyEq hev
  have hd_L1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt L1 (L2 τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, hμp, hνp, hqp, htm, _, _, hδp, _, hDlo, _, _, _⟩ := hseg τ hτ
    have h1 : HasDerivAt (fun x => (s - 1) * Real.log (t x)) ((s - 1) * ((-γ τ * δ τ) / t τ)) τ :=
      ((hd_t τ hτ).log htm.1.ne').const_mul (s - 1)
    have h2 : HasDerivAt (fun x => s * t x) (s * (-γ τ * δ τ)) τ := (hd_t τ hτ).const_mul s
    have h3 : HasDerivAt (fun x => (s - 1) * Real.log (ν x)) ((s - 1) * (1 / ν τ)) τ := by
      simpa [one_div] using ((hd_ν τ).log hνp.ne').const_mul (s - 1)
    refine ((h1.fun_sub h2).fun_sub h3).congr_deriv ?_
    have hty : t τ / ν τ = δ τ * h τ / μ τ := t_div_y_eq hμp hνp
    have hD_def : D τ = 1 - δ τ * Real.exp (-δ τ) := by
      dsimp only [D, DFun, δ]; congr 3; ring
    have hqt_exp : δ τ * h τ = 1 - Real.exp (-δ τ) := by
      dsimp only [h, hFun]; field_simp [hδp.ne']
    have h1d : 1 - δ τ = t τ := by dsimp only [δ]; ring
    have hDne : D τ ≠ 0 := by linarith
    have h1ν : 1 / ν τ = δ τ * h τ / (μ τ * t τ) := by
      have := congrArg (· / t τ) hty
      field_simp [htm.1.ne', hνp.ne', hμp.ne'] at this ⊢; linarith
    have hR_eq : R τ = t τ * s + (1 - Real.exp (-δ τ)) := by
      dsimp only [R]; rw [h1d, hqt_exp]
    dsimp only [L2, γ]
    rw [hR_eq, h1ν]
    dsimp only [P, Q]
    field_simp [htm.1.ne', hμp.ne', hDne]
    rw [← h1d, hD_def]
    ring
  let Q' : ℝ → ℝ := fun τ => γ τ * (2 * δ τ ^ 2 * s ^ 2 - 2 * δ τ * s + δ τ * (1 - δ τ) * Real.exp (-δ τ))
  have hd_Q : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt Q (Q' τ) τ := fun τ hτ => by
    have h1 : HasDerivAt (fun x => δ x ^ 2 * s ^ 2) (2 * δ τ * (γ τ * δ τ) * s ^ 2) τ := by
      have := ((hasDerivAt_pow 2 (δ τ)).comp τ (hd_δ τ hτ)).mul_const (s ^ 2)
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => 2 * δ x * s) (2 * (γ τ * δ τ) * s) τ := by
      exact (((hd_δ τ hτ).const_mul 2).mul_const s).congr_deriv (by ring)
    have h3 : HasDerivAt (fun x => δ x * Real.exp (-δ x))
        ((γ τ * δ τ) * Real.exp (-δ τ) + δ τ * (-Real.exp (-δ τ) * (γ τ * δ τ))) τ := by
      have he : HasDerivAt (fun x => Real.exp (-δ x)) (-Real.exp (-δ τ) * (γ τ * δ τ)) τ := by
        simpa [mul_comm] using ((hd_δ τ hτ).fun_neg).exp
      exact (hd_δ τ hτ).fun_mul he
    exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by dsimp only [Q']; ring)
  let L3 : ℝ → ℝ := fun τ => P' τ * Q τ + P τ * Q' τ
  have hd_L2 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt L2 (L3 τ) τ := fun τ hτ =>
    (hd_P τ hτ).fun_mul (hd_Q τ hτ)
  have hL3_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |L3 τ| ≤ 408 * (u ^ 2 + u ^ 3) / X ^ 2 := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, hδ2, hδp, hδle, _, _, _, _⟩ := hseg τ hτ
    obtain ⟨hPp, hPle⟩ := hP_bd τ hτ
    have hP' := hP'_bd τ hτ
    have hγ := hγ_bd τ hτ
    have hexp_le : Real.exp (-δ τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have hexp_pos : 0 < Real.exp (-δ τ) := Real.exp_pos _
    have hQ_bd : |Q τ| ≤ δ0 ^ 2 * s ^ 2 + 3 * s := by
      dsimp only [Q]
      have h1 : δ τ ^ 2 * s ^ 2 ≤ δ0 ^ 2 * s ^ 2 :=
        mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδp.le hδ2 2) (sq_nonneg s)
      have h2 : 2 * δ τ * s ≤ 2 * s := by
        have := mul_le_mul_of_nonneg_right hδle (by linarith only [hs1] : 0 ≤ s)
        linarith only [this]
      have h3 : δ τ * Real.exp (-δ τ) ≤ s := by
        have := mul_le_one₀ hδle hexp_pos.le hexp_le
        linarith only [this, hs1]
      have h4 : 0 ≤ δ τ ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
      have h5 : 0 ≤ δ τ * Real.exp (-δ τ) := mul_nonneg hδp.le hexp_pos.le
      have h6 : 0 ≤ 2 * δ τ * s := by linarith only [mul_nonneg hδp.le (by linarith only [hs1] : 0 ≤ s)]
      rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, h5, h6]
    have hQ'_bd : |Q' τ| ≤ (8 * u / X) * (2 * δ0 ^ 2 * s ^ 2 + 3 * s) := by
      dsimp only [Q']; rw [abs_mul]
      have hmid : |2 * δ τ ^ 2 * s ^ 2 - 2 * δ τ * s + δ τ * (1 - δ τ) * Real.exp (-δ τ)| ≤
          2 * δ0 ^ 2 * s ^ 2 + 3 * s := by
        have h1 : δ τ ^ 2 * s ^ 2 ≤ δ0 ^ 2 * s ^ 2 :=
          mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hδp.le hδ2 2) (sq_nonneg s)
        have h2 : 2 * δ τ * s ≤ 2 * s := by
          have := mul_le_mul_of_nonneg_right hδle (by linarith only [hs1] : 0 ≤ s)
          linarith only [this]
        have h1d_nn : 0 ≤ 1 - δ τ := by linarith only [hδle]
        have h3 : 0 ≤ δ τ * (1 - δ τ) * Real.exp (-δ τ) :=
          mul_nonneg (mul_nonneg hδp.le h1d_nn) hexp_pos.le
        have h4 : δ τ * (1 - δ τ) * Real.exp (-δ τ) ≤ s := by
          have ha : δ τ * (1 - δ τ) ≤ 1 := mul_le_one₀ hδle h1d_nn (by linarith only [hδp])
          have hb : δ τ * (1 - δ τ) * Real.exp (-δ τ) ≤ 1 := mul_le_one₀ ha hexp_pos.le hexp_le
          linarith only [hb, hs1]
        have h5 : 0 ≤ δ τ ^ 2 * s ^ 2 := mul_nonneg (sq_nonneg _) (sq_nonneg _)
        have h6 : 0 ≤ 2 * δ τ * s := by linarith only [mul_nonneg hδp.le (by linarith only [hs1] : 0 ≤ s)]
        rw [abs_le]; constructor <;> linarith only [h1, h2, h3, h4, h5, h6]
      exact mul_le_mul hγ hmid (abs_nonneg _) (by positivity)
    have hrat1 : (δ0 ^ 2 * s ^ 2 + 3 * s) / m = (u ^ 2 + 3 * u) / X := by
      dsimp only [u, X]; field_simp [hm.ne', hδ0_pos.ne']
    have hrat2 : (2 * δ0 ^ 2 * s ^ 2 + 3 * s) / m = (2 * u ^ 2 + 3 * u) / X := by
      dsimp only [u, X]; field_simp [hm.ne', hδ0_pos.ne']
    have hpart1 : |P' τ * Q τ| ≤ (312 * u ^ 2 + 104 * u ^ 3) / X ^ 2 := by
      rw [abs_mul]
      calc |P' τ| * |Q τ|
          ≤ (104 * u / (m * X)) * (δ0 ^ 2 * s ^ 2 + 3 * s) :=
            mul_le_mul hP' hQ_bd (abs_nonneg _) (by positivity)
        _ = (104 * u / X) * ((δ0 ^ 2 * s ^ 2 + 3 * s) / m) := by ring
        _ = (104 * u / X) * ((u ^ 2 + 3 * u) / X) := by rw [hrat1]
        _ = (312 * u ^ 2 + 104 * u ^ 3) / X ^ 2 := by ring
    have hpart2 : |P τ * Q' τ| ≤ (96 * u ^ 2 + 64 * u ^ 3) / X ^ 2 := by
      rw [abs_mul, abs_of_pos hPp]
      calc P τ * |Q' τ|
          ≤ (4 / m) * ((8 * u / X) * (2 * δ0 ^ 2 * s ^ 2 + 3 * s)) :=
            mul_le_mul hPle hQ'_bd (abs_nonneg _) (by positivity)
        _ = (32 * u / X) * ((2 * δ0 ^ 2 * s ^ 2 + 3 * s) / m) := by ring
        _ = (32 * u / X) * ((2 * u ^ 2 + 3 * u) / X) := by rw [hrat2]
        _ = (96 * u ^ 2 + 64 * u ^ 3) / X ^ 2 := by ring
    have htri := abs_add_le (P' τ * Q τ) (P τ * Q' τ)
    have hnn_u3 : 0 ≤ u ^ 3 / X ^ 2 := by positivity
    dsimp only [L3]
    linarith [show (312 * u ^ 2 + 104 * u ^ 3) / X ^ 2 + (96 * u ^ 2 + 64 * u ^ 3) / X ^ 2 =
      408 * (u ^ 2 + u ^ 3) / X ^ 2 - 240 * (u ^ 3 / X ^ 2) by ring]
  have hL_tay := taylor3_bound (f := Lτ) (f' := L1) (f'' := L2) (f''' := L3)
    (M := 408 * (u ^ 2 + u ^ 3) / X ^ 2) (by positivity) hd_Lτ hd_L1 hd_L2 hL3_bd
  have hd_aτ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt aτ (a1 τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, hμp, hνp, hqp, htm, _, _, hδp, hδle, hDlo, _, hlo, _⟩ := hseg τ hτ
    let aalt : ℝ → ℝ := fun x =>
      (5 / 2 : ℝ) * Real.log (δ x) + Real.log (h x) - Real.log (μ x) - (1 / 2 : ℝ) * Real.log (D x)
    have hev : aτ =ᶠ[nhds τ] aalt := by
      have hμ_cont : ContinuousAt μ τ := (hd_μ τ).continuousAt
      have hν_cont : ContinuousAt ν τ := (hd_ν τ).continuousAt
      have hδ_cont : ContinuousAt δ τ := (hd_δ τ hτ).continuousAt
      have hh_cont : ContinuousAt h τ := (hd_h τ hτ).continuousAt
      filter_upwards [hμ_cont.eventually (lt_mem_nhds hμp), hν_cont.eventually (lt_mem_nhds hνp),
        hδ_cont.eventually (lt_mem_nhds hδp), hh_cont.eventually (lt_mem_nhds (by linarith : 0 < h τ))]
        with x hμx hνx hδx hhx
      dsimp only [aτ, aalt, afun]
      have hty := t_div_y_eq hμx hνx
      dsimp only [t, δ, h, D] at hty ⊢
      rw [hty, Real.log_div (mul_pos hδx hhx).ne' hμx.ne', Real.log_mul hδx.ne' hhx.ne']
      ring
    have hd_alt : HasDerivAt aalt (a1 τ) τ := by
      have h1 : HasDerivAt (fun x => (5 / 2 : ℝ) * Real.log (δ x)) ((5 / 2 : ℝ) * ((γ τ * δ τ) / δ τ)) τ :=
        ((hd_δ τ hτ).log hδp.ne').const_mul (5 / 2 : ℝ)
      have h2 : HasDerivAt (fun x => Real.log (h x)) (((Real.exp (-δ τ) - h τ) * γ τ) / h τ) τ :=
        (hd_h τ hτ).log (by linarith)
      have h3 : HasDerivAt (fun x => Real.log (μ x)) (-s / μ τ) τ := (hd_μ τ).log hμp.ne'
      have h4 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log (D x))
          ((1 / 2 : ℝ) * ((-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ)) / D τ)) τ :=
        ((hd_D τ hτ).log (by linarith)).const_mul (1 / 2 : ℝ)
      refine (((h1.fun_add h2).fun_sub h3).fun_sub h4).congr_deriv ?_
      have habs : ∀ (a b c d e f g : ℝ), a ≠ 0 → b ≠ 0 → c ≠ 0 → d ≠ 0 →
          (5 / 2 : ℝ) * (e * a / a) + (f - b) * e / b - -g / c - 1 / 2 * (-(1 - a) * f * (e * a) / d) =
          (3 / 2 + f / b + a * (1 - a) * f / (2 * d)) * e + g / c := by
        intro a b c d e f g ha hb hc hd; field_simp [ha, hb, hc, hd]; ring
      dsimp only [a1, F]
      exact habs (δ τ) (h τ) (μ τ) (D τ) (γ τ) (Real.exp (-δ τ)) s
        hδp.ne' (by linarith only [hlo]) hμp.ne' (by linarith only [hDlo])
    exact hd_alt.congr_of_eventuallyEq hev
  let R' : ℝ → ℝ := fun τ => γ τ * δ τ * (-s + Real.exp (-δ τ))
  have hd_R : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt R (R' τ) τ := fun τ hτ => by
    have h1 : HasDerivAt (fun x => (1 - δ x) * s) (-(γ τ * δ τ) * s) τ := by
      have := ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hd_δ τ hτ)).mul_const s
      exact this.congr_deriv (by ring)
    have h2 : HasDerivAt (fun x => δ x * h x) ((γ τ * δ τ) * h τ + δ τ * ((Real.exp (-δ τ) - h τ) * γ τ)) τ :=
      (hd_δ τ hτ).fun_mul (hd_h τ hτ)
    exact (h1.fun_add h2).congr_deriv (by dsimp only [R']; ring)
  let γ' : ℝ → ℝ := fun τ => -(P' τ * R τ + P τ * R' τ)
  have hd_γ : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt γ (γ' τ) τ := fun τ hτ => by
    have h1 := ((hd_P τ hτ).fun_mul (hd_R τ hτ)).fun_neg
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun x => by dsimp only [γ]; ring)
  have hγ'_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |γ' τ| ≤ 272 * u ^ 2 / X ^ 2 := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hδp, hδle, _, _, hlo, hhi⟩ := hseg τ hτ
    obtain ⟨hPp, hPle⟩ := hP_bd τ hτ
    have hP' := hP'_bd τ hτ
    have hγ := hγ_bd τ hτ
    have hexp_le : Real.exp (-δ τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδp])
    have hexp_pos : 0 < Real.exp (-δ τ) := Real.exp_pos _
    have hR_bd : |R τ| ≤ 2 * s := by
      dsimp only [R]
      have h1d_nn : 0 ≤ 1 - δ τ := by linarith only [hδle]
      have hnn : 0 ≤ (1 - δ τ) * s + δ τ * h τ :=
        add_nonneg (mul_nonneg h1d_nn (by linarith only [hs1])) (mul_nonneg hδp.le (by linarith only [hlo]))
      rw [abs_of_nonneg hnn]
      have ha : (1 - δ τ) * s ≤ s := mul_le_of_le_one_left (by linarith only [hs1]) (by linarith only [hδp])
      have hb : δ τ * h τ ≤ 1 := mul_le_one₀ hδle (by linarith only [hlo]) hhi
      linarith only [ha, hb, hs1]
    have hR'_bd : |R' τ| ≤ (8 * u / X) * (2 * s) := by
      dsimp only [R']
      rw [abs_mul, abs_mul, abs_of_pos hδp]
      have h1 : |-s + Real.exp (-δ τ)| ≤ 2 * s := by
        rw [abs_le]; constructor <;> linarith only [hs1, hexp_le, hexp_pos]
      calc |γ τ| * δ τ * |-s + Real.exp (-δ τ)|
          ≤ (8 * u / X) * 1 * (2 * s) :=
            mul_le_mul (mul_le_mul hγ hδle hδp.le (by positivity)) h1 (abs_nonneg _) (by positivity)
        _ = (8 * u / X) * (2 * s) := by ring
    dsimp only [γ']; rw [abs_neg]
    have htri := abs_add_le (P' τ * R τ) (P τ * R' τ)
    have hp1 : |P' τ * R τ| ≤ 208 * u ^ 2 / X ^ 2 := by
      rw [abs_mul]
      calc |P' τ| * |R τ| ≤ (104 * u / (m * X)) * (2 * s) :=
            mul_le_mul hP' hR_bd (abs_nonneg _) (by positivity)
        _ = 208 * (u / X) * (s / m) := by ring
        _ = 208 * (u / X) * (u / X) := by rw [huX]
        _ = 208 * u ^ 2 / X ^ 2 := by ring
    have hp2 : |P τ * R' τ| ≤ 64 * u ^ 2 / X ^ 2 := by
      rw [abs_mul, abs_of_pos hPp]
      calc P τ * |R' τ| ≤ (4 / m) * ((8 * u / X) * (2 * s)) :=
            mul_le_mul hPle hR'_bd (abs_nonneg _) (by positivity)
        _ = 64 * (u / X) * (s / m) := by ring
        _ = 64 * (u / X) * (u / X) := by rw [huX]
        _ = 64 * u ^ 2 / X ^ 2 := by ring
    linarith only [htri, hp1, hp2, show 208 * u ^ 2 / X ^ 2 + 64 * u ^ 2 / X ^ 2 = 272 * u ^ 2 / X ^ 2 by ring]
  let F' : ℝ → ℝ := fun τ =>
    (-Real.exp (-δ τ) * (γ τ * δ τ) * h τ - Real.exp (-δ τ) * ((Real.exp (-δ τ) - h τ) * γ τ)) / h τ ^ 2 +
    (((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * (γ τ * δ τ)) * (2 * D τ) -
      (δ τ * (1 - δ τ) * Real.exp (-δ τ)) * (2 * (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ)))) /
      (2 * D τ) ^ 2
  have hd_F : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt F (F' τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, _, _, hDlo, _, hlo, _⟩ := hseg τ hτ
    have he : HasDerivAt (fun x => Real.exp (-δ x)) (-Real.exp (-δ τ) * (γ τ * δ τ)) τ := by
      simpa [mul_comm] using ((hd_δ τ hτ).fun_neg).exp
    have hpart1 : HasDerivAt (fun x => Real.exp (-δ x) / h x)
        ((-Real.exp (-δ τ) * (γ τ * δ τ) * h τ - Real.exp (-δ τ) * ((Real.exp (-δ τ) - h τ) * γ τ)) / h τ ^ 2) τ :=
      he.fun_div (hd_h τ hτ) (by linarith)
    have hnum2 : HasDerivAt (fun x => δ x * (1 - δ x) * Real.exp (-δ x))
        ((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * (γ τ * δ τ)) τ := by
      have ha : HasDerivAt (fun x => δ x * (1 - δ x)) ((1 - 2 * δ τ) * (γ τ * δ τ)) τ :=
        ((hd_δ τ hτ).fun_mul ((hasDerivAt_const τ (1 : ℝ)).fun_sub (hd_δ τ hτ))).congr_deriv (by ring)
      exact (ha.fun_mul he).congr_deriv (by ring)
    have hden2 : HasDerivAt (fun x => 2 * D x) (2 * (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ))) τ :=
      (hd_D τ hτ).const_mul 2
    have hpart2 := hnum2.fun_div hden2 (by linarith)
    exact (((hasDerivAt_const τ (3 / 2 : ℝ)).fun_add hpart1).fun_add hpart2).congr_deriv (by dsimp only [F']; ring)
  have hF_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |F τ| ≤ 5 := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hδp, hδle, hDlo, _, hlo, _⟩ := hseg τ hτ
    have hexp_le : Real.exp (-δ τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδp])
    have hexp_pos : 0 < Real.exp (-δ τ) := Real.exp_pos _
    have h1 : Real.exp (-δ τ) / h τ ≤ 2 := by rw [div_le_iff₀ (by linarith only [hlo])]; linarith only [hexp_le, hlo]
    have h2 : δ τ * (1 - δ τ) * Real.exp (-δ τ) / (2 * D τ) ≤ 1 := by
      rw [div_le_one (by linarith only [hDlo])]
      have h1d_nn : 0 ≤ 1 - δ τ := by linarith only [hδle]
      have ha : δ τ * (1 - δ τ) ≤ 1 := mul_le_one₀ hδle h1d_nn (by linarith only [hδp])
      have hb : δ τ * (1 - δ τ) * Real.exp (-δ τ) ≤ 1 :=
        mul_le_one₀ ha hexp_pos.le hexp_le
      linarith only [hb, hDlo]
    dsimp only [F]
    have hnn_F : 0 ≤ (3 / 2 : ℝ) + Real.exp (-δ τ) / h τ +
        δ τ * (1 - δ τ) * Real.exp (-δ τ) / (2 * D τ) := by
      have h1d_nn : 0 ≤ 1 - δ τ := by linarith only [hδle]
      have hhp : 0 < h τ := by linarith only [hlo]
      have hDp : 0 < D τ := by linarith only [hDlo]
      positivity
    rw [abs_of_nonneg hnn_F]
    linarith only [h1, h2]
  have hF'_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |F' τ| ≤ 128 * u / X := fun τ hτ => by
    obtain ⟨_, _, _, _, _, _, _, _, _, _, hδp, hδle, hDlo, hDhi, hlo, hhi⟩ := hseg τ hτ
    have hγ := hγ_bd τ hτ
    have hexp_le : Real.exp (-δ τ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδp])
    have hexp_pos : 0 < Real.exp (-δ τ) := Real.exp_pos _
    have hp1 : |(-Real.exp (-δ τ) * (γ τ * δ τ) * h τ -
        Real.exp (-δ τ) * ((Real.exp (-δ τ) - h τ) * γ τ)) / h τ ^ 2| ≤ 64 * u / X := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos (by linarith only [hlo] : 0 < h τ))]
      have hnum : |-Real.exp (-δ τ) * (γ τ * δ τ) * h τ -
          Real.exp (-δ τ) * ((Real.exp (-δ τ) - h τ) * γ τ)| ≤ 2 * |γ τ| := by
        rw [show -Real.exp (-δ τ) * (γ τ * δ τ) * h τ -
            Real.exp (-δ τ) * ((Real.exp (-δ τ) - h τ) * γ τ) =
          Real.exp (-δ τ) * (-(δ τ * h τ) - (Real.exp (-δ τ) - h τ)) * γ τ by ring, abs_mul]
        have hfac : |Real.exp (-δ τ) * (-(δ τ * h τ) - (Real.exp (-δ τ) - h τ))| ≤ 2 := by
          rw [abs_mul, abs_of_pos hexp_pos]
          have hδh_nn : 0 ≤ δ τ * h τ := mul_nonneg hδp.le (by linarith only [hlo])
          have hδh_le : δ τ * h τ ≤ 1 := mul_le_one₀ hδle (by linarith only [hlo]) hhi
          have hmid : |-(δ τ * h τ) - (Real.exp (-δ τ) - h τ)| ≤ 2 := by
            rw [abs_le]; constructor <;> linarith only [hδh_nn, hδh_le, hexp_pos, hexp_le, hlo, hhi]
          exact (mul_le_mul_of_nonneg_left hmid hexp_pos.le).trans
            (mul_le_of_le_one_left (by norm_num) hexp_le)
        exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      have hden : (1 / 4 : ℝ) ≤ h τ ^ 2 := by
        have := mul_le_mul hlo hlo (by norm_num) (by linarith only [hlo])
        linarith only [this, show h τ * h τ = h τ ^ 2 by ring]
      calc _ ≤ (2 * |γ τ|) / (1 / 4 : ℝ) := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = 8 * |γ τ| := by ring
        _ ≤ 8 * (8 * u / X) := mul_le_mul_of_nonneg_left hγ (by norm_num)
        _ = 64 * u / X := by ring
    have hp2 : |(((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * (γ τ * δ τ)) * (2 * D τ) -
        (δ τ * (1 - δ τ) * Real.exp (-δ τ)) * (2 * (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ)))) /
        (2 * D τ) ^ 2| ≤ 64 * u / X := by
      rw [abs_div, abs_of_pos (sq_pos_of_pos (by linarith only [hDlo] : 0 < 2 * D τ))]
      have hden : (1 : ℝ) ≤ (2 * D τ) ^ 2 := by
        have h2D : (1 : ℝ) ≤ 2 * D τ := by linarith only [hDlo]
        have := mul_le_mul h2D h2D (by norm_num) (by linarith only [h2D])
        linarith only [this, show (2 * D τ) * (2 * D τ) = (2 * D τ) ^ 2 by ring]
      have hnum : |((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * (γ τ * δ τ)) * (2 * D τ) -
          (δ τ * (1 - δ τ) * Real.exp (-δ τ)) * (2 * (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ)))| ≤
          8 * |γ τ| := by
        rw [show ((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * (γ τ * δ τ)) * (2 * D τ) -
            (δ τ * (1 - δ τ) * Real.exp (-δ τ)) * (2 * (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ))) =
          ((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * δ τ * (2 * D τ) +
            2 * δ τ ^ 2 * (1 - δ τ) ^ 2 * Real.exp (-δ τ) ^ 2) * γ τ by ring, abs_mul]
        have hfac : |(1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * δ τ * (2 * D τ) +
            2 * δ τ ^ 2 * (1 - δ τ) ^ 2 * Real.exp (-δ τ) ^ 2| ≤ 8 := by
          have h1d_nn : 0 ≤ 1 - δ τ := by linarith only [hδle]
          have hδ1d_nn : 0 ≤ δ τ * (1 - δ τ) := mul_nonneg hδp.le h1d_nn
          have hδ1d_le : δ τ * (1 - δ τ) ≤ 1 := mul_le_one₀ hδle h1d_nn (by linarith only [hδp])
          have ha : |(1 - 2 * δ τ - δ τ * (1 - δ τ))| ≤ 3 := by
            rw [abs_le]; constructor <;> linarith only [hδp, hδle, hδ1d_nn, hδ1d_le]
          have h2D_nn : 0 ≤ 2 * D τ := by linarith only [hDlo]
          have h2D_le : 2 * D τ ≤ 2 := by linarith only [hDhi]
          have hb : 0 ≤ Real.exp (-δ τ) * δ τ * (2 * D τ) :=
            mul_nonneg (mul_nonneg hexp_pos.le hδp.le) h2D_nn
          have hc : Real.exp (-δ τ) * δ τ * (2 * D τ) ≤ 2 := by
            have h1 : Real.exp (-δ τ) * δ τ ≤ 1 := mul_le_one₀ hexp_le hδp.le hδle
            calc Real.exp (-δ τ) * δ τ * (2 * D τ) ≤ 1 * 2 :=
                  mul_le_mul h1 h2D_le h2D_nn (by norm_num)
              _ = 2 := by norm_num
          have hd : |((1 - 2 * δ τ - δ τ * (1 - δ τ)) * (Real.exp (-δ τ) * δ τ * (2 * D τ)))| ≤ 6 := by
            rw [abs_mul, abs_of_nonneg hb]
            calc |(1 - 2 * δ τ - δ τ * (1 - δ τ))| * (Real.exp (-δ τ) * δ τ * (2 * D τ))
                ≤ 3 * 2 := mul_le_mul ha hc hb (by norm_num)
              _ = 6 := by norm_num
          have he2 : 0 ≤ 2 * δ τ ^ 2 * (1 - δ τ) ^ 2 * Real.exp (-δ τ) ^ 2 := by positivity
          have hf2 : 2 * δ τ ^ 2 * (1 - δ τ) ^ 2 * Real.exp (-δ τ) ^ 2 ≤ 2 := by
            have h1 : δ τ ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hδle hδp.le hδle
            have h2 : (1 - δ τ) ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ (by linarith only [hδp]) h1d_nn (by linarith only [hδp])
            have h3 : Real.exp (-δ τ) ^ 2 ≤ 1 := by rw [sq]; exact mul_le_one₀ hexp_le hexp_pos.le hexp_le
            have h12 : δ τ ^ 2 * (1 - δ τ) ^ 2 ≤ 1 := mul_le_one₀ h1 (sq_nonneg _) h2
            have h123 : δ τ ^ 2 * (1 - δ τ) ^ 2 * Real.exp (-δ τ) ^ 2 ≤ 1 := mul_le_one₀ h12 (sq_nonneg _) h3
            linarith only [h123]
          have htri := abs_add_le ((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * δ τ * (2 * D τ))
            (2 * δ τ ^ 2 * (1 - δ τ) ^ 2 * Real.exp (-δ τ) ^ 2)
          rw [abs_of_nonneg he2] at htri
          have hassoc : (1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * δ τ * (2 * D τ) =
            (1 - 2 * δ τ - δ τ * (1 - δ τ)) * (Real.exp (-δ τ) * δ τ * (2 * D τ)) := by ring
          have hd' : |(1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * δ τ * (2 * D τ)| ≤ 6 := by
            rw [hassoc]; exact hd
          linarith only [htri, hd', hf2]
        exact mul_le_mul_of_nonneg_right hfac (abs_nonneg _)
      calc _ ≤ (8 * |γ τ|) / 1 := div_le_div₀ (by positivity) hnum (by norm_num) hden
        _ = 8 * |γ τ| := div_one _
        _ ≤ 8 * (8 * u / X) := mul_le_mul_of_nonneg_left hγ (by norm_num)
        _ = 64 * u / X := by ring
    dsimp only [F']
    have htri := abs_add_le
      ((-Real.exp (-δ τ) * (γ τ * δ τ) * h τ - Real.exp (-δ τ) * ((Real.exp (-δ τ) - h τ) * γ τ)) / h τ ^ 2)
      ((((1 - 2 * δ τ - δ τ * (1 - δ τ)) * Real.exp (-δ τ) * (γ τ * δ τ)) * (2 * D τ) -
        (δ τ * (1 - δ τ) * Real.exp (-δ τ)) * (2 * (-(1 - δ τ) * Real.exp (-δ τ) * (γ τ * δ τ)))) / (2 * D τ) ^ 2)
    linarith only [htri, hp1, hp2, show 64 * u / X + 64 * u / X = 128 * u / X by ring]
  let a2 : ℝ → ℝ := fun τ => F' τ * γ τ + F τ * γ' τ + s ^ 2 / μ τ ^ 2
  have hd_a1 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt a1 (a2 τ) τ := fun τ hτ => by
    obtain ⟨_, _, _, _, hμp, _, _, _, _, _, _, _, _, _, _, _⟩ := hseg τ hτ
    have h1 := (hd_F τ hτ).fun_mul (hd_γ τ hτ)
    have h2 : HasDerivAt (fun x => s / μ x) (s ^ 2 / μ τ ^ 2) τ := by
      refine ((hasDerivAt_const τ s).fun_div (hd_μ τ) hμp.ne').congr_deriv ?_
      field_simp [hμp.ne']; ring
    exact h1.fun_add h2
  have ha2_bd : ∀ τ ∈ Set.Icc (0 : ℝ) 1, |a2 τ| ≤ 2400 * u ^ 2 / X ^ 2 := fun τ hτ => by
    obtain ⟨hμ1, _, _, _, hμp, _, _, _, _, _, _, _, _, _, _, _⟩ := hseg τ hτ
    have h1 : |F' τ * γ τ| ≤ 1024 * u ^ 2 / X ^ 2 := by
      rw [abs_mul]
      calc |F' τ| * |γ τ| ≤ (128 * u / X) * (8 * u / X) :=
            mul_le_mul (hF'_bd τ hτ) (hγ_bd τ hτ) (abs_nonneg _) (by positivity)
        _ = 1024 * u ^ 2 / X ^ 2 := by ring
    have h2 : |F τ * γ' τ| ≤ 1360 * u ^ 2 / X ^ 2 := by
      rw [abs_mul]
      calc |F τ| * |γ' τ| ≤ 5 * (272 * u ^ 2 / X ^ 2) :=
            mul_le_mul (hF_bd τ hτ) (hγ'_bd τ hτ) (abs_nonneg _) (by norm_num)
        _ = 1360 * u ^ 2 / X ^ 2 := by ring
    have h3 : |s ^ 2 / μ τ ^ 2| ≤ 4 * u ^ 2 / X ^ 2 := by
      rw [abs_of_pos (by positivity)]
      have hμ2 : m ^ 2 / 4 ≤ μ τ ^ 2 := by
        have := mul_le_mul hμ1 hμ1 (by linarith only [hm]) hμp.le
        linarith only [this, show m / 2 * (m / 2) = m ^ 2 / 4 by ring, show μ τ * μ τ = μ τ ^ 2 by ring]
      calc s ^ 2 / μ τ ^ 2 ≤ s ^ 2 / (m ^ 2 / 4) :=
            div_le_div_of_nonneg_left (sq_nonneg s) (by positivity) hμ2
        _ = 4 * (s / m) ^ 2 := by ring
        _ = 4 * (u / X) ^ 2 := by rw [huX]
        _ = 4 * u ^ 2 / X ^ 2 := by ring
    dsimp only [a2]
    have ta := abs_add_le (F' τ * γ τ + F τ * γ' τ) (s ^ 2 / μ τ ^ 2)
    have tb := abs_add_le (F' τ * γ τ) (F τ * γ' τ)
    have hnn : 0 ≤ u ^ 2 / X ^ 2 := by positivity
    linarith only [ta, tb, h1, h2, h3, hnn,
      show 1024 * u ^ 2 / X ^ 2 + 1360 * u ^ 2 / X ^ 2 + 4 * u ^ 2 / X ^ 2 = 2388 * (u ^ 2 / X ^ 2) by ring,
      show 2400 * u ^ 2 / X ^ 2 = 2400 * (u ^ 2 / X ^ 2) by ring]
  have ha_tay := taylor2_bound (f := aτ) (f' := a1) (f'' := a2)
    (M := 2400 * u ^ 2 / X ^ 2) (by positivity) hd_aτ hd_a1 ha2_bd
  have hmatch : epsFun m y s =
      (Lτ 1 - Lτ 0 - L1 0 - L2 0 / 2) + (aτ 1 - aτ 0 - a1 0) := by
    have hμ0 : μ 0 = m := by simp [μ]
    have hν0 : ν 0 = y := by simp [ν]
    have hμ1 : μ 1 = m - s := by simp [μ]
    have hν1 : ν 1 = y + 1 := by simp [ν]
    have hL10 : L1 0 = s * Real.log (hstar m y) + Real.log (y / tOfQ (m / y)) := by
      dsimp only [L1, hstar, t, q]; rw [hμ0, hν0]
      have hy_pos : 0 < y := by linarith
      rw [Real.log_div (mul_pos ht0.1 (Real.exp_pos _)).ne' hy_pos.ne',
        Real.log_mul ht0.1.ne' (Real.exp_pos _).ne', Real.log_exp,
        Real.log_div hy_pos.ne' ht0.1.ne']
      ring
    have hB_match : L2 0 / 2 + a1 0 = Bfun m y s := by
      have hy_pos : 0 < y := by linarith
      set t0 := tOfQ (m / y)
      set D0 := DFun t0
      have hD0_pos : 0 < D0 := DFun_pos ht0.1.le ht0.2.le
      have hty0 : t0 / y = δ0 * hFun δ0 / m := t_div_y_eq hm hy_pos
      have hqt0 : (m / y) * t0 = δ0 * hFun δ0 := by
        have := qFun_tOfQ hq0
        rw [qFun_eq_delta_mul_hFun ht0.1 ht0.2] at this
        field_simp [ht0.1.ne'] at this ⊢; linarith
      have hqt0_exp : δ0 * hFun δ0 = 1 - Real.exp (-δ0) := by
        unfold hFun; field_simp [hδ0_pos.ne']
      have hD0_def : D0 = 1 - δ0 * Real.exp (-δ0) := by
        unfold D0 DFun; dsimp only [δ0]; congr 3; ring
      have hh0_pos : 0 < hFun δ0 := lt_of_lt_of_le (by norm_num) (hFun_ge_half hδ0_pos hδ0_le)
      have hL20 : L2 0 / 2 = (t0 / (2 * y * D0)) * (δ0 * s ^ 2 - 2 * s + Real.exp (-δ0)) := by
        dsimp only [L2, P, Q, h, δ, D, t, q]; rw [hμ0, hν0]
        change (hFun δ0 / (m * D0)) * (δ0 ^ 2 * s ^ 2 - 2 * δ0 * s + δ0 * Real.exp (-δ0)) / 2 = _
        have h1 : hFun δ0 * δ0 / (m * D0) = t0 / (y * D0) := by
          rw [← div_div, mul_comm (hFun δ0) δ0, ← hty0, div_div]
        calc (hFun δ0 / (m * D0)) * (δ0 ^ 2 * s ^ 2 - 2 * δ0 * s + δ0 * Real.exp (-δ0)) / 2
            = (hFun δ0 * δ0 / (m * D0)) * (δ0 * s ^ 2 - 2 * s + Real.exp (-δ0)) / 2 := by ring
          _ = (t0 / (y * D0)) * (δ0 * s ^ 2 - 2 * s + Real.exp (-δ0)) / 2 := by rw [h1]
          _ = (t0 / (2 * y * D0)) * (δ0 * s ^ 2 - 2 * s + Real.exp (-δ0)) := by ring
      have ha10 : a1 0 = (t0 ^ 2 * (s + m / y) / (y * D0)) *
          (1 / t0 - 3 / (2 * δ0) - t0 * Real.exp (-δ0) / (2 * D0)) - 1 / y := by
        have h0_mem : (0 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨le_rfl, by norm_num⟩
        have hd_a_0 : HasDerivAt aτ (a1 0) 0 := hd_aτ 0 h0_mem
        have ht'0 : -γ 0 * δ 0 = t0 ^ 2 * (s + m / y) / (y * D0) := by
          dsimp only [γ, P, R, h, δ, D, t, q]; rw [hμ0, hν0]
          change -(-(hFun δ0 / (m * D0)) * ((1 - δ0) * s + δ0 * hFun δ0)) * δ0 = _
          have h1d : 1 - δ0 = t0 := by dsimp only [δ0]; ring
          rw [h1d, ← hqt0]
          have h1 : hFun δ0 * δ0 / (m * D0) = t0 / (y * D0) := by
            rw [← div_div, mul_comm (hFun δ0) δ0, ← hty0, div_div]
          calc -(-(hFun δ0 / (m * D0)) * (t0 * s + m / y * t0)) * δ0
              = (hFun δ0 * δ0 / (m * D0)) * (t0 * (s + m / y)) := by ring
            _ = (t0 / (y * D0)) * (t0 * (s + m / y)) := by rw [h1]
            _ = t0 ^ 2 * (s + m / y) / (y * D0) := by ring
        have hd_a_direct : HasDerivAt aτ
            ((t0 ^ 2 * (s + m / y) / (y * D0)) *
              (1 / t0 - 3 / (2 * δ0) - t0 * Real.exp (-δ0) / (2 * D0)) - 1 / y) 0 := by
          have h1 : HasDerivAt (fun x => Real.log (t x / ν x))
              (((-γ 0 * δ 0) / t 0) - 1 / ν 0) 0 := by
            have hdiv := (hd_t 0 h0_mem).fun_div (hd_ν 0) (by rw [hν0]; exact hy_pos.ne')
            have hpos : t 0 / ν 0 ≠ 0 := by
              dsimp only [t, q]; rw [hμ0, hν0]; exact div_ne_zero ht0.1.ne' hy_pos.ne'
            refine (hdiv.log hpos).congr_deriv ?_
            have ht0_ne : t 0 ≠ 0 := by dsimp only [t, q]; rw [hμ0, hν0]; exact ht0.1.ne'
            have hν0_ne : ν 0 ≠ 0 := by rw [hν0]; exact hy_pos.ne'
            field_simp [ht0_ne, hν0_ne]
          have h2 : HasDerivAt (fun x => (3 / 2 : ℝ) * Real.log (δ x))
              ((3 / 2 : ℝ) * ((γ 0 * δ 0) / δ 0)) 0 :=
            ((hd_δ 0 h0_mem).log (by dsimp only [δ, t, q]; rw [hμ0, hν0]; exact hδ0_pos.ne')).const_mul (3 / 2 : ℝ)
          have h3 : HasDerivAt (fun x => (1 / 2 : ℝ) * Real.log (D x))
              ((1 / 2 : ℝ) * ((-(1 - δ 0) * Real.exp (-δ 0) * (γ 0 * δ 0)) / D 0)) 0 :=
            ((hd_D 0 h0_mem).log (by dsimp only [D, t, q]; rw [hμ0, hν0]; exact hD0_pos.ne')).const_mul (1 / 2 : ℝ)
          have hcomb := (h1.fun_add h2).fun_sub h3
          refine hcomb.congr_deriv ?_
          have ht0_eq : t 0 = t0 := by dsimp only [t, q]; rw [hμ0, hν0]
          have hδ0_eq : δ 0 = δ0 := by dsimp only [δ, t, q]; rw [hμ0, hν0]
          have hD0_eq : D 0 = D0 := by dsimp only [D, t, q]; rw [hμ0, hν0]
          have h1d : 1 - δ0 = t0 := by dsimp only [δ0]; ring
          rw [hν0, ht0_eq, hδ0_eq, hD0_eq, h1d]
          have hγ0_eq : γ 0 * δ0 = -(t0 ^ 2 * (s + m / y) / (y * D0)) := by
            rw [hδ0_eq] at ht'0; linarith
          rw [show -γ 0 * δ0 = t0 ^ 2 * (s + m / y) / (y * D0) by linarith, hγ0_eq]
          field_simp [ht0.1.ne', hδ0_pos.ne', hD0_pos.ne', hy_pos.ne']; ring
        exact hd_a_0.unique hd_a_direct
      unfold Bfun; dsimp only [t0, δ0, D0] at hL20 ha10 ⊢
      linarith
    unfold epsFun
    dsimp only [Lτ, aτ]
    rw [hμ0, hν0, hμ1, hν1, hL10, ← hB_match]
    ring
  rw [hmatch]
  have htri := abs_add_le (Lτ 1 - Lτ 0 - L1 0 - L2 0 / 2) (aτ 1 - aτ 0 - a1 0)
  have hnn_u3 : 0 ≤ u ^ 3 / X ^ 2 := by positivity
  have hnn_u2 : 0 ≤ u ^ 2 / X ^ 2 := by positivity
  linarith only [htri, hL_tay, ha_tay, hnn_u3, hnn_u2,
    show 408 * (u ^ 2 + u ^ 3) / X ^ 2 / 6 + 2400 * u ^ 2 / X ^ 2 / 2 =
      1268 * (u ^ 2 / X ^ 2) + 68 * (u ^ 3 / X ^ 2) by ring,
    show 1300 * (u ^ 2 + u ^ 3) / X ^ 2 = 1300 * (u ^ 2 / X ^ 2) + 1300 * (u ^ 3 / X ^ 2) by ring]

lemma tendsto_tOfQ_atTop : Tendsto tOfQ atTop (nhds 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (tendsto_inv_atTop_zero : Tendsto (fun q : ℝ => q⁻¹) atTop (nhds 0)) ?_ ?_
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    exact (tOfQ_pos hq).le
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with q hq
    have h1 := (delta_bounds_of_q hq).1
    have hle : tOfQ q ≤ 1 / (1 + q) := by
      have : q / (1 + q) = 1 - 1 / (1 + q) := by field_simp [show 1 + q ≠ 0 by linarith]; ring
      linarith
    calc tOfQ q ≤ 1 / (1 + q) := hle
      _ ≤ 1 / q := div_le_div_of_nonneg_left (by norm_num) hq (by linarith)
      _ = q⁻¹ := one_div q

theorem W_ratio_s1_tendsto (y : ℝ) (hy : 1 ≤ y) :
    Tendsto (fun m : ℕ => y * Wfun ((m : ℝ) - 1) (y + 1) / Wfun (m : ℝ) y) atTop (nhds 1) := by
  have hy_pos : 0 < y := by linarith
  have hq_top : Tendsto (fun m : ℕ => (m : ℝ) / y) atTop atTop :=
    (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr hy_pos)).congr (fun m => by rw [div_eq_mul_inv])
  have ht_zero : Tendsto (fun m : ℕ => tOfQ ((m : ℝ) / y)) atTop (nhds 0) :=
    tendsto_tOfQ_atTop.comp hq_top
  have hδ_one : Tendsto (fun m : ℕ => 1 - tOfQ ((m : ℝ) / y)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ht_zero
  have hX_top : Tendsto (fun m : ℕ => (m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2) atTop atTop := by
    have hsq : Tendsto (fun m : ℕ => (1 - tOfQ ((m : ℝ) / y)) ^ 2) atTop (nhds 1) := by
      simpa using hδ_one.pow 2
    exact Filter.Tendsto.atTop_mul_pos (by norm_num) tendsto_natCast_atTop_atTop hsq
  have hB_zero : Tendsto (fun m : ℕ => Bfun (m : ℝ) y 1) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [mul_zero] using (tendsto_inv_atTop_zero.comp hX_top).const_mul (64 : ℝ))
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hB := Bfun_bound hm_pos hy_pos (le_rfl : (1 : ℝ) ≤ 1)
    have ht := tOfQ_mem (div_pos hm_pos hy_pos)
    have hδ1 : (1 - tOfQ ((m : ℝ) / y)) ^ 2 ≤ 1 := by
      have : 0 < 1 - tOfQ ((m : ℝ) / y) := by linarith [ht.2]
      have : 1 - tOfQ ((m : ℝ) / y) ≤ 1 := by linarith [ht.1]
      nlinarith
    rw [Real.norm_eq_abs]
    refine hB.trans ?_
    have hX_pos : 0 < (m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2 :=
      mul_pos hm_pos (sq_pos_of_pos (by linarith [ht.2]))
    dsimp only [Function.comp_def]
    rw [show 64 * ((m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2)⁻¹ =
      64 / ((m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2) by ring]
    apply div_le_div_of_nonneg_right _ hX_pos.le
    have : 1 * (1 - tOfQ ((m : ℝ) / y)) ^ 2 ≤ 1 := by linarith
    have : (1 * (1 - tOfQ ((m : ℝ) / y)) ^ 2) ^ 2 ≤ 1 := by nlinarith
    linarith
  have heps_zero : Tendsto (fun m : ℕ => epsFun (m : ℝ) y 1) atTop (nhds 0) := by
    refine squeeze_zero_norm' ?_ (by
      simpa only [zero_pow (by norm_num : 2 ≠ 0), mul_zero] using
        ((tendsto_inv_atTop_zero.comp hX_top).pow 2).const_mul (2600 : ℝ))
    filter_upwards [eventually_ge_atTop 2] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
    have hm2 : (1 : ℝ) ≤ (m : ℝ) / 2 := by
      have : (2 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      linarith
    have he := epsFun_bound hm_pos hy le_rfl hm2
    have ht := tOfQ_mem (div_pos hm_pos hy_pos)
    have hδ1 : (1 - tOfQ ((m : ℝ) / y)) ^ 2 ≤ 1 := by
      have : 0 < 1 - tOfQ ((m : ℝ) / y) := by linarith [ht.2]
      have : 1 - tOfQ ((m : ℝ) / y) ≤ 1 := by linarith [ht.1]
      nlinarith
    rw [Real.norm_eq_abs]
    refine he.trans ?_
    have hX_pos : 0 < (m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2 :=
      mul_pos hm_pos (sq_pos_of_pos (by linarith [ht.2]))
    dsimp only [Function.comp_def]
    rw [inv_pow, show 2600 * (((m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2) ^ 2)⁻¹ =
      2600 / ((m : ℝ) * (1 - tOfQ ((m : ℝ) / y)) ^ 2) ^ 2 by ring]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    have h1 : (1 * (1 - tOfQ ((m : ℝ) / y)) ^ 2) ^ 2 ≤ 1 := by nlinarith
    have h2 : (1 * (1 - tOfQ ((m : ℝ) / y)) ^ 2) ^ 3 ≤ 1 := by nlinarith
    linarith
  have hexp_tend : Tendsto (fun m : ℕ => Real.exp (-tOfQ ((m : ℝ) / y) + Bfun (m : ℝ) y 1 + epsFun (m : ℝ) y 1))
      atTop (nhds 1) := by
    have harg : Tendsto (fun m : ℕ => -tOfQ ((m : ℝ) / y) + Bfun (m : ℝ) y 1 + epsFun (m : ℝ) y 1)
        atTop (nhds 0) := by
      simpa using (ht_zero.neg.add hB_zero).add heps_zero
    simpa only [Function.comp_def, Real.exp_zero] using (Real.continuous_exp.tendsto 0).comp harg
  refine hexp_tend.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hm_gt : (1 : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : 1 < m)
  rw [mul_div_assoc, W_ratio hm_pos hy_pos hm_gt]
  set t := tOfQ ((m : ℝ) / y)
  have ht_pos : 0 < t := tOfQ_pos (div_pos hm_pos hy_pos)
  have h1 : y * (hstar (m : ℝ) y ^ (1 : ℝ) / t) = Real.exp (-t) := by
    rw [Real.rpow_one]; unfold hstar; dsimp only [t]
    field_simp [hy_pos.ne', ht_pos.ne']
    exact div_self ht_pos.ne'
  rw [← mul_assoc, h1, ← Real.exp_add, ← add_assoc]

theorem W_one_tendsto :
    Tendsto (fun m : ℕ => Wfun (m : ℝ) 1 / ((m : ℝ) / (Real.exp 1 - 1)) ^ m)
      atTop (nhds (2 / Real.sqrt rho)) := by
  have he1 : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
  have ht_zero : Tendsto (fun m : ℕ => tOfQ (m : ℝ)) atTop (nhds 0) :=
    tendsto_tOfQ_atTop.comp tendsto_natCast_atTop_atTop
  have hδ_one : Tendsto (fun m : ℕ => 1 - tOfQ (m : ℝ)) atTop (nhds 1) := by
    simpa using tendsto_const_nhds.sub ht_zero
  have hD_rho : Tendsto (fun m : ℕ => DFun (tOfQ (m : ℝ))) atTop (nhds rho) := by
    have hc : Continuous DFun := by unfold DFun; fun_prop
    have h0 : DFun 0 = rho := by simp [DFun, rho]
    rw [← h0]; exact (hc.tendsto 0).comp ht_zero
  have hmt_rho : Tendsto (fun m : ℕ => (m : ℝ) * tOfQ (m : ℝ)) atTop (nhds rho) := by
    have h1 : Tendsto (fun m : ℕ => 1 - Real.exp (tOfQ (m : ℝ) - 1)) atTop (nhds rho) := by
      have hc : Continuous (fun x : ℝ => 1 - Real.exp (x - 1)) := by fun_prop
      have h0 : 1 - Real.exp ((0 : ℝ) - 1) = rho := by simp [rho]
      rw [← h0]; exact (hc.tendsto 0).comp ht_zero
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have hq := qFun_tOfQ hm_pos
    unfold qFun at hq
    have ht_pos : 0 < tOfQ (m : ℝ) := tOfQ_pos hm_pos
    field_simp [ht_pos.ne'] at hq
    rw [mul_comm] at hq
    exact hq
  have hlog_lim : Tendsto (fun m : ℕ => (m : ℝ) * Real.log (rho / (Real.exp (-tOfQ (m : ℝ)) - Real.exp (-1))))
      atTop (nhds 1) := by
    have hf : HasDerivAt (fun x : ℝ => Real.log rho - Real.log (Real.exp (-x) - Real.exp (-1))) (1 / rho) 0 := by
      have h1 : HasDerivAt (fun x : ℝ => Real.exp (-x) - Real.exp (-1)) (-1) 0 := by
        have he : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-1) 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).fun_neg.exp
        simpa using he.sub_const (Real.exp (-1))
      have hval : Real.exp (-(0 : ℝ)) - Real.exp (-1) = rho := by simp [rho]
      have h2 := h1.log (by rw [hval]; exact rho_pos.ne')
      rw [hval] at h2
      exact ((hasDerivAt_const (0 : ℝ) (Real.log rho)).fun_sub h2).congr_deriv (by field_simp [rho_pos.ne']; ring)
    have hslope : Tendsto (fun x : ℝ => (Real.log rho - Real.log (Real.exp (-x) - Real.exp (-1))) / x)
        (nhdsWithin 0 {0}ᶜ) (nhds (1 / rho)) := by
      have := hf.tendsto_slope_zero
      simpa [smul_eq_mul, div_eq_inv_mul, sub_self, Real.exp_zero, rho] using this
    have ht_nhds : Tendsto (fun m : ℕ => tOfQ (m : ℝ)) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨ht_zero, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with m hm
      exact (tOfQ_pos (Nat.cast_pos.mpr hm)).ne'
    have hprod := hmt_rho.mul (hslope.comp ht_nhds)
    rw [mul_one_div_cancel rho_pos.ne'] at hprod
    refine hprod.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with m hm
    have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
    have ht := tOfQ_mem hm_pos
    have hden_pos : 0 < Real.exp (-tOfQ (m : ℝ)) - Real.exp (-1) := by
      have : Real.exp (-1) < Real.exp (-tOfQ (m : ℝ)) := Real.exp_lt_exp.mpr (by linarith [ht.2])
      linarith
    dsimp only [Function.comp_def]
    rw [Real.log_div rho_pos.ne' hden_pos.ne']
    field_simp [ht.1.ne']
  have hmain : Tendsto (fun m : ℕ =>
      (2 * Real.exp (-1) * ((1 - tOfQ (m : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (DFun (tOfQ (m : ℝ))))) *
        Real.exp ((m : ℝ) * Real.log (rho / (Real.exp (-tOfQ (m : ℝ)) - Real.exp (-1)))))
      atTop (nhds (2 / Real.sqrt rho)) := by
    have hpref : Tendsto (fun m : ℕ =>
        2 * Real.exp (-1) * ((1 - tOfQ (m : ℝ)) ^ (3 / 2 : ℝ) / Real.sqrt (DFun (tOfQ (m : ℝ)))))
        atTop (nhds (2 * Real.exp (-1) * (1 / Real.sqrt rho))) := by
      have h1 : Tendsto (fun m : ℕ => (1 - tOfQ (m : ℝ)) ^ (3 / 2 : ℝ)) atTop (nhds 1) := by
        simpa only [Function.comp_def, Real.one_rpow] using
          (Real.continuousAt_rpow_const (1 : ℝ) (3 / 2 : ℝ) (Or.inl one_ne_zero)).tendsto.comp hδ_one
      have h2 : Tendsto (fun m : ℕ => Real.sqrt (DFun (tOfQ (m : ℝ)))) atTop (nhds (Real.sqrt rho)) :=
        (Real.continuous_sqrt.tendsto rho).comp hD_rho
      exact (h1.div h2 (Real.sqrt_pos.mpr rho_pos).ne').const_mul _
    have hexp := (Real.continuous_exp.tendsto 1).comp hlog_lim
    have hmul := hpref.mul hexp
    have hval : 2 * Real.exp (-1) * (1 / Real.sqrt rho) * Real.exp 1 = 2 / Real.sqrt rho := by
      have : Real.exp (-1) * Real.exp 1 = 1 := by rw [← Real.exp_add]; simp
      calc 2 * Real.exp (-1) * (1 / Real.sqrt rho) * Real.exp 1
          = 2 * (Real.exp (-1) * Real.exp 1) / Real.sqrt rho := by ring
        _ = 2 / Real.sqrt rho := by rw [this, mul_one]
    rwa [hval] at hmul
  refine hmain.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with m hm
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  set t := tOfQ (m : ℝ)
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := tOfQ_mem hm_pos
  have hδ : 0 < 1 - t := by linarith [ht.2]
  have hD : 0 < DFun t := DFun_pos ht.1.le ht.2.le
  have hq : (1 - Real.exp (t - 1)) / t = (m : ℝ) := by
    have := qFun_tOfQ hm_pos; unfold qFun at this; exact this
  have hden_pos : 0 < Real.exp (-t) - Real.exp (-1) := by
    have : Real.exp (-1) < Real.exp (-t) := Real.exp_lt_exp.mpr (by linarith [ht.2])
    linarith
  have hW1 : Wfun (m : ℝ) 1 =
      2 * Real.exp (-1) * ((1 - t) ^ (3 / 2 : ℝ) / Real.sqrt (DFun t)) *
        (Real.exp (t - 1) / t) ^ m := by
    unfold Wfun Lfun phi afun hstar
    simp only [div_one, Real.Gamma_one, Real.log_one, mul_zero, add_zero]
    change 2 * Real.exp ((-(m : ℝ) * Real.log (t * Real.exp (-t)) - (m : ℝ) - 1 * Real.log t - 1) +
        (Real.log t + 3 / 2 * Real.log (1 - t) - 1 / 2 * Real.log (DFun t))) = _
    rw [Real.log_mul ht.1.ne' (Real.exp_pos _).ne', Real.log_exp]
    have hrearr : (-(m : ℝ) * (Real.log t + -t) - (m : ℝ) - 1 * Real.log t - 1) +
        (Real.log t + 3 / 2 * Real.log (1 - t) - 1 / 2 * Real.log (DFun t)) =
        (-1) + (Real.log (1 - t) * (3 / 2 : ℝ) - Real.log (DFun t) * (1 / 2 : ℝ)) +
        (m : ℝ) * Real.log (Real.exp (t - 1) / t) := by
      rw [Real.log_div (Real.exp_pos _).ne' ht.1.ne', Real.log_exp]; ring
    rw [hrearr, Real.exp_add, Real.exp_add, Real.exp_sub,
      ← Real.rpow_def_of_pos hδ, ← Real.rpow_def_of_pos hD, ← Real.sqrt_eq_rpow,
      Real.exp_nat_mul, Real.exp_log (div_pos (Real.exp_pos _) ht.1)]
    ring
  rw [hW1, mul_div_assoc]
  congr 1
  rw [← div_pow, Real.exp_nat_mul, Real.exp_log (div_pos rho_pos hden_pos)]
  congr 1
  have h1 : Real.exp (t - 1) / t / ((m : ℝ) / (Real.exp 1 - 1)) =
      Real.exp (t - 1) * (Real.exp 1 - 1) / (1 - Real.exp (t - 1)) := by
    rw [← hq]; field_simp [ht.1.ne', he1.ne', (show 1 - Real.exp (t - 1) ≠ 0 by
      have : Real.exp (t - 1) < 1 := Real.exp_lt_one_iff.mpr (by linarith [ht.2]); linarith)]
  rw [h1]
  have hnum : Real.exp (t - 1) * (Real.exp 1 - 1) = Real.exp t * rho := by
    unfold rho; rw [mul_sub, mul_sub, mul_one, mul_one, ← Real.exp_add, ← Real.exp_add]
    rw [show t - 1 + 1 = t by ring, show t + -1 = t - 1 by ring]
  have hden : 1 - Real.exp (t - 1) = Real.exp t * (Real.exp (-t) - Real.exp (-1)) := by
    rw [mul_sub, ← Real.exp_add, ← Real.exp_add, add_neg_cancel, Real.exp_zero]
    rw [show t + -1 = t - 1 by ring]
  rw [hnum, hden, mul_div_mul_left _ _ (Real.exp_pos t).ne']

end A096537WFull

namespace A096537Boundary

open Finset Filter Real Stirling MeasureTheory

lemma wendel_upper {x a : ℝ} (hx : 0 < x) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    Real.Gamma (x + a) ≤ x ^ a * Real.Gamma x := by
  have hconv := Real.convexOn_log_Gamma
  have h1 : x ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr hx
  have h2 : x + 1 ∈ Set.Ioi (0 : ℝ) := Set.mem_Ioi.mpr (by linarith)
  have hcomb : (1 - a) * x + a * (x + 1) = x + a := by ring
  have hle := hconv.2 h1 h2 (by linarith : 0 ≤ 1 - a) ha0 (by ring)
  simp only [smul_eq_mul, hcomb, Function.comp_apply] at hle
  have hg1 : Real.Gamma (x + 1) = x * Real.Gamma x := Real.Gamma_add_one hx.ne'
  rw [hg1, Real.log_mul hx.ne' (Real.Gamma_pos_of_pos hx).ne'] at hle
  have hlog : Real.log (Real.Gamma (x + a)) ≤ a * Real.log x + Real.log (Real.Gamma x) := by
    linarith
  have hexp := Real.exp_le_exp.mpr hlog
  rw [Real.exp_log (Real.Gamma_pos_of_pos (by linarith)), Real.exp_add,
    Real.exp_log (Real.Gamma_pos_of_pos hx), show a * Real.log x = Real.log x * a by ring,
    ← Real.rpow_def_of_pos hx] at hexp
  exact hexp

lemma A_lower_of_v {A v : ℕ → ℝ}
    (hv_ge : ∀ n : ℕ, 1 ≤ n → ((n : ℝ) / ((n : ℝ) + 1)) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ) / (2 * Real.pi) ≤ v n)
    (hv_le : ∀ n : ℕ, 1 ≤ n → v n ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ))
    (hA_ge : ∀ n : ℕ, 1 ≤ n →
      6 * (n : ℝ) * v n -
        ∑ i ∈ range (n - 1), 6 * ((i + 1 : ℕ) : ℝ) * v (i + 1) * v (n - 1 - i) ≤ A (n + 1))
    (hch_sum : ∀ n : ℕ, 4 ≤ n → ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / (Nat.choose (n - 1) m : ℝ) ≤ 2)
    (n : ℕ) (hn : 4 ≤ n) :
    (1 - 5 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi ≤ A (n + 1) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hfact_n : (n.factorial : ℝ) = (n : ℝ) * ((n - 1).factorial : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
    simp [Nat.factorial_succ]
  have hlead : (1 - 1 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi ≤ 6 * (n : ℝ) * v n := by
    have hv := hv_ge n (by omega)
    have h1 : 1 - 1 / (n : ℝ) ≤ (n : ℝ) / ((n : ℝ) + 1) := by
      have hsub : 1 - 1 / (n : ℝ) = ((n : ℝ) - 1) / (n : ℝ) := by field_simp
      rw [hsub, div_le_div_iff₀ hn_pos (by linarith)]
      nlinarith
    have hmul := mul_le_mul_of_nonneg_left hv (by positivity : (0 : ℝ) ≤ 6 * (n : ℝ))
    refine le_trans ?_ hmul
    rw [hfact_n, pow_succ]
    have hsimp : 6 * (n : ℝ) * (((n : ℝ) / ((n : ℝ) + 1)) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ) / (2 * Real.pi)) =
        ((n : ℝ) / ((n : ℝ) + 1)) * ((3 : ℝ) ^ n * 3 * ((n : ℝ) * ((n - 1).factorial : ℝ)) / Real.pi) := by ring
    rw [hsimp, show (1 - 1 / (n : ℝ)) * ((3 : ℝ) ^ n * 3) * ((n : ℝ) * ((n - 1).factorial : ℝ)) / Real.pi =
      (1 - 1 / (n : ℝ)) * ((3 : ℝ) ^ n * 3 * ((n : ℝ) * ((n - 1).factorial : ℝ)) / Real.pi) by ring]
    exact mul_le_mul_of_nonneg_right h1 (by positivity)
  have hsub : ∑ i ∈ range (n - 1), 6 * ((i + 1 : ℕ) : ℝ) * v (i + 1) * v (n - 1 - i) ≤
      (4 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi := by
    have hreidx : ∑ i ∈ range (n - 1), 6 * ((i + 1 : ℕ) : ℝ) * v (i + 1) * v (n - 1 - i) =
        ∑ m ∈ Icc 1 (n - 1), 6 * (m : ℝ) * v m * v (n - m) := by
      refine Finset.sum_bij (fun i _ => i + 1) ?_ ?_ ?_ ?_
      · intro i hi; simp only [mem_range, mem_Icc] at hi ⊢; omega
      · intro i1 _ i2 _ h; omega
      · intro m hm; simp only [mem_Icc] at hm
        exact ⟨m - 1, Finset.mem_range.mpr (by omega), by omega⟩
      · intro i hi; have := Finset.mem_range.mp hi
        rw [show n - 1 - i = n - (i + 1) by omega]
    rw [hreidx]
    have hterm : ∀ m ∈ Icc 1 (n - 1),
        6 * (m : ℝ) * v m * v (n - m) ≤
          (1 / 2 : ℝ) * (3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
            ((1 : ℝ) / (Nat.choose (n - 1) m : ℝ)) := by
      intro m hm
      have hm' := Finset.mem_Icc.mp hm
      have hv1 := hv_le m hm'.1
      have hv2 := hv_le (n - m) (by omega)
      have hv1_nn : 0 ≤ v m := le_trans (by positivity) (hv_ge m hm'.1)
      have hprod := mul_le_mul hv1 hv2 (le_trans (by positivity) (hv_ge (n - m) (by omega))) (by positivity)
      have hmul := mul_le_mul_of_nonneg_left hprod (by positivity : (0 : ℝ) ≤ 6 * (m : ℝ))
      rw [← mul_assoc] at hmul
      refine hmul.trans (le_of_eq ?_)
      have hpow : (3 : ℝ) ^ m * (3 : ℝ) ^ (n - m) = (3 : ℝ) ^ n := by
        rw [← pow_add, show m + (n - m) = n by omega]
      have hfm : (m : ℝ) * ((m - 1).factorial : ℝ) = (m.factorial : ℝ) := by
        obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
        simp [Nat.factorial_succ]
      have hch : (Nat.choose (n - 1) m : ℝ) * (m.factorial : ℝ) * ((n - 1 - m).factorial : ℝ) =
          ((n - 1).factorial : ℝ) := by
        exact_mod_cast Nat.choose_mul_factorial_mul_factorial hm'.2
      have hch_ne : (Nat.choose (n - 1) m : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.choose_pos hm'.2).ne'
      have hidx : n - m - 1 = n - 1 - m := by omega
      rw [hidx, pow_succ]
      calc 6 * (m : ℝ) * ((1 / 2 : ℝ) * (3 : ℝ) ^ m * ((m - 1).factorial : ℝ) *
            ((1 / 2 : ℝ) * (3 : ℝ) ^ (n - m) * ((n - 1 - m).factorial : ℝ)))
          = (1 / 2 : ℝ) * (((3 : ℝ) ^ m * (3 : ℝ) ^ (n - m)) * 3) *
              (((m : ℝ) * ((m - 1).factorial : ℝ)) * ((n - 1 - m).factorial : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ n * 3) * ((m.factorial : ℝ) * ((n - 1 - m).factorial : ℝ)) := by
              rw [hpow, hfm]
        _ = (1 / 2 : ℝ) * ((3 : ℝ) ^ n * 3) * ((n - 1).factorial : ℝ) *
              ((1 : ℝ) / (Nat.choose (n - 1) m : ℝ)) := by
              field_simp; rw [← hch]; ring
    have hsum1 : ∑ m ∈ Icc 1 (n - 1), 6 * (m : ℝ) * v m * v (n - m) ≤
        (1 / 2 : ℝ) * (3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) * 2 := by
      calc ∑ m ∈ Icc 1 (n - 1), 6 * (m : ℝ) * v m * v (n - m)
          ≤ ∑ m ∈ Icc 1 (n - 1), (1 / 2 : ℝ) * (3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
              ((1 : ℝ) / (Nat.choose (n - 1) m : ℝ)) := Finset.sum_le_sum hterm
        _ = (1 / 2 : ℝ) * (3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) *
              ∑ m ∈ Icc 1 (n - 1), (1 : ℝ) / (Nat.choose (n - 1) m : ℝ) := (Finset.mul_sum ..).symm
        _ ≤ (1 / 2 : ℝ) * (3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) * 2 :=
              mul_le_mul_of_nonneg_left (hch_sum n hn) (by positivity)
    refine hsum1.trans ?_
    rw [hfact_n]
    have hpi : Real.pi < 4 := Real.pi_lt_four
    have hsimp : (4 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * ((n : ℝ) * ((n - 1).factorial : ℝ)) / Real.pi =
        (4 / Real.pi) * ((3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ)) := by
      field_simp
    rw [hsimp]
    have h4pi : 1 ≤ 4 / Real.pi := (one_le_div Real.pi_pos).mpr hpi.le
    calc (1 / 2 : ℝ) * (3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ) * 2
        = 1 * ((3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ)) := by ring
      _ ≤ (4 / Real.pi) * ((3 : ℝ) ^ (n + 1) * ((n - 1).factorial : ℝ)) :=
          mul_le_mul_of_nonneg_right h4pi (by positivity)
  have hA := hA_ge n (by omega)
  linarith [show (1 - 5 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi =
    (1 - 1 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi -
    (4 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi by ring]

lemma tendsto_one_add_div_rpow (a b : ℝ) :
    Tendsto (fun n : ℕ => (1 + a / (n : ℝ)) ^ ((n : ℝ) + b)) atTop (nhds (Real.exp a)) := by
  by_cases ha : a = 0
  · subst ha; simp only [zero_div, add_zero, Real.one_rpow, Real.exp_zero]; exact tendsto_const_nhds
  · have hlog_d : HasDerivAt (fun x : ℝ => Real.log (1 + x)) 1 0 := by
      have hs : HasDerivAt (fun x : ℝ => 1 + x) 1 (0 : ℝ) := by
        simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add (hasDerivAt_id (0 : ℝ))
      simpa using hs.log (by norm_num : (1 : ℝ) + 0 ≠ 0)
    have hslope : Tendsto (fun x : ℝ => Real.log (1 + x) / x) (nhdsWithin 0 {0}ᶜ) (nhds 1) := by
      simpa [smul_eq_mul, div_eq_inv_mul, add_zero, Real.log_one] using hlog_d.tendsto_slope_zero
    have ha_div : Tendsto (fun n : ℕ => a / (n : ℝ)) atTop (nhdsWithin 0 {0}ᶜ) := by
      rw [tendsto_nhdsWithin_iff]
      refine ⟨by simpa [div_eq_mul_inv] using (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a, ?_⟩
      filter_upwards [eventually_gt_atTop 0] with n hn
      exact div_ne_zero ha (Nat.cast_pos.mpr hn).ne'
    have h1 : Tendsto (fun n : ℕ => Real.log (1 + a / (n : ℝ)) / (a / (n : ℝ))) atTop (nhds 1) :=
      hslope.comp ha_div
    have h2 : Tendsto (fun n : ℕ => ((n : ℝ) + b) * (a / (n : ℝ))) atTop (nhds a) := by
      have hbn : Tendsto (fun n : ℕ => a + b * a / (n : ℝ)) atTop (nhds a) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul (b * a))
      refine hbn.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hn' : (n : ℝ) ≠ 0 := (Nat.cast_pos.mpr hn).ne'
      field_simp
    have harg : Tendsto (fun n : ℕ => ((n : ℝ) + b) * Real.log (1 + a / (n : ℝ))) atTop (nhds a) := by
      have hmul := h2.mul h1
      rw [mul_one] at hmul
      refine hmul.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with n hn
      have hne : a / (n : ℝ) ≠ 0 := div_ne_zero ha (Nat.cast_pos.mpr hn).ne'
      field_simp [hne]
    have hexp : Tendsto (fun n : ℕ => Real.exp (((n : ℝ) + b) * Real.log (1 + a / (n : ℝ)))) atTop (nhds (Real.exp a)) :=
      (Real.continuous_exp.tendsto a).comp harg
    refine hexp.congr' ?_
    have hpos : ∀ᶠ n : ℕ in atTop, 0 < 1 + a / (n : ℝ) := by
      have hbase : Tendsto (fun n : ℕ => 1 + a / (n : ℝ)) atTop (nhds 1) := by
        simpa [div_eq_mul_inv] using tendsto_const_nhds.add
          ((tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).const_mul a)
      exact hbase.eventually (lt_mem_nhds (by norm_num))
    filter_upwards [hpos] with n hn
    rw [Real.rpow_def_of_pos hn, mul_comm]

lemma Gamma_three_halves_upper {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      Real.Gamma ((3 * (j : ℝ) - 1) / 2) ≤
        (1 + ε) * Real.sqrt (2 * Real.pi) *
          (3 * (j : ℝ) / 2) ^ (3 * (j : ℝ) / 2 - 1) * Real.exp (-(3 * (j : ℝ) / 2)) := by
  have hst : ∀ᶠ n : ℕ in atTop, stirlingSeq n ≤ (1 + ε / 4) * Real.sqrt Real.pi :=
    tendsto_stirlingSeq_sqrt_pi.eventually (ge_mem_nhds (by
      have : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos; nlinarith))
  have heven : ∀ᶠ k : ℕ in atTop,
      let j := 2 * k + 1
      Real.Gamma ((3 * (j : ℝ) - 1) / 2) ≤
        (1 + ε) * Real.sqrt (2 * Real.pi) *
          (3 * (j : ℝ) / 2) ^ (3 * (j : ℝ) / 2 - 1) * Real.exp (-(3 * (j : ℝ) / 2)) := by
    have hlim : Tendsto (fun k : ℕ =>
        ((3 * k).factorial : ℝ) /
          (Real.sqrt (2 * Real.pi) * (3 * ((2 * k + 1 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 - 1) *
            Real.exp (-(3 * ((2 * k + 1 : ℕ) : ℝ) / 2)))) atTop (nhds 1) := by
      have h1 : Tendsto (fun k : ℕ => stirlingSeq (3 * k) / Real.sqrt Real.pi) atTop (nhds 1) := by
        have h3k : Tendsto (fun k : ℕ => 3 * k) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
        have := (tendsto_stirlingSeq_sqrt_pi.comp h3k).div_const (Real.sqrt Real.pi)
        rwa [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at this
      have h2 : Tendsto (fun k : ℕ => ((1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℝ) + (1 / 6 : ℝ))) ^ (-3 : ℝ) * Real.exp (3 / 2 : ℝ))
          atTop (nhds 1) := by
        have ht := tendsto_one_add_div_rpow (1 / 2 : ℝ) (1 / 6 : ℝ)
        have hp := (Real.continuousAt_rpow_const (Real.exp (1 / 2 : ℝ)) (-3 : ℝ)
          (Or.inl (Real.exp_pos _).ne')).tendsto.comp ht
        have hm := hp.mul_const (Real.exp (3 / 2 : ℝ))
        have hval : (Real.exp (1 / 2 : ℝ)) ^ (-3 : ℝ) * Real.exp (3 / 2 : ℝ) = 1 := by
          rw [← Real.exp_mul, ← Real.exp_add]; norm_num
        rwa [hval] at hm
      have hprod := h1.mul h2
      rw [mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
      have h3k_pos : (0 : ℝ) < (3 * k : ℝ) := by positivity
      have hj_eq : 3 * ((2 * k + 1 : ℕ) : ℝ) / 2 = 3 * (k : ℝ) * (1 + (1 / 2 : ℝ) / (k : ℝ)) := by
        push_cast; field_simp
      have hexp_eq : 3 * ((2 * k + 1 : ℕ) : ℝ) / 2 - 1 = 3 * ((k : ℝ) + (1 / 6 : ℝ)) := by
        push_cast; ring
      have hbase_pos : 0 < 1 + (1 / 2 : ℝ) / (k : ℝ) := by positivity
      have hrpow_split : (3 * ((2 * k + 1 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 - 1) =
          (3 * (k : ℝ)) ^ (3 * (k : ℝ) + (1 / 2 : ℝ)) *
            ((1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℝ) + (1 / 6 : ℝ))) ^ (3 : ℝ) := by
        rw [hexp_eq, hj_eq, Real.mul_rpow h3k_pos.le hbase_pos.le,
          show 3 * ((k : ℝ) + 1 / 6) = 3 * (k : ℝ) + 1 / 2 by ring,
          show ((1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℝ) + 1 / 6)) ^ (3 : ℝ) =
            (1 + (1 / 2 : ℝ) / (k : ℝ)) ^ (3 * (k : ℝ) + 1 / 2) by
            rw [← Real.rpow_mul hbase_pos.le]; congr 1; ring]
      have hst_eq : ((3 * k).factorial : ℝ) =
          (stirlingSeq (3 * k) / Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi) *
            (3 * (k : ℝ)) ^ (3 * (k : ℝ) + 1 / 2) * Real.exp (-(3 * (k : ℝ))) := by
        unfold stirlingSeq
        have hsq : Real.sqrt (2 * (3 * k : ℕ)) * Real.sqrt Real.pi =
            Real.sqrt (2 * Real.pi) * (3 * (k : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_eq_rpow,
            ← Real.sqrt_mul (by positivity)]; congr 1; push_cast; ring
        have hpow_3k : (3 * (k : ℝ)) ^ (3 * (k : ℝ) + 1 / 2) =
            (3 * (k : ℝ)) ^ (3 * k) * (3 * (k : ℝ)) ^ (1 / 2 : ℝ) := by
          rw [Real.rpow_add h3k_pos, show (3 * (k : ℝ)) = ((3 * k : ℕ) : ℝ) by push_cast; ring,
            Real.rpow_natCast]
        have hexp_3k : Real.exp (-(3 * (k : ℝ))) = ((Real.exp 1) ^ (3 * k))⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; push_cast; ring
        rw [hpow_3k, hexp_3k]
        have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hne2 : Real.sqrt (2 * (3 * k : ℕ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hne3 : (3 * (k : ℝ)) ^ (3 * k) ≠ 0 := pow_ne_zero _ h3k_pos.ne'
        have hne4 : Real.exp 1 ^ (3 * k) ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
        have hdiv : ((3 * k : ℕ) : ℝ) / Real.exp 1 = (3 * (k : ℝ)) / Real.exp 1 := by push_cast; rfl
        rw [hdiv, div_pow]
        field_simp
        exact hsq
      have hexp_split : Real.exp (-(3 * ((2 * k + 1 : ℕ) : ℝ) / 2)) =
          Real.exp (-(3 * (k : ℝ))) * (Real.exp (3 / 2 : ℝ))⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; push_cast; ring
      have hrpow_neg : ((1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℝ) + 1 / 6)) ^ (-3 : ℝ) =
          (((1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℝ) + 1 / 6)) ^ (3 : ℝ))⁻¹ := by
        rw [Real.rpow_neg (Real.rpow_nonneg hbase_pos.le _)]
      rw [hst_eq, hrpow_split, hexp_split, hrpow_neg]
      have hne_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne_p1 : (3 * (k : ℝ)) ^ (3 * (k : ℝ) + 1 / 2) ≠ 0 := (Real.rpow_pos_of_pos h3k_pos _).ne'
      have hne_p2 : ((1 + (1 / 2 : ℝ) / (k : ℝ)) ^ ((k : ℝ) + 1 / 6)) ^ (3 : ℝ) ≠ 0 :=
        (Real.rpow_pos_of_pos (Real.rpow_pos_of_pos hbase_pos _) _).ne'
      have hne_e1 : Real.exp (-(3 * (k : ℝ))) ≠ 0 := (Real.exp_pos _).ne'
      have hne_e2 : Real.exp (3 / 2 : ℝ) ≠ 0 := (Real.exp_pos _).ne'
      field_simp
    filter_upwards [hlim.eventually (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)), eventually_gt_atTop 0] with k hk hk0
    dsimp only
    have hden : 0 < Real.sqrt (2 * Real.pi) *
        (3 * ((2 * k + 1 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 - 1) *
        Real.exp (-(3 * ((2 * k + 1 : ℕ) : ℝ) / 2)) := by
      have : (0 : ℝ) < 3 * ((2 * k + 1 : ℕ) : ℝ) / 2 := by positivity
      positivity
    have hG : Real.Gamma ((3 * ((2 * k + 1 : ℕ) : ℝ) - 1) / 2) = ((3 * k).factorial : ℝ) := by
      rw [show (3 * ((2 * k + 1 : ℕ) : ℝ) - 1) / 2 = ((3 * k : ℕ) : ℝ) + 1 by push_cast; ring,
        Real.Gamma_nat_eq_factorial]
    rw [hG]
    have := (div_le_iff₀ hden).mp hk
    linarith [show (1 + ε) * (Real.sqrt (2 * Real.pi) *
        (3 * ((2 * k + 1 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 - 1) *
        Real.exp (-(3 * ((2 * k + 1 : ℕ) : ℝ) / 2))) =
      (1 + ε) * Real.sqrt (2 * Real.pi) *
        (3 * ((2 * k + 1 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 1 : ℕ) : ℝ) / 2 - 1) *
        Real.exp (-(3 * ((2 * k + 1 : ℕ) : ℝ) / 2)) by ring]
  have hodd : ∀ᶠ k : ℕ in atTop,
      let j := 2 * k + 2
      Real.Gamma ((3 * (j : ℝ) - 1) / 2) ≤
        (1 + ε) * Real.sqrt (2 * Real.pi) *
          (3 * (j : ℝ) / 2) ^ (3 * (j : ℝ) / 2 - 1) * Real.exp (-(3 * (j : ℝ) / 2)) := by
    have hlim : Tendsto (fun k : ℕ =>
        Real.sqrt ((3 * k + 2 : ℕ) : ℝ) * ((3 * k + 1).factorial : ℝ) /
          (Real.sqrt (2 * Real.pi) * (3 * ((2 * k + 2 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 2 : ℕ) : ℝ) / 2 - 1) *
            Real.exp (-(3 * ((2 * k + 2 : ℕ) : ℝ) / 2)))) atTop (nhds 1) := by
      have h3k1 : Tendsto (fun k : ℕ => 3 * k + 1) atTop atTop :=
        Filter.tendsto_atTop_atTop.mpr fun b => ⟨b, fun n hn => by omega⟩
      have h1 : Tendsto (fun k : ℕ => stirlingSeq (3 * k + 1) / Real.sqrt Real.pi) atTop (nhds 1) := by
        have := (tendsto_stirlingSeq_sqrt_pi.comp h3k1).div_const (Real.sqrt Real.pi)
        rwa [div_self (Real.sqrt_pos.mpr Real.pi_pos).ne'] at this
      have h2 : Tendsto (fun k : ℕ => Real.sqrt (((3 * k + 2 : ℕ) : ℝ) / ((3 * k + 1 : ℕ) : ℝ))) atTop (nhds 1) := by
        have hr : Tendsto (fun k : ℕ => 1 + (1 : ℝ) / ((3 * k + 1 : ℕ) : ℝ)) atTop (nhds 1) := by
          have hnat : Tendsto (fun k : ℕ => ((3 * k + 1 : ℕ) : ℝ)) atTop atTop :=
            tendsto_natCast_atTop_atTop.comp h3k1
          have := tendsto_inv_atTop_zero.comp hnat
          simpa [Function.comp_def, one_div] using tendsto_const_nhds.add this
        have hsq := (Real.continuous_sqrt.tendsto 1).comp hr
        rw [Real.sqrt_one] at hsq
        refine hsq.congr' (Filter.Eventually.of_forall fun k => ?_)
        dsimp only [Function.comp_def]
        congr 1; push_cast
        have hne : (3 * (k : ℝ) + 1) ≠ 0 := by positivity
        field_simp [hne]; ring
      have h3 : Tendsto (fun k : ℕ => ((1 + (2 : ℝ) / ((3 * k + 1 : ℕ) : ℝ)) ^ (((3 * k + 1 : ℕ) : ℝ) + 1))⁻¹ * Real.exp 2)
          atTop (nhds 1) := by
        have ht := (tendsto_one_add_div_rpow 2 1).comp h3k1
        have hi := (ht.inv₀ (Real.exp_pos 2).ne').mul_const (Real.exp 2)
        rwa [inv_mul_cancel₀ (Real.exp_pos 2).ne'] at hi
      have hprod := (h1.mul h2).mul h3
      rw [mul_one, mul_one] at hprod
      refine hprod.congr' ?_
      filter_upwards [eventually_gt_atTop 0] with k hk
      set N := 3 * k + 1
      have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
      have hN2_pos : (0 : ℝ) < ((3 * k + 2 : ℕ) : ℝ) := by positivity
      have hbase_pos : 0 < 1 + (2 : ℝ) / (N : ℝ) := by positivity
      have hj_eq : 3 * ((2 * k + 2 : ℕ) : ℝ) / 2 = (N : ℝ) * (1 + (2 : ℝ) / (N : ℝ)) := by
        dsimp only [N]; push_cast; field_simp; ring
      have hexp_j : 3 * ((2 * k + 2 : ℕ) : ℝ) / 2 - 1 = (N : ℝ) + 1 := by
        dsimp only [N]; push_cast; ring
      have hrpow_split : (3 * ((2 * k + 2 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 2 : ℕ) : ℝ) / 2 - 1) =
          (N : ℝ) ^ (N + 1) * (1 + (2 : ℝ) / (N : ℝ)) ^ ((N : ℝ) + 1) := by
        rw [hexp_j, hj_eq, Real.mul_rpow hN_pos.le hbase_pos.le,
          show (N : ℝ) + 1 = ((N + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
      have hst_eq : (N.factorial : ℝ) =
          (stirlingSeq N / Real.sqrt Real.pi) * Real.sqrt (2 * Real.pi) *
            Real.sqrt (N : ℝ) * (N : ℝ) ^ N * Real.exp (-(N : ℝ)) := by
        unfold stirlingSeq
        have hsq : Real.sqrt (2 * (N : ℝ)) * Real.sqrt Real.pi = Real.sqrt (2 * Real.pi) * Real.sqrt (N : ℝ) := by
          rw [← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]; congr 1; ring
        have hexp_N : Real.exp (-(N : ℝ)) = ((Real.exp 1) ^ N)⁻¹ := by
          rw [← Real.exp_nat_mul, ← Real.exp_neg]; congr 1; ring
        rw [hexp_N, div_pow]
        have hne1 : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
        have hne2 : Real.sqrt (2 * (N : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
        have hne3 : (N : ℝ) ^ N ≠ 0 := pow_ne_zero _ hN_pos.ne'
        have hne4 : Real.exp 1 ^ N ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
        field_simp
        exact hsq
      have hexp_split : Real.exp (-(3 * ((2 * k + 2 : ℕ) : ℝ) / 2)) =
          Real.exp (-(N : ℝ)) * (Real.exp 2)⁻¹ := by
        rw [← Real.exp_neg, ← Real.exp_add]; congr 1; dsimp only [N]; push_cast; ring
      have hsq_rat : Real.sqrt (((3 * k + 2 : ℕ) : ℝ) / (N : ℝ)) =
          Real.sqrt ((3 * k + 2 : ℕ) : ℝ) / Real.sqrt (N : ℝ) := Real.sqrt_div hN2_pos.le _
      have hsq_mul : Real.sqrt (N : ℝ) ^ 2 = (N : ℝ) := Real.sq_sqrt hN_pos.le
      rw [hst_eq, hrpow_split, hexp_split, hsq_rat]
      have hne_sq : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne_sN : Real.sqrt (N : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hN_pos).ne'
      have hne_p1 : (N : ℝ) ^ N ≠ 0 := pow_ne_zero _ hN_pos.ne'
      have hne_p2 : (1 + (2 : ℝ) / (N : ℝ)) ^ ((N : ℝ) + 1) ≠ 0 := (Real.rpow_pos_of_pos hbase_pos _).ne'
      have hne_e1 : Real.exp (-(N : ℝ)) ≠ 0 := (Real.exp_pos _).ne'
      have hne_e2 : Real.exp 2 ≠ 0 := (Real.exp_pos _).ne'
      field_simp
      rw [hsq_mul, pow_succ, show N = 3 * k + 1 from rfl, pow_succ]
      ring
    filter_upwards [hlim.eventually (ge_mem_nhds (by linarith : (1 : ℝ) < 1 + ε)), eventually_gt_atTop 0] with k hk hk0
    have hden : 0 < Real.sqrt (2 * Real.pi) *
        (3 * ((2 * k + 2 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 2 : ℕ) : ℝ) / 2 - 1) *
        Real.exp (-(3 * ((2 * k + 2 : ℕ) : ℝ) / 2)) := by
      have : (0 : ℝ) < 3 * ((2 * k + 2 : ℕ) : ℝ) / 2 := by positivity
      positivity
    have hG_le : Real.Gamma ((3 * ((2 * k + 2 : ℕ) : ℝ) - 1) / 2) ≤
        Real.sqrt ((3 * k + 2 : ℕ) : ℝ) * ((3 * k + 1).factorial : ℝ) := by
      have hw := wendel_upper (x := ((3 * k + 2 : ℕ) : ℝ)) (a := 1 / 2) (by positivity) (by norm_num) (by norm_num)
      rw [← Real.sqrt_eq_rpow] at hw
      have harg : (3 * ((2 * k + 2 : ℕ) : ℝ) - 1) / 2 = ((3 * k + 2 : ℕ) : ℝ) + 1 / 2 := by push_cast; ring
      have hGf : Real.Gamma ((3 * k + 2 : ℕ) : ℝ) = ((3 * k + 1).factorial : ℝ) := by
        rw [show ((3 * k + 2 : ℕ) : ℝ) = ((3 * k + 1 : ℕ) : ℝ) + 1 by push_cast; ring,
          Real.Gamma_nat_eq_factorial]
      rw [harg, ← hGf]; exact hw
    have hbd := (div_le_iff₀ hden).mp hk
    linarith [show (1 + ε) * (Real.sqrt (2 * Real.pi) *
        (3 * ((2 * k + 2 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 2 : ℕ) : ℝ) / 2 - 1) *
        Real.exp (-(3 * ((2 * k + 2 : ℕ) : ℝ) / 2))) =
      (1 + ε) * Real.sqrt (2 * Real.pi) *
        (3 * ((2 * k + 2 : ℕ) : ℝ) / 2) ^ (3 * ((2 * k + 2 : ℕ) : ℝ) / 2 - 1) *
        Real.exp (-(3 * ((2 * k + 2 : ℕ) : ℝ) / 2)) by ring]
  obtain ⟨K1, hK1⟩ := eventually_atTop.mp heven
  obtain ⟨K2, hK2⟩ := eventually_atTop.mp hodd
  rw [eventually_atTop]
  refine ⟨2 * max K1 K2 + 2, fun j hj => ?_⟩
  rcases Nat.even_or_odd j with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hkj : j = 2 * (k - 1) + 2 := by omega
    rw [hkj]
    exact hK2 (k - 1) (by omega)
  · have hkj : j = 2 * k + 1 := by omega
    rw [hkj]
    exact hK1 k (by omega)

theorem f_term_lower {A : ℕ → ℝ}
    (hA_lo : ∀ n : ℕ, 4 ≤ n → (1 - 5 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi ≤ A (n + 1))
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ j : ℕ in atTop,
      (1 - ε) * (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) * (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) ≤
        2 * Real.sqrt Real.pi * A j *
          ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) /
          Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
  by_cases hε1 : 1 ≤ ε
  · filter_upwards [eventually_ge_atTop 6] with j hj
    have hA_nn : 0 ≤ A j := by
      have := hA_lo (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      have h1 : 0 ≤ 1 - 5 / ((j - 1 : ℕ) : ℝ) := by
        have : (5 : ℝ) ≤ ((j - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 5 ≤ j - 1)
        have : 5 / ((j - 1 : ℕ) : ℝ) ≤ 1 := (div_le_one (by positivity)).mpr this
        linarith
      exact le_trans (by positivity) this
    have hG_pos : 0 < Real.Gamma ((3 * (j : ℝ) - 1) / 2) :=
      Real.Gamma_pos_of_pos (by have : (6 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; linarith)
    have hRHS : 0 ≤ 2 * Real.sqrt Real.pi * A j *
        ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) / Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
      positivity
    have hLHS : (1 - ε) * (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) * (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) ≤ 0 := by
      have hfac : 0 ≤ (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) * (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) := by positivity
      have := mul_nonpos_of_nonpos_of_nonneg (show 1 - ε ≤ 0 by linarith) hfac
      linarith [show (1 - ε) * (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) * (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) =
        (1 - ε) * ((3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) * (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2)) by ring]
    exact hLHS.trans hRHS
  · push_neg at hε1
    have hG_ev := Gamma_three_halves_upper (ε := ε / 4) (by linarith)
    have h5_ev : ∀ᶠ j : ℕ in atTop, 5 / ((j - 1 : ℕ) : ℝ) ≤ ε / 4 := by
      have hlim : Tendsto (fun j : ℕ => 5 / ((j - 1 : ℕ) : ℝ)) atTop (nhds 0) := by
        have hsub : Tendsto (fun j : ℕ => j - 1) atTop atTop :=
          Filter.tendsto_atTop_atTop.mpr fun b => ⟨b + 1, fun n hn => by omega⟩
        have hnat : Tendsto (fun j : ℕ => ((j - 1 : ℕ) : ℝ)) atTop atTop :=
          tendsto_natCast_atTop_atTop.comp hsub
        have := (tendsto_inv_atTop_zero.comp hnat).const_mul (5 : ℝ)
        simpa [Function.comp_def, div_eq_mul_inv] using this
      exact hlim.eventually (ge_mem_nhds (by positivity))
    filter_upwards [eventually_ge_atTop 6, hG_ev, h5_ev] with j hj hG h5
    have hj_pos : (0 : ℝ) < (j : ℝ) := Nat.cast_pos.mpr (by omega)
    have hG_pos : 0 < Real.Gamma ((3 * (j : ℝ) - 1) / 2) :=
      Real.Gamma_pos_of_pos (by have : (6 : ℝ) ≤ (j : ℝ) := Nat.cast_le.mpr hj; linarith)
    have hA_bd : (1 - ε / 4) * (3 : ℝ) ^ j * ((j - 1).factorial : ℝ) / Real.pi ≤ A j := by
      have := hA_lo (j - 1) (by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact le_trans (by
        have h1 : 1 - ε / 4 ≤ 1 - 5 / ((j - 1 : ℕ) : ℝ) := by linarith
        gcongr) this
    have hfact_lo : Real.sqrt (2 * Real.pi / (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j ≤ ((j - 1).factorial : ℝ) := by
      have hst := le_factorial_stirling j
      have hfj : (j.factorial : ℝ) = (j : ℝ) * ((j - 1).factorial : ℝ) := by
        obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
        simp [Nat.factorial_succ]
      rw [hfj] at hst
      have hsq : Real.sqrt (2 * Real.pi * (j : ℝ)) = (j : ℝ) * Real.sqrt (2 * Real.pi / (j : ℝ)) := by
        rw [Real.sqrt_div (by positivity), mul_div_assoc',
          Real.sqrt_mul (by positivity : 0 ≤ 2 * Real.pi)]
        have hne : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
        field_simp
        rw [Real.sq_sqrt hj_pos.le]
      rw [hsq] at hst
      exact le_of_mul_le_mul_left (by linarith) hj_pos
    have hratio : (1 - ε / 4) / (1 + ε / 4) * (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) *
        (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) ≤
        2 * Real.sqrt Real.pi * A j *
          ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) /
          Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
      have h1e_nn : 0 ≤ 1 - ε / 4 := by linarith
      have hnum : 2 * Real.sqrt Real.pi * ((1 - ε / 4) * (3 : ℝ) ^ j *
            (Real.sqrt (2 * Real.pi / (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) / Real.pi) *
            ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) ≤
          2 * Real.sqrt Real.pi * A j * ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) := by
        have h1 : (1 - ε / 4) * (3 : ℝ) ^ j * (Real.sqrt (2 * Real.pi / (j : ℝ)) * ((j : ℝ) / Real.exp 1) ^ j) / Real.pi ≤ A j :=
          (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hfact_lo (by positivity)) Real.pi_pos.le).trans hA_bd
        gcongr
      have hAj_nn : 0 ≤ A j := le_trans (by positivity) hA_bd
      have hdiv := div_le_div₀ (by positivity) hnum hG_pos hG
      refine le_trans (le_of_eq ?_) hdiv
      have h3j : (3 : ℝ) ^ j * (3 : ℝ) ^ ((j : ℝ) / 2) = (3 : ℝ) ^ (3 * (j : ℝ) / 2) := by
        rw [← Real.rpow_natCast, ← Real.rpow_add (by norm_num : (0 : ℝ) < 3)]; congr 1; ring
      have h32 : (3 * (j : ℝ) / 2) ^ (3 * (j : ℝ) / 2 - 1) =
          (3 : ℝ) ^ (3 * (j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2) * (2 / 3) * (j : ℝ) ^ (3 * (j : ℝ) / 2 - 1) := by
        rw [show 3 * (j : ℝ) / 2 = (3 / 2 : ℝ) * (j : ℝ) by ring,
          Real.mul_rpow (by norm_num) hj_pos.le,
          Real.rpow_sub (by norm_num : (0 : ℝ) < 3 / 2), Real.rpow_one,
          Real.div_rpow (by norm_num) (by norm_num)]
        field_simp
      have hsq_split : Real.sqrt (2 * Real.pi / (j : ℝ)) = Real.sqrt (2 * Real.pi) / Real.sqrt (j : ℝ) :=
        Real.sqrt_div (by positivity) _
      have he_pow : ((j : ℝ) / Real.exp 1) ^ j = (j : ℝ) ^ (j : ℝ) * Real.exp (-(j : ℝ)) := by
        rw [div_pow, ← Real.rpow_natCast, ← Real.exp_nat_mul, mul_one, div_eq_mul_inv, ← Real.exp_neg]
      have he_ratio : Real.exp (-(j : ℝ)) / Real.exp (-(3 * (j : ℝ) / 2)) = Real.exp ((j : ℝ) / 2) := by
        rw [← Real.exp_sub]; congr 1; ring
      have hej_rpow : (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) =
          Real.exp ((j : ℝ) / 2) / (j : ℝ) ^ ((j : ℝ) / 2) := by
        rw [Real.div_rpow (Real.exp_pos 1).le hj_pos.le, ← Real.exp_mul, one_mul]
      have hj_pow_id : (j : ℝ) ^ (j : ℝ) / (Real.sqrt (j : ℝ) * (j : ℝ) ^ (3 * (j : ℝ) / 2 - 1)) =
          Real.sqrt (j : ℝ) / (j : ℝ) ^ ((j : ℝ) / 2) := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_add hj_pos, ← Real.rpow_sub hj_pos, ← Real.rpow_sub hj_pos]
        congr 1; ring
      have hpi_sq : Real.sqrt Real.pi * Real.sqrt Real.pi = Real.pi := Real.mul_self_sqrt Real.pi_pos.le
      rw [hsq_split, he_pow, h32, hej_rpow]
      have hne_pi : Real.pi ≠ 0 := Real.pi_pos.ne'
      have hne_spi : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
      have hne_s2pi : Real.sqrt (2 * Real.pi) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
      have hne_sj : Real.sqrt (j : ℝ) ≠ 0 := (Real.sqrt_pos.mpr hj_pos).ne'
      have hne_3 : (3 : ℝ) ^ (3 * (j : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hne_2 : (2 : ℝ) ^ (3 * (j : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos (by norm_num) _).ne'
      have hne_j1 : (j : ℝ) ^ (3 * (j : ℝ) / 2 - 1) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      have hne_j2 : (j : ℝ) ^ ((j : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hj_pos _).ne'
      have hne_e : Real.exp (-(3 * (j : ℝ) / 2)) ≠ 0 := (Real.exp_pos _).ne'
      have hne_1e : 1 + ε / 4 ≠ 0 := by linarith
      calc (1 - ε / 4) / (1 + ε / 4) * (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) *
            (Real.exp ((j : ℝ) / 2) / (j : ℝ) ^ ((j : ℝ) / 2))
          = (1 - ε / 4) / (1 + ε / 4) * (3 / Real.sqrt Real.pi) *
              (Real.sqrt (j : ℝ) / (j : ℝ) ^ ((j : ℝ) / 2)) * Real.exp ((j : ℝ) / 2) := by ring
        _ = (1 - ε / 4) / (1 + ε / 4) * (3 / Real.sqrt Real.pi) *
              ((j : ℝ) ^ (j : ℝ) / (Real.sqrt (j : ℝ) * (j : ℝ) ^ (3 * (j : ℝ) / 2 - 1))) *
              (Real.exp (-(j : ℝ)) / Real.exp (-(3 * (j : ℝ) / 2))) := by
              rw [← hj_pow_id, ← he_ratio]
        _ = 2 * Real.sqrt Real.pi * ((1 - ε / 4) * (3 : ℝ) ^ j *
              (Real.sqrt (2 * Real.pi) / Real.sqrt (j : ℝ) * ((j : ℝ) ^ (j : ℝ) * Real.exp (-(j : ℝ)))) / Real.pi) *
              ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) /
              ((1 + ε / 4) * Real.sqrt (2 * Real.pi) *
                ((3 : ℝ) ^ (3 * (j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2) * (2 / 3) * (j : ℝ) ^ (3 * (j : ℝ) / 2 - 1)) *
                Real.exp (-(3 * (j : ℝ) / 2))) := by
              have h3eq : (3 : ℝ) ^ j * (3 : ℝ) ^ ((j : ℝ) / 2) = (3 : ℝ) ^ (3 * (j : ℝ) / 2) := h3j
              field_simp
              rw [Real.sq_sqrt Real.pi_pos.le, mul_assoc ((4 - ε) * Real.pi), ← h3eq]
    have heps_le : 1 - ε ≤ (1 - ε / 4) / (1 + ε / 4) := by
      rw [le_div_iff₀ (by linarith)]; nlinarith
    refine le_trans ?_ hratio
    gcongr

lemma log_one_add_le {x : ℝ} (hx : |x| ≤ 1 / 2) :
    Real.log (1 + x) ≤ x - x ^ 2 / 2 + |x| ^ 3 := by
  have hx_lo : -(1 / 2 : ℝ) ≤ x := (abs_le.mp hx).1
  have hx_hi : x ≤ 1 / 2 := (abs_le.mp hx).2
  by_cases hx0 : 0 ≤ x
  · rw [abs_of_nonneg hx0]
    let g : ℝ → ℝ := fun t => t - t ^ 2 / 2 + t ^ 3 - Real.log (1 + t)
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (t ^ 2 * (2 + 3 * t) / (1 + t)) t := fun t ht => by
      have h1 : HasDerivAt (fun u : ℝ => u - u ^ 2 / 2 + u ^ 3) (1 - t + 3 * t ^ 2) t := by
        have ha : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        have hb : HasDerivAt (fun u : ℝ => u ^ 3) (3 * t ^ 2) t :=
          (hasDerivAt_pow 3 t).congr_deriv (by ring)
        exact ((hasDerivAt_id t).fun_sub ha).fun_add hb
      have h2 : HasDerivAt (fun u : ℝ => Real.log (1 + u)) ((1 + t)⁻¹) t := by
        have hs : HasDerivAt (fun u : ℝ => 1 + u) 1 t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_add (hasDerivAt_id t)
        simpa [one_div] using hs.log (by linarith [ht.1] : 1 + t ≠ 0)
      exact (h1.fun_sub h2).congr_deriv (by field_simp [show 1 + t ≠ 0 by linarith [ht.1]]; ring)
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact div_nonneg (mul_nonneg (sq_nonneg t) (by linarith [ht.1])) (by linarith [ht.1])
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hx0, hx_hi⟩ hx0
    simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0), zero_div,
      sub_zero, add_zero, Real.log_one] at this
    linarith
  · push_neg at hx0
    rw [abs_of_neg hx0]
    set y := -x
    have hy0 : 0 ≤ y := by linarith
    have hy1 : y ≤ 1 / 2 := by linarith
    let g : ℝ → ℝ := fun t => -t - t ^ 2 / 2 - Real.log (1 - t)
    have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (t ^ 2 / (1 - t)) t := fun t ht => by
      have h1 : HasDerivAt (fun u : ℝ => -u - u ^ 2 / 2) (-1 - t) t := by
        have ha : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t :=
          ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
        exact ((hasDerivAt_id t).fun_neg).fun_sub ha
      have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t := by
        have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
          simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
        exact ((Real.hasDerivAt_log (by linarith [ht.2] : 1 - t ≠ 0)).comp t hs).congr_deriv (by ring)
      exact (h1.fun_sub h2).congr_deriv (by field_simp [show 1 - t ≠ 0 by linarith [ht.2]]; ring)
    have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
      · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
      · intro t ht; rw [interior_Icc] at ht
        exact (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
      · intro t ht; rw [interior_Icc] at ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
        exact div_nonneg (sq_nonneg t) (by linarith [ht.2])
    have := hmono ⟨le_rfl, by norm_num⟩ ⟨hy0, hy1⟩ hy0
    simp only [g, neg_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, sub_zero, Real.log_one] at this
    have hy3 : 0 ≤ y ^ 3 := pow_nonneg hy0 3
    have h1 : 1 + x = 1 - y := by dsimp only [y]; ring
    rw [h1]
    linarith [show x - x ^ 2 / 2 + y ^ 3 = -y - y ^ 2 / 2 + y ^ 3 by dsimp only [y]; ring]

lemma riemann_antitone_lower {g : ℝ → ℝ} {h : ℝ} {N : ℕ}
    (hh : 0 < h) (hcont : Continuous g) (hnn : ∀ x, 0 ≤ x → 0 ≤ g x)
    (hanti : AntitoneOn g (Set.Ici 0)) :
    (∫ x in (0 : ℝ)..((N : ℝ) * h), g x) - h * g 0 ≤
      h * ∑ k ∈ Icc 1 N, g ((k : ℝ) * h) := by
  have hsplit : (∫ x in (0 : ℝ)..((N : ℝ) * h), g x) =
      ∑ k ∈ range N, ∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g x := by
    induction N with
    | zero => simp
    | succ M ih =>
      rw [Finset.sum_range_succ, ← ih]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  rw [hsplit]
  have hcell : ∀ k ∈ range N,
      (∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g x) ≤ h * g ((k : ℝ) * h) := by
    intro k _
    have hle : (k : ℝ) * h ≤ ((k + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : k ≤ k + 1)) hh.le
    have hbd := intervalIntegral.integral_mono_on (μ := volume) hle (hcont.intervalIntegrable _ _)
      intervalIntegrable_const fun x hx =>
        hanti (Set.mem_Ici.mpr (by positivity)) (Set.mem_Ici.mpr (le_trans (by positivity) hx.1)) hx.1
    rw [intervalIntegral.integral_const, smul_eq_mul] at hbd
    rwa [show ((k + 1 : ℕ) : ℝ) * h - (k : ℝ) * h = h by push_cast; ring] at hbd
  have h1 : ∑ k ∈ range N, (∫ x in ((k : ℝ) * h)..(((k + 1 : ℕ) : ℝ) * h), g x) ≤
      h * ∑ k ∈ range N, g ((k : ℝ) * h) := by
    rw [Finset.mul_sum]; exact Finset.sum_le_sum hcell
  cases N with
  | zero => simp; linarith [mul_nonneg hh.le (hnn 0 le_rfl)]
  | succ M =>
    conv at h1 => rhs; rw [Finset.sum_range_succ']
    simp only [Nat.cast_zero, zero_mul] at h1
    have hsub : ∑ k ∈ range M, g (((k + 1 : ℕ) : ℝ) * h) ≤ ∑ k ∈ Icc 1 (M + 1), g ((k : ℝ) * h) := by
      have hre : ∑ k ∈ range M, g (((k + 1 : ℕ) : ℝ) * h) = ∑ j ∈ Icc 1 M, g ((j : ℝ) * h) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_range, mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro j hj; simp only [mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_range.mpr (by omega), by omega⟩
        · intro k _; rfl
      rw [hre]
      exact Finset.sum_le_sum_of_subset_of_nonneg
        (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
        (fun j _ _ => hnn _ (by positivity))
    have := mul_le_mul_of_nonneg_left hsub hh.le
    linarith [show h * ((∑ k ∈ range M, g (((k + 1 : ℕ) : ℝ) * h)) + g 0) =
      h * (∑ k ∈ range M, g (((k + 1 : ℕ) : ℝ) * h)) + h * g 0 by ring]

set_option maxHeartbeats 800000 in

theorem f_partial_sum_lower {A : ℕ → ℝ} (hAnn : ∀ j, 0 ≤ A j)
    (hA_lo : ∀ n : ℕ, 4 ≤ n → (1 - 5 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi ≤ A (n + 1))
    {η : ℝ} (hη0 : 0 < η) (hη1 : η < 1) :
    ∃ (L0 B : ℝ), 100 ≤ L0 ∧ 2 ≤ B ∧ ∀ L : ℝ, L0 ≤ L → ∀ J : ℕ, Nat.ceil (L + B * Real.sqrt L) + 2 ≤ J →
      (1 - η / 4) * (6 * L * Real.exp (L / 2)) ≤
        ∑ j ∈ Icc 1 J,
          2 * Real.sqrt Real.pi * A j *
            (Real.sqrt (3 * L) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
            Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
  let g : ℝ → ℝ := fun u => Real.exp (-u ^ 2 / 4)
  have hg_int : ∫ u in Set.Ioi (0 : ℝ), g u = Real.sqrt Real.pi := by
    have h := integral_exp_neg_mul_rpow (p := 2) (b := 1 / 4) (by norm_num) (by norm_num)
    have heq : (∫ u in Set.Ioi (0 : ℝ), g u) = ∫ u in Set.Ioi (0 : ℝ), Real.exp (-(1 / 4 : ℝ) * u ^ (2 : ℝ)) := by
      refine setIntegral_congr_fun measurableSet_Ioi fun u _ => ?_
      dsimp only [g]; rw [Real.rpow_two]; congr 1; ring
    rw [heq, h]
    have h1 : (1 / 4 : ℝ) ^ (-(1 : ℝ) / 2) = 2 := by
      rw [one_div, Real.inv_rpow (by norm_num : (0 : ℝ) ≤ 4),
        ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 4), neg_div, neg_neg,
        ← Real.sqrt_eq_rpow, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have h2 : Real.Gamma (1 / 2 + 1) = (1 / 2 : ℝ) * Real.sqrt Real.pi := by
      rw [Real.Gamma_add_one (by norm_num), Real.Gamma_one_half_eq]
    rw [h1, h2]; ring
  have hg_integrable : IntegrableOn g (Set.Ioi 0) := by
    by_contra h
    have h0 := MeasureTheory.integral_undef h
    rw [hg_int] at h0
    exact (Real.sqrt_pos.mpr Real.pi_pos).ne' h0
  have htend_g : Tendsto (fun B : ℝ => ∫ u in (0 : ℝ)..B, g u) atTop (nhds (Real.sqrt Real.pi)) := by
    rw [← hg_int]; exact intervalIntegral_tendsto_integral_Ioi 0 hg_integrable tendsto_id
  obtain ⟨B0, hB0⟩ := eventually_atTop.mp (htend_g.eventually (lt_mem_nhds (show (1 - η / 20) * Real.sqrt Real.pi < Real.sqrt Real.pi by
    have := Real.sqrt_pos.mpr Real.pi_pos; nlinarith)))
  set B : ℝ := max (B0 + 2) 4
  have hB_ge : 2 ≤ B := le_trans (by norm_num) (le_max_right _ _)
  have hB_int : (1 - η / 20) * Real.sqrt Real.pi < ∫ u in (0 : ℝ)..(B - 1), g u :=
    hB0 (B - 1) (by linarith [le_max_left (B0 + 2) 4])
  obtain ⟨J_star, hJ_star⟩ := eventually_atTop.mp (f_term_lower hA_lo (ε := η / 20) (by linarith))
  set S_req : ℝ := max (4 * B) (max (20 * (B ^ 3 + B ^ 4) / η) (max (60 / (η * Real.sqrt Real.pi)) (20 * B / η)))
  set L0 : ℝ := max 100 (max (4 * (J_star : ℝ) + 16) (S_req ^ 2 + 16))
  refine ⟨L0, B, le_max_left _ _, hB_ge, fun L hL J hJ => ?_⟩
  have hL_pos : 0 < L := by linarith [le_max_left (100 : ℝ) (max (4 * (J_star : ℝ) + 16) (S_req ^ 2 + 16))]
  have hsL_pos : 0 < Real.sqrt L := Real.sqrt_pos.mpr hL_pos
  have hsL_ge : S_req ≤ Real.sqrt L := by
    have h1 : S_req ^ 2 ≤ L := by
      have hm1 : max (4 * (J_star : ℝ) + 16) (S_req ^ 2 + 16) ≤ L0 := le_max_right _ _
      have hm2 : S_req ^ 2 + 16 ≤ max (4 * (J_star : ℝ) + 16) (S_req ^ 2 + 16) := le_max_right _ _
      linarith
    have hS_nn : 0 ≤ S_req := le_trans (by positivity) (le_max_left _ _)
    rw [← Real.sqrt_sq hS_nn]
    exact Real.sqrt_le_sqrt h1
  have hB_sL : B / Real.sqrt L ≤ 1 / 4 := by
    rw [div_le_iff₀ hsL_pos]
    linarith [le_trans (le_max_left _ _) hsL_ge]
  set N := Nat.floor ((B - 1) * Real.sqrt L)
  set j0 := Nat.ceil L
  have hN_ge : (B - 1) * Real.sqrt L - 1 < (N : ℝ) := Nat.sub_one_lt_floor _
  have hN_le : (N : ℝ) ≤ (B - 1) * Real.sqrt L := Nat.floor_le (by
    have : (1 : ℝ) ≤ B := by linarith
    positivity)
  have hj0_ge : L ≤ (j0 : ℝ) := Nat.le_ceil L
  have hj0_lt : (j0 : ℝ) < L + 1 := Nat.ceil_lt_add_one hL_pos.le
  have hN_lt_j0 : N + J_star + 2 ≤ j0 := by
    have h1 : (N : ℝ) + (J_star : ℝ) + 2 ≤ L := by
      have hBL : B * Real.sqrt L ≤ L / 4 := by
        have := mul_le_mul_of_nonneg_right hB_sL hsL_pos.le
        rw [div_mul_cancel₀ _ hsL_pos.ne'] at this
        nlinarith [Real.sq_sqrt hL_pos.le]
      have hJL : 4 * (J_star : ℝ) + 16 ≤ L :=
        le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hL)
      linarith [hN_le]
    have h2 : ((N + J_star + 2 : ℕ) : ℝ) ≤ (j0 : ℝ) := by push_cast; linarith
    exact_mod_cast h2
  have hj0N_le_J : j0 + N ≤ J := by
    have h1 : ((j0 + N : ℕ) : ℝ) ≤ L + B * Real.sqrt L + 1 := by
      push_cast; linarith [hj0_lt, hN_le]
    have h2 : (j0 + N : ℕ) ≤ Nat.ceil (L + B * Real.sqrt L) + 1 := by
      have hc := Nat.le_ceil (L + B * Real.sqrt L)
      have : ((j0 + N : ℕ) : ℝ) ≤ ((Nat.ceil (L + B * Real.sqrt L) + 1 : ℕ) : ℝ) := by
        push_cast; linarith
      exact_mod_cast this
    omega
  have hterm_win : ∀ j : ℕ, J_star ≤ j → |(j : ℝ) - L| ≤ B * Real.sqrt L →
      (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2) *
        g (((j : ℝ) - L) / Real.sqrt L) ≤
      2 * Real.sqrt Real.pi * A j *
        (Real.sqrt (3 * L) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2) := by
    intro j hj_ge hj_win
    have hfj := hJ_star j hj_ge
    have hj_pos : (0 : ℝ) < (j : ℝ) := by
      have : L - B * Real.sqrt L ≤ (j : ℝ) := by linarith [(abs_le.mp hj_win).1]
      have hBL : B * Real.sqrt L ≤ L / 4 := by
        have := mul_le_mul_of_nonneg_right hB_sL hsL_pos.le
        rw [div_mul_cancel₀ _ hsL_pos.ne'] at this
        nlinarith [Real.sq_sqrt hL_pos.le]
      linarith
    have hpow_L : (Real.sqrt (3 * L) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j =
        ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) * L ^ ((j : ℝ) / 2) := by
      rw [div_pow, Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_natCast,
        ← Real.rpow_mul (by positivity), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
        Real.mul_rpow (by norm_num) hL_pos.le]
      have h1 : (1 / 2 : ℝ) * (j : ℝ) = (j : ℝ) / 2 := by ring
      have h2 : (3 / 2 : ℝ) * (j : ℝ) = 3 * (j : ℝ) / 2 := by ring
      rw [h1, h2]; ring
    rw [hpow_L, show 2 * Real.sqrt Real.pi * A j *
        (((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) * L ^ ((j : ℝ) / 2)) /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2) =
      (2 * Real.sqrt Real.pi * A j * ((3 : ℝ) ^ ((j : ℝ) / 2) / (2 : ℝ) ^ (3 * (j : ℝ) / 2)) /
        Real.Gamma ((3 * (j : ℝ) - 1) / 2)) * L ^ ((j : ℝ) / 2) by ring]
    refine le_trans ?_ (mul_le_mul_of_nonneg_right hfj (Real.rpow_nonneg hL_pos.le _))
    set u := ((j : ℝ) - L) / Real.sqrt L
    have hu_abs : |u| ≤ B := by
      dsimp only [u]; rw [abs_div, abs_of_pos hsL_pos, div_le_iff₀ hsL_pos]; exact hj_win
    have hx_abs : |u / Real.sqrt L| ≤ 1 / 2 := by
      rw [abs_div, abs_of_pos hsL_pos]
      exact (div_le_div_of_nonneg_right hu_abs hsL_pos.le).trans (by linarith)
    have hj_eq_u : (j : ℝ) = L * (1 + u / Real.sqrt L) := by
      dsimp only [u]; field_simp [hsL_pos.ne']
      rw [Real.sq_sqrt hL_pos.le]; ring
    have hlog_bd := log_one_add_le hx_abs
    have hexp_ge : L / 2 - u ^ 2 / 4 - η / 20 ≤ ((j : ℝ) / 2) * (1 - Real.log (1 + u / Real.sqrt L)) := by
      have h1 : 1 - (u / Real.sqrt L - (u / Real.sqrt L) ^ 2 / 2 + |u / Real.sqrt L| ^ 3) ≤
          1 - Real.log (1 + u / Real.sqrt L) := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ (j : ℝ) / 2)
      refine le_trans ?_ h2
      have hsq_L : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL_pos.le
      have hj_lin : (j : ℝ) = L + u * Real.sqrt L := by
        dsimp only [u]; field_simp [hsL_pos.ne']; ring
      have hident : ((j : ℝ) / 2) * (1 - (u / Real.sqrt L - (u / Real.sqrt L) ^ 2 / 2 + |u / Real.sqrt L| ^ 3)) =
          L / 2 - u ^ 2 / 4 + u ^ 3 / (4 * Real.sqrt L) -
            (L + u * Real.sqrt L) / 2 * (|u| ^ 3 / (L * Real.sqrt L)) := by
        have hcb_L : (Real.sqrt L) ^ 3 = L * Real.sqrt L := by
          rw [show (3 : ℕ) = 2 + 1 by rfl, pow_add, pow_one, hsq_L]
        have halg : ∀ a b c d : ℝ, b ≠ 0 → c ≠ 0 → b ^ 2 = c → b ^ 3 = c * b →
            (c + a * b) / 2 * (1 - (a / b - (a / b) ^ 2 / 2 + (d / b) ^ 3)) =
              c / 2 - a ^ 2 / 4 + a ^ 3 / (4 * b) - (c + a * b) / 2 * (d ^ 3 / (c * b)) := by
          intro a b c d hb hc h2 h3
          rw [div_pow, div_pow, h2, h3]
          field_simp [hb, hc]
          rw [← h2]; ring
        rw [hj_lin, abs_div, abs_of_pos hsL_pos]
        exact halg u (Real.sqrt L) L |u| hsL_pos.ne' hL_pos.ne' hsq_L hcb_L
      rw [hident]
      have hrem1 : |u ^ 3 / (4 * Real.sqrt L)| ≤ B ^ 3 / (4 * Real.sqrt L) := by
        rw [abs_div, abs_pow, abs_of_pos (by positivity : 0 < 4 * Real.sqrt L)]
        gcongr
      have hrem2 : (L + u * Real.sqrt L) / 2 * (|u| ^ 3 / (L * Real.sqrt L)) ≤
          (B ^ 3 + B ^ 4) / (2 * Real.sqrt L) := by
        have hLu : L + u * Real.sqrt L ≤ L + B * Real.sqrt L := by
          have := (abs_le.mp hu_abs).2; nlinarith only [this, hsL_pos]
        have hLu2 : (L + B * Real.sqrt L) / L = 1 + B / Real.sqrt L := by
          have halg : ∀ a b c : ℝ, b ≠ 0 → c ≠ 0 → b ^ 2 = c → (c + a * b) / c = 1 + a / b := by
            intro a b c hb hc h2; rw [← h2]; field_simp [hb]
          exact halg B (Real.sqrt L) L hsL_pos.ne' hL_pos.ne' hsq_L
        have hBL1 : (L + u * Real.sqrt L) / L ≤ 1 + B := by
          have h3 : (L + u * Real.sqrt L) / L ≤ (L + B * Real.sqrt L) / L :=
            div_le_div_of_nonneg_right hLu hL_pos.le
          rw [hLu2] at h3
          have : B / Real.sqrt L ≤ B := by
            have : 1 ≤ Real.sqrt L := by linarith [le_trans (le_max_left _ _) hsL_ge]
            exact div_le_self (by linarith) this
          linarith only [h3, this]
        calc (L + u * Real.sqrt L) / 2 * (|u| ^ 3 / (L * Real.sqrt L))
            = ((L + u * Real.sqrt L) / L) * (|u| ^ 3 / (2 * Real.sqrt L)) := by ring
          _ ≤ (1 + B) * (B ^ 3 / (2 * Real.sqrt L)) :=
              mul_le_mul hBL1 (div_le_div_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) hu_abs 3) (by positivity))
                (by positivity) (by positivity)
          _ = (B ^ 3 + B ^ 4) / (2 * Real.sqrt L) := by ring
      have hB_err : (B ^ 3 + B ^ 4) / Real.sqrt L ≤ η / 20 := by
        have hS2 : 20 * (B ^ 3 + B ^ 4) / η ≤ Real.sqrt L :=
          le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hsL_ge
        rw [div_le_iff₀ hsL_pos]
        rw [div_le_iff₀ hη0] at hS2
        linarith only [hS2]
      have hB3_nn : 0 ≤ B ^ 3 / (4 * Real.sqrt L) := by positivity
      have hB4_nn : 0 ≤ B ^ 4 / (4 * Real.sqrt L) := by positivity
      have hrem1_lo := (abs_le.mp hrem1).1
      have hsum_err : B ^ 3 / (4 * Real.sqrt L) + (B ^ 3 + B ^ 4) / (2 * Real.sqrt L) ≤
          (B ^ 3 + B ^ 4) / Real.sqrt L := by
        have h1 : B ^ 3 / (4 * Real.sqrt L) + (B ^ 3 + B ^ 4) / (2 * Real.sqrt L) =
            (B ^ 3 + B ^ 4) / Real.sqrt L - (B ^ 3 / (4 * Real.sqrt L) + 2 * (B ^ 4 / (4 * Real.sqrt L))) := by ring
        linarith only [h1, hB3_nn, hB4_nn]
      linarith only [hrem1_lo, hrem2, hsum_err, hB_err]
    have hrpow_eq : (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) * L ^ ((j : ℝ) / 2) =
        Real.exp (((j : ℝ) / 2) * (1 - Real.log (1 + u / Real.sqrt L))) := by
      have h1 : (Real.exp 1 / (j : ℝ)) ^ ((j : ℝ) / 2) * L ^ ((j : ℝ) / 2) =
          (Real.exp 1 / (1 + u / Real.sqrt L)) ^ ((j : ℝ) / 2) := by
        rw [← Real.mul_rpow (by positivity) hL_pos.le]
        congr 1; rw [hj_eq_u]; field_simp [hL_pos.ne', (show 1 + u / Real.sqrt L ≠ 0 by
          have := (abs_le.mp hx_abs).1; linarith only [this])]
      have hpos_1u : 0 < 1 + u / Real.sqrt L := by have := (abs_le.mp hx_abs).1; linarith only [this]
      rw [h1, Real.rpow_def_of_pos (div_pos (Real.exp_pos 1) hpos_1u),
        Real.log_div (Real.exp_pos 1).ne' hpos_1u.ne', Real.log_exp]
      congr 1; ring
    have hsqrt_j : (1 - η / 20) * Real.sqrt L ≤ Real.sqrt (j : ℝ) := by
      have h1 : 1 - B / Real.sqrt L ≤ (j : ℝ) / L := by
        rw [hj_eq_u, mul_div_cancel_left₀ _ hL_pos.ne']
        have hneg : -(B / Real.sqrt L) ≤ u / Real.sqrt L := by
          rw [← neg_div]; exact div_le_div_of_nonneg_right (abs_le.mp hu_abs).1 hsL_pos.le
        linarith only [hneg]
      have h2 : (1 - η / 20) ^ 2 ≤ 1 - B / Real.sqrt L := by
        have hS4 : 20 * B / η ≤ Real.sqrt L :=
          le_trans (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) (le_max_right _ _))) hsL_ge
        have hB_eta : B / Real.sqrt L ≤ η / 20 := by
          rw [div_le_iff₀ hsL_pos]; rw [div_le_iff₀ hη0] at hS4; linarith only [hS4]
        have hsq_nn : 0 ≤ (η / 20) ^ 2 := sq_nonneg _
        have hlin : (1 - η / 20) ^ 2 = 1 - η / 10 + (η / 20) ^ 2 := by ring
        have hη_sq : (η / 20) ^ 2 ≤ η / 20 := by
          have h1 : η / 20 ≤ 1 := by linarith only [hη1]
          have h0 : 0 ≤ η / 20 := by linarith only [hη0]
          rw [sq]; exact mul_le_of_le_one_right h0 h1
        linarith only [hlin, hη_sq, hB_eta]
      have hsq : ((1 - η / 20) * Real.sqrt L) ^ 2 ≤ (j : ℝ) := by
        rw [mul_pow, Real.sq_sqrt hL_pos.le]
        have := (le_div_iff₀ hL_pos).mp (h2.trans h1)
        linarith only [this]
      rw [← Real.sqrt_sq (mul_nonneg (by linarith only [hη1]) hsL_pos.le)]
      exact Real.sqrt_le_sqrt hsq
    have hexp_eta : 1 - η / 20 ≤ Real.exp (-(η / 20)) := by
      linarith only [Real.add_one_le_exp (-(η / 20))]
    have hexp_fac : (1 - η / 20) * Real.exp (L / 2) * g u ≤
        Real.exp (((j : ℝ) / 2) * (1 - Real.log (1 + u / Real.sqrt L))) := by
      dsimp only [g]
      have h1 : Real.exp (L / 2 - u ^ 2 / 4 - η / 20) = Real.exp (-(η / 20)) * Real.exp (L / 2) * Real.exp (-u ^ 2 / 4) := by
        rw [← Real.exp_add, ← Real.exp_add]; congr 1; ring
      have h2 : (1 - η / 20) * Real.exp (L / 2) * Real.exp (-u ^ 2 / 4) ≤ Real.exp (L / 2 - u ^ 2 / 4 - η / 20) := by
        rw [h1]; gcongr
      exact h2.trans (Real.exp_le_exp.mpr hexp_ge)
    rw [mul_assoc _ _ (L ^ ((j : ℝ) / 2)), hrpow_eq]
    have h3pi : 0 ≤ 3 / Real.sqrt Real.pi := by positivity
    have h1e_nn : 0 ≤ 1 - η / 20 := by linarith only [hη1]
    have hmul_all := mul_le_mul hsqrt_j hexp_fac
      (mul_nonneg (mul_nonneg h1e_nn (Real.exp_pos (L / 2)).le) (Real.exp_pos (-u ^ 2 / 4)).le) (Real.sqrt_nonneg _)
    have hmul2 := mul_le_mul_of_nonneg_left hmul_all (mul_nonneg h1e_nn h3pi)
    linarith only [hmul2,
      show (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2) * g u =
        (1 - η / 20) * (3 / Real.sqrt Real.pi) * ((1 - η / 20) * Real.sqrt L * ((1 - η / 20) * Real.exp (L / 2) * g u)) by ring,
      show (1 - η / 20) * (3 / Real.sqrt Real.pi) * Real.sqrt (j : ℝ) *
          Real.exp (((j : ℝ) / 2) * (1 - Real.log (1 + u / Real.sqrt L))) =
        (1 - η / 20) * (3 / Real.sqrt Real.pi) *
          (Real.sqrt (j : ℝ) * Real.exp (((j : ℝ) / 2) * (1 - Real.log (1 + u / Real.sqrt L)))) by ring]
  let term : ℕ → ℝ := fun j =>
    2 * Real.sqrt Real.pi * A j * (Real.sqrt (3 * L) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
      Real.Gamma ((3 * (j : ℝ) - 1) / 2)
  have hterm_nn : ∀ j ∈ Icc 1 J, 0 ≤ term j := fun j hj => by
    have hj1 : 1 ≤ j := (Finset.mem_Icc.mp hj).1
    have hG_pos : 0 < Real.Gamma ((3 * (j : ℝ) - 1) / 2) :=
      Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj1; linarith)
    dsimp only [term]
    exact div_nonneg (mul_nonneg (mul_nonneg (by positivity) (hAnn j))
      (pow_nonneg (by positivity) j)) hG_pos.le
  let S_L := Icc (j0 - N) (j0 - 1)
  let S_R := Icc (j0 + 1) (j0 + N)
  have hdisj : Disjoint S_L S_R := by
    rw [Finset.disjoint_left]; intro j h1 h2
    simp only [S_L, S_R, mem_Icc] at h1 h2; omega
  have hsub : S_L ∪ S_R ⊆ Icc 1 J := by
    intro j hj
    simp only [S_L, S_R, mem_union, mem_Icc] at hj ⊢; omega
  have hsum_ge : (∑ j ∈ S_L, term j) + (∑ j ∈ S_R, term j) ≤ ∑ j ∈ Icc 1 J, term j := by
    rw [← Finset.sum_union hdisj]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun j hj _ => hterm_nn j hj)
  have hg_even : ∀ x : ℝ, g (-x) = g x := fun x => by dsimp only [g]; congr 1; ring
  have hg_anti : AntitoneOn g (Set.Ici 0) := fun x hx y hy hxy => by
    dsimp only [g]; apply Real.exp_le_exp.mpr; nlinarith [Set.mem_Ici.mp hx]
  have hR_sum : (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2) *
      ∑ k ∈ Icc 1 N, g (((k + 1 : ℕ) : ℝ) / Real.sqrt L) ≤ ∑ j ∈ S_R, term j := by
    rw [Finset.mul_sum]
    have hre : ∑ j ∈ S_R, term j = ∑ k ∈ Icc 1 N, term (j0 + k) := by
      refine Finset.sum_bij (fun j _ => j - j0) ?_ ?_ ?_ ?_
      · intro j hj; simp only [S_R, mem_Icc] at hj ⊢; omega
      · intro j1 h1 j2 h2 h; simp only [S_R, mem_Icc] at h1 h2; omega
      · intro k hk; simp only [S_R, mem_Icc] at hk ⊢
        exact ⟨j0 + k, ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [S_R, mem_Icc] at hj; rw [show j0 + (j - j0) = j by omega]
    rw [hre]
    apply Finset.sum_le_sum; intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hwin : |((j0 + k : ℕ) : ℝ) - L| ≤ B * Real.sqrt L := by
      rw [abs_le]; push_cast
      have h1 : (k : ℝ) ≤ (B - 1) * Real.sqrt L := le_trans (by exact_mod_cast hk'.2) hN_le
      have h2 : 1 ≤ Real.sqrt L := by linarith [le_trans (le_max_left _ _) hsL_ge]
      constructor <;> linarith
    refine le_trans ?_ (hterm_win (j0 + k) (by omega) hwin)
    have h1η : 0 ≤ 1 - η / 20 := by linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply hg_anti
    · exact Set.mem_Ici.mpr (div_nonneg (by push_cast; linarith) hsL_pos.le)
    · exact Set.mem_Ici.mpr (by positivity)
    · apply div_le_div_of_nonneg_right _ hsL_pos.le; push_cast; linarith
  have hL_sum : (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2) *
      ∑ k ∈ Icc 1 N, g (((k : ℕ) : ℝ) / Real.sqrt L) ≤ ∑ j ∈ S_L, term j := by
    rw [Finset.mul_sum]
    have hre : ∑ j ∈ S_L, term j = ∑ k ∈ Icc 1 N, term (j0 - k) := by
      refine Finset.sum_bij (fun j _ => j0 - j) ?_ ?_ ?_ ?_
      · intro j hj; simp only [S_L, mem_Icc] at hj ⊢; omega
      · intro j1 h1 j2 h2 h; simp only [S_L, mem_Icc] at h1 h2; omega
      · intro k hk; simp only [S_L, mem_Icc] at hk ⊢
        exact ⟨j0 - k, ⟨by omega, by omega⟩, by omega⟩
      · intro j hj; simp only [S_L, mem_Icc] at hj; rw [show j0 - (j0 - j) = j by omega]
    rw [hre]
    apply Finset.sum_le_sum; intro k hk
    have hk' := Finset.mem_Icc.mp hk
    have hwin : |((j0 - k : ℕ) : ℝ) - L| ≤ B * Real.sqrt L := by
      rw [abs_le, Nat.cast_sub (by omega : k ≤ j0)]
      have h1 : (k : ℝ) ≤ (B - 1) * Real.sqrt L := le_trans (by exact_mod_cast hk'.2) hN_le
      have h2 : 1 ≤ Real.sqrt L := by linarith [le_trans (le_max_left _ _) hsL_ge]
      constructor <;> linarith
    refine le_trans ?_ (hterm_win (j0 - k) (by omega) hwin)
    have h1η : 0 ≤ 1 - η / 20 := by linarith
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    have hneg : -((((j0 - k : ℕ) : ℝ) - L) / Real.sqrt L) = (L - ((j0 - k : ℕ) : ℝ)) / Real.sqrt L := by ring
    rw [← hg_even ((((j0 - k : ℕ) : ℝ) - L) / Real.sqrt L), hneg]
    apply hg_anti
    · exact Set.mem_Ici.mpr (div_nonneg (by rw [Nat.cast_sub (by omega : k ≤ j0)]; have : (1 : ℝ) ≤ (k : ℝ) := Nat.one_le_cast.mpr hk'.1; linarith) hsL_pos.le)
    · exact Set.mem_Ici.mpr (by positivity)
    · apply div_le_div_of_nonneg_right _ hsL_pos.le
      rw [Nat.cast_sub (by omega : k ≤ j0)]; linarith
  have hshift_R : (∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L)) - 1 ≤
      ∑ k ∈ Icc 1 N, g (((k + 1 : ℕ) : ℝ) / Real.sqrt L) := by
    cases N with
    | zero => simp
    | succ M =>
      have hre : ∑ k ∈ Icc 1 (M + 1), g (((k + 1 : ℕ) : ℝ) / Real.sqrt L) =
          ∑ j ∈ Icc 2 (M + 2), g ((j : ℝ) / Real.sqrt L) := by
        refine Finset.sum_bij (fun k _ => k + 1) ?_ ?_ ?_ ?_
        · intro k hk; simp only [mem_Icc] at hk ⊢; omega
        · intro k1 _ k2 _ h; omega
        · intro j hj; simp only [mem_Icc] at hj
          exact ⟨j - 1, Finset.mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro k _; rfl
      rw [hre]
      have h1 : Icc 1 (M + 1) = insert 1 (Icc 2 (M + 1)) := by
        ext j; simp only [mem_Icc, mem_insert]; omega
      have hnot : 1 ∉ Icc 2 (M + 1) := by simp only [mem_Icc]; omega
      rw [h1, Finset.sum_insert hnot]
      have hsub2 : ∑ j ∈ Icc 2 (M + 1), g ((j : ℝ) / Real.sqrt L) ≤
          ∑ j ∈ Icc 2 (M + 2), g ((j : ℝ) / Real.sqrt L) :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun j hj => by simp only [mem_Icc] at hj ⊢; omega)
          (fun _ _ _ => Real.exp_pos _ |>.le)
      have hg1 : g ((1 : ℕ) / Real.sqrt L) ≤ 1 := by
        dsimp only [g]; exact Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg ((1 : ℝ) / Real.sqrt L)])
      linarith
  have hriem := riemann_antitone_lower (g := g) (h := 1 / Real.sqrt L) (N := N)
    (by positivity) (by unfold g; fun_prop) (fun _ _ => (Real.exp_pos _).le) hg_anti
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), neg_zero, zero_div, Real.exp_zero, mul_one] at hriem
  have hriem' : (∫ x in (0 : ℝ)..(B - 1), g x) - 2 / Real.sqrt L ≤
      (1 / Real.sqrt L) * ∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L) := by
    have htop_le : (N : ℝ) * (1 / Real.sqrt L) ≤ B - 1 := by
      rw [one_div, mul_comm, ← div_eq_inv_mul, div_le_iff₀ hsL_pos]; exact hN_le
    have htop_ge : B - 1 - 1 / Real.sqrt L ≤ (N : ℝ) * (1 / Real.sqrt L) := by
      rw [one_div, mul_comm, ← div_eq_inv_mul, le_div_iff₀ hsL_pos]
      have : (B - 1 - (Real.sqrt L)⁻¹) * Real.sqrt L = (B - 1) * Real.sqrt L - 1 := by
        rw [sub_mul, inv_mul_cancel₀ hsL_pos.ne']
      linarith [hN_ge]
    have hdiff : (∫ x in (0 : ℝ)..(B - 1), g x) - (∫ x in (0 : ℝ)..((N : ℝ) * (1 / Real.sqrt L)), g x) ≤
        1 / Real.sqrt L := by
      have hadd := intervalIntegral.integral_add_adjacent_intervals
        ((by unfold g; fun_prop : Continuous g).intervalIntegrable (μ := MeasureTheory.volume) 0 ((N : ℝ) * (1 / Real.sqrt L)))
        ((by unfold g; fun_prop : Continuous g).intervalIntegrable (μ := MeasureTheory.volume) ((N : ℝ) * (1 / Real.sqrt L)) (B - 1))
      have hseg := intervalIntegral.integral_mono_on htop_le
        ((by unfold g; fun_prop : Continuous g).intervalIntegrable (μ := MeasureTheory.volume) _ _)
        (intervalIntegrable_const (μ := MeasureTheory.volume))
        (fun x _ => Real.exp_le_one_iff.mpr (by nlinarith [sq_nonneg x]))
      rw [intervalIntegral.integral_const, smul_eq_mul, mul_one] at hseg
      linarith
    have hsum_eq : ∑ k ∈ Icc 1 N, Real.exp (-((k : ℝ) * (1 / Real.sqrt L)) ^ 2 / 4) =
        ∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L) := by
      apply Finset.sum_congr rfl; intro k _; dsimp only [g]; rw [mul_one_div]
    rw [hsum_eq] at hriem
    change (∫ x in (0 : ℝ)..((N : ℝ) * (1 / Real.sqrt L)), g x) - 1 / Real.sqrt L ≤
      1 / Real.sqrt L * ∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L) at hriem
    linarith only [hriem, hdiff, show 2 / Real.sqrt L = 1 / Real.sqrt L + 1 / Real.sqrt L by ring]
  have h2_sL : 3 / Real.sqrt L ≤ (η / 20) * Real.sqrt Real.pi := by
    have hS3 : 60 / (η * Real.sqrt Real.pi) ≤ Real.sqrt L :=
      le_trans (le_max_left _ _) (le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hsL_ge))
    rw [div_le_iff₀ hsL_pos]
    rw [div_le_iff₀ (mul_pos hη0 (Real.sqrt_pos.mpr Real.pi_pos))] at hS3
    linarith only [hS3, show (η / 20) * Real.sqrt Real.pi * Real.sqrt L =
      (1 / 20) * (Real.sqrt L * (η * Real.sqrt Real.pi)) by ring]
  have hsum_g : 2 * ((1 - η / 10) * Real.sqrt Real.pi) * Real.sqrt L ≤
      (∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L)) + (∑ k ∈ Icc 1 N, g (((k + 1 : ℕ) : ℝ) / Real.sqrt L)) := by
    have h1 : ((1 - η / 10) * Real.sqrt Real.pi) * Real.sqrt L ≤
        (∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L)) - 1 / 2 := by
      have hbase : (1 - η / 10) * Real.sqrt Real.pi + 1 / (2 * Real.sqrt L) ≤
          (1 / Real.sqrt L) * ∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L) := by
        have hinv_pos : 0 < 1 / Real.sqrt L := div_pos one_pos hsL_pos
        linarith only [hriem', hB_int, h2_sL, hinv_pos,
          show 1 / (2 * Real.sqrt L) = (1 / 2) * (1 / Real.sqrt L) by ring,
          show 3 / Real.sqrt L = 3 * (1 / Real.sqrt L) by ring,
          show 2 / Real.sqrt L = 2 * (1 / Real.sqrt L) by ring,
          show (1 - η / 20) * Real.sqrt Real.pi - (1 - η / 10) * Real.sqrt Real.pi =
            (η / 20) * Real.sqrt Real.pi by ring]
      have hmul := mul_le_mul_of_nonneg_right hbase hsL_pos.le
      rw [add_mul, show (1 / (2 * Real.sqrt L)) * Real.sqrt L = 1 / 2 by field_simp [hsL_pos.ne'],
        show (1 / Real.sqrt L) * (∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L)) * Real.sqrt L =
          ∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L) by field_simp [hsL_pos.ne']] at hmul
      linarith only [hmul]
    linarith only [h1, hshift_R]
  have hcomb : (1 - η / 20) ^ 3 * (1 - η / 10) * (6 * L * Real.exp (L / 2)) ≤ ∑ j ∈ Icc 1 J, term j := by
    have h1η : 0 ≤ 1 - η / 20 := by linarith only [hη1]
    have hfac := mul_le_mul_of_nonneg_left hsum_g
      (by positivity : 0 ≤ (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2))
    have hLR : (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2) *
        ((∑ k ∈ Icc 1 N, g ((k : ℝ) / Real.sqrt L)) + (∑ k ∈ Icc 1 N, g (((k + 1 : ℕ) : ℝ) / Real.sqrt L))) ≤
        (∑ j ∈ S_L, term j) + (∑ j ∈ S_R, term j) := by
      rw [mul_add]; exact add_le_add hL_sum hR_sum
    refine le_trans ?_ ((hfac.trans hLR).trans hsum_ge)
    have hsqL : Real.sqrt L * Real.sqrt L = L := Real.mul_self_sqrt hL_pos.le
    have hpi_ne : Real.sqrt Real.pi ≠ 0 := (Real.sqrt_pos.mpr Real.pi_pos).ne'
    apply le_of_eq
    calc (1 - η / 20) ^ 3 * (1 - η / 10) * (6 * L * Real.exp (L / 2))
        = (1 - η / 20) ^ 3 * (1 - η / 10) * (6 * (Real.sqrt L * Real.sqrt L) * Real.exp (L / 2)) := by rw [hsqL]
      _ = (1 - η / 20) ^ 3 * (3 / Real.sqrt Real.pi) * Real.sqrt L * Real.exp (L / 2) *
            (2 * ((1 - η / 10) * Real.sqrt Real.pi) * Real.sqrt L) := by field_simp; ring
  have hconst_le : 1 - η / 4 ≤ (1 - η / 20) ^ 3 * (1 - η / 10) := by
    have h1 : 1 - 3 * (η / 20) ≤ (1 - η / 20) ^ 3 := by nlinarith [sq_nonneg (η / 20)]
    have h2 := mul_le_mul_of_nonneg_right h1 (by linarith : 0 ≤ 1 - η / 10)
    nlinarith
  exact (mul_le_mul_of_nonneg_right hconst_le (by positivity)).trans hcomb

lemma neg_log_one_sub_le {δ : ℝ} (hδ0 : 0 ≤ δ) (hδ1 : δ ≤ 1 / 2) :
    -Real.log (1 - δ) ≤ δ + δ ^ 2 / 2 + δ ^ 3 / 3 + δ ^ 4 / 2 := by
  let g : ℝ → ℝ := fun t => t + t ^ 2 / 2 + t ^ 3 / 3 + t ^ 4 / 2 + Real.log (1 - t)
  have hd : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 2), HasDerivAt g (t ^ 3 * (1 - 2 * t) / (1 - t)) t := fun t ht => by
    have h1 : HasDerivAt (fun u : ℝ => u + u ^ 2 / 2 + u ^ 3 / 3 + u ^ 4 / 2)
        (1 + t + t ^ 2 + 2 * t ^ 3) t := by
      have ha : HasDerivAt (fun u : ℝ => u ^ 2 / 2) t t := ((hasDerivAt_pow 2 t).div_const 2).congr_deriv (by ring)
      have hb : HasDerivAt (fun u : ℝ => u ^ 3 / 3) (t ^ 2) t := ((hasDerivAt_pow 3 t).div_const 3).congr_deriv (by ring)
      have hc : HasDerivAt (fun u : ℝ => u ^ 4 / 2) (2 * t ^ 3) t := ((hasDerivAt_pow 4 t).div_const 2).congr_deriv (by ring)
      exact (((hasDerivAt_id t).fun_add ha).fun_add hb).fun_add hc
    have h2 : HasDerivAt (fun u : ℝ => Real.log (1 - u)) (-(1 - t)⁻¹) t := by
      have hs : HasDerivAt (fun u : ℝ => 1 - u) (-1) t := by
        simpa using (hasDerivAt_const t (1 : ℝ)).fun_sub (hasDerivAt_id t)
      exact ((Real.hasDerivAt_log (by linarith [ht.2] : 1 - t ≠ 0)).comp t hs).congr_deriv (by ring)
    exact (h1.fun_add h2).congr_deriv (by field_simp [show 1 - t ≠ 0 by linarith [ht.2]]; ring)
  have hmono : MonotoneOn g (Set.Icc 0 (1 / 2)) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 (1 / 2))
    · exact fun t ht => (hd t ht).continuousAt.continuousWithinAt
    · intro t ht; rw [interior_Icc] at ht
      exact (hd t ⟨ht.1.le, ht.2.le⟩).differentiableAt.differentiableWithinAt
    · intro t ht; rw [interior_Icc] at ht; rw [(hd t ⟨ht.1.le, ht.2.le⟩).deriv]
      exact div_nonneg (mul_nonneg (pow_nonneg ht.1.le 3) (by linarith [ht.2])) (by linarith [ht.2])
  have := hmono ⟨le_rfl, by norm_num⟩ ⟨hδ0, hδ1⟩ hδ0
  simp only [g, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
    zero_pow (by norm_num : 4 ≠ 0), zero_div, add_zero, sub_zero, Real.log_one] at this
  linarith

lemma exp_neg_bounds {δ : ℝ} (hδ0 : 0 ≤ δ) :
    1 - δ + δ ^ 2 / 2 - δ ^ 3 / 6 ≤ Real.exp (-δ) ∧
    Real.exp (-δ) ≤ 1 - δ + δ ^ 2 / 2 - δ ^ 3 / 6 + δ ^ 4 / 24 := by
  have h1 : ∀ t : ℝ, 0 ≤ t → 1 - t ≤ Real.exp (-t) := fun t _ => by linarith [Real.add_one_le_exp (-t)]
  have h2 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 := fun t ht => by
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - Real.exp (-u)
    have hd : ∀ u : ℝ, HasDerivAt g (Real.exp (-u) - (1 - u)) u := fun u => by
      have ha : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2) (-1 + u) u := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        exact (((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).fun_add hsq).congr_deriv (by ring)
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).fun_neg.exp
      exact (ha.fun_sub hb).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; linarith [h1 u (interior_subset hu)])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [g, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at this
    linarith
  have h3 : ∀ t : ℝ, 0 ≤ t → 1 - t + t ^ 2 / 2 - t ^ 3 / 6 ≤ Real.exp (-t) := fun t ht => by
    let g : ℝ → ℝ := fun u => Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)
    have hd : ∀ u : ℝ, HasDerivAt g ((1 - u + u ^ 2 / 2) - Real.exp (-u)) u := fun u => by
      have ha : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).fun_neg.exp
      have hb : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6) (-1 + u - u ^ 2 / 2) u := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        have hcb : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u := ((hasDerivAt_pow 3 u).div_const 6).congr_deriv (by ring)
        exact ((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).fun_add hsq).fun_sub hcb).congr_deriv (by ring)
      exact (ha.fun_sub hb).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; linarith [h2 u (interior_subset hu)])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [g, neg_zero, Real.exp_zero, sub_zero, zero_pow (by norm_num : 2 ≠ 0),
      zero_pow (by norm_num : 3 ≠ 0), zero_div, add_zero, sub_self] at this
    linarith
  have h4 : ∀ t : ℝ, 0 ≤ t → Real.exp (-t) ≤ 1 - t + t ^ 2 / 2 - t ^ 3 / 6 + t ^ 4 / 24 := fun t ht => by
    let g : ℝ → ℝ := fun u => 1 - u + u ^ 2 / 2 - u ^ 3 / 6 + u ^ 4 / 24 - Real.exp (-u)
    have hd : ∀ u : ℝ, HasDerivAt g (Real.exp (-u) - (1 - u + u ^ 2 / 2 - u ^ 3 / 6)) u := fun u => by
      have ha : HasDerivAt (fun x : ℝ => 1 - x + x ^ 2 / 2 - x ^ 3 / 6 + x ^ 4 / 24)
          (-1 + u - u ^ 2 / 2 + u ^ 3 / 6) u := by
        have hsq : HasDerivAt (fun x : ℝ => x ^ 2 / 2) u u := ((hasDerivAt_pow 2 u).div_const 2).congr_deriv (by ring)
        have hcb : HasDerivAt (fun x : ℝ => x ^ 3 / 6) (u ^ 2 / 2) u := ((hasDerivAt_pow 3 u).div_const 6).congr_deriv (by ring)
        have hq : HasDerivAt (fun x : ℝ => x ^ 4 / 24) (u ^ 3 / 6) u := ((hasDerivAt_pow 4 u).div_const 24).congr_deriv (by ring)
        exact (((((hasDerivAt_const u (1 : ℝ)).fun_sub (hasDerivAt_id u)).fun_add hsq).fun_sub hcb).fun_add hq).congr_deriv (by ring)
      have hb : HasDerivAt (fun x : ℝ => Real.exp (-x)) (-Real.exp (-u)) u := by
        simpa using (hasDerivAt_id u).fun_neg.exp
      exact (ha.fun_sub hb).congr_deriv (by ring)
    have hmono : MonotoneOn g (Set.Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici 0)
      (fun u _ => (hd u).continuousAt.continuousWithinAt)
      (fun u _ => (hd u).differentiableAt.differentiableWithinAt)
      (fun u hu => by rw [(hd u).deriv]; linarith [h3 u (interior_subset hu)])
    have := hmono (Set.mem_Ici.mpr le_rfl) ht ht
    simp only [g, sub_zero, zero_pow (by norm_num : 2 ≠ 0), zero_pow (by norm_num : 3 ≠ 0),
      zero_pow (by norm_num : 4 ≠ 0), zero_div, add_zero, neg_zero, Real.exp_zero, sub_self] at this
    linarith
  exact ⟨h3 δ hδ0, h4 δ hδ0⟩

theorem g_delta_upper {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 4) :
    -1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ) ≤ δ ^ 2 / 6 + 2 * δ ^ 3 := by
  have he_lt : Real.exp (-δ) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have h1e_pos : 0 < 1 - Real.exp (-δ) := by linarith
  have hlog := neg_log_one_sub_le hδ0.le (by linarith)
  obtain ⟨he_lo, he_hi⟩ := exp_neg_bounds hδ0.le
  suffices h : (2 - δ - Real.exp (-δ)) * (-Real.log (1 - δ)) ≤
      (1 - Real.exp (-δ)) * (1 + δ + δ ^ 2 / 6 + 2 * δ ^ 3) by
    have h1 := (div_le_iff₀ h1e_pos).mpr (by linarith : (2 - δ - Real.exp (-δ)) * (-Real.log (1 - δ)) ≤
      (1 + δ + δ ^ 2 / 6 + 2 * δ ^ 3) * (1 - Real.exp (-δ)))
    have heq : (2 - δ - Real.exp (-δ)) * (-Real.log (1 - δ)) / (1 - Real.exp (-δ)) =
        -(1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ) := by
      field_simp [h1e_pos.ne']; ring
    linarith
  have h2_le : 2 - δ - Real.exp (-δ) ≤ 1 - δ ^ 2 / 2 + δ ^ 3 / 6 := by linarith
  have h2_nn : 0 ≤ 2 - δ - Real.exp (-δ) := by linarith
  have h1e_ge : δ - δ ^ 2 / 2 + δ ^ 3 / 6 - δ ^ 4 / 24 ≤ 1 - Real.exp (-δ) := by linarith
  have hlog_nn : 0 ≤ -Real.log (1 - δ) := by
    have : Real.log (1 - δ) ≤ 0 := Real.log_nonpos (by linarith) (by linarith)
    linarith
  have hLHS : (2 - δ - Real.exp (-δ)) * (-Real.log (1 - δ)) ≤
      (1 - δ ^ 2 / 2 + δ ^ 3 / 6) * (δ + δ ^ 2 / 2 + δ ^ 3 / 3 + δ ^ 4 / 2) :=
    mul_le_mul h2_le hlog hlog_nn (by nlinarith)
  have hRHS : (δ - δ ^ 2 / 2 + δ ^ 3 / 6 - δ ^ 4 / 24) * (1 + δ + δ ^ 2 / 6 + 2 * δ ^ 3) ≤
      (1 - Real.exp (-δ)) * (1 + δ + δ ^ 2 / 6 + 2 * δ ^ 3) :=
    mul_le_mul_of_nonneg_right h1e_ge (by positivity)
  have hpoly : (1 - δ ^ 2 / 2 + δ ^ 3 / 6) * (δ + δ ^ 2 / 2 + δ ^ 3 / 3 + δ ^ 4 / 2) ≤
      (δ - δ ^ 2 / 2 + δ ^ 3 / 6 - δ ^ 4 / 24) * (1 + δ + δ ^ 2 / 6 + 2 * δ ^ 3) := by
    have hdiff : (δ - δ ^ 2 / 2 + δ ^ 3 / 6 - δ ^ 4 / 24) * (1 + δ + δ ^ 2 / 6 + 2 * δ ^ 3) -
        (1 - δ ^ 2 / 2 + δ ^ 3 / 6) * (δ + δ ^ 2 / 2 + δ ^ 3 / 3 + δ ^ 4 / 2) =
        δ ^ 4 * (234 - 134 * δ + 75 * δ ^ 2 - 24 * δ ^ 3) / 144 := by ring
    have hpos : 0 ≤ 234 - 134 * δ + 75 * δ ^ 2 - 24 * δ ^ 3 := by nlinarith [sq_nonneg δ]
    have h4 : 0 ≤ δ ^ 4 * (234 - 134 * δ + 75 * δ ^ 2 - 24 * δ ^ 3) / 144 := by positivity
    linarith
  exact (hLHS.trans hpoly).trans hRHS

end A096537Boundary

namespace A096537Assembly

open Finset Filter Real Stirling

theorem bulk_lower_abstract
    {bR : ℕ → ℕ → ℝ} {Wfun Xfun deltaFun : ℝ → ℝ → ℝ}
    {η C1 c0 : ℝ} {K X0 : ℝ} {Y : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (hC1 : 0 < C1) (hc0_pos : 0 < c0) (hc0_le : c0 ≤ 1 / 2)
    (hY : 1 ≤ Y) (hK_pos : 0 < K) (hKX0 : X0 ≤ K)
    (hK_M : 4 * (C1 + 1) / (c0 * K) ≤ η)
    (hb_nn : ∀ m y, 0 ≤ bR m y)
    (hW_pos : ∀ m y : ℕ, 1 ≤ m → 1 ≤ y → 0 < Wfun m y)
    (hδ_pos : ∀ m y : ℕ, 1 ≤ m → 1 ≤ y → 0 < deltaFun m y)
    (hX_pos_imp_m : ∀ m y : ℕ, Y ≤ y → c0 * K ≤ Xfun m y → 2 ≤ m)
    (hsplit : ∀ m y : ℕ, 2 ≤ m →
      ∑ s ∈ Icc 1 ((m - 2) / 2), bR s y * bR (m - s) (y + 1) ≤ bR m y)
    (hstep_X : ∀ m y s : ℕ, 2 ≤ m → 1 ≤ y → 1 ≤ s → s ≤ (m - 2) / 2 →
      c0 * Xfun m y ≤ Xfun (m - s : ℕ) (y + 1 : ℕ) ∧
      Xfun (m - s : ℕ) (y + 1 : ℕ) ≤ Xfun m y - (s : ℝ) * (deltaFun m y) ^ 2)
    (hboundary : ∀ m y : ℕ, Y ≤ y → c0 * K ≤ Xfun m y → Xfun m y ≤ K →
      1 - η ≤ bR m y / Wfun m y)
    (hlocal : ∀ m y : ℕ, 2 ≤ m → 1 ≤ y → X0 ≤ Xfun m y →
      ∃ S : Finset ℕ, S ⊆ Icc 1 ((m - 2) / 2) ∧
        1 - C1 * deltaFun m y / (Xfun m y) ^ 2 ≤
          ∑ s ∈ S, bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y ∧
        (1 / 4 : ℝ) * deltaFun m y ≤
          ∑ s ∈ S, (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
            ((s : ℝ) * (deltaFun m y) ^ 2)) :
    ∀ m y : ℕ, Y ≤ y → c0 * K ≤ Xfun m y →
      1 - 2 * η ≤ bR m y / Wfun m y := by
  let M : ℝ := 4 * (C1 + 1)
  let g : ℝ → ℝ := fun X => η + M * ((c0 * K)⁻¹ - X⁻¹)
  have hg_le : ∀ X : ℝ, c0 * K ≤ X → g X ≤ 2 * η := fun X hX => by
    dsimp only [g, M]
    have hX_pos : 0 < X := lt_of_lt_of_le (mul_pos hc0_pos hK_pos) hX
    have hinv_nn : 0 ≤ X⁻¹ := inv_nonneg.mpr hX_pos.le
    have h1 : 4 * (C1 + 1) * ((c0 * K)⁻¹ - X⁻¹) ≤ 4 * (C1 + 1) * (c0 * K)⁻¹ := by
      apply mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    rw [← div_eq_mul_inv] at h1
    linarith
  have hg_ge : ∀ X : ℝ, c0 * K ≤ X → η ≤ g X := fun X hX => by
    dsimp only [g, M]
    have hinv : X⁻¹ ≤ (c0 * K)⁻¹ := inv_anti₀ (mul_pos hc0_pos hK_pos) hX
    have : 0 ≤ 4 * (C1 + 1) * ((c0 * K)⁻¹ - X⁻¹) := mul_nonneg (by positivity) (by linarith)
    linarith
  suffices hmain : ∀ m : ℕ, ∀ y : ℕ, Y ≤ y → c0 * K ≤ Xfun m y →
      1 - g (Xfun m y) ≤ bR m y / Wfun m y by
    intro m y hy hX
    have h1 := hmain m y hy hX
    have h2 := hg_le (Xfun m y) hX
    linarith
  intro m
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y hy hX
    by_cases hXK : Xfun m y ≤ K
    · have hb := hboundary m y hy hX hXK
      have hge := hg_ge (Xfun m y) hX
      linarith
    · push_neg at hXK
      have hm2 : 2 ≤ m := hX_pos_imp_m m y hy hX
      have hy1 : 1 ≤ y := le_trans hY hy
      have hX_pos : 0 < Xfun m y := lt_trans hK_pos hXK
      have hW_p : 0 < Wfun m y := hW_pos m y (by omega) hy1
      have hδ_p : 0 < deltaFun m y := hδ_pos m y (by omega) hy1
      obtain ⟨S, hS_sub, hloc1, hloc2⟩ := hlocal m y hm2 hy1 (hKX0.trans hXK.le)
      have hdiv_split : ∑ s ∈ S,
            (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
              (bR (m - s) (y + 1) / Wfun (m - s : ℕ) (y + 1 : ℕ)) ≤
          bR m y / Wfun m y := by
        have hsub_sum : ∑ s ∈ S, bR s y * bR (m - s) (y + 1) ≤ bR m y :=
          (Finset.sum_le_sum_of_subset_of_nonneg hS_sub (fun s _ _ =>
            mul_nonneg (hb_nn s y) (hb_nn (m - s) (y + 1)))).trans (hsplit m y hm2)
        have hdiv := div_le_div_of_nonneg_right hsub_sum hW_p.le
        rw [Finset.sum_div] at hdiv
        refine le_trans (le_of_eq ?_) hdiv
        apply Finset.sum_congr rfl; intro s hs
        have hs' := Finset.mem_Icc.mp (hS_sub hs)
        have hWs : Wfun (m - s : ℕ) (y + 1 : ℕ) ≠ 0 :=
          (hW_pos (m - s) (y + 1) (by omega) (by omega)).ne'
        field_simp
      have hterm_ih : ∀ s ∈ S,
          (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
            ((1 - g (Xfun m y)) + M * ((s : ℝ) * (deltaFun m y) ^ 2) / (Xfun m y) ^ 2) ≤
          (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
            (bR (m - s) (y + 1) / Wfun (m - s : ℕ) (y + 1 : ℕ)) := by
        intro s hs
        have hs' := Finset.mem_Icc.mp (hS_sub hs)
        obtain ⟨hXs_lo, hXs_hi⟩ := hstep_X m y s hm2 hy1 hs'.1 hs'.2
        have hXs_ge : c0 * K ≤ Xfun (m - s : ℕ) (y + 1 : ℕ) :=
          (mul_le_mul_of_nonneg_left hXK.le hc0_pos.le).trans hXs_lo
        have hXs_pos : 0 < Xfun (m - s : ℕ) (y + 1 : ℕ) := lt_of_lt_of_le (mul_pos hc0_pos hK_pos) hXs_ge
        have hXs_le_X : Xfun (m - s : ℕ) (y + 1 : ℕ) ≤ Xfun m y := by
          have : 0 ≤ (s : ℝ) * (deltaFun m y) ^ 2 := by positivity
          linarith
        have hih := ih (m - s) (by omega) (y + 1) (by omega) hXs_ge
        have hK_nn : 0 ≤ bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y :=
          div_nonneg (mul_nonneg (hb_nn s y) (hW_pos (m - s) (y + 1) (by omega) (by omega)).le) hW_p.le
        apply mul_le_mul_of_nonneg_left _ hK_nn
        refine le_trans ?_ hih
        have hdiff_inv : (s : ℝ) * (deltaFun m y) ^ 2 / (Xfun m y) ^ 2 ≤
            (Xfun (m - s : ℕ) (y + 1 : ℕ))⁻¹ - (Xfun m y)⁻¹ := by
          have h1 : (Xfun (m - s : ℕ) (y + 1 : ℕ))⁻¹ - (Xfun m y)⁻¹ =
              (Xfun m y - Xfun (m - s : ℕ) (y + 1 : ℕ)) / (Xfun (m - s : ℕ) (y + 1 : ℕ) * Xfun m y) := by
            field_simp [hXs_pos.ne', hX_pos.ne']
          rw [h1]
          calc (s : ℝ) * (deltaFun m y) ^ 2 / (Xfun m y) ^ 2
              ≤ (Xfun m y - Xfun (m - s : ℕ) (y + 1 : ℕ)) / (Xfun m y) ^ 2 :=
                div_le_div_of_nonneg_right (by linarith) (sq_nonneg _)
            _ ≤ (Xfun m y - Xfun (m - s : ℕ) (y + 1 : ℕ)) / (Xfun (m - s : ℕ) (y + 1 : ℕ) * Xfun m y) := by
                apply div_le_div_of_nonneg_left (by linarith) (mul_pos hXs_pos hX_pos)
                rw [sq]; exact mul_le_mul_of_nonneg_right hXs_le_X hX_pos.le
        have hM_mul := mul_le_mul_of_nonneg_left hdiff_inv (by positivity : 0 ≤ M)
        dsimp only [g]
        linarith [show M * ((s : ℝ) * (deltaFun m y) ^ 2 / (Xfun m y) ^ 2) =
          M * ((s : ℝ) * (deltaFun m y) ^ 2) / (Xfun m y) ^ 2 by ring]
      have hsum_ih := (Finset.sum_le_sum hterm_ih).trans hdiv_split
      have hexpand : ∑ s ∈ S,
            (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
              ((1 - g (Xfun m y)) + M * ((s : ℝ) * (deltaFun m y) ^ 2) / (Xfun m y) ^ 2) =
          (1 - g (Xfun m y)) * (∑ s ∈ S, bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) +
          (M / (Xfun m y) ^ 2) * (∑ s ∈ S, (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
            ((s : ℝ) * (deltaFun m y) ^ 2)) := by
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        apply Finset.sum_congr rfl; intro s _; ring
      rw [hexpand] at hsum_ih
      have h1g_pos : 0 ≤ 1 - g (Xfun m y) := by linarith [hg_le (Xfun m y) hX]
      have h1g_le1 : 1 - g (Xfun m y) ≤ 1 := by linarith [hg_ge (Xfun m y) hX]
      have hpart1 : (1 - g (Xfun m y)) * (1 - C1 * deltaFun m y / (Xfun m y) ^ 2) ≤
          (1 - g (Xfun m y)) * (∑ s ∈ S, bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) :=
        mul_le_mul_of_nonneg_left hloc1 h1g_pos
      have hpart2 : (M / (Xfun m y) ^ 2) * ((1 / 4 : ℝ) * deltaFun m y) ≤
          (M / (Xfun m y) ^ 2) * (∑ s ∈ S, (bR s y * Wfun (m - s : ℕ) (y + 1 : ℕ) / Wfun m y) *
            ((s : ℝ) * (deltaFun m y) ^ 2)) :=
        mul_le_mul_of_nonneg_left hloc2 (by positivity)
      have hdrop : (1 - g (Xfun m y)) - C1 * deltaFun m y / (Xfun m y) ^ 2 ≤
          (1 - g (Xfun m y)) * (1 - C1 * deltaFun m y / (Xfun m y) ^ 2) := by
        have hnn : 0 ≤ C1 * deltaFun m y / (Xfun m y) ^ 2 := by positivity
        nlinarith
      have hwin : C1 * deltaFun m y / (Xfun m y) ^ 2 ≤ (M / (Xfun m y) ^ 2) * ((1 / 4 : ℝ) * deltaFun m y) := by
        dsimp only [M]
        have hnn : 0 ≤ deltaFun m y / (Xfun m y) ^ 2 := by positivity
        linarith [show 4 * (C1 + 1) / (Xfun m y) ^ 2 * ((1 / 4 : ℝ) * deltaFun m y) =
          (C1 + 1) * (deltaFun m y / (Xfun m y) ^ 2) by ring,
          show C1 * deltaFun m y / (Xfun m y) ^ 2 = C1 * (deltaFun m y / (Xfun m y) ^ 2) by ring]
      linarith

theorem descent_lower_abstract
    {bR : ℕ → ℕ → ℝ} {Wfun : ℝ → ℝ → ℝ}
    {η : ℝ} {Y : ℕ}
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (hY : 1 ≤ Y)
    (hb_nn : ∀ m y, 0 ≤ bR m y)
    (hW_pos : ∀ m y : ℕ, 1 ≤ m → 1 ≤ y → 0 < Wfun m y)
    (hdesc : ∀ m y : ℕ, 1 ≤ m → (y : ℝ) * bR m (y + 1) ≤ bR (m + 1) y)
    (hW_rat : ∀ y : ℕ, 1 ≤ y →
      Tendsto (fun m : ℕ => (y : ℝ) * Wfun ((m : ℝ) - 1) ((y : ℝ) + 1) / Wfun (m : ℝ) (y : ℝ)) atTop (nhds 1))
    (hbase : ∀ᶠ m : ℕ in atTop, 1 - 2 * η ≤ bR m Y / Wfun m Y) :
    ∀ᶠ m : ℕ in atTop, 1 - 3 * η ≤ bR m 1 / Wfun m 1 := by
  have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
  suffices ∀ k : ℕ, k ≤ Y - 1 →
      ∀ᶠ m : ℕ in atTop, 1 - 2 * η - (k : ℝ) * (η / (Y : ℝ)) ≤
        bR m (Y - k) / Wfun (m : ℝ) ((Y - k : ℕ) : ℝ) by
    have hfinal := this (Y - 1) le_rfl
    rw [show Y - (Y - 1) = 1 by omega] at hfinal
    filter_upwards [hfinal] with m hm
    simp only [Nat.cast_one] at hm
    have hle : ((Y - 1 : ℕ) : ℝ) * (η / (Y : ℝ)) ≤ η := by
      rw [mul_div_assoc', div_le_iff₀ hY_pos]
      have hY1 : ((Y - 1 : ℕ) : ℝ) ≤ (Y : ℝ) := by exact_mod_cast Nat.sub_le Y 1
      nlinarith
    linarith
  intro k
  induction k with
  | zero =>
    intro _; simpa using hbase
  | succ k ih =>
    intro hk
    have hprev := ih (by omega)
    set y := Y - (k + 1)
    have hy1 : 1 ≤ y := by omega
    have hy_succ : y + 1 = Y - k := by omega
    rw [← hy_succ] at hprev
    have hprev_shift : ∀ᶠ m : ℕ in atTop,
        1 - 2 * η - (k : ℝ) * (η / (Y : ℝ)) ≤ bR (m - 1) (y + 1) / Wfun ((m - 1 : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) := by
      obtain ⟨M, hM⟩ := eventually_atTop.mp hprev
      exact eventually_atTop.mpr ⟨M + 1, fun m hm => hM (m - 1) (by omega)⟩
    have hrat_ev : ∀ᶠ m : ℕ in atTop,
        1 - η / (Y : ℝ) ≤ (y : ℝ) * Wfun ((m : ℝ) - 1) ((y : ℝ) + 1) / Wfun (m : ℝ) (y : ℝ) :=
      (hW_rat y hy1).eventually (le_mem_nhds (by
        have : 0 < η / (Y : ℝ) := div_pos hη0 hY_pos; linarith))
    filter_upwards [eventually_ge_atTop 2, hprev_shift, hrat_ev] with m hm hp hr
    have hW_p : 0 < Wfun m y := hW_pos m y (by omega) hy1
    have hW_prev_p : 0 < Wfun ((m - 1 : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) := hW_pos (m - 1) (y + 1) (by omega) (by omega)
    have hcast_m : ((m - 1 : ℕ) : ℝ) = (m : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ m)]; simp
    have hcast_y : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; rfl
    rw [hcast_m, hcast_y] at hp hW_prev_p
    have hstep := hdesc (m - 1) y (by omega)
    rw [show m - 1 + 1 = m by omega] at hstep
    have hdiv : ((y : ℝ) * Wfun ((m : ℝ) - 1) ((y : ℝ) + 1) / Wfun (m : ℝ) (y : ℝ)) *
        (bR (m - 1) (y + 1) / Wfun ((m : ℝ) - 1) ((y : ℝ) + 1)) ≤ bR m y / Wfun (m : ℝ) (y : ℝ) := by
      have := div_le_div_of_nonneg_right hstep hW_p.le
      refine le_trans (le_of_eq ?_) this
      field_simp [hW_prev_p.ne', hW_p.ne']
    have hnn_c : 0 ≤ 1 - 2 * η - (k : ℝ) * (η / (Y : ℝ)) := by
      have hk_le : (k : ℝ) ≤ (Y : ℝ) := by exact_mod_cast (by omega : k ≤ Y)
      have : (k : ℝ) * (η / (Y : ℝ)) ≤ η := by
        rw [mul_div_assoc', div_le_iff₀ hY_pos]; nlinarith
      linarith
    have hnn_r : 0 ≤ 1 - η / (Y : ℝ) := by
      have : η / (Y : ℝ) ≤ η := div_le_self hη0.le (by exact_mod_cast hY)
      linarith
    have hmul := mul_le_mul hr hp hnn_c (le_trans hnn_r hr)
    refine le_trans ?_ (hmul.trans hdiv)
    have hprod_ge : 1 - 2 * η - ((k + 1 : ℕ) : ℝ) * (η / (Y : ℝ)) ≤
        (1 - η / (Y : ℝ)) * (1 - 2 * η - (k : ℝ) * (η / (Y : ℝ))) := by
      push_cast
      have h1 : 0 ≤ (η / (Y : ℝ)) * (2 * η + (k : ℝ) * (η / (Y : ℝ))) := by positivity
      linarith [show (1 - η / (Y : ℝ)) * (1 - 2 * η - (k : ℝ) * (η / (Y : ℝ))) =
        1 - 2 * η - ((k : ℝ) + 1) * (η / (Y : ℝ)) + (η / (Y : ℝ)) * (2 * η + (k : ℝ) * (η / (Y : ℝ))) by ring]
    exact hprod_ge

theorem disproof_of_lower_abstract
    {a : ℕ → ℚ} {bR : ℕ → ℕ → ℝ} {Wfun : ℝ → ℝ → ℝ} {rho : ℝ}
    (hb_le_a : ∀ n : ℕ, 1 ≤ n → bR n 1 ≤ (a n : ℝ) / (n.factorial : ℝ))
    (hW_one : Tendsto (fun n : ℕ => Wfun (n : ℝ) 1 / ((n : ℝ) / (Real.exp 1 - 1)) ^ n)
      atTop (nhds (2 / Real.sqrt rho)))
    (htransfer : ∀ (f : ℕ → ℝ) (L : ℝ),
      Tendsto (fun n : ℕ => f n / ((n : ℝ) / (Real.exp 1 - 1)) ^ n) atTop (nhds L) →
      Tendsto (fun n : ℕ => (n.factorial : ℝ) * f n /
        (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
          (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))) atTop (nhds (L / Real.sqrt (2 * Real.pi))))
    (hlower : ∀ᶠ n : ℕ in atTop, (1 - 3 * (1 / 2000 : ℝ)) * Wfun (n : ℝ) 1 ≤ bR n 1)
    (hconst : Real.sqrt (2 * Real.pi) < (1 - 3 * (1 / 2000 : ℝ)) * (2 / Real.sqrt rho)) :
    ¬ Tendsto (fun n : ℕ =>
        ((a n : ℝ) /
          (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
            (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))))
      atTop (nhds 1) := by
  intro hmain
  set c : ℝ := 1 - 3 * (1 / 2000 : ℝ)
  have hW_scaled : Tendsto (fun n : ℕ => (c * Wfun (n : ℝ) 1) / ((n : ℝ) / (Real.exp 1 - 1)) ^ n)
      atTop (nhds (c * (2 / Real.sqrt rho))) := by
    have := hW_one.const_mul c
    refine this.congr fun n => by ring
  have hlim_lo := htransfer (fun n => c * Wfun (n : ℝ) 1) (c * (2 / Real.sqrt rho)) hW_scaled
  have hle_ev : ∀ᶠ n : ℕ in atTop,
      (n.factorial : ℝ) * (c * Wfun (n : ℝ) 1) /
        (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
          (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n)) ≤
      (a n : ℝ) /
        (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
          (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n)) := by
    filter_upwards [eventually_gt_atTop 0, hlower] with n hn hlo
    have hden_pos : 0 < 2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
        (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n) := by
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
      have he_pos : 0 < Real.exp 1 - 1 := sub_pos.mpr (Real.one_lt_exp_iff.mpr (by norm_num))
      positivity
    apply div_le_div_of_nonneg_right _ hden_pos.le
    have h1 := hb_le_a n hn
    have hfact_pos : (0 : ℝ) < (n.factorial : ℝ) := by positivity
    have h2 : (n.factorial : ℝ) * bR n 1 ≤ (a n : ℝ) := by
      have := (le_div_iff₀ hfact_pos).mp h1; linarith
    exact (mul_le_mul_of_nonneg_left hlo hfact_pos.le).trans h2
  have hlim_le : c * (2 / Real.sqrt rho) / Real.sqrt (2 * Real.pi) ≤ 1 :=
    le_of_tendsto_of_tendsto hlim_lo hmain hle_ev
  have hgt : 1 < c * (2 / Real.sqrt rho) / Real.sqrt (2 * Real.pi) :=
    (one_lt_div (Real.sqrt_pos.mpr (by positivity))).mpr hconst
  linarith

end A096537Assembly

namespace A096537Glue

open Finset Filter Real Stirling

lemma poly_eval_le_mul_eval_one {p : Polynomial ℝ}
    (hnn : ∀ i, 0 ≤ p.coeff i) (h0 : p.coeff 0 = 0) {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p.eval t ≤ t * p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  cases i with
  | zero => simp [h0]
  | succ k =>
    rw [pow_succ', show t * (p.coeff (k + 1) * 1 ^ (k + 1)) = p.coeff (k + 1) * t by ring]
    have hpow : t ^ k ≤ 1 := pow_le_one₀ ht0 ht1
    have hmul : t * t ^ k ≤ t * 1 := mul_le_mul_of_nonneg_left hpow ht0
    rw [mul_one] at hmul
    exact mul_le_mul_of_nonneg_left hmul (hnn (k + 1))

lemma poly_eval_le_sq_mul_eval_one {p : Polynomial ℝ}
    (hnn : ∀ i, 0 ≤ p.coeff i) (h0 : p.coeff 0 = 0) (h1 : p.coeff 1 = 0)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    p.eval t ≤ t ^ 2 * p.eval 1 := by
  rw [Polynomial.eval_eq_sum_range, Polynomial.eval_eq_sum_range, Finset.mul_sum]
  apply Finset.sum_le_sum; intro i _
  cases i with
  | zero => simp [h0]
  | succ k =>
    cases k with
    | zero => simp [h1]
    | succ j =>
      rw [show j + 1 + 1 = 2 + j by omega, pow_add,
        show t ^ 2 * (p.coeff (2 + j) * 1 ^ (2 + j)) = p.coeff (2 + j) * t ^ 2 by ring]
      have hpow : t ^ j ≤ 1 := pow_le_one₀ ht0 ht1
      have hmul : t ^ 2 * t ^ j ≤ t ^ 2 * 1 := mul_le_mul_of_nonneg_left hpow (sq_nonneg t)
      rw [mul_one] at hmul
      exact mul_le_mul_of_nonneg_left hmul (hnn (2 + j))

theorem W_boundary_upper
    {tOfQ : ℝ → ℝ}
    (ht_mem : ∀ {q : ℝ}, 0 < q → tOfQ q ∈ Set.Ioo (0 : ℝ) 1)
    (hq_eq : ∀ {q : ℝ}, 0 < q → (1 - Real.exp (tOfQ q - 1)) / tOfQ q = q)
    (hg_upper : ∀ {δ : ℝ}, 0 < δ → δ ≤ 1 / 4 →
      -1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ) ≤ δ ^ 2 / 6 + 2 * δ ^ 3)
    {K_lo K_hi ε : ℝ} (hKlo : 0 < K_lo) (hK : K_lo ≤ K_hi) (hε : 0 < ε) :
    ∃ Y : ℕ, 1 ≤ Y ∧ ∀ m y : ℕ, Y ≤ y → 1 ≤ m →
      let t := tOfQ ((m : ℝ) / (y : ℝ))
      let δ := 1 - t
      let X := (m : ℝ) * δ ^ 2
      let D := 1 - δ * Real.exp (-δ)
      let W := 2 * Real.exp
          ((-(m : ℝ) * Real.log (t * Real.exp (-t) / (y : ℝ)) - (m : ℝ) - (y : ℝ) * Real.log t +
            (y : ℝ) * Real.log (y : ℝ) - (y : ℝ)) +
           (Real.log (t / (y : ℝ)) + (3 / 2 : ℝ) * Real.log δ - (1 / 2 : ℝ) * Real.log D)) /
          Real.Gamma (y : ℝ)
      K_lo ≤ X → X ≤ K_hi →
      W ≤ (1 + ε) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
          (2 * X * Real.exp (X / 6)) := by
  let e1 : ℝ := min ε 1 / 8
  have he1_pos : 0 < e1 := by
    have : 0 < min ε 1 := lt_min hε (by norm_num)
    dsimp only [e1]; linarith
  have he1_le : e1 ≤ 1 / 8 := by
    have : min ε 1 ≤ 1 := min_le_right _ _
    dsimp only [e1]; linarith
  have hprod_le : (1 + e1) ^ 3 ≤ 1 + ε := by
    have he1_e : e1 ≤ ε / 8 := by
      have : min ε 1 ≤ ε := min_le_left _ _
      dsimp only [e1]; linarith
    have hsq : e1 ^ 2 ≤ e1 / 8 := by nlinarith
    have hcb : e1 ^ 3 ≤ e1 / 8 := by nlinarith
    have hexp : (1 + e1) ^ 3 = 1 + 3 * e1 + 3 * e1 ^ 2 + e1 ^ 3 := by ring
    linarith
  let e2 : ℝ := e1 / 4
  have he2_pos : 0 < e2 := by dsimp only [e2]; linarith
  have he2_lt : e2 < 1 / 2 := by dsimp only [e2]; linarith
  have hst_hi : ∀ᶠ n : ℕ in atTop, stirlingSeq n ≤ (1 + e2) * Real.sqrt Real.pi :=
    tendsto_stirlingSeq_sqrt_pi.eventually (ge_mem_nhds (by
      have := Real.sqrt_pos.mpr Real.pi_pos; nlinarith))
  have hst_lo : ∀ᶠ n : ℕ in atTop, (1 - e2) * Real.sqrt Real.pi ≤ stirlingSeq n :=
    tendsto_stirlingSeq_sqrt_pi.eventually (le_mem_nhds (by
      have := Real.sqrt_pos.mpr Real.pi_pos; nlinarith))
  obtain ⟨N_st, hN_st⟩ := eventually_atTop.mp (hst_hi.and hst_lo)
  have hKhi_pos : 0 < K_hi := lt_of_lt_of_le hKlo hK
  let δ_max : ℝ := min (1 / 4 : ℝ) (min (e1 / 2) (min (e1 / (4 * K_hi)) (Real.sqrt (K_lo / ((max N_st 1 : ℕ) : ℝ)))))
  have hδmax_pos : 0 < δ_max := by
    have h1 : 0 < e1 / 2 := by linarith
    have h2 : 0 < e1 / (4 * K_hi) := by positivity
    have h3 : 0 < Real.sqrt (K_lo / ((max N_st 1 : ℕ) : ℝ)) := by
      apply Real.sqrt_pos.mpr; positivity
    exact lt_min (by norm_num) (lt_min h1 (lt_min h2 h3))
  let Y : ℕ := max (max N_st 1) (Nat.ceil (2 * K_hi / δ_max ^ 3) + 1)
  refine ⟨Y, le_trans (le_max_right N_st 1) (le_max_left _ _), fun m y hy hm => ?_⟩
  intro t δ X D W hX_lo hX_hi
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hy1 : 1 ≤ y := le_trans (le_trans (le_max_right N_st 1) (le_max_left _ _)) hy
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
  have hq_pos : 0 < (m : ℝ) / (y : ℝ) := div_pos hm_pos hy_pos
  have ht : t ∈ Set.Ioo (0 : ℝ) 1 := ht_mem hq_pos
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [ht.2]
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; linarith [ht.1]
  have hq_id : (1 - Real.exp (-δ)) / t = (m : ℝ) / (y : ℝ) := by
    have := hq_eq hq_pos
    rwa [show t - 1 = -δ by dsimp only [δ]; ring] at this
  have hexp_δ : δ / 2 ≤ 1 - Real.exp (-δ) := by
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
    have h3 : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [show 1 + δ ≠ 0 by linarith]; ring
    have h4 : δ / 2 ≤ δ / (1 + δ) := by
      apply div_le_div_of_nonneg_left hδ_pos.le (by linarith) (by linarith)
    linarith
  have hq_ge : δ / 2 ≤ (m : ℝ) / (y : ℝ) := by
    rw [← hq_id]
    calc δ / 2 ≤ (1 - Real.exp (-δ)) / 1 := by rw [div_one]; exact hexp_δ
      _ ≤ (1 - Real.exp (-δ)) / t :=
          div_le_div_of_nonneg_left (by linarith) ht.1 ht.2.le
  have hδ_cube : δ ^ 3 ≤ 2 * K_hi / (y : ℝ) := by
    have hm_ge : (y : ℝ) * δ / 2 ≤ (m : ℝ) := by
      have := (le_div_iff₀ hy_pos).mp hq_ge; linarith
    have hX_ge : (y : ℝ) * δ ^ 3 / 2 ≤ X := by
      dsimp only [X]
      calc (y : ℝ) * δ ^ 3 / 2 = ((y : ℝ) * δ / 2) * δ ^ 2 := by ring
        _ ≤ (m : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg δ)
    rw [le_div_iff₀ hy_pos]; linarith
  have hδ_le_max : δ ≤ δ_max := by
    have hy_ge : 2 * K_hi / δ_max ^ 3 ≤ (y : ℝ) := by
      have h1 : Nat.ceil (2 * K_hi / δ_max ^ 3) + 1 ≤ y := le_trans (le_max_right _ _) hy
      have h2 : (Nat.ceil (2 * K_hi / δ_max ^ 3) : ℝ) ≤ (y : ℝ) := by exact_mod_cast (by omega : Nat.ceil (2 * K_hi / δ_max ^ 3) ≤ y)
      exact (Nat.le_ceil _).trans h2
    have hcube : δ ^ 3 ≤ δ_max ^ 3 := by
      refine hδ_cube.trans ?_
      rw [div_le_iff₀ hy_pos]
      have := (div_le_iff₀ (pow_pos hδmax_pos 3)).mp hy_ge
      linarith
    by_contra hgt; push_neg at hgt
    have : δ_max ^ 3 < δ ^ 3 := pow_lt_pow_left₀ hgt hδmax_pos.le (by norm_num)
    linarith
  have hδ_quarter : δ ≤ 1 / 4 := hδ_le_max.trans (min_le_left _ _)
  have hδ_e1 : δ ≤ e1 / 2 := hδ_le_max.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_Khi : δ ≤ e1 / (4 * K_hi) :=
    hδ_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hm_ge_Nst : N_st ≤ m := by
    have hδ_sq : δ ^ 2 ≤ K_lo / ((max N_st 1 : ℕ) : ℝ) := by
      have h1 : δ ≤ Real.sqrt (K_lo / ((max N_st 1 : ℕ) : ℝ)) :=
        hδ_le_max.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
      have h2 := pow_le_pow_left₀ hδ_pos.le h1 2
      rwa [Real.sq_sqrt (by positivity)] at h2
    have hm_real : ((max N_st 1 : ℕ) : ℝ) ≤ (m : ℝ) := by
      have h1 : K_lo ≤ (m : ℝ) * (K_lo / ((max N_st 1 : ℕ) : ℝ)) :=
        hX_lo.trans (mul_le_mul_of_nonneg_left hδ_sq hm_pos.le)
      have h2 : (1 : ℝ) ≤ (m : ℝ) / ((max N_st 1 : ℕ) : ℝ) := by
        rw [show (m : ℝ) * (K_lo / ((max N_st 1 : ℕ) : ℝ)) = K_lo * ((m : ℝ) / ((max N_st 1 : ℕ) : ℝ)) by ring] at h1
        exact le_of_mul_le_mul_left (by linarith) hKlo
      exact (one_le_div (by positivity)).mp h2
    have hm_nat : max N_st 1 ≤ m := by exact_mod_cast hm_real
    exact le_trans (le_max_left _ _) hm_nat
  have hy_ge_Nst : N_st ≤ y := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hy
  have hD_pos : 0 < D := by
    dsimp only [D]
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have h1e_pos : 0 < 1 - Real.exp (-δ) := by linarith
  have hX_pos : 0 < X := lt_of_lt_of_le hKlo hX_lo
  have h_st_m : (m.factorial : ℝ) = stirlingSeq m * Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m := by
    unfold stirlingSeq
    have hne : Real.sqrt (2 * (m : ℝ)) * ((m : ℝ) / Real.exp 1) ^ m ≠ 0 := by positivity
    field_simp
  have h_st_y : (y.factorial : ℝ) = stirlingSeq y * Real.sqrt (2 * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y := by
    unfold stirlingSeq
    have hne : Real.sqrt (2 * (y : ℝ)) * ((y : ℝ) / Real.exp 1) ^ y ≠ 0 := by positivity
    field_simp
  have hGy : Real.Gamma (y : ℝ) = (y.factorial : ℝ) / (y : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, y = k + 1 := ⟨y - 1, by omega⟩
    rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring, Real.Gamma_nat_eq_factorial,
      Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ]
    field_simp [show ((k : ℝ) + 1) ≠ 0 by positivity]
  have hm_pow : (m : ℝ) ^ (m - 1) = (m : ℝ) ^ m / (m : ℝ) := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    simp only [Nat.add_sub_cancel, pow_succ]
    field_simp [show ((k + 1 : ℕ) : ℝ) ≠ 0 by positivity]
  have hW_id : W =
      ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6)) *
      ((stirlingSeq m / stirlingSeq y) *
        Real.sqrt (t * ((1 - Real.exp (-δ)) / δ) / D) *
        Real.exp ((m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6))) := by
    have hlog_t : Real.log (t * Real.exp (-t) / (y : ℝ)) = Real.log t - t - Real.log (y : ℝ) := by
      rw [Real.log_div (mul_pos ht.1 (Real.exp_pos _)).ne' hy_pos.ne',
        Real.log_mul ht.1.ne' (Real.exp_pos _).ne', Real.log_exp]; ring
    have hlog_ty : Real.log (t / (y : ℝ)) = Real.log t - Real.log (y : ℝ) :=
      Real.log_div ht.1.ne' hy_pos.ne'
    have hqy : (y : ℝ) = (m : ℝ) * ((1 - δ) / (1 - Real.exp (-δ))) := by
      have h1 : t = 1 - δ := by dsimp only [δ]; ring
      rw [h1] at hq_id
      field_simp [h1e_pos.ne', hy_pos.ne', (show 1 - δ ≠ 0 by linarith)] at hq_id ⊢
      linarith
    have hLa : (-(m : ℝ) * Real.log (t * Real.exp (-t) / (y : ℝ)) - (m : ℝ) - (y : ℝ) * Real.log t +
          (y : ℝ) * Real.log (y : ℝ) - (y : ℝ)) +
        (Real.log (t / (y : ℝ)) + (3 / 2 : ℝ) * Real.log δ - (1 / 2 : ℝ) * Real.log D) =
        ((m : ℝ) * Real.log (y : ℝ)) + ((y : ℝ) * Real.log (y : ℝ) - (y : ℝ)) + (m : ℝ) +
        (m : ℝ) * (-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) +
        (Real.log (t / (y : ℝ)) + (3 / 2 : ℝ) * Real.log δ - (1 / 2 : ℝ) * Real.log D) := by
      rw [hlog_t]
      have h1 : t = 1 - δ := by dsimp only [δ]; ring
      rw [h1]
      have h2 : (m : ℝ) * Real.log (1 - δ) + (y : ℝ) * Real.log (1 - δ) =
          (m : ℝ) * (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ) := by
        conv_lhs => rw [hqy]
        ring
      linarith
    dsimp only [W]
    rw [hLa, Real.exp_add, Real.exp_add, Real.exp_add, Real.exp_add,
      Real.exp_nat_mul, Real.exp_log hy_pos, Real.exp_sub, Real.exp_nat_mul, Real.exp_log hy_pos]
    have hexp_a : Real.exp (Real.log (t / (y : ℝ)) + (3 / 2 : ℝ) * Real.log δ - (1 / 2 : ℝ) * Real.log D) =
        (t / (y : ℝ)) * δ ^ (3 / 2 : ℝ) / Real.sqrt D := by
      rw [Real.exp_sub, Real.exp_add, Real.exp_log (div_pos ht.1 hy_pos),
        show (3 / 2 : ℝ) * Real.log δ = Real.log δ * (3 / 2 : ℝ) by ring,
        show (1 / 2 : ℝ) * Real.log D = Real.log D * (1 / 2 : ℝ) by ring,
        ← Real.rpow_def_of_pos hδ_pos, ← Real.rpow_def_of_pos hD_pos, ← Real.sqrt_eq_rpow]
    rw [hexp_a, hGy, hm_pow, h_st_m, h_st_y, div_pow, div_pow]
    have hexp_m : Real.exp (m : ℝ) = (Real.exp 1) ^ m := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_y : Real.exp (y : ℝ) = (Real.exp 1) ^ y := by rw [← Real.exp_nat_mul, mul_one]
    have hexp_g : Real.exp ((m : ℝ) * (-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ))) =
        Real.exp (X / 6) * Real.exp ((m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6)) := by
      rw [← Real.exp_add]; congr 1; dsimp only [X]; ring
    rw [hexp_m, hexp_y, hexp_g]
    have hsq_my : Real.sqrt (2 * (m : ℝ)) / Real.sqrt (2 * (y : ℝ)) = Real.sqrt ((1 - Real.exp (-δ)) / t) := by
      rw [← Real.sqrt_div (by positivity), mul_div_mul_left _ _ (by norm_num : (2 : ℝ) ≠ 0), ← hq_id]
    have hsq_comb : Real.sqrt ((1 - Real.exp (-δ)) / t) * (t * δ ^ (3 / 2 : ℝ)) =
        δ ^ 2 * Real.sqrt (t * ((1 - Real.exp (-δ)) / δ)) := by
      have hδ32 : δ ^ (3 / 2 : ℝ) = δ * Real.sqrt δ := by
        rw [Real.sqrt_eq_rpow, ← Real.rpow_one_add' hδ_pos.le (by norm_num)]; norm_num
      rw [hδ32, Real.sqrt_div h1e_pos.le, Real.sqrt_mul ht.1.le, Real.sqrt_div h1e_pos.le]
      have hst_ne : Real.sqrt t ≠ 0 := (Real.sqrt_pos.mpr ht.1).ne'
      have hsδ_ne : Real.sqrt δ ≠ 0 := (Real.sqrt_pos.mpr hδ_pos).ne'
      field_simp
      rw [Real.sq_sqrt ht.1.le, Real.sq_sqrt hδ_pos.le]; ring
    have hsq_D : Real.sqrt (t * ((1 - Real.exp (-δ)) / δ) / D) =
        Real.sqrt (t * ((1 - Real.exp (-δ)) / δ)) / Real.sqrt D :=
      Real.sqrt_div (mul_nonneg ht.1.le (div_nonneg h1e_pos.le hδ_pos.le)) _
    rw [hsq_D]
    have hsty_pos : 0 < stirlingSeq y := stirlingSeq'_pos (y - 1) |>.trans_eq (by
      congr 1; omega)
    have hstm_pos : 0 < stirlingSeq m := stirlingSeq'_pos (m - 1) |>.trans_eq (by
      congr 1; omega)
    have hne_sy : stirlingSeq y ≠ 0 := hsty_pos.ne'
    have hne_sm : stirlingSeq m ≠ 0 := hstm_pos.ne'
    have hne_sq2m : Real.sqrt (2 * (m : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne_sq2y : Real.sqrt (2 * (y : ℝ)) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
    have hne_sqD : Real.sqrt D ≠ 0 := (Real.sqrt_pos.mpr hD_pos).ne'
    have hne_mm : (m : ℝ) ^ m ≠ 0 := pow_ne_zero _ hm_pos.ne'
    have hne_yy : (y : ℝ) ^ y ≠ 0 := pow_ne_zero _ hy_pos.ne'
    have hne_em : Real.exp 1 ^ m ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
    have hne_ey : Real.exp 1 ^ y ≠ 0 := pow_ne_zero _ (Real.exp_pos 1).ne'
    have hkey_sq : Real.sqrt (2 * (m : ℝ)) * (t * δ ^ (3 / 2 : ℝ)) =
        Real.sqrt (2 * (y : ℝ)) * (δ ^ 2 * Real.sqrt (t * ((1 - Real.exp (-δ)) / δ))) := by
      rw [← hsq_comb, ← hsq_my]
      field_simp
    dsimp only [X]
    field_simp
    rw [mul_comm (t * δ ^ (3 / 2 : ℝ)) (Real.sqrt (2 * (m : ℝ))), hkey_sq]
    ring
  have hfac1 : stirlingSeq m / stirlingSeq y ≤ 1 + e1 := by
    have hm_st := (hN_st m hm_ge_Nst).1
    have hy_st := (hN_st y hy_ge_Nst).2
    have hspi_pos : 0 < Real.sqrt Real.pi := Real.sqrt_pos.mpr Real.pi_pos
    have hsty_pos : 0 < stirlingSeq y := lt_of_lt_of_le (mul_pos (by linarith only [he2_lt]) hspi_pos) hy_st
    rw [div_le_iff₀ hsty_pos]
    have h1 : 1 + e2 ≤ (1 + e1) * (1 - e2) := by
      dsimp only [e2]
      have hsq : e1 ^ 2 ≤ e1 := by rw [sq]; exact mul_le_of_le_one_right he1_pos.le (by linarith only [he1_le])
      linarith only [he1_pos, he1_le, hsq, show (1 + e1) * (1 - e1 / 4) = 1 + 3 * e1 / 4 - e1 ^ 2 / 4 by ring]
    calc stirlingSeq m ≤ (1 + e2) * Real.sqrt Real.pi := hm_st
      _ ≤ ((1 + e1) * (1 - e2)) * Real.sqrt Real.pi := mul_le_mul_of_nonneg_right h1 hspi_pos.le
      _ = (1 + e1) * ((1 - e2) * Real.sqrt Real.pi) := by ring
      _ ≤ (1 + e1) * stirlingSeq y := mul_le_mul_of_nonneg_left hy_st (by linarith only [he1_pos])
  have hfac2 : Real.sqrt (t * ((1 - Real.exp (-δ)) / δ) / D) ≤ 1 + e1 := by
    have hnum : t * ((1 - Real.exp (-δ)) / δ) ≤ 1 := by
      have h1 : 1 - Real.exp (-δ) ≤ δ := by linarith only [Real.add_one_le_exp (-δ)]
      have h2 : (1 - Real.exp (-δ)) / δ ≤ 1 := (div_le_one hδ_pos).mpr h1
      exact mul_le_one₀ ht.2.le (div_nonneg h1e_pos.le hδ_pos.le) h2
    have hden : 1 - δ ≤ D := by
      dsimp only [D]
      have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδ_pos])
      have := mul_le_of_le_one_right hδ_pos.le this
      linarith only [this]
    have hrat : t * ((1 - Real.exp (-δ)) / δ) / D ≤ (1 + e1) ^ 2 := by
      calc t * ((1 - Real.exp (-δ)) / δ) / D ≤ 1 / (1 - δ) :=
            div_le_div₀ (by norm_num) hnum (by linarith only [hδ_lt1]) hden
        _ ≤ (1 + e1) ^ 2 := by
            rw [div_le_iff₀ (by linarith only [hδ_lt1])]
            have h1 : 1 - e1 / 2 ≤ 1 - δ := by linarith only [hδ_e1]
            have h2 : (1 + e1) ^ 2 * (1 - e1 / 2) ≤ (1 + e1) ^ 2 * (1 - δ) :=
              mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
            have h3 : 1 ≤ (1 + e1) ^ 2 * (1 - e1 / 2) := by
              have hsq : e1 ^ 2 ≤ e1 := by rw [sq]; exact mul_le_of_le_one_right he1_pos.le (by linarith only [he1_le])
              have hcb : e1 ^ 3 ≤ e1 := by
                have h2' : e1 ^ 2 * e1 ≤ e1 * 1 := mul_le_mul hsq (by linarith only [he1_le]) he1_pos.le he1_pos.le
                linarith only [h2', show e1 ^ 2 * e1 = e1 ^ 3 by ring]
              linarith only [he1_pos, hcb,
                show (1 + e1) ^ 2 * (1 - e1 / 2) = 1 + 3 * e1 / 2 - e1 ^ 3 / 2 by ring]
            linarith only [h2, h3]
    calc Real.sqrt (t * ((1 - Real.exp (-δ)) / δ) / D)
        ≤ Real.sqrt ((1 + e1) ^ 2) := Real.sqrt_le_sqrt hrat
      _ = 1 + e1 := Real.sqrt_sq (by linarith only [he1_pos])
  have hfac3 : Real.exp ((m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6)) ≤
      1 + e1 := by
    have hg := hg_upper hδ_pos hδ_quarter
    have harg : (m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6) ≤
        e1 / 2 := by
      have h1 : (m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6) ≤
          (m : ℝ) * (2 * δ ^ 3) :=
        mul_le_mul_of_nonneg_left (by linarith only [hg]) hm_pos.le
      have h2 : (m : ℝ) * (2 * δ ^ 3) = 2 * X * δ := by dsimp only [X]; ring
      have h3 : 2 * X * δ ≤ 2 * K_hi * (e1 / (4 * K_hi)) :=
        mul_le_mul (by linarith only [hX_hi]) hδ_Khi hδ_pos.le (by linarith only [hKhi_pos])
      have h4 : 2 * K_hi * (e1 / (4 * K_hi)) = e1 / 2 := by field_simp [hKhi_pos.ne']; ring
      linarith only [h1, h2, h3, h4]
    have hexp_bd : Real.exp (e1 / 2) ≤ 1 + e1 := by
      have hsub : 0 < 1 - e1 / 2 := by linarith only [he1_le]
      have hinv : 1 - e1 / 2 ≤ Real.exp (-(e1 / 2)) := by linarith only [Real.add_one_le_exp (-(e1 / 2))]
      have hle : Real.exp (e1 / 2) ≤ (1 - e1 / 2)⁻¹ := by
        rw [← inv_inv (Real.exp (e1 / 2)), ← Real.exp_neg]
        exact inv_anti₀ hsub hinv
      refine hle.trans ?_
      rw [inv_le_comm₀ hsub (by linarith only [he1_pos]), inv_le_iff_one_le_mul₀' (by linarith only [he1_pos])]
      have hsq : e1 ^ 2 ≤ e1 := by rw [sq]; exact mul_le_of_le_one_right he1_pos.le (by linarith only [he1_le])
      linarith only [he1_pos, hsq, show (1 - e1 / 2) * (1 + e1) = 1 + e1 / 2 - e1 ^ 2 / 2 by ring]
    exact (Real.exp_le_exp.mpr harg).trans hexp_bd
  rw [hW_id]
  have hprod : (stirlingSeq m / stirlingSeq y) *
      Real.sqrt (t * ((1 - Real.exp (-δ)) / δ) / D) *
      Real.exp ((m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6)) ≤
      1 + ε := by
    have hnn1 : 0 ≤ stirlingSeq m / stirlingSeq y := by
      have h1 := stirlingSeq'_pos (m - 1); rw [show m - 1 + 1 = m by omega] at h1
      have h2 := stirlingSeq'_pos (y - 1); rw [show y - 1 + 1 = y by omega] at h2
      positivity
    have h12 := mul_le_mul hfac1 hfac2 (Real.sqrt_nonneg _) (by linarith)
    have h123 := mul_le_mul h12 hfac3 (Real.exp_pos _).le (by positivity)
    exact h123.trans (by linarith [show (1 + e1) * (1 + e1) * (1 + e1) = (1 + e1) ^ 3 by ring])
  have hbase_nn : 0 ≤ ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6)) := by
    positivity
  calc ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6)) *
        ((stirlingSeq m / stirlingSeq y) *
          Real.sqrt (t * ((1 - Real.exp (-δ)) / δ) / D) *
          Real.exp ((m : ℝ) * ((-1 - δ - (1 + (1 - δ) / (1 - Real.exp (-δ))) * Real.log (1 - δ)) - δ ^ 2 / 6)))
      ≤ ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6)) * (1 + ε) :=
        mul_le_mul_of_nonneg_left hprod hbase_nn
    _ = (1 + ε) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6)) := by ring

theorem boundary_lower_glue
    {bR : ℕ → ℕ → ℝ} {A : ℕ → ℝ} {U_coeff : ℕ → ℕ → ℝ} {tOfQ : ℝ → ℝ} {Wfun : ℝ → ℝ → ℝ}
    {η c0 K_req : ℝ}
    (hη0 : 0 < η) (hη1 : η < 1 / 4) (hc0 : 0 < c0) (hc0_le : c0 ≤ 1)
    (ht_mem : ∀ {q : ℝ}, 0 < q → tOfQ q ∈ Set.Ioo (0 : ℝ) 1)
    (hq_eq : ∀ {q : ℝ}, 0 < q → (1 - Real.exp (tOfQ q - 1)) / tOfQ q = q)
    (hW_pos : ∀ m y : ℕ, 1 ≤ m → 1 ≤ y → 0 < Wfun m y)
    (hAnn : ∀ j, 0 ≤ A j)
    (hb_trunc : ∀ m y J : ℕ, 1 ≤ J → J < m →
      ∑ j ∈ Icc 1 J, (y : ℝ) ^ (m - j) * U_coeff j (m - j) ≤ bR m y)
    (hgauss : ∀ j : ℕ, 1 ≤ j → ∀ ε : ℝ, 0 < ε →
      ∀ᶠ m : ℕ in atTop,
        (1 - ε) * A j * (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
            Real.Gamma ((3 * (j : ℝ) - 1) / 2)) *
          ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) ≤
        U_coeff j (m - j))
    (hf_part : ∃ (L0 B : ℝ), 100 ≤ L0 ∧ 2 ≤ B ∧ ∀ L : ℝ, L0 ≤ L →
      ∀ J : ℕ, Nat.ceil (L + B * Real.sqrt L) + 2 ≤ J →
        (1 - η / 4) * (6 * L * Real.exp (L / 2)) ≤
          ∑ j ∈ Icc 1 J,
            2 * Real.sqrt Real.pi * A j *
              (Real.sqrt (3 * L) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
              Real.Gamma ((3 * (j : ℝ) - 1) / 2))
    (hW_up : ∀ K_lo K_hi ε : ℝ, 0 < K_lo → K_lo ≤ K_hi → 0 < ε →
      ∃ Y : ℕ, 1 ≤ Y ∧ ∀ m y : ℕ, Y ≤ y → 1 ≤ m →
        let X := (m : ℝ) * (1 - tOfQ ((m : ℝ) / (y : ℝ))) ^ 2
        K_lo ≤ X → X ≤ K_hi →
        Wfun (m : ℝ) (y : ℝ) ≤ (1 + ε) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
          (2 * X * Real.exp (X / 6))) :
    ∃ (K : ℝ) (Y : ℕ), K_req ≤ K ∧ 2 ≤ c0 * K ∧ 1 ≤ Y ∧
      ∀ m y : ℕ, Y ≤ y →
        let X := (m : ℝ) * (1 - tOfQ ((m : ℝ) / (y : ℝ))) ^ 2
        c0 * K ≤ X → X ≤ K →
        1 - η ≤ bR m y / Wfun (m : ℝ) (y : ℝ) := by
  obtain ⟨L0, B, hL0, hB, hf_lo⟩ := hf_part
  let K : ℝ := max K_req (3 * L0 / c0)
  have hK_req : K_req ≤ K := le_max_left _ _
  have hc0K_ge : 3 * L0 ≤ c0 * K := by
    have : 3 * L0 / c0 ≤ K := le_max_right _ _
    rw [mul_comm c0 K]; exact (div_le_iff₀ hc0).mp this
  have hc0K_ge2 : 2 ≤ c0 * K := by linarith
  have hc0K_pos : 0 < c0 * K := by linarith
  have hK_pos : 0 < K := by
    by_contra h; push_neg at h
    have : c0 * K ≤ 0 := mul_nonpos_of_nonneg_of_nonpos hc0.le h
    linarith
  have hc0K_le_K : c0 * K ≤ K := by nlinarith
  let J_max : ℕ := Nat.ceil (K / 3 + B * Real.sqrt (K / 3)) + 2
  have hJ_pos : 1 ≤ J_max := by dsimp only [J_max]; omega
  have hgauss_fin : ∀ j ∈ Icc 1 J_max, ∃ M : ℕ, ∀ m ≥ M,
      (1 - η / 8) * A j * (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
          Real.Gamma ((3 * (j : ℝ) - 1) / 2)) *
        ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) ≤
      U_coeff j (m - j) :=
    fun j hj => eventually_atTop.mp (hgauss j (Finset.mem_Icc.mp hj).1 (η / 8) (by linarith))
  choose M_of hM_of using hgauss_fin
  let M_gauss : ℕ := max (J_max + 2) ((Icc 1 J_max).attach.sup fun j => M_of j.1 j.2)
  obtain ⟨Y_W, hYW1, hW_bd⟩ := hW_up (c0 * K) K (η / 8) hc0K_pos hc0K_le_K (by linarith)
  let δ_req : ℝ := Real.sqrt (c0 * K / ((M_gauss : ℝ) + 1))
  have hδreq_pos : 0 < δ_req := Real.sqrt_pos.mpr (by positivity)
  let Y : ℕ := max Y_W (Nat.ceil (2 * K / δ_req ^ 3) + 1)
  refine ⟨K, Y, hK_req, hc0K_ge2, le_trans hYW1 (le_max_left _ _), fun m y hy => ?_⟩
  intro X hX_lo hX_hi
  have hy_YW : Y_W ≤ y := le_trans (le_max_left _ _) hy
  have hy1 : 1 ≤ y := le_trans hYW1 hy_YW
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr hy1
  have hm1 : 1 ≤ m := by
    by_contra hm0; push_neg at hm0
    have hm_eq : m = 0 := by omega
    subst hm_eq
    dsimp only [X] at hX_lo
    simp at hX_lo; linarith
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
  have hq_pos : 0 < (m : ℝ) / (y : ℝ) := div_pos hm_pos hy_pos
  have ht := ht_mem hq_pos
  set t := tOfQ ((m : ℝ) / (y : ℝ))
  set δ := 1 - t
  have hδ_pos : 0 < δ := by linarith [ht.2]
  have hδ_lt1 : δ < 1 := by linarith [ht.1]
  have hq_id : (1 - Real.exp (-δ)) / t = (m : ℝ) / (y : ℝ) := by
    have := hq_eq hq_pos
    rwa [show t - 1 = -δ by ring] at this
  have hexp_δ : δ / 2 ≤ 1 - Real.exp (-δ) := by
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
    have h3 : 1 - (1 + δ)⁻¹ = δ / (1 + δ) := by field_simp [show 1 + δ ≠ 0 by linarith]; ring
    have h4 : δ / 2 ≤ δ / (1 + δ) := div_le_div_of_nonneg_left hδ_pos.le (by linarith) (by linarith)
    linarith
  have hq_ge : δ / 2 ≤ (m : ℝ) / (y : ℝ) := by
    rw [← hq_id]
    calc δ / 2 ≤ (1 - Real.exp (-δ)) / 1 := by rw [div_one]; exact hexp_δ
      _ ≤ (1 - Real.exp (-δ)) / t := div_le_div_of_nonneg_left (by linarith) ht.1 ht.2.le
  have hδ_cube : δ ^ 3 ≤ 2 * K / (y : ℝ) := by
    have hm_ge : (y : ℝ) * δ / 2 ≤ (m : ℝ) := by
      have := (le_div_iff₀ hy_pos).mp hq_ge; linarith
    have hX_ge : (y : ℝ) * δ ^ 3 / 2 ≤ X := by
      dsimp only [X]
      calc (y : ℝ) * δ ^ 3 / 2 = ((y : ℝ) * δ / 2) * δ ^ 2 := by ring
        _ ≤ (m : ℝ) * δ ^ 2 := mul_le_mul_of_nonneg_right hm_ge (sq_nonneg δ)
    rw [le_div_iff₀ hy_pos]; linarith
  have hδ_le_req : δ ≤ δ_req := by
    have hy_ge : 2 * K / δ_req ^ 3 ≤ (y : ℝ) := by
      have h1 : Nat.ceil (2 * K / δ_req ^ 3) + 1 ≤ y := le_trans (le_max_right _ _) hy
      have h2 : (Nat.ceil (2 * K / δ_req ^ 3) : ℝ) ≤ (y : ℝ) := by
        exact_mod_cast (by omega : Nat.ceil (2 * K / δ_req ^ 3) ≤ y)
      exact (Nat.le_ceil _).trans h2
    have hcube : δ ^ 3 ≤ δ_req ^ 3 := by
      refine hδ_cube.trans ?_
      rw [div_le_iff₀ hy_pos]
      have := (div_le_iff₀ (pow_pos hδreq_pos 3)).mp hy_ge
      linarith
    by_contra hgt; push_neg at hgt
    have : δ_req ^ 3 < δ ^ 3 := pow_lt_pow_left₀ hgt hδreq_pos.le (by norm_num)
    linarith
  have hm_ge_M : M_gauss ≤ m := by
    have hδ_sq : δ ^ 2 ≤ c0 * K / ((M_gauss : ℝ) + 1) := by
      have h1 := pow_le_pow_left₀ hδ_pos.le hδ_le_req 2
      rwa [Real.sq_sqrt (by positivity)] at h1
    have hm_real : (M_gauss : ℝ) + 1 ≤ (m : ℝ) := by
      have h1 : c0 * K ≤ (m : ℝ) * (c0 * K / ((M_gauss : ℝ) + 1)) :=
        hX_lo.trans (mul_le_mul_of_nonneg_left hδ_sq hm_pos.le)
      have h2 : (1 : ℝ) ≤ (m : ℝ) / ((M_gauss : ℝ) + 1) := by
        rw [show (m : ℝ) * (c0 * K / ((M_gauss : ℝ) + 1)) =
          (c0 * K) * ((m : ℝ) / ((M_gauss : ℝ) + 1)) by ring] at h1
        exact le_of_mul_le_mul_left (by linarith) hc0K_pos
      exact (one_le_div (by positivity)).mp h2
    have : (M_gauss : ℝ) ≤ (m : ℝ) := by linarith
    exact_mod_cast this
  have hJ_lt_m : J_max < m := lt_of_lt_of_le (by omega) (le_trans (le_max_left _ _) hm_ge_M)
  have hq_ge_δ : δ ≤ (m : ℝ) / (y : ℝ) := by
    rw [← hq_id]
    rw [le_div_iff₀ ht.1]
    have h1 : 1 + δ ≤ Real.exp δ := by linarith [Real.add_one_le_exp δ]
    have h2 : Real.exp (-δ) ≤ (1 + δ)⁻¹ := by
      rw [Real.exp_neg]; exact inv_anti₀ (by linarith) h1
    have h3 : (1 + δ)⁻¹ ≤ 1 - δ + δ ^ 2 := by
      rw [inv_le_iff_one_le_mul₀' (by linarith)]
      have : (1 + δ) * (1 - δ + δ ^ 2) = 1 + δ ^ 3 := by ring
      have : 0 ≤ δ ^ 3 := pow_nonneg hδ_pos.le 3
      linarith
    have : δ * t = δ - δ ^ 2 := by dsimp only [δ]; ring
    linarith
  have hm32_ge : Real.sqrt X ≤ (m : ℝ) ^ (3 / 2 : ℝ) / (y : ℝ) := by
    have hsq : X ≤ ((m : ℝ) ^ (3 / 2 : ℝ) / (y : ℝ)) ^ 2 := by
      rw [div_pow, ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
      norm_num
      have h1 : δ ^ 2 ≤ ((m : ℝ) / (y : ℝ)) ^ 2 := pow_le_pow_left₀ hδ_pos.le hq_ge_δ 2
      rw [div_pow] at h1
      dsimp only [X]
      calc (m : ℝ) * δ ^ 2 ≤ (m : ℝ) * ((m : ℝ) ^ 2 / (y : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left h1 hm_pos.le
        _ = (m : ℝ) ^ 3 / (y : ℝ) ^ 2 := by ring
    calc Real.sqrt X ≤ Real.sqrt (((m : ℝ) ^ (3 / 2 : ℝ) / (y : ℝ)) ^ 2) := Real.sqrt_le_sqrt hsq
      _ = (m : ℝ) ^ (3 / 2 : ℝ) / (y : ℝ) := Real.sqrt_sq (by positivity)
  have hb_lo1 : (1 - η / 8) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
      (∑ j ∈ Icc 1 J_max,
        2 * Real.sqrt Real.pi * A j * (Real.sqrt X / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
          Real.Gamma ((3 * (j : ℝ) - 1) / 2)) ≤ bR m y := by
    refine le_trans ?_ (hb_trunc m y J_max hJ_pos hJ_lt_m)
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum; intro j hj
    have hj' := Finset.mem_Icc.mp hj
    have hm_j : M_of j hj ≤ m := by
      have hsup : M_of j hj ≤ (Icc 1 J_max).attach.sup (fun x => M_of x.1 x.2) :=
        Finset.le_sup (f := fun x : {x // x ∈ Icc 1 J_max} => M_of x.1 x.2) (Finset.mem_attach _ ⟨j, hj⟩)
      exact le_trans hsup (le_trans (le_max_right _ _) hm_ge_M)
    have hgj := hM_of j hj m hm_j
    have hmul_j := mul_le_mul_of_nonneg_left hgj (pow_nonneg hy_pos.le (m - j))
    refine le_trans ?_ hmul_j
    have hy_split : (y : ℝ) ^ (m - j) = (y : ℝ) ^ m / (y : ℝ) ^ j := by
      have hj_le : j ≤ m := by omega
      rw [eq_div_iff (pow_ne_zero j hy_pos.ne'), ← pow_add, Nat.sub_add_cancel hj_le]
    have hm_rpow : (m : ℝ) ^ (3 * (j : ℝ) / 2) = ((m : ℝ) ^ (3 / 2 : ℝ)) ^ j := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]; congr 1; ring
    have hpow_le : (Real.sqrt X / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j ≤
        ((m : ℝ) ^ (3 / 2 : ℝ) / (y : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j := by
      gcongr
    have hG_pos : 0 < Real.Gamma ((3 * (j : ℝ) - 1) / 2) :=
      Real.Gamma_pos_of_pos (by have : (1 : ℝ) ≤ (j : ℝ) := Nat.one_le_cast.mpr hj'.1; linarith)
    have hrewrite : (y : ℝ) ^ (m - j) *
        ((1 - η / 8) * A j * (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
            Real.Gamma ((3 * (j : ℝ) - 1) / 2)) *
          ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2)) =
        (1 - η / 8) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
          (2 * Real.sqrt Real.pi * A j *
            (((m : ℝ) ^ (3 / 2 : ℝ) / (y : ℝ) / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j) /
            Real.Gamma ((3 * (j : ℝ) - 1) / 2)) := by
      rw [hy_split, hm_rpow, div_pow, div_pow, div_pow, one_pow]
      ring
    rw [hrewrite]
    have h1 : 0 ≤ (1 - η / 8) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m := by
      have : 0 ≤ 1 - η / 8 := by linarith
      positivity
    have h2 : 0 ≤ 2 * Real.sqrt Real.pi * A j := mul_nonneg (by positivity) (hAnn j)
    gcongr
  have hL_ge : L0 ≤ X / 3 := by linarith
  have hJ_ge : Nat.ceil (X / 3 + B * Real.sqrt (X / 3)) + 2 ≤ J_max := by
    dsimp only [J_max]
    have hle : X / 3 + B * Real.sqrt (X / 3) ≤ K / 3 + B * Real.sqrt (K / 3) := by
      have hsq : Real.sqrt (X / 3) ≤ Real.sqrt (K / 3) := Real.sqrt_le_sqrt (by linarith)
      nlinarith
    have := Nat.ceil_mono hle
    omega
  have hf_X := hf_lo (X / 3) hL_ge J_max hJ_ge
  rw [show 3 * (X / 3) = X by ring, show 6 * (X / 3) = 2 * X by ring,
    show (X / 3) / 2 = X / 6 by ring] at hf_X
  have hb_lo2 : (1 - η / 8) * (1 - η / 4) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
      (2 * X * Real.exp (X / 6)) ≤ bR m y := by
    refine le_trans ?_ hb_lo1
    have h1 : 0 ≤ (1 - η / 8) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m := by
      have : 0 ≤ 1 - η / 8 := by linarith
      positivity
    have := mul_le_mul_of_nonneg_left hf_X h1
    linarith [show (1 - η / 8) * (1 - η / 4) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
        (2 * X * Real.exp (X / 6)) =
      ((1 - η / 8) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m) *
        ((1 - η / 4) * (2 * X * Real.exp (X / 6))) by ring]
  have hW_u := hW_bd m y hy_YW hm1 hX_lo hX_hi
  have hWp : 0 < Wfun (m : ℝ) (y : ℝ) := hW_pos m y hm1 hy1
  rw [le_div_iff₀ hWp]
  have hconst : (1 - η) * (1 + η / 8) ≤ (1 - η / 8) * (1 - η / 4) := by nlinarith
  have hbase_nn : 0 ≤ ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6)) := by
    positivity
  calc (1 - η) * Wfun (m : ℝ) (y : ℝ)
      ≤ (1 - η) * ((1 + η / 8) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
          (2 * X * Real.exp (X / 6))) :=
        mul_le_mul_of_nonneg_left hW_u (by linarith)
    _ = ((1 - η) * (1 + η / 8)) *
          (((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6))) := by ring
    _ ≤ ((1 - η / 8) * (1 - η / 4)) *
          (((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m * (2 * X * Real.exp (X / 6))) :=
        mul_le_mul_of_nonneg_right hconst hbase_nn
    _ = (1 - η / 8) * (1 - η / 4) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
          (2 * X * Real.exp (X / 6)) := by ring
    _ ≤ bR m y := hb_lo2

lemma Bfun_exact_cancellation {m y t : ℝ}
    (hm : 0 < m) (hy : 0 < y) (ht0 : 0 < t) (ht1 : t < 1)
    (hq : (1 - Real.exp (t - 1)) / t = m / y) :
    let q := m / y
    let δ := 1 - t
    let D := 1 - δ * Real.exp (-δ)
    let c0 := (t ^ 2 * q / (y * D)) * (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / y +
      t * Real.exp (-δ) / (2 * y * D)
    let c1 := (t ^ 2 / (y * D)) * (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - t / (y * D)
    let c2 := t * δ / (2 * y * D)
    c0 + c1 / δ + c2 / δ ^ 3 + t / (y * δ ^ 2) = 0 := by
  intro q δ D c0 c1 c2
  have hδ : 0 < δ := by linarith
  have hD : 0 < D := by
    dsimp only [D]
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    nlinarith
  have hqt : q * t = 1 - Real.exp (-δ) := by
    have h1 : t - 1 = -δ := by dsimp only [δ]; ring
    rw [h1] at hq
    dsimp only [q]
    field_simp [ht0.ne'] at hq ⊢; linarith
  have h1d : t = 1 - δ := by dsimp only [δ]; ring
  dsimp only [c0, c1, c2]
  field_simp [hy.ne', ht0.ne', hδ.ne', hD.ne']
  have hD_def : D = 1 - δ * Real.exp (-δ) := rfl
  rw [mul_zero]
  have hre : δ * (t * q * (D * (2 * δ - t * 3) - t ^ 2 * δ * Real.exp (-δ)) - D ^ 2 * 2 * δ +
        t * D * δ * Real.exp (-δ)) +
      t * (D * (2 * δ - t * 3) - t ^ 2 * δ * Real.exp (-δ) - D * 2 * δ) +
      t * D + t * D ^ 2 * 2 =
      δ * ((q * t) * (D * (2 * δ - t * 3) - t ^ 2 * δ * Real.exp (-δ)) - D ^ 2 * 2 * δ +
        t * D * δ * Real.exp (-δ)) +
      t * (D * (2 * δ - t * 3) - t ^ 2 * δ * Real.exp (-δ) - D * 2 * δ) +
      t * D + t * D ^ 2 * 2 := by ring
  rw [hre, hqt, h1d, hD_def]
  ring

set_option maxHeartbeats 800000 in

theorem local_lower_glue
    {bR : ℕ → ℕ → ℝ} {T_coeff Astar_num : ℕ → ℝ}
    {Qpoly Rpoly : ℕ → Polynomial ℝ}
    {tOfQ : ℝ → ℝ} {Bfun epsFun : ℝ → ℝ → ℝ → ℝ}
    {W2 h2 : ℝ → ℝ → ℝ}
    (hT0 : T_coeff 0 = 0)
    (hTnn : ∀ n, 0 ≤ T_coeff n)
    (hA0 : Astar_num 0 = 0)
    (hAnn : ∀ n, 0 ≤ Astar_num n)
    (ht_mem : ∀ {q : ℝ}, 0 < q → tOfQ q ∈ Set.Ioo (0 : ℝ) 1)
    (hq_eq : ∀ {q : ℝ}, 0 < q → (1 - Real.exp (tOfQ q - 1)) / tOfQ q = q)
    (hh2_eq : ∀ {m y : ℝ}, 0 < m → 0 < y →
      h2 m y = tOfQ (m / y) * Real.exp (-tOfQ (m / y)) / y)
    (hW_rat : ∀ {m y s : ℝ}, 0 < m → 0 < y → s < m →
      W2 (m - s) (y + 1) / W2 m y =
        (h2 m y ^ s / tOfQ (m / y)) * Real.exp (Bfun m y s + epsFun m y s))
    (hB_def : ∀ m y s : ℝ,
      let q := m / y
      let t := tOfQ q
      let δ := 1 - t
      let D := 1 - δ * Real.exp (-δ)
      Bfun m y s =
        (t ^ 2 * (s + q) / (y * D)) * (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / y +
        (t / (2 * y * D)) * (δ * s ^ 2 - 2 * s + Real.exp (-δ)))
    (hB_bd : ∀ {m y s : ℝ}, 0 < m → 0 < y → 1 ≤ s →
      let δ := 1 - tOfQ (m / y)
      |Bfun m y s| ≤ 32 * (s * δ ^ 2 + (s * δ ^ 2) ^ 2) / (m * δ ^ 2))
    (heps_bd : ∀ {m y s : ℝ}, 0 < m → 1 ≤ y → 1 ≤ s → s ≤ m / 2 →
      let δ := 1 - tOfQ (m / y)
      |epsFun m y s| ≤ 1300 * ((s * δ ^ 2) ^ 2 + (s * δ ^ 2) ^ 3) / (m * δ ^ 2) ^ 2)
    (hb_deg01 : ∀ s y : ℕ, 1 ≤ s →
      T_coeff s * (y : ℝ) ^ s + Astar_num s * (y : ℝ) ^ (s - 1) ≤ bR s y)
    (hT_eval : ∀ t : ℝ, 0 < t → t < 1 →
      ∑' n : ℕ, T_coeff n * (t * Real.exp (-t)) ^ n = t)
    (hT_sum : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 →
      Summable (fun n : ℕ => (n : ℝ) ^ k * T_coeff n * (t * Real.exp (-t)) ^ n))
    (hA_sum : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 →
      Summable (fun n : ℕ => (n : ℝ) ^ k * Astar_num n * (t * Real.exp (-t)) ^ n))
    (hmom_Q : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 →
      ∑' n : ℕ, (n : ℝ) ^ (k + 1) * T_coeff n * (t * Real.exp (-t)) ^ n =
        (Qpoly k).eval t / (1 - t) ^ (2 * k + 1))
    (hmom_R : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 →
      ∑' n : ℕ, (n : ℝ) ^ k * Astar_num n * (t * Real.exp (-t)) ^ n =
        (Rpoly k).eval t / (1 - t) ^ (2 * k + 2))
    (hQ0 : Qpoly 0 = Polynomial.X)
    (hQ1 : Qpoly 1 = Polynomial.X)
    (hR0 : Rpoly 0 = Polynomial.X ^ 2)
    (hQ_le : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 → (Qpoly k).eval t ≤ t * (Qpoly k).eval 1)
    (hR_le : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 → (Rpoly k).eval t ≤ t ^ 2 * (Rpoly k).eval 1)
    (hQ_nn : ∀ k : ℕ, 0 ≤ (Qpoly k).eval 1)
    (hR_nn : ∀ k : ℕ, 0 ≤ (Rpoly k).eval 1) :
    ∃ (C1 X0 : ℝ), 0 < C1 ∧ 100 ≤ X0 ∧
      ∀ m y : ℕ, 2 ≤ m → 1 ≤ y → X0 ≤ (m : ℝ) * (1 - tOfQ ((m : ℝ) / (y : ℝ))) ^ 2 →
        let δ := 1 - tOfQ ((m : ℝ) / (y : ℝ))
        let X := (m : ℝ) * δ ^ 2
        ∃ S : Finset ℕ, S ⊆ Icc 1 ((m - 2) / 2) ∧
          1 - C1 * δ / X ^ 2 ≤
            ∑ s ∈ S, bR s y * W2 ((m - s : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) / W2 (m : ℝ) (y : ℝ) ∧
          (1 / 4 : ℝ) * δ ≤
            ∑ s ∈ S, (bR s y * W2 ((m - s : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) / W2 (m : ℝ) (y : ℝ)) *
              ((s : ℝ) * δ ^ 2) := by
  let C1 : ℝ :=
    (Qpoly 19).eval 1 + (Rpoly 20).eval 1 +
    32 * ((Qpoly 10).eval 1 + (Qpoly 11).eval 1) +
    32 * ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) +
    1300 * ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1) + 1
  let X0 : ℝ := max (10 ^ 7 : ℝ) (2 * (Qpoly 10).eval 1 + 100)
  have hC1_pos : 0 < C1 := by
    dsimp only [C1]
    have := hQ_nn 19; have := hR_nn 20; have := hQ_nn 10; have := hQ_nn 11
    have := hR_nn 1; have := hR_nn 2; have := hQ_nn 1; have := hQ_nn 2; have := hR_nn 3
    linarith
  have hX0_ge : 100 ≤ X0 := le_trans (by norm_num) (le_max_left _ _)
  refine ⟨C1, X0, hC1_pos, hX0_ge, fun m y hm2 hy1 hX_ge => ?_⟩
  intro δ X
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_pos : (0 : ℝ) < (y : ℝ) := Nat.cast_pos.mpr (by omega)
  have hy_ge1 : (1 : ℝ) ≤ (y : ℝ) := by exact_mod_cast hy1
  have hq_pos : 0 < (m : ℝ) / (y : ℝ) := div_pos hm_pos hy_pos
  have ht := ht_mem hq_pos
  let t : ℝ := tOfQ ((m : ℝ) / (y : ℝ))
  let z : ℝ := t * Real.exp (-t)
  have hδ_pos : 0 < δ := by dsimp only [δ]; linarith [ht.2]
  have hδ_lt1 : δ < 1 := by dsimp only [δ]; linarith [ht.1]
  have hX_ge6 : (10 ^ 7 : ℝ) ≤ X := le_trans (le_max_left _ _) hX_ge
  have hX_pos : 0 < X := by linarith
  have hm_ge_X : X ≤ (m : ℝ) := by
    have : δ ^ 2 ≤ 1 := by nlinarith
    dsimp only [X]; nlinarith
  let S : Finset ℕ := (Icc 1 ((m - 2) / 2)).filter (fun s => (s : ℝ) * δ ^ 2 ≤ X ^ ((1 : ℝ) / 10))
  have hS_sub : S ⊆ Icc 1 ((m - 2) / 2) := Finset.filter_subset _ _
  have hX10_le : X ^ ((1 : ℝ) / 10) ≤ X / 4 := by
    have hpow : X ≤ (X / 4) ^ 10 := by
      have h1 : (4 : ℝ) ^ 10 ≤ X ^ 9 := by
        calc (4 : ℝ) ^ 10 ≤ (10 ^ 7 : ℝ) := by norm_num
          _ ≤ X := hX_ge6
          _ = X ^ 1 := (pow_one X).symm
          _ ≤ X ^ 9 := pow_le_pow_right₀ (by linarith only [hX_ge6]) (by norm_num)
      rw [div_pow, le_div_iff₀ (by positivity)]
      calc X * 4 ^ 10 ≤ X * X ^ 9 := mul_le_mul_of_nonneg_left h1 hX_pos.le
        _ = X ^ 10 := by ring
    have h10 := Real.rpow_le_rpow hX_pos.le hpow (by norm_num : (0 : ℝ) ≤ 1 / 10)
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at h10
    rwa [show ((10 : ℕ) : ℝ) * (1 / 10 : ℝ) = 1 by norm_num, Real.rpow_one] at h10
  have hnotS_gt : ∀ s : ℕ, 1 ≤ s → s ∉ S → X ^ ((1 : ℝ) / 10) < (s : ℝ) * δ ^ 2 := by
    intro s hs hns
    by_contra hle; push_neg at hle
    apply hns
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_Icc.mpr ⟨hs, ?_⟩, hle⟩
    have hs_real : (s : ℝ) ≤ (m : ℝ) / 4 := by
      have h1 : (s : ℝ) * δ ^ 2 ≤ (m : ℝ) * δ ^ 2 / 4 := hle.trans hX10_le
      have h2 : (m : ℝ) * δ ^ 2 / 4 = ((m : ℝ) / 4) * δ ^ 2 := by ring
      rw [h2] at h1
      exact le_of_mul_le_mul_right h1 (sq_pos_of_pos hδ_pos)
    have h4s : 4 * s ≤ m := by
      have : (4 * s : ℝ) ≤ (m : ℝ) := by linarith only [hs_real]
      exact_mod_cast this
    have hm4 : 4 ≤ m := by
      have : (4 : ℝ) ≤ (m : ℝ) := by linarith only [hm_ge_X, hX_ge6]
      exact_mod_cast this
    omega
  have hz_nn : 0 ≤ z := mul_nonneg ht.1.le (Real.exp_pos _).le
  let pT : ℕ → ℝ := fun s => T_coeff s * z ^ s / t
  let pA : ℕ → ℝ := fun s => Astar_num s * z ^ s / ((y : ℝ) * t)
  have hpT_nn : ∀ s, 0 ≤ pT s := fun s => div_nonneg (mul_nonneg (hTnn s) (pow_nonneg hz_nn s)) ht.1.le
  have hpA_nn : ∀ s, 0 ≤ pA s := fun s => div_nonneg (mul_nonneg (hAnn s) (pow_nonneg hz_nn s)) (mul_nonneg hy_pos.le ht.1.le)
  have hpT0 : pT 0 = 0 := by simp [pT, hT0]
  have hpA0 : pA 0 = 0 := by simp [pA, hA0]
  have hty_le : t / (y : ℝ) ≤ δ ^ 3 / X := by
    have hq_id := hq_eq hq_pos
    rw [show t - 1 = -δ by dsimp only [δ, t]; ring] at hq_id
    have h1e_le : 1 - Real.exp (-δ) ≤ δ := by linarith only [Real.add_one_le_exp (-δ)]
    have hty_eq : t / (y : ℝ) = (1 - Real.exp (-δ)) / (m : ℝ) := by
      field_simp [ht.1.ne', hy_pos.ne', hm_pos.ne'] at hq_id ⊢; linarith only [hq_id]
    rw [hty_eq]
    calc (1 - Real.exp (-δ)) / (m : ℝ) ≤ δ / (m : ℝ) := div_le_div_of_nonneg_right h1e_le hm_pos.le
      _ = δ ^ 3 / X := by dsimp only [X]; field_simp [hm_pos.ne', hδ_pos.ne']
  have hpT_mom_sum : ∀ k : ℕ, Summable (fun s : ℕ => pT s * ((s : ℝ) * δ ^ 2) ^ k) := fun k => by
    have h1 := ((hT_sum k t ht.1 ht.2).mul_right (δ ^ (2 * k) / t))
    refine h1.congr fun s => ?_
    dsimp only [pT, z]; rw [mul_pow (s : ℝ), ← pow_mul]; ring
  have hpA_mom_sum : ∀ k : ℕ, Summable (fun s : ℕ => pA s * ((s : ℝ) * δ ^ 2) ^ k) := fun k => by
    have h1 := ((hA_sum k t ht.1 ht.2).mul_right (δ ^ (2 * k) / ((y : ℝ) * t)))
    refine h1.congr fun s => ?_
    dsimp only [pA, z]; rw [mul_pow (s : ℝ), ← pow_mul]; ring
  have hpT_mom_bd : ∀ k : ℕ, 1 ≤ k →
      ∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ k ≤ δ * (Qpoly (k - 1)).eval 1 := fun k hk => by
    obtain ⟨j, rfl⟩ : ∃ j, k = j + 1 := ⟨k - 1, by omega⟩
    simp only [Nat.add_sub_cancel]
    have heq : (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ (j + 1)) =
        (δ ^ (2 * j + 2) / t) * ∑' s : ℕ, (s : ℝ) ^ (j + 1) * T_coeff s * z ^ s := by
      rw [← tsum_mul_left]; congr 1; ext s
      dsimp only [pT, z]; rw [mul_pow (s : ℝ), ← pow_mul]; ring
    rw [heq, hmom_Q j t ht.1 ht.2]
    have h1 : (δ ^ (2 * j + 2) / t) * ((Qpoly j).eval t / δ ^ (2 * j + 1)) =
        δ * ((Qpoly j).eval t / t) := by
      have : 2 * j + 2 = (2 * j + 1) + 1 := by omega
      rw [this, pow_succ]; field_simp [ht.1.ne', hδ_pos.ne']
    rw [show 1 - t = δ from rfl, h1]
    have hle := (div_le_iff₀ ht.1).mpr ((hQ_le j t ht.1 ht.2).trans_eq (mul_comm _ _))
    exact mul_le_mul_of_nonneg_left hle hδ_pos.le
  have hpA_mom_bd : ∀ k : ℕ,
      ∑' s : ℕ, pA s * ((s : ℝ) * δ ^ 2) ^ k ≤ (δ / X) * (Rpoly k).eval 1 := fun k => by
    have heq : (∑' s : ℕ, pA s * ((s : ℝ) * δ ^ 2) ^ k) =
        (δ ^ (2 * k) / ((y : ℝ) * t)) * ∑' s : ℕ, (s : ℝ) ^ k * Astar_num s * z ^ s := by
      rw [← tsum_mul_left]; congr 1; ext s
      dsimp only [pA, z]; rw [mul_pow (s : ℝ), ← pow_mul]; ring
    rw [heq, hmom_R k t ht.1 ht.2]
    have h1 : (δ ^ (2 * k) / ((y : ℝ) * t)) * ((Rpoly k).eval t / δ ^ (2 * k + 2)) =
        (t / (y : ℝ) / δ ^ 2) * ((Rpoly k).eval t / t ^ 2) := by
      rw [pow_add]; field_simp [ht.1.ne', hy_pos.ne', hδ_pos.ne']
    rw [show 1 - t = δ from rfl, h1]
    have hty2 : t / (y : ℝ) / δ ^ 2 ≤ δ / X := by
      calc t / (y : ℝ) / δ ^ 2 ≤ (δ ^ 3 / X) / δ ^ 2 := div_le_div_of_nonneg_right hty_le (sq_nonneg δ)
        _ = δ / X := by field_simp [hδ_pos.ne', hX_pos.ne']
    have hR2 : (Rpoly k).eval t / t ^ 2 ≤ (Rpoly k).eval 1 :=
      (div_le_iff₀ (sq_pos_of_pos ht.1)).mpr ((hR_le k t ht.1 ht.2).trans_eq (mul_comm _ _))
    have hR_t_nn : 0 ≤ (Rpoly k).eval t / t ^ 2 := by
      have hts_nn : 0 ≤ ∑' s : ℕ, (s : ℝ) ^ k * Astar_num s * z ^ s :=
        tsum_nonneg fun s => mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg s) k) (hAnn s)) (pow_nonneg hz_nn s)
      rw [hmom_R k t ht.1 ht.2] at hts_nn
      have hRt_nn : 0 ≤ (Rpoly k).eval t :=
        nonneg_of_mul_nonneg_left (by rwa [div_eq_mul_inv] at hts_nn) (inv_pos.mpr (pow_pos hδ_pos _))
      exact div_nonneg hRt_nn (sq_nonneg t)
    exact mul_le_mul hty2 hR2 hR_t_nn (by positivity)
  have hterm_exp : ∀ s ∈ S,
      (pT s + pA s) * Real.exp (Bfun (m : ℝ) (y : ℝ) (s : ℝ) + epsFun (m : ℝ) (y : ℝ) (s : ℝ)) ≤
        bR s y * W2 ((m - s : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) / W2 (m : ℝ) (y : ℝ) := fun s hs => by
    have hs' := Finset.mem_Icc.mp (hS_sub hs)
    have hsm : (s : ℝ) < (m : ℝ) := by exact_mod_cast (by omega : s < m)
    have hcast_m : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
    have hcast_y : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; rfl
    rw [mul_div_assoc, hcast_m, hcast_y, hW_rat hm_pos hy_pos hsm, hh2_eq hm_pos hy_pos]
    have hpow_eq : (z / (y : ℝ)) ^ (s : ℝ) / t = z ^ s / ((y : ℝ) ^ s * t) := by
      rw [Real.rpow_natCast, div_pow]; field_simp [hy_pos.ne', ht.1.ne']
    rw [show tOfQ ((m : ℝ) / (y : ℝ)) * Real.exp (-tOfQ ((m : ℝ) / (y : ℝ))) = z from rfl, hpow_eq]
    have hdeg := hb_deg01 s y hs'.1
    have hfac_nn : 0 ≤ (z ^ s / ((y : ℝ) ^ s * t)) *
        Real.exp (Bfun (m : ℝ) (y : ℝ) (s : ℝ) + epsFun (m : ℝ) (y : ℝ) (s : ℝ)) :=
      mul_nonneg (div_nonneg (pow_nonneg hz_nn s) (mul_nonneg (pow_nonneg hy_pos.le s) ht.1.le)) (Real.exp_pos _).le
    have hmul := mul_le_mul_of_nonneg_right hdeg hfac_nn
    refine le_trans (le_of_eq ?_) hmul
    have hy_sub : (y : ℝ) ^ (s - 1) / (y : ℝ) ^ s = ((y : ℝ))⁻¹ := by
      obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
      simp only [Nat.add_sub_cancel, pow_succ]
      field_simp [hy_pos.ne']
    dsimp only [pT, pA]
    rw [← mul_assoc]
    congr 1
    have h1 : (T_coeff s * (y : ℝ) ^ s + Astar_num s * (y : ℝ) ^ (s - 1)) * (z ^ s / ((y : ℝ) ^ s * t)) =
        T_coeff s * z ^ s / t + Astar_num s * ((y : ℝ) ^ (s - 1) / (y : ℝ) ^ s) * (z ^ s / t) := by
      field_simp [hy_pos.ne', ht.1.ne']
    rw [h1, hy_sub]; field_simp [hy_pos.ne', ht.1.ne']
  let D : ℝ := 1 - δ * Real.exp (-δ)
  have hD_pos : 0 < D := by
    dsimp only [D]
    have : Real.exp (-δ) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith only [hδ_pos])
    have := mul_le_of_le_one_right hδ_pos.le this
    linarith only [this, hδ_lt1]
  let c0 : ℝ := (t ^ 2 * ((m : ℝ) / (y : ℝ)) / ((y : ℝ) * D)) *
      (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / (y : ℝ) +
      t * Real.exp (-δ) / (2 * (y : ℝ) * D)
  let c1 : ℝ := (t ^ 2 / ((y : ℝ) * D)) *
      (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) -
      t / ((y : ℝ) * D)
  let c2 : ℝ := t * δ / (2 * (y : ℝ) * D)
  have hB_poly : ∀ s : ℝ, Bfun (m : ℝ) (y : ℝ) s = c0 + c1 * s + c2 * s ^ 2 := fun s => by
    rw [hB_def]; dsimp only [c0, c1, c2]
    change (t ^ 2 * (s + (m : ℝ) / (y : ℝ)) / ((y : ℝ) * D)) *
        (1 / t - 3 / (2 * δ) - t * Real.exp (-δ) / (2 * D)) - 1 / (y : ℝ) +
        (t / (2 * (y : ℝ) * D)) * (δ * s ^ 2 - 2 * s + Real.exp (-δ)) = _
    field_simp [hy_pos.ne', ht.1.ne', hδ_pos.ne', hD_pos.ne']
    ring
  have hpT_sum0 : Summable pT := by
    have := (hT_sum 0 t ht.1 ht.2).mul_right t⁻¹
    refine this.congr fun s => by dsimp only [pT, z]; simp [div_eq_mul_inv]
  have hpT_sum1 : Summable (fun s : ℕ => (s : ℝ) * pT s) := by
    have := (hT_sum 1 t ht.1 ht.2).mul_right t⁻¹
    refine this.congr fun s => by dsimp only [pT, z]; simp [div_eq_mul_inv]; ring
  have hpT_sum2 : Summable (fun s : ℕ => (s : ℝ) ^ 2 * pT s) := by
    have := (hT_sum 2 t ht.1 ht.2).mul_right t⁻¹
    refine this.congr fun s => by dsimp only [pT, z]; simp [div_eq_mul_inv]; ring
  have hpA_sum0 : Summable pA := by
    have := (hA_sum 0 t ht.1 ht.2).mul_right ((y : ℝ) * t)⁻¹
    refine this.congr fun s => by dsimp only [pA, z]; simp [div_eq_mul_inv]
  have hpT_tsum0 : ∑' s : ℕ, pT s = 1 := by
    dsimp only [pT, z]
    rw [tsum_div_const, hT_eval t ht.1 ht.2, div_self ht.1.ne']
  have hpT_tsum1 : ∑' s : ℕ, (s : ℝ) * pT s = 1 / δ := by
    have heq : (fun s : ℕ => (s : ℝ) * pT s) = fun s : ℕ => ((s : ℝ) ^ 1 * T_coeff s * z ^ s) / t := by
      ext s; dsimp only [pT, z]; ring
    rw [heq, tsum_div_const, hmom_Q 0 t ht.1 ht.2, hQ0]
    simp only [Polynomial.eval_X, mul_zero, zero_add, pow_one]
    rw [show 1 - t = δ from rfl, div_div, mul_comm δ t, ← div_div, div_self ht.1.ne']
  have hpT_tsum2 : ∑' s : ℕ, (s : ℝ) ^ 2 * pT s = 1 / δ ^ 3 := by
    have heq : (fun s : ℕ => (s : ℝ) ^ 2 * pT s) = fun s : ℕ => ((s : ℝ) ^ 2 * T_coeff s * z ^ s) / t := by
      ext s; dsimp only [pT, z]; ring
    rw [heq, tsum_div_const, hmom_Q 1 t ht.1 ht.2, hQ1]
    simp only [Polynomial.eval_X]
    rw [show 2 * 1 + 1 = 3 by norm_num, show 1 - t = δ from rfl, div_div, mul_comm (δ ^ 3) t, ← div_div, div_self ht.1.ne']
  have hpA_tsum0 : ∑' s : ℕ, pA s = t / ((y : ℝ) * δ ^ 2) := by
    have heq : pA = fun s : ℕ => ((s : ℝ) ^ 0 * Astar_num s * z ^ s) / ((y : ℝ) * t) := by
      ext s; dsimp only [pA, z]; simp
    rw [heq, tsum_div_const, hmom_R 0 t ht.1 ht.2, hR0]
    simp only [Polynomial.eval_pow, Polynomial.eval_X, mul_zero, zero_add]
    rw [show 1 - t = δ from rfl]
    field_simp [ht.1.ne', hy_pos.ne', hδ_pos.ne']
  have hpT_B_sum : Summable (fun s : ℕ => pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) := by
    have h1 := ((hpT_sum0.mul_left c0).add (hpT_sum1.mul_left c1)).add (hpT_sum2.mul_left c2)
    refine h1.congr fun s => ?_
    rw [hB_poly (s : ℝ)]; ring
  have hfull_sum : Summable (fun s : ℕ => pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) :=
    (hpT_sum0.add hpA_sum0).add hpT_B_sum
  have hfull_tsum : ∑' s : ℕ, (pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) = 1 := by
    have hB_tsum : ∑' s : ℕ, pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ) =
        c0 + c1 / δ + c2 / δ ^ 3 := by
      have h1 : (fun s : ℕ => pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) =
          fun s => (c0 * pT s + c1 * ((s : ℝ) * pT s)) + c2 * ((s : ℝ) ^ 2 * pT s) := by
        ext s; rw [hB_poly (s : ℝ)]; ring
      rw [h1, ((hpT_sum0.mul_left c0).add (hpT_sum1.mul_left c1)).tsum_add (hpT_sum2.mul_left c2),
        (hpT_sum0.mul_left c0).tsum_add (hpT_sum1.mul_left c1),
        tsum_mul_left, tsum_mul_left, tsum_mul_left, hpT_tsum0, hpT_tsum1, hpT_tsum2]
      ring
    rw [(hpT_sum0.add hpA_sum0).tsum_add hpT_B_sum, hpT_sum0.tsum_add hpA_sum0,
      hpT_tsum0, hpA_tsum0, hB_tsum]
    have hcan := Bfun_exact_cancellation hm_pos hy_pos ht.1 ht.2 (hq_eq hq_pos)
    dsimp only [c0, c1, c2, t, δ] at hcan ⊢
    linarith
  have htsum_split : ∀ (f : ℕ → ℝ), Summable f →
      (∑ s ∈ S, f s) + (∑' s : ℕ, if s ∈ S then 0 else f s) = ∑' s : ℕ, f s := fun f hf => by
    have hfin : Summable (fun s : ℕ => if s ∈ S then f s else 0) :=
      summable_of_ne_finset_zero (s := S) fun s hs => if_neg hs
    have hrem : Summable (fun s : ℕ => if s ∈ S then 0 else f s) := by
      have heq : (fun s : ℕ => if s ∈ S then 0 else f s) = fun s => f s - (if s ∈ S then f s else 0) := by
        ext s; split_ifs <;> ring
      rw [heq]; exact hf.sub hfin
    have hadd := hfin.tsum_add hrem
    have hsum_eq : (∑' s : ℕ, if s ∈ S then f s else 0) = ∑ s ∈ S, f s := by
      rw [tsum_eq_sum (s := S) (fun s hs => if_neg hs)]
      apply Finset.sum_congr rfl; intro s hs; rw [if_pos hs]
    rw [hsum_eq] at hadd
    refine hadd.symm.trans ?_
    congr 1; ext s; split_ifs <;> ring
  have htail_bd : ∑' s : ℕ, (if s ∈ S then 0 else pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) ≤
      ((Qpoly 19).eval 1 + (Rpoly 20).eval 1 + 32 * ((Qpoly 10).eval 1 + (Qpoly 11).eval 1)) * δ / X ^ 2 := by
    let maj : ℕ → ℝ := fun s =>
      pT s * ((s : ℝ) * δ ^ 2) ^ 20 / X ^ 2 +
      pA s * ((s : ℝ) * δ ^ 2) ^ 20 / X ^ 2 +
      32 * (pT s * ((s : ℝ) * δ ^ 2) ^ 11 + pT s * ((s : ℝ) * δ ^ 2) ^ 12) / X ^ 2
    have hmaj_sum : Summable maj := by
      refine ((((hpT_mom_sum 20).div_const (X ^ 2)).add ((hpA_mom_sum 20).div_const (X ^ 2))).add
        ((((hpT_mom_sum 11).add (hpT_mom_sum 12)).mul_left 32).div_const (X ^ 2))).congr fun s => ?_
      dsimp only [maj]
    have hrem_sum : Summable (fun s : ℕ => if s ∈ S then 0 else pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) := by
      have hfin : Summable (fun s : ℕ => if s ∈ S then pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ) else 0) :=
        summable_of_ne_finset_zero (s := S) fun s hs => if_neg hs
      refine (hfull_sum.sub hfin).congr fun s => ?_
      split_ifs <;> ring
    have hle_pt : ∀ s : ℕ, (if s ∈ S then 0 else pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) ≤ maj s := by
      intro s
      split_ifs with hs
      · dsimp only [maj]
        have h1 := hpT_nn s; have h2 := hpA_nn s; positivity
      · cases s with
        | zero =>
          simp only [hpT0, hpA0, zero_mul, maj, Nat.cast_zero,
            zero_pow (by norm_num : 20 ≠ 0), zero_pow (by norm_num : 11 ≠ 0),
            zero_pow (by norm_num : 12 ≠ 0), zero_div, add_zero, mul_zero, le_rfl]
        | succ r =>
          have hs1 : 1 ≤ r + 1 := by omega
          have hu_gt : X ^ ((1 : ℝ) / 10) < ((r + 1 : ℕ) : ℝ) * δ ^ 2 := hnotS_gt (r + 1) hs1 hs
          set u : ℝ := ((r + 1 : ℕ) : ℝ) * δ ^ 2
          have hu0 : 0 ≤ u := by positivity
          have hm10 : 1 ≤ u ^ 10 / X := by
            rw [one_le_div hX_pos]
            have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) hu_gt.le 10
            rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
            norm_num at h1; exact h1
          have hm20 : 1 ≤ u ^ 20 / X ^ 2 := by
            have hsq : (1 : ℝ) ^ 2 ≤ (u ^ 10 / X) ^ 2 := pow_le_pow_left₀ (by norm_num) hm10 2
            rw [div_pow, ← pow_mul] at hsq; simpa using hsq
          have h1 : pT (r + 1) ≤ pT (r + 1) * u ^ 20 / X ^ 2 := by
            have h1' := mul_le_mul_of_nonneg_left hm20 (hpT_nn (r + 1))
            rw [mul_one, ← mul_div_assoc] at h1'; exact h1'
          have h2 : pA (r + 1) ≤ pA (r + 1) * u ^ 20 / X ^ 2 := by
            have h2' := mul_le_mul_of_nonneg_left hm20 (hpA_nn (r + 1))
            rw [mul_one, ← mul_div_assoc] at h2'; exact h2'
          have hB := hB_bd hm_pos hy_pos (by exact_mod_cast hs1 : (1 : ℝ) ≤ ((r + 1 : ℕ) : ℝ))
          have h3 : pT (r + 1) * Bfun (m : ℝ) (y : ℝ) ((r + 1 : ℕ) : ℝ) ≤
              32 * (pT (r + 1) * u ^ 11 + pT (r + 1) * u ^ 12) / X ^ 2 := by
            have hBa : Bfun (m : ℝ) (y : ℝ) ((r + 1 : ℕ) : ℝ) ≤ 32 * (u + u ^ 2) / X :=
              (le_abs_self _).trans hB
            have hBa2 : 32 * (u + u ^ 2) / X ≤ 32 * (u ^ 11 + u ^ 12) / X ^ 2 := by
              have hm := mul_le_mul_of_nonneg_left hm10 (by positivity : 0 ≤ 32 * (u + u ^ 2) / X)
              rw [mul_one] at hm
              exact hm.trans (le_of_eq (by ring))
            have hmul := mul_le_mul_of_nonneg_left (hBa.trans hBa2) (hpT_nn (r + 1))
            exact hmul.trans (le_of_eq (by ring))
          dsimp only [maj]
          exact add_le_add (add_le_add h1 h2) h3
    have hts := hrem_sum.tsum_le_tsum hle_pt hmaj_sum
    refine hts.trans ?_
    have hmaj_eq : ∑' s : ℕ, maj s =
        (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 20) / X ^ 2 +
        (∑' s : ℕ, pA s * ((s : ℝ) * δ ^ 2) ^ 20) / X ^ 2 +
        32 * ((∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 11) +
              (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 12)) / X ^ 2 := by
      have s1 := (hpT_mom_sum 20).div_const (X ^ 2)
      have s2 := (hpA_mom_sum 20).div_const (X ^ 2)
      have s3 := (((hpT_mom_sum 11).add (hpT_mom_sum 12)).mul_left 32).div_const (X ^ 2)
      have hdecomp : maj = fun s =>
          (pT s * ((s : ℝ) * δ ^ 2) ^ 20 / X ^ 2 + pA s * ((s : ℝ) * δ ^ 2) ^ 20 / X ^ 2) +
          (32 * (pT s * ((s : ℝ) * δ ^ 2) ^ 11 + pT s * ((s : ℝ) * δ ^ 2) ^ 12) / X ^ 2) := by
        ext s; dsimp only [maj]
      rw [hdecomp, (s1.add s2).tsum_add s3, s1.tsum_add s2,
        tsum_div_const, tsum_div_const, tsum_div_const, tsum_mul_left,
        (hpT_mom_sum 11).tsum_add (hpT_mom_sum 12)]
    rw [hmaj_eq]
    have mT20 := hpT_mom_bd 20 (by norm_num)
    have mA20 := hpA_mom_bd 20
    have mT11 := hpT_mom_bd 11 (by norm_num)
    have mT12 := hpT_mom_bd 12 (by norm_num)
    have mA20' : (δ / X) * (Rpoly 20).eval 1 ≤ δ * (Rpoly 20).eval 1 := by
      have hX1 : 1 ≤ X := by linarith only [hX_ge6]
      have : δ / X ≤ δ := div_le_self hδ_pos.le hX1
      exact mul_le_mul_of_nonneg_right this (hR_nn 20)
    have hX2_pos : 0 < X ^ 2 := sq_pos_of_pos hX_pos
    have hnum : (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 20) +
        (∑' s : ℕ, pA s * ((s : ℝ) * δ ^ 2) ^ 20) +
        32 * ((∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 11) +
              (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 12)) ≤
        ((Qpoly 19).eval 1 + (Rpoly 20).eval 1 + 32 * ((Qpoly 10).eval 1 + (Qpoly 11).eval 1)) * δ := by
      linarith only [mT20, mA20, mA20', mT11, mT12]
    have hdiv := div_le_div_of_nonneg_right hnum hX2_pos.le
    linarith only [hdiv, show (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 20) / X ^ 2 +
        (∑' s : ℕ, pA s * ((s : ℝ) * δ ^ 2) ^ 20) / X ^ 2 +
        32 * ((∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 11) +
              (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 12)) / X ^ 2 =
      ((∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 20) +
        (∑' s : ℕ, pA s * ((s : ℝ) * δ ^ 2) ^ 20) +
        32 * ((∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 11) +
              (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 12))) / X ^ 2 by ring]
  have herr_bd : ∑ s ∈ S, (pA s * |Bfun (m : ℝ) (y : ℝ) (s : ℝ)| +
        (pT s + pA s) * |epsFun (m : ℝ) (y : ℝ) (s : ℝ)|) ≤
      (32 * ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) +
        1300 * ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1)) * δ / X ^ 2 := by
    have hpt1 : ∀ s ∈ S, pA s * |Bfun (m : ℝ) (y : ℝ) (s : ℝ)| ≤
        32 * (pA s * ((s : ℝ) * δ ^ 2) ^ 1 + pA s * ((s : ℝ) * δ ^ 2) ^ 2) / X := fun s hs => by
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (hS_sub hs)).1
      have h1 := mul_le_mul_of_nonneg_left (hB_bd hm_pos hy_pos hs1) (hpA_nn s)
      exact h1.trans (le_of_eq (by dsimp only [X]; ring))
    have hpt2 : ∀ s ∈ S, (pT s + pA s) * |epsFun (m : ℝ) (y : ℝ) (s : ℝ)| ≤
        1300 * ((pT s * ((s : ℝ) * δ ^ 2) ^ 2 + pT s * ((s : ℝ) * δ ^ 2) ^ 3) +
                (pA s * ((s : ℝ) * δ ^ 2) ^ 2 + pA s * ((s : ℝ) * δ ^ 2) ^ 3)) / X ^ 2 := fun s hs => by
      have hs' := Finset.mem_Icc.mp (hS_sub hs)
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'.1
      have hsm2 : (s : ℝ) ≤ (m : ℝ) / 2 := by
        have h2m : (2 * s : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 2 * s ≤ m)
        linarith only [h2m]
      have h2 := mul_le_mul_of_nonneg_left (heps_bd hm_pos hy_ge1 hs1 hsm2) (add_nonneg (hpT_nn s) (hpA_nn s))
      exact h2.trans (le_of_eq (by dsimp only [X]; ring))
    have hsumA : ∀ k : ℕ, ∑ s ∈ S, pA s * ((s : ℝ) * δ ^ 2) ^ k ≤
        (δ / X) * (Rpoly k).eval 1 := fun k =>
      ((hpA_mom_sum k).sum_le_tsum S (fun s _ => mul_nonneg (hpA_nn s) (by positivity))).trans (hpA_mom_bd k)
    have hsumT : ∀ k : ℕ, 1 ≤ k → ∑ s ∈ S, pT s * ((s : ℝ) * δ ^ 2) ^ k ≤
        δ * (Qpoly (k - 1)).eval 1 := fun k hk =>
      ((hpT_mom_sum k).sum_le_tsum S (fun s _ => mul_nonneg (hpT_nn s) (by positivity))).trans (hpT_mom_bd k hk)
    have hX1 : 1 ≤ X := by linarith only [hX_ge6]
    have hA1 := hsumA 1
    have hA2 := hsumA 2
    have hA3 := hsumA 3
    have hT2 := hsumT 2 (by norm_num)
    have hT3 := hsumT 3 (by norm_num)
    have hA2' : (δ / X) * (Rpoly 2).eval 1 ≤ δ * (Rpoly 2).eval 1 :=
      mul_le_mul_of_nonneg_right (div_le_self hδ_pos.le hX1) (hR_nn 2)
    have hA3' : (δ / X) * (Rpoly 3).eval 1 ≤ δ * (Rpoly 3).eval 1 :=
      mul_le_mul_of_nonneg_right (div_le_self hδ_pos.le hX1) (hR_nn 3)
    have hpart1 : ∑ s ∈ S, pA s * |Bfun (m : ℝ) (y : ℝ) (s : ℝ)| ≤
        32 * ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) * δ / X ^ 2 := by
      refine (Finset.sum_le_sum hpt1).trans ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib]
      have h1 : (∑ s ∈ S, pA s * ((s : ℝ) * δ ^ 2) ^ 1) + (∑ s ∈ S, pA s * ((s : ℝ) * δ ^ 2) ^ 2) ≤
          ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) * (δ / X) := by linarith only [hA1, hA2]
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 32)) hX_pos.le
      refine h2.trans (le_of_eq ?_); field_simp [hX_pos.ne']
    have hpart2 : ∑ s ∈ S, (pT s + pA s) * |epsFun (m : ℝ) (y : ℝ) (s : ℝ)| ≤
        1300 * ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1) * δ / X ^ 2 := by
      refine (Finset.sum_le_sum hpt2).trans ?_
      rw [← Finset.sum_div, ← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_add_distrib]
      have h1 : (∑ s ∈ S, pT s * ((s : ℝ) * δ ^ 2) ^ 2) + (∑ s ∈ S, pT s * ((s : ℝ) * δ ^ 2) ^ 3) +
          ((∑ s ∈ S, pA s * ((s : ℝ) * δ ^ 2) ^ 2) + (∑ s ∈ S, pA s * ((s : ℝ) * δ ^ 2) ^ 3)) ≤
          ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1) * δ := by
        linarith only [hT2, hT3, hA2, hA2', hA3, hA3']
      have h2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 1300)) (sq_nonneg X)
      refine h2.trans (le_of_eq ?_); ring
    rw [Finset.sum_add_distrib]
    linarith only [hpart1, hpart2, show (32 * ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) +
          1300 * ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1)) * δ / X ^ 2 =
        32 * ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) * δ / X ^ 2 +
        1300 * ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1) * δ / X ^ 2 by ring]
  refine ⟨S, hS_sub, ?_, ?_⟩
  ·
    have hstep1 : ∑ s ∈ S, ((pT s + pA s + pT s * Bfun (m : ℝ) (y : ℝ) (s : ℝ)) -
          (pA s * |Bfun (m : ℝ) (y : ℝ) (s : ℝ)| + (pT s + pA s) * |epsFun (m : ℝ) (y : ℝ) (s : ℝ)|)) ≤
        ∑ s ∈ S, bR s y * W2 ((m - s : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) / W2 (m : ℝ) (y : ℝ) := by
      apply Finset.sum_le_sum; intro s hs
      refine le_trans ?_ (hterm_exp s hs)
      have hexp := Real.add_one_le_exp (Bfun (m : ℝ) (y : ℝ) (s : ℝ) + epsFun (m : ℝ) (y : ℝ) (s : ℝ))
      have hmul := mul_le_mul_of_nonneg_left hexp (add_nonneg (hpT_nn s) (hpA_nn s))
      refine le_trans ?_ hmul
      have h1 : -(pA s * |Bfun (m : ℝ) (y : ℝ) (s : ℝ)|) ≤ pA s * Bfun (m : ℝ) (y : ℝ) (s : ℝ) := by
        have h1' := mul_le_mul_of_nonneg_left (neg_abs_le (Bfun (m : ℝ) (y : ℝ) (s : ℝ))) (hpA_nn s)
        linarith only [h1']
      have h2 : -((pT s + pA s) * |epsFun (m : ℝ) (y : ℝ) (s : ℝ)|) ≤
          (pT s + pA s) * epsFun (m : ℝ) (y : ℝ) (s : ℝ) := by
        have h2' := mul_le_mul_of_nonneg_left (neg_abs_le (epsFun (m : ℝ) (y : ℝ) (s : ℝ))) (add_nonneg (hpT_nn s) (hpA_nn s))
        linarith only [h2']
      linarith only [h1, h2]
    rw [Finset.sum_sub_distrib] at hstep1
    have hsp := htsum_split _ hfull_sum
    rw [hfull_tsum] at hsp
    have hC1_eq : C1 * δ / X ^ 2 =
        ((Qpoly 19).eval 1 + (Rpoly 20).eval 1 + 32 * ((Qpoly 10).eval 1 + (Qpoly 11).eval 1)) * δ / X ^ 2 +
        (32 * ((Rpoly 1).eval 1 + (Rpoly 2).eval 1) +
          1300 * ((Qpoly 1).eval 1 + (Qpoly 2).eval 1 + (Rpoly 2).eval 1 + (Rpoly 3).eval 1)) * δ / X ^ 2 +
        δ / X ^ 2 := by dsimp only [C1]; ring
    have hδX_nn : 0 ≤ δ / X ^ 2 := div_nonneg hδ_pos.le (sq_nonneg X)
    linarith only [hstep1, hsp, htail_bd, herr_bd, hC1_eq, hδX_nn]
  ·
    have hhalf_on_S : ∀ s ∈ S,
        (1 / 2 : ℝ) * (pT s * ((s : ℝ) * δ ^ 2)) ≤
          (bR s y * W2 ((m - s : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) / W2 (m : ℝ) (y : ℝ)) * ((s : ℝ) * δ ^ 2) := fun s hs => by
      have hs' := Finset.mem_Icc.mp (hS_sub hs)
      have hu_le : (s : ℝ) * δ ^ 2 ≤ X ^ ((1 : ℝ) / 10) := (Finset.mem_filter.mp hs).2
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs'.1
      have hsm2 : (s : ℝ) ≤ (m : ℝ) / 2 := by
        have : 2 * s ≤ m := by omega
        have h2m : (2 * s : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
        linarith only [h2m]
      have hB := hB_bd hm_pos hy_pos hs1
      have heps := heps_bd hm_pos hy_ge1 hs1 hsm2
      have hX10_ge1 : 1 ≤ X ^ ((1 : ℝ) / 10) := Real.one_le_rpow (by linarith only [hX_ge6]) (by norm_num)
      have hX20_le : (X ^ ((1 : ℝ) / 10)) ^ 2 ≤ X / 1000 := by
        have hpow : (X ^ ((1 : ℝ) / 10)) ^ 10 = X := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le]
          rw [show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one]
        have h5 : ((X ^ ((1 : ℝ) / 10)) ^ 2) ^ 5 ≤ (X / 1000) ^ 5 := by
          rw [← pow_mul, show 2 * 5 = 10 by norm_num, hpow, div_pow, le_div_iff₀ (by positivity)]
          have h4 : (1000 : ℝ) ^ 5 ≤ X ^ 4 := by
            calc (1000 : ℝ) ^ 5 = (10 : ℝ) ^ 15 := by norm_num
              _ ≤ (10 ^ 7 : ℝ) ^ 4 := by norm_num
              _ ≤ X ^ 4 := pow_le_pow_left₀ (by norm_num) hX_ge6 4
          calc X * 1000 ^ 5 ≤ X * X ^ 4 := mul_le_mul_of_nonneg_left h4 hX_pos.le
            _ = X ^ 5 := by ring
        by_contra hgt; push_neg at hgt
        have hlt : (X / 1000) ^ 5 < ((X ^ ((1 : ℝ) / 10)) ^ 2) ^ 5 :=
          pow_lt_pow_left₀ hgt (by linarith only [hX_pos]) (by norm_num)
        linarith only [h5, hlt]
      set u : ℝ := (s : ℝ) * δ ^ 2
      have hu_nn : 0 ≤ u := mul_nonneg (Nat.cast_nonneg s) (sq_nonneg δ)
      have hu_sq : u ^ 2 ≤ X / 1000 := (pow_le_pow_left₀ hu_nn hu_le 2).trans hX20_le
      have hu_le1 : u ≤ X / 1000 := by
        have h1 : X ^ ((1 : ℝ) / 10) ≤ (X ^ ((1 : ℝ) / 10)) ^ 2 := by
          rw [sq]; exact le_mul_of_one_le_right (by linarith only [hX10_ge1]) hX10_ge1
        exact (hu_le.trans h1).trans hX20_le
      have hu_cb : u ^ 3 ≤ X ^ 2 / 10 ^ 6 := by
        calc u ^ 3 = u * u ^ 2 := by ring
          _ ≤ (X / 1000) * (X / 1000) := mul_le_mul hu_le1 hu_sq (sq_nonneg u) (by linarith only [hX_pos])
          _ = X ^ 2 / 10 ^ 6 := by ring
      have hB_le : |Bfun (m : ℝ) (y : ℝ) (s : ℝ)| ≤ 1 / 4 := by
        refine hB.trans ?_
        rw [div_le_iff₀ hX_pos]
        dsimp only [X] at hu_le1 hu_sq hX_pos ⊢
        linarith only [hu_le1, hu_sq, hX_pos]
      have heps_le : |epsFun (m : ℝ) (y : ℝ) (s : ℝ)| ≤ 1 / 4 := by
        refine heps.trans ?_
        rw [div_le_iff₀ (sq_pos_of_pos hX_pos)]
        have hu_sq2 : u ^ 2 ≤ X ^ 2 / 10 ^ 6 := by
          have h1 : X / 1000 ≤ X ^ 2 / 10 ^ 6 := by
            have hX3 : (1000 : ℝ) ≤ X := by linarith only [hX_ge6]
            have hmul := mul_le_mul_of_nonneg_left hX3 hX_pos.le
            linarith only [hmul, show X * X = X ^ 2 by ring]
          exact hu_sq.trans h1
        have hX2_nn : 0 ≤ X ^ 2 := sq_nonneg X
        dsimp only [X] at hu_sq2 hu_cb hX2_nn ⊢
        linarith only [hu_sq2, hu_cb, hX2_nn]
      have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (Bfun (m : ℝ) (y : ℝ) (s : ℝ) + epsFun (m : ℝ) (y : ℝ) (s : ℝ)) := by
        have h1 := Real.add_one_le_exp (Bfun (m : ℝ) (y : ℝ) (s : ℝ) + epsFun (m : ℝ) (y : ℝ) (s : ℝ))
        have h2 := neg_abs_le (Bfun (m : ℝ) (y : ℝ) (s : ℝ))
        have h3 := neg_abs_le (epsFun (m : ℝ) (y : ℝ) (s : ℝ))
        linarith only [h1, h2, h3, hB_le, heps_le]
      have hstep := hterm_exp s hs
      have hbase : (1 / 2 : ℝ) * pT s ≤
          bR s y * W2 ((m - s : ℕ) : ℝ) ((y + 1 : ℕ) : ℝ) / W2 (m : ℝ) (y : ℝ) := by
        have h1 : (1 / 2 : ℝ) * pT s ≤ (pT s + pA s) * (1 / 2 : ℝ) := by linarith only [hpA_nn s]
        have h2 : (pT s + pA s) * (1 / 2 : ℝ) ≤
            (pT s + pA s) * Real.exp (Bfun (m : ℝ) (y : ℝ) (s : ℝ) + epsFun (m : ℝ) (y : ℝ) (s : ℝ)) :=
          mul_le_mul_of_nonneg_left hexp_half (add_nonneg (hpT_nn s) (hpA_nn s))
        exact (h1.trans h2).trans hstep
      have hmul := mul_le_mul_of_nonneg_right hbase hu_nn
      linarith only [hmul, show (1 / 2 : ℝ) * (pT s * u) = (1 / 2 : ℝ) * pT s * u by ring]
    have hsum_half := Finset.sum_le_sum hhalf_on_S
    rw [← Finset.mul_sum] at hsum_half
    refine le_trans ?_ hsum_half
    have hsp1 := htsum_split (fun s : ℕ => pT s * ((s : ℝ) * δ ^ 2)) (by
      simpa using hpT_mom_sum 1)
    have hfull1 : ∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) = δ := by
      have heq : (fun s : ℕ => pT s * ((s : ℝ) * δ ^ 2)) = fun s : ℕ => δ ^ 2 * ((s : ℝ) * pT s) := by
        ext s; ring
      rw [heq, tsum_mul_left, hpT_tsum1]
      field_simp [hδ_pos.ne']
    rw [hfull1] at hsp1
    have htail1 : ∑' s : ℕ, (if s ∈ S then 0 else pT s * ((s : ℝ) * δ ^ 2)) ≤ (1 / 2 : ℝ) * δ := by
      have hrem1 : Summable (fun s : ℕ => if s ∈ S then 0 else pT s * ((s : ℝ) * δ ^ 2)) := by
        have hfin : Summable (fun s : ℕ => if s ∈ S then pT s * ((s : ℝ) * δ ^ 2) else 0) :=
          summable_of_ne_finset_zero (s := S) fun s hs => if_neg hs
        refine ((by simpa using hpT_mom_sum 1 : Summable (fun s : ℕ => pT s * ((s : ℝ) * δ ^ 2))).sub hfin).congr fun s => ?_
        split_ifs <;> ring
      have hmaj1 : Summable (fun s : ℕ => pT s * ((s : ℝ) * δ ^ 2) ^ 11 / X) :=
        (hpT_mom_sum 11).div_const X
      have hpt1 : ∀ s : ℕ, (if s ∈ S then 0 else pT s * ((s : ℝ) * δ ^ 2)) ≤
          pT s * ((s : ℝ) * δ ^ 2) ^ 11 / X := by
        intro s
        split_ifs with hs
        · have := hpT_nn s; positivity
        · cases s with
          | zero => simp [hpT0]
          | succ r =>
            have hu_gt := hnotS_gt (r + 1) (by omega) hs
            set u : ℝ := ((r + 1 : ℕ) : ℝ) * δ ^ 2
            have hm10 : 1 ≤ u ^ 10 / X := by
              rw [one_le_div hX_pos]
              have h1 := pow_le_pow_left₀ (Real.rpow_nonneg hX_pos.le _) hu_gt.le 10
              rw [← Real.rpow_natCast, ← Real.rpow_mul hX_pos.le] at h1
              rwa [show (1 / 10 : ℝ) * ((10 : ℕ) : ℝ) = 1 by norm_num, Real.rpow_one] at h1
            have hm := mul_le_mul_of_nonneg_left hm10 (mul_nonneg (hpT_nn (r + 1)) (by positivity : 0 ≤ u))
            rw [mul_one] at hm
            exact hm.trans (le_of_eq (by ring))
      have hts1 := hrem1.tsum_le_tsum hpt1 hmaj1
      rw [tsum_div_const] at hts1
      have m11 := hpT_mom_bd 11 (by norm_num)
      have hX_Q10 : 2 * (Qpoly 10).eval 1 ≤ X := by
        have h1 : 2 * (Qpoly 10).eval 1 + 100 ≤ X := le_trans (le_max_right _ _) hX_ge
        linarith only [h1]
      calc ∑' s : ℕ, (if s ∈ S then 0 else pT s * ((s : ℝ) * δ ^ 2))
          ≤ (∑' s : ℕ, pT s * ((s : ℝ) * δ ^ 2) ^ 11) / X := hts1
        _ ≤ (δ * (Qpoly 10).eval 1) / X := div_le_div_of_nonneg_right m11 hX_pos.le
        _ ≤ (1 / 2 : ℝ) * δ := by
            rw [div_le_iff₀ hX_pos]
            have hm := mul_le_mul_of_nonneg_left hX_Q10 hδ_pos.le
            linarith only [hm]
    linarith only [hsp1, htail1]

end A096537Glue


namespace A096537Final

open Finset Filter Real

private lemma expTruncR_map_cast (N : ℕ) (p : Polynomial ℚ) :
    A096537LagrangeFull.expTruncR N (p.map (Rat.castHom ℝ)) =
      (OMA.S_oeis_a096537.expTrunc N p).map (Rat.castHom ℝ) := by
  ext k
  unfold A096537LagrangeFull.expTruncR OMA.S_oeis_a096537.expTrunc
  rw [Polynomial.coeff_map, Polynomial.finsetSum_coeff, Polynomial.finsetSum_coeff, map_sum]
  apply Finset.sum_congr rfl; intro j _
  rw [Polynomial.coeff_smul, Polynomial.coeff_smul, smul_eq_mul, smul_eq_mul, map_mul,
    ← Polynomial.coeff_map, Polynomial.map_pow]
  simp

private lemma bR_eq_b_cast (m : ℕ) :
    ∀ y : ℕ, A096537LagrangeFull.bR m y = (A096537Disproof.b m y : ℝ) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro y
    cases m with
    | zero => simp [A096537LagrangeFull.bR, A096537Disproof.b]
    | succ r =>
      rw [A096537LagrangeFull.bR, A096537Disproof.b_succ]
      rw [Finset.sum_attach (range (r + 1))
        (fun j => Polynomial.C (A096537LagrangeFull.bR j (y + 1)) * Polynomial.X ^ j)]
      let pQ : Polynomial ℚ := ∑ j ∈ range (r + 1), Polynomial.C (A096537Disproof.b j (y + 1)) * Polynomial.X ^ j
      have hp_eq : (∑ j ∈ range (r + 1),
            Polynomial.C (A096537LagrangeFull.bR j (y + 1)) * Polynomial.X ^ j) =
          pQ.map (Rat.castHom ℝ) := by
        dsimp only [pQ]
        rw [Polynomial.map_sum]
        apply Finset.sum_congr rfl; intro j hj
        have hj' : j < r + 1 := Finset.mem_range.mp hj
        rw [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
          ih j hj' (y + 1)]
        rfl
      rw [hp_eq, expTruncR_map_cast, Polynomial.coeff_map]
      unfold A096537Disproof.expCoeff
      have hsub : (∑ j ∈ range (r + 1), Polynomial.C (A096537Disproof.b j (y + 1)) * Polynomial.X ^ j) = pQ := rfl
      rw [hsub]
      simp [Rat.cast_mul, Rat.cast_natCast]

private lemma Ppoly_eval_one_eq_A (j : ℕ) :
    (A096537LagrangeFull.Ppoly j).eval 1 = A096537Analysis.A j := by
  induction j using Nat.strong_induction_on with
  | h j ih =>
    match j with
    | 0 => simp [A096537LagrangeFull.Ppoly, A096537Analysis.A]
    | 1 => simp [A096537LagrangeFull.Ppoly, A096537Analysis.A]
    | j + 2 =>
      rw [A096537LagrangeFull.Ppoly_eq_succ_succ, A096537Analysis.A_eq_succ_succ]
      simp only [Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_finset_sum, mul_one, one_mul]
      rw [ih (j + 1) (by omega)]
      congr 2
      apply Finset.sum_congr rfl; intro i hi
      have hi' := Finset.mem_range.mp hi
      rw [ih (i + 1) (by omega), ih (j + 1 - i) (by omega)]

private lemma U_gauss_lower (j : ℕ) (hj : 1 ≤ j) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ m : ℕ in atTop,
      (1 - ε) * A096537Analysis.A j *
        (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
          Real.Gamma ((3 * (j : ℝ) - 1) / 2)) *
        ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) ≤
      (A096537LagrangeFull.U_ps j).coeff (m - j) := by
  let P := A096537LagrangeFull.Ppoly j
  let d := P.natDegree
  have hga : ∀ a ∈ range (d + 1), ∃ M : ℕ, ∀ m ≥ M,
      (1 - ε) * (2 * Real.sqrt Real.pi * (1 / (2 : ℝ) ^ (3 / 2 : ℝ)) ^ j /
          Real.Gamma ((3 * (j : ℝ) - 1) / 2)) *
        ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (m : ℝ) ^ (3 * (j : ℝ) / 2) ≤
      (((3 * j - 1 : ℕ) : ℝ) / ((m - j : ℕ) : ℝ)) *
        ∑ i ∈ range (m - j - a),
          ((m : ℝ) ^ (m - j - 1 - a - i) / ((m - j - 1 - a - i).factorial : ℝ)) *
            (Nat.choose (3 * j - 1 + i) i : ℝ) :=
    fun a _ => eventually_atTop.mp (A096537GaussianFull.gaussian_lower_fixed j a hj hε)
  choose M_of hM_of using hga
  let M : ℕ := max (j + d + 2) ((range (d + 1)).attach.sup fun a => M_of a.1 a.2)
  rw [eventually_atTop]
  refine ⟨M, fun m hm => ?_⟩
  have hU_ge := A096537LagrangeFull.U_ge_Ppoly j hj (m - j)
  refine le_trans ?_ hU_ge
  have hP_exp : (P : PowerSeries ℝ) =
      ∑ a ∈ range (d + 1), PowerSeries.C (P.coeff a) * PowerSeries.X ^ a := by
    have hp := Polynomial.as_sum_range' P (d + 1) (Nat.lt_succ_self d)
    conv_lhs => rw [hp]
    rw [A096537LagrangeFull.coe_poly_sum]
    apply Finset.sum_congr rfl; intro a _
    simp [Polynomial.coe_monomial, PowerSeries.monomial_eq_C_mul_X_pow]
  have hsub_exp : PowerSeries.coeff (m - j)
      (((P : PowerSeries ℝ) * A096537LagrangeFull.expPS (j : ℝ) *
        A096537LagrangeFull.invOneSubSucc (3 * j - 2)).subst A096537LagrangeFull.T) =
      ∑ a ∈ range (d + 1), P.coeff a *
        PowerSeries.coeff (m - j)
          ((PowerSeries.X ^ a * A096537LagrangeFull.expPS (j : ℝ) *
            A096537LagrangeFull.invOneSubSucc (3 * j - 2)).subst A096537LagrangeFull.T) := by
    rw [hP_exp, Finset.sum_mul, Finset.sum_mul,
      A096537LagrangeFull.subst_sum A096537LagrangeFull.T_hasSubst, map_sum]
    apply Finset.sum_congr rfl; intro a _
    rw [mul_assoc (PowerSeries.C (P.coeff a)), mul_assoc (PowerSeries.C (P.coeff a)),
      PowerSeries.subst_mul A096537LagrangeFull.T_hasSubst, PowerSeries.subst_C]
    change PowerSeries.coeff (m - j) (PowerSeries.C (P.coeff a) * _) = _
    rw [PowerSeries.coeff_C_mul]
  rw [hsub_exp]
  have hA_eq : A096537Analysis.A j = ∑ a ∈ range (d + 1), P.coeff a := by
    rw [← Ppoly_eval_one_eq_A j, Polynomial.eval_eq_sum_range]
    apply Finset.sum_congr rfl; intro a _; simp [P]
  rw [hA_eq, Finset.mul_sum, Finset.sum_mul, Finset.sum_mul, Finset.sum_mul]
  apply Finset.sum_le_sum; intro a ha
  have ha' : a ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
  have hm_a : M_of a ha ≤ m :=
    le_trans (Finset.le_sup (f := fun x : {x // x ∈ range (d + 1)} => M_of x.1 x.2)
      (Finset.mem_attach _ ⟨a, ha⟩)) (le_trans (le_max_right _ _) hm)
  have hmj : a + 1 ≤ m - j := by
    have : j + d + 2 ≤ m := le_trans (le_max_left _ _) hm
    omega
  have hga_a := hM_of a ha m hm_a
  have hlb := A096537LagrangeFull.lagrange_lower_bound (a := a) (c := 3 * j - 1) (r := m - j)
    (j := (j : ℝ)) (by omega) (Nat.cast_nonneg j) hmj
  have hm_eq : ((m - j : ℕ) : ℝ) + (j : ℝ) = (m : ℝ) := by
    rw [Nat.cast_sub (by omega : j ≤ m)]; ring
  rw [hm_eq, show 3 * j - 1 - 1 = 3 * j - 2 by omega] at hlb
  have hcomb := hga_a.trans hlb
  have hPnn : 0 ≤ P.coeff a := A096537LagrangeFull.Ppoly_coeff_nonneg j a
  have hmul := mul_le_mul_of_nonneg_left hcomb hPnn
  refine le_trans (le_of_eq ?_) hmul; ring

private lemma v_lower (n : ℕ) (hn : 1 ≤ n) :
    ((n : ℝ) / ((n : ℝ) + 1)) * (3 : ℝ) ^ n * ((n - 1).factorial : ℝ) / (2 * Real.pi) ≤
      A096537Analysis.v n := by
  rw [A096537Analysis.v_eq_Gamma]
  have hgp := A096537ARatio.Gamma_pair_lower n hn
  have hmul := mul_le_mul_of_nonneg_left hgp (by positivity : (0 : ℝ) ≤ (3 : ℝ) ^ n)
  have hdiv := div_le_div_of_nonneg_right hmul (by positivity : (0 : ℝ) ≤ 2 * Real.pi * (n.factorial : ℝ))
  refine le_trans (le_of_eq ?_) (hdiv.trans (le_of_eq (by ring)))
  have hne : (n.factorial : ℝ) ≠ 0 := by positivity
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  field_simp

private lemma A_lower (n : ℕ) (hn : 4 ≤ n) :
    (1 - 5 / (n : ℝ)) * (3 : ℝ) ^ (n + 1) * (n.factorial : ℝ) / Real.pi ≤
      A096537Analysis.A (n + 1) :=
  A096537Boundary.A_lower_of_v v_lower A096537Analysis.v_le_half_fact
    A096537Analysis.A_ge_six_v_sub (fun _ hm => A096537ARatio.sum_inv_choose_le_two hm) n hn

private lemma T_coeff_le_exp (n : ℕ) :
    A096537LagrangeFull.T.coeff n ≤ Real.exp (n : ℝ) := by
  cases n with
  | zero =>
    rw [A096537LagrangeFull.T_coeff_zero]; exact (Real.exp_pos _).le
  | succ k =>
    rw [A096537LagrangeFull.T_coeff_eq (k + 1) (by omega)]
    have hpow : ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 1) ≤ ((k + 1 : ℕ) : ℝ) ^ (k + 1) := by
      simp only [Nat.add_sub_cancel, pow_succ]
      have h1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ k + 1)
      exact le_mul_of_one_le_right (by positivity) h1
    have h1 : ((k + 1 : ℕ) : ℝ) ^ (k + 1 - 1) / ((k + 1).factorial : ℝ) ≤
        ((k + 1 : ℕ) : ℝ) ^ (k + 1) / ((k + 1).factorial : ℝ) :=
      div_le_div_of_nonneg_right hpow (by positivity)
    exact h1.trans (Real.pow_div_factorial_le_exp _ (Nat.cast_nonneg _) (k + 1))

private lemma expPS_eq (a : ℝ) :
    A096537Moments.expPS a = A096537LagrangeFull.expPS a := by
  ext n; simp [A096537Moments.expPS, A096537LagrangeFull.expPS]

private lemma invOneSubSucc_eq (k : ℕ) :
    A096537Moments.invOneSubSucc k = A096537LagrangeFull.invOneSubSucc k := by
  ext n; simp [A096537Moments.invOneSubSucc, A096537LagrangeFull.invOneSubSucc]

private lemma T_eq_X_mul_exp_M :
    A096537LagrangeFull.T = PowerSeries.X * (A096537Moments.expPS 1).subst A096537LagrangeFull.T := by
  rw [expPS_eq]; exact A096537LagrangeFull.T_eq_X_mul_exp

private lemma Astar_num_eq_M (n : ℕ) :
    A096537LagrangeFull.Astar_num n =
      PowerSeries.coeff n ((PowerSeries.X ^ 2 * A096537Moments.invOneSubSucc 1).subst A096537LagrangeFull.T) := by
  unfold A096537LagrangeFull.Astar_num; rw [invOneSubSucc_eq]

private lemma Qpoly_nonneg (k : ℕ) :
    (∀ i, 0 ≤ (A096537Moments.Qpoly k).coeff i) ∧ (A096537Moments.Qpoly k).natDegree ≤ k + 1 := by
  induction k with
  | zero =>
    refine ⟨?_, by simp [A096537Moments.Qpoly]⟩
    intro i; simp [A096537Moments.Qpoly, Polynomial.coeff_X]; split_ifs <;> norm_num
  | succ k ih =>
    obtain ⟨hnn, hdeg⟩ := ih
    refine ⟨?_, ?_⟩
    · exact A096537Moments.poly_step_coeff_nonneg (k + 1) (2 * (k : ℝ) + 1) hnn hdeg
        (by push_cast; linarith [Nat.cast_nonneg (α := ℝ) k])
    · unfold A096537Moments.Qpoly
      calc (Polynomial.X * (Polynomial.derivative (A096537Moments.Qpoly k) * (1 - Polynomial.X) +
              Polynomial.C (2 * (k : ℝ) + 1) * A096537Moments.Qpoly k)).natDegree
          ≤ 1 + (Polynomial.derivative (A096537Moments.Qpoly k) * (1 - Polynomial.X) +
              Polynomial.C (2 * (k : ℝ) + 1) * A096537Moments.Qpoly k).natDegree := by
              refine Polynomial.natDegree_mul_le.trans ?_; simp
        _ ≤ 1 + max (Polynomial.derivative (A096537Moments.Qpoly k) * (1 - Polynomial.X)).natDegree
              (Polynomial.C (2 * (k : ℝ) + 1) * A096537Moments.Qpoly k).natDegree := by
              gcongr; exact Polynomial.natDegree_add_le _ _
        _ ≤ 1 + (k + 1) := by
              gcongr
              apply max_le
              · refine Polynomial.natDegree_mul_le.trans ?_
                have hd : (Polynomial.derivative (A096537Moments.Qpoly k)).natDegree ≤ k := by
                  have := Polynomial.natDegree_derivative_le (A096537Moments.Qpoly k); omega
                have h1x : (1 - Polynomial.X : Polynomial ℝ).natDegree ≤ 1 :=
                  (Polynomial.natDegree_sub_le _ _).trans (by simp)
                omega
              · refine Polynomial.natDegree_mul_le.trans ?_
                have hC : (Polynomial.C (2 * (k : ℝ) + 1) : Polynomial ℝ).natDegree = 0 :=
                  Polynomial.natDegree_C _
                omega
        _ = k + 2 := by omega

private lemma Qpoly_coeff_zero (k : ℕ) : (A096537Moments.Qpoly k).coeff 0 = 0 := by
  cases k <;> simp [A096537Moments.Qpoly]

private lemma Qpoly_eval_le_mul (k : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (A096537Moments.Qpoly k).eval t ≤ t * (A096537Moments.Qpoly k).eval 1 :=
  A096537Glue.poly_eval_le_mul_eval_one (Qpoly_nonneg k).1 (Qpoly_coeff_zero k)
    ht0.le ht1.le

private lemma Rpoly_eval_le_sq_mul (k : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    (A096537Moments.Rpoly k).eval t ≤ t ^ 2 * (A096537Moments.Rpoly k).eval 1 :=
  A096537Moments.Rpoly_eval_le k ht0.le ht1.le

private lemma Astar_num_zero : A096537LagrangeFull.Astar_num 0 = 0 := by
  unfold A096537LagrangeFull.Astar_num
  rw [PowerSeries.coeff_subst' A096537LagrangeFull.T_hasSubst]
  have hconst : PowerSeries.constantCoeff A096537LagrangeFull.T = 0 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff, A096537LagrangeFull.T_coeff_zero]
  have hzero : ∀ d : ℕ, (PowerSeries.X ^ 2 * A096537LagrangeFull.invOneSubSucc 1).coeff d *
      (PowerSeries.constantCoeff A096537LagrangeFull.T) ^ d = 0 := by
    intro d
    cases d with
    | zero => simp [PowerSeries.coeff_X_pow_mul']
    | succ k => rw [hconst, zero_pow (Nat.succ_ne_zero k), mul_zero]
  simp [hzero]

private lemma Astar_num_nonneg (s : ℕ) : 0 ≤ A096537LagrangeFull.Astar_num s := by
  cases s with
  | zero => rw [Astar_num_zero]
  | succ r =>
    rw [A096537LagrangeFull.Astar_num_eq (r + 1) (by omega)]
    exact (A096537LagrangeFull.UWE_nonneg 1).1 r

private lemma Qpoly_eval_one_nonneg (k : ℕ) : 0 ≤ (A096537Moments.Qpoly k).eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg ((Qpoly_nonneg k).1 i) (by norm_num)

private lemma Rpoly_eval_one_nonneg (k : ℕ) : 0 ≤ (A096537Moments.Rpoly k).eval 1 := by
  rw [Polynomial.eval_eq_sum_range]
  exact Finset.sum_nonneg fun i _ => mul_nonneg ((A096537Moments.Rpoly_nonneg k).1 i) (by norm_num)

private lemma T_series_summable (k : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * A096537LagrangeFull.T.coeff n * (t * Real.exp (-t)) ^ n) := by
  have hr_lt : t * Real.exp (1 - t) < 1 := A096537Moments.mul_exp_one_sub_lt_one ht0 ht1
  have hr_nn : 0 ≤ t * Real.exp (1 - t) := mul_nonneg ht0.le (Real.exp_pos _).le
  refine Summable.of_nonneg_of_le (fun n => mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k)
      (A096537LagrangeFull.T_coeff_nonneg n)) (pow_nonneg (mul_nonneg ht0.le (Real.exp_pos _).le) n))
    (fun n => ?_) (A096537Moments.summable_pow_mul_geom hr_nn hr_lt k)
  have hexp : Real.exp (n : ℝ) * (t * Real.exp (-t)) ^ n = (t * Real.exp (1 - t)) ^ n := by
    rw [mul_pow, mul_pow, ← Real.exp_nat_mul, ← Real.exp_nat_mul,
      mul_left_comm (Real.exp (n : ℝ)), ← Real.exp_add]
    congr 2; ring
  calc (n : ℝ) ^ k * A096537LagrangeFull.T.coeff n * (t * Real.exp (-t)) ^ n
      ≤ (n : ℝ) ^ k * Real.exp (n : ℝ) * (t * Real.exp (-t)) ^ n := by
        gcongr; exact T_coeff_le_exp n
    _ = (n : ℝ) ^ k * (Real.exp (n : ℝ) * (t * Real.exp (-t)) ^ n) := by ring
    _ = (n : ℝ) ^ k * (t * Real.exp (1 - t)) ^ n := by rw [hexp]

private lemma Astar_series_summable (k : ℕ) (t : ℝ) (ht0 : 0 < t) (ht1 : t < 1) :
    Summable (fun n : ℕ => (n : ℝ) ^ k * A096537LagrangeFull.Astar_num n * (t * Real.exp (-t)) ^ n) := by
  let t1 : ℝ := (t + 1) / 2
  have ht1_pos : 0 < t1 := by dsimp only [t1]; linarith
  have ht1_lt : t1 < 1 := by dsimp only [t1]; linarith
  have htt1 : t < t1 := by dsimp only [t1]; linarith
  set z : ℝ := t * Real.exp (-t)
  set z1 : ℝ := t1 * Real.exp (-t1)
  have hz_pos : 0 < z := mul_pos ht0 (Real.exp_pos _)
  have hz1_pos : 0 < z1 := mul_pos ht1_pos (Real.exp_pos _)
  have hz_lt : z < z1 :=
    A096537Moments.strictMonoOn_mul_exp_neg ⟨ht0.le, ht1.le⟩ ⟨ht1_pos.le, ht1_lt.le⟩ htt1
  have hA_eval : ∑' n : ℕ, A096537LagrangeFull.Astar_num n * z1 ^ n = t1 ^ 2 / (1 - t1) ^ 2 := by
    simp_rw [Astar_num_eq_M]
    exact A096537Moments.Astar_eval_eq A096537LagrangeFull.T_coeff_zero
      A096537LagrangeFull.T_coeff_nonneg T_coeff_le_exp
      T_eq_X_mul_exp_M t1 ⟨ht1_pos, ht1_lt⟩
  have hA_pos : 0 < ∑' n : ℕ, A096537LagrangeFull.Astar_num n * z1 ^ n := by
    rw [hA_eval]; exact div_pos (sq_pos_of_pos ht1_pos) (sq_pos_of_pos (by linarith))
  have hA_s : Summable (fun n : ℕ => A096537LagrangeFull.Astar_num n * z1 ^ n) := by
    by_contra h; rw [tsum_eq_zero_of_not_summable h] at hA_pos; exact lt_irrefl 0 hA_pos
  set C : ℝ := t1 ^ 2 / (1 - t1) ^ 2
  have hbd : ∀ n, A096537LagrangeFull.Astar_num n * z1 ^ n ≤ C := fun n => by
    rw [← hA_eval]
    exact hA_s.le_tsum n (fun m _ => mul_nonneg (Astar_num_nonneg m) (pow_nonneg hz1_pos.le m))
  have hθ0 : 0 ≤ z / z1 := div_nonneg hz_pos.le hz1_pos.le
  have hθ1 : z / z1 < 1 := (div_lt_one hz1_pos).mpr hz_lt
  refine Summable.of_nonneg_of_le
    (fun n => mul_nonneg (mul_nonneg (pow_nonneg (Nat.cast_nonneg n) k) (Astar_num_nonneg n)) (pow_nonneg hz_pos.le n))
    (fun n => ?_) ((A096537Moments.summable_pow_mul_geom hθ0 hθ1 k).mul_left C)
  have hAn : A096537LagrangeFull.Astar_num n ≤ C / z1 ^ n :=
    (le_div_iff₀ (pow_pos hz1_pos n)).mpr (hbd n)
  calc (n : ℝ) ^ k * A096537LagrangeFull.Astar_num n * z ^ n
      ≤ (n : ℝ) ^ k * (C / z1 ^ n) * z ^ n := by gcongr
    _ = C * ((n : ℝ) ^ k * (z / z1) ^ n) := by rw [div_pow]; ring

private lemma disproof_main :
    ¬ Filter.Tendsto
      (fun n : ℕ =>
        ((OMA.S_oeis_a096537.a n : ℝ) /
          (2 * Real.pi * (n : ℝ) ^ (2 * (n : ℝ) + 1 / 2) /
            (Real.exp (n : ℝ) * (Real.exp 1 - 1) ^ n))))
      Filter.atTop (nhds 1) := by
  let η : ℝ := 1 / 2000
  have hη0 : 0 < η := by norm_num
  have hη1 : η < 1 / 4 := by norm_num
  let c0 : ℝ := 1 / 128
  have hc0_pos : 0 < c0 := by norm_num
  have hc0_le : c0 ≤ 1 / 2 := by norm_num
  -- 1. Local lower bound
  have hT_eval : ∀ t : ℝ, 0 < t → t < 1 →
      ∑' n : ℕ, A096537LagrangeFull.T.coeff n * (t * Real.exp (-t)) ^ n = t := fun t ht0 ht1 =>
    A096537Moments.T_eval_eq A096537LagrangeFull.T_coeff_zero
      A096537LagrangeFull.T_coeff_nonneg T_coeff_le_exp
      T_eq_X_mul_exp_M t ⟨ht0, ht1⟩
  have hmom_Q : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 →
      ∑' n : ℕ, (n : ℝ) ^ (k + 1) * A096537LagrangeFull.T.coeff n * (t * Real.exp (-t)) ^ n =
        (A096537Moments.Qpoly k).eval t / (1 - t) ^ (2 * k + 1) := fun k t ht0 ht1 =>
    A096537Moments.moment_Q A096537LagrangeFull.T_coeff_zero
      A096537LagrangeFull.T_coeff_nonneg T_coeff_le_exp
      T_eq_X_mul_exp_M k t ⟨ht0, ht1⟩
  have hmom_R : ∀ k : ℕ, ∀ t : ℝ, 0 < t → t < 1 →
      ∑' n : ℕ, (n : ℝ) ^ k * A096537LagrangeFull.Astar_num n * (t * Real.exp (-t)) ^ n =
        (A096537Moments.Rpoly k).eval t / (1 - t) ^ (2 * k + 2) := fun k t ht0 ht1 => by
    simp_rw [Astar_num_eq_M]
    exact A096537Moments.moment_R A096537LagrangeFull.T_coeff_zero
      A096537LagrangeFull.T_coeff_nonneg T_coeff_le_exp
      T_eq_X_mul_exp_M k t ⟨ht0, ht1⟩
  have hQ1 : A096537Moments.Qpoly 1 = Polynomial.X := by
    simp [A096537Moments.Qpoly]
  obtain ⟨C1, X0, hC1_pos, hX0_ge, hlocal_raw⟩ :=
    A096537Glue.local_lower_glue
      (bR := A096537LagrangeFull.bR)
      (T_coeff := fun n => A096537LagrangeFull.T.coeff n)
      (Astar_num := A096537LagrangeFull.Astar_num)
      (Qpoly := A096537Moments.Qpoly)
      (Rpoly := A096537Moments.Rpoly)
      (tOfQ := A096537WFull.tOfQ)
      (Bfun := A096537WFull.Bfun)
      (epsFun := A096537WFull.epsFun)
      (W2 := A096537WFull.Wfun)
      (h2 := A096537WFull.hstar)
      A096537LagrangeFull.T_coeff_zero
      A096537LagrangeFull.T_coeff_nonneg
      Astar_num_zero
      Astar_num_nonneg
      (fun hq => A096537WFull.tOfQ_mem hq)
      (fun hq => A096537WFull.qFun_tOfQ hq)
      (fun _ _ => rfl)
      (fun hm hy hs => A096537WFull.W_ratio hm hy hs)
      (fun m y s => by
        unfold A096537WFull.Bfun A096537WFull.DFun
        dsimp only
        have : A096537WFull.tOfQ (m / y) - 1 = -(1 - A096537WFull.tOfQ (m / y)) := by ring
        rw [this])
      (fun hm hy hs => A096537WFull.Bfun_bound hm hy hs)
      (fun hm hy hs1 hs2 => A096537WFull.epsFun_bound hm hy hs1 hs2)
      A096537LagrangeFull.bR_ge_deg01
      hT_eval
      T_series_summable
      Astar_series_summable
      hmom_Q
      hmom_R
      rfl
      hQ1
      rfl
      Qpoly_eval_le_mul
      Rpoly_eval_le_sq_mul
      Qpoly_eval_one_nonneg
      Rpoly_eval_one_nonneg
  -- 2. Boundary lower bound
  let K_req : ℝ := max X0 (4 * (C1 + 1) / (c0 * η))
  have hW_up : ∀ K_lo K_hi ε : ℝ, 0 < K_lo → K_lo ≤ K_hi → 0 < ε →
      ∃ Y : ℕ, 1 ≤ Y ∧ ∀ m y : ℕ, Y ≤ y → 1 ≤ m →
        let X := (m : ℝ) * (1 - A096537WFull.tOfQ ((m : ℝ) / (y : ℝ))) ^ 2
        K_lo ≤ X → X ≤ K_hi →
        A096537WFull.Wfun (m : ℝ) (y : ℝ) ≤
          (1 + ε) * ((m : ℝ) ^ (m - 1) / (m.factorial : ℝ)) * (y : ℝ) ^ m *
            (2 * X * Real.exp (X / 6)) := fun K_lo K_hi ε hKlo hK hε => by
    obtain ⟨Y, hY1, hbd⟩ := A096537Glue.W_boundary_upper
      (tOfQ := A096537WFull.tOfQ)
      (fun hq => A096537WFull.tOfQ_mem hq)
      (fun hq => A096537WFull.qFun_tOfQ hq)
      (fun h1 h2 => A096537Boundary.g_delta_upper h1 h2)
      hKlo hK hε
    refine ⟨Y, hY1, fun m y hy hm => ?_⟩
    have h1 := hbd m y hy hm
    refine fun hlo hhi => ?_
    have h2 := h1 hlo hhi
    convert h2 using 1
    unfold A096537WFull.Wfun A096537WFull.Lfun A096537WFull.phi A096537WFull.afun
      A096537WFull.hstar A096537WFull.DFun
    dsimp only
    have hsub : A096537WFull.tOfQ ((m : ℝ) / (y : ℝ)) - 1 = -(1 - A096537WFull.tOfQ ((m : ℝ) / (y : ℝ))) := by ring
    apply congrArg (fun x => 2 * Real.exp x / Real.Gamma (y : ℝ))
    rw [hsub]
  have hb_trunc : ∀ m y J : ℕ, 1 ≤ J → J < m →
      ∑ j ∈ Icc 1 J, (y : ℝ) ^ (m - j) * (A096537LagrangeFull.U_ps j).coeff (m - j) ≤
        A096537LagrangeFull.bR m y := fun m y J hJ hJm => by
    rw [A096537LagrangeFull.bR_eq_sum_U m y (by omega)]
    exact Finset.sum_le_sum_of_subset_of_nonneg
      (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Icc.mp hj; omega))
      (fun j _ _ => mul_nonneg (pow_nonneg (Nat.cast_nonneg y) _) ((A096537LagrangeFull.UWE_nonneg j).1 _))
  obtain ⟨K, Y, hK_req, hc0K_ge2, hY1, hboundary⟩ :=
    A096537Glue.boundary_lower_glue
      (bR := A096537LagrangeFull.bR)
      (A := A096537Analysis.A)
      (U_coeff := fun j n => (A096537LagrangeFull.U_ps j).coeff n)
      (tOfQ := A096537WFull.tOfQ)
      (Wfun := A096537WFull.Wfun)
      (η := η) (c0 := c0) (K_req := K_req)
      hη0 hη1 hc0_pos (by norm_num)
      (fun hq => A096537WFull.tOfQ_mem hq)
      (fun hq => A096537WFull.qFun_tOfQ hq)
      (fun m y _ hy => A096537WFull.Wfun_pos (Nat.cast_pos.mpr hy))
      A096537Analysis.A_nonneg
      hb_trunc
      (fun j hj ε hε => U_gauss_lower j hj hε)
      (A096537Boundary.f_partial_sum_lower A096537Analysis.A_nonneg A_lower hη0 (by norm_num))
      hW_up
  -- 3. Bulk lower induction
  have hK_X0 : X0 ≤ K := le_trans (le_max_left _ _) hK_req
  have hK_pos : 0 < K := lt_of_lt_of_le (by linarith) hK_X0
  have hK_M : 4 * (C1 + 1) / (c0 * K) ≤ η := by
    have h1 : 4 * (C1 + 1) / (c0 * η) ≤ K := le_trans (le_max_right _ _) hK_req
    rw [div_le_iff₀ (mul_pos hc0_pos hK_pos)]
    rw [div_le_iff₀ (mul_pos hc0_pos hη0)] at h1
    linarith
  have hbulk := A096537Assembly.bulk_lower_abstract
    (bR := A096537LagrangeFull.bR)
    (Wfun := A096537WFull.Wfun)
    (Xfun := A096537WFull.Xfun)
    (deltaFun := fun m y => 1 - A096537WFull.tOfQ (m / y))
    (η := η) (C1 := C1) (c0 := c0) (K := K) (X0 := X0) (Y := Y)
    hη0 hη1 hC1_pos hc0_pos hc0_le hY1 hK_pos hK_X0 hK_M
    (fun m y => by rw [bR_eq_b_cast]; exact_mod_cast A096537Disproof.b_nonneg m y)
    (fun m y _ hy => A096537WFull.Wfun_pos (Nat.cast_pos.mpr hy))
    (fun m y hm hy => by
      have hq : 0 < (m : ℝ) / (y : ℝ) := div_pos (Nat.cast_pos.mpr hm) (Nat.cast_pos.mpr hy)
      linarith [A096537WFull.tOfQ_lt_one hq])
    (fun m y hy hX => by
      by_contra hm2; push_neg at hm2
      have hy1 : 1 ≤ y := le_trans hY1 hy
      have hXle : A096537WFull.Xfun (m : ℝ) (y : ℝ) ≤ (m : ℝ) := by
        unfold A096537WFull.Xfun
        cases m with
        | zero => simp
        | succ k =>
          have hmy : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) / (y : ℝ) :=
            div_pos (Nat.cast_pos.mpr (by omega)) (Nat.cast_pos.mpr hy1)
          have ht := A096537WFull.tOfQ_mem hmy
          have hsq : (1 - A096537WFull.tOfQ (((k + 1 : ℕ) : ℝ) / (y : ℝ))) ^ 2 ≤ 1 := by
            have : 0 ≤ 1 - A096537WFull.tOfQ (((k + 1 : ℕ) : ℝ) / (y : ℝ)) := by linarith [ht.2]
            have : 1 - A096537WFull.tOfQ (((k + 1 : ℕ) : ℝ) / (y : ℝ)) ≤ 1 := by linarith [ht.1]
            nlinarith
          exact mul_le_of_le_one_right (Nat.cast_nonneg _) hsq
      have : (m : ℝ) < 2 := by exact_mod_cast hm2
      linarith)
    (fun m y hm2 => by
      have hsp := A096537Disproof.b_split_lower m y hm2
      have hcast : (∑ s ∈ Icc 1 ((m - 2) / 2), (A096537Disproof.b s y : ℝ) * (A096537Disproof.b (m - s) (y + 1) : ℝ)) ≤
          (A096537Disproof.b m y : ℝ) := by exact_mod_cast hsp
      simpa only [bR_eq_b_cast] using hcast)
    (fun m y s hm2 hy1 hs1 hs2 => by
      have hst := A096537WFull.Xfun_step_bounds (m := (m : ℝ)) (y := (y : ℝ)) (s := (s : ℝ))
        (Nat.cast_pos.mpr (by omega)) (by exact_mod_cast hy1) (Nat.cast_nonneg s)
        (by
          have : 2 * s ≤ m := by omega
          have : (2 * s : ℝ) ≤ (m : ℝ) := by exact_mod_cast this
          linarith)
      have hcm : ((m - s : ℕ) : ℝ) = (m : ℝ) - (s : ℝ) := Nat.cast_sub (by omega)
      have hcy : ((y + 1 : ℕ) : ℝ) = (y : ℝ) + 1 := by push_cast; rfl
      rw [hcm, hcy]
      refine ⟨?_, hst.2⟩
      dsimp only [c0]; linarith [hst.1])
    hboundary
    (fun m y hm2 hy1 hX => hlocal_raw m y hm2 hy1 hX)
  -- 4. Eventually Xfun m Y ≥ c0 * K as m → ∞
  have hX_Y_top : Tendsto (fun m : ℕ => A096537WFull.Xfun (m : ℝ) (Y : ℝ)) atTop atTop := by
    have hY_pos : (0 : ℝ) < (Y : ℝ) := Nat.cast_pos.mpr (by omega)
    have hq_top : Tendsto (fun m : ℕ => (m : ℝ) / (Y : ℝ)) atTop atTop :=
      (tendsto_natCast_atTop_atTop.atTop_mul_const (inv_pos.mpr hY_pos)).congr (fun m => by rw [div_eq_mul_inv])
    have ht_zero : Tendsto (fun m : ℕ => A096537WFull.tOfQ ((m : ℝ) / (Y : ℝ))) atTop (nhds 0) :=
      A096537WFull.tendsto_tOfQ_atTop.comp hq_top
    have hδ_one : Tendsto (fun m : ℕ => (1 - A096537WFull.tOfQ ((m : ℝ) / (Y : ℝ))) ^ 2) atTop (nhds 1) := by
      simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub ht_zero).pow 2
    exact Filter.Tendsto.atTop_mul_pos (by norm_num) tendsto_natCast_atTop_atTop hδ_one
  have hbase_Y : ∀ᶠ m : ℕ in atTop,
      1 - 2 * η ≤ A096537LagrangeFull.bR m Y / A096537WFull.Wfun (m : ℝ) (Y : ℝ) := by
    filter_upwards [hX_Y_top.eventually (eventually_ge_atTop (c0 * K))] with m hm
    exact hbulk m Y le_rfl hm
  -- 5. Finite descent from Y down to 1
  have hdesc1 := A096537Assembly.descent_lower_abstract
    (bR := A096537LagrangeFull.bR)
    (Wfun := A096537WFull.Wfun)
    (η := η) (Y := Y)
    hη0 hη1 hY1
    (fun m y => by rw [bR_eq_b_cast]; exact_mod_cast A096537Disproof.b_nonneg m y)
    (fun m y _ hy => A096537WFull.Wfun_pos (Nat.cast_pos.mpr hy))
    (fun m y hm => by
      have hd := A096537Disproof.b_descent_step m y hm
      have hcast : (y : ℝ) * (A096537Disproof.b m (y + 1) : ℝ) ≤ (A096537Disproof.b (m + 1) y : ℝ) := by
        exact_mod_cast hd
      simpa only [bR_eq_b_cast] using hcast)
    (fun y hy => A096537WFull.W_ratio_s1_tendsto (y : ℝ) (by exact_mod_cast hy))
    hbase_Y
  have hlower_W1 : ∀ᶠ m : ℕ in atTop,
      (1 - 3 * (1 / 2000 : ℝ)) * A096537WFull.Wfun (m : ℝ) 1 ≤ A096537LagrangeFull.bR m 1 := by
    filter_upwards [eventually_gt_atTop 0, hdesc1] with m hm hrat
    have hW1_pos : 0 < A096537WFull.Wfun (m : ℝ) 1 := A096537WFull.Wfun_pos (by norm_num)
    exact (le_div_iff₀ hW1_pos).mp hrat
  -- 6. Final contradiction!
  exact A096537Assembly.disproof_of_lower_abstract
    (a := OMA.S_oeis_a096537.a)
    (bR := A096537LagrangeFull.bR)
    (Wfun := A096537WFull.Wfun)
    (rho := A096537WFull.rho)
    (fun n hn => by
      rw [bR_eq_b_cast]
      have hle := A096537Disproof.b_le_a_div_fact n hn
      exact_mod_cast hle)
    A096537WFull.W_one_tendsto
    A096537Disproof.transfer_stirling
    hlower_W1
    A096537GaussianFull.final_constant_gt

end A096537Final

theorem OMA.disproof : ¬ (type_of% @OMA.S_oeis_a096537.main) :=
  A096537Final.disproof_main

