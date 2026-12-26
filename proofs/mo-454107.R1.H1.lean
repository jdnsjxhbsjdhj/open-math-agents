-- Credit: @longvvy
import OMAReductions.R_mo_454107_R1
import Mathlib

open OMA.S_mo_454107 MeasureTheory Real Complex Filter
open scoped FourierTransform RealInnerProductSpace Topology

private noncomputable def lag (k : ℕ) (u : ℝ) : ℝ :=
  ∑ j ∈ Finset.range (k + 1),
    (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)

private lemma gaussian_fourier_2d {c : ℝ} (hc : 0 < c) (ξ : Plane) :
    OMA.S_mo_454107.fourier (fun x : Plane => Real.exp (-Real.pi * c * ‖x‖ ^ 2)) ξ =
      ((c⁻¹ * Real.exp (-Real.pi * c⁻¹ * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
  have hb : 0 < ((Real.pi * c : ℝ) : ℂ).re := by
    simp only [Complex.ofReal_re]
    exact mul_pos Real.pi_pos hc
  have hfn : (fun x : Plane => ((Real.exp (-Real.pi * c * ‖x‖ ^ 2) : ℝ) : ℂ)) =
      fun x : Plane => Complex.exp (-((Real.pi * c : ℝ) : ℂ) * (‖x‖ : ℂ) ^ 2) := by
    ext x
    rw [Complex.ofReal_exp]
    congr 1
    push_cast
    ring
  rw [OMA.S_mo_454107.fourier, hfn, fourier_gaussian_innerProductSpace hb ξ]
  have hdim : Module.finrank ℝ Plane = 2 := by simp [Plane]
  rw [hdim]
  norm_num
  have h1 : (Real.pi : ℂ) / ((Real.pi : ℂ) * (c : ℂ)) = (c⁻¹ : ℝ) := by
    push_cast
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp [hpi, hc']
  have h2 : -((Real.pi : ℂ) ^ 2 * (‖ξ‖ : ℂ) ^ 2) / ((Real.pi : ℂ) * (c : ℂ)) =
      -((Real.pi : ℂ) * ((c : ℂ)⁻¹) * (‖ξ‖ : ℂ) ^ 2) := by
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
    have hc' : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc.ne'
    field_simp [hpi, hc']
  rw [h1, h2]
  push_cast
  rfl

private lemma hockey_stick (n j : ℕ) :
    ∑ m ∈ Finset.range (n + 1), Nat.choose (m + j) j = Nat.choose (n + j + 1) (j + 1) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih]
    simpa [Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using
      (Nat.choose_succ_succ (n + j + 1) j).symm

private lemma summable_choose_add_mul_pow {t : ℝ} (ht : |t| < 1 / 2) (j : ℕ) :
    Summable (fun m : ℕ => (Nat.choose (m + j) j : ℝ) * |t| ^ m) := by
  refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
    ((summable_geometric_of_lt_one (by positivity) (by linarith : 2 * |t| < 1)).mul_left ((2 : ℝ) ^ j))
  have hch : Nat.choose (m + j) j ≤ 2 ^ (m + j) := by
    have h := Finset.single_le_sum (f := fun k => Nat.choose (m + j) k)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega : j < m + j + 1))
    rwa [Nat.sum_range_choose] at h
  calc (Nat.choose (m + j) j : ℝ) * |t| ^ m
      ≤ (2 : ℝ) ^ (m + j) * |t| ^ m := mul_le_mul_of_nonneg_right (by exact_mod_cast hch) (by positivity)
    _ = (2 : ℝ) ^ j * (2 * |t|) ^ m := by rw [pow_add, mul_pow]; ring

private lemma hasSum_choose_add_mul_pow {t : ℝ} (ht : |t| < 1 / 2) (j : ℕ) :
    HasSum (fun m : ℕ => (Nat.choose (m + j) j : ℝ) * t ^ m) ((1 - t)⁻¹ ^ (j + 1)) := by
  have ht1 : |t| < 1 := by linarith
  induction j with
  | zero =>
    simpa using hasSum_geometric_of_abs_lt_one ht1
  | succ j ih =>
    have hgeo := hasSum_geometric_of_abs_lt_one ht1
    have hih_abs : Summable (fun m : ℕ => ‖(Nat.choose (m + j) j : ℝ) * t ^ m‖) :=
      (summable_choose_add_mul_pow ht j).congr fun m => by
        rw [Real.norm_eq_abs, abs_mul, abs_pow,
            abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (Nat.choose (m + j) j))]
    have hgeo_abs : Summable (fun m : ℕ => ‖t ^ m‖) :=
      (hasSum_geometric_of_abs_lt_one (r := |t|) (by simpa [abs_abs] using ht1)).summable.congr fun m => by
        rw [Real.norm_eq_abs, abs_pow]
    have htsum_eq := tsum_mul_tsum_eq_tsum_sum_range_of_summable_norm hih_abs hgeo_abs
    have hsum_term (n : ℕ) :
        ∑ m ∈ Finset.range (n + 1),
          ((Nat.choose (m + j) j : ℝ) * t ^ m) * t ^ (n - m) =
        (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * t ^ n := by
      calc ∑ m ∈ Finset.range (n + 1),
            ((Nat.choose (m + j) j : ℝ) * t ^ m) * t ^ (n - m)
          = (∑ m ∈ Finset.range (n + 1), (Nat.choose (m + j) j : ℝ)) * t ^ n := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun m hm => ?_
            have hmn : m ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
            rw [mul_assoc, ← pow_add, Nat.add_sub_cancel' hmn]
        _ = (Nat.choose (n + j + 1) (j + 1) : ℝ) * t ^ n := by
            congr 1; exact_mod_cast hockey_stick n j
        _ = (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * t ^ n := by
            rw [show n + j + 1 = n + (j + 1) by omega]
    have hsumm : Summable (fun n : ℕ => (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * t ^ n) :=
      Summable.of_norm_bounded (summable_choose_add_mul_pow ht (j + 1)) fun n => by
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), abs_pow]
    have hval : ∑' n : ℕ, (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * t ^ n =
        (1 - t)⁻¹ ^ (j + 2) := by
      calc ∑' n : ℕ, (Nat.choose (n + (j + 1)) (j + 1) : ℝ) * t ^ n
          = ∑' n : ℕ, ∑ m ∈ Finset.range (n + 1),
              ((Nat.choose (m + j) j : ℝ) * t ^ m) * t ^ (n - m) := by
            congr 1 with n; exact (hsum_term n).symm
        _ = (∑' m : ℕ, (Nat.choose (m + j) j : ℝ) * t ^ m) * (∑' m : ℕ, t ^ m) :=
            htsum_eq.symm
        _ = (1 - t)⁻¹ ^ (j + 1) * (1 - t)⁻¹ := by rw [ih.tsum_eq, hgeo.tsum_eq]
        _ = (1 - t)⁻¹ ^ (j + 2) := by rw [← pow_succ]
    rw [← hval]
    exact hsumm.hasSum

private lemma hasSum_choose_mul_pow {t : ℝ} (ht : |t| < 1 / 2) (j : ℕ) :
    HasSum (fun k : ℕ => (Nat.choose k j : ℝ) * t ^ k) ((1 - t)⁻¹ * (t / (1 - t)) ^ j) := by
  have hshift : HasSum (fun m : ℕ => (Nat.choose (m + j) j : ℝ) * t ^ (m + j))
      ((1 - t)⁻¹ * (t / (1 - t)) ^ j) := by
    have h := (hasSum_choose_add_mul_pow ht j).mul_right (t ^ j)
    have hval : (1 - t)⁻¹ ^ (j + 1) * t ^ j = (1 - t)⁻¹ * (t / (1 - t)) ^ j := by
      rw [div_eq_mul_inv, mul_pow, pow_succ]; ring
    rw [hval] at h
    exact h.congr_fun fun m => by rw [pow_add]; ring
  have hzero : ∀ k < j, (Nat.choose k j : ℝ) * t ^ k = 0 := fun k hk => by
    simp [Nat.choose_eq_zero_of_lt hk]
  exact (hasSum_nat_add_iff' j).mp (by
    simpa [Finset.sum_eq_zero (fun k hk => hzero k (Finset.mem_range.mp hk))] using hshift)

private lemma lag_abs_bound (k : ℕ) {u : ℝ} (hu : 0 ≤ u) :
    |lag k u| ≤ 5 ^ k * Real.exp (u / 4) := by
  unfold lag
  have hexp_term (j : ℕ) : (u / 4) ^ j / (Nat.factorial j : ℝ) ≤ Real.exp (u / 4) :=
    Real.pow_div_factorial_le_exp (u / 4) (by positivity) j
  calc |∑ j ∈ Finset.range (k + 1),
          (-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)|
      ≤ ∑ j ∈ Finset.range (k + 1),
          |(-1 : ℝ) ^ j * (Nat.choose k j : ℝ) * u ^ j / (Nat.factorial j : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((u / 4) ^ j / (Nat.factorial j : ℝ)) * 4 ^ j := by
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
            abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hu j),
            abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)), div_pow]
        field_simp
    _ ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * Real.exp (u / 4) * 4 ^ j := by
        refine Finset.sum_le_sum fun j _ => ?_
        have h := hexp_term j
        gcongr
    _ = (∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) *
          Real.exp (u / 4) := by
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun j _ => by ring
    _ = (4 + 1 : ℝ) ^ k * Real.exp (u / 4) := by rw [← add_pow]
    _ = 5 ^ k * Real.exp (u / 4) := by norm_num

private lemma lag_gen_hasSum {t u : ℝ} (ht : |t| < 1 / 6) (hu : 0 ≤ u) :
    HasSum (fun k : ℕ => t ^ k * lag k u) ((1 - t)⁻¹ * Real.exp (-(u * t / (1 - t)))) := by
  have ht1 : |t| < 1 / 2 := by linarith
  let F : ℕ × ℕ → ℝ := fun p =>
    (-1 : ℝ) ^ p.2 * (Nat.choose p.1 p.2 : ℝ) * u ^ p.2 / (Nat.factorial p.2 : ℝ) * t ^ p.1
  have hF_abs_k (k : ℕ) : Summable (fun j : ℕ => |F (k, j)|) :=
    summable_of_ne_finset_zero (s := Finset.range (k + 1)) fun j hj => by
      have hk : k < j := by simp [Finset.mem_range] at hj; omega
      simp [F, Nat.choose_eq_zero_of_lt hk]
  have hF_abs_sum_k (k : ℕ) : ∑' j : ℕ, |F (k, j)| ≤ (5 * |t|) ^ k * Real.exp (u / 4) := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => by
      have hk : k < j := by simp [Finset.mem_range] at hj; omega
      simp [F, Nat.choose_eq_zero_of_lt hk]]
    have h1 : ∑ j ∈ Finset.range (k + 1), |F (k, j)| =
        |t| ^ k * ∑ j ∈ Finset.range (k + 1),
          (Nat.choose k j : ℝ) * ((u / 4) ^ j / (Nat.factorial j : ℝ)) * 4 ^ j := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp [F]
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_of_nonneg (Nat.cast_nonneg _), abs_of_nonneg (pow_nonneg hu j),
          abs_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos j)), abs_pow, div_pow]
      field_simp
    rw [h1]
    have h2 : ∑ j ∈ Finset.range (k + 1),
        (Nat.choose k j : ℝ) * ((u / 4) ^ j / (Nat.factorial j : ℝ)) * 4 ^ j ≤
        5 ^ k * Real.exp (u / 4) := by
      calc ∑ j ∈ Finset.range (k + 1),
            (Nat.choose k j : ℝ) * ((u / 4) ^ j / (Nat.factorial j : ℝ)) * 4 ^ j
          ≤ ∑ j ∈ Finset.range (k + 1), (Nat.choose k j : ℝ) * Real.exp (u / 4) * 4 ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have := Real.pow_div_factorial_le_exp (u / 4) (by positivity) j
            gcongr
        _ = (∑ j ∈ Finset.range (k + 1), (4 : ℝ) ^ j * (1 : ℝ) ^ (k - j) * (Nat.choose k j : ℝ)) *
              Real.exp (u / 4) := by
            rw [Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ => by ring
        _ = (4 + 1 : ℝ) ^ k * Real.exp (u / 4) := by rw [← add_pow]
        _ = 5 ^ k * Real.exp (u / 4) := by norm_num
    calc |t| ^ k * _ ≤ |t| ^ k * (5 ^ k * Real.exp (u / 4)) := by gcongr
      _ = (5 * |t|) ^ k * Real.exp (u / 4) := by rw [mul_pow]; ring
  have hF_abs_prod : Summable (fun p : ℕ × ℕ => |F p|) := by
    refine (summable_prod_of_nonneg (fun p => abs_nonneg _)).mpr ⟨hF_abs_k, ?_⟩
    exact Summable.of_nonneg_of_le
      (fun k => tsum_nonneg fun _ => abs_nonneg _)
      hF_abs_sum_k
      ((summable_geometric_of_lt_one (by positivity) (by linarith : 5 * |t| < 1)).mul_right _)
  have hF_prod : Summable F := hF_abs_prod.of_abs
  have hrow (k : ℕ) : ∑' j : ℕ, F (k, j) = t ^ k * lag k u := by
    rw [tsum_eq_sum (s := Finset.range (k + 1)) fun j hj => by
      have hk : k < j := by simp [Finset.mem_range] at hj; omega
      simp [F, Nat.choose_eq_zero_of_lt hk]]
    unfold lag
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => by dsimp [F]; ring
  have hcol (j : ℕ) : ∑' k : ℕ, F (k, j) =
      (1 - t)⁻¹ * ((-(u * t / (1 - t))) ^ j / (Nat.factorial j : ℝ)) := by
    have heq : (fun k : ℕ => F (k, j)) =
        fun k : ℕ => ((-u) ^ j / (Nat.factorial j : ℝ)) * ((Nat.choose k j : ℝ) * t ^ k) := by
      ext k; dsimp [F]; rw [show (-u : ℝ) = (-1 : ℝ) * u by ring, mul_pow]; ring
    rw [heq, tsum_mul_left, (hasSum_choose_mul_pow ht1 j).tsum_eq]
    have hpow : (-(u * t / (1 - t))) ^ j = (-u) ^ j * (t / (1 - t)) ^ j := by
      rw [show -(u * t / (1 - t)) = (-u) * (t / (1 - t)) by ring, mul_pow]
    rw [hpow]; ring
  have hsum_k : Summable (fun k : ℕ => t ^ k * lag k u) := by
    refine Summable.of_norm_bounded
      ((summable_geometric_of_lt_one (by positivity) (by linarith : 5 * |t| < 1)).mul_right
        (Real.exp (u / 4))) fun k => ?_
    rw [Real.norm_eq_abs, abs_mul, abs_pow]
    calc |t| ^ k * |lag k u|
        ≤ |t| ^ k * (5 ^ k * Real.exp (u / 4)) := by
          gcongr; exact lag_abs_bound k hu
      _ = (5 * |t|) ^ k * Real.exp (u / 4) := by rw [mul_pow]; ring
  have hF_col_abs (j : ℕ) : Summable (fun k : ℕ => |F (k, j)|) := by
    have hsh := (summable_choose_add_mul_pow ht1 j).mul_left
      (u ^ j / (Nat.factorial j : ℝ) * |t| ^ j)
    exact (summable_nat_add_iff j).mp (hsh.congr fun m => by
      dsimp [F]
      rw [abs_mul, abs_div, abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow,
          one_mul, abs_pow, abs_pow,
          abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _), abs_of_nonneg hu,
          abs_of_pos (Nat.cast_pos (α := ℝ).mpr (Nat.factorial_pos j)), pow_add]
      ring)
  have hval : ∑' k : ℕ, t ^ k * lag k u = (1 - t)⁻¹ * Real.exp (-(u * t / (1 - t))) := by
    have hcomm : (∑' k : ℕ, ∑' j : ℕ, F (k, j)) = ∑' j : ℕ, ∑' k : ℕ, F (k, j) :=
      (Summable.tsum_comm' (f := fun k j => F (k, j)) hF_prod
        (fun k => (hF_abs_k k).of_abs) (fun j => (hF_col_abs j).of_abs)).symm
    calc ∑' k : ℕ, t ^ k * lag k u
        = ∑' k : ℕ, ∑' j : ℕ, F (k, j) := by congr 1 with k; exact (hrow k).symm
      _ = ∑' j : ℕ, ∑' k : ℕ, F (k, j) := hcomm
      _ = ∑' j : ℕ, (1 - t)⁻¹ * ((-(u * t / (1 - t))) ^ j / (Nat.factorial j : ℝ)) := by
          congr 1 with j; exact hcol j
      _ = (1 - t)⁻¹ * ∑' j : ℕ, (-(u * t / (1 - t))) ^ j / (Nat.factorial j : ℝ) :=
          tsum_mul_left
      _ = (1 - t)⁻¹ * Real.exp (-(u * t / (1 - t))) := by
          congr 1
          rw [Real.exp_eq_exp_ℝ]
          exact (NormedSpace.expSeries_div_hasSum_exp (-(u * t / (1 - t)))).tsum_eq
  rw [← hval]
  exact hsum_k.hasSum

private lemma eq_of_tsum_pow_eq {a b : ℕ → ℂ} {r : ℝ} (hr : 0 < r)
    (ha : Summable (fun k : ℕ => ‖a k‖ * r ^ k))
    (hb : Summable (fun k : ℕ => ‖b k‖ * r ^ k))
    (heq : ∀ t : ℝ, |t| < r → (∑' k : ℕ, a k * (t : ℂ) ^ k) = ∑' k : ℕ, b k * (t : ℂ) ^ k) :
    ∀ k : ℕ, a k = b k := by
  let d : ℕ → ℂ := fun k => a k - b k
  have hd_sum : Summable (fun k : ℕ => ‖d k‖ * r ^ k) :=
    Summable.of_nonneg_of_le (fun _ => by positivity)
      (fun k => by
        rw [← add_mul]
        exact mul_le_mul_of_nonneg_right (norm_sub_le (a k) (b k)) (pow_nonneg hr.le k))
      (ha.add hb)
  have hd_zero (t : ℝ) (ht : |t| < r) : ∑' k : ℕ, d k * (t : ℂ) ^ k = 0 := by
    have hsat : Summable (fun k : ℕ => a k * (t : ℂ) ^ k) :=
      Summable.of_norm_bounded ha fun k => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le k) (norm_nonneg _)
    have hsbt : Summable (fun k : ℕ => b k * (t : ℂ) ^ k) :=
      Summable.of_norm_bounded hb fun k => by
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le k) (norm_nonneg _)
    have : (fun k : ℕ => d k * (t : ℂ) ^ k) =
        fun k : ℕ => a k * (t : ℂ) ^ k - b k * (t : ℂ) ^ k := by
      ext k; dsimp [d]; ring
    rw [this, hsat.tsum_sub hsbt, heq t ht, sub_self]
  have hkill : ∀ n : ℕ, d n = 0 := by
    intro n
    induction n using Nat.strongRecOn with
    | ind n ih =>
      let g : ℝ → ℂ := fun t => ∑' m : ℕ, d (m + n) * (t : ℂ) ^ m
      have hgm_sum : Summable (fun m : ℕ => ‖d (m + n)‖ * (r / 2) ^ m) := by
        have hshift := (summable_nat_add_iff n).mpr hd_sum
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun m => ?_)
          (hshift.mul_right (r ^ n)⁻¹)
        have hle : (r / 2) ^ m ≤ r ^ m := pow_le_pow_left₀ (by positivity) (by linarith) m
        calc ‖d (m + n)‖ * (r / 2) ^ m
            ≤ ‖d (m + n)‖ * r ^ m := mul_le_mul_of_nonneg_left hle (norm_nonneg _)
          _ = ‖d (m + n)‖ * r ^ (m + n) * (r ^ n)⁻¹ := by
              rw [pow_add]; field_simp [hr.ne']
      have hg_cont : ContinuousOn g (Set.Icc (-(r / 2)) (r / 2)) := by
        refine continuousOn_tsum (fun m => by fun_prop) hgm_sum fun m t ht => ?_
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) (abs_le.mpr ht) m)
          (norm_nonneg _)
      have hg_zero_ne (t : ℝ) (ht : |t| < r) (ht0 : t ≠ 0) : g t = 0 := by
        have h0 := hd_zero t ht
        have hs : Summable (fun k : ℕ => d k * (t : ℂ) ^ k) :=
          Summable.of_norm_bounded hd_sum fun k => by
            rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs]
            exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg t) ht.le k)
              (norm_nonneg _)
        rw [← hs.sum_add_tsum_nat_add n,
            Finset.sum_eq_zero (fun k hk => by simp [ih k (Finset.mem_range.mp hk)]),
            zero_add] at h0
        have hfac : ∑' m : ℕ, d (m + n) * (t : ℂ) ^ (m + n) = (t : ℂ) ^ n * g t := by
          dsimp [g]
          rw [← tsum_mul_left]
          congr 1 with m; rw [pow_add]; ring
        rw [hfac] at h0
        exact (mul_eq_zero.mp h0).resolve_left
          (pow_ne_zero n (Complex.ofReal_ne_zero.mpr ht0))
      have hg_lim : Tendsto (fun k : ℕ => g (r / (2 * ((k : ℝ) + 1)))) atTop (𝓝 (g 0)) := by
        have hmem : ∀ k : ℕ, r / (2 * ((k : ℝ) + 1)) ∈ Set.Icc (-(r / 2)) (r / 2) := fun k => by
          have hk : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
          constructor
          · linarith [show 0 ≤ r / (2 * ((k : ℝ) + 1)) by positivity]
          · exact div_le_div_of_nonneg_left hr.le (by positivity) (by linarith)
        have h0mem : (0 : ℝ) ∈ Set.Icc (-(r / 2)) (r / 2) := ⟨by linarith, by linarith⟩
        have htend : Tendsto (fun k : ℕ => r / (2 * ((k : ℝ) + 1))) atTop (𝓝 0) :=
          (tendsto_const_nhds.div_atTop
            (tendsto_atTop_add_const_right atTop 1 tendsto_natCast_atTop_atTop |>.const_mul_atTop
              (by norm_num : (0 : ℝ) < 2)))
        exact (hg_cont.continuousWithinAt h0mem).tendsto.comp
          (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ htend
            (Eventually.of_forall hmem))
      have hg_eq0 : Tendsto (fun k : ℕ => g (r / (2 * ((k : ℝ) + 1)))) atTop (𝓝 0) := by
        have hconst : (fun k : ℕ => g (r / (2 * ((k : ℝ) + 1)))) = fun _ => (0 : ℂ) := by
          ext k
          have hpos : 0 < r / (2 * ((k : ℝ) + 1)) := by positivity
          have hlt : r / (2 * ((k : ℝ) + 1)) < r := by
            rw [div_lt_iff₀ (by positivity)]
            nlinarith [Nat.cast_nonneg (α := ℝ) k]
          exact hg_zero_ne _ (by rwa [abs_of_pos hpos]) hpos.ne'
        rw [hconst]; exact tendsto_const_nhds
      have hg0 : g 0 = 0 := tendsto_nhds_unique hg_lim hg_eq0
      have hgd : g 0 = d n := by
        dsimp [g]
        rw [tsum_eq_single 0]
        · simp
        · intro m hm; simp [zero_pow hm]
      rw [← hgd, hg0]
  exact fun k => sub_eq_zero.mp (hkill k)

theorem OMA.solution : OMA.R_mo_454107_R1.H1 := by
  change ∀ (k : ℕ) (ξ : Plane),
    OMA.S_mo_454107.fourier
      (fun x : Plane => lag k (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)) ξ =
    (((-1 : ℝ) ^ k * (lag k (2 * Real.pi * ‖ξ‖ ^ 2) * Real.exp (-Real.pi * ‖ξ‖ ^ 2)) : ℝ) : ℂ)
  let φ : ℕ → Plane → ℝ := fun k x =>
    lag k (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2)
  intro k ξ
  have hgauss_int : Integrable (fun x : Plane => Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) := by
    have hb : 0 < ((Real.pi / 2 : ℝ) : ℂ).re := by
      simp only [Complex.ofReal_re]; linarith [Real.pi_pos]
    have h := (GaussianFourier.integrable_cexp_neg_mul_sq_norm_add hb (0 : ℂ) (0 : Plane)).norm
    refine Integrable.congr h (Eventually.of_forall fun x => ?_)
    simp only [zero_mul, add_zero, neg_mul, Complex.norm_exp, Complex.neg_re,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    have hnorm : ((‖x‖ : ℂ) ^ 2).re = ‖x‖ ^ 2 := by
      rw [← Complex.ofReal_pow, Complex.ofReal_re]
    rw [hnorm]
  have hφ_bound (j : ℕ) (x : Plane) :
      |φ j x| ≤ 5 ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
    dsimp [φ]
    rw [abs_mul, abs_of_pos (Real.exp_pos _)]
    have hb := lag_abs_bound j (u := 2 * Real.pi * ‖x‖ ^ 2) (by positivity)
    calc |lag j (2 * Real.pi * ‖x‖ ^ 2)| * Real.exp (-Real.pi * ‖x‖ ^ 2)
        ≤ (5 ^ j * Real.exp (2 * Real.pi * ‖x‖ ^ 2 / 4)) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
          gcongr
      _ = 5 ^ j * Real.exp (2 * Real.pi * ‖x‖ ^ 2 / 4 + (-Real.pi * ‖x‖ ^ 2)) := by
          rw [mul_assoc, ← Real.exp_add]
      _ = 5 ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by congr 2; ring
  let I0 : ℝ := ∫ x : Plane, Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)
  have hφ_int (j : ℕ) : Integrable (fun x : Plane =>
      Real.fourierChar (-⟪x, ξ⟫) • (φ j x : ℂ)) := by
    have hcont : Continuous (fun x : Plane => Real.fourierChar (-⟪x, ξ⟫) • (φ j x : ℂ)) := by
      have h1 : Continuous (fun x : Plane => Real.fourierChar (-⟪x, ξ⟫)) :=
        Real.continuous_fourierChar.comp
          (continuous_inner.comp (continuous_id.prodMk continuous_const)).neg
      have hlag : Continuous (lag j) := continuous_finsetSum _ fun m _ => by fun_prop
      have h2 : Continuous (fun x : Plane => (φ j x : ℂ)) :=
        Complex.continuous_ofReal.comp ((hlag.comp (by fun_prop)).mul (by fun_prop))
      exact h1.smul h2
    refine (hgauss_int.const_mul (5 ^ j)).mono' hcont.aestronglyMeasurable
      (Eventually.of_forall fun x => ?_)
    rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
    exact hφ_bound j x
  have hfourier_bound (j : ℕ) : ‖OMA.S_mo_454107.fourier (φ j) ξ‖ ≤ 5 ^ j * I0 := by
    rw [OMA.S_mo_454107.fourier, Real.fourier_eq]
    calc ‖∫ x : Plane, Real.fourierChar (-⟪x, ξ⟫) • (φ j x : ℂ)‖
        ≤ ∫ x : Plane, ‖Real.fourierChar (-⟪x, ξ⟫) • (φ j x : ℂ)‖ :=
          norm_integral_le_integral_norm _
      _ ≤ ∫ x : Plane, 5 ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) :=
          integral_mono (hφ_int j).norm (hgauss_int.const_mul _) fun x => by
            rw [Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
            exact hφ_bound j x
      _ = 5 ^ j * I0 := integral_const_mul _ _
  have hpow_eq (t : ℝ) (ht : |t| < 1 / 6) :
      (∑' j : ℕ, OMA.S_mo_454107.fourier (φ j) ξ * (t : ℂ) ^ j) =
      ∑' j : ℕ, (((-1 : ℝ) ^ j * φ j ξ : ℝ) : ℂ) * (t : ℂ) ^ j := by
    have h1t : 0 < 1 - t := by linarith [(abs_lt.mp ht).2]
    have h1pt : 0 < 1 + t := by linarith [(abs_lt.mp ht).1]
    let F : ℕ → Plane → ℂ := fun j x =>
      ((t : ℂ) ^ j) * (Real.fourierChar (-⟪x, ξ⟫) • (φ j x : ℂ))
    have hF_int (j : ℕ) : Integrable (F j) := (hφ_int j).const_mul _
    have hF_int_sum : Summable (fun j : ℕ => ∫ x : Plane, ‖F j x‖) := by
      refine Summable.of_nonneg_of_le (fun _ => integral_nonneg fun _ => norm_nonneg _)
        (fun j => ?_)
        ((summable_geometric_of_lt_one (by positivity) (by linarith : 5 * |t| < 1)).mul_right I0)
      have hle : ∀ x : Plane, ‖F j x‖ ≤ (5 * |t|) ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by
        intro x
        dsimp [F]
        rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_eq_abs,
            Circle.norm_smul, Complex.norm_real, Real.norm_eq_abs]
        calc |t| ^ j * |φ j x|
            ≤ |t| ^ j * (5 ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2)) := by
              gcongr; exact hφ_bound j x
          _ = (5 * |t|) ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) := by rw [mul_pow]; ring
      calc ∫ x : Plane, ‖F j x‖
          ≤ ∫ x : Plane, (5 * |t|) ^ j * Real.exp (-(Real.pi / 2) * ‖x‖ ^ 2) :=
            integral_mono (hF_int j).norm (hgauss_int.const_mul _) hle
        _ = (5 * |t|) ^ j * I0 := integral_const_mul _ _
    have hgen_pt (x : Plane) :
        ∑' j : ℕ, F j x =
        (((1 - t)⁻¹ : ℝ) : ℂ) *
          (Real.fourierChar (-⟪x, ξ⟫) •
            ((Real.exp (-Real.pi * ((1 + t) / (1 - t)) * ‖x‖ ^ 2) : ℝ) : ℂ)) := by
      have hrew : (fun j : ℕ => F j x) =
          fun j : ℕ => Real.fourierChar (-⟪x, ξ⟫) • ((t ^ j * φ j x : ℝ) : ℂ) := by
        ext j; dsimp [F]; simp only [Circle.smul_def, smul_eq_mul, Complex.ofReal_mul, Complex.ofReal_pow]
        ring
      have hsum_x : ∑' j : ℕ, t ^ j * φ j x =
          (1 - t)⁻¹ * Real.exp (-Real.pi * ((1 + t) / (1 - t)) * ‖x‖ ^ 2) := by
        have hg := (lag_gen_hasSum ht (u := 2 * Real.pi * ‖x‖ ^ 2) (by positivity)).mul_right
          (Real.exp (-Real.pi * ‖x‖ ^ 2))
        have harg : -(2 * Real.pi * ‖x‖ ^ 2 * t / (1 - t)) + -Real.pi * ‖x‖ ^ 2 =
            -Real.pi * ((1 + t) / (1 - t)) * ‖x‖ ^ 2 := by
          field_simp [h1t.ne']; ring
        have hval := hg.tsum_eq
        calc ∑' j : ℕ, t ^ j * φ j x
            = ∑' j : ℕ, t ^ j * lag j (2 * Real.pi * ‖x‖ ^ 2) * Real.exp (-Real.pi * ‖x‖ ^ 2) := by
              congr 1 with j; dsimp [φ]; ring
          _ = (1 - t)⁻¹ * Real.exp (-(2 * Real.pi * ‖x‖ ^ 2 * t / (1 - t))) *
                Real.exp (-Real.pi * ‖x‖ ^ 2) := hval
          _ = (1 - t)⁻¹ * Real.exp (-Real.pi * ((1 + t) / (1 - t)) * ‖x‖ ^ 2) := by
              rw [mul_assoc, ← Real.exp_add, harg]
      rw [hrew]
      simp only [Circle.smul_def, smul_eq_mul]
      rw [tsum_mul_left, ← Complex.ofReal_tsum, hsum_x]
      simp only [Complex.ofReal_mul]; ring
    have hlhs : (∑' j : ℕ, OMA.S_mo_454107.fourier (φ j) ξ * (t : ℂ) ^ j) =
        (((1 - t)⁻¹ : ℝ) : ℂ) *
          OMA.S_mo_454107.fourier
            (fun x : Plane => Real.exp (-Real.pi * ((1 + t) / (1 - t)) * ‖x‖ ^ 2)) ξ := by
      have hterm (j : ℕ) : OMA.S_mo_454107.fourier (φ j) ξ * (t : ℂ) ^ j = ∫ x : Plane, F j x := by
        rw [OMA.S_mo_454107.fourier, Real.fourier_eq, mul_comm, ← integral_const_mul]
      simp_rw [hterm]
      rw [integral_tsum_of_summable_integral_norm hF_int hF_int_sum]
      simp_rw [hgen_pt]
      rw [integral_const_mul, OMA.S_mo_454107.fourier, Real.fourier_eq]
    have hrhs_gauss := gaussian_fourier_2d (c := (1 + t) / (1 - t)) (by positivity) ξ
    have hRHS_eq : (((1 - t)⁻¹ : ℝ) : ℂ) *
        ((((1 + t) / (1 - t))⁻¹ *
          Real.exp (-Real.pi * ((1 + t) / (1 - t))⁻¹ * ‖ξ‖ ^ 2) : ℝ) : ℂ) =
        (((1 - (-t))⁻¹ * Real.exp (-(2 * Real.pi * ‖ξ‖ ^ 2 * (-t) / (1 - (-t)))) *
          Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_mul]
      congr 1
      have hinv : (1 - t)⁻¹ * ((1 + t) / (1 - t))⁻¹ = (1 - (-t))⁻¹ := by
        field_simp [h1t.ne', h1pt.ne']; ring
      rw [← mul_assoc, hinv, show -Real.pi * ((1 + t) / (1 - t))⁻¹ * ‖ξ‖ ^ 2 =
          -(2 * Real.pi * ‖ξ‖ ^ 2 * (-t) / (1 - (-t))) + -Real.pi * ‖ξ‖ ^ 2 by
        field_simp [h1t.ne', h1pt.ne']; ring, Real.exp_add]
      ring
    have hrhs_sum : ∑' j : ℕ, (((-1 : ℝ) ^ j * φ j ξ : ℝ) : ℂ) * (t : ℂ) ^ j =
        (((1 - (-t))⁻¹ * Real.exp (-(2 * Real.pi * ‖ξ‖ ^ 2 * (-t) / (1 - (-t)))) *
          Real.exp (-Real.pi * ‖ξ‖ ^ 2) : ℝ) : ℂ) := by
      have hg := (lag_gen_hasSum (t := -t) (by simpa [abs_neg] using ht)
        (u := 2 * Real.pi * ‖ξ‖ ^ 2) (by positivity)).mul_right
        (Real.exp (-Real.pi * ‖ξ‖ ^ 2))
      rw [← hg.tsum_eq, Complex.ofReal_tsum]
      congr 1 with j
      rw [← Complex.ofReal_pow, ← Complex.ofReal_mul]
      congr 1
      dsimp [φ]
      rw [show (-t : ℝ) = (-1 : ℝ) * t by ring, mul_pow]
      ring
    rw [hlhs, hrhs_gauss, hRHS_eq, hrhs_sum]
  have ha_sum : Summable (fun j : ℕ => ‖OMA.S_mo_454107.fourier (φ j) ξ‖ * (1 / 6 : ℝ) ^ j) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (5 : ℝ) / 6 < 1)).mul_right I0)
    calc ‖OMA.S_mo_454107.fourier (φ j) ξ‖ * (1 / 6 : ℝ) ^ j
        ≤ (5 ^ j * I0) * (1 / 6 : ℝ) ^ j := by gcongr; exact hfourier_bound j
      _ = (5 / 6 : ℝ) ^ j * I0 := by rw [mul_right_comm, ← mul_pow]; norm_num
  have hb_sum : Summable (fun j : ℕ => ‖(((-1 : ℝ) ^ j * φ j ξ : ℝ) : ℂ)‖ * (1 / 6 : ℝ) ^ j) := by
    refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun j => ?_)
      ((summable_geometric_of_lt_one (by norm_num) (by norm_num : (5 : ℝ) / 6 < 1)).mul_right
        (Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)))
    rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    calc |φ j ξ| * (1 / 6 : ℝ) ^ j
        ≤ (5 ^ j * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2)) * (1 / 6 : ℝ) ^ j := by
          gcongr; exact hφ_bound j ξ
      _ = (5 / 6 : ℝ) ^ j * Real.exp (-(Real.pi / 2) * ‖ξ‖ ^ 2) := by
          rw [mul_right_comm, ← mul_pow]; norm_num
  exact eq_of_tsum_pow_eq (by norm_num : (0 : ℝ) < 1 / 6) ha_sum hb_sum hpow_eq k
