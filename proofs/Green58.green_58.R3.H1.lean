import OMAReductions.R_Green58_green_58_R3

/-
# Large-Sieve Mean Estimate for Modular Convolutions (`Green58.green_58.R3.H1`)

Proves `OMA.R_Green58_green_58_R3.H1`: for the two parameter regimes
`(a, d, M) ∈ {(0.251, 0.605, 0.0629), (0.37, 0.548, 0.134)}`, eventually for all large `N`,
every set `D ⊆ [1, 2N]` with `|D| ≥ N^d` and arbitrary residue masks `S p, T p ⊆ ZMod p`
satisfying `|S p| + |T p| ≤ p` for primes `p ∈ (10000, N^a]` satisfy
`∑ p ∈ P, log p * ∑ s ∈ D, (S p * T p)(s) / p^2 ≤ M * log N * |D|`.

## Proof outline
1. **Elementary Mertens estimates** (`sum_log_div_le_nat`, `sum_log_div_interval_ge`,
   `sum_log_div_sq_interval_le`), combining Legendre's `p^(N/p) ∣ N!` with `R3.theta_bound`
   and `R3.sum_log_div_ge_nat`.
2. **Discrete Fourier expansion on `ZMod p`** (`addConv_fourier`, `sum_norm_cCoeff_le`,
   `sum_norm_sq_cCoeff_le`): decomposes `((S p).addConvolution (T p) s) / p` into its mean
   `|S p| |T p| / p^2 ≤ 1/4` plus non-principal frequencies with `ℓ¹` and `ℓ²` norms `≤ 1/2`.
3. **Elementary dual large sieve** (`dual_large_sieve`): via a discrete trapezoidal weight
   `trapW N H` (`H = ⌈1/δ⌉`), geometric sum bounds, `4 * distToInt ξ ≤ ‖eC ξ - 1‖`,
   telescoping `∑ 1/k^2 ≤ 2`, and Schur's test, without any integration or measure theory.
4. **Good-scale moment estimate** (`good_scale_bound`): on any prime band `(N^{u1}, N^{u2}]`
   with integer `m ≥ 2` satisfying `1 - d < m * u1` and `m * (2 * u2 - u1) < d`, the `2m`-th
   power-mean on `D` splits `Ψ(s)^m` into distinct-prime tuples (handled by `dual_large_sieve`
   and prime-fraction uniqueness up to `S_m`) and repeated-prime tuples (uniformly `O((log N)^m / N^{u1})`).
5. **Explicit good-scale covering**: a geometric chain below the threshold plus finitely many
   subdivided compact intervals covers `[0.0002, 0.251]` (Case 1) and
   `[0.001, 0.109] ∪ [0.114, 0.136] ∪ [0.151, 0.182] ∪ [0.227, 0.273]` (Case 2).
-/

namespace Green58R3H1

open Finset Filter Real
open scoped Pointwise Classical BigOperators

/- ## Section 1: Elementary Mertens Upper, Interval, and `1/p^2` Bounds -/

private lemma pow_div_dvd_factorial {p N : ℕ} (hp : p.Prime) :
    p ^ (N / p) ∣ N.factorial := by
  let S : Finset ℕ := (Finset.Icc 1 (N / p)).image (fun k => k * p)
  have hSsub : S ⊆ Finset.Icc 1 N := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨hk1, hk2⟩ := Finset.mem_Icc.mp hk
    refine Finset.mem_Icc.mpr ⟨?_, ?_⟩
    · exact Nat.mul_pos hk1 hp.pos
    · exact (Nat.mul_le_mul_right p hk2).trans (Nat.div_mul_le_self N p)
  have hprod_dvd : (∏ x ∈ S, x) ∣ N.factorial := by
    have hfac : N.factorial = ∏ x ∈ Finset.Icc 1 N, x := by
      have hI : Finset.Icc 1 N = Finset.Ico 1 (N + 1) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
      rw [hI, Finset.prod_Ico_id_eq_factorial]
    rw [hfac]
    exact Finset.prod_dvd_prod_of_subset S (Finset.Icc 1 N) id hSsub
  have hinj : Set.InjOn (fun k => k * p) (Finset.Icc 1 (N / p) : Set ℕ) := by
    intro a _ b _ hab
    exact Nat.eq_of_mul_eq_mul_right hp.pos hab
  have hSprod : ∏ x ∈ S, x = (∏ k ∈ Finset.Icc 1 (N / p), k) * p ^ (N / p) := by
    rw [Finset.prod_image hinj, Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc]
    simp
  exact dvd_trans (dvd_mul_left _ _) (hSprod ▸ hprod_dvd)

private lemma div_le_factorial_factorization {p N : ℕ} (hp : p.Prime) :
    N / p ≤ N.factorial.factorization p := by
  exact (hp.pow_dvd_iff_le_factorization (Nat.factorial_ne_zero N)).mp (pow_div_dvd_factorial hp)

private lemma log_factorial_le (N : ℕ) :
    Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
  have hfac : N.factorial ≤ N ^ N := Nat.factorial_le_pow N
  have h1 : (0 : ℝ) < N.factorial := by positivity
  have h2 : (N.factorial : ℝ) ≤ (N : ℝ) ^ N := by exact_mod_cast hfac
  calc Real.log (N.factorial : ℝ)
      ≤ Real.log ((N : ℝ) ^ N) := Real.log_le_log h1 h2
    _ = (N : ℝ) * Real.log (N : ℝ) := by rw [Real.log_pow]

lemma sum_log_div_le_nat (N : ℕ) (hN : 1 ≤ N) :
    ∑ p ∈ Nat.primesLE N, Real.log p / p ≤ Real.log N + 4 := by
  have hNr : (0 : ℝ) < N := by exact_mod_cast hN
  have hlow : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / p) -
      (∑ p ∈ Nat.primesLE N, Real.log p) ≤ Real.log (N.factorial : ℝ) := by
    rw [OMA.R_Green58_green_58_R3.log_factorial_eq_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    apply Finset.sum_le_sum
    intro p hp
    have hpp : p.Prime := (Nat.mem_primesLE.mp hp).2
    have hlogp : 0 ≤ Real.log p := OMA.R_Green58_green_58_R3.logp_pos hpp
    have hppos : (0 : ℝ) < p := by exact_mod_cast hpp.pos
    have hdiv : (N : ℝ) / p - 1 ≤ ((N / p : ℕ) : ℝ) := by
      have hmod : N % p < p := Nat.mod_lt N hpp.pos
      have hdiv_eq : p * (N / p) + N % p = N := Nat.div_add_mod N p
      have hreal : (p : ℝ) * ((N / p : ℕ) : ℝ) + ((N % p : ℕ) : ℝ) = (N : ℝ) := by
        exact_mod_cast hdiv_eq
      have hlt : ((N % p : ℕ) : ℝ) < (p : ℝ) := by exact_mod_cast hmod
      rw [sub_le_iff_le_add, div_le_iff₀ hppos]
      nlinarith
    have hfac : ((N / p : ℕ) : ℝ) ≤ ((N.factorial.factorization p : ℕ) : ℝ) := by
      exact_mod_cast div_le_factorial_factorization hpp
    have hcomb : (N : ℝ) / p - 1 ≤ ((N.factorial.factorization p : ℕ) : ℝ) := hdiv.trans hfac
    have hmul := mul_le_mul_of_nonneg_right hcomb hlogp
    linarith [show (N : ℝ) * (Real.log p / p) - Real.log p = ((N : ℝ) / p - 1) * Real.log p by ring]
  have htheta : ∑ p ∈ Nat.primesLE N, Real.log p ≤ 4 * (N : ℝ) :=
    OMA.R_Green58_green_58_R3.theta_bound N
  have hfac_up := log_factorial_le N
  have hcomb : (N : ℝ) * (∑ p ∈ Nat.primesLE N, Real.log p / p) ≤ (N : ℝ) * (Real.log N + 4) := by
    linarith
  exact le_of_mul_le_mul_left hcomb hNr

private noncomputable def Z_mertens : ℝ :=
  ∑' n : ℕ, Real.log n / ((n : ℝ) * ((n : ℝ) - 1))

lemma sum_log_div_interval_ge {X Y : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y) :
    Real.log (Y : ℝ) - Real.log (X : ℝ) - (5 + Z_mertens) ≤
      ∑ p ∈ Nat.primesLE Y \ Nat.primesLE X, Real.log p / p := by
  have hsub : Nat.primesLE X ⊆ Nat.primesLE Y := by
    intro p hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨hle.trans hXY, hpr⟩
  rw [Finset.sum_sdiff_eq_sub hsub]
  have hge := OMA.R_Green58_green_58_R3.sum_log_div_ge_nat Y
  have hle := sum_log_div_le_nat X hX
  change Real.log Y - 1 - Z_mertens ≤ ∑ p ∈ Nat.primesLE Y, Real.log p / p at hge
  linarith

lemma sum_inv_sq_Ioc (X Y : ℕ) (hX : 1 ≤ X) :
    ∑ k ∈ Finset.Ioc X Y, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (X : ℝ) := by
  have hstep : ∀ n : ℕ, X ≤ n →
      ∑ k ∈ Finset.Ioc X n, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 1 / (X : ℝ) - 1 / (n : ℝ) := by
    intro n
    induction n with
    | zero => intro h; omega
    | succ r ihr =>
      intro hXr
      by_cases hXeq : X = r + 1
      · subst hXeq
        simp
      · have hXr' : X ≤ r := by omega
        have hrpos : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
        have hr1pos : (0 : ℝ) < (r + 1 : ℕ) := by positivity
        have hI : Finset.Ioc X (r + 1) = insert (r + 1) (Finset.Ioc X r) := by
          ext k; simp only [Finset.mem_Ioc, Finset.mem_insert]; omega
        rw [hI, Finset.sum_insert (by simp)]
        have hih := ihr hXr'
        have htel : (1 : ℝ) / ((r + 1 : ℕ) : ℝ) ^ 2 ≤
            1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) := by
          have h1 : 1 / (r : ℝ) - 1 / ((r + 1 : ℕ) : ℝ) =
              1 / ((r : ℝ) * ((r + 1 : ℕ) : ℝ)) := by
            push_cast
            field_simp
            ring
          rw [h1]
          apply one_div_le_one_div_of_le (mul_pos hrpos hr1pos)
          push_cast
          nlinarith
        linarith
  by_cases hXY : X ≤ Y
  · have hb := hstep Y hXY
    have : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
    linarith
  · have : Finset.Ioc X Y = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [this, Finset.sum_empty]
    positivity

lemma sum_log_div_sq_interval_le {X Y : ℕ} (hX : 1 ≤ X) (hXY : X ≤ Y) :
    ∑ p ∈ Nat.primesLE Y \ Nat.primesLE X, (Real.log p / p) ^ 2 ≤
      (Real.log Y) ^ 2 / (X : ℝ) := by
  have hsub : Nat.primesLE Y \ Nat.primesLE X ⊆ Finset.Ioc X Y := by
    intro p hp
    obtain ⟨hpY, hpX⟩ := Finset.mem_sdiff.mp hp
    obtain ⟨hleY, hpr⟩ := Nat.mem_primesLE.mp hpY
    have hgtX : X < p := by
      by_contra h
      exact hpX (Nat.mem_primesLE.mpr ⟨by omega, hpr⟩)
    exact Finset.mem_Ioc.mpr ⟨hgtX, hleY⟩
  have hlogY_nn : 0 ≤ Real.log (Y : ℝ) := Real.log_nonneg (by exact_mod_cast (hX.trans hXY))
  calc ∑ p ∈ Nat.primesLE Y \ Nat.primesLE X, (Real.log p / p) ^ 2
      ≤ ∑ p ∈ Nat.primesLE Y \ Nat.primesLE X, (Real.log Y) ^ 2 * ((1 : ℝ) / (p : ℝ) ^ 2) := by
        apply Finset.sum_le_sum
        intro p hp
        have hmem := hsub hp
        obtain ⟨hgtX, hleY⟩ := Finset.mem_Ioc.mp hmem
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast (show 0 < p by omega)
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ p by omega))
        have hlog_le : Real.log (p : ℝ) ≤ Real.log (Y : ℝ) :=
          Real.log_le_log hp_pos (by exact_mod_cast hleY)
        rw [div_pow, mul_one_div]
        exact div_le_div_of_nonneg_right (sq_le_sq' (by linarith) hlog_le) (sq_nonneg _)
    _ = (Real.log Y) ^ 2 * ∑ p ∈ Nat.primesLE Y \ Nat.primesLE X, (1 : ℝ) / (p : ℝ) ^ 2 := by
        rw [Finset.mul_sum]
    _ ≤ (Real.log Y) ^ 2 * ∑ k ∈ Finset.Ioc X Y, (1 : ℝ) / (k : ℝ) ^ 2 := by
        apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ ≤ (Real.log Y) ^ 2 * (1 / (X : ℝ)) := by
        exact mul_le_mul_of_nonneg_left (sum_inv_sq_Ioc X Y hX) (sq_nonneg _)
    _ = (Real.log Y) ^ 2 / (X : ℝ) := by ring

/- ## Section 2: Complex Exponential `eC`, Distance to `ℤ`, and Discrete Fourier on `ZMod p` -/

noncomputable def eC (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)

noncomputable def distToInt (ξ : ℝ) : ℝ := |ξ - round ξ|

lemma distToInt_nonneg (ξ : ℝ) : 0 ≤ distToInt ξ := abs_nonneg _

lemma distToInt_le_half (ξ : ℝ) : distToInt ξ ≤ 1 / 2 := abs_sub_round ξ

lemma distToInt_le_abs_sub_int (ξ : ℝ) (k : ℤ) : distToInt ξ ≤ |ξ - k| := by
  unfold distToInt
  by_cases hk : k = round ξ
  · rw [hk]
  · have hhalf : |ξ - round ξ| ≤ 1 / 2 := abs_sub_round ξ
    have hdiff : (1 : ℝ) ≤ |(round ξ : ℝ) - k| := by
      have : (1 : ℤ) ≤ |round ξ - k| := Int.one_le_abs (sub_ne_zero.mpr (Ne.symm hk))
      exact_mod_cast this
    have htri : |(round ξ : ℝ) - k| ≤ |ξ - round ξ| + |ξ - k| := by
      have heq : (round ξ : ℝ) - k = -(ξ - round ξ) + (ξ - k) := by ring
      rw [heq]
      calc |-(ξ - round ξ) + (ξ - k)| ≤ |-(ξ - round ξ)| + |ξ - k| := abs_add_le _ _
        _ = |ξ - round ξ| + |ξ - k| := by rw [abs_neg]
    linarith

lemma distToInt_symm (ξ : ℝ) : distToInt (-ξ) = distToInt ξ := by
  have h1 : distToInt (-ξ) ≤ distToInt ξ := by
    have h := distToInt_le_abs_sub_int (-ξ) (-round ξ)
    push_cast at h
    rwa [show -ξ - -(round ξ : ℝ) = -(ξ - round ξ) by ring, abs_neg] at h
  have h2 : distToInt ξ ≤ distToInt (-ξ) := by
    have h := distToInt_le_abs_sub_int ξ (-round (-ξ))
    push_cast at h
    rwa [show ξ - -(round (-ξ) : ℝ) = -(-ξ - round (-ξ)) by ring, abs_neg] at h
  exact le_antisymm h1 h2

lemma distToInt_add_int (ξ : ℝ) (k : ℤ) : distToInt (ξ + k) = distToInt ξ := by
  unfold distToInt
  rw [round_add_intCast]
  push_cast
  ring_nf

lemma distToInt_sub_int (ξ : ℝ) (k : ℤ) : distToInt (ξ - k) = distToInt ξ := by
  simpa [sub_eq_add_neg] using distToInt_add_int ξ (-k)

lemma eC_zero : eC 0 = 1 := by simp [eC]

lemma eC_add (a b : ℝ) : eC (a + b) = eC a * eC b := by
  simp only [eC, ← Complex.exp_add]
  congr 1
  push_cast
  ring

lemma eC_neg (a : ℝ) : eC (-a) = star (eC a) := by
  simp only [eC, Complex.star_def, ← Complex.exp_conj]
  congr 1
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]
  push_cast
  ring

lemma eC_sub (a b : ℝ) : eC (a - b) = eC a * star (eC b) := by
  rw [sub_eq_add_neg, eC_add, eC_neg]

lemma eC_mul_nat (a : ℝ) (n : ℕ) : eC (n * a) = (eC a) ^ n := by
  induction n with
  | zero => simp [eC_zero]
  | succ k ih =>
    rw [Nat.cast_succ, add_mul, one_mul, eC_add, ih, pow_succ]

lemma eC_int (k : ℤ) : eC (k : ℝ) = 1 := by
  unfold eC
  have : ((2 * Real.pi * (k : ℝ) : ℝ) : ℂ) * Complex.I = (k : ℂ) * (2 * Real.pi * Complex.I) := by
    push_cast; ring
  rw [this]
  exact Complex.exp_int_mul_two_pi_mul_I k

lemma eC_add_int (a : ℝ) (k : ℤ) : eC (a + k) = eC a := by
  rw [eC_add, eC_int, mul_one]

lemma eC_sub_int (a : ℝ) (k : ℤ) : eC (a - k) = eC a := by
  rw [sub_eq_add_neg]
  simpa using eC_add_int a (-k)

lemma norm_eC (a : ℝ) : ‖eC a‖ = 1 := by
  unfold eC
  exact Complex.norm_exp_ofReal_mul_I _

lemma eC_zmod_eq {p : ℕ} [NeZero p] (a b : ℕ) (h : (a : ZMod p) = (b : ZMod p)) :
    eC ((a : ℝ) / p) = eC ((b : ℝ) / p) := by
  have hmod : a ≡ b [MOD p] := (ZMod.natCast_eq_natCast_iff a b p).mp h
  have hdvd : (p : ℤ) ∣ (a : ℤ) - (b : ℤ) := Int.modEq_iff_dvd.mp (Int.natCast_modEq_iff.mpr hmod.symm)
  obtain ⟨k, hk⟩ := hdvd
  have hp : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hreal : (a : ℝ) / p = (b : ℝ) / p + (k : ℝ) := by
    have hk' : (a : ℝ) - (b : ℝ) = (p : ℝ) * (k : ℝ) := by exact_mod_cast hk
    field_simp
    linarith
  rw [hreal, eC_add_int]

lemma norm_eC_sub_one_ge (ξ : ℝ) : 4 * distToInt ξ ≤ ‖eC ξ - 1‖ := by
  set t : ℝ := ξ - round ξ
  have ht_abs : |t| = distToInt ξ := rfl
  have ht_le : |t| ≤ 1 / 2 := abs_sub_round ξ
  have heq : eC ξ = eC t := (eC_sub_int ξ (round ξ)).symm
  rw [heq]
  have hfact : eC t - 1 = eC (t / 2) * (eC (t / 2) - eC (-(t / 2))) := by
    rw [mul_sub, ← eC_add, ← eC_add]
    have h1 : t / 2 + t / 2 = t := by ring
    have h2 : t / 2 + -(t / 2) = 0 := by ring
    rw [h1, h2, eC_zero]
  have hdiff : eC (t / 2) - eC (-(t / 2)) = (2 * Real.sin (Real.pi * t) : ℝ) * Complex.I := by
    unfold eC
    have h1 : ((2 * Real.pi * (t / 2) : ℝ) : ℂ) * Complex.I = (Real.pi * t : ℝ) * Complex.I := by
      push_cast; ring
    have h2 : ((2 * Real.pi * (-(t / 2)) : ℝ) : ℂ) * Complex.I = ((-(Real.pi * t) : ℝ) : ℂ) * Complex.I := by
      push_cast; ring
    rw [h1, h2, Complex.exp_mul_I, Complex.exp_mul_I]
    simp only [Complex.ofReal_neg, Complex.cos_neg, Complex.sin_neg]
    push_cast
    ring
  rw [hfact, norm_mul, norm_eC, one_mul, hdiff, norm_mul, Complex.norm_I, mul_one,
    Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  have hsin_abs : |Real.sin (Real.pi * t)| = Real.sin (Real.pi * |t|) := by
    rcases le_or_gt 0 t with ht | ht
    · rw [abs_of_nonneg ht]
      apply abs_of_nonneg
      exact Real.sin_nonneg_of_nonneg_of_le_pi (by positivity)
        (by nlinarith [Real.pi_pos, abs_of_nonneg ht])
    · have hsin_neg_nn : 0 ≤ Real.sin (Real.pi * (-t)) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by nlinarith [Real.pi_pos])
          (by nlinarith [Real.pi_pos, abs_of_neg ht])
      rw [show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg] at hsin_neg_nn
      rw [abs_of_neg ht, show Real.pi * (-t) = -(Real.pi * t) by ring, Real.sin_neg]
      exact abs_of_nonpos (by linarith)
  rw [hsin_abs, ht_abs]
  have hlin : (2 / Real.pi) * (Real.pi * |t|) ≤ Real.sin (Real.pi * |t|) :=
    Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
  have hsimp : (2 / Real.pi) * (Real.pi * |t|) = 2 * |t| := by
    field_simp [Real.pi_ne_zero]
  rw [hsimp, ht_abs] at hlin
  linarith [hlin]

lemma norm_geom_sum_eC (ξ : ℝ) (hξ : 0 < distToInt ξ) (M : ℕ) :
    ‖∑ k ∈ Finset.range M, eC ((k : ℝ) * ξ)‖ ≤ 1 / (2 * distToInt ξ) := by
  have hr : 4 * distToInt ξ ≤ ‖eC ξ - 1‖ := norm_eC_sub_one_ge ξ
  have hr_pos : 0 < ‖eC ξ - 1‖ := lt_of_lt_of_le (by linarith) hr
  have hsum : (∑ k ∈ Finset.range M, eC ((k : ℝ) * ξ)) * (eC ξ - 1) = (eC ξ) ^ M - 1 := by
    simp_rw [eC_mul_nat]
    exact geom_sum_mul (eC ξ) M
  have hnorm : ‖∑ k ∈ Finset.range M, eC ((k : ℝ) * ξ)‖ * ‖eC ξ - 1‖ ≤ 2 := by
    rw [← norm_mul, hsum]
    calc ‖(eC ξ) ^ M - 1‖ ≤ ‖(eC ξ) ^ M‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
      _ = ‖eC ξ‖ ^ M + 1 := by rw [norm_pow, norm_one]
      _ = 2 := by rw [norm_eC]; norm_num
  have h1 : ‖∑ k ∈ Finset.range M, eC ((k : ℝ) * ξ)‖ * (4 * distToInt ξ) ≤ 2 :=
    (mul_le_mul_of_nonneg_left hr (norm_nonneg _)).trans hnorm
  rw [le_div_iff₀ (by positivity)]
  linarith

lemma zmod_orthogonality {p : ℕ} [NeZero p] (a : ZMod p) :
    ∑ r : ZMod p, eC (((r.val * a.val : ℕ) : ℝ) / p) = if a = 0 then (p : ℂ) else 0 := by
  have hp_pos : 0 < p := Nat.pos_of_ne_zero (NeZero.ne p)
  have hsum_range : ∑ r : ZMod p, eC (((r.val * a.val : ℕ) : ℝ) / p) =
      ∑ k ∈ Finset.range p, (eC ((a.val : ℝ) / p)) ^ k := by
    refine Finset.sum_bij (fun (r : ZMod p) _ => r.val)
      (fun r _ => Finset.mem_range.mpr r.val_lt)
      (fun r₁ _ r₂ _ h => ZMod.val_injective p h)
      (fun k hk => ⟨(k : ZMod p), Finset.mem_univ _, by
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_range.mp hk)]⟩)
      (fun r _ => ?_)
    rw [← eC_mul_nat]
    congr 1
    push_cast
    ring
  rw [hsum_range]
  split_ifs with ha
  · subst ha
    simp [eC_zero]
  · have haval_pos : 0 < a.val := Nat.pos_of_ne_zero (fun h => ha ((ZMod.val_eq_zero a).mp h))
    have haval_lt : a.val < p := a.val_lt
    have hdist : 0 < distToInt ((a.val : ℝ) / p) := by
      unfold distToInt
      have hgt0 : (0 : ℝ) < (a.val : ℝ) / p := by positivity
      have hlt1 : (a.val : ℝ) / p < 1 := (div_lt_one (by exact_mod_cast hp_pos)).mpr (by exact_mod_cast haval_lt)
      have hne : (a.val : ℝ) / p ≠ (round ((a.val : ℝ) / p) : ℝ) := by
        intro heq
        have h1 : (0 : ℝ) < (round ((a.val : ℝ) / p) : ℝ) := by linarith
        have h2 : (round ((a.val : ℝ) / p) : ℝ) < 1 := by linarith
        have h1' : (0 : ℤ) < round ((a.val : ℝ) / p) := by exact_mod_cast h1
        have h2' : round ((a.val : ℝ) / p) < 1 := by exact_mod_cast h2
        omega
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    have hne1 : eC ((a.val : ℝ) / p) - 1 ≠ 0 := by
      intro h0
      have := norm_eC_sub_one_ge ((a.val : ℝ) / p)
      rw [h0, norm_zero] at this
      linarith
    have hpow : (eC ((a.val : ℝ) / p)) ^ p = 1 := by
      rw [← eC_mul_nat]
      have hmul : (p : ℝ) * ((a.val : ℝ) / p) = ((a.val : ℤ) : ℝ) := by
        have hp' : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
        push_cast
        field_simp [hp']
      rw [hmul, eC_int]
    have hgeom := geom_sum_mul (eC ((a.val : ℝ) / p)) p
    rw [hpow, sub_self] at hgeom
    exact (mul_eq_zero.mp hgeom).resolve_right hne1

noncomputable def zmodHat (p : ℕ) (S : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  ∑ x ∈ S, eC (((r.val * x.val : ℕ) : ℝ) / p)

noncomputable def cCoeff (p : ℕ) (S T : Finset (ZMod p)) (r : ZMod p) : ℂ :=
  (zmodHat p S r * zmodHat p T r) / ((p : ℂ) ^ 2)

lemma zmodHat_zero (p : ℕ) (S : Finset (ZMod p)) : zmodHat p S 0 = (S.card : ℂ) := by
  simp [zmodHat, eC_zero]

lemma addConv_fourier {p : ℕ} [NeZero p] (S T : Finset (ZMod p)) (s : ℕ) :
    ((S.addConvolution T (s : ZMod p) : ℂ) / (p : ℂ)) =
      ((S.card : ℂ) * (T.card : ℂ)) / ((p : ℂ) ^ 2) +
        ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          cCoeff p S T r * eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ))) := by
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast NeZero.ne p
  have hsum : ∑ r : ZMod p, zmodHat p S r * zmodHat p T r *
      eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ))) =
      (p : ℂ) * (S.addConvolution T (s : ZMod p) : ℂ) := by
    rw [OMA.R_Green58_green_58_R3.repr_eq]
    push_cast
    have hexpand_r : ∑ r : ZMod p, zmodHat p S r * zmodHat p T r *
        eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ))) =
        ∑ r : ZMod p, ∑ x ∈ S, ∑ y ∈ T,
          eC (((r.val * x.val : ℕ) : ℝ) / p) * eC (((r.val * y.val : ℕ) : ℝ) / p) *
            eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ))) := by
      apply Finset.sum_congr rfl; intro r _
      simp only [zmodHat, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
    rw [hexpand_r, Finset.sum_comm]
    have hswap : ∑ x ∈ S, ∑ r : ZMod p, ∑ y ∈ T,
        eC (((r.val * x.val : ℕ) : ℝ) / p) * eC (((r.val * y.val : ℕ) : ℝ) / p) *
          eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ))) =
        ∑ x ∈ S, ∑ y ∈ T, ∑ r : ZMod p,
          eC (((r.val * (x + y - (s : ZMod p)).val : ℕ) : ℝ) / p) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro r _
      rw [← eC_add, ← eC_add]
      have harg : ((r.val * x.val : ℕ) : ℝ) / p + ((r.val * y.val : ℕ) : ℝ) / p +
          -((r.val : ℝ) * (s : ℝ) / p) =
          (((r.val * x.val + r.val * y.val : ℕ) : ℝ) - ((r.val * s : ℕ) : ℝ)) / p := by
        push_cast; ring
      rw [harg]
      let diffZ : ℤ := (r.val * x.val + r.val * y.val : ℤ) - (r.val * s : ℤ) -
          (r.val * (x + y - (s : ZMod p)).val : ℤ)
      have hzmod : (diffZ : ZMod p) = 0 := by
        dsimp only [diffZ]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      have hdvd : (p : ℤ) ∣ diffZ := (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ p).mp hzmod
      have hmulR : ((diffZ / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) =
          ((r.val * x.val + r.val * y.val : ℕ) : ℝ) - ((r.val * s : ℕ) : ℝ) -
          ((r.val * (x + y - (s : ZMod p)).val : ℕ) : ℝ) := by
        have hm := Int.ediv_mul_cancel hdvd
        have hmR : ((diffZ / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) = (diffZ : ℝ) := by exact_mod_cast hm
        rw [hmR]; dsimp only [diffZ]; push_cast; ring
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
      have hsub_eq : (((r.val * x.val + r.val * y.val : ℕ) : ℝ) - ((r.val * s : ℕ) : ℝ)) / p =
          ((r.val * (x + y - (s : ZMod p)).val : ℕ) : ℝ) / p + ((diffZ / (p : ℤ) : ℤ) : ℝ) := by
        field_simp [hpR]
        linarith
      rw [hsub_eq, eC_add_int]
    rw [hswap]
    simp_rw [zmod_orthogonality]
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    by_cases hxy : x + y = (s : ZMod p)
    · have h0 : x + y - (s : ZMod p) = 0 := sub_eq_zero.mpr hxy
      simp [hxy]
    · have h0 : x + y - (s : ZMod p) ≠ 0 := sub_ne_zero.mpr hxy
      simp [hxy, h0]
  have hsplit := Finset.add_sum_erase (Finset.univ : Finset (ZMod p))
    (fun r => zmodHat p S r * zmodHat p T r * eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ))))
    (Finset.mem_univ (0 : ZMod p))
  rw [hsum] at hsplit
  have hzero : zmodHat p S 0 * zmodHat p T 0 * eC (-(((0 : ZMod p).val : ℝ) * (s : ℝ) / (p : ℝ))) =
      (S.card : ℂ) * (T.card : ℂ) := by
    simp [zmodHat_zero, eC_zero]
  rw [hzero] at hsplit
  have hdiv : ((p : ℂ) * (S.addConvolution T (s : ZMod p) : ℂ)) / ((p : ℂ) ^ 2) =
      ((S.card : ℂ) * (T.card : ℂ) +
        ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
          zmodHat p S r * zmodHat p T r * eC (-((r.val : ℝ) * (s : ℝ) / (p : ℝ)))) / ((p : ℂ) ^ 2) := by
    rw [hsplit]
  rw [add_div, Finset.sum_div] at hdiv
  have hlhs : ((p : ℂ) * (S.addConvolution T (s : ZMod p) : ℂ)) / ((p : ℂ) ^ 2) =
      (S.addConvolution T (s : ZMod p) : ℂ) / (p : ℂ) := by
    field_simp [hp0]
  rw [hlhs] at hdiv
  rw [hdiv]
  congr 1
  apply Finset.sum_congr rfl
  intro r _
  unfold cCoeff
  ring

lemma parseval_zmod {p : ℕ} [NeZero p] (S : Finset (ZMod p)) :
    ∑ r : ZMod p, ‖zmodHat p S r‖ ^ 2 = (p : ℝ) * (S.card : ℝ) := by
  have hC : (∑ r : ZMod p, ((‖zmodHat p S r‖ ^ 2 : ℝ) : ℂ)) = ((p : ℂ) * (S.card : ℂ)) := by
    have hnorm : ∀ r : ZMod p, ((‖zmodHat p S r‖ ^ 2 : ℝ) : ℂ) = zmodHat p S r * star (zmodHat p S r) := by
      intro r
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp_rw [hnorm]
    have hexpand_r : ∑ r : ZMod p, zmodHat p S r * star (zmodHat p S r) =
        ∑ r : ZMod p, ∑ x ∈ S, ∑ y ∈ S,
          eC (((r.val * x.val : ℕ) : ℝ) / p) * star (eC (((r.val * y.val : ℕ) : ℝ) / p)) := by
      apply Finset.sum_congr rfl; intro r _
      simp only [zmodHat, star_sum, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro x _
      rw [Finset.mul_sum]
    rw [hexpand_r, Finset.sum_comm]
    have hswap : ∑ x ∈ S, ∑ r : ZMod p, ∑ y ∈ S,
        eC (((r.val * x.val : ℕ) : ℝ) / p) * star (eC (((r.val * y.val : ℕ) : ℝ) / p)) =
        ∑ x ∈ S, ∑ y ∈ S, ∑ r : ZMod p, eC (((r.val * (x - y).val : ℕ) : ℝ) / p) := by
      apply Finset.sum_congr rfl
      intro x _
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      apply Finset.sum_congr rfl
      intro r _
      rw [← eC_sub]
      let diffZ : ℤ := (r.val * x.val : ℤ) - (r.val * y.val : ℤ) - (r.val * (x - y).val : ℤ)
      have hzmod : (diffZ : ZMod p) = 0 := by
        dsimp only [diffZ]
        push_cast
        simp only [ZMod.natCast_zmod_val]
        ring
      have hdvd : (p : ℤ) ∣ diffZ := (ZMod.intCast_zmod_eq_zero_iff_dvd diffZ p).mp hzmod
      have hmulR : ((diffZ / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) =
          ((r.val * x.val : ℕ) : ℝ) - ((r.val * y.val : ℕ) : ℝ) -
          ((r.val * (x - y).val : ℕ) : ℝ) := by
        have hm := Int.ediv_mul_cancel hdvd
        have hmR : ((diffZ / (p : ℤ) : ℤ) : ℝ) * (p : ℝ) = (diffZ : ℝ) := by exact_mod_cast hm
        rw [hmR]; dsimp only [diffZ]; push_cast; ring
      have hpR : (p : ℝ) ≠ 0 := by exact_mod_cast NeZero.ne p
      have harg : ((r.val * x.val : ℕ) : ℝ) / p - ((r.val * y.val : ℕ) : ℝ) / p =
          ((r.val * (x - y).val : ℕ) : ℝ) / p + ((diffZ / (p : ℤ) : ℤ) : ℝ) := by
        field_simp [hpR]
        linarith
      rw [harg, eC_add_int]
    rw [hswap]
    simp_rw [zmod_orthogonality]
    have hinner : ∀ x ∈ S, (∑ y ∈ S, if x - y = 0 then (p : ℂ) else 0) = (p : ℂ) := by
      intro x hx
      rw [Finset.sum_eq_single x]
      · simp
      · intro y _ hyx
        have : x - y ≠ 0 := sub_ne_zero.mpr hyx.symm
        simp [this]
      · intro h; exact absurd hx h
    rw [Finset.sum_congr rfl hinner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  have hRe := congrArg Complex.re hC
  rw [Complex.re_sum] at hRe
  simp only [Complex.ofReal_re, Complex.mul_re, Complex.natCast_re, Complex.natCast_im,
    mul_zero, sub_zero] at hRe
  exact hRe

lemma sum_norm_cCoeff_le {p : ℕ} [NeZero p] (S T : Finset (ZMod p)) (hST : S.card + T.card ≤ p) :
    ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p S T r‖ ≤ 1 / 2 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hcs : (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ‖zmodHat p S r‖ * ‖zmodHat p T r‖) ^ 2 ≤
      (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖zmodHat p S r‖ ^ 2) *
      (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖zmodHat p T r‖ ^ 2) :=
    Finset.sum_mul_sq_le_sq_mul_sq _ _ _
  have hS : ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖zmodHat p S r‖ ^ 2 ≤
      (p : ℝ) * (S.card : ℝ) := by
    rw [← parseval_zmod S]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hT : ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖zmodHat p T r‖ ^ 2 ≤
      (p : ℝ) * (T.card : ℝ) := by
    rw [← parseval_zmod T]
    exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset _ _) (fun _ _ _ => sq_nonneg _)
  have hamgm : (S.card : ℝ) * (T.card : ℝ) ≤ (p : ℝ) ^ 2 / 4 := by
    have hST' : (S.card : ℝ) + (T.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hST
    nlinarith [sq_nonneg ((S.card : ℝ) - (T.card : ℝ))]
  have hsq : (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ‖zmodHat p S r‖ * ‖zmodHat p T r‖) ^ 2 ≤ ((p : ℝ) ^ 2 / 2) ^ 2 := by
    have h1 := hcs.trans (mul_le_mul hS hT (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) (by positivity))
    nlinarith
  have hsum_le : ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
      ‖zmodHat p S r‖ * ‖zmodHat p T r‖ ≤ (p : ℝ) ^ 2 / 2 := by
    nlinarith [Finset.sum_nonneg (s := (Finset.univ : Finset (ZMod p)).erase 0)
      (f := fun r => ‖zmodHat p S r‖ * ‖zmodHat p T r‖) (fun _ _ => by positivity)]
  have hnorm_c : ∀ r : ZMod p, ‖cCoeff p S T r‖ =
      (‖zmodHat p S r‖ * ‖zmodHat p T r‖) / (p : ℝ) ^ 2 := by
    intro r
    simp [cCoeff]
  simp_rw [hnorm_c, ← Finset.sum_div]
  rw [div_le_iff₀ (sq_pos_of_pos hp_pos)]
  linarith

lemma norm_cCoeff_le_one {p : ℕ} [NeZero p] (S T : Finset (ZMod p)) (hST : S.card + T.card ≤ p)
    (r : ZMod p) : ‖cCoeff p S T r‖ ≤ 1 := by
  have hp_pos : (0 : ℝ) < p := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne p)
  have hS : ‖zmodHat p S r‖ ≤ S.card := by
    calc ‖zmodHat p S r‖ ≤ ∑ x ∈ S, ‖eC (((r.val * x.val : ℕ) : ℝ) / p)‖ := norm_sum_le _ _
      _ = S.card := by simp [norm_eC]
  have hT : ‖zmodHat p T r‖ ≤ T.card := by
    calc ‖zmodHat p T r‖ ≤ ∑ y ∈ T, ‖eC (((r.val * y.val : ℕ) : ℝ) / p)‖ := norm_sum_le _ _
      _ = T.card := by simp [norm_eC]
  have hST' : (S.card : ℝ) * (T.card : ℝ) ≤ (p : ℝ) ^ 2 := by
    have : (S.card : ℝ) + (T.card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hST
    nlinarith [Nat.cast_nonneg (α := ℝ) S.card, Nat.cast_nonneg (α := ℝ) T.card]
  simp only [cCoeff, norm_div, norm_mul, norm_pow, Complex.norm_natCast]
  rw [div_le_one (sq_pos_of_pos hp_pos)]
  exact (mul_le_mul hS hT (norm_nonneg _) (Nat.cast_nonneg _)).trans hST'

lemma sum_norm_sq_cCoeff_le {p : ℕ} [NeZero p] (S T : Finset (ZMod p)) (hST : S.card + T.card ≤ p) :
    ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p S T r‖ ^ 2 ≤ 1 / 2 := by
  calc ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p S T r‖ ^ 2
      ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p S T r‖ := by
        apply Finset.sum_le_sum
        intro r _
        have h1 := norm_cCoeff_le_one S T hST r
        nlinarith [norm_nonneg (cCoeff p S T r)]
    _ ≤ 1 / 2 := sum_norm_cCoeff_le S T hST

/- ## Section 3: Elementary Dual Large Sieve Inequality (Zero Integrals) -/

private lemma sum_inv_sq_range_le_two (M : ℕ) :
    ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 ≤ 2 := by
  cases M with
  | zero => simp
  | succ m =>
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Ioc 1 (m + 1)) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc]; omega
    rw [hsplit, Finset.sum_insert (by simp)]
    have htail := sum_inv_sq_Ioc 1 (m + 1) le_rfl
    norm_num at htail ⊢
    linarith

lemma sum_inv_distToInt_sq_le {δ : ℝ} (hδ : 0 < δ) (Θ : Finset ℝ)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → δ ≤ distToInt (θ₁ - θ₂))
    (θ₁ : ℝ) (hθ₁ : θ₁ ∈ Θ) :
    ∑ θ₂ ∈ Θ.erase θ₁, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2 ≤ 4 / δ ^ 2 := by
  let f : ℝ → ℝ := fun θ₂ => (θ₂ - θ₁) - round (θ₂ - θ₁)
  have hf_abs : ∀ θ₂, |f θ₂| = distToInt (θ₁ - θ₂) := by
    intro θ₂
    have : distToInt (θ₁ - θ₂) = distToInt (θ₂ - θ₁) := by
      rw [← distToInt_symm (θ₂ - θ₁)]; ring_nf
    rw [this]; rfl
  have hf_le : ∀ θ₂, |f θ₂| ≤ 1 / 2 := fun θ₂ => abs_sub_round _
  have hf_sep : ∀ θ₂ ∈ Θ.erase θ₁, ∀ θ₃ ∈ Θ.erase θ₁, θ₂ ≠ θ₃ → δ ≤ |f θ₂ - f θ₃| := by
    intro θ₂ h2 θ₃ h3 hne
    have h2' := Finset.mem_of_mem_erase h2
    have h3' := Finset.mem_of_mem_erase h3
    have hdiff : f θ₂ - f θ₃ = (θ₂ - θ₃) - ((round (θ₂ - θ₁) - round (θ₃ - θ₁) : ℤ) : ℝ) := by
      simp only [f]; push_cast; ring
    rw [hdiff]
    exact (hsep θ₂ h2' θ₃ h3' hne).trans (distToInt_le_abs_sub_int _ _)
  let Spos := (Θ.erase θ₁).filter (fun θ₂ => 0 < f θ₂)
  let Sneg := (Θ.erase θ₁).filter (fun θ₂ => ¬ 0 < f θ₂)
  have hpart : ∑ θ₂ ∈ Θ.erase θ₁, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2 =
      (∑ θ₂ ∈ Spos, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2) +
      (∑ θ₂ ∈ Sneg, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2) :=
    (Finset.sum_filter_add_sum_filter_not _ _ _).symm
  have hhalf_bound : ∀ (A : Finset ℝ) (g : ℝ → ℝ),
      (∀ x ∈ A, δ ≤ g x) → (∀ x ∈ A, ∀ y ∈ A, x ≠ y → δ ≤ |g x - g y|) →
      ∑ x ∈ A, (1 : ℝ) / (g x) ^ 2 ≤ 2 / δ ^ 2 := by
    intro A g hlo hsp
    let bin : ℝ → ℕ := fun x => Nat.floor (g x / δ)
    have hbin_ge : ∀ x ∈ A, 1 ≤ bin x := by
      intro x hx
      exact Nat.le_floor (by norm_num; exact (one_le_div hδ).mpr (hlo x hx))
    have hbin_inj : Set.InjOn bin (A : Set ℝ) := by
      intro x hx y hy hxy
      by_contra hne
      have h1 : (bin x : ℝ) ≤ g x / δ := Nat.floor_le (div_nonneg (hδ.le.trans (hlo x hx)) hδ.le)
      have h2 : g x / δ < (bin x : ℝ) + 1 := Nat.lt_floor_add_one _
      have h3 : (bin y : ℝ) ≤ g y / δ := Nat.floor_le (div_nonneg (hδ.le.trans (hlo y hy)) hδ.le)
      have h4 : g y / δ < (bin y : ℝ) + 1 := Nat.lt_floor_add_one _
      rw [hxy] at h1 h2
      have hlt : |g x / δ - g y / δ| < 1 := abs_sub_lt_iff.mpr ⟨by linarith, by linarith⟩
      have hge : 1 ≤ |g x / δ - g y / δ| := by
        rw [← sub_div, abs_div, abs_of_pos hδ]
        exact (one_le_div hδ).mpr (hsp x hx y hy hne)
      linarith
    have hterm : ∀ x ∈ A, (1 : ℝ) / (g x) ^ 2 ≤ (1 / δ ^ 2) * ((1 : ℝ) / (bin x : ℝ) ^ 2) := by
      intro x hx
      have hbx : (1 : ℝ) ≤ bin x := by exact_mod_cast hbin_ge x hx
      have hbx_pos : (0 : ℝ) < bin x := by linarith
      have hle : (bin x : ℝ) * δ ≤ g x :=
        (le_div_iff₀ hδ).mp (Nat.floor_le (div_nonneg (hδ.le.trans (hlo x hx)) hδ.le))
      have hsq : ((bin x : ℝ) * δ) ^ 2 ≤ (g x) ^ 2 :=
        sq_le_sq' (by nlinarith) hle
      have hpos : 0 < ((bin x : ℝ) * δ) ^ 2 := by positivity
      calc (1 : ℝ) / (g x) ^ 2 ≤ 1 / ((bin x : ℝ) * δ) ^ 2 := one_div_le_one_div_of_le hpos hsq
        _ = (1 / δ ^ 2) * ((1 : ℝ) / (bin x : ℝ) ^ 2) := by ring
    let M := (A.image bin).sup id
    have himg_sub : A.image bin ⊆ Finset.Icc 1 M := by
      intro k hk
      obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hk
      exact Finset.mem_Icc.mpr ⟨hbin_ge x hx, Finset.le_sup (f := id) hk⟩
    calc ∑ x ∈ A, (1 : ℝ) / (g x) ^ 2
        ≤ ∑ x ∈ A, (1 / δ ^ 2) * ((1 : ℝ) / (bin x : ℝ) ^ 2) := Finset.sum_le_sum hterm
      _ = (1 / δ ^ 2) * ∑ x ∈ A, (1 : ℝ) / (bin x : ℝ) ^ 2 := by rw [Finset.mul_sum]
      _ = (1 / δ ^ 2) * ∑ k ∈ A.image bin, (1 : ℝ) / (k : ℝ) ^ 2 := by
          rw [Finset.sum_image hbin_inj]
      _ ≤ (1 / δ ^ 2) * ∑ k ∈ Finset.Icc 1 M, (1 : ℝ) / (k : ℝ) ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
      _ ≤ (1 / δ ^ 2) * 2 := mul_le_mul_of_nonneg_left (sum_inv_sq_range_le_two M) (by positivity)
      _ = 2 / δ ^ 2 := by ring
  have hpos_b : ∑ θ₂ ∈ Spos, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2 ≤ 2 / δ ^ 2 := by
    have hcongr : ∑ θ₂ ∈ Spos, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2 =
        ∑ θ₂ ∈ Spos, (1 : ℝ) / (f θ₂) ^ 2 := by
      apply Finset.sum_congr rfl
      intro θ₂ h2
      rw [← hf_abs θ₂, sq_abs]
    rw [hcongr]
    apply hhalf_bound Spos f
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hne : θ₁ ≠ x := (Finset.mem_erase.mp hx1).1.symm
      have hge := hsep θ₁ hθ₁ x (Finset.mem_of_mem_erase hx1) hne
      rw [← hf_abs x, abs_of_pos hx2] at hge
      exact hge
    · intro x hx y hy hne
      exact hf_sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
  have hneg_b : ∑ θ₂ ∈ Sneg, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2 ≤ 2 / δ ^ 2 := by
    have hcongr : ∑ θ₂ ∈ Sneg, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2 =
        ∑ θ₂ ∈ Sneg, (1 : ℝ) / (-f θ₂) ^ 2 := by
      apply Finset.sum_congr rfl
      intro θ₂ h2
      rw [← hf_abs θ₂, sq_abs, neg_sq]
    rw [hcongr]
    apply hhalf_bound Sneg (fun x => -f x)
    · intro x hx
      obtain ⟨hx1, hx2⟩ := Finset.mem_filter.mp hx
      have hne : θ₁ ≠ x := (Finset.mem_erase.mp hx1).1.symm
      have hge := hsep θ₁ hθ₁ x (Finset.mem_of_mem_erase hx1) hne
      rw [← hf_abs x, abs_of_nonpos (not_lt.mp hx2)] at hge
      exact hge
    · intro x hx y hy hne
      have := hf_sep x (Finset.mem_filter.mp hx).1 y (Finset.mem_filter.mp hy).1 hne
      rwa [show -f x - -f y = -(f x - f y) by ring, abs_neg]
  rw [hpart]
  calc (∑ θ₂ ∈ Spos, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2) +
        (∑ θ₂ ∈ Sneg, (1 : ℝ) / (distToInt (θ₁ - θ₂)) ^ 2)
      ≤ 2 / δ ^ 2 + 2 / δ ^ 2 := add_le_add hpos_b hneg_b
    _ = 4 / δ ^ 2 := by ring

noncomputable def trapW (N H : ℕ) (s : ℤ) : ℝ :=
  (((Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)) ×ˢ Finset.range H).filter
    (fun xy : ℤ × ℕ => xy.1 - (xy.2 : ℤ) = s)).card : ℝ) / (H : ℝ)

lemma trapW_nonneg (N H : ℕ) (s : ℤ) : 0 ≤ trapW N H s := by
  unfold trapW; positivity

lemma trapW_eq_one {N H : ℕ} (hH : 1 ≤ H) {s : ℤ} (hs : s ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ))) :
    trapW N H s = 1 := by
  unfold trapW
  obtain ⟨hs1, hs2⟩ := Finset.mem_Icc.mp hs
  have hcard : ((Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)) ×ˢ Finset.range H).filter
      (fun xy : ℤ × ℕ => xy.1 - (xy.2 : ℤ) = s)).card = H := by
    have himg : (Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)) ×ˢ Finset.range H).filter
        (fun xy : ℤ × ℕ => xy.1 - (xy.2 : ℤ) = s) =
        (Finset.range H).image (fun y : ℕ => (s + (y : ℤ), y)) := by
      ext ⟨x, y⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_Icc, Finset.mem_range,
        Finset.mem_image, Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, _⟩, hy⟩, hxy⟩
        exact ⟨y, hy, by omega, rfl⟩
      · rintro ⟨y', hy', hx, rfl⟩
        exact ⟨⟨⟨by omega, by omega⟩, hy'⟩, by omega⟩
    rw [himg, Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).2), Finset.card_range]
  rw [hcard]
  have hHr : (H : ℝ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  exact div_self hHr

lemma trapW_fourier (N H : ℕ) (hH : 1 ≤ H) (ξ : ℝ) :
    ∑ s ∈ Finset.Icc (1 - (H : ℤ)) (2 * (N : ℤ) + (H : ℤ)),
      (trapW N H s : ℂ) * eC (ξ * (s : ℝ)) =
    ((1 : ℂ) / (H : ℂ)) *
      (∑ x ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)), eC (ξ * (x : ℝ))) *
      (∑ y ∈ Finset.range H, eC (-(ξ * (y : ℝ)))) := by
  have hHr : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  let P := Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)) ×ˢ Finset.range H
  let S := Finset.Icc (1 - (H : ℤ)) (2 * (N : ℤ) + (H : ℤ))
  have hmaps : ∀ xy ∈ P, xy.1 - (xy.2 : ℤ) ∈ S := by
    intro xy hxy
    obtain ⟨hx, hy⟩ := Finset.mem_product.mp hxy
    obtain ⟨hx1, hx2⟩ := Finset.mem_Icc.mp hx
    have hy' := Finset.mem_range.mp hy
    exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
  have hfib := Finset.sum_fiberwise_of_maps_to hmaps (fun xy : ℤ × ℕ => eC (ξ * ((xy.1 - (xy.2 : ℤ) : ℤ) : ℝ)))
  have hlhs : ∑ s ∈ S, (trapW N H s : ℂ) * eC (ξ * (s : ℝ)) =
      ((1 : ℂ) / (H : ℂ)) * ∑ s ∈ S, ∑ xy ∈ P with xy.1 - (xy.2 : ℤ) = s,
        eC (ξ * ((xy.1 - (xy.2 : ℤ) : ℤ) : ℝ)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro s _
    have hinner : ∑ xy ∈ P with xy.1 - (xy.2 : ℤ) = s,
        eC (ξ * ((xy.1 - (xy.2 : ℤ) : ℤ) : ℝ)) =
        ((P.filter (fun xy => xy.1 - (xy.2 : ℤ) = s)).card : ℂ) * eC (ξ * (s : ℝ)) := by
      have : ∀ xy ∈ P.filter (fun xy => xy.1 - (xy.2 : ℤ) = s),
          eC (ξ * ((xy.1 - (xy.2 : ℤ) : ℤ) : ℝ)) = eC (ξ * (s : ℝ)) := by
        intro xy hxy
        rw [(Finset.mem_filter.mp hxy).2]
      rw [Finset.sum_congr rfl this, Finset.sum_const, nsmul_eq_mul]
    rw [hinner]
    unfold trapW
    push_cast
    ring
  rw [hlhs, hfib]
  have hprod : ∑ xy ∈ P, eC (ξ * ((xy.1 - (xy.2 : ℤ) : ℤ) : ℝ)) =
      (∑ x ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)), eC (ξ * (x : ℝ))) *
      (∑ y ∈ Finset.range H, eC (-(ξ * (y : ℝ)))) := by
    rw [Finset.sum_product, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro y _
    rw [← eC_add]
    congr 1
    push_cast
    ring
  rw [hprod]
  ring

lemma norm_trapW_fourier_le {N H : ℕ} (hH : 1 ≤ H) (ξ : ℝ) (hξ : 0 < distToInt ξ) :
    ‖∑ s ∈ Finset.Icc (1 - (H : ℤ)) (2 * (N : ℤ) + (H : ℤ)),
      (trapW N H s : ℂ) * eC (ξ * (s : ℝ))‖ ≤ 1 / (4 * (H : ℝ) * (distToInt ξ) ^ 2) := by
  rw [trapW_fourier N H hH ξ, norm_mul, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hX : ‖∑ x ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)), eC (ξ * (x : ℝ))‖ ≤
      1 / (2 * distToInt ξ) := by
    let M : ℕ := 2 * N + H
    have hbij : ∑ x ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)), eC (ξ * (x : ℝ)) =
        eC ξ * ∑ k ∈ Finset.range M, eC ((k : ℝ) * ξ) := by
      rw [Finset.mul_sum]
      have hIcc : Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)) =
          (Finset.range M).image (fun k : ℕ => (k : ℤ) + 1) := by
        ext x
        simp only [Finset.mem_Icc, Finset.mem_image, Finset.mem_range]
        constructor
        · intro ⟨h1, h2⟩
          refine ⟨(x - 1).toNat, ?_, ?_⟩ <;> omega
        · rintro ⟨k, hk, rfl⟩
          omega
      rw [hIcc, Finset.sum_image (fun a _ b _ h => by omega)]
      apply Finset.sum_congr rfl
      intro k _
      rw [← eC_add]
      congr 1
      push_cast
      ring
    rw [hbij, norm_mul, norm_eC, one_mul]
    exact norm_geom_sum_eC ξ hξ M
  have hY : ‖∑ y ∈ Finset.range H, eC (-(ξ * (y : ℝ)))‖ ≤ 1 / (2 * distToInt ξ) := by
    have heq : ∑ y ∈ Finset.range H, eC (-(ξ * (y : ℝ))) =
        ∑ y ∈ Finset.range H, eC ((y : ℝ) * (-ξ)) := by
      apply Finset.sum_congr rfl; intro y _; congr 1; ring
    rw [heq]
    have hξ' : 0 < distToInt (-ξ) := by rwa [distToInt_symm]
    simpa [distToInt_symm] using norm_geom_sum_eC (-ξ) hξ' H
  have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
  calc (1 / (H : ℝ)) *
        ‖∑ x ∈ Finset.Icc (1 : ℤ) (2 * (N : ℤ) + (H : ℤ)), eC (ξ * (x : ℝ))‖ *
        ‖∑ y ∈ Finset.range H, eC (-(ξ * (y : ℝ)))‖
      ≤ (1 / (H : ℝ)) * (1 / (2 * distToInt ξ)) * (1 / (2 * distToInt ξ)) := by
        have h1 := mul_le_mul hX hY (norm_nonneg _) (by positivity)
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ 1 / (H : ℝ) by positivity)
        linarith
    _ = 1 / (4 * (H : ℝ) * (distToInt ξ) ^ 2) := by ring

lemma trapW_fourier_zero (N H : ℕ) (hH : 1 ≤ H) :
    ‖∑ s ∈ Finset.Icc (1 - (H : ℤ)) (2 * (N : ℤ) + (H : ℤ)),
      (trapW N H s : ℂ) * eC (0 * (s : ℝ))‖ = 2 * (N : ℝ) + (H : ℝ) := by
  rw [trapW_fourier N H hH 0]
  simp only [zero_mul, neg_zero, eC_zero, Finset.sum_const, nsmul_eq_mul, mul_one,
    Finset.card_range, Int.card_Icc]
  have hcard : (2 * (N : ℤ) + (H : ℤ) + 1 - 1).toNat = 2 * N + H := by omega
  rw [hcard]
  have hHne : (H : ℂ) ≠ 0 := by exact_mod_cast (show H ≠ 0 by omega)
  have hsimp : ((1 : ℂ) / (H : ℂ)) * ((2 * N + H : ℕ) : ℂ) * (H : ℂ) = ((2 * N + H : ℕ) : ℂ) := by
    field_simp [hHne]
  rw [hsimp, Complex.norm_natCast]
  push_cast
  ring

theorem dual_large_sieve {N : ℕ} {δ : ℝ} (hδ : 0 < δ) (Θ : Finset ℝ)
    (hsep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → δ ≤ distToInt (θ₁ - θ₂))
    (a : ℝ → ℂ) :
    ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 ≤
      (2 * (N : ℝ) + 2 / δ + 1) * ∑ θ ∈ Θ, ‖a θ‖ ^ 2 := by
  let H : ℕ := Nat.ceil (1 / δ)
  have hH_ge : 1 / δ ≤ (H : ℝ) := Nat.le_ceil _
  have hH1 : 1 ≤ H := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    have : (0 : ℝ) < 1 / δ := by positivity
    rw [h0, Nat.cast_zero] at hH_ge
    linarith)
  have hH_le : (H : ℝ) < 1 / δ + 1 := Nat.ceil_lt_add_one (by positivity)
  let S : Finset ℤ := Finset.Icc (1 - (H : ℤ)) (2 * (N : ℤ) + (H : ℤ))
  have hstep1 : ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 ≤
      ∑ s ∈ S, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 := by
    let S0 : Finset ℤ := Finset.Icc (1 : ℤ) (2 * (N : ℤ))
    have hS0sub : S0 ⊆ S := by
      intro x hx
      obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hx
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    have hnat : ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 =
        ∑ s ∈ S0, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 := by
      have himg : S0 = (Finset.Icc 1 (2 * N)).image (fun n : ℕ => (n : ℤ)) := by
        ext x
        simp only [S0, Finset.mem_Icc, Finset.mem_image]
        constructor
        · intro ⟨h1, h2⟩; exact ⟨x.toNat, ⟨by omega, by omega⟩, by omega⟩
        · rintro ⟨n, ⟨h1, h2⟩, rfl⟩; exact ⟨by omega, by omega⟩
      rw [himg, Finset.sum_image (g := fun n : ℕ => (n : ℤ)) (fun x _ y _ (h : (x : ℤ) = (y : ℤ)) => Int.ofNat.inj h)]
      apply Finset.sum_congr rfl
      intro n hn
      have hnS0 : (n : ℤ) ∈ S0 := by
        obtain ⟨h1, h2⟩ := Finset.mem_Icc.mp hn
        exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
      rw [trapW_eq_one hH1 hnS0, one_mul]
      simp
    rw [hnat]
    exact Finset.sum_le_sum_of_subset_of_nonneg hS0sub
      (fun s _ _ => mul_nonneg (trapW_nonneg N H s) (sq_nonneg _))
  let W : ℝ → ℂ := fun ξ => ∑ s ∈ S, (trapW N H s : ℂ) * eC (ξ * (s : ℝ))
  have hexpand : ((∑ s ∈ S, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 : ℝ) : ℂ) =
      ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, a θ₁ * star (a θ₂) * W (θ₁ - θ₂) := by
    push_cast
    have hsq : ∀ s ∈ S, ((‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 : ℝ) : ℂ) =
        (∑ θ₁ ∈ Θ, a θ₁ * eC (θ₁ * (s : ℝ))) * star (∑ θ₂ ∈ Θ, a θ₂ * eC (θ₂ * (s : ℝ))) := by
      intro s _
      rw [Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hrepl : ∑ s ∈ S, (trapW N H s : ℂ) * (‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ : ℂ) ^ 2 =
        ∑ s ∈ S, (trapW N H s : ℂ) *
          ((∑ θ₁ ∈ Θ, a θ₁ * eC (θ₁ * (s : ℝ))) * star (∑ θ₂ ∈ Θ, a θ₂ * eC (θ₂ * (s : ℝ)))) := by
      apply Finset.sum_congr rfl; intro s hs
      rw [← Complex.ofReal_pow, hsq s hs]
    rw [hrepl]
    have hexpand_s : ∑ s ∈ S, (trapW N H s : ℂ) *
        ((∑ θ₁ ∈ Θ, a θ₁ * eC (θ₁ * (s : ℝ))) * star (∑ θ₂ ∈ Θ, a θ₂ * eC (θ₂ * (s : ℝ)))) =
        ∑ s ∈ S, ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ,
          a θ₁ * star (a θ₂) * ((trapW N H s : ℂ) * eC ((θ₁ - θ₂) * (s : ℝ))) := by
      apply Finset.sum_congr rfl; intro s _
      simp only [star_sum, star_mul, Finset.sum_mul, Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl; intro θ₁ _
      apply Finset.sum_congr rfl; intro θ₂ _
      have he : eC (θ₁ * (s : ℝ)) * star (eC (θ₂ * (s : ℝ))) = eC ((θ₁ - θ₂) * (s : ℝ)) := by
        rw [← eC_sub]; congr 1; ring
      linear_combination (a θ₁ * star (a θ₂) * (trapW N H s : ℂ)) * he
    rw [hexpand_s, Finset.sum_comm]
    apply Finset.sum_congr rfl; intro θ₁ _
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl; intro θ₂ _
    simp only [W, Finset.mul_sum]
  have hnorm_sum : ∑ s ∈ S, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 ≤
      ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁‖ * ‖a θ₂‖ * ‖W (θ₁ - θ₂)‖ := by
    have hnn : 0 ≤ ∑ s ∈ S, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 :=
      Finset.sum_nonneg (fun s _ => mul_nonneg (trapW_nonneg N H s) (sq_nonneg _))
    calc ∑ s ∈ S, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2
        = ‖((∑ s ∈ S, trapW N H s * ‖∑ θ ∈ Θ, a θ * eC (θ * (s : ℝ))‖ ^ 2 : ℝ) : ℂ)‖ := by
          rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hnn]
      _ = ‖∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, a θ₁ * star (a θ₂) * W (θ₁ - θ₂)‖ := by rw [hexpand]
      _ ≤ ∑ θ₁ ∈ Θ, ‖∑ θ₂ ∈ Θ, a θ₁ * star (a θ₂) * W (θ₁ - θ₂)‖ := norm_sum_le _ _
      _ ≤ ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁ * star (a θ₂) * W (θ₁ - θ₂)‖ :=
          Finset.sum_le_sum (fun _ _ => norm_sum_le _ _)
      _ = ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁‖ * ‖a θ₂‖ * ‖W (θ₁ - θ₂)‖ := by
          apply Finset.sum_congr rfl; intro θ₁ _
          apply Finset.sum_congr rfl; intro θ₂ _
          simp only [norm_mul, norm_star]
  have hWsymm : ∀ ξ, ‖W (-ξ)‖ = ‖W ξ‖ := by
    intro ξ
    have hconj : W (-ξ) = star (W ξ) := by
      simp only [W, map_sum, map_mul, Complex.star_def, Complex.conj_ofReal]
      apply Finset.sum_congr rfl
      intro s _
      rw [show (-ξ) * (s : ℝ) = -(ξ * (s : ℝ)) by ring, eC_neg, Complex.star_def]
    rw [hconj, norm_star]
  have hrow : ∀ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖W (θ₁ - θ₂)‖ ≤ 2 * (N : ℝ) + 2 / δ + 1 := by
    intro θ₁ hθ₁
    rw [← Finset.add_sum_erase _ _ hθ₁, sub_self]
    have h0 : ‖W 0‖ = 2 * (N : ℝ) + (H : ℝ) := trapW_fourier_zero N H hH1
    have hoff : ∑ θ₂ ∈ Θ.erase θ₁, ‖W (θ₁ - θ₂)‖ ≤ 1 / ((H : ℝ) * δ ^ 2) := by
      calc ∑ θ₂ ∈ Θ.erase θ₁, ‖W (θ₁ - θ₂)‖
          ≤ ∑ θ₂ ∈ Θ.erase θ₁, 1 / (4 * (H : ℝ) * (distToInt (θ₁ - θ₂)) ^ 2) := by
            apply Finset.sum_le_sum
            intro θ₂ h2
            have hne : θ₁ ≠ θ₂ := (Finset.mem_erase.mp h2).1.symm
            have hdpos : 0 < distToInt (θ₁ - θ₂) :=
              lt_of_lt_of_le hδ (hsep θ₁ hθ₁ θ₂ (Finset.mem_of_mem_erase h2) hne)
            exact norm_trapW_fourier_le hH1 (θ₁ - θ₂) hdpos
        _ = (1 / (4 * (H : ℝ))) * ∑ θ₂ ∈ Θ.erase θ₁, 1 / (distToInt (θ₁ - θ₂)) ^ 2 := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl; intro θ₂ _; ring
        _ ≤ (1 / (4 * (H : ℝ))) * (4 / δ ^ 2) := by
            apply mul_le_mul_of_nonneg_left (sum_inv_distToInt_sq_le hδ Θ hsep θ₁ hθ₁) (by positivity)
        _ = 1 / ((H : ℝ) * δ ^ 2) := by ring
    have hHinv : 1 / ((H : ℝ) * δ ^ 2) ≤ 1 / δ := by
      have hHpos : (0 : ℝ) < H := by exact_mod_cast (show 0 < H by omega)
      rw [div_le_div_iff₀ (by positivity) hδ, one_mul, one_mul]
      have h1 := mul_le_mul_of_nonneg_right hH_ge (sq_nonneg δ)
      have hsimp : 1 / δ * δ ^ 2 = δ := by field_simp [hδ.ne']
      linarith
    calc ‖W 0‖ + ∑ θ₂ ∈ Θ.erase θ₁, ‖W (θ₁ - θ₂)‖
        ≤ (2 * (N : ℝ) + (H : ℝ)) + 1 / ((H : ℝ) * δ ^ 2) := by linarith [h0, hoff]
      _ ≤ (2 * (N : ℝ) + (1 / δ + 1)) + 1 / δ := by linarith [hH_le, hHinv]
      _ = 2 * (N : ℝ) + 2 / δ + 1 := by ring
  have hschur : ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁‖ * ‖a θ₂‖ * ‖W (θ₁ - θ₂)‖ ≤
      (2 * (N : ℝ) + 2 / δ + 1) * ∑ θ ∈ Θ, ‖a θ‖ ^ 2 := by
    have hhalf : ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁‖ * ‖a θ₂‖ * ‖W (θ₁ - θ₂)‖ ≤
        ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ((‖a θ₁‖ ^ 2 + ‖a θ₂‖ ^ 2) / 2) * ‖W (θ₁ - θ₂)‖ := by
      apply Finset.sum_le_sum; intro θ₁ _
      apply Finset.sum_le_sum; intro θ₂ _
      apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
      nlinarith [sq_nonneg (‖a θ₁‖ - ‖a θ₂‖)]
    have hsplit : ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ((‖a θ₁‖ ^ 2 + ‖a θ₂‖ ^ 2) / 2) * ‖W (θ₁ - θ₂)‖ =
        ∑ θ₁ ∈ Θ, ‖a θ₁‖ ^ 2 * (∑ θ₂ ∈ Θ, ‖W (θ₁ - θ₂)‖) := by
      have h1 : ∀ θ₁ θ₂ : ℝ, ((‖a θ₁‖ ^ 2 + ‖a θ₂‖ ^ 2) / 2) * ‖W (θ₁ - θ₂)‖ =
          (1 / 2) * (‖a θ₁‖ ^ 2 * ‖W (θ₁ - θ₂)‖) + (1 / 2) * (‖a θ₂‖ ^ 2 * ‖W (θ₁ - θ₂)‖) := by
        intro θ₁ θ₂; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have hswap : ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₂‖ ^ 2 * ‖W (θ₁ - θ₂)‖ =
          ∑ θ₂ ∈ Θ, ∑ θ₁ ∈ Θ, ‖a θ₂‖ ^ 2 * ‖W (θ₂ - θ₁)‖ := by
        rw [Finset.sum_comm]
        apply Finset.sum_congr rfl; intro θ₂ _
        apply Finset.sum_congr rfl; intro θ₁ _
        rw [show θ₁ - θ₂ = -(θ₂ - θ₁) by ring, hWsymm]
      rw [hswap]
      have hfactor : (∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁‖ ^ 2 * ‖W (θ₁ - θ₂)‖) =
          ∑ θ₁ ∈ Θ, ‖a θ₁‖ ^ 2 * (∑ θ₂ ∈ Θ, ‖W (θ₁ - θ₂)‖) := by
        apply Finset.sum_congr rfl; intro θ₁ _; rw [← Finset.mul_sum]
      rw [hfactor]
      ring
    calc ∑ θ₁ ∈ Θ, ∑ θ₂ ∈ Θ, ‖a θ₁‖ * ‖a θ₂‖ * ‖W (θ₁ - θ₂)‖
        ≤ ∑ θ₁ ∈ Θ, ‖a θ₁‖ ^ 2 * (∑ θ₂ ∈ Θ, ‖W (θ₁ - θ₂)‖) := hsplit ▸ hhalf
      _ ≤ ∑ θ₁ ∈ Θ, ‖a θ₁‖ ^ 2 * (2 * (N : ℝ) + 2 / δ + 1) := by
          apply Finset.sum_le_sum
          intro θ₁ hθ₁
          exact mul_le_mul_of_nonneg_left (hrow θ₁ hθ₁) (sq_nonneg _)
      _ = (2 * (N : ℝ) + 2 / δ + 1) * ∑ θ ∈ Θ, ‖a θ‖ ^ 2 := by
          rw [← Finset.sum_mul, mul_comm]
  exact hstep1.trans (hnorm_sum.trans hschur)

/- ## Section 4: Prime-Fraction Uniqueness, Power-Mean, and Single Good-Scale Bound -/

private lemma pow_sum_le_card_mul_sum_pow {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (n : ℕ) (hn : 1 ≤ n) :
    (∑ i ∈ s, f i) ^ n ≤ (s.card : ℝ) ^ (n - 1) * ∑ i ∈ s, (f i) ^ n := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp [Nat.ne_of_gt hn]
  have hcard : (0 : ℝ) < s.card := by exact_mod_cast Finset.card_pos.mpr hs
  have hconv : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun x : ℝ => x ^ n) := convexOn_pow n
  have hw_nn : ∀ i ∈ s, (0 : ℝ) ≤ (1 : ℝ) / (s.card : ℝ) := fun _ _ => by positivity
  have hw_sum : ∑ _i ∈ s, (1 : ℝ) / (s.card : ℝ) = 1 := by
    rw [Finset.sum_const, nsmul_eq_mul]
    field_simp [hcard.ne']
  have hj := hconv.map_sum_le hw_nn hw_sum (fun i hi => hf i hi)
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rw [mul_pow, one_div, inv_pow] at hj
  have hpow : (s.card : ℝ) ^ n = (s.card : ℝ) ^ (n - 1) * (s.card : ℝ) := by
    rw [← pow_succ, Nat.sub_add_cancel hn]
  have hmul := mul_le_mul_of_nonneg_left hj (pow_nonneg hcard.le n)
  rw [← mul_assoc, mul_inv_cancel₀ (pow_ne_zero n hcard.ne'), one_mul] at hmul
  rw [hpow, mul_assoc] at hmul
  have hcancel : (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, f i ^ n) = ∑ i ∈ s, f i ^ n := by
    rw [← mul_assoc, mul_inv_cancel₀ hcard.ne', one_mul]
  rwa [hcancel] at hmul

private lemma mul_div_of_dvd_rat {Q p : ℕ} (hp : p ≠ 0) (hd : p ∣ Q) (r : ℚ) :
    (Q : ℚ) * (r / (p : ℚ)) = ((Q / p : ℕ) : ℚ) * r := by
  have hdiv : (Q / p : ℕ) * p = Q := Nat.div_mul_cancel hd
  have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp
  have hQ : (Q : ℚ) = ((Q / p : ℕ) : ℚ) * (p : ℚ) := by exact_mod_cast hdiv.symm
  rw [hQ]; field_simp [hp0]

private lemma prime_frac_unique {m : ℕ}
    {p p' : Fin m → ℕ} (hp : ∀ i, (p i).Prime) (hp' : ∀ i, (p' i).Prime)
    (hinj : Function.Injective p) (_hinj' : Function.Injective p')
    {r r' : Fin m → ℕ} (hr1 : ∀ i, 1 ≤ r i) (hr2 : ∀ i, r i < p i)
    (_hr1' : ∀ i, 1 ≤ r' i) (hr2' : ∀ i, r' i < p' i)
    (hfrac : Int.fract (∑ i : Fin m, (r i : ℝ) / (p i : ℝ)) =
             Int.fract (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))) :
    ∃ σ : Equiv.Perm (Fin m), (∀ i, p' (σ i) = p i) ∧ (∀ i, r' (σ i) = r i) := by
  have hint_real : ∃ k : ℤ,
      (∑ i : Fin m, (r i : ℝ) / (p i : ℝ)) - (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ)) = (k : ℝ) := by
    refine ⟨⌊∑ i : Fin m, (r i : ℝ) / (p i : ℝ)⌋ - ⌊∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ)⌋, ?_⟩
    have h1 := Int.fract_add_floor (∑ i : Fin m, (r i : ℝ) / (p i : ℝ))
    have h2 := Int.fract_add_floor (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))
    push_cast
    linarith
  obtain ⟨k, hk_real⟩ := hint_real
  have hk_rat : (∑ i : Fin m, (r i : ℚ) / (p i : ℚ)) -
      (∑ i : Fin m, (r' i : ℚ) / (p' i : ℚ)) = (k : ℚ) := by
    apply Rat.cast_injective (α := ℝ)
    push_cast
    exact hk_real
  -- Helper: multiplying by ∏ of all primes other than q shows q divides the residue difference
  have hmem : ∀ i : Fin m, ∃ j : Fin m, p' j = p i := by
    intro i0
    by_contra hno
    push Not at hno
    let Q : ℕ := (∏ i ∈ Finset.univ.erase i0, p i) * (∏ j : Fin m, p' j)
    have hQ_cop : Nat.Coprime (p i0) Q := by
      apply Nat.Coprime.mul_right
      · apply Nat.Coprime.prod_right
        intro i hi
        have hne : p i0 ≠ p i := fun h => (Finset.mem_erase.mp hi).1 (hinj h.symm)
        exact ((hp i0).coprime_iff_not_dvd).mpr (fun hd => hne (((hp i).eq_one_or_self_of_dvd _ hd).resolve_left (hp i0).ne_one))
      · apply Nat.Coprime.prod_right
        intro j _
        have hne : p i0 ≠ p' j := fun h => hno j h.symm
        exact ((hp i0).coprime_iff_not_dvd).mpr (fun hd => hne (((hp' j).eq_one_or_self_of_dvd _ hd).resolve_left (hp i0).ne_one))
    -- Multiply hk_rat by Q: every term except i0 is an integer, so Q * r i0 / p i0 is an integer
    have hmul := congrArg (fun x : ℚ => (Q : ℚ) * x) hk_rat
    have hterm1 : (Q : ℚ) * ∑ i : Fin m, (r i : ℚ) / (p i : ℚ) =
        (Q : ℚ) * ((r i0 : ℚ) / (p i0 : ℚ)) +
        ∑ i ∈ Finset.univ.erase i0, (Q : ℚ) * ((r i : ℚ) / (p i : ℚ)) := by
      rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)]
    have hdvd1 : ∀ i ∈ Finset.univ.erase i0, p i ∣ Q := fun i hi =>
      dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p hi) _
    have hdvd2 : ∀ j : Fin m, p' j ∣ Q := fun j =>
      dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p' (Finset.mem_univ j)) _
    have hint_s1 : ∃ z1 : ℤ, ∑ i ∈ Finset.univ.erase i0, (Q : ℚ) * ((r i : ℚ) / (p i : ℚ)) = z1 := by
      refine ⟨∑ i ∈ Finset.univ.erase i0, ((Q / p i * r i : ℕ) : ℤ), ?_⟩
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro i hi
      rw [mul_div_of_dvd_rat (hp i).ne_zero (hdvd1 i hi) (r i : ℚ)]
    have hint_s2 : ∃ z2 : ℤ, (Q : ℚ) * ∑ j : Fin m, (r' j : ℚ) / (p' j : ℚ) = z2 := by
      rw [Finset.mul_sum]
      refine ⟨∑ j : Fin m, ((Q / p' j * r' j : ℕ) : ℤ), ?_⟩
      simp only [Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      apply Finset.sum_congr rfl
      intro j _
      rw [mul_div_of_dvd_rat (hp' j).ne_zero (hdvd2 j) (r' j : ℚ)]
    obtain ⟨z1, hz1⟩ := hint_s1
    obtain ⟨z2, hz2⟩ := hint_s2
    rw [mul_sub, hterm1, hz1, hz2] at hmul
    have hqr_int : (Q : ℚ) * ((r i0 : ℚ) / (p i0 : ℚ)) = ((Q * k + z2 - z1 : ℤ) : ℚ) := by
      push_cast; linarith
    have hp0 : (p i0 : ℚ) ≠ 0 := by exact_mod_cast (hp i0).ne_zero
    have heq_int : ((Q * r i0 : ℕ) : ℤ) = (Q * k + z2 - z1) * (p i0 : ℤ) := by
      have h1 : ((Q * r i0 : ℕ) : ℚ) = ((Q * k + z2 - z1 : ℤ) : ℚ) * (p i0 : ℚ) := by
        have h2 := congrArg (fun x : ℚ => x * (p i0 : ℚ)) hqr_int
        have hlhs : (Q : ℚ) * ((r i0 : ℚ) / (p i0 : ℚ)) * (p i0 : ℚ) = ((Q * r i0 : ℕ) : ℚ) := by
          field_simp [hp0]
          push_cast; ring
        linarith
      exact_mod_cast h1
    have hpdvd : p i0 ∣ Q * r i0 := by
      have : (p i0 : ℤ) ∣ ((Q * r i0 : ℕ) : ℤ) := ⟨Q * k + z2 - z1, by linarith⟩
      exact Int.ofNat_dvd.mp this
    have hpdvd_r : p i0 ∣ r i0 := hQ_cop.dvd_of_dvd_mul_left hpdvd
    have hle := Nat.le_of_dvd (by have := hr1 i0; omega) hpdvd_r
    have hlt := hr2 i0
    omega
  choose f hf using hmem
  have hf_inj : Function.Injective f := by
    intro i j hij
    exact hinj (by rw [← hf i, ← hf j, hij])
  let σ : Equiv.Perm (Fin m) := Equiv.ofBijective f (Finite.injective_iff_bijective.mp hf_inj)
  refine ⟨σ, hf, ?_⟩
  intro i0
  have hsum_eq : ∑ j : Fin m, (r' j : ℚ) / (p' j : ℚ) =
      ∑ i : Fin m, (r' (σ i) : ℚ) / (p i : ℚ) := by
    rw [← Fintype.sum_equiv σ (fun i => (r' (σ i) : ℚ) / (p i : ℚ))
      (fun j => (r' j : ℚ) / (p' j : ℚ))]
    intro i
    simp [σ, hf i]
  rw [hsum_eq, ← Finset.sum_sub_distrib] at hk_rat
  let Q : ℕ := ∏ i ∈ Finset.univ.erase i0, p i
  have hQ_cop : Nat.Coprime (p i0) Q := by
    apply Nat.Coprime.prod_right
    intro i hi
    have hne : p i0 ≠ p i := fun h => (Finset.mem_erase.mp hi).1 (hinj h.symm)
    exact ((hp i0).coprime_iff_not_dvd).mpr (fun hd => hne (((hp i).eq_one_or_self_of_dvd _ hd).resolve_left (hp i0).ne_one))
  have hmul := congrArg (fun x : ℚ => (Q : ℚ) * x) hk_rat
  rw [Finset.mul_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i0)] at hmul
  have hint_rest : ∃ z : ℤ, ∑ i ∈ Finset.univ.erase i0,
      (Q : ℚ) * ((r i : ℚ) / (p i : ℚ) - (r' (σ i) : ℚ) / (p i : ℚ)) = z := by
    refine ⟨∑ i ∈ Finset.univ.erase i0, ((Q / p i : ℕ) : ℤ) * ((r i : ℤ) - (r' (σ i) : ℤ)), ?_⟩
    simp only [Int.cast_sum, Int.cast_mul, Int.cast_sub, Int.cast_natCast]
    apply Finset.sum_congr rfl
    intro i hi
    rw [← sub_div, mul_div_of_dvd_rat (hp i).ne_zero (Finset.dvd_prod_of_mem p hi) ((r i : ℚ) - (r' (σ i) : ℚ))]
  obtain ⟨z, hz⟩ := hint_rest
  rw [hz] at hmul
  have hp0 : (p i0 : ℚ) ≠ 0 := by exact_mod_cast (hp i0).ne_zero
  have heq_int : (Q : ℤ) * ((r i0 : ℤ) - (r' (σ i0) : ℤ)) = (Q * k - z) * (p i0 : ℤ) := by
    have h1 : (Q : ℚ) * ((r i0 : ℚ) - (r' (σ i0) : ℚ)) = ((Q * k - z : ℤ) : ℚ) * (p i0 : ℚ) := by
      have h2 := congrArg (fun x : ℚ => x * (p i0 : ℚ))
        (show (Q : ℚ) * ((r i0 : ℚ) / (p i0 : ℚ) - (r' (σ i0) : ℚ) / (p i0 : ℚ)) = (Q : ℚ) * (k : ℚ) - (z : ℚ) by
          linear_combination hmul)
      have hlhs : (Q : ℚ) * ((r i0 : ℚ) / (p i0 : ℚ) - (r' (σ i0) : ℚ) / (p i0 : ℚ)) * (p i0 : ℚ) =
          (Q : ℚ) * ((r i0 : ℚ) - (r' (σ i0) : ℚ)) := by
        field_simp [hp0]
      push_cast
      linarith
    exact_mod_cast h1
  have hpdvd : (p i0 : ℤ) ∣ (Q : ℤ) * ((r i0 : ℤ) - (r' (σ i0) : ℤ)) :=
    ⟨Q * k - z, by linarith⟩
  have hpdvd_diff : (p i0 : ℤ) ∣ (r i0 : ℤ) - (r' (σ i0) : ℤ) :=
    (Int.isCoprime_iff_nat_coprime.mpr (by simpa using hQ_cop)).dvd_of_dvd_mul_left hpdvd
  obtain ⟨t, ht⟩ := hpdvd_diff
  have hr_lt : r i0 < p i0 := hr2 i0
  have hr'_lt : r' (σ i0) < p i0 := by rw [← hf i0]; exact hr2' (σ i0)
  have ht0 : t = 0 := by nlinarith
  have hdiff0 : (r i0 : ℤ) - (r' (σ i0) : ℤ) = 0 := by rw [ht, ht0, mul_zero]
  omega

/-- Separation bound for distinct sums of `m` rational fractions with denominators `≤ B`. -/
private lemma frac_sep {m : ℕ} {B : ℝ} (hB : 1 ≤ B)
    {p p' : Fin m → ℕ} (hp_pos : ∀ i, 1 ≤ p i) (hp_le : ∀ i, (p i : ℝ) ≤ B)
    (hp'_pos : ∀ i, 1 ≤ p' i) (hp'_le : ∀ i, (p' i : ℝ) ≤ B)
    {r r' : Fin m → ℕ}
    (hne : Int.fract (∑ i : Fin m, (r i : ℝ) / (p i : ℝ)) ≠
           Int.fract (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))) :
    1 / B ^ (2 * m) ≤
      distToInt (Int.fract (∑ i : Fin m, (r i : ℝ) / (p i : ℝ)) -
                 Int.fract (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))) := by
  let θ₁ := Int.fract (∑ i : Fin m, (r i : ℝ) / (p i : ℝ))
  let θ₂ := Int.fract (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))
  let Q : ℕ := (∏ i : Fin m, p i) * (∏ i : Fin m, p' i)
  have hQ_pos : 0 < Q := Nat.mul_pos (Finset.prod_pos (fun i _ => hp_pos i))
    (Finset.prod_pos (fun i _ => hp'_pos i))
  have hQ_le : (Q : ℝ) ≤ B ^ (2 * m) := by
    have h1 : ((∏ i : Fin m, p i : ℕ) : ℝ) ≤ B ^ m := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin m, (p i : ℝ) ≤ ∏ _i : Fin m, B :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hp_le i)
        _ = B ^ m := by simp
    have h2 : ((∏ i : Fin m, p' i : ℕ) : ℝ) ≤ B ^ m := by
      rw [Nat.cast_prod]
      calc ∏ i : Fin m, (p' i : ℝ) ≤ ∏ _i : Fin m, B :=
            Finset.prod_le_prod (fun i _ => Nat.cast_nonneg _) (fun i _ => hp'_le i)
        _ = B ^ m := by simp
    rw [Nat.cast_mul, show 2 * m = m + m by omega, pow_add]
    exact mul_le_mul h1 h2 (by positivity) (by positivity)
  -- Express (θ₁ - θ₂) - round(θ₁ - θ₂) as num / Q for an integer num ≠ 0
  have hdiff_int : ∃ num : ℤ,
      ((θ₁ - θ₂ - round (θ₁ - θ₂)) : ℝ) = (num : ℝ) / (Q : ℝ) := by
    have hQ_mul : ∃ z : ℤ, (Q : ℚ) * ((∑ i : Fin m, (r i : ℚ) / (p i : ℚ)) -
        (∑ i : Fin m, (r' i : ℚ) / (p' i : ℚ))) = z := by
      rw [mul_sub, Finset.mul_sum, Finset.mul_sum]
      refine ⟨(∑ i : Fin m, ((Q / p i * r i : ℕ) : ℤ)) -
              (∑ i : Fin m, ((Q / p' i * r' i : ℕ) : ℤ)), ?_⟩
      simp only [Int.cast_sub, Int.cast_sum, Int.cast_mul, Int.cast_natCast, Nat.cast_mul]
      congr 1
      · apply Finset.sum_congr rfl; intro i _
        have hd : p i ∣ Q := dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem p (Finset.mem_univ i)) _
        rw [mul_div_of_dvd_rat (show p i ≠ 0 by have := hp_pos i; omega) hd (r i : ℚ)]
      · apply Finset.sum_congr rfl; intro i _
        have hd : p' i ∣ Q := dvd_mul_of_dvd_right (Finset.dvd_prod_of_mem p' (Finset.mem_univ i)) _
        rw [mul_div_of_dvd_rat (show p' i ≠ 0 by have := hp'_pos i; omega) hd (r' i : ℚ)]
    obtain ⟨z, hz⟩ := hQ_mul
    have hzR : (Q : ℝ) * ((∑ i : Fin m, (r i : ℝ) / (p i : ℝ)) -
        (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))) = (z : ℝ) := by
      have hc := congrArg (Rat.cast (K := ℝ)) hz
      push_cast at hc
      exact hc
    let shift : ℤ := ⌊∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ)⌋ -
        ⌊∑ i : Fin m, (r i : ℝ) / (p i : ℝ)⌋ - round (θ₁ - θ₂)
    refine ⟨z + (Q : ℤ) * shift, ?_⟩
    have h1 := Int.fract_add_floor (∑ i : Fin m, (r i : ℝ) / (p i : ℝ))
    have h2 := Int.fract_add_floor (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ))
    have hQposR : (0 : ℝ) < Q := by exact_mod_cast hQ_pos
    rw [eq_div_iff hQposR.ne']
    push_cast [shift]
    have hθ1 : θ₁ = Int.fract (∑ i : Fin m, (r i : ℝ) / (p i : ℝ)) := rfl
    have hθ2 : θ₂ = Int.fract (∑ i : Fin m, (r' i : ℝ) / (p' i : ℝ)) := rfl
    rw [hθ1, hθ2] at *
    linear_combination (Q : ℝ) * h1 - (Q : ℝ) * h2 + hzR
  obtain ⟨num, hnum⟩ := hdiff_int
  have hnum_ne : num ≠ 0 := by
    intro h0
    rw [h0, Int.cast_zero, zero_div] at hnum
    have hdiff_eq : θ₁ - θ₂ = (round (θ₁ - θ₂) : ℝ) := by linarith
    have hlo1 : 0 ≤ θ₁ := Int.fract_nonneg _
    have hhi1 : θ₁ < 1 := Int.fract_lt_one _
    have hlo2 : 0 ≤ θ₂ := Int.fract_nonneg _
    have hhi2 : θ₂ < 1 := Int.fract_lt_one _
    have hr_gt : (-1 : ℝ) < (round (θ₁ - θ₂) : ℝ) := by linarith
    have hr_lt : (round (θ₁ - θ₂) : ℝ) < 1 := by linarith
    have hr_gt' : (-1 : ℤ) < round (θ₁ - θ₂) := by exact_mod_cast hr_gt
    have hr_lt' : round (θ₁ - θ₂) < 1 := by exact_mod_cast hr_lt
    have hr0 : round (θ₁ - θ₂) = 0 := by omega
    rw [hr0, Int.cast_zero] at hdiff_eq
    exact hne (sub_eq_zero.mp hdiff_eq)
  have habs_ge : (1 : ℝ) ≤ |(num : ℝ)| := by
    have : (1 : ℤ) ≤ |num| := Int.one_le_abs hnum_ne
    exact_mod_cast this
  change 1 / B ^ (2 * m) ≤ |θ₁ - θ₂ - round (θ₁ - θ₂)|
  rw [hnum, abs_div, abs_of_pos (by exact_mod_cast hQ_pos : (0 : ℝ) < Q)]
  calc 1 / B ^ (2 * m) ≤ 1 / (Q : ℝ) := one_div_le_one_div_of_le (by exact_mod_cast hQ_pos) hQ_le
    _ ≤ |(num : ℝ)| / (Q : ℝ) := div_le_div_of_nonneg_right habs_ge (by positivity)

/-- Helper 0: Fiber decomposition of sums over `(I ×ˢ Ico 1 (X2 + 1)).filter (pr.2 < pr.1)`. -/
private lemma sum_bandPairs {α : Type*} [AddCommMonoid α] {I : Finset ℕ} {X2 : ℕ}
    (hI_le : ∀ p ∈ I, p ≤ X2) (g : ℕ × ℕ → α) :
    ∑ x ∈ (I ×ˢ Finset.Ico 1 (X2 + 1)).filter (fun pr => pr.2 < pr.1), g x =
      ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, g (p, r) := by
  let Ω := (I ×ˢ Finset.Ico 1 (X2 + 1)).filter (fun pr => pr.2 < pr.1)
  have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω) (t := I) (g := Prod.fst)
    (fun pr hpr => (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).1) g
  rw [← hfib]
  apply Finset.sum_congr rfl; intro p hp
  have hfil : Ω.filter (fun pr => pr.1 = p) = (Finset.Ico 1 p).image (fun r => (p, r)) := by
    ext ⟨p', r⟩
    simp only [Ω, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · rintro ⟨⟨⟨_, ⟨h1, _⟩⟩, hlt⟩, rfl⟩; exact ⟨r, ⟨h1, hlt⟩, rfl, rfl⟩
    · rintro ⟨r', ⟨h1, hlt⟩, rfl, rfl⟩
      have hpX2 := hI_le p hp
      exact ⟨⟨⟨hp, ⟨h1, by omega⟩⟩, hlt⟩, rfl⟩
  rw [hfil, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]

/-- Helper 0b: `(∑ x ∈ s, g x) ^ m = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => s), ∏ i, g (f i)`. -/
private lemma sum_pow_eq_piFinset {α β : Type*} [DecidableEq α] [CommSemiring β]
    (s : Finset α) (g : α → β) (m : ℕ) :
    (∑ x ∈ s, g x) ^ m = ∑ f ∈ Fintype.piFinset (fun _ : Fin m => s), ∏ i : Fin m, g (f i) := by
  have h1 : (∑ x ∈ s, g x) ^ m = ∏ _i : Fin m, ∑ x ∈ s, g x := by simp
  rw [h1, Finset.prod_univ_sum]

/-- Helper 1: Fourier split on a prime band `I` using plain `ℕ × ℕ` pairs `(p, r)` with `1 ≤ r < p`. -/
private lemma band_fourier_split {I D : Finset ℕ} {X2 : ℕ}
    (hIprime : ∀ p ∈ I, p.Prime) (hI_le : ∀ p ∈ I, p ≤ X2)
    (S T : ∀ p : ℕ, Finset (ZMod p)) (hST : ∀ p ∈ I, (S p).card + (T p).card ≤ p) :
    let Ω : Finset (ℕ × ℕ) := (I ×ˢ Finset.Ico 1 (X2 + 1)).filter (fun pr => pr.2 < pr.1)
    ∃ w : ℕ × ℕ → ℂ,
      (∀ p ∈ I, ∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖ ≤ Real.log p / p) ∧
      (∀ p ∈ I, ∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖ ^ 2 ≤ (Real.log p / p) ^ 2) ∧
      (∑ p ∈ I, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
        (1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) * (D.card : ℝ) +
          ∑ s ∈ D, ‖∑ x ∈ Ω, w x * eC (-((x.2 : ℝ) * (s : ℝ) / (x.1 : ℝ)))‖ := by
  intro Ω
  let FD : ℕ → ℕ → ℂ := fun p r => ∑ s ∈ D, eC (-((r : ℝ) * (s : ℝ) / (p : ℝ)))
  let β : ℕ → ℕ → ℝ := fun p r =>
    (Real.log (p : ℝ) / (p : ℝ)) * ‖cCoeff p (S p) (T p) (r : ZMod p)‖
  let phase : ℕ → ℕ → ℂ := fun p r =>
    if FD p r = 0 then 1 else star (FD p r) / (‖FD p r‖ : ℂ)
  let w : ℕ × ℕ → ℂ := fun pr => (β pr.1 pr.2 : ℂ) * phase pr.1 pr.2
  have hphase_norm : ∀ p r, ‖phase p r‖ = 1 := by
    intro p r
    simp only [phase]
    split_ifs with h0
    · simp
    · rw [norm_div, norm_star, Complex.norm_real, Real.norm_of_nonneg (norm_nonneg _),
        div_self (norm_ne_zero_iff.mpr h0)]
  have hphase_mul : ∀ p r, phase p r * FD p r = (‖FD p r‖ : ℂ) := by
    intro p r
    simp only [phase]
    split_ifs with h0
    · simp [h0]
    · rw [div_mul_eq_mul_div, mul_comm (star _), Complex.star_def, Complex.mul_conj,
        Complex.normSq_eq_norm_sq]
      have hn : (‖FD p r‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (norm_ne_zero_iff.mpr h0)
      push_cast
      field_simp [hn]
  have hw_norm : ∀ p ∈ I, ∀ r, ‖w (p, r)‖ = β p r := by
    intro p hp r
    have hβ_nn : 0 ≤ β p r := mul_nonneg
      (div_nonneg (OMA.R_Green58_green_58_R3.logp_pos (hIprime p hp)) (Nat.cast_nonneg _)) (norm_nonneg _)
    simp only [w, norm_mul, hphase_norm, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hβ_nn]
  -- Bijection between (univ : Finset (ZMod p)).erase 0 and Finset.Ico 1 p via ZMod.val
  have hbij_zmod : ∀ {p : ℕ} [NeZero p] (f : ZMod p → ℝ),
      ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, f r = ∑ k ∈ Finset.Ico 1 p, f (k : ZMod p) := by
    intro p _ f
    refine Finset.sum_bij (fun r _ => r.val) ?_ ?_ ?_ ?_
    · intro r hr
      have hne0 : r ≠ 0 := (Finset.mem_erase.mp hr).1
      exact Finset.mem_Ico.mpr ⟨Nat.pos_of_ne_zero (fun h => hne0 ((ZMod.val_eq_zero r).mp h)), r.val_lt⟩
    · intro r1 _ r2 _ h; exact ZMod.val_injective p h
    · intro k hk
      obtain ⟨hk1, hkp⟩ := Finset.mem_Ico.mp hk
      refine ⟨(k : ZMod p), Finset.mem_erase.mpr ⟨?_, Finset.mem_univ _⟩, ?_⟩
      · intro h0
        have := congrArg ZMod.val h0
        rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkp, ZMod.val_zero] at this
        omega
      · rw [ZMod.val_natCast, Nat.mod_eq_of_lt hkp]
    · intro r _; simp
  refine ⟨w, ?_, ?_, ?_⟩
  · intro p hp
    have hpr := hIprime p hp
    have : NeZero p := ⟨hpr.ne_zero⟩
    have hlog_nn : 0 ≤ Real.log p / p := div_nonneg (OMA.R_Green58_green_58_R3.logp_pos hpr) (Nat.cast_nonneg _)
    have h1 : ∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖ =
        (Real.log p / p) * ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p (S p) (T p) r‖ := by
      rw [hbij_zmod, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [hw_norm p hp k]
    rw [h1]
    have h2 := sum_norm_cCoeff_le (S p) (T p) (hST p hp)
    nlinarith
  · intro p hp
    have hpr := hIprime p hp
    have : NeZero p := ⟨hpr.ne_zero⟩
    have h1 : ∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖ ^ 2 =
        (Real.log p / p) ^ 2 * ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p (S p) (T p) r‖ ^ 2 := by
      rw [hbij_zmod, Finset.mul_sum]
      apply Finset.sum_congr rfl; intro k _
      rw [hw_norm p hp k]; dsimp only [β]; ring
    rw [h1]
    have h2 := sum_norm_sq_cCoeff_le (S p) (T p) (hST p hp)
    nlinarith [sq_nonneg (Real.log p / p)]
  · let Z : ℝ := ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, β p r * ‖FD p r‖
    have hsplit_Z :
        (∑ p ∈ I, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
          (1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) * (D.card : ℝ) + Z := by
      have hper_p : ∀ p ∈ I,
          Real.log p * (∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
            (1 / 4 : ℝ) * (Real.log p / p) * (D.card : ℝ) +
              ∑ r ∈ Finset.Ico 1 p, β p r * ‖FD p r‖ := by
        intro p hp
        have hpr := hIprime p hp
        have : NeZero p := ⟨hpr.ne_zero⟩
        have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := OMA.R_Green58_green_58_R3.logp_pos hpr
        have hsum_eq : ∑ s ∈ D, (((S p).addConvolution (T p) (s : ZMod p) : ℂ) / (p : ℂ)) =
            ((S p).card : ℂ) * ((T p).card : ℂ) / ((p : ℂ) ^ 2) * (D.card : ℂ) +
              ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, cCoeff p (S p) (T p) r * FD p r.val := by
          simp_rw [addConv_fourier (S p) (T p), Finset.sum_add_distrib, Finset.sum_const, nsmul_eq_mul]
          congr 1
          · ring
          · rw [Finset.sum_comm]
            apply Finset.sum_congr rfl; intro r _
            simp only [FD, Finset.mul_sum]
        have hre := congrArg Complex.re hsum_eq
        have hlhs_re : (∑ s ∈ D, (((S p).addConvolution (T p) (s : ZMod p) : ℂ) / (p : ℂ))).re =
            ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) := by
          rw [Complex.re_sum]
          apply Finset.sum_congr rfl; intro s _
          have hc : ((S p).addConvolution (T p) (s : ZMod p) : ℂ) / (p : ℂ) =
              ((((S p).addConvolution (T p) (s : ZMod p) : ℝ) / (p : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hc, Complex.ofReal_re]
        rw [hlhs_re, Complex.add_re] at hre
        have hmain_re : (((S p).card : ℂ) * ((T p).card : ℂ) / ((p : ℂ) ^ 2) * (D.card : ℂ)).re =
            ((S p).card : ℝ) * ((T p).card : ℝ) / (p : ℝ) ^ 2 * (D.card : ℝ) := by
          have hc : ((S p).card : ℂ) * ((T p).card : ℂ) / ((p : ℂ) ^ 2) * (D.card : ℂ) =
              ((((S p).card : ℝ) * ((T p).card : ℝ) / (p : ℝ) ^ 2 * (D.card : ℝ) : ℝ) : ℂ) := by
            push_cast; rfl
          rw [hc, Complex.ofReal_re]
        have hmain_le : ((S p).card : ℝ) * ((T p).card : ℝ) / (p : ℝ) ^ 2 ≤ 1 / 4 := by
          have hst : ((S p).card : ℝ) + ((T p).card : ℝ) ≤ (p : ℝ) := by exact_mod_cast hST p hp
          rw [div_le_iff₀ (sq_pos_of_pos hp_pos)]
          nlinarith [sq_nonneg (((S p).card : ℝ) - ((T p).card : ℝ))]
        have herr_le : (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
            cCoeff p (S p) (T p) r * FD p r.val).re ≤
            ∑ k ∈ Finset.Ico 1 p, ‖cCoeff p (S p) (T p) (k : ZMod p)‖ * ‖FD p k‖ := by
          have h1 : (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0,
              cCoeff p (S p) (T p) r * FD p r.val).re ≤
              ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p (S p) (T p) r‖ * ‖FD p r.val‖ := by
            calc _ ≤ ‖∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, cCoeff p (S p) (T p) r * FD p r.val‖ :=
                  Complex.re_le_norm _
              _ ≤ ∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, ‖cCoeff p (S p) (T p) r * FD p r.val‖ :=
                  norm_sum_le _ _
              _ = _ := Finset.sum_congr rfl (fun _ _ => norm_mul _ _)
          refine h1.trans (le_of_eq ?_)
          rw [hbij_zmod (fun r => ‖cCoeff p (S p) (T p) r‖ * ‖FD p r.val‖)]
          apply Finset.sum_congr rfl; intro k hk
          rw [ZMod.val_natCast, Nat.mod_eq_of_lt (Finset.mem_Ico.mp hk).2]
        have hmul_eq : Real.log p * (∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) =
            (Real.log p / p) * (∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ)) := by
          rw [Finset.mul_sum, Finset.mul_sum]
          apply Finset.sum_congr rfl; intro s _; ring
        rw [hmul_eq, hre, hmain_re]
        have h1 : (Real.log p / p) * (((S p).card : ℝ) * ((T p).card : ℝ) / (p : ℝ) ^ 2 * (D.card : ℝ) +
            (∑ r ∈ (Finset.univ : Finset (ZMod p)).erase 0, cCoeff p (S p) (T p) r * FD p r.val).re) ≤
            (Real.log p / p) * ((1 / 4 : ℝ) * (D.card : ℝ) +
              ∑ k ∈ Finset.Ico 1 p, ‖cCoeff p (S p) (T p) (k : ZMod p)‖ * ‖FD p k‖) := by
          apply mul_le_mul_of_nonneg_left _ (div_nonneg hlogp_nn hp_pos.le)
          exact add_le_add (mul_le_mul_of_nonneg_right hmain_le (Nat.cast_nonneg _)) herr_le
        refine h1.trans (le_of_eq ?_)
        rw [mul_add, Finset.mul_sum]
        congr 1
        · ring
        · apply Finset.sum_congr rfl; intro k _; simp only [β]; ring
      calc ∑ p ∈ I, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ p ∈ I, ((1 / 4 : ℝ) * (Real.log p / p) * (D.card : ℝ) +
              ∑ r ∈ Finset.Ico 1 p, β p r * ‖FD p r‖) := Finset.sum_le_sum hper_p
        _ = (1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) * (D.card : ℝ) + Z := by
            rw [Finset.sum_add_distrib, ← Finset.sum_mul, ← Finset.mul_sum]
    have hΩ_sum : ∀ f : ℕ × ℕ → ℂ, ∑ x ∈ Ω, f x = ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, f (p, r) := by
      intro f
      have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω) (t := I) (g := Prod.fst)
        (fun pr hpr => (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).1) f
      rw [← hfib]
      apply Finset.sum_congr rfl; intro p hp
      have hfil : Ω.filter (fun pr => pr.1 = p) = (Finset.Ico 1 p).image (fun r => (p, r)) := by
        ext ⟨p', r⟩
        simp only [Ω, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_image,
          Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨_, ⟨h1, _⟩⟩, hlt⟩, rfl⟩
          exact ⟨r, ⟨h1, hlt⟩, rfl, rfl⟩
        · rintro ⟨r', ⟨h1, hlt⟩, rfl, rfl⟩
          have hpX2 := hI_le p hp
          exact ⟨⟨⟨hp, ⟨h1, by omega⟩⟩, hlt⟩, rfl⟩
      rw [hfil, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
    have hZ_eq : (Z : ℂ) = ∑ s ∈ D, ∑ x ∈ Ω, w x * eC (-((x.2 : ℝ) * (s : ℝ) / (x.1 : ℝ))) := by
      rw [Finset.sum_comm, hΩ_sum]
      have hZc : (Z : ℂ) = ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, (β p r : ℂ) * (‖FD p r‖ : ℂ) := by
        simp only [Z]; push_cast; rfl
      rw [hZc]
      apply Finset.sum_congr rfl; intro p _
      apply Finset.sum_congr rfl; intro r _
      rw [← hphase_mul p r]
      simp only [w, FD, Finset.mul_sum, mul_assoc]
    have hZ_nn : 0 ≤ Z := by
      apply Finset.sum_nonneg; intro p hp
      apply Finset.sum_nonneg; intro r _
      exact mul_nonneg (mul_nonneg (div_nonneg (OMA.R_Green58_green_58_R3.logp_pos (hIprime p hp))
        (Nat.cast_nonneg _)) (norm_nonneg _)) (norm_nonneg _)
    have hZ_le : Z ≤ ∑ s ∈ D, ‖∑ x ∈ Ω, w x * eC (-((x.2 : ℝ) * (s : ℝ) / (x.1 : ℝ)))‖ := by
      calc Z = ‖(Z : ℂ)‖ := by rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hZ_nn]
        _ = ‖∑ s ∈ D, ∑ x ∈ Ω, w x * eC (-((x.2 : ℝ) * (s : ℝ) / (x.1 : ℝ)))‖ := by rw [hZ_eq]
        _ ≤ _ := norm_sum_le _ _
    linarith

/-- Helper 2: Dual large sieve bound on the distinct-prime `m`-tuples over `ℕ × ℕ`. -/
private lemma band_dist_sieve {N m : ℕ} {B : ℝ} (hB : 1 ≤ B)
    (Ω : Finset (ℕ × ℕ)) (hΩ_pr : ∀ x ∈ Ω, x.1.Prime ∧ 1 ≤ x.2 ∧ x.2 < x.1 ∧ (x.1 : ℝ) ≤ B)
    (w : ℕ × ℕ → ℂ) :
    let Ωm := Fintype.piFinset (fun _ : Fin m => Ω)
    let Ωdist := Ωm.filter (fun f => Function.Injective (fun i => (f i).1))
    let term : (Fin m → ℕ × ℕ) → ℕ → ℂ := fun f s =>
      (∏ i : Fin m, w (f i)) * eC (-(∑ i : Fin m, ((f i).2 : ℝ) / ((f i).1 : ℝ)) * (s : ℝ))
    ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2 ≤
      (2 * (N : ℝ) + 2 * B ^ (2 * m) + 1) * (m.factorial : ℝ) * (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m := by
  intro Ωm Ωdist term
  let freq : (Fin m → ℕ × ℕ) → ℝ := fun f =>
    Int.fract (∑ i : Fin m, ((f i).2 : ℝ) / ((f i).1 : ℝ))
  let Θ : Finset ℝ := Ωdist.image freq
  let coeff : ℝ → ℂ := fun θ => ∑ f ∈ Ωdist with freq f = θ, ∏ i : Fin m, w (f i)
  have hrewrite : ∀ s : ℕ, ∑ f ∈ Ωdist, term f s = ∑ θ ∈ Θ, coeff θ * eC ((-θ) * (s : ℝ)) := by
    intro s
    simp only [coeff, Finset.sum_mul]
    rw [← Finset.sum_fiberwise_of_maps_to (g := freq) (fun f hf => Finset.mem_image_of_mem freq hf)]
    apply Finset.sum_congr rfl; intro θ _
    apply Finset.sum_congr rfl; intro f hf
    rw [← (Finset.mem_filter.mp hf).2]
    simp only [term, freq]
    congr 1
    let α := ∑ i : Fin m, ((f i).2 : ℝ) / ((f i).1 : ℝ)
    have hfr := Int.fract_add_floor α
    have harg : (-α) * (s : ℝ) = (-Int.fract α) * (s : ℝ) + ((-⌊α⌋ * (s : ℤ) : ℤ) : ℝ) := by
      push_cast; linear_combination (s : ℝ) * hfr
    rw [show -(∑ i : Fin m, ((f i).2 : ℝ) / ((f i).1 : ℝ)) * (s : ℝ) = (-α) * (s : ℝ) from rfl,
      harg, eC_add_int]
  let δ : ℝ := 1 / B ^ (2 * m)
  have hδ_pos : 0 < δ := by positivity
  have hΘ_sep : ∀ θ₁ ∈ Θ, ∀ θ₂ ∈ Θ, θ₁ ≠ θ₂ → δ ≤ distToInt (θ₁ - θ₂) := by
    intro θ₁ h1 θ₂ h2 hne
    obtain ⟨f1, hf1, rfl⟩ := Finset.mem_image.mp h1
    obtain ⟨f2, hf2, rfl⟩ := Finset.mem_image.mp h2
    have hm1 : ∀ i, f1 i ∈ Ω := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf1).1
    have hm2 : ∀ i, f2 i ∈ Ω := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf2).1
    exact frac_sep hB (fun i => (hΩ_pr _ (hm1 i)).1.one_lt.le) (fun i => (hΩ_pr _ (hm1 i)).2.2.2)
      (fun i => (hΩ_pr _ (hm2 i)).1.one_lt.le) (fun i => (hΩ_pr _ (hm2 i)).2.2.2) hne
  have hLS : ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2 ≤
      (2 * (N : ℝ) + 2 / δ + 1) * ∑ θ ∈ Θ, ‖coeff θ‖ ^ 2 := by
    let Θ' := Θ.image (fun θ => -θ)
    let a' : ℝ → ℂ := fun θ => coeff (-θ)
    have hsep' : ∀ x ∈ Θ', ∀ y ∈ Θ', x ≠ y → δ ≤ distToInt (x - y) := by
      intro x hx y hy hne
      obtain ⟨θ₁, h1, rfl⟩ := Finset.mem_image.mp hx
      obtain ⟨θ₂, h2, rfl⟩ := Finset.mem_image.mp hy
      have := hΘ_sep θ₁ h1 θ₂ h2 (fun h => hne (by rw [h]))
      rwa [show -θ₁ - -θ₂ = -(θ₁ - θ₂) by ring, distToInt_symm]
    have hmain := dual_large_sieve (N := N) hδ_pos Θ' hsep' a'
    have hlhs : ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2 =
        ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ θ ∈ Θ', a' θ * eC (θ * (s : ℝ))‖ ^ 2 := by
      apply Finset.sum_congr rfl; intro s _
      rw [hrewrite s]
      congr 2
      rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
      apply Finset.sum_congr rfl; intro θ _; simp [a']
    have hrhs : ∑ θ ∈ Θ', ‖a' θ‖ ^ 2 = ∑ θ ∈ Θ, ‖coeff θ‖ ^ 2 := by
      rw [Finset.sum_image (fun x _ y _ h => neg_inj.mp h)]
      apply Finset.sum_congr rfl; intro θ _; simp [a']
    rw [hlhs, ← hrhs]
    exact hmain
  have hfiber_card : ∀ θ ∈ Θ, (Ωdist.filter (fun f => freq f = θ)).card ≤ m.factorial := by
    intro θ hθ
    obtain ⟨f0, hf0, rfl⟩ := Finset.mem_image.mp hθ
    have hsub : Ωdist.filter (fun f => freq f = freq f0) ⊆
        (Finset.univ : Finset (Equiv.Perm (Fin m))).image (fun σ : Equiv.Perm (Fin m) => fun i => f0 (σ i)) := by
      intro f hf
      obtain ⟨hfd, hfeq⟩ := Finset.mem_filter.mp hf
      have hm1 : ∀ i, f i ∈ Ω := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hfd).1
      have hm0 : ∀ i, f0 i ∈ Ω := Fintype.mem_piFinset.mp (Finset.mem_filter.mp hf0).1
      obtain ⟨σ, hσp, hσr⟩ := prime_frac_unique
        (fun i => (hΩ_pr _ (hm1 i)).1) (fun i => (hΩ_pr _ (hm0 i)).1)
        (Finset.mem_filter.mp hfd).2 (Finset.mem_filter.mp hf0).2
        (fun i => (hΩ_pr _ (hm1 i)).2.1) (fun i => (hΩ_pr _ (hm1 i)).2.2.1)
        (fun i => (hΩ_pr _ (hm0 i)).2.1) (fun i => (hΩ_pr _ (hm0 i)).2.2.1) hfeq
      exact Finset.mem_image.mpr ⟨σ, Finset.mem_univ σ, funext (fun i =>
        Prod.ext (hσp i) (hσr i))⟩
    calc (Ωdist.filter (fun f => freq f = freq f0)).card
        ≤ ((Finset.univ : Finset (Equiv.Perm (Fin m))).image (fun σ : Equiv.Perm (Fin m) => fun i => f0 (σ i))).card :=
          Finset.card_le_card hsub
      _ ≤ (Finset.univ : Finset (Equiv.Perm (Fin m))).card := Finset.card_image_le
      _ = m.factorial := by rw [Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
  have hsum_coeff_sq : ∑ θ ∈ Θ, ‖coeff θ‖ ^ 2 ≤
      (m.factorial : ℝ) * (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m := by
    have hper_θ : ∀ θ ∈ Θ, ‖coeff θ‖ ^ 2 ≤
        (m.factorial : ℝ) * ∑ f ∈ Ωdist.filter (fun f => freq f = θ),
          ∏ i : Fin m, ‖w (f i)‖ ^ 2 := by
      intro θ hθ
      let F := Ωdist.filter (fun f => freq f = θ)
      have h1 : ‖coeff θ‖ ≤ ∑ f ∈ F, ∏ i : Fin m, ‖w (f i)‖ := by
        calc ‖coeff θ‖ ≤ ∑ f ∈ F, ‖∏ i : Fin m, w (f i)‖ := norm_sum_le _ _
          _ = ∑ f ∈ F, ∏ i : Fin m, ‖w (f i)‖ :=
              Finset.sum_congr rfl (fun f _ => norm_prod _ _)
      have h2 := pow_sum_le_card_mul_sum_pow F (fun f => ∏ i : Fin m, ‖w (f i)‖)
        (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _)) 2 (by norm_num)
      rw [show (2 : ℕ) - 1 = 1 from rfl, pow_one] at h2
      have h3 : (F.card : ℝ) ≤ (m.factorial : ℝ) := by exact_mod_cast hfiber_card θ hθ
      calc ‖coeff θ‖ ^ 2 ≤ (∑ f ∈ F, ∏ i : Fin m, ‖w (f i)‖) ^ 2 :=
            pow_le_pow_left₀ (norm_nonneg _) h1 2
        _ ≤ (F.card : ℝ) * ∑ f ∈ F, (∏ i : Fin m, ‖w (f i)‖) ^ 2 := h2
        _ ≤ (m.factorial : ℝ) * ∑ f ∈ F, (∏ i : Fin m, ‖w (f i)‖) ^ 2 :=
            mul_le_mul_of_nonneg_right h3 (Finset.sum_nonneg (fun _ _ => sq_nonneg _))
        _ = (m.factorial : ℝ) * ∑ f ∈ F, ∏ i : Fin m, ‖w (f i)‖ ^ 2 := by
            congr 1; apply Finset.sum_congr rfl; intro f _; rw [Finset.prod_pow]
    calc ∑ θ ∈ Θ, ‖coeff θ‖ ^ 2
        ≤ ∑ θ ∈ Θ, (m.factorial : ℝ) *
            ∑ f ∈ Ωdist.filter (fun f => freq f = θ), ∏ i : Fin m, ‖w (f i)‖ ^ 2 :=
          Finset.sum_le_sum hper_θ
      _ = (m.factorial : ℝ) * ∑ f ∈ Ωdist, ∏ i : Fin m, ‖w (f i)‖ ^ 2 := by
          rw [← Finset.mul_sum, Finset.sum_fiberwise_of_maps_to (fun f hf => Finset.mem_image_of_mem freq hf)]
      _ ≤ (m.factorial : ℝ) * ∑ f ∈ Ωm, ∏ i : Fin m, ‖w (f i)‖ ^ 2 := by
          apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
          exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => sq_nonneg _))
      _ = (m.factorial : ℝ) * (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m := by
          rw [sum_pow_eq_piFinset Ω (fun x => ‖w x‖ ^ 2) m]
  have h2δ : 2 / δ = 2 * B ^ (2 * m) := by dsimp only [δ]; field_simp
  rw [h2δ] at hLS
  calc ∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2
      ≤ (2 * (N : ℝ) + 2 * B ^ (2 * m) + 1) * ∑ θ ∈ Θ, ‖coeff θ‖ ^ 2 := hLS
    _ ≤ (2 * (N : ℝ) + 2 * B ^ (2 * m) + 1) * ((m.factorial : ℝ) * (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m) :=
        mul_le_mul_of_nonneg_left hsum_coeff_sq (by positivity)
    _ = _ := by ring

/-- Helper 3: Uniform `L^∞` bound on the repeated-prime `m`-tuples over `ℕ × ℕ`. -/
private lemma band_rep_bound {m : ℕ} (hm : 2 ≤ m) {I : Finset ℕ} {X2 : ℕ}
    (hI_le : ∀ p ∈ I, p ≤ X2) (w : ℕ × ℕ → ℂ) {S2 S1 : ℝ}
    (hS2 : ∑ p ∈ I, (∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖) ^ 2 ≤ S2)
    (hS1 : ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖ ≤ S1)
    (hS1_nn : 0 ≤ S1) (hS2_nn : 0 ≤ S2) (s : ℕ) :
    let Ω : Finset (ℕ × ℕ) := (I ×ˢ Finset.Ico 1 (X2 + 1)).filter (fun pr => pr.2 < pr.1)
    let Ωm := Fintype.piFinset (fun _ : Fin m => Ω)
    let Ωrep := Ωm.filter (fun f => ¬ Function.Injective (fun i => (f i).1))
    let term : (Fin m → ℕ × ℕ) → ℕ → ℂ := fun f s =>
      (∏ i : Fin m, w (f i)) * eC (-(∑ i : Fin m, ((f i).2 : ℝ) / ((f i).1 : ℝ)) * (s : ℝ))
    ‖∑ f ∈ Ωrep, term f s‖ ≤ (m : ℝ) ^ 2 * S2 * S1 ^ (m - 2) := by
  intro Ω Ωm Ωrep term
  have hΩ_sum : ∀ g : ℕ × ℕ → ℝ, ∑ x ∈ Ω, g x = ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, g (p, r) := by
    intro g
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Ω) (t := I) (g := Prod.fst)
      (fun pr hpr => (Finset.mem_product.mp (Finset.mem_filter.mp hpr).1).1) g
    rw [← hfib]
    apply Finset.sum_congr rfl; intro p hp
    have hfil : Ω.filter (fun pr => pr.1 = p) = (Finset.Ico 1 p).image (fun r => (p, r)) := by
      ext ⟨p', r⟩
      simp only [Ω, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico, Finset.mem_image,
        Prod.mk.injEq]
      constructor
      · rintro ⟨⟨⟨_, ⟨h1, _⟩⟩, hlt⟩, rfl⟩; exact ⟨r, ⟨h1, hlt⟩, rfl, rfl⟩
      · rintro ⟨r', ⟨h1, hlt⟩, rfl, rfl⟩
        have hpX2 := hI_le p hp
        exact ⟨⟨⟨hp, ⟨h1, by omega⟩⟩, hlt⟩, rfl⟩
    rw [hfil, Finset.sum_image (fun a _ b _ h => (Prod.mk.inj h).2)]
  have htri : ‖∑ f ∈ Ωrep, term f s‖ ≤ ∑ f ∈ Ωrep, ∏ i : Fin m, ‖w (f i)‖ := by
    calc ‖∑ f ∈ Ωrep, term f s‖ ≤ ∑ f ∈ Ωrep, ‖term f s‖ := norm_sum_le _ _
      _ = ∑ f ∈ Ωrep, ∏ i : Fin m, ‖w (f i)‖ := by
          apply Finset.sum_congr rfl; intro f _
          simp only [term, norm_mul, norm_eC, mul_one, norm_prod]
  let pairs : Finset (Fin m × Fin m) := (Finset.univ ×ˢ Finset.univ).filter (fun ij => ij.1 ≠ ij.2)
  have hsub_u : Ωrep ⊆ pairs.biUnion (fun ij => Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1)) := by
    intro f hf
    have hnot := (Finset.mem_filter.mp hf).2
    unfold Function.Injective at hnot
    push Not at hnot
    obtain ⟨i, j, heq, hne⟩ := hnot
    exact Finset.mem_biUnion.mpr ⟨(i, j),
      Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hne⟩,
      Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hf).1, heq⟩⟩
  have hpair_bound : ∀ ij ∈ pairs,
      ∑ f ∈ Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1), ∏ k : Fin m, ‖w (f k)‖ ≤ S2 * S1 ^ (m - 2) := by
    intro ij hij
    have hij_ne : ij.1 ≠ ij.2 := (Finset.mem_filter.mp hij).2
    let rest : Finset (Fin m) := (Finset.univ.erase ij.1).erase ij.2
    have hrest_card : rest.card = m - 2 := by
      have h2 : ij.2 ∈ Finset.univ.erase ij.1 := Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ _⟩
      rw [Finset.card_erase_of_mem h2, Finset.card_erase_of_mem (Finset.mem_univ _),
        Finset.card_univ, Fintype.card_fin]
      omega
    let Fpair : Finset ((ℕ × ℕ) × (ℕ × ℕ)) := (Ω ×ˢ Ω).filter (fun xy => xy.1.1 = xy.2.1)
    let Frest : Finset ((k : rest) → ℕ × ℕ) := Fintype.piFinset (fun _ => Ω)
    let pack : ((ℕ × ℕ) × (ℕ × ℕ)) × ((k : rest) → ℕ × ℕ) → (Fin m → ℕ × ℕ) :=
      fun ⟨⟨x, y⟩, g⟩ k =>
        if h1 : k = ij.1 then x
        else if h2 : k = ij.2 then y
        else g ⟨k, Finset.mem_erase.mpr ⟨h2, Finset.mem_erase.mpr ⟨h1, Finset.mem_univ k⟩⟩⟩
    have himg_eq : (Fpair ×ˢ Frest).image pack = Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1) := by
      ext f
      simp only [Fpair, Finset.mem_image, Finset.mem_product, Finset.mem_filter]
      constructor
      · rintro ⟨⟨⟨x, y⟩, g⟩, ⟨⟨⟨hx, hy⟩, hpeq⟩, hg⟩, rfl⟩
        refine ⟨Fintype.mem_piFinset.mpr (fun k => ?_), ?_⟩
        · simp only [pack]; split_ifs
          · exact hx
          · exact hy
          · exact Fintype.mem_piFinset.mp hg _
        · simp only [pack, ↓reduceDIte, hij_ne.symm]; exact hpeq
      · rintro ⟨hfm, hpeq⟩
        have hfm' := Fintype.mem_piFinset.mp hfm
        refine ⟨⟨⟨f ij.1, f ij.2⟩, fun k => f k.1⟩,
          ⟨⟨⟨hfm' _, hfm' _⟩, hpeq⟩, Fintype.mem_piFinset.mpr (fun k => hfm' k.1)⟩, ?_⟩
        ext k
        · simp only [pack]; split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · rfl
        · simp only [pack]; split_ifs with h1 h2
          · subst h1; rfl
          · subst h2; rfl
          · rfl
    have hpack_inj : Set.InjOn pack ((Fpair ×ˢ Frest : Finset _) : Set _) := by
      rintro ⟨⟨x1, y1⟩, g1⟩ _ ⟨⟨x2, y2⟩, g2⟩ _ heq
      have hx : x1 = x2 := by simpa [pack] using congrFun heq ij.1
      have hy : y1 = y2 := by simpa [pack, hij_ne.symm] using congrFun heq ij.2
      have hg : g1 = g2 := by
        ext ⟨k, hk⟩
        · have hk2 : k ≠ ij.2 := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ ij.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have := congrArg Prod.fst (congrFun heq k)
          simpa [pack, hk1, hk2] using this
        · have hk2 : k ≠ ij.2 := (Finset.mem_erase.mp hk).1
          have hk1 : k ≠ ij.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
          have := congrArg Prod.snd (congrFun heq k)
          simpa [pack, hk1, hk2] using this
      rw [hx, hy, hg]
    rw [← himg_eq, Finset.sum_image hpack_inj, Finset.sum_product]
    have hfactor : ∑ xy ∈ Fpair, ∑ g ∈ Frest, ∏ k : Fin m, ‖w (pack (xy, g) k)‖ =
        (∑ xy ∈ Fpair, ‖w xy.1‖ * ‖w xy.2‖) * (∑ g ∈ Frest, ∏ k : rest, ‖w (g k)‖) := by
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl; intro ⟨x, y⟩ _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl; intro g _
      rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ ij.1),
          ← Finset.mul_prod_erase _ _ (Finset.mem_erase.mpr ⟨hij_ne.symm, Finset.mem_univ ij.2⟩)]
      have h1 : pack ((x, y), g) ij.1 = x := by simp [pack]
      have h2 : pack ((x, y), g) ij.2 = y := by simp [pack, hij_ne.symm]
      rw [h1, h2, ← mul_assoc]
      congr 1
      rw [← Finset.prod_coe_sort rest (fun k => ‖w (pack ((x, y), g) k)‖)]
      apply Finset.prod_congr rfl; intro ⟨k, hk⟩ _
      have hk2 : k ≠ ij.2 := (Finset.mem_erase.mp hk).1
      have hk1 : k ≠ ij.1 := (Finset.mem_erase.mp (Finset.mem_erase.mp hk).2).1
      simp [pack, hk1, hk2]
    rw [hfactor]
    have hFpair_eq : ∑ xy ∈ Fpair, ‖w xy.1‖ * ‖w xy.2‖ =
        ∑ p ∈ I, (∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖) ^ 2 := by
      rw [← Finset.sum_fiberwise_of_maps_to (s := Fpair) (t := I) (g := fun xy => xy.1.1)
        (fun xy hxy => (Finset.mem_product.mp (Finset.mem_filter.mp (Finset.mem_product.mp
          (Finset.mem_filter.mp hxy).1).1).1).1)]
      apply Finset.sum_congr rfl; intro p hp
      have hbij : Fpair.filter (fun xy => xy.1.1 = p) =
          (Finset.Ico 1 p ×ˢ Finset.Ico 1 p).image (fun rs : ℕ × ℕ => ((p, rs.1), (p, rs.2))) := by
        ext ⟨⟨p1, r1⟩, ⟨p2, r2⟩⟩
        simp only [Fpair, Ω, Finset.mem_filter, Finset.mem_product, Finset.mem_Ico,
          Finset.mem_image, Prod.mk.injEq]
        constructor
        · rintro ⟨⟨⟨⟨⟨_, ⟨h1, _⟩⟩, hlt1⟩, ⟨⟨_, ⟨h2, _⟩⟩, hlt2⟩⟩, hpeq⟩, rfl⟩
          subst hpeq
          exact ⟨(r1, r2), ⟨⟨h1, hlt1⟩, ⟨h2, hlt2⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
        · rintro ⟨⟨r1', r2'⟩, ⟨⟨h1, hlt1⟩, ⟨h2, hlt2⟩⟩, ⟨rfl, rfl⟩, ⟨rfl, rfl⟩⟩
          have hpX2 := hI_le p hp
          exact ⟨⟨⟨⟨⟨hp, ⟨h1, by omega⟩⟩, hlt1⟩, ⟨⟨hp, ⟨h2, by omega⟩⟩, hlt2⟩⟩, rfl⟩, rfl⟩
      rw [hbij, Finset.sum_image (by
        rintro ⟨a1, b1⟩ _ ⟨a2, b2⟩ _ h
        exact Prod.ext (Prod.mk.inj (Prod.mk.inj h).1).2 (Prod.mk.inj (Prod.mk.inj h).2).2)]
      rw [Finset.sum_product, sq, Finset.sum_mul]
      apply Finset.sum_congr rfl; intro r1 _
      rw [Finset.mul_sum]
    have hFrest_eq : ∑ g ∈ Frest, ∏ k : rest, ‖w (g k)‖ = (∑ x ∈ Ω, ‖w x‖) ^ (m - 2) := by
      have heq : (∑ x ∈ Ω, ‖w x‖) ^ (Fintype.card rest) = ∑ g ∈ Frest, ∏ k : rest, ‖w (g k)‖ := by
        have h1 : (∑ x ∈ Ω, ‖w x‖) ^ (Fintype.card rest) = ∏ _k : rest, ∑ x ∈ Ω, ‖w x‖ := by simp
        rw [h1, Finset.prod_univ_sum]
      rw [← heq, Fintype.card_coe, hrest_card]
    rw [hFpair_eq, hFrest_eq, hΩ_sum (fun x => ‖w x‖)]
    exact mul_le_mul hS2
      (pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) hS1 (m - 2))
      (pow_nonneg (Finset.sum_nonneg (fun _ _ => Finset.sum_nonneg (fun _ _ => norm_nonneg _))) _) hS2_nn
  calc ‖∑ f ∈ Ωrep, term f s‖ ≤ ∑ f ∈ Ωrep, ∏ i : Fin m, ‖w (f i)‖ := htri
    _ ≤ ∑ f ∈ pairs.biUnion (fun ij => Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1)),
          ∏ i : Fin m, ‖w (f i)‖ :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub_u (fun _ _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
    _ ≤ ∑ ij ∈ pairs, ∑ f ∈ Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1),
          ∏ i : Fin m, ‖w (f i)‖ := by
        have hbiu : ∀ (s : Finset (Fin m × Fin m)),
            ∑ f ∈ s.biUnion (fun ij => Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1)),
              ∏ i : Fin m, ‖w (f i)‖ ≤
            ∑ ij ∈ s, ∑ f ∈ Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1),
              ∏ i : Fin m, ‖w (f i)‖ := by
          intro s
          induction s using Finset.induction_on with
          | empty => simp
          | insert ij s hij ih =>
            rw [Finset.biUnion_insert, Finset.sum_insert hij]
            have hu := Finset.sum_union_inter
              (s₁ := Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1))
              (s₂ := s.biUnion (fun ij => Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1)))
              (f := fun f => ∏ i : Fin m, ‖w (f i)‖)
            have hint_nn : 0 ≤ ∑ f ∈ Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1) ∩
                s.biUnion (fun ij => Ωm.filter (fun f => (f ij.1).1 = (f ij.2).1)),
                ∏ i : Fin m, ‖w (f i)‖ :=
              Finset.sum_nonneg (fun _ _ => Finset.prod_nonneg (fun _ _ => norm_nonneg _))
            linarith
        exact hbiu pairs
    _ ≤ ∑ _ij ∈ pairs, (S2 * S1 ^ (m - 2)) := Finset.sum_le_sum hpair_bound
    _ = (pairs.card : ℝ) * (S2 * S1 ^ (m - 2)) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (m : ℝ) ^ 2 * (S2 * S1 ^ (m - 2)) := by
        apply mul_le_mul_of_nonneg_right _ (mul_nonneg hS2_nn (pow_nonneg hS1_nn _))
        have hp_le : pairs.card ≤ m * m := by
          calc pairs.card ≤ ((Finset.univ : Finset (Fin m)) ×ˢ (Finset.univ : Finset (Fin m))).card :=
                Finset.card_le_card (Finset.filter_subset _ _)
            _ = m * m := by simp
        rw [sq]; exact_mod_cast hp_le
    _ = (m : ℝ) ^ 2 * S2 * S1 ^ (m - 2) := by ring

/-- Helper 4: Core band inequality with opaque `I`, `D`, `X1`, `X2` (avoids `let`-unfolding). -/
private lemma good_scale_core {a d u1 u2 ε : ℝ} {m N X1 X2 : ℕ}
    (hm : 2 ≤ m) (_hu1 : 0 < u1) (hu2a : u2 ≤ a)
    (_hlo : 1 - d < (m : ℝ) * u1) (_hhi : (m : ℝ) * (2 * u2 - u1) < d) (hε : 0 < ε)
    (hN2 : 2 ≤ N) (hlog_ge : 4 ≤ Real.log (N : ℝ))
    (hX1_pos : 1 ≤ X1) (hX12 : X1 ≤ X2)
    (hX1_ge_half : (N : ℝ) ^ u1 / 2 ≤ (X1 : ℝ)) (hX2_le : (X2 : ℝ) ≤ (N : ℝ) ^ u2)
    (hNγ_lt : (N : ℝ) ^ (-(min (min ((m : ℝ) * u1 - (1 - d)) (d - (m : ℝ) * (2 * u2 - u1))) (2 * u1))) <
      ε ^ (2 * m) / ((2 * (m.factorial : ℝ) * 6 * (2 : ℝ) ^ m + 2 * ((m : ℝ) ^ 2 * 2) ^ 2) *
        (max 1 (a + 1)) ^ (2 * m)))
    (I D : Finset ℕ) (hD : D ⊆ Finset.Icc 1 (2 * N)) (hDcard : (N : ℝ) ^ d ≤ (D.card : ℝ))
    (hIprime : ∀ p ∈ I, p.Prime) (hIbounds : ∀ p ∈ I, X1 < p ∧ p ≤ X2)
    (S T : ∀ p : ℕ, Finset (ZMod p)) (hST : ∀ p ∈ I, (S p).card + (T p).card ≤ p) :
    (∑ p ∈ I, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
      ((1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) + ε * Real.log N) * (D.card : ℝ) := by
  set γ1 : ℝ := (m : ℝ) * u1 - (1 - d)
  set γ2 : ℝ := d - (m : ℝ) * (2 * u2 - u1)
  set γ : ℝ := min (min γ1 γ2) (2 * u1)
  let C_dist : ℝ := 2 * (m.factorial : ℝ) * 6 * (2 : ℝ) ^ m
  let C_rep : ℝ := 2 * ((m : ℝ) ^ 2 * 2) ^ 2
  set B_log : ℝ := max 1 (a + 1)
  let Kbig : ℝ := (C_dist + C_rep) * B_log ^ (2 * m)
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := by linarith
  have hB_ge1 : 1 ≤ B_log := le_max_left 1 (a + 1)
  have hKpos : 0 < Kbig := by
    have h1 : 0 < C_dist := by positivity
    have h2 : 0 ≤ C_rep := by positivity
    have h3 : (0 : ℝ) < B_log ^ (2 * m) := pow_pos (by linarith) _
    exact mul_pos (by linarith) h3
  have hI_sub_sdiff : I ⊆ Nat.primesLE X2 \ Nat.primesLE X1 := by
    intro p hp
    obtain ⟨h1, h2⟩ := hIbounds p hp
    exact Finset.mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨h2, hIprime p hp⟩,
      fun h => by have := (Nat.mem_primesLE.mp h).1; omega⟩
  obtain ⟨w, hw1, hw2, hFsplit⟩ :=
    band_fourier_split (D := D) hIprime (fun p hp => (hIbounds p hp).2) S T hST
  let Ω : Finset (ℕ × ℕ) := (I ×ˢ Finset.Ico 1 (X2 + 1)).filter (fun pr => pr.2 < pr.1)
  let Ψ : ℕ → ℂ := fun s => ∑ x ∈ Ω, w x * eC (-((x.2 : ℝ) * (s : ℝ) / (x.1 : ℝ)))
  let Z : ℝ := ∑ s ∈ D, ‖Ψ s‖
  suffices hZ : Z ≤ ε * Real.log (N : ℝ) * (D.card : ℝ) by linarith [hFsplit]
  have hZ_nn : 0 ≤ Z := Finset.sum_nonneg (fun _ _ => norm_nonneg _)
  let Ωm := Fintype.piFinset (fun _ : Fin m => Ω)
  let Ωdist := Ωm.filter (fun f => Function.Injective (fun i => (f i).1))
  let Ωrep := Ωm.filter (fun f => ¬ Function.Injective (fun i => (f i).1))
  let term : (Fin m → ℕ × ℕ) → ℕ → ℂ := fun f s =>
    (∏ i : Fin m, w (f i)) * eC (-(∑ i : Fin m, ((f i).2 : ℝ) / ((f i).1 : ℝ)) * (s : ℝ))
  have hΨ_pow : ∀ s : ℕ, Ψ s ^ m = (∑ f ∈ Ωdist, term f s) + (∑ f ∈ Ωrep, term f s) := by
    intro s
    rw [Finset.sum_filter_add_sum_filter_not]
    have hexp : Ψ s ^ m = ∑ f ∈ Ωm, ∏ i : Fin m,
        (w (f i) * eC (-(((f i).2 : ℝ) * (s : ℝ) / ((f i).1 : ℝ)))) :=
      sum_pow_eq_piFinset Ω (fun x => w x * eC (-((x.2 : ℝ) * (s : ℝ) / (x.1 : ℝ)))) m
    rw [hexp]
    apply Finset.sum_congr rfl; intro f _
    rw [Finset.prod_mul_distrib]
    congr 1
    have hprod_eC : ∀ (t : Finset (Fin m)) (g : Fin m → ℝ), ∏ i ∈ t, eC (g i) = eC (∑ i ∈ t, g i) := by
      intro t g
      induction t using Finset.cons_induction with
      | empty => simp [eC_zero]
      | cons a t ha ih => rw [Finset.prod_cons, Finset.sum_cons, ih, eC_add]
    rw [hprod_eC]
    congr 1
    rw [neg_mul, Finset.sum_mul, ← Finset.sum_neg_distrib]
    apply Finset.sum_congr rfl; intro i _; ring
  have hZ_pow : Z ^ (2 * m) ≤ (D.card : ℝ) ^ (2 * m - 1) *
      (2 * (∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2) +
       2 * (∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2)) := by
    have h1 := pow_sum_le_card_mul_sum_pow D (fun s => ‖Ψ s‖) (fun _ _ => norm_nonneg _) (2 * m) (by omega)
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (pow_nonneg (Nat.cast_nonneg _) _))
    have hpt : ∀ s ∈ D, ‖Ψ s‖ ^ (2 * m) ≤
        2 * ‖∑ f ∈ Ωdist, term f s‖ ^ 2 + 2 * ‖∑ f ∈ Ωrep, term f s‖ ^ 2 := by
      intro s _
      rw [show ‖Ψ s‖ ^ (2 * m) = ‖Ψ s ^ m‖ ^ 2 by rw [norm_pow, ← pow_mul, mul_comm m 2], hΨ_pow s]
      have htri := norm_add_le (∑ f ∈ Ωdist, term f s) (∑ f ∈ Ωrep, term f s)
      nlinarith [sq_nonneg (‖∑ f ∈ Ωdist, term f s‖ - ‖∑ f ∈ Ωrep, term f s‖),
        norm_nonneg ((∑ f ∈ Ωdist, term f s) + (∑ f ∈ Ωrep, term f s))]
    calc ∑ s ∈ D, ‖Ψ s‖ ^ (2 * m)
        ≤ ∑ s ∈ D, (2 * ‖∑ f ∈ Ωdist, term f s‖ ^ 2 + 2 * ‖∑ f ∈ Ωrep, term f s‖ ^ 2) :=
          Finset.sum_le_sum hpt
      _ = 2 * (∑ s ∈ D, ‖∑ f ∈ Ωdist, term f s‖ ^ 2) + 2 * (∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2) := by
          rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
      _ ≤ 2 * (∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2) +
          2 * (∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2) :=
          add_le_add (mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg hD (fun _ _ _ => sq_nonneg _)) (by norm_num)) le_rfl
  have hlogX2_nn : 0 ≤ Real.log (X2 : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ X2 by omega))
  have hlogX2_le : Real.log (X2 : ℝ) ≤ u2 * Real.log (N : ℝ) := by
    have hX2p : (0 : ℝ) < X2 := by exact_mod_cast (show 0 < X2 by omega)
    calc Real.log (X2 : ℝ) ≤ Real.log ((N : ℝ) ^ u2) := Real.log_le_log hX2p hX2_le
      _ = u2 * Real.log (N : ℝ) := Real.log_rpow hNp u2
  have hlogX2_le_B : Real.log (X2 : ℝ) ≤ B_log * Real.log (N : ℝ) := by
    have h1 : u2 ≤ B_log := by
      have : a + 1 ≤ B_log := le_max_right 1 (a + 1); linarith
    exact hlogX2_le.trans (mul_le_mul_of_nonneg_right h1 hlogN_pos.le)
  have hlogX2_p4 : Real.log (X2 : ℝ) + 4 ≤ B_log * Real.log (N : ℝ) := by
    have : a + 1 ≤ B_log := le_max_right 1 (a + 1)
    nlinarith [hlogX2_le, hlog_ge, hlogN_pos]
  have h1_div_X1 : 1 / (X1 : ℝ) ≤ 2 / (N : ℝ) ^ u1 := by
    have hX1p : (0 : ℝ) < X1 := by exact_mod_cast (show 0 < X1 by omega)
    rw [div_le_div_iff₀ hX1p (Real.rpow_pos_of_pos hNp u1)]
    linarith [hX1_ge_half]
  have hS2_bound : ∑ p ∈ I, (Real.log p / p) ^ 2 ≤ 2 * (B_log * Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ u1 := by
    calc ∑ p ∈ I, (Real.log p / p) ^ 2
        ≤ ∑ p ∈ Nat.primesLE X2 \ Nat.primesLE X1, (Real.log p / p) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hI_sub_sdiff (fun _ _ _ => sq_nonneg _)
      _ ≤ (Real.log (X2 : ℝ)) ^ 2 / (X1 : ℝ) := sum_log_div_sq_interval_le hX1_pos hX12
      _ = (Real.log (X2 : ℝ)) ^ 2 * (1 / (X1 : ℝ)) := by ring
      _ ≤ (B_log * Real.log (N : ℝ)) ^ 2 * (2 / (N : ℝ) ^ u1) :=
          mul_le_mul (pow_le_pow_left₀ hlogX2_nn hlogX2_le_B 2) h1_div_X1 (by positivity) (by positivity)
      _ = 2 * (B_log * Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ u1 := by ring
  have hS1_bound : ∑ p ∈ I, Real.log p / p ≤ B_log * Real.log (N : ℝ) := by
    calc ∑ p ∈ I, Real.log p / p
        ≤ ∑ p ∈ Nat.primesLE X2, Real.log p / p :=
          Finset.sum_le_sum_of_subset_of_nonneg (hI_sub_sdiff.trans Finset.sdiff_subset)
            (fun p hp _ => div_nonneg (OMA.R_Green58_green_58_R3.logp_pos (Nat.mem_primesLE.mp hp).2) (Nat.cast_nonneg _))
      _ ≤ Real.log (X2 : ℝ) + 4 := sum_log_div_le_nat X2 (hX1_pos.trans hX12)
      _ ≤ B_log * Real.log (N : ℝ) := hlogX2_p4
  have hNu2_ge1 : 1 ≤ (N : ℝ) ^ u2 := by
    have hu2_nn : 0 ≤ u2 := by
      have hX2p : (1 : ℝ) ≤ X2 := by exact_mod_cast (show 1 ≤ X2 by omega)
      by_contra hneg
      push Not at hneg
      have hlt : (N : ℝ) ^ u2 < 1 := Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast (show 1 < N by omega)) hneg
      linarith
    exact Real.one_le_rpow hN1 hu2_nn
  have hΩ_pr : ∀ x ∈ Ω, x.1.Prime ∧ 1 ≤ x.2 ∧ x.2 < x.1 ∧ (x.1 : ℝ) ≤ (N : ℝ) ^ u2 := by
    intro ⟨p, r⟩ hx
    obtain ⟨hpr, hlt⟩ := Finset.mem_filter.mp hx
    obtain ⟨hp, hr⟩ := Finset.mem_product.mp hpr
    have hp_le_X2 : (p : ℝ) ≤ (X2 : ℝ) := by exact_mod_cast (hIbounds p hp).2
    exact ⟨hIprime p hp, (Finset.mem_Ico.mp hr).1, hlt, hp_le_X2.trans hX2_le⟩
  have hdist_raw := band_dist_sieve (N := N) (m := m) (B := (N : ℝ) ^ u2) hNu2_ge1 Ω hΩ_pr w
  have hwsq_le : ∑ x ∈ Ω, ‖w x‖ ^ 2 ≤ 2 * (B_log * Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ u1 := by
    rw [sum_bandPairs (fun p hp => (hIbounds p hp).2) (fun x => ‖w x‖ ^ 2)]
    exact (Finset.sum_le_sum hw2).trans hS2_bound
  have hdist_final : 2 * (∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2) ≤
      C_dist * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
    have hBpow : ((N : ℝ) ^ u2) ^ (2 * m) = (N : ℝ) ^ (2 * (m : ℝ) * u2) := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ u2), ← Real.rpow_mul hNp.le]; congr 1; push_cast; ring
    have hcoeff3 : 2 * (N : ℝ) + 2 * ((N : ℝ) ^ u2) ^ (2 * m) + 1 ≤
        3 * ((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) := by
      rw [hBpow]
      have hp0 : (0 : ℝ) ≤ (N : ℝ) ^ (2 * (m : ℝ) * u2) := by positivity
      linarith [hN1, hp0]
    have hwsq_m : (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m ≤
        (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-((m : ℝ) * u1)) := by
      calc (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m
          ≤ (2 * (B_log * Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ u1) ^ m :=
            pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) hwsq_le m
        _ = (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (((N : ℝ) ^ u1) ^ m)⁻¹ := by
            rw [div_pow, mul_pow, ← pow_mul, div_eq_mul_inv]
        _ = (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-((m : ℝ) * u1)) := by
            congr 1
            rw [← Real.rpow_natCast ((N : ℝ) ^ u1), ← Real.rpow_mul hNp.le, ← Real.rpow_neg hNp.le]
            congr 1; ring
    have hNcomb : ((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) * (N : ℝ) ^ (-((m : ℝ) * u1)) ≤
        2 * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
      have h1 : (N : ℝ) * (N : ℝ) ^ (-((m : ℝ) * u1)) ≤ (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
        calc (N : ℝ) * (N : ℝ) ^ (-((m : ℝ) * u1))
            = (N : ℝ) ^ (1 : ℝ) * (N : ℝ) ^ (-((m : ℝ) * u1)) := by rw [Real.rpow_one]
          _ = (N : ℝ) ^ (1 - (m : ℝ) * u1) := by rw [← Real.rpow_add hNp, sub_eq_add_neg]
          _ ≤ (N : ℝ) ^ (d - γ) := by
              apply Real.rpow_le_rpow_of_exponent_le hN1
              have hγ_le : γ ≤ γ1 := (min_le_left _ _).trans (min_le_left _ _)
              dsimp only [γ1] at hγ_le; linarith
          _ = (N : ℝ) ^ (-γ) * (N : ℝ) ^ d := by rw [← Real.rpow_add hNp]; congr 1; ring
          _ ≤ (N : ℝ) ^ (-γ) * (D.card : ℝ) := mul_le_mul_of_nonneg_left hDcard (by positivity)
      have h2 : (N : ℝ) ^ (2 * (m : ℝ) * u2) * (N : ℝ) ^ (-((m : ℝ) * u1)) ≤
          (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
        calc (N : ℝ) ^ (2 * (m : ℝ) * u2) * (N : ℝ) ^ (-((m : ℝ) * u1))
            = (N : ℝ) ^ ((m : ℝ) * (2 * u2 - u1)) := by rw [← Real.rpow_add hNp]; congr 1; ring
          _ ≤ (N : ℝ) ^ (d - γ) := by
              apply Real.rpow_le_rpow_of_exponent_le hN1
              have hγ_le : γ ≤ γ2 := (min_le_left _ _).trans (min_le_right _ _)
              dsimp only [γ2] at hγ_le; linarith
          _ = (N : ℝ) ^ (-γ) * (N : ℝ) ^ d := by rw [← Real.rpow_add hNp]; congr 1; ring
          _ ≤ (N : ℝ) ^ (-γ) * (D.card : ℝ) := mul_le_mul_of_nonneg_left hDcard (by positivity)
      linarith [add_mul (N : ℝ) ((N : ℝ) ^ (2 * (m : ℝ) * u2)) ((N : ℝ) ^ (-((m : ℝ) * u1)))]
    have hprod_le : (2 * (N : ℝ) + 2 * ((N : ℝ) ^ u2) ^ (2 * m) + 1) * (m.factorial : ℝ) *
        (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m ≤
        3 * ((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) * (m.factorial : ℝ) *
          ((2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-((m : ℝ) * u1))) := by
      have ha1 : 0 ≤ (m.factorial : ℝ) := Nat.cast_nonneg _
      have ha2 : 0 ≤ (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m := pow_nonneg (Finset.sum_nonneg (fun _ _ => sq_nonneg _)) _
      have ha3 : 0 ≤ 3 * ((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) * (m.factorial : ℝ) := by positivity
      exact mul_le_mul (mul_le_mul_of_nonneg_right hcoeff3 ha1) hwsq_m ha2 ha3
    have hstep2 : 2 * (m.factorial : ℝ) * 3 * (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) *
        (((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) * (N : ℝ) ^ (-((m : ℝ) * u1))) ≤
        2 * (m.factorial : ℝ) * 3 * (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) *
          (2 * (N : ℝ) ^ (-γ) * (D.card : ℝ)) :=
      mul_le_mul_of_nonneg_left hNcomb (by positivity)
    calc 2 * (∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2)
        ≤ 2 * ((2 * (N : ℝ) + 2 * ((N : ℝ) ^ u2) ^ (2 * m) + 1) * (m.factorial : ℝ) *
            (∑ x ∈ Ω, ‖w x‖ ^ 2) ^ m) := mul_le_mul_of_nonneg_left hdist_raw (by norm_num)
      _ ≤ 2 * (3 * ((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) * (m.factorial : ℝ) *
            ((2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-((m : ℝ) * u1)))) :=
          mul_le_mul_of_nonneg_left hprod_le (by norm_num)
      _ = 2 * (m.factorial : ℝ) * 3 * (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) *
            (((N : ℝ) + (N : ℝ) ^ (2 * (m : ℝ) * u2)) * (N : ℝ) ^ (-((m : ℝ) * u1))) := by ring
      _ ≤ 2 * (m.factorial : ℝ) * 3 * (2 : ℝ) ^ m * (B_log * Real.log (N : ℝ)) ^ (2 * m) *
            (2 * (N : ℝ) ^ (-γ) * (D.card : ℝ)) := hstep2
      _ = C_dist * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
          dsimp only [C_dist]; ring
  have hS2_w : ∑ p ∈ I, (∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖) ^ 2 ≤
      2 * (B_log * Real.log (N : ℝ)) ^ 2 / (N : ℝ) ^ u1 := by
    calc ∑ p ∈ I, (∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖) ^ 2
        ≤ ∑ p ∈ I, (Real.log p / p) ^ 2 := Finset.sum_le_sum (fun p hp =>
          pow_le_pow_left₀ (Finset.sum_nonneg (fun _ _ => norm_nonneg _)) (hw1 p hp) 2)
      _ ≤ _ := hS2_bound
  have hS1_w : ∑ p ∈ I, ∑ r ∈ Finset.Ico 1 p, ‖w (p, r)‖ ≤ B_log * Real.log (N : ℝ) :=
    (Finset.sum_le_sum hw1).trans hS1_bound
  have hrep_final : 2 * (∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2) ≤
      C_rep * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
    have hpt_sq : ∀ s : ℕ, ‖∑ f ∈ Ωrep, term f s‖ ^ 2 ≤
        ((m : ℝ) ^ 2 * 2) ^ 2 * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) := by
      intro s
      have h1 := band_rep_bound hm (fun p hp => (hIbounds p hp).2) w hS2_w hS1_w (by positivity) (by positivity) s
      have hpow_comb : (B_log * Real.log (N : ℝ)) ^ 2 * (B_log * Real.log (N : ℝ)) ^ (m - 2) =
          (B_log * Real.log (N : ℝ)) ^ m := by rw [← pow_add, show 2 + (m - 2) = m by omega]
      have h1' : ‖∑ f ∈ Ωrep, term f s‖ ≤
          ((m : ℝ) ^ 2 * 2) * (B_log * Real.log (N : ℝ)) ^ m * (N : ℝ) ^ (-u1) := by
        refine h1.trans (le_of_eq ?_)
        rw [div_eq_mul_inv, ← Real.rpow_neg hNp.le]
        linear_combination ((m : ℝ) ^ 2 * 2 * (N : ℝ) ^ (-u1)) * hpow_comb
      have h2 := pow_le_pow_left₀ (norm_nonneg _) h1' 2
      have hNu : ((N : ℝ) ^ (-u1)) ^ 2 ≤ (N : ℝ) ^ (-γ) := by
        rw [← Real.rpow_natCast ((N : ℝ) ^ (-u1)), ← Real.rpow_mul hNp.le]
        apply Real.rpow_le_rpow_of_exponent_le hN1
        have hγ_le : γ ≤ 2 * u1 := min_le_right _ _
        push_cast; linarith
      calc ‖∑ f ∈ Ωrep, term f s‖ ^ 2
          ≤ (((m : ℝ) ^ 2 * 2) * (B_log * Real.log (N : ℝ)) ^ m * (N : ℝ) ^ (-u1)) ^ 2 := h2
        _ = ((m : ℝ) ^ 2 * 2) ^ 2 * (B_log * Real.log (N : ℝ)) ^ (2 * m) * ((N : ℝ) ^ (-u1)) ^ 2 := by
            rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 2]
        _ ≤ _ := mul_le_mul_of_nonneg_left hNu (by positivity)
    calc 2 * ∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2
        ≤ 2 * ∑ _s ∈ D, (((m : ℝ) ^ 2 * 2) ^ 2 * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ)) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun s _ => hpt_sq s)) (by norm_num)
      _ = C_rep * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; dsimp only [C_rep]; ring
  have hKmul : Kbig * (N : ℝ) ^ (-γ) < ε ^ (2 * m) := by
    have := (lt_div_iff₀ hKpos).mp hNγ_lt; linarith
  have hDpow : (D.card : ℝ) ^ (2 * m - 1) * (D.card : ℝ) = (D.card : ℝ) ^ (2 * m) := by
    rw [← pow_succ, Nat.sub_add_cancel (by omega)]
  have hZpow_le : Z ^ (2 * m) ≤ (ε * Real.log (N : ℝ) * (D.card : ℝ)) ^ (2 * m) := by
    have hsum_comb : 2 * (∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2) +
        2 * (∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2) ≤
        Kbig * (Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
      have h1 : 2 * (∑ s ∈ Finset.Icc 1 (2 * N), ‖∑ f ∈ Ωdist, term f s‖ ^ 2) +
          2 * (∑ s ∈ D, ‖∑ f ∈ Ωrep, term f s‖ ^ 2) ≤
          (C_dist + C_rep) * (B_log * Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ) := by
        linarith [hdist_final, hrep_final]
      refine h1.trans (le_of_eq ?_)
      rw [mul_pow]; dsimp only [Kbig]; ring
    have hmul_eps : (Kbig * (N : ℝ) ^ (-γ)) * (Real.log (N : ℝ)) ^ (2 * m) * (D.card : ℝ) ^ (2 * m) ≤
        ε ^ (2 * m) * (Real.log (N : ℝ)) ^ (2 * m) * (D.card : ℝ) ^ (2 * m) :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hKmul.le (pow_nonneg hlogN_pos.le _))
        (pow_nonneg (Nat.cast_nonneg _) _)
    calc Z ^ (2 * m)
        ≤ (D.card : ℝ) ^ (2 * m - 1) *
            (Kbig * (Real.log (N : ℝ)) ^ (2 * m) * (N : ℝ) ^ (-γ) * (D.card : ℝ)) :=
          hZ_pow.trans (mul_le_mul_of_nonneg_left hsum_comb (pow_nonneg (Nat.cast_nonneg _) _))
      _ = (Kbig * (N : ℝ) ^ (-γ)) * (Real.log (N : ℝ)) ^ (2 * m) *
            ((D.card : ℝ) ^ (2 * m - 1) * (D.card : ℝ)) := by ring
      _ = (Kbig * (N : ℝ) ^ (-γ)) * (Real.log (N : ℝ)) ^ (2 * m) * (D.card : ℝ) ^ (2 * m) := by
          rw [hDpow]
      _ ≤ ε ^ (2 * m) * (Real.log (N : ℝ)) ^ (2 * m) * (D.card : ℝ) ^ (2 * m) := hmul_eps
      _ = (ε * Real.log (N : ℝ) * (D.card : ℝ)) ^ (2 * m) := by rw [mul_pow, mul_pow]
  by_contra hgt
  push Not at hgt
  have hstrict : (ε * Real.log (N : ℝ) * (D.card : ℝ)) ^ (2 * m) < Z ^ (2 * m) :=
    pow_lt_pow_left₀ hgt (by positivity) (by omega)
  linarith

/-- Core single good-scale estimate: on primes `I = (N^{u1}, N^{u2}]` with `m ≥ 2`,
`1 - d < m * u1`, and `m * (2 * u2 - u1) < d`, the excess over `1/4` is `≤ ε * log N * |D|`. -/
theorem good_scale_bound {a d u1 u2 ε : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hu1 : 0 < u1) (hu12 : u1 < u2) (hu2a : u2 ≤ a)
    (hlo : 1 - d < (m : ℝ) * u1) (hhi : (m : ℝ) * (2 * u2 - u1) < d) (hε : 0 < ε) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ d ≤ (D.card : ℝ) →
      ∀ S T : ∀ p : ℕ, Finset (ZMod p),
        let P := Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ \ Nat.primesLE 10000
        let I := P.filter (fun p => ⌊(N : ℝ) ^ u1⌋₊ < p ∧ p ≤ ⌊(N : ℝ) ^ u2⌋₊)
        (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
        (∑ p ∈ I, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
          ((1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) + ε * Real.log N) * (D.card : ℝ) := by
  set γ : ℝ := min (min ((m : ℝ) * u1 - (1 - d)) (d - (m : ℝ) * (2 * u2 - u1))) (2 * u1)
  have hγ : 0 < γ := lt_min (lt_min (sub_pos.mpr hlo) (sub_pos.mpr hhi)) (by linarith)
  let Kbig : ℝ := (2 * (m.factorial : ℝ) * 6 * (2 : ℝ) ^ m + 2 * ((m : ℝ) ^ 2 * 2) ^ 2) *
      (max 1 (a + 1)) ^ (2 * m)
  have hKpos : 0 < Kbig := by
    have h1 : 0 < 2 * (m.factorial : ℝ) * 6 * (2 : ℝ) ^ m := by positivity
    have h2 : 0 ≤ 2 * ((m : ℝ) ^ 2 * 2) ^ 2 := by positivity
    have h3 : (0 : ℝ) < (max 1 (a + 1)) ^ (2 * m) := pow_pos (lt_of_lt_of_le zero_lt_one (le_max_left _ _)) _
    exact mul_pos (by linarith) h3
  have hNu1 : Tendsto (fun N : ℕ => (N : ℝ) ^ u1) atTop atTop :=
    (tendsto_rpow_atTop hu1).comp tendsto_natCast_atTop_atTop
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNγ : Tendsto (fun N : ℕ => ((N : ℝ) ^ (-γ))) atTop (nhds 0) :=
    (tendsto_rpow_neg_atTop hγ).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2,
    hNu1.eventually (eventually_ge_atTop 4),
    hlog.eventually (eventually_ge_atTop 4),
    hNγ.eventually (eventually_lt_nhds (show (0 : ℝ) < ε ^ (2 * m) / Kbig by positivity))] with
    N hN2 hNu1_ge hlog_ge hNγ_lt
  intro D hD hDcard S T P I hST
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hX1_pos : 1 ≤ ⌊(N : ℝ) ^ u1⌋₊ := Nat.le_floor (by norm_num; linarith)
  have hX12 : ⌊(N : ℝ) ^ u1⌋₊ ≤ ⌊(N : ℝ) ^ u2⌋₊ :=
    Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 hu12.le)
  have hX1_half : (N : ℝ) ^ u1 / 2 ≤ (⌊(N : ℝ) ^ u1⌋₊ : ℝ) := by
    have := Nat.lt_floor_add_one ((N : ℝ) ^ u1); linarith
  have hX2_le : (⌊(N : ℝ) ^ u2⌋₊ : ℝ) ≤ (N : ℝ) ^ u2 := Nat.floor_le (by positivity)
  exact good_scale_core hm hu1 hu2a hlo hhi hε hN2 hlog_ge hX1_pos hX12 hX1_half hX2_le hNγ_lt
    I D hD hDcard
    (fun p hp => (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp (Finset.filter_subset _ _ hp)).1).2)
    (fun p hp => (Finset.mem_filter.mp hp).2)
    S T (fun p hp => hST p (Finset.filter_subset _ _ hp))

/- ## Section 5: Disjoint Good-Interval Covering and Main Theorem -/

structure GoodSeg (a d : ℝ) where
  m : ℕ
  u1 : ℝ
  u2 : ℝ
  hm : 2 ≤ m
  hu1 : 0 < u1
  hu12 : u1 < u2
  hu2a : u2 ≤ a
  hlo : 1 - d < (m : ℝ) * u1
  hhi : (m : ℝ) * (2 * u2 - u1) < d

def OrderedFrom {a d : ℝ} : ℝ → List (GoodSeg a d) → Prop
  | _, [] => True
  | lo, s :: rest => lo ≤ s.u1 ∧ OrderedFrom s.u2 rest

def EndsAtMost {a d : ℝ} (hi : ℝ) (L : List (GoodSeg a d)) : Prop :=
  ∀ s ∈ L, s.u2 ≤ hi

def segLen {a d : ℝ} (L : List (GoodSeg a d)) : ℝ :=
  (L.map (fun s => s.u2 - s.u1)).sum

lemma orderedFrom_mono {a d : ℝ} {lo1 lo2 : ℝ} {L : List (GoodSeg a d)}
    (h : lo1 ≤ lo2) (hO : OrderedFrom lo2 L) : OrderedFrom lo1 L := by
  cases L with
  | nil => trivial
  | cons s rest => exact ⟨h.trans hO.1, hO.2⟩

lemma orderedFrom_mem_ge {a d : ℝ} {lo : ℝ} {L : List (GoodSeg a d)}
    (hO : OrderedFrom lo L) : ∀ s ∈ L, lo ≤ s.u1 := by
  induction L generalizing lo with
  | nil => intro _ h; cases h
  | cons t rest ih =>
    intro s hs
    simp only [List.mem_cons] at hs
    rcases hs with rfl | hmem
    · exact hO.1
    · exact (hO.1.trans t.hu12.le).trans (ih hO.2 s hmem)

lemma orderedFrom_append' {a d : ℝ} {lo mid : ℝ} {L1 L2 : List (GoodSeg a d)}
    (hlo : lo ≤ mid) (h1 : OrderedFrom lo L1) (hend : EndsAtMost mid L1)
    (h2 : OrderedFrom mid L2) : OrderedFrom lo (L1 ++ L2) := by
  induction L1 generalizing lo with
  | nil => exact orderedFrom_mono hlo h2
  | cons s rest ih =>
    exact ⟨h1.1, ih (hend s (List.mem_cons_self ..)) h1.2
      (fun t ht => hend t (List.mem_cons_of_mem _ ht))⟩

lemma endsAtMost_append {a d : ℝ} {hi : ℝ} {L1 L2 : List (GoodSeg a d)}
    (h1 : EndsAtMost hi L1) (h2 : EndsAtMost hi L2) : EndsAtMost hi (L1 ++ L2) := by
  intro s hs
  rcases List.mem_append.mp hs with h | h
  · exact h1 s h
  · exact h2 s h

lemma segLen_append {a d : ℝ} (L1 L2 : List (GoodSeg a d)) :
    segLen (L1 ++ L2) = segLen L1 + segLen L2 := by
  simp [segLen, List.map_append, List.sum_append]

/-- Subdivide any compact `[A, B] ⊆ ((1-d)/m, d/m) ∩ (0, a]` into equal good segments. -/
lemma build_compact_cover {a d A B : ℝ} {m : ℕ}
    (hm : 2 ≤ m) (hA : 0 < A) (hAB : A < B) (hBa : B ≤ a)
    (hlo : 1 - d < (m : ℝ) * A) (hhi : (m : ℝ) * B < d) :
    ∃ L : List (GoodSeg a d), OrderedFrom A L ∧ EndsAtMost B L ∧ segLen L = B - A := by
  have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
  have hmargin : 0 < d - (m : ℝ) * B := sub_pos.mpr hhi
  obtain ⟨K, hK⟩ := exists_nat_gt ((m : ℝ) * (B - A) / (d - (m : ℝ) * B))
  have hK_pos : 1 ≤ K := by
    by_contra h0
    have hK0 : K = 0 := by omega
    rw [hK0, Nat.cast_zero] at hK
    have : 0 < (m : ℝ) * (B - A) / (d - (m : ℝ) * B) := by positivity
    linarith
  have hK_posR : (0 : ℝ) < K := by exact_mod_cast hK_pos
  set h : ℝ := (B - A) / (K : ℝ)
  have hh_pos : 0 < h := by positivity
  have hmh : (m : ℝ) * h < d - (m : ℝ) * B := by
    have h1 := (div_lt_iff₀ hmargin).mp hK
    have h2 : (m : ℝ) * h * (K : ℝ) = (m : ℝ) * (B - A) := by
      dsimp only [h]; field_simp [hK_posR.ne']
    have h3 : (m : ℝ) * h * (K : ℝ) < (d - (m : ℝ) * B) * (K : ℝ) := by linarith
    exact lt_of_mul_lt_mul_right h3 hK_posR.le
  -- Build list recursively from index k = 0..K
  have hbuild : ∀ k : ℕ, k ≤ K →
      ∃ L : List (GoodSeg a d),
        OrderedFrom (A + (k : ℝ) * h) L ∧ EndsAtMost B L ∧
        segLen L = B - (A + (k : ℝ) * h) := by
    intro k hk
    induction hrem : K - k generalizing k with
    | zero =>
      have hkK : k = K := by omega
      rw [hkK]
      have hKh : (K : ℝ) * h = B - A := by dsimp only [h]; rw [mul_div_cancel₀ _ hK_posR.ne']
      refine ⟨[], trivial, ?_, ?_⟩
      · intro _ hmem; cases hmem
      · simp only [segLen, List.map_nil, List.sum_nil]
        rw [hKh]; ring
    | succ r ih =>
      have hk_lt : k < K := by omega
      have hstep : A + ((k + 1 : ℕ) : ℝ) * h ≤ B := by
        have h1 : ((k + 1 : ℕ) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (show k + 1 ≤ K by omega)
        have hKh : (K : ℝ) * h = B - A := by dsimp only [h]; field_simp [hK_posR.ne']
        nlinarith
      let u1 := A + (k : ℝ) * h
      let u2 := A + ((k + 1 : ℕ) : ℝ) * h
      have hu1_geA : A ≤ u1 := by dsimp only [u1]; nlinarith
      have hu2_eq : u2 = u1 + h := by dsimp only [u1, u2]; push_cast; ring
      let seg : GoodSeg a d := {
        m := m
        u1 := u1
        u2 := u2
        hm := hm
        hu1 := lt_of_lt_of_le hA hu1_geA
        hu12 := by linarith
        hu2a := hstep.trans hBa
        hlo := lt_of_lt_of_le hlo (mul_le_mul_of_nonneg_left hu1_geA hm_pos.le)
        hhi := by
          have : 2 * u2 - u1 = u2 + h := by linarith
          rw [this, mul_add]
          nlinarith
      }
      obtain ⟨rest, hO, hE, hL⟩ := ih (k + 1) (by omega) (by omega)
      refine ⟨seg :: rest, ⟨le_rfl, hO⟩, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hm'
        · exact hstep
        · exact hE s hm'
      · simp only [segLen, List.map_cons, List.sum_cons] at hL ⊢
        dsimp only [seg]
        linarith
  obtain ⟨L, hO, hE, hL⟩ := hbuild 0 (Nat.zero_le K)
  simp only [Nat.cast_zero, zero_mul, add_zero] at hO hL
  exact ⟨L, hO, hE, hL⟩

/-- Geometric chain covering `[u_low, u_high]` below the automatic-`m` threshold. -/
lemma build_geom_cover {a d q u_low u_high : ℝ}
    (hq : 1 < q) (hu_lo : 0 < u_low) (hu_lh : u_low < u_high) (hu_a : u_high ≤ a)
    (hu_m2 : u_high ≤ 1 - d)
    (hu_gap : (1 - d + u_high) * (2 * q - 1) ≤ d) :
    ∃ L : List (GoodSeg a d), OrderedFrom u_low L ∧ EndsAtMost u_high L ∧
      segLen L = u_high - u_low := by
  have h2q1 : 0 < 2 * q - 1 := by linarith
  have hu_hi_pos : 0 < u_high := lt_trans hu_lo hu_lh
  obtain ⟨K, hK⟩ := exists_pow_lt_of_lt_one (show (0 : ℝ) < u_low / u_high by positivity)
    (show 1 / q < 1 by rw [div_lt_one (by linarith)]; exact hq)
  have hpow_ge : u_high ≤ u_low * q ^ K := by
    have hqK : 0 < q ^ K := by positivity
    have h2 : (q ^ K)⁻¹ < u_low / u_high := by simpa [one_div, inv_pow] using hK
    have h3 : (q ^ K)⁻¹ * u_high < u_low := (lt_div_iff₀ hu_hi_pos).mp h2
    have h4 := mul_lt_mul_of_pos_left h3 hqK
    rw [← mul_assoc, mul_inv_cancel₀ hqK.ne', one_mul] at h4
    linarith
  have hbuild : ∀ k : ℕ, ∀ x : ℝ, u_low ≤ x → x ≤ u_high → u_high ≤ x * q ^ k →
      ∃ L : List (GoodSeg a d), OrderedFrom x L ∧ EndsAtMost u_high L ∧ segLen L = u_high - x := by
    intro k
    induction k with
    | zero =>
      intro x _ hx_le hx_ge
      simp only [pow_zero, mul_one] at hx_ge
      have heq : x = u_high := le_antisymm hx_le hx_ge
      subst heq
      refine ⟨[], trivial, ?_, ?_⟩
      · intro _ hmem; cases hmem
      · simp [segLen]
    | succ k ih =>
      intro x hx_lo hx_le hx_ge
      by_cases hx_eq : x = u_high
      · subst hx_eq
        refine ⟨[], trivial, ?_, ?_⟩
        · intro _ hmem; cases hmem
        · simp [segLen]
      have hx_lt : x < u_high := lt_of_le_of_ne hx_le hx_eq
      have hx_pos : 0 < x := lt_of_lt_of_le hu_lo hx_lo
      let y : ℝ := min (q * x) u_high
      have hxy : x < y := lt_min (by nlinarith) hx_lt
      have hy_le : y ≤ u_high := min_le_right _ _
      have hy_qx : y ≤ q * x := min_le_left _ _
      have hy_ge : u_high ≤ y * q ^ k := by
        dsimp only [y]
        rcases le_total (q * x) u_high with hle | hge
        · rw [min_eq_left hle]
          calc u_high ≤ x * q ^ (k + 1) := hx_ge
            _ = q * x * q ^ k := by rw [pow_succ]; ring
        · rw [min_eq_right hge]
          have : 1 ≤ q ^ k := one_le_pow₀ hq.le
          nlinarith
      let m : ℕ := Nat.floor ((1 - d) / x) + 1
      have hm2 : 2 ≤ m := by
        have h1 : (1 : ℝ) ≤ (1 - d) / x := (one_le_div hx_pos).mpr (hx_le.trans hu_m2)
        have : 1 ≤ Nat.floor ((1 - d) / x) := Nat.le_floor (by norm_num; exact h1)
        omega
      have hm_lo : 1 - d < (m : ℝ) * x := by
        have hlt := Nat.lt_floor_add_one ((1 - d) / x)
        have hcast : ((m : ℕ) : ℝ) = (Nat.floor ((1 - d) / x) : ℝ) + 1 := by
          dsimp only [m]; push_cast; rfl
        rw [hcast]
        exact (div_lt_iff₀ hx_pos).mp hlt
      have hm_le : (m : ℝ) * x ≤ 1 - d + x := by
        have hfl : (Nat.floor ((1 - d) / x) : ℝ) ≤ (1 - d) / x :=
          Nat.floor_le (div_nonneg (by linarith) hx_pos.le)
        have hcast : ((m : ℕ) : ℝ) = (Nat.floor ((1 - d) / x) : ℝ) + 1 := by
          dsimp only [m]; push_cast; rfl
        rw [hcast, add_mul, one_mul]
        have := (le_div_iff₀ hx_pos).mp hfl
        linarith
      have hm_hi : (m : ℝ) * (2 * y - x) < d := by
        have h2yx : 2 * y - x ≤ (2 * q - 1) * x := by linarith
        have hm_pos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
        calc (m : ℝ) * (2 * y - x)
            ≤ (m : ℝ) * ((2 * q - 1) * x) := mul_le_mul_of_nonneg_left h2yx hm_pos.le
          _ = ((m : ℝ) * x) * (2 * q - 1) := by ring
          _ ≤ (1 - d + x) * (2 * q - 1) := mul_le_mul_of_nonneg_right hm_le h2q1.le
          _ < (1 - d + u_high) * (2 * q - 1) := mul_lt_mul_of_pos_right (by linarith) h2q1
          _ ≤ d := hu_gap
      let seg : GoodSeg a d := {
        m := m
        u1 := x
        u2 := y
        hm := hm2
        hu1 := hx_pos
        hu12 := hxy
        hu2a := hy_le.trans hu_a
        hlo := hm_lo
        hhi := hm_hi
      }
      obtain ⟨rest, hO, hE, hL⟩ := ih y (hx_lo.trans hxy.le) hy_le hy_ge
      refine ⟨seg :: rest, ⟨le_rfl, hO⟩, ?_, ?_⟩
      · intro s hs
        simp only [List.mem_cons] at hs
        rcases hs with rfl | hm'
        · exact hy_le
        · exact hE s hm'
      · simp only [segLen, List.map_cons, List.sum_cons] at hL ⊢
        dsimp only [seg]
        linarith
  exact hbuild K u_low le_rfl hu_lh.le hpow_ge

/-- Assemble any ordered finite list of good segments with `(1/2)*a - (1/4)*segLen L < M`. -/
theorem of_good_cover {a d M : ℝ} (ha : 0 < a) (L : List (GoodSeg a d))
    (hO : OrderedFrom 0 L) (hgap : (1 / 2 : ℝ) * a - (1 / 4 : ℝ) * segLen L < M) :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ d ≤ (D.card : ℝ) →
      ∀ S T : ∀ p : ℕ, Finset (ZMod p),
        let P := Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ \ Nat.primesLE 10000
        (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
        (∑ p ∈ P, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
          M * Real.log N * (D.card : ℝ) := by
  set gap : ℝ := M - ((1 / 2 : ℝ) * a - (1 / 4 : ℝ) * segLen L)
  have hgap_pos : 0 < gap := sub_pos.mpr hgap
  set ε : ℝ := gap / (2 * ((L.length : ℝ) + 1))
  have hε_pos : 0 < ε := by positivity
  -- Collect all eventual conditions across every s ∈ L
  have hseg_ev : ∀ s ∈ L,
      ∀ᶠ N : ℕ in atTop,
        10001 ≤ ⌊(N : ℝ) ^ s.u1⌋₊ ∧
        (N : ℝ) ^ s.u2 / 2 ≤ (⌊(N : ℝ) ^ s.u2⌋₊ : ℝ) ∧
        ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ d ≤ (D.card : ℝ) →
          ∀ S T : ∀ p : ℕ, Finset (ZMod p),
            let P := Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ \ Nat.primesLE 10000
            let I := P.filter (fun p => ⌊(N : ℝ) ^ s.u1⌋₊ < p ∧ p ≤ ⌊(N : ℝ) ^ s.u2⌋₊)
            (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
            (∑ p ∈ I, Real.log p * ∑ x ∈ D, ((S p).addConvolution (T p) x : ℝ) / (p : ℝ) ^ 2) ≤
              ((1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) + ε * Real.log N) * (D.card : ℝ) := by
    intro s _
    have hNu1 : Tendsto (fun N : ℕ => (N : ℝ) ^ s.u1) atTop atTop :=
      (tendsto_rpow_atTop s.hu1).comp tendsto_natCast_atTop_atTop
    have hNu2 : Tendsto (fun N : ℕ => (N : ℝ) ^ s.u2) atTop atTop :=
      (tendsto_rpow_atTop (s.hu1.trans s.hu12)).comp tendsto_natCast_atTop_atTop
    filter_upwards [hNu1.eventually (eventually_ge_atTop (10002 : ℝ)),
      hNu2.eventually (eventually_ge_atTop (4 : ℝ)),
      good_scale_bound s.hm s.hu1 s.hu12 s.hu2a s.hlo s.hhi hε_pos] with N h1 h2 h3
    refine ⟨Nat.le_floor (by norm_num; linarith), ?_, h3⟩
    have := Nat.lt_floor_add_one ((N : ℝ) ^ s.u2)
    linarith
  have hall_L : ∀ᶠ N : ℕ in atTop, ∀ s ∈ L,
      10001 ≤ ⌊(N : ℝ) ^ s.u1⌋₊ ∧
      (N : ℝ) ^ s.u2 / 2 ≤ (⌊(N : ℝ) ^ s.u2⌋₊ : ℝ) ∧
      ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ d ≤ (D.card : ℝ) →
        ∀ S T : ∀ p : ℕ, Finset (ZMod p),
          let P := Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ \ Nat.primesLE 10000
          let I := P.filter (fun p => ⌊(N : ℝ) ^ s.u1⌋₊ < p ∧ p ≤ ⌊(N : ℝ) ^ s.u2⌋₊)
          (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
          (∑ p ∈ I, Real.log p * ∑ x ∈ D, ((S p).addConvolution (T p) x : ℝ) / (p : ℝ) ^ 2) ≤
            ((1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) + ε * Real.log N) * (D.card : ℝ) := by
    have hfin : ∀ᶠ N : ℕ in atTop, ∀ s ∈ L.toFinset,
        10001 ≤ ⌊(N : ℝ) ^ s.u1⌋₊ ∧
        (N : ℝ) ^ s.u2 / 2 ≤ (⌊(N : ℝ) ^ s.u2⌋₊ : ℝ) ∧
        ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ d ≤ (D.card : ℝ) →
          ∀ S T : ∀ p : ℕ, Finset (ZMod p),
            let P := Nat.primesLE ⌊(N : ℝ) ^ a⌋₊ \ Nat.primesLE 10000
            let I := P.filter (fun p => ⌊(N : ℝ) ^ s.u1⌋₊ < p ∧ p ≤ ⌊(N : ℝ) ^ s.u2⌋₊)
            (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
            (∑ p ∈ I, Real.log p * ∑ x ∈ D, ((S p).addConvolution (T p) x : ℝ) / (p : ℝ) ^ 2) ≤
              ((1 / 4 : ℝ) * (∑ p ∈ I, Real.log p / p) + ε * Real.log N) * (D.card : ℝ) :=
      Filter.eventually_all_finset L.toFinset |>.mpr (fun s hs => hseg_ev s (List.mem_toFinset.mp hs))
    filter_upwards [hfin] with N hN s hs
    exact hN s (List.mem_toFinset.mpr hs)
  let C_const : ℝ := 2 + (1 / 4 : ℝ) * (L.length : ℝ) * (Real.log 2 + 5 + Z_mertens)
  have hlog : Tendsto (fun N : ℕ => Real.log (N : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hNa : Tendsto (fun N : ℕ => (N : ℝ) ^ a) atTop atTop :=
    (tendsto_rpow_atTop ha).comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_ge_atTop 2, hNa.eventually (eventually_ge_atTop (4 : ℝ)),
    hlog.eventually (eventually_ge_atTop (2 * max 1 C_const / gap)), hall_L] with
    N hN2 hNa4 hlog_big hL_N
  intro D hD hDcard S T P hST
  have hNp : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hN1 : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < N by omega))
  let band : GoodSeg a d → Finset ℕ := fun s =>
    P.filter (fun p => ⌊(N : ℝ) ^ s.u1⌋₊ < p ∧ p ≤ ⌊(N : ℝ) ^ s.u2⌋₊)
  let val : ℕ → ℝ := fun p =>
    Real.log p * ∑ x ∈ D, ((S p).addConvolution (T p) x : ℝ) / (p : ℝ) ^ 2
  -- Trivial pointwise 1/2 bound for every p ∈ P
  have htriv : ∀ p ∈ P, val p ≤ (1 / 2 : ℝ) * (Real.log p / p) * (D.card : ℝ) := by
    intro p hp
    have hpr : p.Prime := (Nat.mem_primesLE.mp (Finset.mem_sdiff.mp hp).1).2
    have hp_pos : (0 : ℝ) < p := by exact_mod_cast hpr.pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := OMA.R_Green58_green_58_R3.logp_pos hpr
    have hconv_le : ∀ x ∈ D, ((S p).addConvolution (T p) x : ℝ) / (p : ℝ) ^ 2 ≤ (1 / 2 : ℝ) / p := by
      intro x _
      have h1 : (S p).addConvolution (T p) x ≤ (S p).card := Finset.addConvolution_le_card_left
      have h2 : (S p).addConvolution (T p) x ≤ (T p).card := Finset.addConvolution_le_card_right
      have h3 : 2 * (S p).addConvolution (T p) x ≤ p := by have := hST p hp; omega
      have h3R : 2 * ((S p).addConvolution (T p) x : ℝ) ≤ (p : ℝ) := by exact_mod_cast h3
      rw [div_le_div_iff₀ (sq_pos_of_pos hp_pos) hp_pos]
      nlinarith
    calc val p = Real.log p * ∑ x ∈ D, ((S p).addConvolution (T p) x : ℝ) / (p : ℝ) ^ 2 := rfl
      _ ≤ Real.log p * ∑ _x ∈ D, ((1 / 2 : ℝ) / p) :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum hconv_le) hlogp_nn
      _ = (1 / 2 : ℝ) * (Real.log p / p) * (D.card : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]; ring
  -- Inductively split P into disjoint bands along L
  have hsplit : ∀ (M_list : List (GoodSeg a d)) (lo : ℝ),
      OrderedFrom lo M_list → (∀ s ∈ M_list, s ∈ L) →
      (∑ p ∈ P, val p) ≤
        (1 / 2 : ℝ) * (∑ p ∈ P, Real.log p / p) * (D.card : ℝ) -
        (1 / 4 : ℝ) * (M_list.map (fun s => ∑ p ∈ band s, Real.log p / p)).sum * (D.card : ℝ) +
        (M_list.length : ℝ) * ε * Real.log (N : ℝ) * (D.card : ℝ) := by
    -- Stronger version on any subset Q ⊆ P containing all bands of M_list
    suffices hgen : ∀ (M_list : List (GoodSeg a d)) (lo : ℝ),
        OrderedFrom lo M_list → (∀ s ∈ M_list, s ∈ L) →
        ∀ Q : Finset ℕ, Q ⊆ P → (∀ s ∈ M_list, band s ⊆ Q) →
        (∑ p ∈ Q, val p) ≤
          (1 / 2 : ℝ) * (∑ p ∈ Q, Real.log p / p) * (D.card : ℝ) -
          (1 / 4 : ℝ) * (M_list.map (fun s => ∑ p ∈ band s, Real.log p / p)).sum * (D.card : ℝ) +
          (M_list.length : ℝ) * ε * Real.log (N : ℝ) * (D.card : ℝ) by
      intro M_list lo hOM hML
      exact hgen M_list lo hOM hML P Subset.rfl (fun _ _ => Finset.filter_subset _ _)
    intro M_list
    induction M_list with
    | nil =>
      intro _ _ _ Q hQP _
      simp only [List.map_nil, List.sum_nil, List.length_nil, Nat.cast_zero, mul_zero, zero_mul,
        sub_zero, add_zero]
      calc ∑ p ∈ Q, val p
          ≤ ∑ p ∈ Q, ((1 / 2 : ℝ) * (Real.log p / p) * (D.card : ℝ)) :=
            Finset.sum_le_sum (fun p hp => htriv p (hQP hp))
        _ = (1 / 2 : ℝ) * (∑ p ∈ Q, Real.log p / p) * (D.card : ℝ) := by
            rw [← Finset.sum_mul, ← Finset.mul_sum]
    | cons s rest ih =>
      intro lo hO_sr hML_sr Q hQP hsubQ
      have hsL : s ∈ L := hML_sr s (List.mem_cons_self ..)
      have hband_sub : band s ⊆ Q := hsubQ s (List.mem_cons_self ..)
      have hrest_sub : ∀ t ∈ rest, band t ⊆ Q \ band s := by
        intro t ht p hp
        refine Finset.mem_sdiff.mpr ⟨hsubQ t (List.mem_cons_of_mem _ ht) hp, ?_⟩
        intro hps
        have hp_gt : ⌊(N : ℝ) ^ t.u1⌋₊ < p := (Finset.mem_filter.mp hp).2.1
        have hp_le : p ≤ ⌊(N : ℝ) ^ s.u2⌋₊ := (Finset.mem_filter.mp hps).2.2
        have hsu2_le : s.u2 ≤ t.u1 := orderedFrom_mem_ge hO_sr.2 t ht
        have hfl_le : ⌊(N : ℝ) ^ s.u2⌋₊ ≤ ⌊(N : ℝ) ^ t.u1⌋₊ :=
          Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 hsu2_le)
        omega
      have hQ_split : ∑ p ∈ Q, val p = (∑ p ∈ band s, val p) + (∑ p ∈ Q \ band s, val p) := by
        rw [add_comm, Finset.sum_sdiff hband_sub]
      have hlog_split : ∑ p ∈ Q, Real.log p / p =
          (∑ p ∈ band s, Real.log p / p) + (∑ p ∈ Q \ band s, Real.log p / p) := by
        rw [add_comm, Finset.sum_sdiff hband_sub]
      have hs_good := (hL_N s hsL).2.2 D hD hDcard S T hST
      have hrest_bound := ih s.u2 hO_sr.2 (fun t ht => hML_sr t (List.mem_cons_of_mem _ ht))
        (Q \ band s) (Finset.sdiff_subset.trans hQP) hrest_sub
      simp only [List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one]
      rw [hQ_split, hlog_split]
      linarith
  have hmain := hsplit L 0 hO (fun _ h => h)
  -- Upper bound ∑_{p ∈ P} log p / p ≤ a * log N + 4
  have hWall : ∑ p ∈ P, Real.log p / p ≤ a * Real.log (N : ℝ) + 4 := by
    let Q := ⌊(N : ℝ) ^ a⌋₊
    have hQ1 : 1 ≤ Q := Nat.le_floor (by norm_num; linarith)
    have hQ_le : (Q : ℝ) ≤ (N : ℝ) ^ a := Nat.floor_le (by positivity)
    have hQ_pos : (0 : ℝ) < Q := by exact_mod_cast hQ1
    calc ∑ p ∈ P, Real.log p / p
        ≤ ∑ p ∈ Nat.primesLE Q, Real.log p / p :=
          Finset.sum_le_sum_of_subset_of_nonneg Finset.sdiff_subset
            (fun p hp _ => div_nonneg (OMA.R_Green58_green_58_R3.logp_pos (Nat.mem_primesLE.mp hp).2) (Nat.cast_nonneg _))
      _ ≤ Real.log (Q : ℝ) + 4 := sum_log_div_le_nat Q hQ1
      _ ≤ Real.log ((N : ℝ) ^ a) + 4 := by gcongr
      _ = a * Real.log (N : ℝ) + 4 := by rw [Real.log_rpow hNp a]
  -- Lower bound each band s ∈ L: ∑_{p ∈ band s} log p / p ≥ (s.u2 - s.u1) * log N - (log 2 + 5 + Z_mertens)
  have hWband : ∀ s ∈ L,
      (s.u2 - s.u1) * Real.log (N : ℝ) - (Real.log 2 + 5 + Z_mertens) ≤
        ∑ p ∈ band s, Real.log p / p := by
    intro s hs
    obtain ⟨h10001, hhalf, _⟩ := hL_N s hs
    let X1 := ⌊(N : ℝ) ^ s.u1⌋₊
    let X2 := ⌊(N : ℝ) ^ s.u2⌋₊
    have hX12 : X1 ≤ X2 := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 s.hu12.le)
    have hX2a : X2 ≤ ⌊(N : ℝ) ^ a⌋₊ := Nat.floor_mono (Real.rpow_le_rpow_of_exponent_le hN1 s.hu2a)
    have hband_eq : band s = Nat.primesLE X2 \ Nat.primesLE X1 := by
      ext p
      simp only [band, P, Finset.mem_filter, Finset.mem_sdiff, Nat.mem_primesLE]
      constructor
      · rintro ⟨⟨⟨_, hpr⟩, _⟩, h1, h2⟩
        exact ⟨⟨h2, hpr⟩, fun h => by omega⟩
      · rintro ⟨⟨h2, hpr⟩, hnot⟩
        have h1 : X1 < p := by by_contra h; exact hnot ⟨by omega, hpr⟩
        exact ⟨⟨⟨h2.trans hX2a, hpr⟩, fun h => by omega⟩, h1, h2⟩
    rw [hband_eq]
    have hge := sum_log_div_interval_ge (by omega : 1 ≤ X1) hX12
    have hlogX1_le : Real.log (X1 : ℝ) ≤ s.u1 * Real.log (N : ℝ) := by
      have hX1p : (0 : ℝ) < X1 := by exact_mod_cast (show 0 < X1 by omega)
      calc Real.log (X1 : ℝ) ≤ Real.log ((N : ℝ) ^ s.u1) :=
            Real.log_le_log hX1p (Nat.floor_le (by positivity))
        _ = s.u1 * Real.log (N : ℝ) := Real.log_rpow hNp s.u1
    have hlogX2_ge : s.u2 * Real.log (N : ℝ) - Real.log 2 ≤ Real.log (X2 : ℝ) := by
      have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (N : ℝ) ^ s.u2 / 2) hhalf
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hNp s.u2] at h1
      exact h1
    linarith
  -- Sum hWband over L
  have hWgood_sum : segLen L * Real.log (N : ℝ) - (L.length : ℝ) * (Real.log 2 + 5 + Z_mertens) ≤
      (L.map (fun s => ∑ p ∈ band s, Real.log p / p)).sum := by
    have hgen_sum : ∀ (M_list : List (GoodSeg a d)), (∀ s ∈ M_list, s ∈ L) →
        segLen M_list * Real.log (N : ℝ) - (M_list.length : ℝ) * (Real.log 2 + 5 + Z_mertens) ≤
          (M_list.map (fun s => ∑ p ∈ band s, Real.log p / p)).sum := by
      intro M_list
      induction M_list with
      | nil => intro _; simp [segLen]
      | cons s rest ih =>
        intro hM
        have hs := hWband s (hM s (List.mem_cons_self ..))
        have hr := ih (fun t ht => hM t (List.mem_cons_of_mem _ ht))
        simp only [segLen, List.map_cons, List.sum_cons, List.length_cons, Nat.cast_add, Nat.cast_one] at hr ⊢
        linarith
    exact hgen_sum L (fun _ h => h)
  -- Final arithmetic
  have hLeps : (L.length : ℝ) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : (0 : ℝ) < 2 * ((L.length : ℝ) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden (by norm_num : (0 : ℝ) < 2)]
    nlinarith [hgap_pos]
  have hC_bound : C_const ≤ (gap / 2) * Real.log (N : ℝ) := by
    have h1 : C_const ≤ max 1 C_const := le_max_right 1 C_const
    have h2 : 2 * max 1 C_const ≤ gap * Real.log (N : ℝ) := by
      have := (div_le_iff₀ hgap_pos).mp hlog_big
      linarith
    linarith
  have hDnn : (0 : ℝ) ≤ (D.card : ℝ) := Nat.cast_nonneg _
  have hbracket :
      (1 / 2 : ℝ) * (∑ p ∈ P, Real.log p / p) -
      (1 / 4 : ℝ) * (L.map (fun s => ∑ p ∈ band s, Real.log p / p)).sum +
      (L.length : ℝ) * ε * Real.log (N : ℝ) ≤ M * Real.log (N : ℝ) := by
    have hZ_eq : M = (1 / 2 : ℝ) * a - (1 / 4 : ℝ) * segLen L + gap := by dsimp only [gap]; ring
    dsimp only [C_const] at hC_bound
    nlinarith [hWall, hWgood_sum, hLeps, hC_bound, hlogN_pos]
  calc ∑ p ∈ P, val p
      ≤ ((1 / 2 : ℝ) * (∑ p ∈ P, Real.log p / p) -
          (1 / 4 : ℝ) * (L.map (fun s => ∑ p ∈ band s, Real.log p / p)).sum +
          (L.length : ℝ) * ε * Real.log (N : ℝ)) * (D.card : ℝ) := by
        linarith [hmain]
    _ ≤ M * Real.log (N : ℝ) * (D.card : ℝ) :=
        mul_le_mul_of_nonneg_right hbracket hDnn

theorem case1 :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ (0.605 : ℝ) ≤ (D.card : ℝ) →
      ∀ S T : ∀ p : ℕ, Finset (ZMod p),
        let P := Nat.primesLE ⌊(N : ℝ) ^ (0.251 : ℝ)⌋₊ \ Nat.primesLE 10000
        (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
        (∑ p ∈ P, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
          0.0629 * Real.log N * (D.card : ℝ) := by
  obtain ⟨L1, hO1, hE1, hL1⟩ := build_geom_cover (a := 0.251) (d := 0.605) (q := 1.05)
    (u_low := 0.0002) (u_high := 0.145) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨L2, hO2, hE2, hL2⟩ := build_compact_cover (a := 0.251) (d := 0.605) (A := 0.145) (B := 0.199)
    (m := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L3, hO3, hE3, hL3⟩ := build_compact_cover (a := 0.251) (d := 0.605) (A := 0.199) (B := 0.251)
    (m := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  let L := L1 ++ L2 ++ L3
  have hO12 : OrderedFrom (0.0002 : ℝ) (L1 ++ L2) :=
    orderedFrom_append' (by norm_num) hO1 hE1 hO2
  have hE12 : EndsAtMost (0.199 : ℝ) (L1 ++ L2) :=
    endsAtMost_append (fun s hs => (hE1 s hs).trans (by norm_num)) hE2
  have hO : OrderedFrom (0 : ℝ) L :=
    orderedFrom_mono (by norm_num) (orderedFrom_append' (by norm_num) hO12 hE12 hO3)
  have hlen : segLen L = 0.2508 := by
    simp only [L, segLen_append, hL1, hL2, hL3]; norm_num
  exact of_good_cover (by norm_num) L hO (by rw [hlen]; norm_num)

theorem case2 :
    ∀ᶠ N : ℕ in atTop, ∀ D : Finset ℕ, D ⊆ Finset.Icc 1 (2 * N) → (N : ℝ) ^ (0.548 : ℝ) ≤ (D.card : ℝ) →
      ∀ S T : ∀ p : ℕ, Finset (ZMod p),
        let P := Nat.primesLE ⌊(N : ℝ) ^ (0.37 : ℝ)⌋₊ \ Nat.primesLE 10000
        (∀ p ∈ P, (S p).card + (T p).card ≤ p) →
        (∑ p ∈ P, Real.log p * ∑ s ∈ D, ((S p).addConvolution (T p) s : ℝ) / (p : ℝ) ^ 2) ≤
          0.134 * Real.log N * (D.card : ℝ) := by
  obtain ⟨L1, hO1, hE1, hL1⟩ := build_geom_cover (a := 0.37) (d := 0.548) (q := 1.02)
    (u_low := 0.001) (u_high := 0.066) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (by norm_num) (by norm_num)
  obtain ⟨L2, hO2, hE2, hL2⟩ := build_compact_cover (a := 0.37) (d := 0.548) (A := 0.066) (B := 0.077)
    (m := 7) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L3, hO3, hE3, hL3⟩ := build_compact_cover (a := 0.37) (d := 0.548) (A := 0.077) (B := 0.091)
    (m := 6) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L4, hO4, hE4, hL4⟩ := build_compact_cover (a := 0.37) (d := 0.548) (A := 0.091) (B := 0.109)
    (m := 5) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L5, hO5, hE5, hL5⟩ := build_compact_cover (a := 0.37) (d := 0.548) (A := 0.114) (B := 0.136)
    (m := 4) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L6, hO6, hE6, hL6⟩ := build_compact_cover (a := 0.37) (d := 0.548) (A := 0.151) (B := 0.182)
    (m := 3) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  obtain ⟨L7, hO7, hE7, hL7⟩ := build_compact_cover (a := 0.37) (d := 0.548) (A := 0.227) (B := 0.273)
    (m := 2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hO12 := orderedFrom_append' (by norm_num) hO1 hE1 hO2
  have hE12 := endsAtMost_append (fun s hs => (hE1 s hs).trans (by norm_num)) hE2
  have hO13 := orderedFrom_append' (by norm_num) hO12 hE12 hO3
  have hE13 := endsAtMost_append (fun s hs => (hE12 s hs).trans (by norm_num)) hE3
  have hO14 := orderedFrom_append' (by norm_num) hO13 hE13 hO4
  have hE14 := endsAtMost_append (fun s hs => (hE13 s hs).trans (by norm_num)) hE4
  have hO15 := orderedFrom_append' (by norm_num) hO14 hE14 (orderedFrom_mono (by norm_num) hO5)
  have hE15 := endsAtMost_append (fun s hs => (hE14 s hs).trans (by norm_num)) hE5
  have hO16 := orderedFrom_append' (by norm_num) hO15 hE15 (orderedFrom_mono (by norm_num) hO6)
  have hE16 := endsAtMost_append (fun s hs => (hE15 s hs).trans (by norm_num)) hE6
  let L := L1 ++ L2 ++ L3 ++ L4 ++ L5 ++ L6 ++ L7
  have hO : OrderedFrom (0 : ℝ) L :=
    orderedFrom_mono (by norm_num) (orderedFrom_append' (by norm_num) hO16 hE16 (orderedFrom_mono (by norm_num) hO7))
  have hlen : segLen L = 0.207 := by
    simp only [L, segLen_append, hL1, hL2, hL3, hL4, hL5, hL6, hL7]; norm_num
  exact of_good_cover (by norm_num) L hO (by rw [hlen]; norm_num)

end Green58R3H1

theorem OMA.solution : OMA.R_Green58_green_58_R3.H1 := by
  intro a d M hcases
  rcases hcases with ⟨rfl, rfl, rfl⟩ | ⟨rfl, rfl, rfl⟩
  · exact Green58R3H1.case1
  · exact Green58R3H1.case2
