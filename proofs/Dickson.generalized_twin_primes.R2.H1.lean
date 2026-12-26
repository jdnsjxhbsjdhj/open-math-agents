import OMAReductions.R_Dickson_generalized_twin_primes_R2
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Analysis.Complex.ExponentialBounds

-- Step Dickson.generalized_twin_primes.R2.H1: hypothesis H1 of reduction Dickson.generalized_twin_primes.R2
-- Credit: @para1lel

namespace DicksonR2H1Proof

open Finset Real
open ArithmeticFunction hiding log id

private noncomputable def TFun (n : ℕ) : ℝ :=
  ∑ k ∈ Icc 1 n, Real.log (k : ℝ)

private noncomputable def UFun (n : ℕ) : ℝ :=
  TFun n - TFun (n / 2) - TFun (n / 3) - TFun (n / 5) + TFun (n / 30)

private noncomputable def gFun (x : ℝ) : ℝ :=
  x * Real.log x - x

private noncomputable def chebA : ℝ :=
  Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 - Real.log 30 / 30

private def cInt (m : ℕ) : ℤ :=
  1 - (if 2 ∣ m then 1 else 0) - (if 3 ∣ m then 1 else 0)
    - (if 5 ∣ m then 1 else 0) + (if 30 ∣ m then 1 else 0)

private def SInt (M : ℕ) : ℤ :=
  ∑ m ∈ Icc 1 M, cInt m

private lemma psi_nat_eq_sum_Icc (n : ℕ) :
    Chebyshev.psi (n : ℝ) = ∑ j ∈ Icc 1 n, Λ j := by
  rw [Chebyshev.psi, Nat.floor_natCast]
  rfl

private lemma TFun_eq_sum_psi (n : ℕ) :
    TFun n = ∑ m ∈ Icc 1 n, Chebyshev.psi ((n / m : ℕ) : ℝ) := by
  unfold TFun
  simp_rw [← ArithmeticFunction.vonMangoldt_sum, psi_nat_eq_sum_Icc]
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
  · rintro ⟨k, j⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    obtain ⟨⟨hk1, hkn⟩, hjk, hk0⟩ := hp
    have hjpos : 0 < j := Nat.pos_of_dvd_of_pos hjk (by omega)
    have hmul : k / j * j = k := Nat.div_mul_cancel hjk
    have hm1 : 1 ≤ k / j := Nat.div_pos (Nat.le_of_dvd (by omega) hjk) hjpos
    have hmn : k / j ≤ n := (Nat.div_le_self k j).trans hkn
    have hjn : j ≤ n / (k / j) := by
      rw [Nat.le_div_iff_mul_le (by omega)]
      rw [mul_comm, hmul]
      exact hkn
    exact ⟨⟨hm1, hmn⟩, ⟨hjpos, hjn⟩⟩
  · rintro ⟨k1, j1⟩ hp1 ⟨k2, j2⟩ hp2 heq
    simp only [Sigma.mk.inj_iff, heq_eq_eq] at heq
    obtain ⟨hdiv, rfl⟩ := heq
    simp only [Finset.mem_sigma, Nat.mem_divisors] at hp1 hp2
    have h1 : k1 / j1 * j1 = k1 := Nat.div_mul_cancel hp1.2.1
    have h2 : k2 / j1 * j1 = k2 := Nat.div_mul_cancel hp2.2.1
    have hk : k1 = k2 := by rw [← h1, ← h2, hdiv]
    subst hk
    rfl
  · rintro ⟨m, j⟩ hmj
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hmj
    obtain ⟨⟨hm1, _⟩, ⟨hj1, hjm⟩⟩ := hmj
    have hmpos : 0 < m := by omega
    have hmul_le : m * j ≤ n := by
      calc m * j ≤ m * (n / m) := Nat.mul_le_mul_left m hjm
        _ ≤ n := Nat.mul_div_le n m
    have hmul_pos : 1 ≤ m * j := Nat.mul_pos hmpos (by omega)
    refine ⟨⟨m * j, j⟩, ?_, ?_⟩
    · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
      exact ⟨⟨hmul_pos, hmul_le⟩, dvd_mul_left j m, by omega⟩
    · simp only [Sigma.mk.inj_iff, heq_eq_eq, and_true]
      exact Nat.mul_div_cancel m (by omega)
  · rintro ⟨k, j⟩ _
    rfl

private lemma TFun_div_eq_sum_filter (n d : ℕ) (hd : 0 < d) :
    TFun (n / d) = ∑ m ∈ (Icc 1 n).filter (fun m => d ∣ m), Chebyshev.psi ((n / m : ℕ) : ℝ) := by
  rw [TFun_eq_sum_psi]
  refine Finset.sum_bij (fun r _ => d * r) ?_ ?_ ?_ ?_
  · intro r hr
    simp only [Finset.mem_Icc, Finset.mem_filter] at hr ⊢
    obtain ⟨hr1, hrd⟩ := hr
    have hle : d * r ≤ n := by
      calc d * r ≤ d * (n / d) := Nat.mul_le_mul_left d hrd
        _ ≤ n := Nat.mul_div_le n d
    exact ⟨⟨Nat.mul_pos hd (by omega), hle⟩, dvd_mul_right d r⟩
  · intro r1 _ r2 _ h
    exact Nat.eq_of_mul_eq_mul_left hd h
  · intro m hm
    simp only [Finset.mem_filter, Finset.mem_Icc] at hm
    obtain ⟨⟨hm1, hmn⟩, ⟨r, rfl⟩⟩ := hm
    have hr1 : 1 ≤ r := by
      by_contra hlt
      have hr0 : r = 0 := by omega
      rw [hr0, mul_zero] at hm1
      omega
    have hrd : r ≤ n / d := (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hmn)
    exact ⟨r, Finset.mem_Icc.mpr ⟨hr1, hrd⟩, rfl⟩
  · intro r _
    rw [Nat.div_div_eq_div_mul]

private lemma UFun_eq_sum_cInt (n : ℕ) :
    UFun n = ∑ m ∈ Icc 1 n, (cInt m : ℝ) * Chebyshev.psi ((n / m : ℕ) : ℝ) := by
  unfold UFun
  rw [TFun_eq_sum_psi n, TFun_div_eq_sum_filter n 2 (by decide),
    TFun_div_eq_sum_filter n 3 (by decide), TFun_div_eq_sum_filter n 5 (by decide),
    TFun_div_eq_sum_filter n 30 (by decide)]
  simp only [Finset.sum_filter, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  unfold cInt
  split_ifs <;> push_cast <;> ring

private lemma cInt_add_30 (m : ℕ) : cInt (m + 30) = cInt m := by
  unfold cInt
  have h2 : (2 ∣ m + 30) ↔ (2 ∣ m) := Nat.dvd_add_left (by decide : 2 ∣ 30)
  have h3 : (3 ∣ m + 30) ↔ (3 ∣ m) := Nat.dvd_add_left (by decide : 3 ∣ 30)
  have h5 : (5 ∣ m + 30) ↔ (5 ∣ m) := Nat.dvd_add_left (by decide : 5 ∣ 30)
  have h30 : (30 ∣ m + 30) ↔ (30 ∣ m) := Nat.dvd_add_left (dvd_refl 30)
  simp only [h2, h3, h5, h30]

private lemma SInt_30 : SInt 30 = 0 := by decide

private lemma SInt_add_30 (M : ℕ) : SInt (M + 30) = SInt M := by
  induction M with
  | zero =>
    change SInt 30 = SInt 0
    rw [SInt_30]
    rfl
  | succ k ih =>
    have h1 : SInt (k + 1 + 30) = SInt (k + 30) + cInt (k + 1 + 30) := by
      unfold SInt
      rw [show k + 1 + 30 = (k + 30) + 1 by omega, Finset.sum_Icc_succ_top (by omega)]
    have h2 : SInt (k + 1) = SInt k + cInt (k + 1) := by
      unfold SInt
      rw [Finset.sum_Icc_succ_top (by omega)]
    rw [h1, h2, ih, cInt_add_30]

private lemma SInt_mod_30 (M : ℕ) : SInt M = SInt (M % 30) := by
  induction M using Nat.strong_induction_on with
  | h M ih =>
    by_cases hlt : M < 30
    · rw [Nat.mod_eq_of_lt hlt]
    · have hsub : M - 30 + 30 = M := by omega
      rw [← hsub, SInt_add_30, ih (M - 30) (by omega)]
      congr 1
      omega

private lemma SInt_bounds_lt30 : ∀ r : Fin 30, 0 ≤ SInt r.val ∧ SInt r.val ≤ 1 := by decide

private lemma SInt_bounds (M : ℕ) : (0 : ℝ) ≤ (SInt M : ℝ) ∧ (SInt M : ℝ) ≤ 1 := by
  rw [SInt_mod_30]
  have h := SInt_bounds_lt30 ⟨M % 30, Nat.mod_lt M (by decide)⟩
  exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩

private lemma SInt_eq_one_le_five {m : ℕ} (hm1 : 1 ≤ m) (hm5 : m ≤ 5) : (SInt m : ℝ) = 1 := by
  have h : SInt m = 1 := by
    interval_cases m <;> decide
  exact_mod_cast h

private lemma SInt_sub_prev (m : ℕ) (hm : 1 ≤ m) :
    (cInt m : ℝ) = (SInt m : ℝ) - (SInt (m - 1) : ℝ) := by
  have h : SInt m = SInt (m - 1) + cInt m := by
    obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    unfold SInt
    rw [Nat.add_sub_cancel, Finset.sum_Icc_succ_top (by omega)]
  have hr : (SInt m : ℝ) = (SInt (m - 1) : ℝ) + (cInt m : ℝ) := by exact_mod_cast h
  linarith

private lemma abel_sum_Icc (S f : ℕ → ℝ) (n : ℕ) (hS0 : S 0 = 0) :
    ∑ m ∈ Icc 1 n, (S m - S (m - 1)) * f m =
      S n * f (n + 1) + ∑ m ∈ Icc 1 n, S m * (f m - f (m + 1)) := by
  induction n with
  | zero => simp [hS0]
  | succ k ih =>
    rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega), ih]
    rw [Nat.add_sub_cancel]
    ring

private lemma psi_sub_le_UFun_le_psi (n : ℕ) :
    Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ) ≤ UFun n ∧
      UFun n ≤ Chebyshev.psi (n : ℝ) := by
  let f : ℕ → ℝ := fun m => Chebyshev.psi ((n / m : ℕ) : ℝ)
  have hU : UFun n = ∑ m ∈ Icc 1 n, (SInt m : ℝ) * (f m - f (m + 1)) := by
    rw [UFun_eq_sum_cInt]
    have h1 : ∑ m ∈ Icc 1 n, (cInt m : ℝ) * f m =
        ∑ m ∈ Icc 1 n, ((SInt m : ℝ) - (SInt (m - 1) : ℝ)) * f m := by
      refine Finset.sum_congr rfl fun m hm => ?_
      rw [SInt_sub_prev m (Finset.mem_Icc.mp hm).1]
    rw [h1, abel_sum_Icc (fun m => (SInt m : ℝ)) f n (by simp [SInt])]
    have hf0 : f (n + 1) = 0 := by
      simp [f, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
    rw [hf0, mul_zero, zero_add]
  have hf_diff : ∀ m, 1 ≤ m → 0 ≤ f m - f (m + 1) := by
    intro m hm
    have hdiv : n / (m + 1) ≤ n / m := Nat.div_le_div_left (Nat.le_succ m) (by omega)
    have hle : f (m + 1) ≤ f m := Chebyshev.psi_mono (Nat.cast_le.mpr hdiv)
    linarith
  have htelescope : ∀ k : ℕ, ∑ m ∈ Icc 1 k, (f m - f (m + 1)) = f 1 - f (k + 1) := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_Icc_succ_top (by omega), ih]
      ring
  have hf1 : f 1 = Chebyshev.psi (n : ℝ) := by simp [f]
  have hf_end : f (n + 1) = 0 := by simp [f, Nat.div_eq_of_lt (Nat.lt_succ_self n)]
  constructor
  · by_cases hn6 : 6 ≤ n
    · rw [hU]
      calc Chebyshev.psi (n : ℝ) - Chebyshev.psi ((n / 6 : ℕ) : ℝ)
          = f 1 - f 6 := by rw [hf1]
        _ = ∑ m ∈ Icc 1 5, (f m - f (m + 1)) := (htelescope 5).symm
        _ = ∑ m ∈ Icc 1 5, (SInt m : ℝ) * (f m - f (m + 1)) := by
            refine Finset.sum_congr rfl fun m hm => ?_
            obtain ⟨hm1, hm5⟩ := Finset.mem_Icc.mp hm
            rw [SInt_eq_one_le_five hm1 hm5, one_mul]
        _ ≤ ∑ m ∈ Icc 1 n, (SInt m : ℝ) * (f m - f (m + 1)) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (by omega)) ?_
            intro m hm _
            exact mul_nonneg (SInt_bounds m).1 (hf_diff m (Finset.mem_Icc.mp hm).1)
    · have hdiv6 : n / 6 = 0 := Nat.div_eq_of_lt (by omega)
      rw [hdiv6, Nat.cast_zero, Chebyshev.psi_zero, sub_zero, hU]
      have heq : ∑ m ∈ Icc 1 n, (SInt m : ℝ) * (f m - f (m + 1)) =
          ∑ m ∈ Icc 1 n, (f m - f (m + 1)) := by
        refine Finset.sum_congr rfl fun m hm => ?_
        obtain ⟨hm1, hmn⟩ := Finset.mem_Icc.mp hm
        rw [SInt_eq_one_le_five hm1 (by omega), one_mul]
      rw [heq, htelescope n, hf1, hf_end, sub_zero]
  · rw [hU]
    calc ∑ m ∈ Icc 1 n, (SInt m : ℝ) * (f m - f (m + 1))
        ≤ ∑ m ∈ Icc 1 n, 1 * (f m - f (m + 1)) := by
          refine Finset.sum_le_sum fun m hm => ?_
          exact mul_le_mul_of_nonneg_right (SInt_bounds m).2 (hf_diff m (Finset.mem_Icc.mp hm).1)
      _ = ∑ m ∈ Icc 1 n, (f m - f (m + 1)) := by simp
      _ = f 1 - f (n + 1) := htelescope n
      _ = Chebyshev.psi (n : ℝ) := by rw [hf1, hf_end, sub_zero]

private lemma gFun_step_bounds (k : ℕ) (hk : 1 ≤ k) :
    Real.log (k : ℝ) ≤ gFun ((k + 1 : ℕ) : ℝ) - gFun (k : ℝ) ∧
      gFun ((k + 1 : ℕ) : ℝ) - gFun (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := by
  have hkpos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  have hk1pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hdiv1 : Real.log ((k : ℝ) / ((k : ℝ) + 1)) ≤ (k : ℝ) / ((k : ℝ) + 1) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hkpos hk1pos)
  rw [Real.log_div hkpos.ne' hk1pos.ne'] at hdiv1
  have h1 : 1 ≤ ((k : ℝ) + 1) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) := by
    have hm := mul_le_mul_of_nonneg_left hdiv1 hk1pos.le
    have hc : ((k : ℝ) + 1) * ((k : ℝ) / ((k : ℝ) + 1) - 1) = -1 := by
      field_simp [hk1pos.ne']
      ring
    linarith
  have hdiv2 : Real.log (((k : ℝ) + 1) / (k : ℝ)) ≤ ((k : ℝ) + 1) / (k : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos (div_pos hk1pos hkpos)
  rw [Real.log_div hk1pos.ne' hkpos.ne'] at hdiv2
  have h2 : (k : ℝ) * (Real.log ((k : ℝ) + 1) - Real.log (k : ℝ)) ≤ 1 := by
    have hm := mul_le_mul_of_nonneg_left hdiv2 hkpos.le
    have hc : (k : ℝ) * (((k : ℝ) + 1) / (k : ℝ) - 1) = 1 := by
      field_simp [hkpos.ne']
      ring
    linarith
  unfold gFun
  push_cast
  constructor <;> linarith

private lemma TFun_bounds (n : ℕ) :
    gFun (n : ℝ) ≤ TFun n ∧ TFun n ≤ gFun (n : ℝ) + Real.log ((n : ℝ) + 1) + 1 := by
  have hsum_lo : ∀ N : ℕ, 1 ≤ N → gFun (N : ℝ) + 1 ≤ TFun N := by
    intro N hN
    induction N with
    | zero => omega
    | succ r ihr =>
      cases r with
      | zero => simp [TFun, gFun]
      | succ s =>
        have hs1 : 1 ≤ s + 1 := by omega
        have hst := gFun_step_bounds (s + 1) hs1
        have hTr : TFun (s + 1 + 1) = TFun (s + 1) + Real.log ((s + 1 + 1 : ℕ) : ℝ) := by
          unfold TFun
          rw [Finset.sum_Icc_succ_top (by omega)]
        have hp := ihr hs1
        linarith
  have hsum_hi : ∀ N : ℕ, 1 ≤ N → TFun N ≤ gFun (N : ℝ) + Real.log (N : ℝ) + 1 := by
    intro N hN
    induction N with
    | zero => omega
    | succ r ihr =>
      cases r with
      | zero => simp [TFun, gFun]
      | succ s =>
        have hs1 : 1 ≤ s + 1 := by omega
        have hst := gFun_step_bounds (s + 1) hs1
        have hTr : TFun (s + 1 + 1) = TFun (s + 1) + Real.log ((s + 1 + 1 : ℕ) : ℝ) := by
          unfold TFun
          rw [Finset.sum_Icc_succ_top (by omega)]
        have hp := ihr hs1
        linarith
  cases n with
  | zero =>
    simp [TFun, gFun]
  | succ k =>
    have hlo := hsum_lo (k + 1) (by omega)
    have hhi := hsum_hi (k + 1) (by omega)
    have hlog_le : Real.log ((k + 1 : ℕ) : ℝ) ≤ Real.log (((k + 1 : ℕ) : ℝ) + 1) := by
      apply Real.log_le_log (by positivity)
      linarith
    constructor <;> linarith

private lemma gFun_div_approx (n d : ℕ) (hd : 1 ≤ d) :
    gFun ((n : ℝ) / (d : ℝ)) - Real.log ((n : ℝ) + 1) - 1 ≤ gFun ((n / d : ℕ) : ℝ) ∧
      gFun ((n / d : ℕ) : ℝ) ≤ gFun ((n : ℝ) / (d : ℝ)) + 1 := by
  have hdpos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  set x : ℝ := (n : ℝ) / (d : ℝ)
  set q : ℕ := n / d
  by_cases hnd : d ≤ n
  · have hq1 : 1 ≤ q := Nat.div_pos hnd (by omega)
    have hqpos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
    have hqx : (q : ℝ) ≤ x := Nat.cast_div_le
    have hxq : x < (q : ℝ) + 1 := by
      have hmod : n < d * (q + 1) := by
        have h1 : d * q + n % d = n := Nat.div_add_mod n d
        have h2 := Nat.mod_lt n (by omega : 0 < d)
        rw [Nat.mul_add, mul_one]
        omega
      have hmodR : (n : ℝ) < (d : ℝ) * ((q : ℝ) + 1) := by exact_mod_cast hmod
      exact (div_lt_iff₀ hdpos).mpr (by linarith)
    have hxpos : (0 : ℝ) < x := lt_of_lt_of_le hqpos hqx
    have hq_ge_one : (1 : ℝ) ≤ (q : ℝ) := by exact_mod_cast hq1
    have hlogq_nonneg : 0 ≤ Real.log (q : ℝ) := Real.log_nonneg hq_ge_one
    have hlogx_nonneg : 0 ≤ Real.log x := Real.log_nonneg (le_trans hq_ge_one hqx)
    have hle1 : Real.log ((q : ℝ) / x) ≤ (q : ℝ) / x - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hqpos hxpos)
    rw [Real.log_div hqpos.ne' hxpos.ne'] at hle1
    have hge_g : gFun (q : ℝ) ≤ gFun x := by
      have hm := mul_le_mul_of_nonneg_left hle1 hxpos.le
      have hc : x * ((q : ℝ) / x - 1) = (q : ℝ) - x := by field_simp [hxpos.ne']
      have hxq_log : (q : ℝ) * Real.log (q : ℝ) ≤ x * Real.log (q : ℝ) :=
        mul_le_mul_of_nonneg_right hqx hlogq_nonneg
      unfold gFun
      linarith
    have hle2 : Real.log (x / (q : ℝ)) ≤ x / (q : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hxpos hqpos)
    rw [Real.log_div hxpos.ne' hqpos.ne'] at hle2
    have hdiff_g : gFun x - gFun (q : ℝ) ≤ Real.log x := by
      have hm := mul_le_mul_of_nonneg_left hle2 hqpos.le
      have hc : (q : ℝ) * (x / (q : ℝ) - 1) = x - (q : ℝ) := by field_simp [hqpos.ne']
      have h1 : (x - (q : ℝ)) * Real.log x ≤ 1 * Real.log x :=
        mul_le_mul_of_nonneg_right (by linarith) hlogx_nonneg
      unfold gFun
      linarith
    have hx_le_n1 : x ≤ (n : ℝ) + 1 := by
      have : x ≤ (n : ℝ) := div_le_self (Nat.cast_nonneg n) (by exact_mod_cast hd)
      linarith
    have hlogx_le : Real.log x ≤ Real.log ((n : ℝ) + 1) := Real.log_le_log hxpos hx_le_n1
    constructor <;> linarith
  · have hq0 : q = 0 := Nat.div_eq_of_lt (by omega)
    have hgq : gFun (q : ℝ) = 0 := by simp [hq0, gFun]
    have hx_nonneg : 0 ≤ x := div_nonneg (Nat.cast_nonneg n) hdpos.le
    have hx_lt1 : x < 1 := (div_lt_one hdpos).mpr (by exact_mod_cast (by omega : n < d))
    have hgx_le0 : gFun x ≤ 0 := by
      by_cases hx0 : x = 0
      · simp [hx0, gFun]
      · have hxpos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
        have hlog_neg : Real.log x ≤ 0 := Real.log_nonpos hx_nonneg hx_lt1.le
        unfold gFun
        nlinarith
    have hgx_ge_neg1 : -1 ≤ gFun x := by
      by_cases hx0 : x = 0
      · simp [hx0, gFun]
      · have hxpos : 0 < x := lt_of_le_of_ne hx_nonneg (Ne.symm hx0)
        have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hxpos)
        rw [Real.log_inv] at hinv
        have hm := mul_le_mul_of_nonneg_left hinv hxpos.le
        have hc : x * (x⁻¹ - 1) = 1 - x := by field_simp [hxpos.ne']
        unfold gFun
        linarith
    have hlog_nn : 0 ≤ Real.log ((n : ℝ) + 1) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α := ℝ) n])
    rw [hgq]
    constructor <;> linarith

private lemma gFun_cheb_identity (x : ℝ) (hx : 0 ≤ x) :
    gFun x - gFun (x / 2) - gFun (x / 3) - gFun (x / 5) + gFun (x / 30) = chebA * x := by
  by_cases hx0 : x = 0
  · subst hx0
    simp [gFun]
  · have hxpos : 0 < x := lt_of_le_of_ne hx (Ne.symm hx0)
    unfold gFun chebA
    rw [Real.log_div hxpos.ne' (by norm_num : (2 : ℝ) ≠ 0),
      Real.log_div hxpos.ne' (by norm_num : (3 : ℝ) ≠ 0),
      Real.log_div hxpos.ne' (by norm_num : (5 : ℝ) ≠ 0),
      Real.log_div hxpos.ne' (by norm_num : (30 : ℝ) ≠ 0)]
    ring

private lemma UFun_bounds (n : ℕ) :
    chebA * (n : ℝ) - 5 * Real.log ((n : ℝ) + 1) - 8 ≤ UFun n ∧
      UFun n ≤ chebA * (n : ℝ) + 5 * Real.log ((n : ℝ) + 1) + 7 := by
  have hlog_div : ∀ d : ℕ, 1 ≤ d → Real.log (((n / d : ℕ) : ℝ) + 1) ≤ Real.log ((n : ℝ) + 1) := by
    intro d _
    apply Real.log_le_log (by positivity)
    have : (n / d : ℕ) ≤ n := Nat.div_le_self n d
    have : ((n / d : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast this
    linarith
  have hT1 := TFun_bounds n
  have hT2 := TFun_bounds (n / 2)
  have hT3 := TFun_bounds (n / 3)
  have hT5 := TFun_bounds (n / 5)
  have hT30 := TFun_bounds (n / 30)
  have hg2 := gFun_div_approx n 2 (by decide)
  have hg3 := gFun_div_approx n 3 (by decide)
  have hg5 := gFun_div_approx n 5 (by decide)
  have hg30 := gFun_div_approx n 30 (by decide)
  have hl2 := hlog_div 2 (by decide)
  have hl3 := hlog_div 3 (by decide)
  have hl5 := hlog_div 5 (by decide)
  have hl30 := hlog_div 30 (by decide)
  have hid := gFun_cheb_identity (n : ℝ) (Nat.cast_nonneg n)
  push_cast at hg2 hg3 hg5 hg30
  unfold UFun
  constructor <;> linarith

private lemma psi_lower (n : ℕ) :
    chebA * (n : ℝ) - 5 * Real.log ((n : ℝ) + 1) - 8 ≤ Chebyshev.psi (n : ℝ) := by
  have h1 := (UFun_bounds n).1
  have h2 := (psi_sub_le_UFun_le_psi n).2
  linarith

private lemma log_add_one_le_two_sqrt (n : ℕ) (hn : 1 ≤ n) :
    Real.log ((n : ℝ) + 1) ≤ 2 * Real.sqrt (n : ℝ) := by
  have hnpos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu1 : (1 : ℝ) ≤ Real.sqrt (n : ℝ) := by
    rw [Real.one_le_sqrt]
    exact_mod_cast hn
  have hupos : (0 : ℝ) < Real.sqrt (n : ℝ) := lt_of_lt_of_le zero_lt_one hu1
  have hsq : Real.sqrt (n : ℝ) ^ 2 = (n : ℝ) := Real.sq_sqrt hnpos.le
  have hle : (n : ℝ) + 1 ≤ 2 * Real.sqrt (n : ℝ) ^ 2 := by
    have : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    linarith
  have hlog_le : Real.log ((n : ℝ) + 1) ≤ Real.log (2 * Real.sqrt (n : ℝ) ^ 2) :=
    Real.log_le_log (by positivity) hle
  rw [Real.log_mul (by norm_num) (pow_ne_zero 2 hupos.ne'), Real.log_pow] at hlog_le
  have hlu : Real.log (Real.sqrt (n : ℝ)) ≤ Real.sqrt (n : ℝ) - 1 :=
    Real.log_le_sub_one_of_pos hupos
  have hl2 : Real.log 2 < 1 := lt_trans Real.log_two_lt_d9 (by norm_num)
  push_cast at hlog_le
  linarith

private lemma chebA_bounds : 0.9212 < chebA ∧ chebA < 0.9214 := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    have : (30 : ℝ) = 2 * 3 * 5 := by norm_num
    rw [this, Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num)]
  have h2l := Real.log_two_gt_d9
  have h2u := Real.log_two_lt_d9
  have h3l := Real.log_three_gt_d9
  have h3u := Real.log_three_lt_d9
  have h5l := Real.log_five_gt_d9
  have h5u := Real.log_five_lt_d9
  unfold chebA
  rw [h30]
  constructor <;> linarith

private lemma psi_upper (n : ℕ) :
    Chebyshev.psi (n : ℝ) ≤ (6 / 5 : ℝ) * chebA * (n : ℝ) + 40 * Real.sqrt (n : ℝ) := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    cases n with
    | zero =>
      simp
    | succ k =>
      set m := k + 1
      have hm1 : 1 ≤ m := by omega
      have hdiv_lt : m / 6 < m := Nat.div_lt_self (by omega) (by decide)
      have hih := ih (m / 6) hdiv_lt
      have hstep := (psi_sub_le_UFun_le_psi m).1
      have hUb := (UFun_bounds m).2
      have hApos : 0 ≤ chebA := by linarith [chebA_bounds.1]
      have hdiv_le6 : ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) / 6 := Nat.cast_div_le
      have hdiv_le4 : ((m / 6 : ℕ) : ℝ) ≤ (m : ℝ) / 4 := by
        have hm0 : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
        linarith
      have hsqrt_le : Real.sqrt ((m / 6 : ℕ) : ℝ) ≤ Real.sqrt (m : ℝ) / 2 := by
        calc Real.sqrt ((m / 6 : ℕ) : ℝ)
            ≤ Real.sqrt ((m : ℝ) / 4) := Real.sqrt_le_sqrt hdiv_le4
          _ = Real.sqrt (m : ℝ) / Real.sqrt 4 := Real.sqrt_div (Nat.cast_nonneg m) 4
          _ = Real.sqrt (m : ℝ) / 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hlog_le : Real.log ((m : ℝ) + 1) ≤ 2 * Real.sqrt (m : ℝ) :=
        log_add_one_le_two_sqrt m hm1
      have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (m : ℝ) := by
        rw [Real.one_le_sqrt]
        exact_mod_cast hm1
      have hmulA : (6 / 5 : ℝ) * chebA * ((m / 6 : ℕ) : ℝ) ≤ (1 / 5 : ℝ) * chebA * (m : ℝ) := by
        nlinarith
      linarith

private lemma psi_sub_theta_le_20_sqrt (x : ℝ) (hx : 0 ≤ x) :
    Chebyshev.psi x - Chebyshev.theta x ≤ 20 * Real.sqrt x := by
  by_cases h1 : x ≤ 1
  · rw [Chebyshev.psi_eq_zero_of_le_one h1, Chebyshev.theta_eq_zero_of_le_one h1, sub_self]
    positivity
  · push Not at h1
    have hcp := Chebyshev.psi_sub_theta_le_psi_add_psi_add_psi x
    have hlog4 : Real.log 4 < 2 := by
      rw [Real.log_four_eq]
      linarith [Real.log_two_lt_d9]
    have hpow : ∀ n : ℕ, 2 ≤ n →
        Chebyshev.psi (x ^ (n : ℝ)⁻¹) ≤ (Real.log 4 + 4) * Real.sqrt x := by
      intro n hn
      have h0 : 0 ≤ x ^ (n : ℝ)⁻¹ := Real.rpow_nonneg hx _
      have hle1 := Chebyshev.psi_le_const_mul_self h0
      have hle2 : x ^ (n : ℝ)⁻¹ ≤ Real.sqrt x := by
        rw [Real.sqrt_eq_rpow]
        apply Real.rpow_le_rpow_of_exponent_le h1.le
        rw [one_div]
        exact inv_anti₀ (by norm_num : (0 : ℝ) < 2) (by exact_mod_cast hn)
      have hc0 : 0 ≤ Real.log 4 + 4 := by
        have : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
        linarith
      exact hle1.trans (mul_le_mul_of_nonneg_left hle2 hc0)
    have h2 := hpow 2 (by decide)
    have h3 := hpow 3 (by decide)
    have h5 := hpow 5 (by decide)
    have hsq0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    nlinarith

private lemma theta_diff_le_prime_sum_mul_log (d t : ℕ) (ht : 1 ≤ t) :
    let L := 2 ^ (t + 1) + 2 * d
    let R := 2 ^ (t + 2) + 2 * d
    Chebyshev.theta (R : ℝ) - Chebyshev.theta (L : ℝ) ≤
      ((∑ i ∈ range (2 ^ t), (if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0) : ℤ) : ℝ) *
        Real.log (R : ℝ) := by
  intro L R
  have hLR : L ≤ R := by
    dsimp only [L, R]
    have : 2 ^ (t + 1) ≤ 2 ^ (t + 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have htheta_diff :
      Chebyshev.theta (R : ℝ) - Chebyshev.theta (L : ℝ) =
        ∑ p ∈ (Ioc L R).filter Nat.Prime, Real.log (p : ℝ) := by
    unfold Chebyshev.theta
    rw [Nat.floor_natCast, Nat.floor_natCast]
    have hunion : Ioc 0 R = Ioc 0 L ∪ Ioc L R := (Finset.Ioc_union_Ioc_eq_Ioc (Nat.zero_le L) hLR).symm
    have hdisj : Disjoint (Ioc 0 L) (Ioc L R) := Finset.Ioc_disjoint_Ioc_of_le (le_refl L)
    rw [hunion, Finset.filter_union,
      Finset.sum_union (Finset.disjoint_filter_filter hdisj)]
    ring
  rw [htheta_diff]
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := by dsimp only [R]; positivity
    exact_mod_cast this
  have hle_card :
      ∑ p ∈ (Ioc L R).filter Nat.Prime, Real.log (p : ℝ) ≤
        (((Ioc L R).filter Nat.Prime).card : ℝ) * Real.log (R : ℝ) := by
    rw [← nsmul_eq_mul, ← Finset.sum_const]
    refine Finset.sum_le_sum fun p hp => ?_
    obtain ⟨hpI, hpP⟩ := Finset.mem_filter.mp hp
    have hppos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpP.pos
    have hpR : (p : ℝ) ≤ (R : ℝ) := Nat.cast_le.mpr (Finset.mem_Ioc.mp hpI).2
    exact Real.log_le_log hppos hpR
  have hcard_le :
      ((Ioc L R).filter Nat.Prime).card ≤
        ((range (2 ^ t)).filter (fun i => (2 * (2 ^ t + i + d) + 1).Prime)).card := by
    refine Finset.card_le_card_of_injOn (fun p => (p - 1) / 2 - (2 ^ t + d)) ?_ ?_
    · intro p hp
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc, Finset.mem_range] at hp ⊢
      obtain ⟨⟨hpL, hpR⟩, hpP⟩ := hp
      have hLge4 : 4 ≤ L := by
        dsimp only [L]
        have : 4 ≤ 2 ^ (t + 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hpne2 : p ≠ 2 := by omega
      have hpodd : p % 2 = 1 := by
        rcases hpP.eq_two_or_odd with h2 | hodd
        · exact absurd h2 hpne2
        · exact hodd
      have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
      have hpow2 : 2 ^ (t + 2) = 4 * 2 ^ t := by
        rw [show t + 2 = (t + 1) + 1 by omega, pow_succ', pow_succ']
        ring
      have hrecon : 2 * (2 ^ t + ((p - 1) / 2 - (2 ^ t + d)) + d) + 1 = p := by
        dsimp only [L, R] at hpL hpR
        omega
      refine ⟨?_, ?_⟩
      · dsimp only [L, R] at hpL hpR
        omega
      · rw [hrecon]
        exact hpP
    · intro p1 hp1 p2 hp2 heq
      simp only [Finset.coe_filter, Set.mem_ofPred_eq, Finset.mem_Ioc] at hp1 hp2
      dsimp only at heq
      have hLge4 : 4 ≤ L := by
        dsimp only [L]
        have : 4 ≤ 2 ^ (t + 1) := by
          calc 4 = 2 ^ 2 := by decide
            _ ≤ 2 ^ (t + 1) := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hp1odd : p1 % 2 = 1 := (hp1.2.eq_two_or_odd).resolve_left (by omega)
      have hp2odd : p2 % 2 = 1 := (hp2.2.eq_two_or_odd).resolve_left (by omega)
      have hpow1 : 2 ^ (t + 1) = 2 * 2 ^ t := by rw [pow_succ']
      dsimp only [L] at hp1 hp2
      omega
  have hsum_eq :
      ((∑ i ∈ range (2 ^ t), (if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0) : ℤ) : ℝ) =
        (((range (2 ^ t)).filter (fun i => (2 * (2 ^ t + i + d) + 1).Prime)).card : ℝ) := by
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
    simp
  have hlogR_nn : 0 ≤ Real.log (R : ℝ) := by
    apply Real.log_nonneg
    have : 1 ≤ R := by
      dsimp only [R]
      have := Nat.two_pow_pos (t + 2)
      omega
    exact_mod_cast this
  rw [hsum_eq]
  exact hle_card.trans (mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) hlogR_nn)

theorem main_proof : OMA.R_Dickson_generalized_twin_primes_R2.H1 := by
  intro d
  refine ⟨max 100 (200 * (d + 10)), fun t ht => ?_⟩
  have ht100 : 100 ≤ t := (le_max_left _ _).trans ht
  have htd : 200 * (d + 10) ≤ t := (le_max_right _ _).trans ht
  set N : ℕ := 2 ^ (t + 1)
  set L : ℕ := N + 2 * d
  set R : ℕ := 2 * N + 2 * d
  have h2t_gt : t < 2 ^ t := Nat.lt_two_pow_self
  have hN_eq : N = 2 * 2 ^ t := by dsimp only [N]; rw [pow_succ']
  have hN_ge_d : 400 * (d + 10) ≤ N := by omega
  have hN_ge_100 : 2 ^ 100 ≤ N := by
    dsimp only [N]
    exact Nat.pow_le_pow_right (by decide) (by omega)
  have hL_le : L ≤ 2 * N := by dsimp only [L]; omega
  have hR_le : R ≤ 4 * N := by dsimp only [R]; omega
  have hR_le_pow : R ≤ 2 ^ (t + 3) := by
    have : 4 * N = 2 ^ (t + 3) := by
      dsimp only [N]
      rw [show t + 3 = (t + 1) + 2 by omega, pow_add]
      ring
    omega
  have hNpos : (0 : ℝ) < (N : ℝ) := by
    have : 0 < N := by dsimp only [N]; positivity
    exact_mod_cast this
  have hRpos : (0 : ℝ) < (R : ℝ) := by
    have : 0 < R := by dsimp only [R]; positivity
    exact_mod_cast this
  have hR_ge1 : 1 ≤ R := by dsimp only [R]; omega
  have hsqrtN_ge : (2 : ℝ) ^ 50 ≤ Real.sqrt (N : ℝ) := by
    have h1 : ((2 : ℝ) ^ 50) ^ 2 ≤ (N : ℝ) := by
      have : (2 : ℝ) ^ 100 ≤ (N : ℝ) := by exact_mod_cast hN_ge_100
      linarith [show ((2 : ℝ) ^ 50) ^ 2 = (2 : ℝ) ^ 100 by norm_num]
    calc (2 : ℝ) ^ 50 = Real.sqrt (((2 : ℝ) ^ 50) ^ 2) := (Real.sqrt_sq (by positivity)).symm
      _ ≤ Real.sqrt (N : ℝ) := Real.sqrt_le_sqrt h1
  have hsqrtN_big : (14000 : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have : (14000 : ℝ) ≤ (2 : ℝ) ^ 50 := by norm_num
    exact this.trans hsqrtN_ge
  have h140_sqrt : 140 * Real.sqrt (N : ℝ) ≤ (N : ℝ) / 100 := by
    have hsq : Real.sqrt (N : ℝ) * Real.sqrt (N : ℝ) = (N : ℝ) := Real.mul_self_sqrt hNpos.le
    have hmul := mul_le_mul_of_nonneg_right hsqrtN_big (Real.sqrt_nonneg (N : ℝ))
    linarith
  have hsqrtL_le : Real.sqrt (L : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hle : (L : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast (show L ≤ 4 * N by omega)
    calc Real.sqrt (L : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) (N : ℝ)
      _ = 2 * Real.sqrt (N : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsqrtR_le : Real.sqrt (R : ℝ) ≤ 2 * Real.sqrt (N : ℝ) := by
    have hle : (R : ℝ) ≤ 4 * (N : ℝ) := by exact_mod_cast hR_le
    calc Real.sqrt (R : ℝ) ≤ Real.sqrt (4 * (N : ℝ)) := Real.sqrt_le_sqrt hle
      _ = Real.sqrt 4 * Real.sqrt (N : ℝ) := Real.sqrt_mul (by norm_num) (N : ℝ)
      _ = 2 * Real.sqrt (N : ℝ) := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hlogR1_le : Real.log ((R : ℝ) + 1) ≤ 4 * Real.sqrt (N : ℝ) := by
    have h1 := log_add_one_le_two_sqrt R hR_ge1
    linarith
  have hpsiR := psi_lower R
  have hpsiL := psi_upper L
  have hdiff_R := psi_sub_theta_le_20_sqrt (R : ℝ) (Nat.cast_nonneg R)
  have hthetaL := Chebyshev.theta_le_psi (L : ℝ)
  have hA := chebA_bounds
  have hd_le : (d : ℝ) + 8 ≤ (N : ℝ) / 100 := by
    have h1 : 400 * ((d : ℝ) + 10) ≤ (N : ℝ) := by exact_mod_cast hN_ge_d
    linarith
  have hR_cast : (R : ℝ) = 2 * (N : ℝ) + 2 * (d : ℝ) := by dsimp only [R]; push_cast; ring
  have hL_cast : (L : ℝ) = (N : ℝ) + 2 * (d : ℝ) := by dsimp only [L]; push_cast; ring
  have hAd_le : (2 / 5 : ℝ) * chebA * (d : ℝ) ≤ (d : ℝ) := by
    have hd0 : (0 : ℝ) ≤ (d : ℝ) := Nat.cast_nonneg d
    calc (2 / 5 : ℝ) * chebA * (d : ℝ) ≤ 1 * (d : ℝ) :=
          mul_le_mul_of_nonneg_right (by linarith [hA.2]) hd0
      _ = (d : ℝ) := one_mul _
  have htheta_lower : (0.7169 : ℝ) * (N : ℝ) < Chebyshev.theta (R : ℝ) - Chebyshev.theta (L : ℝ) := by
    have hpsiR' : chebA * (2 * (N : ℝ) + 2 * (d : ℝ)) - 5 * Real.log ((R : ℝ) + 1) - 8 ≤
        Chebyshev.psi (R : ℝ) := by
      rwa [← hR_cast]
    have hpsiL' : Chebyshev.psi (L : ℝ) ≤
        (6 / 5 : ℝ) * chebA * ((N : ℝ) + 2 * (d : ℝ)) + 40 * Real.sqrt (L : ℝ) := by
      rwa [← hL_cast]
    have hAN : (0.7369 : ℝ) * (N : ℝ) < (4 / 5 : ℝ) * chebA * (N : ℝ) :=
      mul_lt_mul_of_pos_right (by linarith [hA.1]) hNpos
    linarith only [hpsiR', hpsiL', hdiff_R, hthetaL, hsqrtL_le, hsqrtR_le,
      hlogR1_le, h140_sqrt, hd_le, hAd_le, hAN]
  have hlogR_le : Real.log (R : ℝ) ≤ ((t : ℝ) + 3) * Real.log 2 := by
    have h1 : Real.log (R : ℝ) ≤ Real.log ((2 : ℝ) ^ (t + 3)) :=
      Real.log_le_log hRpos (by exact_mod_cast hR_le_pow)
    rw [Real.log_pow] at h1
    push_cast at h1
    exact h1
  set P : ℤ := ∑ i ∈ range (2 ^ t), (if (2 * (2 ^ t + i + d) + 1).Prime then (1 : ℤ) else 0)
  have hP_nonneg : (0 : ℝ) ≤ (P : ℝ) := by
    have hP0 : (0 : ℤ) ≤ P := Finset.sum_nonneg fun i _ => by split_ifs <;> norm_num
    exact_mod_cast hP0
  have hR_eq : R = 2 ^ (t + 2) + 2 * d := by
    have hpow : 2 ^ (t + 2) = 2 * 2 ^ (t + 1) := by
      rw [show t + 2 = (t + 1) + 1 by omega, pow_succ']
    dsimp only [R, N]
    omega
  have hL_eq : L = 2 ^ (t + 1) + 2 * d := rfl
  have htheta_upper : Chebyshev.theta (R : ℝ) - Chebyshev.theta (L : ℝ) ≤
      (P : ℝ) * (((t : ℝ) + 3) * Real.log 2) := by
    have h1 := theta_diff_le_prime_sum_mul_log d t (by omega)
    dsimp only at h1
    rw [← hR_eq, ← hL_eq] at h1
    exact h1.trans (mul_le_mul_of_nonneg_left hlogR_le hP_nonneg)
  have ht_pos : (0 : ℝ) < (t : ℝ) := Nat.cast_pos.mpr (by omega)
  have ht3_pos : (0 : ℝ) < (t : ℝ) + 3 := by linarith
  have hlog2_pos : (0 : ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  have hratio : ((t : ℝ) + 3) / (t : ℝ) * Real.log 2 * (N : ℝ) < (0.7169 : ℝ) * (N : ℝ) := by
    have ht100R : (100 : ℝ) ≤ (t : ℝ) := by exact_mod_cast ht100
    have hfrac : ((t : ℝ) + 3) / (t : ℝ) ≤ 103 / 100 := by
      rw [div_le_iff₀ ht_pos]
      linarith
    have hmul : ((t : ℝ) + 3) / (t : ℝ) * Real.log 2 < 0.7169 := by
      calc ((t : ℝ) + 3) / (t : ℝ) * Real.log 2
          ≤ (103 / 100 : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hfrac hlog2_pos.le
        _ < 0.7169 := by linarith [Real.log_two_lt_d9]
    exact mul_lt_mul_of_pos_right hmul hNpos
  have hP_bound : ((t : ℝ) + 3) / (t : ℝ) * Real.log 2 * (N : ℝ) <
      (P : ℝ) * (((t : ℝ) + 3) * Real.log 2) :=
    lt_trans hratio (lt_of_lt_of_le htheta_lower htheta_upper)
  have hfactor_pos : (0 : ℝ) < ((t : ℝ) + 3) * Real.log 2 := mul_pos ht3_pos hlog2_pos
  have hreal : (N : ℝ) < (t : ℝ) * (P : ℝ) := by
    have hrew : ((t : ℝ) + 3) / (t : ℝ) * Real.log 2 * (N : ℝ) =
        ((N : ℝ) / (t : ℝ)) * (((t : ℝ) + 3) * Real.log 2) := by ring
    rw [hrew] at hP_bound
    have hdiv : (N : ℝ) / (t : ℝ) < (P : ℝ) := lt_of_mul_lt_mul_right hP_bound hfactor_pos.le
    simpa [mul_comm] using (div_lt_iff₀ ht_pos).mp hdiv
  have hN_cast : (N : ℝ) = 2 * (2 : ℝ) ^ t := by
    rw [hN_eq]
    push_cast
    ring
  rw [hN_cast] at hreal
  exact_mod_cast hreal

end DicksonR2H1Proof

theorem OMA.solution : OMA.R_Dickson_generalized_twin_primes_R2.H1 :=
  DicksonR2H1Proof.main_proof
