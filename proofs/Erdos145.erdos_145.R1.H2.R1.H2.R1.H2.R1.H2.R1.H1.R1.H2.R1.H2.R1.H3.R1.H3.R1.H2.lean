import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of the critical-strip diagonal quadratic count bound H2 with exponent 301/500
via a 4x4 approximate determinant method in (a*v, a*u, b*v, b*u), 1D polar-slope convexity
and Jarnik parallelogram lattice counting O((UV/M)^(1/3)) for non-cube binary cubic curves,
Pell-box bounds for degenerate bilinear forms, and exact divisibility/spacing for
perfect-cube forms (both small-slope p <= Q and large-slope p > Q). -/

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2
open Finset
open scoped BigOperators

/-! Section 1: Elementary arithmetic, log, harmonic, and divisor bounds -/

private def P0 : ℕ := 2 ^ 6000
private def X0 : ℕ := 2 ^ 300000

private lemma one_le_X0 : 1 ≤ X0 := by
  dsimp [X0]; exact Nat.one_le_pow 300000 2 (by norm_num)

private lemma two_pow_le_X0 (k : ℕ) (hk : k ≤ 300000) : 2 ^ k ≤ X0 := by
  dsimp [X0]; exact Nat.pow_le_pow_right (by norm_num) hk

private lemma two_pow_le_X0_sq (k : ℕ) (hk : k ≤ 600000) : 2 ^ k ≤ X0 ^ 2 := by
  dsimp [X0]; rw [← pow_mul]; exact Nat.pow_le_pow_right (by norm_num) hk

private lemma nat_linear_le_two_pow (q : ℕ) (hq : 25 ≤ q) : 12000 * (q + 1) ≤ 2 ^ q := by
  induction q, hq using Nat.le_induction with
  | base => norm_num
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1) = 2 * 2 ^ m := by ring
    omega

private lemma pow_le_two_pow_of_ge (e : ℕ) (he : 150000 ≤ e) : (e + 1) ^ 6000 ≤ 2 ^ e := by
  have h1 : e + 1 ≤ 2 ^ (e / 6000) := by
    have hq : 25 ≤ e / 6000 := by omega
    have hlin := nat_linear_le_two_pow (e / 6000) hq
    omega
  calc
    (e + 1) ^ 6000 ≤ (2 ^ (e / 6000)) ^ 6000 := Nat.pow_le_pow_left h1 6000
    _ = 2 ^ (e / 6000 * 6000) := by rw [← pow_mul]
    _ ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (Nat.div_mul_le_self e 6000)


private lemma log2_pow6000_le (X : ℕ) (hX : X0 ≤ X) : (Nat.log 2 X + 1) ^ 6000 ≤ X := by
  set k := Nat.log 2 X
  have h150 : 2 ^ 150000 ≤ X := le_trans (two_pow_le_X0 150000 (by norm_num)) hX
  have hk : 150000 ≤ k := by
    have h := Nat.log_mono_right (b := 2) h150
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at h
  have h1 : (k + 1) ^ 6000 ≤ 2 ^ k := pow_le_two_pow_of_ge k hk
  have hX1 : 1 ≤ X := le_trans one_le_X0 hX
  have h2 : 2 ^ k ≤ X := Nat.pow_log_le_self 2 (by omega)
  exact le_trans h1 h2

private lemma succ_le_two_pow (e : ℕ) : e + 1 ≤ 2 ^ e := by
  induction e with
  | zero => norm_num
  | succ n ih =>
    have hpow : 2 ^ (n + 1) = 2 * 2 ^ n := by ring
    omega

private lemma prime_factor_tau_bound (p e : ℕ) (hp : p.Prime) :
    (e + 1) ^ 6000 ≤ (if p < P0 then 150001 ^ 6000 else 1) * p ^ e := by
  split_ifs with hlt
  · by_cases he : e ≤ 150000
    · have h1 : (e + 1) ^ 6000 ≤ 150001 ^ 6000 := Nat.pow_le_pow_left (by omega) 6000
      have h2 : 1 ≤ p ^ e := Nat.one_le_pow e p hp.pos
      calc
        (e + 1) ^ 6000 ≤ 150001 ^ 6000 := h1
        _ = 150001 ^ 6000 * 1 := (Nat.mul_one (150001 ^ 6000)).symm
        _ ≤ 150001 ^ 6000 * p ^ e := Nat.mul_le_mul_left _ h2
    · have hge : 150000 ≤ e := by omega
      have h1 : (e + 1) ^ 6000 ≤ 2 ^ e := pow_le_two_pow_of_ge e hge
      have h2 : 2 ^ e ≤ p ^ e := Nat.pow_le_pow_left hp.two_le e
      have h3 : 1 ≤ 150001 ^ 6000 := Nat.one_le_pow 6000 150001 (by norm_num)
      calc
        (e + 1) ^ 6000 ≤ p ^ e := le_trans h1 h2
        _ = 1 * p ^ e := (Nat.one_mul (p ^ e)).symm
        _ ≤ 150001 ^ 6000 * p ^ e := Nat.mul_le_mul_right _ h3
  · rw [one_mul]
    have hge : 2 ^ 6000 ≤ p := Nat.le_of_not_lt hlt
    have h1 : (e + 1) ^ 6000 ≤ (2 ^ e) ^ 6000 := Nat.pow_le_pow_left (succ_le_two_pow e) 6000
    have h2 : (2 ^ e) ^ 6000 = (2 ^ 6000) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h3 : (2 ^ 6000) ^ e ≤ p ^ e := Nat.pow_le_pow_left hge e
    calc
      (e + 1) ^ 6000 ≤ (2 ^ e) ^ 6000 := h1
      _ = (2 ^ 6000) ^ e := h2
      _ ≤ p ^ e := h3

private lemma card_divisors_eq_prod_primeFactors (N : ℕ) (hN : N ≠ 0) :
    N.divisors.card = ∏ p ∈ N.primeFactors, (N.factorization p + 1) := by
  rw [Nat.card_divisors hN]

private lemma divisor_pow6000_le :
    ∃ Cdiv : ℕ, 1 ≤ Cdiv ∧ ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N := by
  let Cdiv : ℕ := ∏ p ∈ range P0, 150001 ^ 6000
  have hCpos : 1 ≤ Cdiv := by
    dsimp [Cdiv]
    exact Finset.one_le_prod' fun _ _ => Nat.one_le_pow 6000 150001 (by norm_num)
  refine ⟨Cdiv, hCpos, ?_⟩
  intro N hN
  have hN0 : N ≠ 0 := by omega
  rw [card_divisors_eq_prod_primeFactors N hN0, ← Finset.prod_pow]
  have hstep :
      ∏ p ∈ N.primeFactors, (N.factorization p + 1) ^ 6000 ≤
        ∏ p ∈ N.primeFactors, ((if p < P0 then 150001 ^ 6000 else 1) * p ^ N.factorization p) := by
    apply Finset.prod_le_prod'
    intro p hp
    exact prime_factor_tau_bound p (N.factorization p) (Nat.prime_of_mem_primeFactors hp)
  rw [Finset.prod_mul_distrib] at hstep
  have hfac : ∏ p ∈ N.primeFactors, p ^ N.factorization p = N :=
    Nat.factorization_prod_pow_eq_self hN0
  rw [hfac] at hstep
  have hsmall :
      ∏ p ∈ N.primeFactors, (if p < P0 then 150001 ^ 6000 else 1) ≤ Cdiv := by
    have h1 :
        ∏ p ∈ N.primeFactors, (if p < P0 then 150001 ^ 6000 else 1) =
          ∏ p ∈ N.primeFactors.filter (· < P0), 150001 ^ 6000 := by
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one]
    rw [h1]
    dsimp [Cdiv]
    apply Finset.prod_le_prod_of_subset_of_one_le'
    · intro p hp
      exact mem_range.mpr (mem_filter.mp hp).2
    · intro p _ _
      exact Nat.one_le_pow 6000 150001 (by norm_num)
  exact le_trans hstep (Nat.mul_le_mul_right N hsmall)

private lemma harmonic_sum_le_pow (k : ℕ) :
    ∑ p ∈ Icc (1 : ℕ) (2 ^ k), (1 : ℝ) / (p : ℝ) ≤ (k : ℝ) + 1 := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hsplit : Icc (1 : ℕ) (2 ^ (m + 1)) = Icc (1 : ℕ) (2 ^ m) ∪ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ) := by
      ext p
      simp only [mem_Icc, mem_union, mem_Ioc]
      have hpow : 2 ^ m ≤ 2 ^ (m + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
      have hpos : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by norm_num)
      omega
    have hdisj : Disjoint (Icc (1 : ℕ) (2 ^ m)) (Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [mem_Icc, mem_Ioc] at hp1 hp2
      omega
    rw [hsplit, Finset.sum_union hdisj]
    have htail : ∑ p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (p : ℝ) ≤ 1 := by
      have hle : ∀ p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (p : ℝ) ≤ (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := by
        intro p hp
        have hlt : 2 ^ m < p := (mem_Ioc.mp hp).1
        have hpos : (0 : ℝ) < ((2 ^ m : ℕ) : ℝ) := by positivity
        have hleR : ((2 ^ m : ℕ) : ℝ) ≤ (p : ℝ) := by exact_mod_cast le_of_lt hlt
        exact one_div_le_one_div_of_le hpos hleR
      calc
        ∑ p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / (p : ℝ)
          ≤ ∑ _p ∈ Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ), (1 : ℝ) / ((2 ^ m : ℕ) : ℝ) := sum_le_sum hle
        _ = ((Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card : ℝ) * ((1 : ℝ) / ((2 ^ m : ℕ) : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
        _ = 1 := by
            have hcard : (Ioc (2 ^ m : ℕ) (2 ^ (m + 1) : ℕ)).card = 2 ^ m := by
              rw [Nat.card_Ioc, pow_succ]
              omega
            rw [hcard]
            have hne : ((2 ^ m : ℕ) : ℝ) ≠ 0 := by positivity
            field_simp [hne]
    push_cast
    linarith

private lemma harmonic_sum_le (Q : ℕ) (hQ : 1 ≤ Q) :
    ∑ p ∈ Icc (1 : ℕ) Q, (1 : ℝ) / (p : ℝ) ≤ (Nat.log 2 Q : ℝ) + 2 := by
  have hsub : Icc (1 : ℕ) Q ⊆ Icc (1 : ℕ) (2 ^ (Nat.log 2 Q + 1)) := by
    intro p hp
    simp only [mem_Icc] at hp ⊢
    have hlt := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) Q
    omega
  have h1 : ∑ p ∈ Icc (1 : ℕ) Q, (1 : ℝ) / (p : ℝ) ≤
      ∑ p ∈ Icc (1 : ℕ) (2 ^ (Nat.log 2 Q + 1)), (1 : ℝ) / (p : ℝ) :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
  have h2 := harmonic_sum_le_pow (Nat.log 2 Q + 1)
  push_cast at h2
  linarith

/-! Section 2: Pell-box bound (for fixed (a, b)) -/

private lemma pell_box_no_pair {a b U V h u₁ v₁ u₂ v₂ : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h)
    (hu₁_lo : U ≤ u₁) (hu₂_hi : u₂ < 2 * U)
    (hv₁_lo : V ≤ v₁) (hv₂_hi : v₂ < 2 * V)
    (heq₁ : a * u₁ ^ 2 = b * v₁ ^ 2 + h)
    (heq₂ : a * u₂ ^ 2 = b * v₂ ^ 2 + h)
    (hlt : u₁ < u₂)
    (hmod_u : u₁ % h = u₂ % h)
    (hmod_v : v₁ % h = v₂ % h) : False := by
  have hv_lt : v₁ < v₂ := by
    have hsq : b * v₁ ^ 2 < b * v₂ ^ 2 := by
      have : u₁ ^ 2 < u₂ ^ 2 := Nat.pow_lt_pow_left hlt (by norm_num)
      have hmul : a * u₁ ^ 2 < a * u₂ ^ 2 := Nat.mul_lt_mul_of_pos_left this (by omega)
      omega
    have hvsq : v₁ ^ 2 < v₂ ^ 2 := lt_of_mul_lt_mul_left hsq (Nat.zero_le b)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hvsq
  have hcross_lt : u₂ * v₁ < u₁ * v₂ := by
    have hdiff : a * (u₂ * v₁) ^ 2 < a * (u₁ * v₂) ^ 2 := by
      have h1 : a * (u₁ * v₂) ^ 2 = (a * u₁ ^ 2) * v₂ ^ 2 := by ring
      have h2 : a * (u₂ * v₁) ^ 2 = (a * u₂ ^ 2) * v₁ ^ 2 := by ring
      rw [h1, h2, heq₁, heq₂]
      have hvsq : v₁ ^ 2 < v₂ ^ 2 := Nat.pow_lt_pow_left hv_lt (by norm_num)
      have hmul : h * v₁ ^ 2 < h * v₂ ^ 2 := Nat.mul_lt_mul_of_pos_left hvsq (by omega)
      have hring1 : (b * v₁ ^ 2 + h) * v₂ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₂ ^ 2 := by ring
      have hring2 : (b * v₂ ^ 2 + h) * v₁ ^ 2 = b * v₁ ^ 2 * v₂ ^ 2 + h * v₁ ^ 2 := by ring
      omega
    have hsq : (u₂ * v₁) ^ 2 < (u₁ * v₂) ^ 2 := lt_of_mul_lt_mul_left hdiff (Nat.zero_le a)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdiag_lt : b * v₁ * v₂ < a * u₁ * u₂ := by
    have hsq : (b * v₁ * v₂) ^ 2 < (a * u₁ * u₂) ^ 2 := by
      have h1 : (a * u₁ * u₂) ^ 2 = (a * u₁ ^ 2) * (a * u₂ ^ 2) := by ring
      have h2 : (b * v₁ * v₂) ^ 2 = (b * v₁ ^ 2) * (b * v₂ ^ 2) := by ring
      rw [h1, h2, heq₁, heq₂]
      exact Nat.mul_lt_mul_of_lt_of_lt (by omega) (by omega)
    exact (Nat.pow_lt_pow_iff_left (by norm_num : 2 ≠ 0)).mp hsq
  have hdu : h ∣ u₂ - u₁ := by
    refine ⟨u₂ / h - u₁ / h, ?_⟩
    have h1 := Nat.div_add_mod u₁ h
    have h2 := Nat.div_add_mod u₂ h
    have hle : u₁ / h ≤ u₂ / h := Nat.div_le_div_right (le_of_lt hlt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hdv : h ∣ v₂ - v₁ := by
    refine ⟨v₂ / h - v₁ / h, ?_⟩
    have h1 := Nat.div_add_mod v₁ h
    have h2 := Nat.div_add_mod v₂ h
    have hle : v₁ / h ≤ v₂ / h := Nat.div_le_div_right (le_of_lt hv_lt)
    rw [Nat.mul_sub_left_distrib]
    omega
  have hY_dvd : (h : ℤ) ∣ (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
    have hrew : (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ =
        (u₁ : ℤ) * ((v₂ - v₁ : ℕ) : ℤ) - ((u₂ - u₁ : ℕ) : ℤ) * v₁ := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      rw [hv, hu]; ring
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_mul_of_dvd_right hdvZ _) (dvd_mul_of_dvd_left hduZ _)
  have hX_dvd : (h : ℤ) ∣ (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
    have hrew : (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ =
        (a : ℤ) * u₁ * ((u₂ - u₁ : ℕ) : ℤ) + (h : ℤ) - (b : ℤ) * v₁ * ((v₂ - v₁ : ℕ) : ℤ) := by
      have hv : ((v₂ - v₁ : ℕ) : ℤ) = (v₂ : ℤ) - (v₁ : ℤ) := by omega
      have hu : ((u₂ - u₁ : ℕ) : ℤ) = (u₂ : ℤ) - (u₁ : ℤ) := by omega
      have he1 : (a : ℤ) * (u₁ : ℤ) ^ 2 = (b : ℤ) * (v₁ : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast heq₁
      rw [hv, hu]; linarith [he1]
    rw [hrew]
    have hduZ : (h : ℤ) ∣ ((u₂ - u₁ : ℕ) : ℤ) := by exact_mod_cast hdu
    have hdvZ : (h : ℤ) ∣ ((v₂ - v₁ : ℕ) : ℤ) := by exact_mod_cast hdv
    exact dvd_sub (dvd_add (dvd_mul_of_dvd_right hduZ _) (dvd_refl _)) (dvd_mul_of_dvd_right hdvZ _)
  rcases hX_dvd with ⟨X₀, hX₀⟩
  rcases hY_dvd with ⟨Y₀, hY₀⟩
  have hX₀_pos : 1 ≤ X₀ := by
    have hpos : (0 : ℤ) < (a : ℤ) * u₁ * u₂ - (b : ℤ) * v₁ * v₂ := by
      have : (b : ℤ) * v₁ * v₂ < (a : ℤ) * u₁ * u₂ := by exact_mod_cast hdiag_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < X₀ := by nlinarith only [hpos, hh_pos, hX₀]
    omega
  have hY₀_pos : 1 ≤ Y₀ := by
    have hpos : (0 : ℤ) < (u₁ : ℤ) * v₂ - (u₂ : ℤ) * v₁ := by
      have : (u₂ : ℤ) * v₁ < (u₁ : ℤ) * v₂ := by exact_mod_cast hcross_lt
      linarith only [this]
    have hh_pos : (0 : ℤ) < (h : ℤ) := by exact_mod_cast (show 0 < h by omega)
    have hgt : (0 : ℤ) < Y₀ := by nlinarith only [hpos, hh_pos, hY₀]
    omega
  set sa : ℝ := Real.sqrt (a : ℝ)
  set sb : ℝ := Real.sqrt (b : ℝ)
  have hsa_sq : sa ^ 2 = (a : ℝ) := Real.sq_sqrt (Nat.cast_nonneg a)
  have hsb_sq : sb ^ 2 = (b : ℝ) := Real.sq_sqrt (Nat.cast_nonneg b)
  have hsa_ge1 : (1 : ℝ) ≤ sa := by
    have haR : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    simpa [sa] using Real.sqrt_le_sqrt haR
  have hsb_ge1 : (1 : ℝ) ≤ sb := by
    have hbR : (1 : ℝ) ≤ (b : ℝ) := by exact_mod_cast hb
    simpa [sb] using Real.sqrt_le_sqrt hbR
  have hX₀R : (a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) = (h : ℝ) * (X₀ : ℝ) := by
    exact_mod_cast hX₀
  have hY₀R : (u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ) = (h : ℝ) * (Y₀ : ℝ) := by
    exact_mod_cast hY₀
  have heq₁R : (a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2 = (h : ℝ) := by
    have : (a : ℝ) * (u₁ : ℝ) ^ 2 = (b : ℝ) * (v₁ : ℝ) ^ 2 + (h : ℝ) := by exact_mod_cast heq₁
    linarith
  have hid :
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb)) =
        (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
    have hexp :
        ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
          ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) =
        ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) *
          ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by
      calc
        ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
          ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
          ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb)
          = ((sa ^ 2) * (u₁ : ℝ) * (u₂ : ℝ) - (sb ^ 2) * (v₁ : ℝ) * (v₂ : ℝ) +
              ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
              ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by rw [hsa_sq, hsb_sq]
        _ = ((sa ^ 2) * (u₁ : ℝ) ^ 2 - (sb ^ 2) * (v₁ : ℝ) ^ 2) *
              ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by ring
        _ = ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) *
              ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by rw [hsa_sq, hsb_sq]
    calc
      (h : ℝ) * (((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb))
        = ((h : ℝ) * (X₀ : ℝ) + ((h : ℝ) * (Y₀ : ℝ)) * (sa * sb)) *
            ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by ring
      _ = ((a : ℝ) * (u₁ : ℝ) * (u₂ : ℝ) - (b : ℝ) * (v₁ : ℝ) * (v₂ : ℝ) +
            ((u₁ : ℝ) * (v₂ : ℝ) - (u₂ : ℝ) * (v₁ : ℝ)) * (sa * sb)) *
            ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by rw [← hX₀R, ← hY₀R]
      _ = ((a : ℝ) * (u₁ : ℝ) ^ 2 - (b : ℝ) * (v₁ : ℝ) ^ 2) *
            ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := hexp
      _ = (h : ℝ) * ((u₂ : ℝ) * sa + (v₂ : ℝ) * sb) := by rw [heq₁R]
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hprod_eq :
      ((X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb)) * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) =
        (u₂ : ℝ) * sa + (v₂ : ℝ) * sb :=
    mul_left_cancel₀ hhR.ne' hid
  have hunit_ge2 : (2 : ℝ) ≤ (X₀ : ℝ) + (Y₀ : ℝ) * (sa * sb) := by
    have hX1 : (1 : ℝ) ≤ (X₀ : ℝ) := by exact_mod_cast hX₀_pos
    have hY1 : (1 : ℝ) ≤ (Y₀ : ℝ) := by exact_mod_cast hY₀_pos
    have hss : (1 : ℝ) ≤ sa * sb := by nlinarith
    nlinarith
  have hsum_pos : (0 : ℝ) < (u₁ : ℝ) * sa + (v₁ : ℝ) * sb := by
    have : (0 : ℝ) < (u₁ : ℝ) := by exact_mod_cast (show 0 < u₁ by omega)
    have : (0 : ℝ) < (v₁ : ℝ) := by exact_mod_cast (show 0 < v₁ by omega)
    nlinarith
  have hlt2 : (u₂ : ℝ) * sa + (v₂ : ℝ) * sb < 2 * ((u₁ : ℝ) * sa + (v₁ : ℝ) * sb) := by
    have hu2 : (u₂ : ℝ) < 2 * (u₁ : ℝ) := by exact_mod_cast (show u₂ < 2 * u₁ by omega)
    have hv2 : (v₂ : ℝ) < 2 * (v₁ : ℝ) := by exact_mod_cast (show v₂ < 2 * v₁ by omega)
    nlinarith
  nlinarith

private lemma card_fixed_ab_le {U V h a b : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT : ∀ t ∈ T, t.1.1 = a ∧ t.1.2 = b ∧
      U ≤ t.2.1 ∧ t.2.1 < 2 * U ∧ V ≤ t.2.2 ∧ t.2.2 < 2 * V ∧
      t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h) :
    T.card ≤ h ^ 2 := by
  let f : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ × ℕ := fun t => (t.2.1 % h, t.2.2 % h)
  have hmaps : ∀ t ∈ T, f t ∈ (range h) ×ˢ (range h) := by
    intro t _
    exact mem_product.mpr ⟨mem_range.mpr (Nat.mod_lt _ (by omega)),
      mem_range.mpr (Nat.mod_lt _ (by omega))⟩
  have hinj : Set.InjOn f T := by
    intro t₁ ht₁ t₂ ht₂ hfeq
    rcases hT t₁ ht₁ with ⟨ha₁, hb₁, hu₁_lo, hu₁_hi, hv₁_lo, hv₁_hi, heq₁⟩
    rcases hT t₂ ht₂ with ⟨ha₂, hb₂, hu₂_lo, hu₂_hi, hv₂_lo, hv₂_hi, heq₂⟩
    rw [ha₁, hb₁] at heq₁
    rw [ha₂, hb₂] at heq₂
    have hmu : t₁.2.1 % h = t₂.2.1 % h := congrArg Prod.fst hfeq
    have hmv : t₁.2.2 % h = t₂.2.2 % h := congrArg Prod.snd hfeq
    have hu_eq : t₁.2.1 = t₂.2.1 := by
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact pell_box_no_pair ha hb hh hu₁_lo hu₂_hi hv₁_lo hv₂_hi heq₁ heq₂ hlt hmu hmv
      · exact pell_box_no_pair ha hb hh hu₂_lo hu₁_hi hv₂_lo hv₁_hi heq₂ heq₁ hgt hmu.symm hmv.symm
    have hv_eq : t₁.2.2 = t₂.2.2 := by
      have hsq : b * t₁.2.2 ^ 2 = b * t₂.2.2 ^ 2 := by
        rw [hu_eq] at heq₁; omega
      have hvsq : t₁.2.2 ^ 2 = t₂.2.2 ^ 2 := Nat.eq_of_mul_eq_mul_left (by omega) hsq
      nlinarith
    ext
    · omega
    · omega
    · exact hu_eq
    · exact hv_eq
  calc
    T.card ≤ ((range h) ×ˢ (range h)).card := Finset.card_le_card_of_injOn f hmaps hinj
    _ = h ^ 2 := by rw [card_product, card_range]; ring

/-! Section 3: Explicit 3x3 and 4x4 determinants and orthogonal vector -/

private def det3Z (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℤ) : ℤ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

private def det4Z (r1 r2 r3 r4 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
  -r4.1 * det3Z r1.2.1 r1.2.2.1 r1.2.2.2 r2.2.1 r2.2.2.1 r2.2.2.2 r3.2.1 r3.2.2.1 r3.2.2.2 +
  r4.2.1 * det3Z r1.1 r1.2.2.1 r1.2.2.2 r2.1 r2.2.2.1 r2.2.2.2 r3.1 r3.2.2.1 r3.2.2.2 -
  r4.2.2.1 * det3Z r1.1 r1.2.1 r1.2.2.2 r2.1 r2.2.1 r2.2.2.2 r3.1 r3.2.1 r3.2.2.2 +
  r4.2.2.2 * det3Z r1.1 r1.2.1 r1.2.2.1 r2.1 r2.2.1 r2.2.2.1 r3.1 r3.2.1 r3.2.2.1

private def det3R (a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℝ) : ℝ :=
  a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1) + a3 * (b1 * c2 - b2 * c1)

private def det4R (r1 r2 r3 r4 : ℝ × ℝ × ℝ × ℝ) : ℝ :=
  -r4.1 * det3R r1.2.1 r1.2.2.1 r1.2.2.2 r2.2.1 r2.2.2.1 r2.2.2.2 r3.2.1 r3.2.2.1 r3.2.2.2 +
  r4.2.1 * det3R r1.1 r1.2.2.1 r1.2.2.2 r2.1 r2.2.2.1 r2.2.2.2 r3.1 r3.2.2.1 r3.2.2.2 -
  r4.2.2.1 * det3R r1.1 r1.2.1 r1.2.2.2 r2.1 r2.2.1 r2.2.2.2 r3.1 r3.2.1 r3.2.2.2 +
  r4.2.2.2 * det3R r1.1 r1.2.1 r1.2.2.1 r2.1 r2.2.1 r2.2.2.1 r3.1 r3.2.1 r3.2.2.1

private lemma det4Z_cast (r1 r2 r3 r4 : ℤ × ℤ × ℤ × ℤ) :
    (det4Z r1 r2 r3 r4 : ℝ) =
      det4R (r1.1, r1.2.1, r1.2.2.1, r1.2.2.2)
            (r2.1, r2.2.1, r2.2.2.1, r2.2.2.2)
            (r3.1, r3.2.1, r3.2.2.1, r3.2.2.2)
            (r4.1, r4.2.1, r4.2.2.1, r4.2.2.2) := by
  simp only [det4Z, det4R, det3Z, det3R]
  push_cast
  ring

private lemma det4R_row1_sub (a b r2 r3 r4 : ℝ × ℝ × ℝ × ℝ) :
    det4R (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2) r2 r3 r4 =
      det4R a r2 r3 r4 - det4R b r2 r3 r4 := by
  simp only [det4R, det3R]; ring

private lemma det4R_row2_sub (r1 a b r3 r4 : ℝ × ℝ × ℝ × ℝ) :
    det4R r1 (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2) r3 r4 =
      det4R r1 a r3 r4 - det4R r1 b r3 r4 := by
  simp only [det4R, det3R]; ring

private lemma det4R_row3_sub (r1 r2 a b r4 : ℝ × ℝ × ℝ × ℝ) :
    det4R r1 r2 (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2) r4 =
      det4R r1 r2 a r4 - det4R r1 r2 b r4 := by
  simp only [det4R, det3R]; ring

private lemma det4R_row4_sub (r1 r2 r3 a b : ℝ × ℝ × ℝ × ℝ) :
    det4R r1 r2 r3 (a.1 - b.1, a.2.1 - b.2.1, a.2.2.1 - b.2.2.1, a.2.2.2 - b.2.2.2) =
      det4R r1 r2 r3 a - det4R r1 r2 r3 b := by
  simp only [det4R, det3R]; ring

private lemma det4R_scale1 (c x1 x2 x3 x4 : ℝ) (r2 r3 r4 : ℝ × ℝ × ℝ × ℝ) :
    det4R (c * x1, c * x2, c * x3, c * x4) r2 r3 r4 = c * det4R (x1, x2, x3, x4) r2 r3 r4 := by
  simp only [det4R, det3R]; ring

private lemma det4R_scale2 (c x1 x2 x3 x4 : ℝ) (r1 r3 r4 : ℝ × ℝ × ℝ × ℝ) :
    det4R r1 (c * x1, c * x2, c * x3, c * x4) r3 r4 = c * det4R r1 (x1, x2, x3, x4) r3 r4 := by
  simp only [det4R, det3R]; ring

private lemma det4R_scale3 (c x1 x2 x3 x4 : ℝ) (r1 r2 r4 : ℝ × ℝ × ℝ × ℝ) :
    det4R r1 r2 (c * x1, c * x2, c * x3, c * x4) r4 = c * det4R r1 r2 (x1, x2, x3, x4) r4 := by
  simp only [det4R, det3R]; ring

private lemma det4R_scale4 (c x1 x2 x3 x4 : ℝ) (r1 r2 r3 : ℝ × ℝ × ℝ × ℝ) :
    det4R r1 r2 r3 (c * x1, c * x2, c * x3, c * x4) = c * det4R r1 r2 r3 (x1, x2, x3, x4) := by
  simp only [det4R, det3R]; ring

private lemma det4R_vand (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (1, t2, t2 ^ 2, t2 ^ 3)
          (1, t3, t3 ^ 2, t3 ^ 3) (1, t4, t4 ^ 2, t4 ^ 3) =
      (t2 - t1) * (t3 - t1) * (t4 - t1) * (t3 - t2) * (t4 - t2) * (t4 - t3) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k1_4 (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (1, t2, t2 ^ 2, t2 ^ 3)
          (1, t3, t3 ^ 2, t3 ^ 3) (0, 0, 1, t4) =
      (t2 - t1) * (t3 - t1) * (t3 - t2) * (t4 - t1 - t2 - t3) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k1_3 (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (1, t2, t2 ^ 2, t2 ^ 3)
          (0, 0, 1, t3) (1, t4, t4 ^ 2, t4 ^ 3) =
      -(t2 - t1) * (t4 - t1) * (t4 - t2) * (t3 - t1 - t2 - t4) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k1_2 (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (0, 0, 1, t2)
          (1, t3, t3 ^ 2, t3 ^ 3) (1, t4, t4 ^ 2, t4 ^ 3) =
      (t3 - t1) * (t4 - t1) * (t4 - t3) * (t2 - t1 - t3 - t4) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k1_1 (t1 t2 t3 t4 : ℝ) :
    det4R (0, 0, 1, t1) (1, t2, t2 ^ 2, t2 ^ 3)
          (1, t3, t3 ^ 2, t3 ^ 3) (1, t4, t4 ^ 2, t4 ^ 3) =
      -(t3 - t2) * (t4 - t2) * (t4 - t3) * (t1 - t2 - t3 - t4) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k2_34 (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (1, t2, t2 ^ 2, t2 ^ 3) (0, 0, 1, t3) (0, 0, 1, t4) =
      (t2 - t1) * (t4 - t3) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k2_24 (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (0, 0, 1, t2) (1, t3, t3 ^ 2, t3 ^ 3) (0, 0, 1, t4) =
      -(t3 - t1) * (t4 - t2) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k2_23 (t1 t2 t3 t4 : ℝ) :
    det4R (1, t1, t1 ^ 2, t1 ^ 3) (0, 0, 1, t2) (0, 0, 1, t3) (1, t4, t4 ^ 2, t4 ^ 3) =
      (t4 - t1) * (t3 - t2) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k2_14 (t1 t2 t3 t4 : ℝ) :
    det4R (0, 0, 1, t1) (1, t2, t2 ^ 2, t2 ^ 3) (1, t3, t3 ^ 2, t3 ^ 3) (0, 0, 1, t4) =
      (t3 - t2) * (t4 - t1) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k2_13 (t1 t2 t3 t4 : ℝ) :
    det4R (0, 0, 1, t1) (1, t2, t2 ^ 2, t2 ^ 3) (0, 0, 1, t3) (1, t4, t4 ^ 2, t4 ^ 3) =
      -(t4 - t2) * (t3 - t1) := by
  simp only [det4R, det3R]; ring

private lemma det4R_k2_12 (t1 t2 t3 t4 : ℝ) :
    det4R (0, 0, 1, t1) (0, 0, 1, t2) (1, t3, t3 ^ 2, t3 ^ 3) (1, t4, t4 ^ 2, t4 ^ 3) =
      (t4 - t3) * (t2 - t1) := by
  simp only [det4R, det3R]; ring

private lemma det4R_zero_e1 (r : ℝ × ℝ × ℝ × ℝ) (t1 t2 t3 : ℝ) :
    det4R r (0, 0, 1, t1) (0, 0, 1, t2) (0, 0, 1, t3) = 0 := by
  simp only [det4R, det3R]; ring

private lemma det4R_zero_e2 (r : ℝ × ℝ × ℝ × ℝ) (t1 t2 t3 : ℝ) :
    det4R (0, 0, 1, t1) r (0, 0, 1, t2) (0, 0, 1, t3) = 0 := by
  simp only [det4R, det3R]; ring

private lemma det4R_zero_e3 (r : ℝ × ℝ × ℝ × ℝ) (t1 t2 t3 : ℝ) :
    det4R (0, 0, 1, t1) (0, 0, 1, t2) r (0, 0, 1, t3) = 0 := by
  simp only [det4R, det3R]; ring

private lemma det4R_zero_e4 (r : ℝ × ℝ × ℝ × ℝ) (t1 t2 t3 : ℝ) :
    det4R (0, 0, 1, t1) (0, 0, 1, t2) (0, 0, 1, t3) r = 0 := by
  simp only [det4R, det3R]; ring

private lemma det4R_exact_expansion (A1 A2 A3 A4 E1 E2 E3 E4 t1 t2 t3 t4 : ℝ) :
    det4R (A1, A1 * t1, A1 * t1 ^ 2 - E1, A1 * t1 ^ 3 - E1 * t1)
          (A2, A2 * t2, A2 * t2 ^ 2 - E2, A2 * t2 ^ 3 - E2 * t2)
          (A3, A3 * t3, A3 * t3 ^ 2 - E3, A3 * t3 ^ 3 - E3 * t3)
          (A4, A4 * t4, A4 * t4 ^ 2 - E4, A4 * t4 ^ 3 - E4 * t4) =
      A1 * A2 * A3 * A4 * (t2 - t1) * (t3 - t1) * (t4 - t1) * (t3 - t2) * (t4 - t2) * (t4 - t3)
      - E4 * A1 * A2 * A3 * (t2 - t1) * (t3 - t1) * (t3 - t2) * (t4 - t1 - t2 - t3)
      + E3 * A1 * A2 * A4 * (t2 - t1) * (t4 - t1) * (t4 - t2) * (t3 - t1 - t2 - t4)
      - E2 * A1 * A3 * A4 * (t3 - t1) * (t4 - t1) * (t4 - t3) * (t2 - t1 - t3 - t4)
      + E1 * A2 * A3 * A4 * (t3 - t2) * (t4 - t2) * (t4 - t3) * (t1 - t2 - t3 - t4)
      + E3 * E4 * A1 * A2 * (t2 - t1) * (t4 - t3)
      - E2 * E4 * A1 * A3 * (t3 - t1) * (t4 - t2)
      + E2 * E3 * A1 * A4 * (t4 - t1) * (t3 - t2)
      + E1 * E4 * A2 * A3 * (t3 - t2) * (t4 - t1)
      - E1 * E3 * A2 * A4 * (t4 - t2) * (t3 - t1)
      + E1 * E2 * A3 * A4 * (t4 - t3) * (t2 - t1) := by
  have hr : ∀ A E t : ℝ,
      (A, A * t, A * t ^ 2 - E, A * t ^ 3 - E * t) =
      ((A * 1, A * t, A * t ^ 2, A * t ^ 3).1 - (E * 0, E * 0, E * 1, E * t).1,
       (A * 1, A * t, A * t ^ 2, A * t ^ 3).2.1 - (E * 0, E * 0, E * 1, E * t).2.1,
       (A * 1, A * t, A * t ^ 2, A * t ^ 3).2.2.1 - (E * 0, E * 0, E * 1, E * t).2.2.1,
       (A * 1, A * t, A * t ^ 2, A * t ^ 3).2.2.2 - (E * 0, E * 0, E * 1, E * t).2.2.2) := by
    intro A E t; ext <;> ring
  rw [hr A1 E1 t1, det4R_row1_sub]
  rw [hr A2 E2 t2, det4R_row2_sub, det4R_row2_sub]
  rw [hr A3 E3 t3, det4R_row3_sub, det4R_row3_sub, det4R_row3_sub, det4R_row3_sub]
  rw [hr A4 E4 t4,
      det4R_row4_sub, det4R_row4_sub, det4R_row4_sub, det4R_row4_sub,
      det4R_row4_sub, det4R_row4_sub, det4R_row4_sub, det4R_row4_sub]
  simp only [det4R_scale1, det4R_scale2, det4R_scale3, det4R_scale4,
    det4R_vand, det4R_k1_4, det4R_k1_3, det4R_k1_2, det4R_k1_1,
    det4R_k2_34, det4R_k2_24, det4R_k2_23, det4R_k2_14, det4R_k2_13, det4R_k2_12,
    det4R_zero_e1, det4R_zero_e2, det4R_zero_e3, det4R_zero_e4]
  ring

private lemma det4R_bound {Amax Emax Tmax Dmax : ℝ}
    (hA : 0 ≤ Amax) (hE : 0 ≤ Emax) (hT : 0 ≤ Tmax) (hD : 0 ≤ Dmax)
    {A1 A2 A3 A4 E1 E2 E3 E4 t1 t2 t3 t4 : ℝ}
    (hA1 : 0 ≤ A1 ∧ A1 ≤ Amax) (hA2 : 0 ≤ A2 ∧ A2 ≤ Amax)
    (hA3 : 0 ≤ A3 ∧ A3 ≤ Amax) (hA4 : 0 ≤ A4 ∧ A4 ≤ Amax)
    (hE1 : 0 ≤ E1 ∧ E1 ≤ Emax) (hE2 : 0 ≤ E2 ∧ E2 ≤ Emax)
    (hE3 : 0 ≤ E3 ∧ E3 ≤ Emax) (hE4 : 0 ≤ E4 ∧ E4 ≤ Emax)
    (ht1 : 0 ≤ t1 ∧ t1 ≤ Tmax) (ht2 : 0 ≤ t2 ∧ t2 ≤ Tmax)
    (ht3 : 0 ≤ t3 ∧ t3 ≤ Tmax) (ht4 : 0 ≤ t4 ∧ t4 ≤ Tmax)
    (hd12 : |t2 - t1| ≤ Dmax) (hd13 : |t3 - t1| ≤ Dmax) (hd14 : |t4 - t1| ≤ Dmax)
    (hd23 : |t3 - t2| ≤ Dmax) (hd24 : |t4 - t2| ≤ Dmax) (hd34 : |t4 - t3| ≤ Dmax) :
    |det4R (A1, A1 * t1, A1 * t1 ^ 2 - E1, A1 * t1 ^ 3 - E1 * t1)
           (A2, A2 * t2, A2 * t2 ^ 2 - E2, A2 * t2 ^ 3 - E2 * t2)
           (A3, A3 * t3, A3 * t3 ^ 2 - E3, A3 * t3 ^ 3 - E3 * t3)
           (A4, A4 * t4, A4 * t4 ^ 2 - E4, A4 * t4 ^ 3 - E4 * t4)| ≤
      Amax ^ 4 * Dmax ^ 6 + 16 * Emax * Amax ^ 3 * Dmax ^ 3 * Tmax +
      6 * Emax ^ 2 * Amax ^ 2 * Dmax ^ 2 := by
  rw [det4R_exact_expansion]
  have h1 : |A1 * A2 * A3 * A4 * (t2 - t1) * (t3 - t1) * (t4 - t1) * (t3 - t2) * (t4 - t2) * (t4 - t3)| ≤
      Amax ^ 4 * Dmax ^ 6 := by
    simp only [abs_mul, abs_of_nonneg hA1.1, abs_of_nonneg hA2.1, abs_of_nonneg hA3.1, abs_of_nonneg hA4.1]
    have hpA : A1 * A2 * A3 * A4 ≤ Amax ^ 4 := by
      have h12 : A1 * A2 ≤ Amax * Amax := mul_le_mul hA1.2 hA2.2 hA2.1 hA
      have h34 : A3 * A4 ≤ Amax * Amax := mul_le_mul hA3.2 hA4.2 hA4.1 hA
      have := mul_le_mul h12 h34 (mul_nonneg hA3.1 hA4.1) (mul_nonneg hA hA)
      linarith [show Amax * Amax * (Amax * Amax) = Amax ^ 4 by ring]
    have hpD : |t2 - t1| * |t3 - t1| * |t4 - t1| * |t3 - t2| * |t4 - t2| * |t4 - t3| ≤ Dmax ^ 6 := by
      have p1 : |t2 - t1| * |t3 - t1| ≤ Dmax ^ 2 := by
        rw [sq]; exact mul_le_mul hd12 hd13 (abs_nonneg _) hD
      have p2 : |t4 - t1| * |t3 - t2| ≤ Dmax ^ 2 := by
        rw [sq]; exact mul_le_mul hd14 hd23 (abs_nonneg _) hD
      have p3 : |t4 - t2| * |t4 - t3| ≤ Dmax ^ 2 := by
        rw [sq]; exact mul_le_mul hd24 hd34 (abs_nonneg _) hD
      have p12 : |t2 - t1| * |t3 - t1| * (|t4 - t1| * |t3 - t2|) ≤ Dmax ^ 4 := by
        have := mul_le_mul p1 p2 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg hD 2)
        linarith [show Dmax ^ 2 * Dmax ^ 2 = Dmax ^ 4 by ring]
      have p123 := mul_le_mul p12 p3 (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (pow_nonneg hD 4)
      have hring : |t2 - t1| * |t3 - t1| * |t4 - t1| * |t3 - t2| * |t4 - t2| * |t4 - t3| =
          |t2 - t1| * |t3 - t1| * (|t4 - t1| * |t3 - t2|) * (|t4 - t2| * |t4 - t3|) := by ring
      rw [hring]
      linarith [show Dmax ^ 4 * Dmax ^ 2 = Dmax ^ 6 by ring]
    have hmul := mul_le_mul hpA hpD (by positivity) (pow_nonneg hA 4)
    have hring : A1 * A2 * A3 * A4 * |t2 - t1| * |t3 - t1| * |t4 - t1| * |t3 - t2| * |t4 - t2| * |t4 - t3| =
        (A1 * A2 * A3 * A4) * (|t2 - t1| * |t3 - t1| * |t4 - t1| * |t3 - t2| * |t4 - t2| * |t4 - t3|) := by ring
    rwa [hring]
  have hk1 : ∀ {e a b c x y z w : ℝ},
      (0 ≤ e ∧ e ≤ Emax) → (0 ≤ a ∧ a ≤ Amax) → (0 ≤ b ∧ b ≤ Amax) → (0 ≤ c ∧ c ≤ Amax) →
      (0 ≤ x ∧ x ≤ Tmax) → (0 ≤ y ∧ y ≤ Tmax) → (0 ≤ z ∧ z ≤ Tmax) → (0 ≤ w ∧ w ≤ Tmax) →
      |y - x| ≤ Dmax → |z - x| ≤ Dmax → |z - y| ≤ Dmax →
      |e * a * b * c * (y - x) * (z - x) * (z - y) * (w - x - y - z)| ≤
        4 * Emax * Amax ^ 3 * Dmax ^ 3 * Tmax := by
    intro e a b c x y z w he ha hb hc hx hy hz hw hxy hxz hyz
    simp only [abs_mul, abs_of_nonneg he.1, abs_of_nonneg ha.1, abs_of_nonneg hb.1, abs_of_nonneg hc.1]
    have hlin : |w - x - y - z| ≤ 4 * Tmax := by
      rw [abs_le]
      constructor <;> linarith [hx.1, hx.2, hy.1, hy.2, hz.1, hz.2, hw.1, hw.2]
    have pEA : e * a * b * c ≤ Emax * Amax ^ 3 := by
      have p1 := mul_le_mul he.2 ha.2 ha.1 hE
      have p2 := mul_le_mul hb.2 hc.2 hc.1 hA
      have p12 := mul_le_mul p1 p2 (mul_nonneg hb.1 hc.1) (mul_nonneg hE hA)
      have hring : e * a * b * c = (e * a) * (b * c) := by ring
      rw [hring]
      linarith [show Emax * Amax * (Amax * Amax) = Emax * Amax ^ 3 by ring]
    have pD : |y - x| * |z - x| * |z - y| ≤ Dmax ^ 3 := by
      have p1 := mul_le_mul hxy hxz (abs_nonneg _) hD
      have p2 := mul_le_mul p1 hyz (abs_nonneg _) (mul_nonneg hD hD)
      linarith [show Dmax * Dmax * Dmax = Dmax ^ 3 by ring]
    have pDT := mul_le_mul pD hlin (abs_nonneg _) (pow_nonneg hD 3)
    have pAll := mul_le_mul pEA pDT (by positivity) (mul_nonneg hE (pow_nonneg hA 3))
    have hring1 : e * a * b * c * |y - x| * |z - x| * |z - y| * |w - x - y - z| =
        (e * a * b * c) * ((|y - x| * |z - x| * |z - y|) * |w - x - y - z|) := by ring
    rw [hring1]
    linarith [show Emax * Amax ^ 3 * (Dmax ^ 3 * (4 * Tmax)) = 4 * Emax * Amax ^ 3 * Dmax ^ 3 * Tmax by ring]
  have hk2 : ∀ {e1 e2 a b d1 d2 : ℝ},
      (0 ≤ e1 ∧ e1 ≤ Emax) → (0 ≤ e2 ∧ e2 ≤ Emax) →
      (0 ≤ a ∧ a ≤ Amax) → (0 ≤ b ∧ b ≤ Amax) →
      |d1| ≤ Dmax → |d2| ≤ Dmax →
      |e1 * e2 * a * b * d1 * d2| ≤ Emax ^ 2 * Amax ^ 2 * Dmax ^ 2 := by
    intro e1 e2 a b d1 d2 he1 he2 ha hb hd1 hd2
    simp only [abs_mul, abs_of_nonneg he1.1, abs_of_nonneg he2.1, abs_of_nonneg ha.1, abs_of_nonneg hb.1]
    have pE := mul_le_mul he1.2 he2.2 he2.1 hE
    have pA := mul_le_mul ha.2 hb.2 hb.1 hA
    have pEA := mul_le_mul pE pA (mul_nonneg ha.1 hb.1) (mul_nonneg hE hE)
    have pD := mul_le_mul hd1 hd2 (abs_nonneg _) hD
    have pAll := mul_le_mul pEA pD (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      (mul_nonneg (mul_nonneg hE hE) (mul_nonneg hA hA))
    have hring1 : e1 * e2 * a * b * |d1| * |d2| = ((e1 * e2) * (a * b)) * (|d1| * |d2|) := by ring
    rw [hring1]
    linarith [show Emax * Emax * (Amax * Amax) * (Dmax * Dmax) = Emax ^ 2 * Amax ^ 2 * Dmax ^ 2 by ring]
  have b1 := hk1 hE4 hA1 hA2 hA3 ht1 ht2 ht3 ht4 hd12 hd13 hd23
  have b2 := hk1 hE3 hA1 hA2 hA4 ht1 ht2 ht4 ht3 hd12 hd14 hd24
  have b3 := hk1 hE2 hA1 hA3 hA4 ht1 ht3 ht4 ht2 hd13 hd14 hd34
  have b4 := hk1 hE1 hA2 hA3 hA4 ht2 ht3 ht4 ht1 hd23 hd24 hd34
  have c1 := hk2 hE3 hE4 hA1 hA2 hd12 hd34
  have c2 := hk2 hE2 hE4 hA1 hA3 hd13 hd24
  have c3 := hk2 hE2 hE3 hA1 hA4 hd14 hd23
  have c4 := hk2 hE1 hE4 hA2 hA3 hd23 hd14
  have c5 := hk2 hE1 hE3 hA2 hA4 hd24 hd13
  have c6 := hk2 hE1 hE2 hA3 hA4 hd34 hd12
  have htri : ∀ x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 : ℝ,
      |x1 - x2 + x3 - x4 + x5 + x6 - x7 + x8 + x9 - x10 + x11| ≤
      |x1| + |x2| + |x3| + |x4| + |x5| + |x6| + |x7| + |x8| + |x9| + |x10| + |x11| := by
    intro x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11
    have := abs_add_le (x1 - x2 + x3 - x4 + x5 + x6 - x7 + x8 + x9 - x10) x11
    have := abs_sub (x1 - x2 + x3 - x4 + x5 + x6 - x7 + x8 + x9) x10
    have := abs_add_le (x1 - x2 + x3 - x4 + x5 + x6 - x7 + x8) x9
    have := abs_add_le (x1 - x2 + x3 - x4 + x5 + x6 - x7) x8
    have := abs_sub (x1 - x2 + x3 - x4 + x5 + x6) x7
    have := abs_add_le (x1 - x2 + x3 - x4 + x5) x6
    have := abs_add_le (x1 - x2 + x3 - x4) x5
    have := abs_sub (x1 - x2 + x3) x4
    have := abs_add_le (x1 - x2) x3
    have := abs_sub x1 x2
    linarith
  exact (htri _ _ _ _ _ _ _ _ _ _ _).trans (by linarith)

private lemma abs_det3Z_le {B : ℤ} (hB : 0 ≤ B) {a1 a2 a3 b1 b2 b3 c1 c2 c3 : ℤ}
    (ha1 : |a1| ≤ B) (ha2 : |a2| ≤ B) (ha3 : |a3| ≤ B)
    (hb1 : |b1| ≤ B) (hb2 : |b2| ≤ B) (hb3 : |b3| ≤ B)
    (hc1 : |c1| ≤ B) (hc2 : |c2| ≤ B) (hc3 : |c3| ≤ B) :
    |det3Z a1 a2 a3 b1 b2 b3 c1 c2 c3| ≤ 6 * B ^ 3 := by
  have h2 : ∀ x y z w : ℤ, |x| ≤ B → |y| ≤ B → |z| ≤ B → |w| ≤ B → |x * y - z * w| ≤ 2 * B ^ 2 := by
    intro x y z w hx hy hz hw
    have p1 : |x * y| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hx hy (abs_nonneg _) hB
    have p2 : |z * w| ≤ B ^ 2 := by
      rw [abs_mul, sq]; exact mul_le_mul hz hw (abs_nonneg _) hB
    linarith [abs_sub (x * y) (z * w)]
  have m1 := h2 b2 c3 b3 c2 hb2 hc3 hb3 hc2
  have m2 := h2 b1 c3 b3 c1 hb1 hc3 hb3 hc1
  have m3 := h2 b1 c2 b2 c1 hb1 hc2 hb2 hc1
  have t1 : |a1 * (b2 * c3 - b3 * c2)| ≤ 2 * B ^ 3 := by
    rw [abs_mul]
    have := mul_le_mul ha1 m1 (abs_nonneg _) hB
    linarith [show B * (2 * B ^ 2) = 2 * B ^ 3 by ring]
  have t2 : |a2 * (b1 * c3 - b3 * c1)| ≤ 2 * B ^ 3 := by
    rw [abs_mul]
    have := mul_le_mul ha2 m2 (abs_nonneg _) hB
    linarith [show B * (2 * B ^ 2) = 2 * B ^ 3 by ring]
  have t3 : |a3 * (b1 * c2 - b2 * c1)| ≤ 2 * B ^ 3 := by
    rw [abs_mul]
    have := mul_le_mul ha3 m3 (abs_nonneg _) hB
    linarith [show B * (2 * B ^ 2) = 2 * B ^ 3 by ring]
  unfold det3Z
  have h1 := abs_add_le (a1 * (b2 * c3 - b3 * c2) - a2 * (b1 * c3 - b3 * c1)) (a3 * (b1 * c2 - b2 * c1))
  have h2' := abs_sub (a1 * (b2 * c3 - b3 * c2)) (a2 * (b1 * c3 - b3 * c1))
  linarith

private lemma exists_ortho_vec_of_det4_zero {α : Type*} (S : Finset α)
    (v : α → ℤ × ℤ × ℤ × ℤ) {B : ℤ} (hB : 1 ≤ B)
    (hbound : ∀ s ∈ S, |(v s).1| ≤ B ∧ |(v s).2.1| ≤ B ∧ |(v s).2.2.1| ≤ B ∧ |(v s).2.2.2| ≤ B)
    (hdet : ∀ s1 ∈ S, ∀ s2 ∈ S, ∀ s3 ∈ S, ∀ s4 ∈ S, det4Z (v s1) (v s2) (v s3) (v s4) = 0)
    (hnot1 : ∃ s1 ∈ S, ∃ s2 ∈ S, (v s1).1 * (v s2).2.1 ≠ (v s1).2.1 * (v s2).1) :
    ∃ c1 c2 c3 c4 : ℤ, (c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0) ∧
      |c1| ≤ 6 * B ^ 3 ∧ |c2| ≤ 6 * B ^ 3 ∧ |c3| ≤ 6 * B ^ 3 ∧ |c4| ≤ 6 * B ^ 3 ∧
      ∀ s ∈ S, c1 * (v s).1 + c2 * (v s).2.1 + c3 * (v s).2.2.1 + c4 * (v s).2.2.2 = 0 := by
  classical
  let m1 (r1 r2 r3 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
    det3Z r1.2.1 r1.2.2.1 r1.2.2.2 r2.2.1 r2.2.2.1 r2.2.2.2 r3.2.1 r3.2.2.1 r3.2.2.2
  let m2 (r1 r2 r3 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
    -det3Z r1.1 r1.2.2.1 r1.2.2.2 r2.1 r2.2.2.1 r2.2.2.2 r3.1 r3.2.2.1 r3.2.2.2
  let m3 (r1 r2 r3 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
    det3Z r1.1 r1.2.1 r1.2.2.2 r2.1 r2.2.1 r2.2.2.2 r3.1 r3.2.1 r3.2.2.2
  let m4 (r1 r2 r3 : ℤ × ℤ × ℤ × ℤ) : ℤ :=
    -det3Z r1.1 r1.2.1 r1.2.2.1 r2.1 r2.2.1 r2.2.2.1 r3.1 r3.2.1 r3.2.2.1
  by_cases h3 : ∃ s1 ∈ S, ∃ s2 ∈ S, ∃ s3 ∈ S,
      m1 (v s1) (v s2) (v s3) ≠ 0 ∨ m2 (v s1) (v s2) (v s3) ≠ 0 ∨
      m3 (v s1) (v s2) (v s3) ≠ 0 ∨ m4 (v s1) (v s2) (v s3) ≠ 0
  · rcases h3 with ⟨s1, hs1, s2, hs2, s3, hs3, hne⟩
    have hb1 := hbound s1 hs1
    have hb2 := hbound s2 hs2
    have hb3 := hbound s3 hs3
    have hB0 : 0 ≤ B := by omega
    refine ⟨m1 (v s1) (v s2) (v s3), m2 (v s1) (v s2) (v s3),
      m3 (v s1) (v s2) (v s3), m4 (v s1) (v s2) (v s3), hne, ?_, ?_, ?_, ?_, ?_⟩
    · exact abs_det3Z_le hB0 hb1.2.1 hb1.2.2.1 hb1.2.2.2 hb2.2.1 hb2.2.2.1 hb2.2.2.2 hb3.2.1 hb3.2.2.1 hb3.2.2.2
    · rw [abs_neg]; exact abs_det3Z_le hB0 hb1.1 hb1.2.2.1 hb1.2.2.2 hb2.1 hb2.2.2.1 hb2.2.2.2 hb3.1 hb3.2.2.1 hb3.2.2.2
    · exact abs_det3Z_le hB0 hb1.1 hb1.2.1 hb1.2.2.2 hb2.1 hb2.2.1 hb2.2.2.2 hb3.1 hb3.2.1 hb3.2.2.2
    · rw [abs_neg]; exact abs_det3Z_le hB0 hb1.1 hb1.2.1 hb1.2.2.1 hb2.1 hb2.2.1 hb2.2.2.1 hb3.1 hb3.2.1 hb3.2.2.1
    · intro s hs
      have h0 := hdet s1 hs1 s2 hs2 s3 hs3 s hs
      dsimp [m1, m2, m3, m4]
      unfold det4Z at h0
      linarith
  · push_neg at h3
    rcases hnot1 with ⟨s1, hs1, s2, hs2, h2ne⟩
    have hb1 := hbound s1 hs1
    have hb2 := hbound s2 hs2
    have hB0 : 0 ≤ B := by omega
    let e3 : ℤ × ℤ × ℤ × ℤ := (0, 0, 1, 0)
    have hbe3 : |e3.1| ≤ B ∧ |e3.2.1| ≤ B ∧ |e3.2.2.1| ≤ B ∧ |e3.2.2.2| ≤ B := by
      simp [e3]; omega
    refine ⟨m1 (v s1) (v s2) e3, m2 (v s1) (v s2) e3,
      m3 (v s1) (v s2) e3, m4 (v s1) (v s2) e3, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · right; right; right
      dsimp [m4, det3Z, e3]
      intro heq
      apply h2ne
      linarith
    · exact abs_det3Z_le hB0 hb1.2.1 hb1.2.2.1 hb1.2.2.2 hb2.2.1 hb2.2.2.1 hb2.2.2.2 hbe3.2.1 hbe3.2.2.1 hbe3.2.2.2
    · rw [abs_neg]; exact abs_det3Z_le hB0 hb1.1 hb1.2.2.1 hb1.2.2.2 hb2.1 hb2.2.2.1 hb2.2.2.2 hbe3.1 hbe3.2.2.1 hbe3.2.2.2
    · exact abs_det3Z_le hB0 hb1.1 hb1.2.1 hb1.2.2.2 hb2.1 hb2.2.1 hb2.2.2.2 hbe3.1 hbe3.2.1 hbe3.2.2.2
    · rw [abs_neg]; exact abs_det3Z_le hB0 hb1.1 hb1.2.1 hb1.2.2.1 hb2.1 hb2.2.1 hb2.2.2.1 hbe3.1 hbe3.2.1 hbe3.2.2.1
    · intro s hs
      have h0 := (h3 s1 hs1 s2 hs2 s hs).2.2.2
      dsimp [m4] at h0
      have hminor0 : det3Z (v s1).1 (v s1).2.1 (v s1).2.2.2 (v s2).1 (v s2).2.1 (v s2).2.2.2
          (v s).1 (v s).2.1 (v s).2.2.2 = 0 := (h3 s1 hs1 s2 hs2 s hs).2.2.1
      dsimp [m1, m2, m3, m4, det3Z, e3] at hminor0 ⊢
      linarith

/-! Section 4: Dirichlet's approximation theorem -/


private def diagSet (X U V h : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  ((((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ
    ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).filter fun t =>
      Nat.Coprime t.2.1 t.2.2 ∧ t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h)

private lemma diagSet_unique_ab {X U V h : ℕ} (hUV2 : X ≤ (U * V) ^ 2)
    {t1 t2 : (ℕ × ℕ) × (ℕ × ℕ)} (ht1 : t1 ∈ diagSet X U V h) (ht2 : t2 ∈ diagSet X U V h)
    (hu : t1.2.1 = t2.2.1) (hv : t1.2.2 = t2.2.2) : t1 = t2 := by
  rcases mem_filter.mp ht1 with ⟨hm1, hcop1, heq1⟩
  rcases mem_filter.mp ht2 with ⟨hm2, _, heq2⟩
  rcases mem_product.mp hm1 with ⟨hab1, huv1⟩
  rcases mem_product.mp hm2 with ⟨hab2, _⟩
  rcases mem_product.mp hab1 with ⟨ha1, _⟩
  rcases mem_product.mp hab2 with ⟨ha2, _⟩
  rcases mem_product.mp huv1 with ⟨hu1, hv1⟩
  have hUpos : 0 < U := by
    have := (mem_Ico.mp hu1).1; have := (mem_Ico.mp hu1).2; omega
  have hVpos : 0 < V := by
    have := (mem_Ico.mp hv1).1; have := (mem_Ico.mp hv1).2; omega
  have ha1_hi : t1.1.1 ≤ X / U ^ 2 := (mem_Icc.mp ha1).2
  have ha2_hi : t2.1.1 ≤ X / U ^ 2 := (mem_Icc.mp ha2).2
  have ha1_lo : 1 ≤ t1.1.1 := (mem_Icc.mp ha1).1
  have ha2_lo : 1 ≤ t2.1.1 := (mem_Icc.mp ha2).1
  have hv_lo : V ≤ t1.2.2 := (mem_Ico.mp hv1).1
  have hXdiv : X / U ^ 2 ≤ V ^ 2 := by
    apply Nat.div_le_of_le_mul
    calc
      X ≤ (U * V) ^ 2 := hUV2
      _ = U ^ 2 * V ^ 2 := by ring
  have hsubZ : ((t1.1.1 : ℤ) - (t2.1.1 : ℤ)) * (t1.2.1 : ℤ) ^ 2 =
      ((t1.1.2 : ℤ) - (t2.1.2 : ℤ)) * (t1.2.2 : ℤ) ^ 2 := by
    have h1 : (t1.1.1 : ℤ) * (t1.2.1 : ℤ) ^ 2 = (t1.1.2 : ℤ) * (t1.2.2 : ℤ) ^ 2 + (h : ℤ) := by
      exact_mod_cast heq1
    have h2 : (t2.1.1 : ℤ) * (t1.2.1 : ℤ) ^ 2 = (t2.1.2 : ℤ) * (t1.2.2 : ℤ) ^ 2 + (h : ℤ) := by
      rw [← hu, ← hv] at heq2; exact_mod_cast heq2
    linarith
  have hdvd : ((t1.2.2 : ℤ) ^ 2) ∣ ((t1.1.1 : ℤ) - (t2.1.1 : ℤ)) := by
    have hcopZ : IsCoprime ((t1.2.2 : ℤ) ^ 2) ((t1.2.1 : ℤ) ^ 2) :=
      (Nat.isCoprime_iff_coprime.mpr hcop1.symm).pow
    exact hcopZ.dvd_of_dvd_mul_right ⟨(t1.1.2 : ℤ) - (t2.1.2 : ℤ), by linarith⟩
  have ha_eq : t1.1.1 = t2.1.1 := by
    rcases hdvd with ⟨k, hk⟩
    have hvsq : (V : ℤ) ^ 2 ≤ (t1.2.2 : ℤ) ^ 2 := by
      have : V ≤ t1.2.2 := hv_lo
      nlinarith
    have hlt : |(t1.1.1 : ℤ) - (t2.1.1 : ℤ)| < (t1.2.2 : ℤ) ^ 2 := by
      have h1 : (t1.1.1 : ℤ) ≤ (V : ℤ) ^ 2 := by exact_mod_cast le_trans ha1_hi hXdiv
      have h2 : (t2.1.1 : ℤ) ≤ (V : ℤ) ^ 2 := by exact_mod_cast le_trans ha2_hi hXdiv
      have h1lo : (1 : ℤ) ≤ (t1.1.1 : ℤ) := by exact_mod_cast ha1_lo
      have h2lo : (1 : ℤ) ≤ (t2.1.1 : ℤ) := by exact_mod_cast ha2_lo
      rw [abs_lt]
      constructor <;> linarith
    have hk0 : k = 0 := by
      by_contra hkne
      have hk1 : 1 ≤ |k| := Int.one_le_abs hkne
      have hge : (t1.2.2 : ℤ) ^ 2 ≤ |(t1.1.1 : ℤ) - (t2.1.1 : ℤ)| := by
        rw [hk, abs_mul, abs_of_nonneg (sq_nonneg _)]
        nlinarith only [hk1, hvsq]
      linarith
    rw [hk0, mul_zero] at hk
    omega
  have hb_eq : t1.1.2 = t2.1.2 := by
    rw [ha_eq, hu, hv] at heq1
    have hsq : t1.1.2 * t2.2.2 ^ 2 = t2.1.2 * t2.2.2 ^ 2 := by omega
    have hvpos : 0 < t2.2.2 ^ 2 := by
      have : 0 < t2.2.2 := lt_of_lt_of_le hVpos (hv ▸ hv_lo)
      positivity
    exact Nat.eq_of_mul_eq_mul_right hvpos hsq
  ext
  · exact ha_eq
  · exact hb_eq
  · exact hu
  · exact hv

private lemma card_linear_uv_le_one {X U V h : ℕ} (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT : T ⊆ diagSet X U V h)
    {p q : ℤ} (hne : p ≠ 0 ∨ q ≠ 0)
    (hlin : ∀ t ∈ T, p * (t.2.1 : ℤ) + q * (t.2.2 : ℤ) = 0) :
    T.card ≤ 1 := by
  rw [Finset.card_le_one]
  intro t1 ht1 t2 ht2
  have h1 := hlin t1 ht1
  have h2 := hlin t2 ht2
  have hcross : (t1.2.1 : ℤ) * (t2.2.2 : ℤ) = (t2.2.1 : ℤ) * (t1.2.2 : ℤ) := by
    rcases hne with hp | hq
    · have : p * ((t1.2.1 : ℤ) * (t2.2.2 : ℤ) - (t2.2.1 : ℤ) * (t1.2.2 : ℤ)) = 0 := by
        linear_combination (t2.2.2 : ℤ) * h1 - (t1.2.2 : ℤ) * h2
      have h0 := (mul_eq_zero.mp this).resolve_left hp
      linarith
    · have : q * ((t1.2.1 : ℤ) * (t2.2.2 : ℤ) - (t2.2.1 : ℤ) * (t1.2.2 : ℤ)) = 0 := by
        linear_combination -(t2.2.1 : ℤ) * h1 + (t1.2.1 : ℤ) * h2
      have h0 := (mul_eq_zero.mp this).resolve_left hq
      linarith
  have hcrossN : t1.2.1 * t2.2.2 = t2.2.1 * t1.2.2 := by exact_mod_cast hcross
  have hcop1 : Nat.Coprime t1.2.1 t1.2.2 := (mem_filter.mp (hT ht1)).2.1
  have hcop2 : Nat.Coprime t2.2.1 t2.2.2 := (mem_filter.mp (hT ht2)).2.1
  have hdvd1 : t1.2.1 ∣ t2.2.1 := hcop1.dvd_of_dvd_mul_right ⟨t2.2.2, by linarith⟩
  have hdvd2 : t2.2.1 ∣ t1.2.1 := hcop2.dvd_of_dvd_mul_right ⟨t1.2.2, by linarith⟩
  have hu : t1.2.1 = t2.2.1 := Nat.dvd_antisymm hdvd1 hdvd2
  have hu_pos : 0 < t1.2.1 := by
    have hm := (mem_filter.mp (hT ht1)).1
    have hu1 := (mem_product.mp (mem_product.mp hm).2).1
    have hU : U ≤ t1.2.1 := (mem_Ico.mp hu1).1
    have := (mem_Ico.mp hu1).2
    omega
  have hv : t1.2.2 = t2.2.2 := by
    rw [hu] at hcrossN
    exact Nat.eq_of_mul_eq_mul_left (by omega) hcrossN.symm
  exact diagSet_unique_ab hUV2 (hT ht1) (hT ht2) hu hv

private lemma case1_bound {X U V h : ℕ} (hh : 1 ≤ h) (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT : T ⊆ diagSet X U V h)
    {c1 c2 c3 c4 : ℤ} (hne : c1 ≠ 0 ∨ c2 ≠ 0 ∨ c3 ≠ 0 ∨ c4 ≠ 0)
    (hdelta : c2 * c3 = c1 * c4)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    T.card ≤ 1 + h ^ 3 := by
  classical
  by_cases h34 : c4 = 0 ∧ c3 = 0
  · have h12 : c2 ≠ 0 ∨ c1 ≠ 0 := by rcases hne with h | h | h | h <;> simp_all
    have hlin : ∀ t ∈ T, c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ) = 0 := by
      intro t ht
      have h0 := heq t ht
      rw [h34.1, h34.2] at h0
      have ha_pos : (0 : ℤ) < (t.1.1 : ℤ) := by
        have hm := (mem_filter.mp (hT ht)).1
        have ha := (mem_Icc.mp (mem_product.mp (mem_product.mp hm).1).1).1
        omega
      have hfac : (t.1.1 : ℤ) * (c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ)) = 0 := by linarith
      exact (mul_eq_zero.mp hfac).resolve_left ha_pos.ne'
    have hle1 := card_linear_uv_le_one hUV2 T hT h12 hlin
    omega
  · push_neg at h34
    let T0 := T.filter fun t => c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ) = 0
    let T1 := T.filter fun t => c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ) ≠ 0
    have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
    have hT0 : T0.card ≤ 1 := by
      apply card_linear_uv_le_one hUV2 T0 (Subset.trans (filter_subset _ _) hT)
      · by_cases hc4 : c4 = 0
        · right; exact h34 hc4
        · left; exact hc4
      · intro t ht; exact (mem_filter.mp ht).2
    have hT1 : T1.card ≤ h ^ 3 := by
      have hex_ab : ∃ p q : ℤ, (p ≠ 0 ∨ q ≠ 0) ∧ ∀ t ∈ T1, p * (t.1.1 : ℤ) + q * (t.1.2 : ℤ) = 0 := by
        by_cases hc4 : c4 ≠ 0
        · refine ⟨c2, c4, Or.inr hc4, ?_⟩
          intro t ht
          have htT := (mem_filter.mp ht).1
          have hLne := (mem_filter.mp ht).2
          have h0 := heq t htT
          have hfac : (c2 * (t.1.1 : ℤ) + c4 * (t.1.2 : ℤ)) * (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) = 0 := by
            linear_combination c4 * h0 + (t.1.1 : ℤ) * (t.2.2 : ℤ) * hdelta
          exact (mul_eq_zero.mp hfac).resolve_right hLne
        · push_neg at hc4
          have hc3 : c3 ≠ 0 := h34 hc4
          refine ⟨c1, c3, Or.inr hc3, ?_⟩
          intro t ht
          have htT := (mem_filter.mp ht).1
          have hLne := (mem_filter.mp ht).2
          have h0 := heq t htT
          have hfac : (c1 * (t.1.1 : ℤ) + c3 * (t.1.2 : ℤ)) * (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) = 0 := by
            linear_combination c3 * h0 - (t.1.1 : ℤ) * (t.2.1 : ℤ) * hdelta
          exact (mul_eq_zero.mp hfac).resolve_right hLne
      rcases hex_ab with ⟨p, q, hpq, hab⟩
      by_cases hT1_empty : T1 = ∅
      · rw [hT1_empty, card_empty]; positivity
      · obtain ⟨t0, ht0⟩ := Finset.nonempty_iff_ne_empty.mpr hT1_empty
        have hcross_ab : ∀ t ∈ T1, t.1.1 * t0.1.2 = t0.1.1 * t.1.2 := by
          intro t ht
          have h1 := hab t ht
          have h2 := hab t0 ht0
          have hZ : (t.1.1 : ℤ) * (t0.1.2 : ℤ) = (t0.1.1 : ℤ) * (t.1.2 : ℤ) := by
            rcases hpq with hp | hq
            · have : p * ((t.1.1 : ℤ) * (t0.1.2 : ℤ) - (t0.1.1 : ℤ) * (t.1.2 : ℤ)) = 0 := by
                linear_combination (t0.1.2 : ℤ) * h1 - (t.1.2 : ℤ) * h2
              linarith [(mul_eq_zero.mp this).resolve_left hp]
            · have : q * ((t.1.1 : ℤ) * (t0.1.2 : ℤ) - (t0.1.1 : ℤ) * (t.1.2 : ℤ)) = 0 := by
                linear_combination -(t0.1.1 : ℤ) * h1 + (t.1.1 : ℤ) * h2
              linarith [(mul_eq_zero.mp this).resolve_left hq]
          exact_mod_cast hZ
        let g := Nat.gcd t0.1.1 t0.1.2
        have ht0_mem := hT (mem_filter.mp ht0).1
        have ha0_pos : 1 ≤ t0.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht0_mem).1).1).1).1
        have hb0_pos : 1 ≤ t0.1.2 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht0_mem).1).1).2).1
        have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_left _ (by omega)
        let a0 := t0.1.1 / g
        let b0 := t0.1.2 / g
        have ha0_eq : g * a0 = t0.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
        have hb0_eq : g * b0 = t0.1.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
        have hcop0 : Nat.Coprime a0 b0 := Nat.coprime_div_gcd_div_gcd hg_pos
        have ha0p : 1 ≤ a0 := by nlinarith
        have hb0p : 1 ≤ b0 := by nlinarith
        have hsub_bi : T1 ⊆ (Icc 1 h).biUnion fun k =>
            T1.filter fun t => t.1.1 = k * a0 ∧ t.1.2 = k * b0 := by
          intro t ht
          have hcr := hcross_ab t ht
          have hcr2 : t.1.1 * b0 = a0 * t.1.2 := by
            have : g * (t.1.1 * b0) = g * (a0 * t.1.2) := by
              calc
                g * (t.1.1 * b0) = t.1.1 * (g * b0) := by ring
                _ = t.1.1 * t0.1.2 := by rw [hb0_eq]
                _ = t0.1.1 * t.1.2 := hcr
                _ = (g * a0) * t.1.2 := by rw [ha0_eq]
                _ = g * (a0 * t.1.2) := by ring
            exact Nat.eq_of_mul_eq_mul_left hg_pos this
          have hdvd_a : a0 ∣ t.1.1 := hcop0.dvd_of_dvd_mul_right ⟨t.1.2, by linarith⟩
          rcases hdvd_a with ⟨k, hk⟩
          have hb_eq : t.1.2 = k * b0 := by
            rw [hk] at hcr2
            have : a0 * t.1.2 = a0 * (k * b0) := by linarith [show a0 * k * b0 = a0 * (k * b0) by ring]
            exact Nat.eq_of_mul_eq_mul_left ha0p this
          have ht_mem := hT (mem_filter.mp ht).1
          have hta_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp ht_mem).1).1).1).1
          have hteq : t.1.1 * t.2.1 ^ 2 = t.1.2 * t.2.2 ^ 2 + h := (mem_filter.mp ht_mem).2.2
          have hk_pos : 1 ≤ k := by nlinarith
          have hk_dvd_h : k ∣ h := by
            have : k * (a0 * t.2.1 ^ 2) = k * (b0 * t.2.2 ^ 2) + h := by
              rw [hk, hb_eq] at hteq; linarith [show a0 * k * t.2.1 ^ 2 = k * (a0 * t.2.1 ^ 2) by ring,
                show k * b0 * t.2.2 ^ 2 = k * (b0 * t.2.2 ^ 2) by ring]
            refine ⟨a0 * t.2.1 ^ 2 - b0 * t.2.2 ^ 2, ?_⟩
            rw [Nat.mul_sub_left_distrib]
            omega
          have hk_le : k ≤ h := Nat.le_of_dvd (by omega) hk_dvd_h
          exact mem_biUnion.mpr ⟨k, mem_Icc.mpr ⟨hk_pos, hk_le⟩,
            mem_filter.mpr ⟨ht, by linarith, hb_eq⟩⟩
        calc
          T1.card ≤ ((Icc 1 h).biUnion fun k => T1.filter fun t => t.1.1 = k * a0 ∧ t.1.2 = k * b0).card :=
            card_le_card hsub_bi
          _ ≤ ∑ k ∈ Icc 1 h, (T1.filter fun t => t.1.1 = k * a0 ∧ t.1.2 = k * b0).card := card_biUnion_le
          _ ≤ ∑ _k ∈ Icc 1 h, h ^ 2 := by
            apply sum_le_sum
            intro k hk
            have hk1 : 1 ≤ k := (mem_Icc.mp hk).1
            apply card_fixed_ab_le (show 1 ≤ k * a0 by nlinarith) (show 1 ≤ k * b0 by nlinarith) hh
            intro t ht
            rcases mem_filter.mp ht with ⟨ht1, hta, htb⟩
            have htd := hT (mem_filter.mp ht1).1
            rcases mem_filter.mp htd with ⟨hm, _, heqt⟩
            rcases mem_product.mp (mem_product.mp hm).2 with ⟨hu, hv⟩
            exact ⟨hta, htb, (mem_Ico.mp hu).1, (mem_Ico.mp hu).2,
              (mem_Ico.mp hv).1, (mem_Ico.mp hv).2, heqt⟩
          _ = h ^ 3 := by
            rw [sum_const, Nat.card_Icc, smul_eq_mul]
            have : h + 1 - 1 = h := by omega
            rw [this]; ring
    omega

private lemma case3_pos_and_bounds {a b u v h : ℕ} {q p : ℤ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hu : 1 ≤ u) (hv : 1 ≤ v) (hh : 1 ≤ h)
    (hp : 1 ≤ p) (hU8h : 8 * h ≤ u ^ 2)
    (hd_ne : q * (v : ℤ) - p * (u : ℤ) ≠ 0)
    (heq_a : (a : ℤ) * (q * (v : ℤ) - p * (u : ℤ)) ^ 3 = (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)))
    (heq_b : (b : ℤ) * (q * (v : ℤ) - p * (u : ℤ)) ^ 3 = (h : ℤ) * q ^ 2 * (3 * p * (u : ℤ) - q * (v : ℤ))) :
    1 ≤ q ∧ 0 < q * (v : ℤ) - p * (u : ℤ) ∧
    p * (u : ℤ) < 3 * q * (v : ℤ) ∧ q * (v : ℤ) < 3 * p * (u : ℤ) ∧
    q * (v : ℤ) - p * (u : ℤ) ≤ p * (u : ℤ) := by
  set d := q * (v : ℤ) - p * (u : ℤ)
  have hq_ne : q ≠ 0 := by
    intro h0
    rw [h0] at heq_b
    have : (b : ℤ) * d ^ 3 = 0 := by linarith
    have : d = 0 := by
      have hb0 : (b : ℤ) ≠ 0 := by omega
      exact eq_zero_of_pow_eq_zero ((mul_eq_zero.mp this).resolve_left hb0)
    exact hd_ne this
  have hpos_d : 0 < d := by
    by_contra hle
    have hlt : d < 0 := lt_of_le_of_ne (not_lt.mp hle) hd_ne
    have hd3 : d ^ 3 < 0 := by nlinarith [sq_nonneg d]
    have h1 : 3 * q * (v : ℤ) - p * (u : ℤ) < 0 := by
      have : (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)) < 0 := by nlinarith
      have hhp : 0 < (h : ℤ) * p ^ 2 := by positivity
      nlinarith
    have h2 : 3 * p * (u : ℤ) - q * (v : ℤ) < 0 := by
      have : (h : ℤ) * q ^ 2 * (3 * p * (u : ℤ) - q * (v : ℤ)) < 0 := by nlinarith
      have hhq : 0 < (h : ℤ) * q ^ 2 := by nlinarith [sq_pos_of_ne_zero hq_ne]
      nlinarith
    have hsum : 2 * p * (u : ℤ) + 2 * q * (v : ℤ) < 0 := by linarith
    have hqv : q * (v : ℤ) < 0 := by nlinarith
    have hq_neg : q < 0 := by nlinarith
    have h3 : 3 * p * (u : ℤ) - q * (v : ℤ) > 0 := by nlinarith
    linarith
  have hq_pos : 1 ≤ q := by
    have : 0 < q * (v : ℤ) := by nlinarith
    have : 0 < q := by nlinarith
    omega
  have hd3_pos : 0 < d ^ 3 := by positivity
  have hlow : p * (u : ℤ) < 3 * q * (v : ℤ) := by
    have : 0 < (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)) := by nlinarith
    have hhp : 0 < (h : ℤ) * p ^ 2 := by positivity
    nlinarith
  have hhigh : q * (v : ℤ) < 3 * p * (u : ℤ) := by
    have : 0 < (h : ℤ) * q ^ 2 * (3 * p * (u : ℤ) - q * (v : ℤ)) := by nlinarith
    have hhq : 0 < (h : ℤ) * q ^ 2 := by positivity
    nlinarith
  have hd_le_pu : d ≤ p * (u : ℤ) := by
    by_contra hgt
    have h1 : p * (u : ℤ) < d := not_le.mp hgt
    have hpu_pos : 0 < p * (u : ℤ) := by positivity
    have h2 : (p * (u : ℤ)) ^ 3 < d ^ 3 := pow_lt_pow_left₀ h1 hpu_pos.le (by norm_num)
    have h3 : d ^ 3 ≤ (a : ℤ) * d ^ 3 := by
      have ha1 : (1 : ℤ) ≤ (a : ℤ) := by exact_mod_cast ha
      nlinarith only [ha1, hd3_pos]
    have h4 : 3 * q * (v : ℤ) - p * (u : ℤ) < 8 * p * (u : ℤ) := by linarith only [hhigh]
    have h5 : (h : ℤ) * p ^ 2 * (3 * q * (v : ℤ) - p * (u : ℤ)) < 8 * (h : ℤ) * p ^ 3 * (u : ℤ) := by
      have hhp : 0 < (h : ℤ) * p ^ 2 := by positivity
      have hmul := mul_lt_mul_of_pos_left h4 hhp
      linarith only [hmul, show (h : ℤ) * p ^ 2 * (8 * p * (u : ℤ)) = 8 * (h : ℤ) * p ^ 3 * (u : ℤ) by ring]
    have h6 : p ^ 3 * (u : ℤ) ^ 3 < 8 * (h : ℤ) * p ^ 3 * (u : ℤ) := by
      have hpow : (p * (u : ℤ)) ^ 3 = p ^ 3 * (u : ℤ) ^ 3 := by ring
      linarith only [h2, h3, heq_a, h5, hpow]
    have h7 : (u : ℤ) ^ 2 < 8 * (h : ℤ) := by
      have hpu3 : 0 < p ^ 3 * (u : ℤ) := by positivity
      have h6' : (p ^ 3 * (u : ℤ)) * (u : ℤ) ^ 2 < (p ^ 3 * (u : ℤ)) * (8 * (h : ℤ)) := by
        linarith only [h6, show (p ^ 3 * (u : ℤ)) * (u : ℤ) ^ 2 = p ^ 3 * (u : ℤ) ^ 3 by ring,
          show (p ^ 3 * (u : ℤ)) * (8 * (h : ℤ)) = 8 * (h : ℤ) * p ^ 3 * (u : ℤ) by ring]
      exact lt_of_mul_lt_mul_left h6' hpu3.le
    have h8 : (8 : ℤ) * (h : ℤ) ≤ (u : ℤ) ^ 2 := by exact_mod_cast hU8h
    linarith only [h7, h8]
  exact ⟨hq_pos, hpos_d, hlow, hhigh, hd_le_pu⟩

private lemma case3_dvd_2hpq {a b u v h p q d : ℕ}
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hh : 1 ≤ h) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop_uv : Nat.Coprime u v) (hcop_pq : Nat.Coprime q p)
    (hd_eq : (d : ℤ) = (q : ℤ) * (v : ℤ) - (p : ℤ) * (u : ℤ))
    (heq_a : a * d ^ 3 = h * p ^ 2 * (2 * q * v + d))
    (heq_b : b * d ^ 3 = h * q ^ 2 * (2 * p * u - d))
    (hd_le : d ≤ 2 * p * u) :
    d ∣ 2 * h * p * q := by
  have h2hpq_ne : 2 * h * p * q ≠ 0 := by positivity
  have hd_ne : d ≠ 0 := by omega
  rw [← Nat.factorization_le_iff_dvd hd_ne h2hpq_ne]
  intro r
  by_cases hr : r.Prime
  · have hpos_r : 0 < r := hr.pos
    set δ := d.factorization r
    by_cases hδ0 : δ = 0
    · simp [δ] at hδ0; omega
    · have hr_dvd_d : r ∣ d := hr.dvd_iff_one_le_factorization hd_ne |>.mpr (by omega)
      have hval_mul : ∀ m n : ℕ, m ≠ 0 → n ≠ 0 →
          (m * n).factorization r = m.factorization r + n.factorization r := fun m n hm hn => by
        rw [Nat.factorization_mul hm hn]; rfl
      have hval_pow : ∀ m k : ℕ, (m ^ k).factorization r = k * m.factorization r := fun m k => by
        rw [Nat.factorization_pow]; rfl
      have h2hpq_val : (2 * h * p * q).factorization r =
          (2 : ℕ).factorization r + h.factorization r + p.factorization r + q.factorization r := by
        rw [hval_mul _ _ (by positivity) (by positivity),
            hval_mul _ _ (by positivity) (by positivity),
            hval_mul _ _ (by positivity) (by positivity)]
      by_cases hrp : r ∣ p
      · have hr_not_q : ¬ r ∣ q := fun hrq => hr.not_dvd_one (hcop_pq.gcd_eq_one ▸ Nat.dvd_gcd hrq hrp)
        have hr_dvd_v : r ∣ v := by
          have hdvdZ : (r : ℤ) ∣ (q : ℤ) * (v : ℤ) := by
            have h1 : (r : ℤ) ∣ (d : ℤ) := by exact_mod_cast hr_dvd_d
            have h2 : (r : ℤ) ∣ (p : ℤ) * (u : ℤ) := dvd_mul_of_dvd_left (by exact_mod_cast hrp) _
            have h3 : (q : ℤ) * (v : ℤ) = (d : ℤ) + (p : ℤ) * (u : ℤ) := by linarith
            rw [h3]; exact dvd_add h1 h2
          have hdvdN : r ∣ q * v := by exact_mod_cast hdvdZ
          exact (hr.dvd_mul.mp hdvdN).resolve_left hr_not_q
        have hr_not_u : ¬ r ∣ u := fun hru => hr.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd hru hr_dvd_v)
        by_contra hgt
        have hgt' : (2 : ℕ).factorization r + h.factorization r + p.factorization r < δ := by
          have : q.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hr_not_q
          omega
        set α := (2 : ℕ).factorization r + p.factorization r
        have hα_lt : α < δ := by omega
        have h2pu_val : (2 * p * u).factorization r = α := by
          have hu_ne : u ≠ 0 := fun h0 => hr_not_u (h0 ▸ dvd_zero r)
          rw [hval_mul _ _ (by positivity) hu_ne, hval_mul _ _ (by norm_num) (by omega),
              Nat.factorization_eq_zero_of_not_dvd hr_not_u, add_zero]
        have hpow_not_dvd : ¬ r ^ (α + 1) ∣ 2 * p * u - d := by
          intro hdiv
          have hd_div : r ^ (α + 1) ∣ d := by
            have : r ^ δ ∣ d := Nat.ordProj_dvd d r
            exact dvd_trans (Nat.pow_dvd_pow r (by omega)) this
          have hsum_div : r ^ (α + 1) ∣ 2 * p * u := by
            have hsum : 2 * p * u = (2 * p * u - d) + d := by omega
            rw [hsum]; exact dvd_add hdiv hd_div
          have hle := (hr.pow_dvd_iff_le_factorization (by
            have hu_ne : u ≠ 0 := fun h0 => hr_not_u (h0 ▸ dvd_zero r)
            positivity)).mp hsum_div
          omega
        have hsub_ne : 2 * p * u - d ≠ 0 := by
          intro h0
          rw [h0, mul_zero] at heq_b
          have hpos_bd : 0 < b * d ^ 3 := Nat.mul_pos (by omega) (Nat.pow_pos (by omega))
          omega
        have hsub_val : (2 * p * u - d).factorization r ≤ α := by
          by_contra hge
          exact hpow_not_dvd ((hr.pow_dvd_iff_le_factorization hsub_ne).mpr (by omega))
        have hb_val : 3 * δ ≤ (b * d ^ 3).factorization r := by
          rw [hval_mul _ _ (by omega) (by positivity), hval_pow]
          omega
        rw [heq_b, hval_mul _ _ (by positivity) hsub_ne, hval_mul _ _ (by omega) (by positivity),
            hval_pow, Nat.factorization_eq_zero_of_not_dvd hr_not_q] at hb_val
        omega
      · by_cases hrq : r ∣ q
        · have hr_dvd_u : r ∣ u := by
            have hdvdZ : (r : ℤ) ∣ (p : ℤ) * (u : ℤ) := by
              have h1 : (r : ℤ) ∣ (d : ℤ) := by exact_mod_cast hr_dvd_d
              have h2 : (r : ℤ) ∣ (q : ℤ) * (v : ℤ) := dvd_mul_of_dvd_left (by exact_mod_cast hrq) _
              have h3 : (p : ℤ) * (u : ℤ) = (q : ℤ) * (v : ℤ) - (d : ℤ) := by linarith
              rw [h3]; exact dvd_sub h2 h1
            have hdvdN : r ∣ p * u := by exact_mod_cast hdvdZ
            exact (hr.dvd_mul.mp hdvdN).resolve_left hrp
          have hr_not_v : ¬ r ∣ v := fun hrv => hr.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd hr_dvd_u hrv)
          by_contra hgt
          have hgt' : (2 : ℕ).factorization r + h.factorization r + q.factorization r < δ := by
            have : p.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrp
            omega
          set α := (2 : ℕ).factorization r + q.factorization r
          have hα_lt : α < δ := by omega
          have h2qv_val : (2 * q * v).factorization r = α := by
            have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
            rw [hval_mul _ _ (by positivity) hv_ne, hval_mul _ _ (by norm_num) (by omega),
                Nat.factorization_eq_zero_of_not_dvd hr_not_v, add_zero]
          have hpow_not_dvd : ¬ r ^ (α + 1) ∣ 2 * q * v + d := by
            intro hdiv
            have hd_div : r ^ (α + 1) ∣ d :=
              dvd_trans (Nat.pow_dvd_pow r (by omega)) (Nat.ordProj_dvd d r)
            have hsum_div : r ^ (α + 1) ∣ 2 * q * v := (Nat.dvd_add_left hd_div).mp hdiv
            have hle := (hr.pow_dvd_iff_le_factorization (by
              have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
              positivity)).mp hsum_div
            omega
          have hsum_ne : 2 * q * v + d ≠ 0 := by omega
          have hsum_val : (2 * q * v + d).factorization r ≤ α := by
            by_contra hge
            exact hpow_not_dvd ((hr.pow_dvd_iff_le_factorization hsum_ne).mpr (by omega))
          have ha_val : 3 * δ ≤ (a * d ^ 3).factorization r := by
            rw [hval_mul _ _ (by omega) (by positivity), hval_pow]
            omega
          rw [heq_a, hval_mul _ _ (by positivity) hsum_ne, hval_mul _ _ (by omega) (by positivity),
              hval_pow, Nat.factorization_eq_zero_of_not_dvd hrp] at ha_val
          omega
        · have hr_not_v : ¬ r ∣ v := by
            intro hrv
            have hdvdZ : (r : ℤ) ∣ (p : ℤ) * (u : ℤ) := by
              have h1 : (r : ℤ) ∣ (d : ℤ) := by exact_mod_cast hr_dvd_d
              have h2 : (r : ℤ) ∣ (q : ℤ) * (v : ℤ) := dvd_mul_of_dvd_right (by exact_mod_cast hrv) _
              have h3 : (p : ℤ) * (u : ℤ) = (q : ℤ) * (v : ℤ) - (d : ℤ) := by linarith
              rw [h3]; exact dvd_sub h2 h1
            have hdvdN : r ∣ p * u := by exact_mod_cast hdvdZ
            have hru : r ∣ u := (hr.dvd_mul.mp hdvdN).resolve_left hrp
            exact hr.not_dvd_one (hcop_uv.gcd_eq_one ▸ Nat.dvd_gcd hru hrv)
          by_contra hgt
          have hgt' : (2 : ℕ).factorization r + h.factorization r < δ := by
            have : p.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrp
            have : q.factorization r = 0 := Nat.factorization_eq_zero_of_not_dvd hrq
            omega
          set α := (2 : ℕ).factorization r
          have hα_lt : α < δ := by omega
          have h2qv_val : (2 * q * v).factorization r = α := by
            have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
            rw [hval_mul _ _ (by positivity) hv_ne, hval_mul _ _ (by norm_num) (by omega),
                Nat.factorization_eq_zero_of_not_dvd hrq, Nat.factorization_eq_zero_of_not_dvd hr_not_v,
                add_zero, add_zero]
          have hpow_not_dvd : ¬ r ^ (α + 1) ∣ 2 * q * v + d := by
            intro hdiv
            have hd_div : r ^ (α + 1) ∣ d :=
              dvd_trans (Nat.pow_dvd_pow r (by omega)) (Nat.ordProj_dvd d r)
            have hsum_div : r ^ (α + 1) ∣ 2 * q * v := (Nat.dvd_add_left hd_div).mp hdiv
            have hle := (hr.pow_dvd_iff_le_factorization (by
              have hv_ne : v ≠ 0 := fun h0 => hr_not_v (h0 ▸ dvd_zero r)
              positivity)).mp hsum_div
            omega
          have hsum_ne : 2 * q * v + d ≠ 0 := by omega
          have hsum_val : (2 * q * v + d).factorization r ≤ α := by
            by_contra hge
            exact hpow_not_dvd ((hr.pow_dvd_iff_le_factorization hsum_ne).mpr (by omega))
          have ha_val : 3 * δ ≤ (a * d ^ 3).factorization r := by
            rw [hval_mul _ _ (by omega) (by positivity), hval_pow]
            omega
          rw [heq_a, hval_mul _ _ (by positivity) hsum_ne, hval_mul _ _ (by omega) (by positivity),
              hval_pow, Nat.factorization_eq_zero_of_not_dvd hrp] at ha_val
          omega
  · simp [Nat.factorization_eq_zero_of_not_prime _ hr]

private lemma card_separated_nat {S : Finset ℕ} {V : ℕ} {step : ℝ}
    (hstep : 0 < step)
    (hmem : ∀ v ∈ S, V ≤ v ∧ v < 2 * V)
    (hsep : ∀ v1 ∈ S, ∀ v2 ∈ S, v1 < v2 → step ≤ (v2 : ℝ) - (v1 : ℝ)) :
    (S.card : ℝ) ≤ 1 + (V : ℝ) / step := by
  by_cases hS : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS
    have h2 : 0 ≤ (V : ℝ) / step := by positivity
    linarith
  · have h2 : 2 ≤ S.card := by omega
    let L := S.sort (· ≤ ·)
    have hLlen : L.length = S.card := Finset.length_sort (· ≤ ·)
    have hLsorted : L.Pairwise (· ≤ ·) := S.pairwise_sort (· ≤ ·)
    have hLnodup : L.Nodup := S.sort_nodup (· ≤ ·)
    have h0_lt : 0 < L.length := by omega
    have hstep_ind : ∀ i : ℕ, (hi : i < L.length) →
        (i : ℝ) * step ≤ (L[i] : ℝ) - (L[0]'h0_lt : ℝ) := by
      intro i
      induction i with
      | zero => intro _; simp
      | succ m ih =>
        intro hm
        have hm1 : m < L.length := by omega
        have hprev := ih hm1
        have hle : L[m] ≤ L[m + 1] := List.pairwise_iff_getElem.mp hLsorted m (m + 1) hm1 hm (by omega)
        have hne : L[m] ≠ L[m + 1] := by
          intro heq
          have := (List.Nodup.getElem_inj_iff hLnodup).mp heq
          omega
        have hlt : L[m] < L[m + 1] := lt_of_le_of_ne hle hne
        have hm_mem : L[m] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm1)
        have hms_mem : L[m + 1] ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hm)
        have hgap := hsep _ hm_mem _ hms_mem hlt
        push_cast
        linarith
    have hlast_lt : S.card - 1 < L.length := by omega
    have hbound := hstep_ind (S.card - 1) hlast_lt
    have h0_mem : L[0]'h0_lt ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem h0_lt)
    have hlast_mem : L[S.card - 1]'hlast_lt ∈ S := (Finset.mem_sort (· ≤ ·)).mp (List.getElem_mem hlast_lt)
    have hlo : (V : ℝ) ≤ (L[0]'h0_lt : ℝ) := by exact_mod_cast (hmem _ h0_mem).1
    have hhi : (L[S.card - 1]'hlast_lt : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast le_of_lt (hmem _ hlast_mem).2
    have hdiff : ((S.card - 1 : ℕ) : ℝ) * step ≤ (V : ℝ) := by linarith
    have hcast : ((S.card - 1 : ℕ) : ℝ) = (S.card : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ S.card), Nat.cast_one]
    rw [hcast] at hdiff
    have hdiv : (S.card : ℝ) - 1 ≤ (V : ℝ) / step := (le_div_iff₀ hstep).mpr hdiff
    linarith

private lemma case3_v_step {a1 b1 u1 v1 a2 b2 u2 v2 h p q d : ℕ}
    (hh : 1 ≤ h) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop_pq : Nat.Coprime q p)
    (hlt : v1 < v2)
    (hd1 : (d : ℤ) = (q : ℤ) * (v1 : ℤ) - (p : ℤ) * (u1 : ℤ))
    (hd2 : (d : ℤ) = (q : ℤ) * (v2 : ℤ) - (p : ℤ) * (u2 : ℤ))
    (hea1 : a1 * d ^ 3 = h * p ^ 2 * (2 * q * v1 + d))
    (hea2 : a2 * d ^ 3 = h * p ^ 2 * (2 * q * v2 + d))
    (heb1 : b1 * d ^ 3 = h * q ^ 2 * (2 * p * u1 - d))
    (heb2 : b2 * d ^ 3 = h * q ^ 2 * (2 * p * u2 - d))
    (hle1 : d ≤ p * u1) (hle2 : d ≤ p * u2) :
    d ^ 3 ≤ 2 * h * q * (v2 - v1) := by
  have hZ_uv : (q : ℤ) * ((v2 : ℤ) - (v1 : ℤ)) = (p : ℤ) * ((u2 : ℤ) - (u1 : ℤ)) := by
    linarith only [hd1, hd2]
  have hu_lt : u1 < u2 := by
    have hqZ : (1 : ℤ) ≤ (q : ℤ) := by exact_mod_cast hq
    have hpZ : (1 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp
    have hvZ : (v1 : ℤ) < (v2 : ℤ) := by exact_mod_cast hlt
    have hpos : (0 : ℤ) < (p : ℤ) * ((u2 : ℤ) - (u1 : ℤ)) := by nlinarith only [hZ_uv, hqZ, hvZ]
    have huZ : (u1 : ℤ) < (u2 : ℤ) := by nlinarith only [hpos, hpZ]
    exact_mod_cast huZ
  have hdiff_uv : q * (v2 - v1) = p * (u2 - u1) := by
    have h1 : ((v2 - v1 : ℕ) : ℤ) = (v2 : ℤ) - (v1 : ℤ) := by omega
    have h2 : ((u2 - u1 : ℕ) : ℤ) = (u2 : ℤ) - (u1 : ℤ) := by omega
    have : (q : ℤ) * ((v2 - v1 : ℕ) : ℤ) = (p : ℤ) * ((u2 - u1 : ℕ) : ℤ) := by
      rw [h1, h2]; exact hZ_uv
    exact_mod_cast this
  have hp_dvd : p ∣ v2 - v1 := hcop_pq.symm.dvd_of_dvd_mul_left ⟨u2 - u1, hdiff_uv⟩
  rcases hp_dvd with ⟨k, hk⟩
  have hk_pos : 1 ≤ k := by
    apply Nat.pos_of_ne_zero
    intro h0
    rw [h0, mul_zero] at hk
    omega
  have hu_diff : u2 - u1 = q * k := by
    have : p * (u2 - u1) = p * (q * k) := by rw [← hdiff_uv, hk]; ring
    exact Nat.eq_of_mul_eq_mul_left hp this
  have hd3_dvd1 : d ^ 3 ∣ 2 * h * p ^ 3 * q * k := by
    have ha_le : a1 ≤ a2 := by
      have h1 : 2 * q * v1 + d ≤ 2 * q * v2 + d :=
        Nat.add_le_add_right (Nat.mul_le_mul_left (2 * q) (le_of_lt hlt)) d
      have h2 : a1 * d ^ 3 ≤ a2 * d ^ 3 := by rw [hea1, hea2]; exact Nat.mul_le_mul_left _ h1
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    refine ⟨a2 - a1, ?_⟩
    have hsub : (a2 - a1) * d ^ 3 = 2 * h * p ^ 2 * q * (v2 - v1) := by
      have e1 : (a1 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (p : ℤ) ^ 2 * (2 * (q : ℤ) * (v1 : ℤ) + (d : ℤ)) := by
        exact_mod_cast hea1
      have e2 : (a2 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (p : ℤ) ^ 2 * (2 * (q : ℤ) * (v2 : ℤ) + (d : ℤ)) := by
        exact_mod_cast hea2
      have hZ : ((a2 : ℤ) - (a1 : ℤ)) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) * ((v2 : ℤ) - (v1 : ℤ)) := by
        linear_combination e2 - e1
      have h1 : ((a2 - a1 : ℕ) : ℤ) = (a2 : ℤ) - (a1 : ℤ) := by omega
      have h2 : ((v2 - v1 : ℕ) : ℤ) = (v2 : ℤ) - (v1 : ℤ) := by omega
      have : ((a2 - a1 : ℕ) : ℤ) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) ^ 2 * (q : ℤ) * ((v2 - v1 : ℕ) : ℤ) := by
        rw [h1, h2]; exact hZ
      exact_mod_cast this
    rw [hk] at hsub
    calc
      2 * h * p ^ 3 * q * k = 2 * h * p ^ 2 * q * (p * k) := by ring
      _ = (a2 - a1) * d ^ 3 := hsub.symm
      _ = d ^ 3 * (a2 - a1) := by ring
  have hd3_dvd2 : d ^ 3 ∣ 2 * h * p * q ^ 3 * k := by
    have hb_le : b1 ≤ b2 := by
      have h1 : 2 * p * u1 - d ≤ 2 * p * u2 - d :=
        Nat.sub_le_sub_right (Nat.mul_le_mul_left (2 * p) (le_of_lt hu_lt)) d
      have h2 : b1 * d ^ 3 ≤ b2 * d ^ 3 := by rw [heb1, heb2]; exact Nat.mul_le_mul_left _ h1
      exact Nat.le_of_mul_le_mul_right h2 (by positivity)
    refine ⟨b2 - b1, ?_⟩
    have hsub : (b2 - b1) * d ^ 3 = 2 * h * p * q ^ 2 * (u2 - u1) := by
      have hle1' : d ≤ 2 * p * u1 :=
        calc d ≤ p * u1 := hle1
        _ ≤ 2 * (p * u1) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * p * u1 := by ring
      have hle2' : d ≤ 2 * p * u2 :=
        calc d ≤ p * u2 := hle2
        _ ≤ 2 * (p * u2) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * p * u2 := by ring
      have e1 : (b1 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * (2 * (p : ℤ) * (u1 : ℤ) - (d : ℤ)) := by
        have hs : ((2 * p * u1 - d : ℕ) : ℤ) = 2 * (p : ℤ) * (u1 : ℤ) - (d : ℤ) := by
          rw [Nat.cast_sub hle1']; push_cast; ring
        have e1' : (b1 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * ((2 * p * u1 - d : ℕ) : ℤ) := by
          exact_mod_cast heb1
        rw [hs] at e1'; exact e1'
      have e2 : (b2 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * (2 * (p : ℤ) * (u2 : ℤ) - (d : ℤ)) := by
        have hs : ((2 * p * u2 - d : ℕ) : ℤ) = 2 * (p : ℤ) * (u2 : ℤ) - (d : ℤ) := by
          rw [Nat.cast_sub hle2']; push_cast; ring
        have e2' : (b2 : ℤ) * (d : ℤ) ^ 3 = (h : ℤ) * (q : ℤ) ^ 2 * ((2 * p * u2 - d : ℕ) : ℤ) := by
          exact_mod_cast heb2
        rw [hs] at e2'; exact e2'
      have hZ : ((b2 : ℤ) - (b1 : ℤ)) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) * (q : ℤ) ^ 2 * ((u2 : ℤ) - (u1 : ℤ)) := by
        linear_combination e2 - e1
      have ha1 : ((b2 - b1 : ℕ) : ℤ) = (b2 : ℤ) - (b1 : ℤ) := by omega
      have ha2 : ((u2 - u1 : ℕ) : ℤ) = (u2 : ℤ) - (u1 : ℤ) := by omega
      have : ((b2 - b1 : ℕ) : ℤ) * (d : ℤ) ^ 3 =
          2 * (h : ℤ) * (p : ℤ) * (q : ℤ) ^ 2 * ((u2 - u1 : ℕ) : ℤ) := by
        rw [ha1, ha2]; exact hZ
      exact_mod_cast this
    rw [hu_diff] at hsub
    calc
      2 * h * p * q ^ 3 * k = 2 * h * p * q ^ 2 * (q * k) := by ring
      _ = (b2 - b1) * d ^ 3 := hsub.symm
      _ = d ^ 3 * (b2 - b1) := by ring
  have hd3_dvd : d ^ 3 ∣ 2 * h * p * q * k := by
    have hgcd : d ^ 3 ∣ Nat.gcd ((2 * h * p * q * k) * p ^ 2) ((2 * h * p * q * k) * q ^ 2) := by
      apply Nat.dvd_gcd
      · convert hd3_dvd1 using 1; ring
      · convert hd3_dvd2 using 1; ring
    rw [Nat.gcd_mul_left, (hcop_pq.symm.pow 2 2).gcd_eq_one, mul_one] at hgcd
    exact hgcd
  have hd3_le : d ^ 3 ≤ 2 * h * p * q * k := Nat.le_of_dvd (by positivity) hd3_dvd
  rw [hk]
  calc
    d ^ 3 ≤ 2 * h * p * q * k := hd3_le
    _ = 2 * h * q * (p * k) := by ring

private lemma case3_fixed_pqd_card {X U V h p q d : ℕ}
    (hX : 1 ≤ X) (hU : 1 ≤ U) (hV : 1 ≤ V) (hh : 1 ≤ h) (hp : 1 ≤ p) (hq : 1 ≤ q) (hd : 1 ≤ d)
    (hcop_pq : Nat.Coprime q p)
    (hUV2 : X ≤ (U * V) ^ 2)
    (hq_lo : U * p < 6 * V * q)
    (S : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hS : S ⊆ diagSet X U V h)
    (hcube : ∀ t ∈ S,
      (d : ℤ) = (q : ℤ) * (t.2.2 : ℤ) - (p : ℤ) * (t.2.1 : ℤ) ∧
      t.1.1 * d ^ 3 = h * p ^ 2 * (2 * q * t.2.2 + d) ∧
      t.1.2 * d ^ 3 = h * q ^ 2 * (2 * p * t.2.1 - d) ∧
      d ≤ p * t.2.1) :
    (S.card : ℝ) ≤ 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
  by_cases hS0 : S.card ≤ 1
  · have h1 : (S.card : ℝ) ≤ 1 := by exact_mod_cast hS0
    have h2 : 0 ≤ 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) := by positivity
    linarith
  · obtain ⟨t0, ht0⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have ht0_d := hS ht0
    rcases mem_filter.mp ht0_d with ⟨hm0, _, _⟩
    rcases mem_product.mp hm0 with ⟨hab0, huv0⟩
    have ha0_hi : t0.1.1 ≤ X / U ^ 2 := (mem_Icc.mp (mem_product.mp hab0).1).2
    have hb0_hi : t0.1.2 ≤ X / V ^ 2 := (mem_Icc.mp (mem_product.mp hab0).2).2
    have hu0_lo : U ≤ t0.2.1 := (mem_Ico.mp (mem_product.mp huv0).1).1
    have hv0_lo : V ≤ t0.2.2 := (mem_Ico.mp (mem_product.mp huv0).2).1
    rcases hcube t0 ht0 with ⟨_, hea0, heb0, hd_le0⟩
    have hda : 2 * h * U ^ 2 * V * p ^ 2 * q ≤ d ^ 3 * X := by
      have haX : t0.1.1 * U ^ 2 ≤ X :=
        le_trans (Nat.mul_le_mul_right (U ^ 2) ha0_hi) (Nat.div_mul_le_self X (U ^ 2))
      have h1 : 2 * h * p ^ 2 * q * V ≤ t0.1.1 * d ^ 3 := by
        rw [hea0]
        have h2 : 2 * q * V ≤ 2 * q * t0.2.2 + d :=
          le_trans (Nat.mul_le_mul_left (2 * q) hv0_lo) (Nat.le_add_right _ d)
        calc
          2 * h * p ^ 2 * q * V = h * p ^ 2 * (2 * q * V) := by ring
          _ ≤ h * p ^ 2 * (2 * q * t0.2.2 + d) := Nat.mul_le_mul_left _ h2
      calc
        2 * h * U ^ 2 * V * p ^ 2 * q = (2 * h * p ^ 2 * q * V) * U ^ 2 := by ring
        _ ≤ (t0.1.1 * d ^ 3) * U ^ 2 := Nat.mul_le_mul_right _ h1
        _ = d ^ 3 * (t0.1.1 * U ^ 2) := by ring
        _ ≤ d ^ 3 * X := Nat.mul_le_mul_left _ haX
    have hdb : h * U * V ^ 2 * p * q ^ 2 ≤ d ^ 3 * X := by
      have hbX : t0.1.2 * V ^ 2 ≤ X :=
        le_trans (Nat.mul_le_mul_right (V ^ 2) hb0_hi) (Nat.div_mul_le_self X (V ^ 2))
      have h1 : h * q ^ 2 * (p * U) ≤ t0.1.2 * d ^ 3 := by
        rw [heb0]
        have h2 : p * U ≤ 2 * p * t0.2.1 - d := by
          have hpu : p * U ≤ p * t0.2.1 := Nat.mul_le_mul_left p hu0_lo
          have h2p : 2 * p * t0.2.1 = p * t0.2.1 + p * t0.2.1 := by ring
          omega
        exact Nat.mul_le_mul_left _ h2
      calc
        h * U * V ^ 2 * p * q ^ 2 = (h * q ^ 2 * (p * U)) * V ^ 2 := by ring
        _ ≤ (t0.1.2 * d ^ 3) * V ^ 2 := Nat.mul_le_mul_right _ h1
        _ = d ^ 3 * (t0.1.2 * V ^ 2) := by ring
        _ ≤ d ^ 3 * X := Nat.mul_le_mul_left _ hbX
    have hd6 : 2 * h ^ 2 * U ^ 3 * V ^ 3 * p ^ 3 * q ^ 3 ≤ d ^ 6 * X ^ 2 := by
      have hmul := Nat.mul_le_mul hda hdb
      calc
        2 * h ^ 2 * U ^ 3 * V ^ 3 * p ^ 3 * q ^ 3 =
            (2 * h * U ^ 2 * V * p ^ 2 * q) * (h * U * V ^ 2 * p * q ^ 2) := by ring
        _ ≤ (d ^ 3 * X) * (d ^ 3 * X) := hmul
        _ = d ^ 6 * X ^ 2 := by ring
    let vof : ((ℕ × ℕ) × (ℕ × ℕ)) → ℕ := fun t => t.2.2
    have hinj : Set.InjOn vof S := by
      intro t1 ht1 t2 ht2 hveq
      have hd1 := (hcube t1 ht1).1
      have hd2 := (hcube t2 ht2).1
      have huZ : (p : ℤ) * (t1.2.1 : ℤ) = (p : ℤ) * (t2.2.1 : ℤ) := by
        have hveqZ : (t1.2.2 : ℤ) = (t2.2.2 : ℤ) := by exact_mod_cast hveq
        rw [hveqZ] at hd1
        linarith only [hd1, hd2]
      have huN : t1.2.1 = t2.2.1 := by
        have : (t1.2.1 : ℤ) = (t2.2.1 : ℤ) := mul_left_cancel₀ (by omega : (p : ℤ) ≠ 0) huZ
        exact_mod_cast this
      exact diagSet_unique_ab hUV2 (hS ht1) (hS ht2) huN hveq
    have hcard_eq : S.card = (S.image vof).card := (Finset.card_image_of_injOn hinj).symm
    let step : ℝ := (d : ℝ) ^ 3 / (2 * (h : ℝ) * (q : ℝ))
    have hstep_pos : 0 < step := by positivity
    have hsep : ∀ v1 ∈ S.image vof, ∀ v2 ∈ S.image vof, v1 < v2 → step ≤ (v2 : ℝ) - (v1 : ℝ) := by
      intro v1 hv1 v2 hv2 hlt
      rcases mem_image.mp hv1 with ⟨t1, ht1, rfl⟩
      rcases mem_image.mp hv2 with ⟨t2, ht2, rfl⟩
      rcases hcube t1 ht1 with ⟨hd1, hea1, heb1, hle1⟩
      rcases hcube t2 ht2 with ⟨hd2, hea2, heb2, hle2⟩
      have hdiff_ge : d ^ 3 ≤ 2 * h * q * (t2.2.2 - t1.2.2) :=
        case3_v_step hh hp hq hd hcop_pq hlt hd1 hd2 hea1 hea2 heb1 heb2 hle1 hle2
      have hdiff_R : (d : ℝ) ^ 3 ≤ 2 * (h : ℝ) * (q : ℝ) * ((t2.2.2 : ℝ) - (t1.2.2 : ℝ)) := by
        have h1 : ((t2.2.2 - t1.2.2 : ℕ) : ℝ) = (t2.2.2 : ℝ) - (t1.2.2 : ℝ) := by
          exact_mod_cast Nat.cast_sub (le_of_lt hlt)
        have h2 : (d : ℝ) ^ 3 ≤ 2 * (h : ℝ) * (q : ℝ) * ((t2.2.2 - t1.2.2 : ℕ) : ℝ) := by
          exact_mod_cast hdiff_ge
        rwa [h1] at h2
      dsimp [step]
      exact (div_le_iff₀ (by positivity : (0 : ℝ) < 2 * (h : ℝ) * (q : ℝ))).mpr (by linarith only [hdiff_R])
    have hcard_bd : ((S.image vof).card : ℝ) ≤ 1 + (V : ℝ) / step := by
      apply card_separated_nat hstep_pos
      · intro v hv
        rcases mem_image.mp hv with ⟨t, ht, rfl⟩
        have hm := (mem_filter.mp (hS ht)).1
        exact mem_Ico.mp (mem_product.mp (mem_product.mp hm).2).2
      · exact hsep
    have hVstep : (V : ℝ) / step ≤ 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) := by
      have hsq : ((V : ℝ) / step) ^ 2 ≤ (4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) ^ 2 := by
        dsimp [step]
        rw [div_div_eq_mul_div, div_pow, div_pow]
        rw [div_le_div_iff₀ (by positivity) (by positivity)]
        have hd6R : 2 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 3 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3 ≤
            (d : ℝ) ^ 6 * (X : ℝ) ^ 2 := by exact_mod_cast hd6
        have hqR : (U : ℝ) * (p : ℝ) ≤ 6 * (V : ℝ) * (q : ℝ) := by exact_mod_cast le_of_lt hq_lo
        have hstep1 :
            ((V : ℝ) * (2 * (h : ℝ) * (q : ℝ))) ^ 2 * ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) ^ 2 =
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * ((U : ℝ) * (p : ℝ)) := by ring
        have hstep2 :
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * ((U : ℝ) * (p : ℝ)) ≤
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * (6 * (V : ℝ) * (q : ℝ)) :=
          mul_le_mul_of_nonneg_left hqR (by positivity)
        have hstep3 :
            4 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 2 * (p : ℝ) ^ 3 * (q : ℝ) ^ 2 * (6 * (V : ℝ) * (q : ℝ)) =
            12 * (2 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 3 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3) := by ring
        have hstep4 :
            12 * (2 * (h : ℝ) ^ 2 * (U : ℝ) ^ 3 * (V : ℝ) ^ 3 * (p : ℝ) ^ 3 * (q : ℝ) ^ 3) ≤
            12 * ((d : ℝ) ^ 6 * (X : ℝ) ^ 2) := mul_le_mul_of_nonneg_left hd6R (by norm_num)
        have hstep5 : 12 * ((d : ℝ) ^ 6 * (X : ℝ) ^ 2) ≤ (4 * (X : ℝ)) ^ 2 * ((d : ℝ) ^ 3) ^ 2 := by
          have : (4 * (X : ℝ)) ^ 2 * ((d : ℝ) ^ 3) ^ 2 = 16 * ((d : ℝ) ^ 6 * (X : ℝ) ^ 2) := by ring
          rw [this]; nlinarith [show (0 : ℝ) ≤ (d : ℝ) ^ 6 * (X : ℝ) ^ 2 by positivity]
        linarith
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsq
    rw [hcard_eq]
    linarith

/-! Section 6: Modular decomposition for large X and OMA.solution -/

private def vecOf (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ × ℤ × ℤ × ℤ :=
  ((t.1.1 : ℤ) * (t.2.2 : ℤ), (t.1.1 : ℤ) * (t.2.1 : ℤ),
   (t.1.2 : ℤ) * (t.2.2 : ℤ), (t.1.2 : ℤ) * (t.2.1 : ℤ))

private noncomputable def patchW (U V M : ℕ) : ℝ :=
  3 * (U : ℝ) / (2 * (M : ℝ) * (V : ℝ))

private noncomputable def patchT0 (U V M idx : ℕ) : ℝ :=
  (U : ℝ) / (2 * (V : ℝ)) + (idx : ℝ) * patchW U V M

open Classical in
private noncomputable def patchSet (X U V h M idx : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
  (diagSet X U V h).filter fun t =>
    patchT0 U V M idx ≤ (t.2.1 : ℝ) / (t.2.2 : ℝ) ∧
    (t.2.1 : ℝ) / (t.2.2 : ℝ) ≤ patchT0 U V M idx + patchW U V M

private def PQset (U V Q : ℕ) : Finset (ℕ × ℕ) :=
  ((Icc 1 Q) ×ˢ (Icc 1 (6 * U * Q / V + 1))).filter fun qp =>
    Nat.Coprime qp.2 qp.1 ∧ U * qp.1 < 6 * V * qp.2 ∧ V * qp.2 < 6 * U * qp.1

private def isCase3 (U V h Q : ℕ) (t : (ℕ × ℕ) × (ℕ × ℕ)) : Prop :=
  ∃ pq ∈ PQset U V Q, ∃ d ∈ (2 * h * pq.1 * pq.2).divisors,
    (d : ℤ) = (pq.2 : ℤ) * (t.2.2 : ℤ) - (pq.1 : ℤ) * (t.2.1 : ℤ) ∧
    t.1.1 * d ^ 3 = h * pq.1 ^ 2 * (2 * pq.2 * t.2.2 + d) ∧
    t.1.2 * d ^ 3 = h * pq.2 ^ 2 * (2 * pq.1 * t.2.1 - d) ∧
    d ≤ pq.1 * t.2.1

private lemma patch_cover {X U V h M : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hMpos : 0 < M) :
    diagSet X U V h ⊆ (range M).biUnion (patchSet X U V h M) := by
  classical
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  intro t ht
  have hm := (mem_filter.mp ht).1
  rcases mem_product.mp (mem_product.mp hm).2 with ⟨hu, hv⟩
  have hu_lo : (U : ℝ) ≤ (t.2.1 : ℝ) := by exact_mod_cast (mem_Ico.mp hu).1
  have hu_hi : (t.2.1 : ℝ) < 2 * (U : ℝ) := by exact_mod_cast (mem_Ico.mp hu).2
  have hv_lo : (V : ℝ) ≤ (t.2.2 : ℝ) := by exact_mod_cast (mem_Ico.mp hv).1
  have hv_hi : (t.2.2 : ℝ) < 2 * (V : ℝ) := by exact_mod_cast (mem_Ico.mp hv).2
  have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by linarith
  set r : ℝ := (t.2.1 : ℝ) / (t.2.2 : ℝ)
  have hr_lo : (U : ℝ) / (2 * (V : ℝ)) ≤ r := by
    dsimp [r]; rw [div_le_div_iff₀ (by positivity) hv_pos]; nlinarith
  have hr_hi : r ≤ 2 * (U : ℝ) / (V : ℝ) := by
    dsimp [r]; rw [div_le_div_iff₀ hv_pos hVR]; nlinarith
  let idx := min (M - 1) ⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊
  have hidx_lt : idx < M := by dsimp [idx]; omega
  have htop : (r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M ≤ (M : ℝ) := by
    rw [div_le_iff₀ hWI_pos]
    have : (M : ℝ) * patchW U V M = 3 * (U : ℝ) / (2 * (V : ℝ)) := by
      dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
    rw [this]
    have h2U : 2 * (U : ℝ) / (V : ℝ) - (U : ℝ) / (2 * (V : ℝ)) = 3 * (U : ℝ) / (2 * (V : ℝ)) := by ring
    linarith
  have hmem_p : t ∈ patchSet X U V h M idx := by
    dsimp [patchSet]
    refine mem_filter.mpr ⟨ht, ?_, ?_⟩
    · have hle : (idx : ℝ) ≤ (r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M := by
        have h1 : (idx : ℝ) ≤ (⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊ : ℝ) := by
          dsimp [idx]; exact_mod_cast Nat.min_le_right _ _
        exact h1.trans (Nat.floor_le (div_nonneg (by linarith) hWI_pos.le))
      have hmul := (le_div_iff₀ hWI_pos).mp hle
      dsimp [patchT0]; linarith
    · by_cases hfl : ⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊ ≤ M - 1
      · have hidx_eq : idx = ⌊(r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M⌋₊ := Nat.min_eq_right hfl
        have hlt' : (r - (U : ℝ) / (2 * (V : ℝ))) / patchW U V M < (idx : ℝ) + 1 := by
          rw [hidx_eq]; exact Nat.lt_floor_add_one _
        have hmul := (div_lt_iff₀ hWI_pos).mp hlt'
        dsimp [patchT0]; linarith
      · have hidx_eq : idx = M - 1 := Nat.min_eq_left (by omega)
        have hM1 : (idx : ℝ) + 1 = (M : ℝ) := by
          rw [hidx_eq]; exact_mod_cast (show M - 1 + 1 = M by omega)
        have hmul : r - (U : ℝ) / (2 * (V : ℝ)) ≤ (M : ℝ) * patchW U V M := (div_le_iff₀ hWI_pos).mp htop
        dsimp [patchT0]; rw [← hM1] at hmul; linarith
  exact mem_biUnion.mpr ⟨idx, mem_range.mpr hidx_lt, hmem_p⟩

private lemma vecOf_bound {X U V h : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V)
    (hU_lo : X ^ 28 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 40)
    (hV_lo : X ^ 28 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 40) :
    ∀ t ∈ diagSet X U V h,
      |(vecOf t).1| ≤ 2 * (X : ℤ) ∧ |(vecOf t).2.1| ≤ 2 * (X : ℤ) ∧
      |(vecOf t).2.2.1| ≤ 2 * (X : ℤ) ∧ |(vecOf t).2.2.2| ≤ 2 * (X : ℤ) := by
  have hV_le_U2 : V ≤ U ^ 2 := by
    have h100 : V ^ 100 ≤ (U ^ 2) ^ 100 := by
      calc
        V ^ 100 ≤ X ^ 40 := hV_hi
        _ ≤ X ^ 56 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 28) ^ 2 := by rw [← pow_mul]
        _ ≤ (U ^ 100) ^ 2 := Nat.pow_le_pow_left hU_lo 2
        _ = (U ^ 2) ^ 100 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h100
  have hU_le_V2 : U ≤ V ^ 2 := by
    have h100 : U ^ 100 ≤ (V ^ 2) ^ 100 := by
      calc
        U ^ 100 ≤ X ^ 40 := hU_hi
        _ ≤ X ^ 56 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 28) ^ 2 := by rw [← pow_mul]
        _ ≤ (V ^ 100) ^ 2 := Nat.pow_le_pow_left hV_lo 2
        _ = (V ^ 2) ^ 100 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h100
  intro t ht
  rcases mem_filter.mp ht with ⟨hm, _, _⟩
  rcases mem_product.mp hm with ⟨hab, huv⟩
  have ha_hi : t.1.1 ≤ X / U ^ 2 := (mem_Icc.mp (mem_product.mp hab).1).2
  have hb_hi : t.1.2 ≤ X / V ^ 2 := (mem_Icc.mp (mem_product.mp hab).2).2
  have hu_hi : t.2.1 < 2 * U := (mem_Ico.mp (mem_product.mp huv).1).2
  have hv_hi : t.2.2 < 2 * V := (mem_Ico.mp (mem_product.mp huv).2).2
  have haU2 : t.1.1 * U ^ 2 ≤ X :=
    le_trans (Nat.mul_le_mul_right (U ^ 2) ha_hi) (Nat.div_mul_le_self X (U ^ 2))
  have hbV2 : t.1.2 * V ^ 2 ≤ X :=
    le_trans (Nat.mul_le_mul_right (V ^ 2) hb_hi) (Nat.div_mul_le_self X (V ^ 2))
  have h1 : t.1.1 * t.2.2 ≤ 2 * X := by
    calc
      t.1.1 * t.2.2 ≤ t.1.1 * (2 * V) := Nat.mul_le_mul_left _ (le_of_lt hv_hi)
      _ ≤ t.1.1 * (2 * U ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hV_le_U2)
      _ = 2 * (t.1.1 * U ^ 2) := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left 2 haU2
  have h2 : t.1.1 * t.2.1 ≤ 2 * X := by
    have hUU2 : U ≤ U ^ 2 := Nat.le_self_pow (by norm_num) U
    calc
      t.1.1 * t.2.1 ≤ t.1.1 * (2 * U) := Nat.mul_le_mul_left _ (le_of_lt hu_hi)
      _ ≤ t.1.1 * (2 * U ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hUU2)
      _ = 2 * (t.1.1 * U ^ 2) := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left 2 haU2
  have h3 : t.1.2 * t.2.2 ≤ 2 * X := by
    have hVV2 : V ≤ V ^ 2 := Nat.le_self_pow (by norm_num) V
    calc
      t.1.2 * t.2.2 ≤ t.1.2 * (2 * V) := Nat.mul_le_mul_left _ (le_of_lt hv_hi)
      _ ≤ t.1.2 * (2 * V ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hVV2)
      _ = 2 * (t.1.2 * V ^ 2) := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left 2 hbV2
  have h4 : t.1.2 * t.2.1 ≤ 2 * X := by
    calc
      t.1.2 * t.2.1 ≤ t.1.2 * (2 * U) := Nat.mul_le_mul_left _ (le_of_lt hu_hi)
      _ ≤ t.1.2 * (2 * V ^ 2) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_left 2 hU_le_V2)
      _ = 2 * (t.1.2 * V ^ 2) := by ring
      _ ≤ 2 * X := Nat.mul_le_mul_left 2 hbV2
  refine ⟨?_, ?_, ?_, ?_⟩
  · dsimp [vecOf]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast h1
  · dsimp [vecOf]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast h2
  · dsimp [vecOf]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast h3
  · dsimp [vecOf]; rw [abs_of_nonneg (by positivity)]; exact_mod_cast h4

private lemma det4_zero_on_patch {X U V h M idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hh6000 : h ^ 6000 ≤ X) (hUV2 : X ≤ (U * V) ^ 2) (hUV_lt_X : U * V ≤ X)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    {s1 s2 s3 s4 : (ℕ × ℕ) × (ℕ × ℕ)}
    (hs1 : s1 ∈ patchSet X U V h M idx) (hs2 : s2 ∈ patchSet X U V h M idx)
    (hs3 : s3 ∈ patchSet X U V h M idx) (hs4 : s4 ∈ patchSet X U V h M idx) :
    det4Z (vecOf s1) (vecOf s2) (vecOf s3) (vecOf s4) = 0 := by
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hhR : (0 : ℝ) < (h : ℝ) := by exact_mod_cast (show 0 < h by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  have hparam : ∀ s ∈ patchSet X U V h M idx,
      let A : ℝ := (s.1.1 : ℝ) * (s.2.2 : ℝ)
      let E : ℝ := (h : ℝ) / (s.2.2 : ℝ)
      let r : ℝ := (s.2.1 : ℝ) / (s.2.2 : ℝ)
      ((vecOf s).1 : ℝ) = A ∧ ((vecOf s).2.1 : ℝ) = A * r ∧
      ((vecOf s).2.2.1 : ℝ) = A * r ^ 2 - E ∧ ((vecOf s).2.2.2 : ℝ) = A * r ^ 3 - E * r ∧
      (0 ≤ A ∧ A ≤ 2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ∧
      (0 ≤ E ∧ E ≤ (h : ℝ) / (V : ℝ)) ∧
      (0 ≤ r ∧ r ≤ 2 * (U : ℝ) / (V : ℝ)) ∧
      (patchT0 U V M idx ≤ r ∧ r ≤ patchT0 U V M idx + patchW U V M) := by
    intro s hs
    dsimp [patchSet] at hs
    rcases mem_filter.mp hs with ⟨hsd, hlo, hhi⟩
    rcases mem_filter.mp hsd with ⟨hm, _, heqs⟩
    rcases mem_product.mp hm with ⟨hab, huv⟩
    have ha_hi : s.1.1 ≤ X / U ^ 2 := (mem_Icc.mp (mem_product.mp hab).1).2
    have hu_hi : s.2.1 < 2 * U := (mem_Ico.mp (mem_product.mp huv).1).2
    have hv_lo : V ≤ s.2.2 := (mem_Ico.mp (mem_product.mp huv).2).1
    have hv_hi : s.2.2 < 2 * V := (mem_Ico.mp (mem_product.mp huv).2).2
    have hv_pos : (0 : ℝ) < (s.2.2 : ℝ) := by exact_mod_cast (show 0 < s.2.2 by omega)
    have heqR : (s.1.1 : ℝ) * (s.2.1 : ℝ) ^ 2 = (s.1.2 : ℝ) * (s.2.2 : ℝ) ^ 2 + (h : ℝ) := by
      exact_mod_cast heqs
    have haR : (s.1.1 : ℝ) * (U : ℝ) ^ 2 ≤ (X : ℝ) := by
      have haU2 : s.1.1 * U ^ 2 ≤ X :=
        le_trans (Nat.mul_le_mul_right (U ^ 2) ha_hi) (Nat.div_mul_le_self X (U ^ 2))
      exact_mod_cast haU2
    refine ⟨by simp [vecOf], ?_, ?_, ?_, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨by positivity, ?_⟩, ⟨hlo, hhi⟩⟩
    · dsimp [vecOf]; push_cast; field_simp [hv_pos.ne']
    · dsimp [vecOf]; push_cast; field_simp [hv_pos.ne']; linarith only [heqR]
    · dsimp [vecOf]; push_cast; field_simp [hv_pos.ne']; linear_combination -(s.2.1 : ℝ) * heqR
    · rw [le_div_iff₀ (by positivity)]
      have hv2 : (s.2.2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast le_of_lt hv_hi
      have hmul := mul_le_mul haR hv2 hv_pos.le (by positivity)
      linarith only [hmul, show (s.1.1 : ℝ) * (s.2.2 : ℝ) * (U : ℝ) ^ 2 = (s.1.1 : ℝ) * (U : ℝ) ^ 2 * (s.2.2 : ℝ) by ring,
                     show (X : ℝ) * (2 * (V : ℝ)) = 2 * (X : ℝ) * (V : ℝ) by ring]
    · exact div_le_div_of_nonneg_left hhR.le hVR (by exact_mod_cast hv_lo)
    · rw [div_le_div_iff₀ hv_pos hVR]
      have hu2 : (s.2.1 : ℝ) ≤ 2 * (U : ℝ) := by exact_mod_cast le_of_lt hu_hi
      have hv1 : (V : ℝ) ≤ (s.2.2 : ℝ) := by exact_mod_cast hv_lo
      nlinarith only [hu2, hv1, hVR, hUR]
  have p1 := hparam s1 hs1
  have p2 := hparam s2 hs2
  have p3 := hparam s3 hs3
  have p4 := hparam s4 hs4
  have hdiff : ∀ {r1 r2 : ℝ}, (patchT0 U V M idx ≤ r1 ∧ r1 ≤ patchT0 U V M idx + patchW U V M) →
      (patchT0 U V M idx ≤ r2 ∧ r2 ≤ patchT0 U V M idx + patchW U V M) → |r2 - r1| ≤ patchW U V M := by
    intro r1 r2 h1 h2; rw [abs_le]; constructor <;> linarith only [h1.1, h1.2, h2.1, h2.2]
  have hdet_lt1 : |(det4Z (vecOf s1) (vecOf s2) (vecOf s3) (vecOf s4) : ℝ)| < 1 := by
    rw [det4Z_cast]
    rw [p1.1, p1.2.1, p1.2.2.1, p1.2.2.2.1,
        p2.1, p2.2.1, p2.2.2.1, p2.2.2.2.1,
        p3.1, p3.2.1, p3.2.2.1, p3.2.2.2.1,
        p4.1, p4.2.1, p4.2.2.1, p4.2.2.2.1]
    have hbd := det4R_bound
      (Amax := 2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2)
      (Emax := (h : ℝ) / (V : ℝ))
      (Tmax := 2 * (U : ℝ) / (V : ℝ))
      (Dmax := patchW U V M)
      (by positivity) (by positivity) (by positivity) hWI_pos.le
      p1.2.2.2.2.1 p2.2.2.2.2.1 p3.2.2.2.2.1 p4.2.2.2.2.1
      p1.2.2.2.2.2.1 p2.2.2.2.2.2.1 p3.2.2.2.2.2.1 p4.2.2.2.2.2.1
      p1.2.2.2.2.2.2.1 p2.2.2.2.2.2.2.1 p3.2.2.2.2.2.2.1 p4.2.2.2.2.2.2.1
      (hdiff p1.2.2.2.2.2.2.2 p2.2.2.2.2.2.2.2)
      (hdiff p1.2.2.2.2.2.2.2 p3.2.2.2.2.2.2.2)
      (hdiff p1.2.2.2.2.2.2.2 p4.2.2.2.2.2.2.2)
      (hdiff p2.2.2.2.2.2.2.2 p3.2.2.2.2.2.2.2)
      (hdiff p2.2.2.2.2.2.2.2 p4.2.2.2.2.2.2.2)
      (hdiff p3.2.2.2.2.2.2.2 p4.2.2.2.2.2.2.2)
    have hM_specR : 8000 * (h : ℝ) * (X : ℝ) ^ 3 < (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 := by
      exact_mod_cast hM_spec
    have hUV_lt_XR : (U : ℝ) * (V : ℝ) ≤ (X : ℝ) := by exact_mod_cast hUV_lt_X
    have hterm1 : (2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ^ 4 * (patchW U V M) ^ 6 < 1 / 3 := by
      have hrew : (2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ^ 4 * (patchW U V M) ^ 6 =
          729 * (X : ℝ) ^ 4 / (4 * (M : ℝ) ^ 6 * ((U : ℝ) * (V : ℝ)) ^ 2) := by
        dsimp [patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      have hsq : (8000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 2 < ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 2 :=
        pow_lt_pow_left₀ hM_specR (by positivity) (by norm_num)
      have hh1R : (1 : ℝ) ≤ (h : ℝ) := by exact_mod_cast hh1
      have hX6 : (X : ℝ) ^ 4 * ((U : ℝ) * (V : ℝ)) ^ 2 ≤ (X : ℝ) ^ 6 := by
        have h1 : ((U : ℝ) * (V : ℝ)) ^ 2 ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hUV_lt_XR 2
        have h2 := mul_le_mul_of_nonneg_left h1 (show (0 : ℝ) ≤ (X : ℝ) ^ 4 by positivity)
        linarith only [h2, show (X : ℝ) ^ 4 * (X : ℝ) ^ 2 = (X : ℝ) ^ 6 by ring]
      have h64 : 64000000 * (X : ℝ) ^ 6 ≤ (8000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 2 := by
        have h1 : (1 : ℝ) ≤ (h : ℝ) ^ 2 := one_le_pow₀ hh1R
        have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ 64000000 * (X : ℝ) ^ 6 by positivity)
        linarith only [h2, show (8000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 2 = (h : ℝ) ^ 2 * (64000000 * (X : ℝ) ^ 6) by ring]
      have hbig : 3 * 729 * (X : ℝ) ^ 4 * ((U : ℝ) * (V : ℝ)) ^ 2 <
          4 * ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 2 := by
        linarith only [hX6, h64, hsq, show (0 : ℝ) ≤ (X : ℝ) ^ 6 by positivity]
      have hring : 4 * ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 2 =
          (4 * (M : ℝ) ^ 6 * ((U : ℝ) * (V : ℝ)) ^ 2) * ((U : ℝ) * (V : ℝ)) ^ 2 := by ring
      rw [hring] at hbig
      have hUV2_pos : (0 : ℝ) < ((U : ℝ) * (V : ℝ)) ^ 2 := by positivity
      have hcancel : 3 * 729 * (X : ℝ) ^ 4 < 4 * (M : ℝ) ^ 6 * ((U : ℝ) * (V : ℝ)) ^ 2 :=
        lt_of_mul_lt_mul_right hbig hUV2_pos.le
      linarith only [hcancel]
    have hterm2 : 16 * ((h : ℝ) / (V : ℝ)) * (2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ^ 3 *
        (patchW U V M) ^ 3 * (2 * (U : ℝ) / (V : ℝ)) < 1 / 3 := by
      have hrew : 16 * ((h : ℝ) / (V : ℝ)) * (2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ^ 3 *
          (patchW U V M) ^ 3 * (2 * (U : ℝ) / (V : ℝ)) =
          864 * (h : ℝ) * (X : ℝ) ^ 3 / ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) := by
        dsimp [patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew, div_lt_iff₀ (by positivity)]
      linarith only [hM_specR, show (0 : ℝ) ≤ (h : ℝ) * (X : ℝ) ^ 3 by positivity]
    have hterm3 : 6 * ((h : ℝ) / (V : ℝ)) ^ 2 * (2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ^ 2 *
        (patchW U V M) ^ 2 < 1 / 3 := by
      have hrew : 6 * ((h : ℝ) / (V : ℝ)) ^ 2 * (2 * (X : ℝ) * (V : ℝ) / (U : ℝ) ^ 2) ^ 2 *
          (patchW U V M) ^ 2 = 54 * (h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((M : ℝ) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2) := by
        dsimp [patchW]; field_simp [hUR.ne', hVR.ne', hMR.ne']; ring
      rw [hrew]
      have hcube : (54 * (h : ℝ) ^ 2 * (X : ℝ) ^ 2 / ((M : ℝ) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2)) ^ 3 < (1 / 3 : ℝ) ^ 3 := by
        rw [div_pow, div_lt_iff₀ (by positivity)]
        have hsq : (8000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 2 < ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 2 :=
          pow_lt_pow_left₀ hM_specR (by positivity) (by norm_num)
        have hh4 : (h : ℝ) ^ 4 ≤ ((U : ℝ) * (V : ℝ)) ^ 2 := by
          have h1 : h ^ 4 ≤ X := le_trans (Nat.pow_le_pow_right hh1 (by norm_num : 4 ≤ 6000)) hh6000
          have h2 : h ^ 4 ≤ (U * V) ^ 2 := le_trans h1 hUV2
          exact_mod_cast h2
        have h1 : ((M : ℝ) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 3 =
            ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2 := by ring
        rw [h1]
        have h2 : (8000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2 <
            ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2 :=
          mul_lt_mul_of_pos_right hsq (by positivity)
        have h3 : (54 * (h : ℝ) ^ 2 * (X : ℝ) ^ 2) ^ 3 = 157464 * (h : ℝ) ^ 2 * (X : ℝ) ^ 6 * (h : ℝ) ^ 4 := by ring
        have h4 : (54 * (h : ℝ) ^ 2 * (X : ℝ) ^ 2) ^ 3 ≤
            157464 * (h : ℝ) ^ 2 * (X : ℝ) ^ 6 * ((U : ℝ) * (V : ℝ)) ^ 2 := by
          rw [h3]; exact mul_le_mul_of_nonneg_left hh4 (by positivity)
        have h5 : (1 / 3 : ℝ) ^ 3 * ((8000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 2 * ((U : ℝ) * (V : ℝ)) ^ 2) =
            (64000000 / 27 : ℝ) * (h : ℝ) ^ 2 * (X : ℝ) ^ 6 * ((U : ℝ) * (V : ℝ)) ^ 2 := by ring
        have hpos6 : (0 : ℝ) < (h : ℝ) ^ 2 * (X : ℝ) ^ 6 * ((U : ℝ) * (V : ℝ)) ^ 2 := by positivity
        linarith only [h2, h4, h5, hpos6]
      exact (pow_lt_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp hcube
    linarith only [hbd, hterm1, hterm2, hterm3]
  have hdet_abs_lt : |det4Z (vecOf s1) (vecOf s2) (vecOf s3) (vecOf s4)| < 1 := by
    exact_mod_cast hdet_lt1
  rcases abs_lt.mp hdet_abs_lt with ⟨h1, h2⟩
  omega


private lemma card_nonparallel_parallelogram {t0 A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (W : Finset (ℤ × ℤ))
    (hne0 : ∀ w ∈ W, w ≠ (0, 0))
    (hnonpar : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → w1.1 * w2.2 ≠ w1.2 * w2.1)
    (hbox : ∀ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ A ∧ |(w.2 : ℝ)| ≤ B) :
    (W.card : ℝ) ≤ 1 + 12 * A * B := by
  classical
  by_cases hW : W.card ≤ 1
  · have h1 : (W.card : ℝ) ≤ 1 := by exact_mod_cast hW
    have hAB : 0 ≤ 12 * A * B := by positivity
    linarith
  · have hne : W.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨w0, hw0⟩ := hne
    have hw0_ne : w0 ≠ (0, 0) := hne0 w0 hw0
    set g : ℕ := Nat.gcd w0.1.natAbs w0.2.natAbs
    have hg_pos : 0 < g := by
      rcases not_and_or.mp (mt Prod.ext_iff.mpr hw0_ne) with h1 | h2
      · exact Nat.gcd_pos_of_pos_left _ (Int.natAbs_pos.mpr h1)
      · exact Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr h2)
    set e1x : ℤ := w0.1 / (g : ℤ)
    set e1y : ℤ := w0.2 / (g : ℤ)
    have hdvd1 : (g : ℤ) ∣ w0.1 := Int.natCast_dvd.mpr (Nat.gcd_dvd_left _ _)
    have hdvd2 : (g : ℤ) ∣ w0.2 := Int.natCast_dvd.mpr (Nat.gcd_dvd_right _ _)
    have he1x_mul : (g : ℤ) * e1x = w0.1 := Int.mul_ediv_cancel' hdvd1
    have he1y_mul : (g : ℤ) * e1y = w0.2 := Int.mul_ediv_cancel' hdvd2
    have hcop : Nat.Coprime e1x.natAbs e1y.natAbs := by
      have h1 : e1x.natAbs = w0.1.natAbs / g := by
        have := congrArg Int.natAbs he1x_mul
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact Nat.eq_div_of_mul_eq_right (by omega) this
      have h2 : e1y.natAbs = w0.2.natAbs / g := by
        have := congrArg Int.natAbs he1y_mul
        rw [Int.natAbs_mul, Int.natAbs_natCast] at this
        exact Nat.eq_div_of_mul_eq_right (by omega) this
      rw [h1, h2]
      exact Nat.coprime_div_gcd_div_gcd hg_pos
    have hbez : ∃ e2x e2y : ℤ, e1x * e2y - e1y * e2x = 1 := by
      have hgcd : Int.gcd e1x e1y = 1 := hcop
      have h := Int.gcd_eq_gcd_ab e1x e1y
      rw [hgcd, Nat.cast_one] at h
      exact ⟨-Int.gcdB e1x e1y, Int.gcdA e1x e1y, by linarith⟩
    rcases hbez with ⟨e2x, e2y, hdet⟩
    have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast (show 1 ≤ g by omega)
    have hbox0 := hbox w0 hw0
    have he1_box1 : |(e1x : ℝ) - t0 * (e1y : ℝ)| ≤ A := by
      have hmul : (g : ℝ) * ((e1x : ℝ) - t0 * (e1y : ℝ)) = (w0.1 : ℝ) - t0 * (w0.2 : ℝ) := by
        have h1 : (g : ℝ) * (e1x : ℝ) = (w0.1 : ℝ) := by exact_mod_cast he1x_mul
        have h2 : (g : ℝ) * (e1y : ℝ) = (w0.2 : ℝ) := by exact_mod_cast he1y_mul
        linear_combination h1 - t0 * h2
      have habs : (g : ℝ) * |(e1x : ℝ) - t0 * (e1y : ℝ)| = |(w0.1 : ℝ) - t0 * (w0.2 : ℝ)| := by
        rw [← abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) by linarith), ← abs_mul, hmul]
      nlinarith [abs_nonneg ((e1x : ℝ) - t0 * (e1y : ℝ))]
    have he1_box2 : |(e1y : ℝ)| ≤ B := by
      have h2 : (g : ℝ) * (e1y : ℝ) = (w0.2 : ℝ) := by exact_mod_cast he1y_mul
      have habs : (g : ℝ) * |(e1y : ℝ)| = |(w0.2 : ℝ)| := by
        rw [← abs_of_nonneg (show (0 : ℝ) ≤ (g : ℝ) by linarith), ← abs_mul, h2]
      nlinarith [abs_nonneg (e1y : ℝ)]
    set ell : ℝ := max (|(e1x : ℝ) - t0 * (e1y : ℝ)| / A) (|(e1y : ℝ)| / B)
    have hell_le1 : ell ≤ 1 := by
      dsimp [ell]
      exact max_le ((div_le_one hA).mpr he1_box1) ((div_le_one hB).mpr he1_box2)
    have hell_pos : 0 < ell := by
      by_contra hle
      push Not at hle
      have h1 : |(e1x : ℝ) - t0 * (e1y : ℝ)| / A ≤ 0 := le_trans (le_max_left _ _) hle
      have h2 : |(e1y : ℝ)| / B ≤ 0 := le_trans (le_max_right _ _) hle
      have h2' : |(e1y : ℝ)| ≤ 0 := (div_nonpos_iff.mp h2).elim (fun h => by linarith) (fun h => h.1)
      have hy0 : e1y = 0 := by
        have : (e1y : ℝ) = 0 := abs_nonpos_iff.mp h2'
        exact_mod_cast this
      have h1' : |(e1x : ℝ) - t0 * (e1y : ℝ)| ≤ 0 :=
        (div_nonpos_iff.mp h1).elim (fun h => by linarith) (fun h => h.1)
      rw [hy0, Int.cast_zero, mul_zero, sub_zero] at h1'
      have hx0 : e1x = 0 := by
        have : (e1x : ℝ) = 0 := abs_nonpos_iff.mp h1'
        exact_mod_cast this
      rw [hx0, hy0] at hdet
      omega
    have he1_a : |(e1x : ℝ) - t0 * (e1y : ℝ)| ≤ ell * A :=
      (div_le_iff₀ hA).mp (le_max_left _ _)
    have he1_b : |(e1y : ℝ)| ≤ ell * B :=
      (div_le_iff₀ hB).mp (le_max_right _ _)
    let W' := W.erase w0
    have hcard_split : W.card = 1 + W'.card := by
      have := Finset.card_erase_add_one hw0
      dsimp [W']; omega
    let kval (w : ℤ × ℤ) : ℤ := e1x * w.2 - e1y * w.1
    let cval (w : ℤ × ℤ) : ℤ := e2y * w.1 - e2x * w.2
    have hdecomp : ∀ w : ℤ × ℤ, w.1 = cval w * e1x + kval w * e2x ∧ w.2 = cval w * e1y + kval w * e2y := by
      intro w
      dsimp [kval, cval]
      constructor
      · linear_combination -w.1 * hdet
      · linear_combination -w.2 * hdet
    have hk_ne : ∀ w ∈ W', kval w ≠ 0 := by
      intro w hw hk0
      have hmem := mem_erase.mp hw
      have hpar : w0.1 * w.2 = w0.2 * w.1 := by
        have h0 : (g : ℤ) * (e1x * w.2 - e1y * w.1) = 0 := by
          rw [show e1x * w.2 - e1y * w.1 = kval w from rfl, hk0, mul_zero]
        linear_combination h0 - w.2 * he1x_mul + w.1 * he1y_mul
      exact hnonpar w0 hw0 w hmem.2 hmem.1.symm hpar
    set K : ℕ := ⌊2 * ell * A * B⌋₊
    have hk_bound : ∀ w ∈ W', |(kval w : ℝ)| ≤ 2 * ell * A * B := by
      intro w hw
      have hbw := hbox w (mem_erase.mp hw).2
      have hrew : (kval w : ℝ) = ((e1x : ℝ) - t0 * (e1y : ℝ)) * (w.2 : ℝ) -
          (e1y : ℝ) * ((w.1 : ℝ) - t0 * (w.2 : ℝ)) := by
        dsimp [kval]; push_cast; ring
      rw [hrew]
      calc
        |((e1x : ℝ) - t0 * (e1y : ℝ)) * (w.2 : ℝ) - (e1y : ℝ) * ((w.1 : ℝ) - t0 * (w.2 : ℝ))|
          ≤ |((e1x : ℝ) - t0 * (e1y : ℝ)) * (w.2 : ℝ)| + |(e1y : ℝ) * ((w.1 : ℝ) - t0 * (w.2 : ℝ))| :=
            abs_sub _ _
        _ = |(e1x : ℝ) - t0 * (e1y : ℝ)| * |(w.2 : ℝ)| + |(e1y : ℝ)| * |(w.1 : ℝ) - t0 * (w.2 : ℝ)| := by
            rw [abs_mul, abs_mul]
        _ ≤ (ell * A) * B + (ell * B) * A :=
            add_le_add (mul_le_mul he1_a hbw.2 (abs_nonneg _) (by positivity))
              (mul_le_mul he1_b hbw.1 (abs_nonneg _) (by positivity))
        _ = 2 * ell * A * B := by ring
    let Kset : Finset ℤ := ((Icc 1 K).image fun n : ℕ => (n : ℤ)) ∪
        ((Icc 1 K).image fun n : ℕ => -(n : ℤ))
    have hKset_card : (Kset.card : ℝ) ≤ 4 * ell * A * B := by
      have h1 : Kset.card ≤ 2 * K := by
        calc
          Kset.card ≤ ((Icc 1 K).image fun n : ℕ => (n : ℤ)).card +
              ((Icc 1 K).image fun n : ℕ => -(n : ℤ)).card := card_union_le _ _
          _ ≤ (Icc 1 K).card + (Icc 1 K).card := Nat.add_le_add card_image_le card_image_le
          _ = 2 * K := by rw [Nat.card_Icc]; omega
      have h2 : (K : ℝ) ≤ 2 * ell * A * B := Nat.floor_le (by positivity)
      have h1R : (Kset.card : ℝ) ≤ 2 * (K : ℝ) := by exact_mod_cast h1
      linarith
    have hcov : W' ⊆ Kset.biUnion fun k => W'.filter fun w => kval w = k := by
      intro w hw
      have hne := hk_ne w hw
      have hbd := hk_bound w hw
      have habs_le : (kval w).natAbs ≤ K := by
        apply Nat.le_floor
        have : ((kval w).natAbs : ℝ) = |(kval w : ℝ)| := by
          rw [← Int.cast_abs, Int.abs_eq_natAbs]; simp
        linarith
      have hpos : 1 ≤ (kval w).natAbs := Int.natAbs_pos.mpr hne
      have hk_mem : kval w ∈ Kset := by
        rcases lt_or_gt_of_ne hne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(kval w).natAbs, mem_Icc.mpr ⟨hpos, habs_le⟩, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(kval w).natAbs, mem_Icc.mpr ⟨hpos, habs_le⟩, by omega⟩)
      exact mem_biUnion.mpr ⟨kval w, hk_mem, mem_filter.mpr ⟨hw, rfl⟩⟩
    have hfib : ∀ k ∈ Kset, ((W'.filter fun w => kval w = k).card : ℝ) ≤ 3 / ell := by
      intro k _
      set F := W'.filter fun w => kval w = k
      by_cases hFne : F.Nonempty
      · have hc_inj : Set.InjOn cval F := by
          intro w1 hw1 w2 hw2 hceq
          have hk1 : kval w1 = k := (mem_filter.mp hw1).2
          have hk2 : kval w2 = k := (mem_filter.mp hw2).2
          have hd1 := hdecomp w1
          have hd2 := hdecomp w2
          exact Prod.ext (by rw [hd1.1, hd2.1, hceq, hk1, hk2]) (by rw [hd1.2, hd2.2, hceq, hk1, hk2])
        obtain ⟨wmin, hwmin_mem, hwmin_le⟩ := F.exists_min_image cval hFne
        set c0 := cval wmin
        set D : ℕ := ⌊2 / ell⌋₊
        have hsub_c : F.image cval ⊆ (range (D + 1)).image fun j : ℕ => c0 + (j : ℤ) := by
          intro c hc
          rcases mem_image.mp hc with ⟨w, hw, rfl⟩
          have hge : c0 ≤ cval w := hwmin_le w hw
          have hk_eq : kval w = kval wmin :=
            (mem_filter.mp hw).2.trans (mem_filter.mp hwmin_mem).2.symm
          have hd1 := hdecomp w
          have hd2 := hdecomp wmin
          have hdx : (w.1 : ℝ) - (wmin.1 : ℝ) = ((cval w - c0 : ℤ) : ℝ) * (e1x : ℝ) := by
            have hZ : w.1 - wmin.1 = (cval w - c0) * e1x := by
              rw [hd1.1, hd2.1, hk_eq]; dsimp [c0]; ring
            exact_mod_cast hZ
          have hdy : (w.2 : ℝ) - (wmin.2 : ℝ) = ((cval w - c0 : ℤ) : ℝ) * (e1y : ℝ) := by
            have hZ : w.2 - wmin.2 = (cval w - c0) * e1y := by
              rw [hd1.2, hd2.2, hk_eq]; dsimp [c0]; ring
            exact_mod_cast hZ
          have hbw := hbox w (mem_erase.mp (mem_filter.mp hw).1).2
          have hbw0 := hbox wmin (mem_erase.mp (mem_filter.mp hwmin_mem).1).2
          have hdiff1 : |((cval w - c0 : ℤ) : ℝ) * ((e1x : ℝ) - t0 * (e1y : ℝ))| ≤ 2 * A := by
            have hrew : ((cval w - c0 : ℤ) : ℝ) * ((e1x : ℝ) - t0 * (e1y : ℝ)) =
                ((w.1 : ℝ) - t0 * (w.2 : ℝ)) - ((wmin.1 : ℝ) - t0 * (wmin.2 : ℝ)) := by
              linear_combination -hdx + t0 * hdy
            rw [hrew]
            exact le_trans (abs_sub _ _) (by linarith [hbw.1, hbw0.1])
          have hdiff2 : |((cval w - c0 : ℤ) : ℝ) * (e1y : ℝ)| ≤ 2 * B := by
            rw [← hdy]
            exact le_trans (abs_sub _ _) (by linarith [hbw.2, hbw0.2])
          have hcdiff_nn : (0 : ℝ) ≤ ((cval w - c0 : ℤ) : ℝ) := by exact_mod_cast (show 0 ≤ cval w - c0 by omega)
          have hbound1 : ((cval w - c0 : ℤ) : ℝ) * (|(e1x : ℝ) - t0 * (e1y : ℝ)| / A) ≤ 2 := by
            rw [← mul_div_assoc, div_le_iff₀ hA]
            rw [abs_mul, abs_of_nonneg hcdiff_nn] at hdiff1
            exact hdiff1
          have hbound2 : ((cval w - c0 : ℤ) : ℝ) * (|(e1y : ℝ)| / B) ≤ 2 := by
            rw [← mul_div_assoc, div_le_iff₀ hB]
            rw [abs_mul, abs_of_nonneg hcdiff_nn] at hdiff2
            exact hdiff2
          have hbound_ell : ((cval w - c0 : ℤ) : ℝ) * ell ≤ 2 := by
            dsimp [ell]
            rcases max_choice (|(e1x : ℝ) - t0 * (e1y : ℝ)| / A) (|(e1y : ℝ)| / B) with hm | hm
            · rw [hm]; exact hbound1
            · rw [hm]; exact hbound2
          have hle_div : ((cval w - c0 : ℤ) : ℝ) ≤ 2 / ell := (le_div_iff₀ hell_pos).mpr hbound_ell
          have hnat_le : (cval w - c0).toNat ≤ D := by
            apply Nat.le_floor
            have : ((cval w - c0).toNat : ℝ) = ((cval w - c0 : ℤ) : ℝ) := by
              have h1 : ((cval w - c0).toNat : ℤ) = cval w - c0 := Int.toNat_of_nonneg (by omega)
              exact_mod_cast h1
            linarith
          exact mem_image.mpr ⟨(cval w - c0).toNat, mem_range.mpr (by omega), by omega⟩
        have hcardF : F.card ≤ D + 1 := by
          calc
            F.card = (F.image cval).card := (card_image_iff.mpr hc_inj).symm
            _ ≤ ((range (D + 1)).image fun j : ℕ => c0 + (j : ℤ)).card := card_le_card hsub_c
            _ ≤ (range (D + 1)).card := card_image_le
            _ = D + 1 := card_range (D + 1)
        have hD_le : (D : ℝ) ≤ 2 / ell := Nat.floor_le (by positivity)
        have h1_le : (1 : ℝ) ≤ 1 / ell := (le_div_iff₀ hell_pos).mpr (by linarith)
        have hcardR : (F.card : ℝ) ≤ (D : ℝ) + 1 := by exact_mod_cast hcardF
        linarith [show 2 / ell + 1 / ell = 3 / ell by ring]
      · rw [Finset.not_nonempty_iff_eq_empty] at hFne
        rw [hFne, card_empty, Nat.cast_zero]
        positivity
    have hW'_card : (W'.card : ℝ) ≤ 12 * A * B := by
      have h1 : (W'.card : ℝ) ≤ ∑ k ∈ Kset, ((W'.filter fun w => kval w = k).card : ℝ) := by
        exact_mod_cast (card_le_card hcov).trans card_biUnion_le
      calc
        (W'.card : ℝ) ≤ ∑ _k ∈ Kset, (3 / ell) := h1.trans (sum_le_sum hfib)
        _ = (Kset.card : ℝ) * (3 / ell) := by rw [sum_const, nsmul_eq_mul]
        _ ≤ (4 * ell * A * B) * (3 / ell) := mul_le_mul_of_nonneg_right hKset_card (by positivity)
        _ = 12 * A * B := by field_simp [hell_pos.ne']; ring
    have hcardR : (W.card : ℝ) = 1 + (W'.card : ℝ) := by exact_mod_cast hcard_split
    linarith

private lemma card_nonparallel_sum_bound {t0 A0 B0 : ℝ} (hA0 : 0 < A0) (hB0 : 0 < B0)
    (W : Finset (ℤ × ℤ))
    (hne0 : ∀ w ∈ W, w ≠ (0, 0))
    (hnonpar : ∀ w1 ∈ W, ∀ w2 ∈ W, w1 ≠ w2 → w1.1 * w2.2 ≠ w1.2 * w2.1)
    (hsum1 : ∑ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ A0)
    (hsum2 : ∑ w ∈ W, |(w.2 : ℝ)| ≤ B0) :
    (W.card : ℝ) ≤ 1 + 14 * (A0 * B0) ^ ((1 : ℝ) / 3) := by
  classical
  set T : ℝ := (A0 * B0) ^ (-(1 : ℝ) / 3)
  have hAB_pos : 0 < A0 * B0 := mul_pos hA0 hB0
  have hT_pos : 0 < T := Real.rpow_pos_of_pos hAB_pos _
  set Wsmall := W.filter fun w => |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ T * A0 ∧ |(w.2 : ℝ)| ≤ T * B0
  set Wbig := W.filter fun w => ¬ (|(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ T * A0 ∧ |(w.2 : ℝ)| ≤ T * B0)
  have hsplit : W.card = Wsmall.card + Wbig.card := (card_filter_add_card_filter_not _).symm
  have hsmall : (Wsmall.card : ℝ) ≤ 1 + 12 * (T * A0) * (T * B0) := by
    apply card_nonparallel_parallelogram (mul_pos hT_pos hA0) (mul_pos hT_pos hB0) Wsmall
    · intro w hw; exact hne0 w (mem_filter.mp hw).1
    · intro w1 hw1 w2 hw2 hne; exact hnonpar w1 (mem_filter.mp hw1).1 w2 (mem_filter.mp hw2).1 hne
    · intro w hw; exact (mem_filter.mp hw).2
  have hbig_term : ∀ w ∈ Wbig, T ≤ |(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 + |(w.2 : ℝ)| / B0 := by
    intro w hw
    have hnot := (mem_filter.mp hw).2
    rw [not_and_or] at hnot
    rcases hnot with h1 | h2
    · have h1' : T < |(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 := (lt_div_iff₀ hA0).mpr (lt_of_not_ge h1)
      have h2' : 0 ≤ |(w.2 : ℝ)| / B0 := by positivity
      linarith
    · have h2' : T < |(w.2 : ℝ)| / B0 := (lt_div_iff₀ hB0).mpr (lt_of_not_ge h2)
      have h1' : 0 ≤ |(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 := by positivity
      linarith
  have hbig_sum : (Wbig.card : ℝ) * T ≤ 2 := by
    calc
      (Wbig.card : ℝ) * T = ∑ _w ∈ Wbig, T := by rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ w ∈ Wbig, (|(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 + |(w.2 : ℝ)| / B0) := sum_le_sum hbig_term
      _ ≤ ∑ w ∈ W, (|(w.1 : ℝ) - t0 * (w.2 : ℝ)| / A0 + |(w.2 : ℝ)| / B0) :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
      _ = (∑ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)|) / A0 + (∑ w ∈ W, |(w.2 : ℝ)|) / B0 := by
          rw [sum_add_distrib, sum_div, sum_div]
      _ ≤ A0 / A0 + B0 / B0 :=
          add_le_add ((div_le_div_iff_of_pos_right hA0).mpr hsum1) ((div_le_div_iff_of_pos_right hB0).mpr hsum2)
      _ = 2 := by field_simp [hA0.ne', hB0.ne']; ring
  have hbig : (Wbig.card : ℝ) ≤ 2 / T := (le_div_iff₀ hT_pos).mpr hbig_sum
  have hT2 : T * T * (A0 * B0) = (A0 * B0) ^ ((1 : ℝ) / 3) := by
    dsimp [T]
    rw [← Real.rpow_add hAB_pos, ← Real.rpow_add_one hAB_pos.ne']
    congr 1; norm_num
  have hTinv : 1 / T = (A0 * B0) ^ ((1 : ℝ) / 3) := by
    dsimp [T]
    rw [one_div, ← Real.rpow_neg hAB_pos.le]
    congr 1; norm_num
  have hsplitR : (W.card : ℝ) = (Wsmall.card : ℝ) + (Wbig.card : ℝ) := by exact_mod_cast hsplit
  have hsmall' : (Wsmall.card : ℝ) ≤ 1 + 12 * (A0 * B0) ^ ((1 : ℝ) / 3) := by
    have : (T * A0) * (T * B0) = T * T * (A0 * B0) := by ring
    linarith [hsmall, this, hT2]
  have hbig' : (Wbig.card : ℝ) ≤ 2 * (A0 * B0) ^ ((1 : ℝ) / 3) := by
    have : 2 / T = 2 * (1 / T) := by ring
    linarith [hbig, this, hTinv]
  linarith

private lemma sum_abs_sub_monotone {n : ℕ} (f : ℕ → ℝ)
    (hmono : (∀ k < n, f k ≤ f (k + 1)) ∨ (∀ k < n, f (k + 1) ≤ f k)) :
    ∑ k : Fin n, |f (k.1 + 1) - f k.1| = |f n - f 0| := by
  induction n with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hrec : ∑ k : Fin m, |f (k.1 + 1) - f k.1| = |f m - f 0| := by
      apply ih
      rcases hmono with h | h
      · left; intro k hk; exact h k (by omega)
      · right; intro k hk; exact h k (by omega)
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [hrec]
    rcases hmono with h | h
    · have h0m : f 0 ≤ f m := by
        clear ih hrec
        induction m with
        | zero => exact le_rfl
        | succ j ihj => exact le_trans (ihj (fun k hk => h k (by omega))) (h j (by omega))
      have hms : f m ≤ f (m + 1) := h m (by omega)
      rw [abs_of_nonneg (sub_nonneg.mpr h0m), abs_of_nonneg (sub_nonneg.mpr hms),
        abs_of_nonneg (sub_nonneg.mpr (le_trans h0m hms))]
      ring
    · have h0m : f m ≤ f 0 := by
        clear ih hrec
        induction m with
        | zero => exact le_rfl
        | succ j ihj => exact le_trans (h j (by omega)) (ihj (fun k hk => h k (by omega)))
      have hms : f (m + 1) ≤ f m := h m (by omega)
      rw [abs_of_nonpos (sub_nonpos.mpr h0m), abs_of_nonpos (sub_nonpos.mpr hms),
        abs_of_nonpos (sub_nonpos.mpr (le_trans hms h0m))]
      ring

private lemma card_noncube_cubic_bucket {d1 d2 d3 d4 R0 : ℤ} (hR0 : 0 < R0)
    {U V : ℕ} (hV : 1 ≤ V) {t0 A : ℝ} (hA : 0 < A)
    (pPoly p'Poly qPoly r2Poly : Polynomial ℝ)
    (hp_eval : ∀ s : ℝ, pPoly.eval s = (d4 : ℝ) * s ^ 3 + (d3 : ℝ) * s ^ 2 + (d2 : ℝ) * s + (d1 : ℝ))
    (hp'_eval : ∀ s : ℝ, p'Poly.eval s = 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ))
    (hq_eval : ∀ s : ℝ, qPoly.eval s =
      (3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2) * s ^ 2 +
      (9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ)) * s +
      (3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2))
    (hr2_eval : ∀ s : ℝ, r2Poly.eval s = 3 * pPoly.eval s + (t0 - s) * p'Poly.eval s)
    (_hp_ne0 : pPoly ≠ 0) (_hp'_ne0 : p'Poly ≠ 0) (_hq_ne0 : qPoly ≠ 0)
    (Sj : Finset (ℕ × ℕ))
    (hSj : ∀ uv ∈ Sj, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
      |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
      d4 * (uv.1 : ℤ) ^ 3 + d3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) +
      d2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 2 + d1 * (uv.2 : ℤ) ^ 3 = R0)
    (hslope_inj : Set.InjOn (fun uv : ℕ × ℕ => (uv.1 : ℝ) / (uv.2 : ℝ)) Sj)
    (hno_bad_I : ∀ uv1 ∈ Sj, ∀ uv2 ∈ Sj,
      (uv1.1 : ℝ) / (uv1.2 : ℝ) < (uv2.1 : ℝ) / (uv2.2 : ℝ) →
      ∀ s ∈ Set.Icc ((uv1.1 : ℝ) / (uv1.2 : ℝ)) ((uv2.1 : ℝ) / (uv2.2 : ℝ)),
        pPoly.eval s ≠ 0 ∧ p'Poly.eval s ≠ 0 ∧ qPoly.eval s ≠ 0 ∧
        (r2Poly ≠ 0 → r2Poly.eval s ≠ 0)) :
    (Sj.card : ℝ) ≤ 2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  by_cases hSj_small : Sj.card ≤ 1
  · have h1 : (Sj.card : ℝ) ≤ 1 := by exact_mod_cast hSj_small
    have h2 : (0 : ℝ) ≤ 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by positivity
    linarith
  · let slopeOf (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ) / (uv.2 : ℝ)
    let sSet : Finset ℝ := Sj.image slopeOf
    have hsSet_card : sSet.card = Sj.card := card_image_iff.mpr hslope_inj
    let ord := sSet.orderEmbOfFin hsSet_card
    have hord_mem : ∀ i : Fin Sj.card, ord i ∈ sSet := fun i => Finset.orderEmbOfFin_mem sSet hsSet_card i
    have hord_mono : StrictMono ord := ord.strictMono
    have hex_uv : ∀ i : Fin Sj.card, ∃ uv ∈ Sj, slopeOf uv = ord i := by
      intro i
      rcases mem_image.mp (hord_mem i) with ⟨uv, huv, heq⟩
      exact ⟨uv, huv, heq⟩
    choose pt hpt_mem hpt_slope using hex_uv
    let i0 : Fin Sj.card := ⟨0, by omega⟩
    let ilast : Fin Sj.card := ⟨Sj.card - 1, by omega⟩
    have hi0_lt : i0 < ilast := by dsimp [i0, ilast]; exact Fin.mk_lt_mk.mpr (by omega)
    have hI_nobad : ∀ s ∈ Set.Icc (ord i0) (ord ilast),
        pPoly.eval s ≠ 0 ∧ p'Poly.eval s ≠ 0 ∧ qPoly.eval s ≠ 0 ∧
        (r2Poly ≠ 0 → r2Poly.eval s ≠ 0) := by
      intro s hs
      have h1 := hno_bad_I (pt i0) (hpt_mem i0) (pt ilast) (hpt_mem ilast)
      rw [show (pt i0).1 / ((pt i0).2 : ℝ) = ord i0 from hpt_slope i0,
          show (pt ilast).1 / ((pt ilast).2 : ℝ) = ord ilast from hpt_slope ilast] at h1
      exact h1 (hord_mono hi0_lt) s hs
    have hp_val_eq : ∀ i : Fin Sj.card, ((pt i).2 : ℝ) ^ 3 * pPoly.eval (ord i) = (R0 : ℝ) := by
      intro i
      rcases hSj (pt i) (hpt_mem i) with ⟨_, _, hvlo, _, _, heq⟩
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by exact_mod_cast (show 0 < (pt i).2 by omega)
      have heqR : (d4 : ℝ) * ((pt i).1 : ℝ) ^ 3 + (d3 : ℝ) * ((pt i).1 : ℝ) ^ 2 * ((pt i).2 : ℝ) +
          (d2 : ℝ) * ((pt i).1 : ℝ) * ((pt i).2 : ℝ) ^ 2 + (d1 : ℝ) * ((pt i).2 : ℝ) ^ 3 = (R0 : ℝ) := by
        exact_mod_cast heq
      rw [← hpt_slope i, hp_eval]
      dsimp [slopeOf]
      field_simp [hvpos.ne']
      linarith
    have hconst_sign : ∀ (P : Polynomial ℝ), (∀ s ∈ Set.Icc (ord i0) (ord ilast), P.eval s ≠ 0) →
        (∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < P.eval s) ∨
        (∀ s ∈ Set.Icc (ord i0) (ord ilast), P.eval s < 0) := by
      intro P hneP
      rcases lt_or_gt_of_ne (hneP (ord i0) ⟨le_rfl, (hord_mono hi0_lt).le⟩) with hneg | hpos
      · right
        intro s hs
        by_contra hge
        push Not at hge
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc hs.1 P.continuous.continuousOn ⟨hneg.le, hge⟩
        exact hneP c ⟨hc.1, le_trans hc.2 hs.2⟩ hce
      · left
        intro s hs
        by_contra hle
        push Not at hle
        obtain ⟨c, hc, hce⟩ := intermediate_value_Icc' hs.1 P.continuous.continuousOn ⟨hle, hpos.le⟩
        exact hneP c ⟨hc.1, le_trans hc.2 hs.2⟩ hce
    have hp_pos_I : ∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < pPoly.eval s := by
      have hp0_pos : 0 < pPoly.eval (ord i0) := by
        have h1 := hp_val_eq i0
        have hvpos : (0 : ℝ) < ((pt i0).2 : ℝ) := by
          have := (hSj (pt i0) (hpt_mem i0)).2.2.1; exact_mod_cast (show 0 < (pt i0).2 by omega)
        nlinarith [pow_pos hvpos 3]
      rcases hconst_sign pPoly (fun s hs => (hI_nobad s hs).1) with hpos | hneg
      · exact hpos
      · linarith [hneg (ord i0) ⟨le_rfl, (hord_mono hi0_lt).le⟩]
    let vFun (s : ℝ) : ℝ := (R0 : ℝ) ^ ((1 : ℝ) / 3) * (pPoly.eval s) ^ (-(1 : ℝ) / 3)
    let uFun (s : ℝ) : ℝ := s * vFun s
    let wFun (s : ℝ) : ℝ := uFun s - t0 * vFun s
    let vDeriv (s : ℝ) : ℝ := -(vFun s / (3 * pPoly.eval s)) * p'Poly.eval s
    let uDeriv (s : ℝ) : ℝ := vFun s / (3 * pPoly.eval s) * (3 * pPoly.eval s - s * p'Poly.eval s)
    let wDeriv (s : ℝ) : ℝ := vFun s / (3 * pPoly.eval s) * r2Poly.eval s
    let mFun (s : ℝ) : ℝ := s - 3 * pPoly.eval s / p'Poly.eval s
    let mDeriv (s : ℝ) : ℝ := 2 * qPoly.eval s / (p'Poly.eval s) ^ 2
    have hp_hasDeriv : ∀ s : ℝ, HasDerivAt (fun t => pPoly.eval t) (p'Poly.eval s) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => (d4 : ℝ) * t ^ 3 + (d3 : ℝ) * t ^ 2 + (d2 : ℝ) * t + (d1 : ℝ))
          (3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ)) s := by
        have ha := ((hasDerivAt_pow 3 s).const_mul (d4 : ℝ))
        have hb := ((hasDerivAt_pow 2 s).const_mul (d3 : ℝ))
        have hc := ((hasDerivAt_id s).const_mul (d2 : ℝ))
        have hd := hasDerivAt_const s (d1 : ℝ)
        exact (((ha.add hb).add hc).add hd).congr_deriv (by ring)
      have hfun : (fun t => pPoly.eval t) = (fun t : ℝ => (d4 : ℝ) * t ^ 3 + (d3 : ℝ) * t ^ 2 + (d2 : ℝ) * t + (d1 : ℝ)) := by
        ext t; exact hp_eval t
      rw [hfun, hp'_eval]; exact h1
    have hp'_hasDeriv : ∀ s : ℝ, HasDerivAt (fun t => p'Poly.eval t) (6 * (d4 : ℝ) * s + 2 * (d3 : ℝ)) s := by
      intro s
      have h1 : HasDerivAt (fun t : ℝ => 3 * (d4 : ℝ) * t ^ 2 + 2 * (d3 : ℝ) * t + (d2 : ℝ))
          (6 * (d4 : ℝ) * s + 2 * (d3 : ℝ)) s := by
        have ha := ((hasDerivAt_pow 2 s).const_mul (3 * (d4 : ℝ)))
        have hb := ((hasDerivAt_id s).const_mul (2 * (d3 : ℝ)))
        have hc := hasDerivAt_const s (d2 : ℝ)
        exact ((ha.add hb).add hc).congr_deriv (by ring)
      have hfun : (fun t => p'Poly.eval t) = (fun t : ℝ => 3 * (d4 : ℝ) * t ^ 2 + 2 * (d3 : ℝ) * t + (d2 : ℝ)) := by
        ext t; exact hp'_eval t
      rw [hfun]; exact h1
    have hv_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt vFun (vDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hpow := (Real.hasDerivAt_rpow_const (p := -(1 : ℝ) / 3) (Or.inl hp_pos.ne')).comp s (hp_hasDeriv s)
      have hmul := hpow.const_mul ((R0 : ℝ) ^ ((1 : ℝ) / 3))
      refine hmul.congr_deriv ?_
      dsimp [vDeriv, vFun]
      have hrpow : (pPoly.eval s) ^ (-(1 : ℝ) / 3 - 1) = (pPoly.eval s) ^ (-(1 : ℝ) / 3) / pPoly.eval s := by
        rw [Real.rpow_sub hp_pos, Real.rpow_one]
      rw [hrpow]
      field_simp [hp_pos.ne']
    have hu_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt uFun (uDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hmul := (hasDerivAt_id s).mul (hv_hasDeriv s hs)
      refine hmul.congr_deriv ?_
      dsimp [uDeriv, vDeriv]
      field_simp [hp_pos.ne']
      ring
    have hw_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt wFun (wDeriv s) s := by
      intro s hs
      have hp_pos := hp_pos_I s hs
      have hsub := (hu_hasDeriv s hs).sub ((hv_hasDeriv s hs).const_mul t0)
      refine hsub.congr_deriv ?_
      dsimp [wDeriv, uDeriv, vDeriv]
      rw [hr2_eval]
      field_simp [hp_pos.ne']
      ring
    have hm_hasDeriv : ∀ s ∈ Set.Icc (ord i0) (ord ilast), HasDerivAt mFun (mDeriv s) s := by
      intro s hs
      have hp'_ne := (hI_nobad s hs).2.1
      have hq := ((hp_hasDeriv s).const_mul 3).div (hp'_hasDeriv s) hp'_ne
      have hsub := (hasDerivAt_id s).sub hq
      refine hsub.congr_deriv ?_
      dsimp [mDeriv]
      field_simp [hp'_ne]
      rw [hp_eval, hp'_eval, hq_eval]
      ring
    have hpt_v : ∀ i : Fin Sj.card, vFun (ord i) = ((pt i).2 : ℝ) := by
      intro i
      have h1 := hp_val_eq i
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by
        have := (hSj (pt i) (hpt_mem i)).2.2.1; exact_mod_cast (show 0 < (pt i).2 by omega)
      have hpp : 0 < pPoly.eval (ord i) := by nlinarith [pow_pos hvpos 3]
      have h3 : (vFun (ord i)) ^ 3 = ((pt i).2 : ℝ) ^ 3 := by
        dsimp [vFun]
        rw [mul_pow, ← Real.rpow_mul_natCast hR0R.le, ← Real.rpow_mul_natCast hpp.le]
        norm_num
        rw [Real.rpow_neg_one]
        field_simp [hpp.ne']
        linarith
      exact (pow_left_inj₀ (by dsimp [vFun]; positivity) hvpos.le (by norm_num : 3 ≠ 0)).mp h3
    have hpt_u : ∀ i : Fin Sj.card, uFun (ord i) = ((pt i).1 : ℝ) := by
      intro i
      have hvpos : (0 : ℝ) < ((pt i).2 : ℝ) := by
        have := (hSj (pt i) (hpt_mem i)).2.2.1; exact_mod_cast (show 0 < (pt i).2 by omega)
      dsimp [uFun]
      rw [hpt_v i, ← hpt_slope i]
      dsimp [slopeOf]
      exact div_mul_cancel₀ _ hvpos.ne'
    have hvFun_pos : ∀ s ∈ Set.Icc (ord i0) (ord ilast), 0 < vFun s := by
      intro s hs; dsimp [vFun]; exact mul_pos (Real.rpow_pos_of_pos hR0R _) (Real.rpow_pos_of_pos (hp_pos_I s hs) _)
    have hv_mono : StrictMonoOn vFun (Set.Icc (ord i0) (ord ilast)) ∨
        StrictAntiOn vFun (Set.Icc (ord i0) (ord ilast)) := by
      rcases hconst_sign p'Poly (fun s hs => (hI_nobad s hs).2.1) with hp'pos | hp'neg
      · right
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope vFun vDeriv hab
          (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdneg : vDeriv c < 0 := by
          dsimp [vDeriv]
          have h1 : 0 < vFun c / (3 * pPoly.eval c) := div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])
          nlinarith [hp'pos c hcm]
        rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hdneg
        linarith
      · left
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope vFun vDeriv hab
          (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdpos : 0 < vDeriv c := by
          dsimp [vDeriv]
          have h1 : 0 < vFun c / (3 * pPoly.eval c) := div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])
          nlinarith [hp'neg c hcm]
        rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdpos
        linarith
    have hm_mono : StrictMonoOn mFun (Set.Icc (ord i0) (ord ilast)) ∨
        StrictAntiOn mFun (Set.Icc (ord i0) (ord ilast)) := by
      rcases hconst_sign qPoly (fun s hs => (hI_nobad s hs).2.2.1) with hqpos | hqneg
      · left
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope mFun mDeriv hab
          (fun x hx => (hm_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hm_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdpos : 0 < mDeriv c := by
          dsimp [mDeriv]
          exact div_pos (by linarith [hqpos c hcm]) (sq_pos_of_ne_zero (hI_nobad c hcm).2.1)
        rw [hce, lt_div_iff₀ (sub_pos.mpr hab), zero_mul] at hdpos
        linarith
      · right
        intro a ha b hb hab
        have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
        obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope mFun mDeriv hab
          (fun x hx => (hm_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
          (fun x hx => hm_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
        have hdneg : mDeriv c < 0 := by
          dsimp [mDeriv]
          exact div_neg_of_neg_of_pos (by linarith [hqneg c hcm]) (sq_pos_of_ne_zero (hI_nobad c hcm).2.1)
        rw [hce, div_lt_iff₀ (sub_pos.mpr hab), zero_mul] at hdneg
        linarith
    have hw_mono : MonotoneOn wFun (Set.Icc (ord i0) (ord ilast)) ∨
        AntitoneOn wFun (Set.Icc (ord i0) (ord ilast)) := by
      by_cases hr2_0 : r2Poly = 0
      · left
        intro a ha b hb hab
        rcases eq_or_lt_of_le hab with rfl | hlt
        · exact le_rfl
        · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
          obtain ⟨c, _, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
            (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
            (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
          have h0 : wDeriv c = 0 := by dsimp [wDeriv]; rw [hr2_0]; simp
          rw [h0] at hce
          have : wFun b - wFun a = 0 := (div_eq_zero_iff.mp hce.symm).resolve_right (sub_pos.mpr hlt).ne'
          linarith
      · rcases hconst_sign r2Poly (fun s hs => (hI_nobad s hs).2.2.2 hr2_0) with hrpos | hrneg
        · left
          intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
              (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
            have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
            have hdpos : 0 < wDeriv c := by
              dsimp [wDeriv]
              exact mul_pos (div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])) (hrpos c hcm)
            rw [hce, lt_div_iff₀ (sub_pos.mpr hlt), zero_mul] at hdpos
            linarith
        · right
          intro a ha b hb hab
          rcases eq_or_lt_of_le hab with rfl | hlt
          · exact le_rfl
          · have hsub : Set.Icc a b ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx => ⟨le_trans ha.1 hx.1, le_trans hx.2 hb.2⟩
            obtain ⟨c, hc, hce⟩ := exists_hasDerivAt_eq_slope wFun wDeriv hlt
              (fun x hx => (hw_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
              (fun x hx => hw_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
            have hcm : c ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hc.1.le, hc.2.le⟩
            have hdneg : wDeriv c < 0 := by
              dsimp [wDeriv]
              exact mul_neg_of_pos_of_neg (div_pos (hvFun_pos c hcm) (by linarith [hp_pos_I c hcm])) (hrneg c hcm)
            rw [hce, div_lt_iff₀ (sub_pos.mpr hlt), zero_mul] at hdneg
            linarith
    set Mstep : ℕ := Sj.card - 1
    let diffVec (k : Fin Mstep) : ℤ × ℤ :=
      let p1 := pt ⟨k.1, by omega⟩
      let p2 := pt ⟨k.1 + 1, by omega⟩
      ((p2.1 : ℤ) - (p1.1 : ℤ), (p2.2 : ℤ) - (p1.2 : ℤ))
    have hcauchy : ∀ k : Fin Mstep,
        ∃ xi ∈ Set.Ioo (ord ⟨k.1, by omega⟩) (ord ⟨k.1 + 1, by omega⟩),
          ((diffVec k).2 : ℝ) ≠ 0 ∧
          ((diffVec k).1 : ℝ) / ((diffVec k).2 : ℝ) = mFun xi := by
      intro k
      set ia : Fin Sj.card := ⟨k.1, by omega⟩
      set ib : Fin Sj.card := ⟨k.1 + 1, by omega⟩
      have hab : ord ia < ord ib := hord_mono (Fin.mk_lt_mk.mpr (by omega))
      have hsub : Set.Icc (ord ia) (ord ib) ⊆ Set.Icc (ord i0) (ord ilast) := fun x hx =>
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) hx.1,
         le_trans hx.2 (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      obtain ⟨xi, hxi, hrat⟩ := exists_ratio_hasDerivAt_eq_ratio_slope
        vFun vDeriv hab
        (fun x hx => (hv_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hv_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
        uFun uDeriv
        (fun x hx => (hu_hasDeriv x (hsub hx)).continuousAt.continuousWithinAt)
        (fun x hx => hu_hasDeriv x (hsub ⟨hx.1.le, hx.2.le⟩))
      have hdv_ne : vFun (ord ib) - vFun (ord ia) ≠ 0 := by
        rcases hv_mono with hinc | hdec
        · exact (sub_pos.mpr (hinc (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)).ne'
        · exact (sub_neg.mpr (hdec (hsub ⟨le_rfl, hab.le⟩) (hsub ⟨hab.le, le_rfl⟩) hab)).ne
      have hdv_eq : ((diffVec k).2 : ℝ) = vFun (ord ib) - vFun (ord ia) := by
        dsimp [diffVec]; push_cast; rw [hpt_v ia, hpt_v ib]
      have hdu_eq : ((diffVec k).1 : ℝ) = uFun (ord ib) - uFun (ord ia) := by
        dsimp [diffVec]; push_cast; rw [hpt_u ia, hpt_u ib]
      have hxim : xi ∈ Set.Icc (ord i0) (ord ilast) := hsub ⟨hxi.1.le, hxi.2.le⟩
      have hvd_ne : vDeriv xi ≠ 0 := by
        dsimp [vDeriv]
        have h1 : vFun xi / (3 * pPoly.eval xi) ≠ 0 :=
          (div_pos (hvFun_pos xi hxim) (by linarith [hp_pos_I xi hxim])).ne'
        exact mul_ne_zero (neg_ne_zero.mpr h1) (hI_nobad xi hxim).2.1
      have hratio_m : uDeriv xi / vDeriv xi = mFun xi := by
        dsimp [uDeriv, vDeriv, mFun]
        have hp_ne : pPoly.eval xi ≠ 0 := (hp_pos_I xi hxim).ne'
        have hv_ne : vFun xi ≠ 0 := (hvFun_pos xi hxim).ne'
        have hp'_ne : p'Poly.eval xi ≠ 0 := (hI_nobad xi hxim).2.1
        field_simp [hp_ne, hv_ne, hp'_ne]
        ring
      refine ⟨xi, hxi, by rwa [hdv_eq], ?_⟩
      rw [hdu_eq, hdv_eq, ← hratio_m, div_eq_div_iff hdv_ne hvd_ne]
      linarith [hrat]
    choose xi hxi_ioo hdv_ne hslope_eq using hcauchy
    have hdiff_nonpar : ∀ k1 k2 : Fin Mstep, k1 ≠ k2 →
        (diffVec k1).1 * (diffVec k2).2 ≠ (diffVec k1).2 * (diffVec k2).1 := by
      intro k1 k2 hne hpar
      have hparR : ((diffVec k1).1 : ℝ) * ((diffVec k2).2 : ℝ) =
          ((diffVec k1).2 : ℝ) * ((diffVec k2).1 : ℝ) := by exact_mod_cast hpar
      have hm_eq : mFun (xi k1) = mFun (xi k2) := by
        rw [← hslope_eq k1, ← hslope_eq k2, div_eq_div_iff (hdv_ne k1) (hdv_ne k2)]
        linarith [hparR]
      have hxi_ne : xi k1 ≠ xi k2 := by
        rcases lt_or_gt_of_ne (Fin.val_ne_of_ne hne) with hlt | hgt
        · have h1 : xi k1 < ord ⟨k1.1 + 1, by omega⟩ := (hxi_ioo k1).2
          have h2 : ord ⟨k1.1 + 1, by omega⟩ ≤ ord ⟨k2.1, by omega⟩ :=
            hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h3 : ord ⟨k2.1, by omega⟩ < xi k2 := (hxi_ioo k2).1
          linarith
        · have h1 : xi k2 < ord ⟨k2.1 + 1, by omega⟩ := (hxi_ioo k2).2
          have h2 : ord ⟨k2.1 + 1, by omega⟩ ≤ ord ⟨k1.1, by omega⟩ :=
            hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))
          have h3 : ord ⟨k1.1, by omega⟩ < xi k1 := (hxi_ioo k1).1
          linarith
      have hxi1_I : xi k1 ∈ Set.Icc (ord i0) (ord ilast) :=
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (hxi_ioo k1).1.le,
         le_trans (hxi_ioo k1).2.le (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      have hxi2_I : xi k2 ∈ Set.Icc (ord i0) (ord ilast) :=
        ⟨le_trans (hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _))) (hxi_ioo k2).1.le,
         le_trans (hxi_ioo k2).2.le (hord_mono.monotone (Fin.mk_le_mk.mpr (by omega)))⟩
      rcases hm_mono with hinc | hdec
      · exact hxi_ne (hinc.injOn hxi1_I hxi2_I hm_eq)
      · exact hxi_ne (hdec.injOn hxi1_I hxi2_I hm_eq)
    have hdiff_inj : Function.Injective diffVec := by
      intro k1 k2 heq
      by_contra hne
      exact hdiff_nonpar k1 k2 hne (by rw [heq]; ring)
    let W : Finset (ℤ × ℤ) := Finset.univ.image diffVec
    have hW_card : W.card = Mstep := by
      rw [card_image_of_injective _ hdiff_inj, card_univ, Fintype.card_fin]
    let vSeq (k : ℕ) : ℝ := if hk : k < Sj.card then vFun (ord ⟨k, hk⟩) else 0
    let wSeq (k : ℕ) : ℝ := if hk : k < Sj.card then wFun (ord ⟨k, hk⟩) else 0
    have hsum_v : ∑ w ∈ W, |(w.2 : ℝ)| ≤ (V : ℝ) := by
      rw [Finset.sum_image (fun a _ b _ h => hdiff_inj h)]
      have hterm : ∀ k : Fin Mstep, |((diffVec k).2 : ℝ)| = |vSeq (k.1 + 1) - vSeq k.1| := by
        intro k
        have h1 : k.1 < Sj.card := by omega
        have h2 : k.1 + 1 < Sj.card := by omega
        dsimp [diffVec, vSeq]
        rw [dif_pos h1, dif_pos h2, hpt_v ⟨k.1, h1⟩, hpt_v ⟨k.1 + 1, h2⟩]
        push_cast; rfl
      simp_rw [hterm]
      have htele : ∑ k : Fin Mstep, |vSeq (k.1 + 1) - vSeq k.1| = |vSeq Mstep - vSeq 0| := by
        apply sum_abs_sub_monotone
        rcases hv_mono with hinc | hdec
        · left; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [vSeq]; rw [dif_pos h1, dif_pos h2]
          exact (hinc
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega)))).le
        · right; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [vSeq]; rw [dif_pos h1, dif_pos h2]
          exact (hdec
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega)))).le
      rw [htele]
      have h0 : vSeq 0 = ((pt i0).2 : ℝ) := by dsimp [vSeq, i0]; rw [dif_pos (by omega), hpt_v i0]
      have hL : vSeq Mstep = ((pt ilast).2 : ℝ) := by dsimp [vSeq, ilast, Mstep]; rw [dif_pos (by omega), hpt_v ilast]
      rw [h0, hL]
      have hb0 := hSj (pt i0) (hpt_mem i0)
      have hbL := hSj (pt ilast) (hpt_mem ilast)
      have h0_lo : (V : ℝ) ≤ ((pt i0).2 : ℝ) := by exact_mod_cast hb0.2.2.1
      have h0_hi : ((pt i0).2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hb0.2.2.2.1.le
      have hL_lo : (V : ℝ) ≤ ((pt ilast).2 : ℝ) := by exact_mod_cast hbL.2.2.1
      have hL_hi : ((pt ilast).2 : ℝ) ≤ 2 * (V : ℝ) := by exact_mod_cast hbL.2.2.2.1.le
      rw [abs_le]; constructor <;> linarith
    have hsum_w : ∑ w ∈ W, |(w.1 : ℝ) - t0 * (w.2 : ℝ)| ≤ 2 * A := by
      rw [Finset.sum_image (fun a _ b _ h => hdiff_inj h)]
      have hterm : ∀ k : Fin Mstep, |((diffVec k).1 : ℝ) - t0 * ((diffVec k).2 : ℝ)| = |wSeq (k.1 + 1) - wSeq k.1| := by
        intro k
        have h1 : k.1 < Sj.card := by omega
        have h2 : k.1 + 1 < Sj.card := by omega
        dsimp [diffVec, wSeq, wFun]
        rw [dif_pos h1, dif_pos h2, hpt_u ⟨k.1, h1⟩, hpt_u ⟨k.1 + 1, h2⟩, hpt_v ⟨k.1, h1⟩, hpt_v ⟨k.1 + 1, h2⟩]
        push_cast; congr 1; ring
      simp_rw [hterm]
      have htele : ∑ k : Fin Mstep, |wSeq (k.1 + 1) - wSeq k.1| = |wSeq Mstep - wSeq 0| := by
        apply sum_abs_sub_monotone
        rcases hw_mono with hinc | hdec
        · left; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [wSeq]; rw [dif_pos h1, dif_pos h2]
          exact hinc
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega))).le
        · right; intro k hk
          have h1 : k < Sj.card := by omega
          have h2 : k + 1 < Sj.card := by omega
          dsimp [wSeq]; rw [dif_pos h1, dif_pos h2]
          exact hdec
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            ⟨hord_mono.monotone (Fin.mk_le_mk.mpr (Nat.zero_le _)), hord_mono.monotone (Fin.mk_le_mk.mpr (by omega))⟩
            (hord_mono (Fin.mk_lt_mk.mpr (by omega))).le
      rw [htele]
      have h0 : wSeq 0 = ((pt i0).1 : ℝ) - t0 * ((pt i0).2 : ℝ) := by
        dsimp [wSeq, wFun, i0]; rw [dif_pos (by omega), hpt_u i0, hpt_v i0]
      have hL : wSeq Mstep = ((pt ilast).1 : ℝ) - t0 * ((pt ilast).2 : ℝ) := by
        dsimp [wSeq, wFun, ilast, Mstep]; rw [dif_pos (by omega), hpt_u ilast, hpt_v ilast]
      rw [h0, hL]
      have hb0 := (hSj (pt i0) (hpt_mem i0)).2.2.2.2.1
      have hbL := (hSj (pt ilast) (hpt_mem ilast)).2.2.2.2.1
      exact le_trans (abs_sub _ _) (by linarith)
    have hW_bd := card_nonparallel_sum_bound (by linarith : 0 < 2 * A) hVR W
      (by
        intro w hw
        rcases mem_image.mp hw with ⟨k, _, rfl⟩
        intro h0
        have h2 : (diffVec k).2 = 0 := congrArg Prod.snd h0
        exact hdv_ne k (by exact_mod_cast h2))
      (by
        intro w1 hw1 w2 hw2 hne
        rcases mem_image.mp hw1 with ⟨k1, _, rfl⟩
        rcases mem_image.mp hw2 with ⟨k2, _, rfl⟩
        exact hdiff_nonpar k1 k2 (fun h => hne (congrArg diffVec h)))
      hsum_w hsum_v
    rw [hW_card] at hW_bd
    have hM_eq : (Sj.card : ℝ) = (Mstep : ℝ) + 1 := by
      have : Sj.card = Mstep + 1 := by omega
      exact_mod_cast this
    linarith

private lemma card_noncube_cubic_sector {c1 c2 c3 c4 R : ℤ}
    (hR : R ≠ 0)
    (hnoncube : 3 * c4 * c2 ≠ c3 ^ 2 ∨ 9 * c4 * c1 ≠ c3 * c2 ∨ 3 * c3 * c1 ≠ c2 ^ 2)
    {U V : ℕ} (_hU : 1 ≤ U) (hV : 1 ≤ V) {t0 A : ℝ} (hA : 0 < A)
    (S : Finset (ℕ × ℕ))
    (hS : ∀ uv ∈ S, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
      |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
      c4 * (uv.1 : ℤ) ^ 3 + c3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) +
      c2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 2 + c1 * (uv.2 : ℤ) ^ 3 = R) :
    (S.card : ℝ) ≤ 29 + 180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
  classical
  suffices hpos : ∀ {d1 d2 d3 d4 R0 : ℤ}, 0 < R0 →
      (3 * d4 * d2 ≠ d3 ^ 2 ∨ 9 * d4 * d1 ≠ d3 * d2 ∨ 3 * d3 * d1 ≠ d2 ^ 2) →
      (∀ uv ∈ S, U ≤ uv.1 ∧ uv.1 < 2 * U ∧ V ≤ uv.2 ∧ uv.2 < 2 * V ∧
        |(uv.1 : ℝ) - t0 * (uv.2 : ℝ)| ≤ A ∧
        d4 * (uv.1 : ℤ) ^ 3 + d3 * (uv.1 : ℤ) ^ 2 * (uv.2 : ℤ) +
        d2 * (uv.1 : ℤ) * (uv.2 : ℤ) ^ 2 + d1 * (uv.2 : ℤ) ^ 3 = R0) →
      (S.card : ℝ) ≤ 29 + 180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) by
    rcases lt_or_gt_of_ne hR with hlt | hgt
    · apply hpos (d1 := -c1) (d2 := -c2) (d3 := -c3) (d4 := -c4) (R0 := -R) (by omega)
      · rcases hnoncube with h | h | h
        · left; intro heq; exact h (by linarith)
        · right; left; intro heq; exact h (by linarith)
        · right; right; intro heq; exact h (by linarith)
      · intro uv huv
        rcases hS uv huv with ⟨h1, h2, h3, h4, h5, h6⟩
        exact ⟨h1, h2, h3, h4, h5, by linarith⟩
    · exact hpos hgt hnoncube hS
  intro d1 d2 d3 d4 R0 hR0 hnc hS'
  have hR0R : (0 : ℝ) < (R0 : ℝ) := by exact_mod_cast hR0
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  let pPoly : Polynomial ℝ :=
    Polynomial.C (d4 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (d3 : ℝ) * Polynomial.X ^ 2 +
    Polynomial.C (d2 : ℝ) * Polynomial.X + Polynomial.C (d1 : ℝ)
  let p'Poly : Polynomial ℝ :=
    Polynomial.C (3 * (d4 : ℝ)) * Polynomial.X ^ 2 + Polynomial.C (2 * (d3 : ℝ)) * Polynomial.X +
    Polynomial.C (d2 : ℝ)
  let qPoly : Polynomial ℝ :=
    Polynomial.C (3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2) * Polynomial.X ^ 2 +
    Polynomial.C (9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ)) * Polynomial.X +
    Polynomial.C (3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2)
  let r2Poly : Polynomial ℝ :=
    Polynomial.C (3 * (d4 : ℝ) * t0 + (d3 : ℝ)) * Polynomial.X ^ 2 +
    Polynomial.C (2 * (d3 : ℝ) * t0 + 2 * (d2 : ℝ)) * Polynomial.X +
    Polynomial.C ((d2 : ℝ) * t0 + 3 * (d1 : ℝ))
  have hp_eval : ∀ s : ℝ, pPoly.eval s = (d4 : ℝ) * s ^ 3 + (d3 : ℝ) * s ^ 2 + (d2 : ℝ) * s + (d1 : ℝ) := by
    intro s; simp [pPoly]
  have hp'_eval : ∀ s : ℝ, p'Poly.eval s = 3 * (d4 : ℝ) * s ^ 2 + 2 * (d3 : ℝ) * s + (d2 : ℝ) := by
    intro s; simp [p'Poly]
  have hq_eval : ∀ s : ℝ, qPoly.eval s =
      (3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2) * s ^ 2 +
      (9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ)) * s +
      (3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2) := by
    intro s; simp [qPoly]
  have hr2_eval : ∀ s : ℝ, r2Poly.eval s =
      3 * pPoly.eval s + (t0 - s) * p'Poly.eval s := by
    intro s; simp [r2Poly, pPoly, p'Poly]; ring
  have hp_deg : pPoly.natDegree ≤ 3 := by dsimp [pPoly]; compute_degree!
  have hp'_deg : p'Poly.natDegree ≤ 2 := by dsimp [p'Poly]; compute_degree!
  have hq_deg : qPoly.natDegree ≤ 2 := by dsimp [qPoly]; compute_degree!
  have hr2_deg : r2Poly.natDegree ≤ 2 := by dsimp [r2Poly]; compute_degree!
  have hq_ne0 : qPoly ≠ 0 := by
    intro h0
    have he0 : qPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : qPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : qPoly.eval (-1) = 0 := by rw [h0]; simp
    rw [hq_eval] at he0 he1 hem1
    have h2 : 3 * (d4 : ℝ) * (d2 : ℝ) - (d3 : ℝ) ^ 2 = 0 := by linarith
    have h1 : 9 * (d4 : ℝ) * (d1 : ℝ) - (d3 : ℝ) * (d2 : ℝ) = 0 := by linarith
    have h0' : 3 * (d3 : ℝ) * (d1 : ℝ) - (d2 : ℝ) ^ 2 = 0 := by linarith
    rcases hnc with h | h | h
    · exact h (by exact_mod_cast (show 3 * (d4 : ℝ) * (d2 : ℝ) = (d3 : ℝ) ^ 2 by linarith))
    · exact h (by exact_mod_cast (show 9 * (d4 : ℝ) * (d1 : ℝ) = (d3 : ℝ) * (d2 : ℝ) by linarith))
    · exact h (by exact_mod_cast (show 3 * (d3 : ℝ) * (d1 : ℝ) = (d2 : ℝ) ^ 2 by linarith))
  have hp'_ne0 : p'Poly ≠ 0 := by
    intro h0
    have he0 : p'Poly.eval 0 = 0 := by rw [h0]; simp
    have he1 : p'Poly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : p'Poly.eval (-1) = 0 := by rw [h0]; simp
    rw [hp'_eval] at he0 he1 hem1
    have hd4 : d4 = 0 := by exact_mod_cast (show (d4 : ℝ) = 0 by linarith)
    have hd3 : d3 = 0 := by exact_mod_cast (show (d3 : ℝ) = 0 by linarith)
    have hd2 : d2 = 0 := by exact_mod_cast (show (d2 : ℝ) = 0 by linarith)
    subst hd4; subst hd3; subst hd2
    rcases hnc with h | h | h <;> simp at h
  have hp_ne0 : pPoly ≠ 0 := by
    intro h0
    have he0 : pPoly.eval 0 = 0 := by rw [h0]; simp
    have he1 : pPoly.eval 1 = 0 := by rw [h0]; simp
    have hem1 : pPoly.eval (-1) = 0 := by rw [h0]; simp
    have he2 : pPoly.eval 2 = 0 := by rw [h0]; simp
    rw [hp_eval] at he0 he1 hem1 he2
    have hd4 : d4 = 0 := by exact_mod_cast (show (d4 : ℝ) = 0 by linarith)
    have hd3 : d3 = 0 := by exact_mod_cast (show (d3 : ℝ) = 0 by linarith)
    have hd2 : d2 = 0 := by exact_mod_cast (show (d2 : ℝ) = 0 by linarith)
    subst hd4; subst hd3; subst hd2
    rcases hnc with h | h | h <;> simp at h
  let badS : Finset ℝ :=
    pPoly.roots.toFinset ∪ p'Poly.roots.toFinset ∪ qPoly.roots.toFinset ∪ r2Poly.roots.toFinset
  have hbad_card : badS.card ≤ 9 := by
    have h1 : pPoly.roots.toFinset.card ≤ 3 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hp_deg)
    have h2 : p'Poly.roots.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hp'_deg)
    have h3 : qPoly.roots.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hq_deg)
    have h4 : r2Poly.roots.toFinset.card ≤ 2 := le_trans (Multiset.toFinset_card_le _) (le_trans (Polynomial.card_roots' _) hr2_deg)
    have hu1 := card_union_le (pPoly.roots.toFinset ∪ p'Poly.roots.toFinset ∪ qPoly.roots.toFinset) r2Poly.roots.toFinset
    have hu2 := card_union_le (pPoly.roots.toFinset ∪ p'Poly.roots.toFinset) qPoly.roots.toFinset
    have hu3 := card_union_le pPoly.roots.toFinset p'Poly.roots.toFinset
    dsimp [badS]; omega
  let slopeOf (uv : ℕ × ℕ) : ℝ := (uv.1 : ℝ) / (uv.2 : ℝ)
  have hp_val_eq : ∀ uv ∈ S, (uv.2 : ℝ) ^ 3 * pPoly.eval (slopeOf uv) = (R0 : ℝ) := by
    intro uv huv
    rcases hS' uv huv with ⟨_, _, hvlo, _, _, heq⟩
    have hvpos : (0 : ℝ) < (uv.2 : ℝ) := by exact_mod_cast (show 0 < uv.2 by omega)
    have heqR : (d4 : ℝ) * (uv.1 : ℝ) ^ 3 + (d3 : ℝ) * (uv.1 : ℝ) ^ 2 * (uv.2 : ℝ) +
        (d2 : ℝ) * (uv.1 : ℝ) * (uv.2 : ℝ) ^ 2 + (d1 : ℝ) * (uv.2 : ℝ) ^ 3 = (R0 : ℝ) := by
      exact_mod_cast heq
    rw [hp_eval]
    dsimp [slopeOf]
    field_simp [hvpos.ne']
    linarith
  have hslope_inj : Set.InjOn slopeOf S := by
    intro uv1 huv1 uv2 huv2 heq
    have h1 := hp_val_eq uv1 huv1
    have h2 := hp_val_eq uv2 huv2
    rw [heq] at h1
    have hp_pos : 0 < pPoly.eval (slopeOf uv2) := by
      have hv2_pos : (0 : ℝ) < (uv2.2 : ℝ) := by
        have := (hS' uv2 huv2).2.2.1; exact_mod_cast (show 0 < uv2.2 by omega)
      nlinarith [pow_pos hv2_pos 3]
    have hv3 : (uv1.2 : ℝ) ^ 3 = (uv2.2 : ℝ) ^ 3 := mul_right_cancel₀ hp_pos.ne' (h1.trans h2.symm)
    have hv_eq : uv1.2 = uv2.2 := by
      have h1' : (uv1.2 : ℝ) = (uv2.2 : ℝ) :=
        (pow_left_inj₀ (Nat.cast_nonneg _) (Nat.cast_nonneg _) (by norm_num : 3 ≠ 0)).mp hv3
      exact_mod_cast h1'
    have hvpos : (0 : ℝ) < (uv1.2 : ℝ) := by
      have := (hS' uv1 huv1).2.2.1; exact_mod_cast (show 0 < uv1.2 by omega)
    dsimp [slopeOf] at heq
    rw [hv_eq] at heq hvpos
    have hu_eq : uv1.1 = uv2.1 := by
      have h1' : (uv1.1 : ℝ) = (uv2.1 : ℝ) := (div_left_inj' hvpos.ne').mp heq
      exact_mod_cast h1'
    exact Prod.ext hu_eq hv_eq
  let Sbad := S.filter fun uv => slopeOf uv ∈ badS
  let Sgood := S.filter fun uv => slopeOf uv ∉ badS
  have hS_split : S.card = Sbad.card + Sgood.card := (card_filter_add_card_filter_not _).symm
  have hSbad_card : Sbad.card ≤ 9 := by
    have hinj : Set.InjOn slopeOf Sbad := hslope_inj.mono (filter_subset _ _)
    have himg : Sbad.image slopeOf ⊆ badS := by
      intro s hs
      rcases mem_image.mp hs with ⟨uv, huv, rfl⟩
      exact (mem_filter.mp huv).2
    calc
      Sbad.card = (Sbad.image slopeOf).card := (card_image_iff.mpr hinj).symm
      _ ≤ badS.card := card_le_card himg
      _ ≤ 9 := hbad_card
  let bucket (s : ℝ) : ℕ := (badS.filter fun b => b < s).card
  have hbucket_lt : ∀ s : ℝ, bucket s < 10 := by
    intro s
    have hle : (badS.filter fun b => b < s).card ≤ badS.card := card_le_card (filter_subset _ _)
    dsimp [bucket]; omega
  have hgood_part : Sgood.card = ∑ j ∈ range 10, (Sgood.filter fun uv => bucket (slopeOf uv) = j).card := by
    rw [← card_biUnion]
    · congr 1; ext uv
      simp only [mem_biUnion, mem_range, mem_filter]
      constructor
      · intro h; exact ⟨bucket (slopeOf uv), hbucket_lt _, h, rfl⟩
      · rintro ⟨_, _, h, _⟩; exact h
    · intro j1 _ j2 _ hne
      rw [Function.onFun, Finset.disjoint_left]
      intro uv h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
  have hbucket_bound : ∀ j ∈ range 10,
      ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) ≤
        2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro j _
    set Sj := Sgood.filter fun uv => bucket (slopeOf uv) = j
    apply card_noncube_cubic_bucket (U := U) hR0 hV hA pPoly p'Poly qPoly r2Poly
      hp_eval hp'_eval hq_eval hr2_eval hp_ne0 hp'_ne0 hq_ne0 Sj
      (fun uv huv => hS' uv (mem_filter.mp (mem_filter.mp huv).1).1)
      (hslope_inj.mono (Subset.trans (filter_subset _ _) (filter_subset _ _)))
    intro uv1 huv1 uv2 huv2 hlt s hs
    have hb1 : bucket (slopeOf uv1) = j := (mem_filter.mp huv1).2
    have hb2 : bucket (slopeOf uv2) = j := (mem_filter.mp huv2).2
    have hnot2 : slopeOf uv2 ∉ badS := (mem_filter.mp (mem_filter.mp huv2).1).2
    have hs_not_bad : s ∉ badS := by
      intro hbad
      have hsub : badS.filter (· < slopeOf uv1) ⊆ badS.filter (· < slopeOf uv2) := by
        intro b hb
        rcases mem_filter.mp hb with ⟨hbS, hblt⟩
        exact mem_filter.mpr ⟨hbS, lt_trans hblt hlt⟩
      have heq_fil : badS.filter (· < slopeOf uv1) = badS.filter (· < slopeOf uv2) :=
        Finset.eq_of_subset_of_card_le hsub (by dsimp [bucket] at hb1 hb2; omega)
      have hs_lt2 : s < slopeOf uv2 := lt_of_le_of_ne hs.2 (fun h => hnot2 (h ▸ hbad))
      have hs_in2 : s ∈ badS.filter (· < slopeOf uv2) := mem_filter.mpr ⟨hbad, hs_lt2⟩
      rw [← heq_fil] at hs_in2
      have hs_lt1 : s < slopeOf uv1 := (mem_filter.mp hs_in2).2
      linarith [hs.1]
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_left; apply mem_union_left
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr h0)
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_left; apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp'_ne0).mpr h0)
    · intro h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_left; apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hq_ne0).mpr h0)
    · intro hr2ne h0; apply hs_not_bad; dsimp [badS]
      apply mem_union_right
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hr2ne).mpr h0)
  have hSgood_bd : (Sgood.card : ℝ) ≤ 20 + 180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
    have h1 : (Sgood.card : ℝ) = ∑ j ∈ range 10, ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) := by
      exact_mod_cast hgood_part
    rw [h1]
    have h2 : ∑ j ∈ range 10, ((Sgood.filter fun uv => bucket (slopeOf uv) = j).card : ℝ) ≤
        ∑ _j ∈ range 10, (2 + 14 * (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3)) := sum_le_sum hbucket_bound
    rw [sum_const, card_range, nsmul_eq_mul] at h2
    have h2pow : (2 : ℝ) ^ ((1 : ℝ) / 3) ≤ 9 / 7 := by
      have h3 : ((2 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (9 / 7 : ℝ) ^ 3 := by
        rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 2)]
        norm_num
      exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
    have hmul_rpow : (2 * A * (V : ℝ)) ^ ((1 : ℝ) / 3) = (2 : ℝ) ^ ((1 : ℝ) / 3) * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
      rw [mul_assoc, Real.mul_rpow (by norm_num) (by positivity)]
    rw [hmul_rpow] at h2
    have h140 : 10 * (14 * ((2 : ℝ) ^ ((1 : ℝ) / 3) * (A * (V : ℝ)) ^ ((1 : ℝ) / 3))) ≤
        180 * (A * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
      nlinarith [show (0 : ℝ) ≤ (A * (V : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
    linarith
  have hS_splitR : (S.card : ℝ) = (Sbad.card : ℝ) + (Sgood.card : ℝ) := by exact_mod_cast hS_split
  have hSbadR : (Sbad.card : ℝ) ≤ 9 := by exact_mod_cast hSbad_card
  linarith


/-! Section 7: Jarnik O((UV/M)^(1/3)) bound for non-cube cubics & unified perfect-cube handling -/

private lemma Rval_mem_Mset {X U V h : ℕ} (hh : 1 ≤ h)
    {c1 c2 c3 c4 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    {t : (ℕ × ℕ) × (ℕ × ℕ)} (htd : t ∈ diagSet X U V h)
    (hlin : c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    let Dc : ℤ := c2 * c3 - c1 * c4
    let Ndiv : ℕ := h * Dc.natAbs
    let Rval : ℤ := c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
      c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
    Rval = 0 ∨ Rval.natAbs ∈ Ndiv.divisors := by
  intro Dc Ndiv Rval
  have hNdiv_pos : 1 ≤ Ndiv := Nat.mul_pos hh (Int.natAbs_pos.mpr hdelta_ne)
  rcases mem_filter.mp htd with ⟨hm, hcop, heq_quad⟩
  have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp hm).1).1).1
  have hquadZ : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 - (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 = (h : ℤ) := by
    have : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 = (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 + (h : ℤ) := by
      exact_mod_cast heq_quad
    linarith
  let L1 : ℤ := c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)
  let L2 : ℤ := -(c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ))
  have haR : (t.1.1 : ℤ) * Rval = (h : ℤ) * L1 := by
    dsimp [Rval, L1]
    linear_combination (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) * hquadZ + (t.2.2 : ℤ) ^ 2 * hlin
  have haL : (t.1.1 : ℤ) * L2 = (t.1.2 : ℤ) * L1 := by
    dsimp [L1, L2]; linarith
  by_cases hR0 : Rval = 0
  · exact Or.inl hR0
  · right
    have hL1_ne : L1 ≠ 0 := by
      intro h0; rw [h0, mul_zero] at haR
      have : (t.1.1 : ℤ) ≠ 0 := by omega
      exact hR0 ((mul_eq_zero.mp haR).resolve_left this)
    set g : ℕ := Int.gcd L1 L2
    have hg_pos : 1 ≤ g := by
      have : g ≠ 0 := fun h0 => hL1_ne (Int.gcd_eq_zero_iff.mp h0).1
      omega
    have hg_dvd_L1 : (g : ℤ) ∣ L1 := Int.gcd_dvd_left L1 L2
    have hg_dvd_L2 : (g : ℤ) ∣ L2 := Int.gcd_dvd_right L1 L2
    have hg_dvd_Dc : g ∣ Dc.natAbs := by
      have hd1 : (g : ℤ) ∣ Dc * (t.2.1 : ℤ) := by
        have : -(Dc * (t.2.1 : ℤ)) = c3 * L2 + c1 * L1 := by dsimp [Dc, L1, L2]; ring
        have hd : (g : ℤ) ∣ -(Dc * (t.2.1 : ℤ)) := by
          rw [this]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_L2 _) (dvd_mul_of_dvd_right hg_dvd_L1 _)
        exact dvd_neg.mp hd
      have hd2 : (g : ℤ) ∣ Dc * (t.2.2 : ℤ) := by
        have : Dc * (t.2.2 : ℤ) = c4 * L2 + c2 * L1 := by dsimp [Dc, L1, L2]; ring
        rw [this]; exact dvd_add (dvd_mul_of_dvd_right hg_dvd_L2 _) (dvd_mul_of_dvd_right hg_dvd_L1 _)
      have hd1N : g ∣ Dc.natAbs * t.2.1 := by
        have := Int.natCast_dvd.mp hd1; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hd2N : g ∣ Dc.natAbs * t.2.2 := by
        have := Int.natCast_dvd.mp hd2; rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
      have hgcd := Nat.dvd_gcd hd1N hd2N
      rw [Nat.gcd_mul_left, hcop.gcd_eq_one, mul_one] at hgcd
      exact hgcd
    set l1 : ℤ := L1 / (g : ℤ)
    set l2 : ℤ := L2 / (g : ℤ)
    have hl1_mul : (g : ℤ) * l1 = L1 := Int.mul_ediv_cancel' hg_dvd_L1
    have hl2_mul : (g : ℤ) * l2 = L2 := Int.mul_ediv_cancel' hg_dvd_L2
    have hl1_ne : l1 ≠ 0 := by intro h0; rw [h0, mul_zero] at hl1_mul; exact hL1_ne hl1_mul.symm
    have hcop_l : IsCoprime l1 l2 := by
      rw [Int.isCoprime_iff_gcd_eq_one]
      have hmul : Int.gcd ((g : ℤ) * l1) ((g : ℤ) * l2) = g * Int.gcd l1 l2 := by
        rw [Int.gcd_mul_left, Int.natAbs_natCast]
      rw [hl1_mul, hl2_mul] at hmul
      have h1 : g * Int.gcd l1 l2 = g * 1 := by rw [← hmul, mul_one]
      exact Nat.eq_of_mul_eq_mul_left hg_pos h1
    have hl1_dvd_a : l1 ∣ (t.1.1 : ℤ) := by
      have heq_l : (t.1.1 : ℤ) * l2 = (t.1.2 : ℤ) * l1 := by
        have : (g : ℤ) * ((t.1.1 : ℤ) * l2) = (g : ℤ) * ((t.1.2 : ℤ) * l1) := by
          calc
            (g : ℤ) * ((t.1.1 : ℤ) * l2) = (t.1.1 : ℤ) * ((g : ℤ) * l2) := by ring
            _ = (t.1.1 : ℤ) * L2 := by rw [hl2_mul]
            _ = (t.1.2 : ℤ) * L1 := haL
            _ = (t.1.2 : ℤ) * ((g : ℤ) * l1) := by rw [← hl1_mul]
            _ = (g : ℤ) * ((t.1.2 : ℤ) * l1) := by ring
        exact mul_left_cancel₀ (by omega : (g : ℤ) ≠ 0) this
      exact hcop_l.dvd_of_dvd_mul_right ⟨(t.1.2 : ℤ), by linarith⟩
    rcases hl1_dvd_a with ⟨k, hk⟩
    have hR_dvd_hg : Rval ∣ (h : ℤ) * (g : ℤ) := by
      refine ⟨k, ?_⟩
      have : l1 * (Rval * k) = l1 * ((h : ℤ) * (g : ℤ)) := by
        calc
          l1 * (Rval * k) = (l1 * k) * Rval := by ring
          _ = (t.1.1 : ℤ) * Rval := by rw [← hk]
          _ = (h : ℤ) * L1 := haR
          _ = (h : ℤ) * ((g : ℤ) * l1) := by rw [← hl1_mul]
          _ = l1 * ((h : ℤ) * (g : ℤ)) := by ring
      exact (mul_left_cancel₀ hl1_ne this).symm
    have hR_dvd_N : Rval.natAbs ∣ Ndiv := by
      have h1 : Rval.natAbs ∣ h * g := by
        have := Int.natAbs_dvd_natAbs.mpr hR_dvd_hg
        rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
      exact h1.trans (Nat.mul_dvd_mul_left h hg_dvd_Dc)
    exact Nat.mem_divisors.mpr ⟨hR_dvd_N, by omega⟩

private lemma case2_jarnik_bound {X U V h M idx : ℕ}
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub_p : T ⊆ patchSet X U V h M idx)
    {c1 c2 c3 c4 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    (hnoncube : 3 * c4 * c2 ≠ c3 ^ 2 ∨ 9 * c4 * c1 ≠ c3 * c2 ∨ 3 * c3 * c1 ≠ c2 ^ 2)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    (T.card : ℝ) ≤ 300 * (1 + 2 * ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ)) *
      (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
  classical
  set Ndiv : ℕ := h * (c2 * c3 - c1 * c4).natAbs
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (mem_filter.mp (hT_sub_p ht)).1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  let Rval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
    c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
  let Mpos : Finset ℤ := (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
  have hMpos_card : (Mpos.card : ℝ) ≤ 2 * (Ndiv.divisors.card : ℝ) := by
    have hnat : Mpos.card ≤ 2 * Ndiv.divisors.card := by
      calc
        Mpos.card ≤ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card +
            (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
        _ ≤ Ndiv.divisors.card + Ndiv.divisors.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * Ndiv.divisors.card := by ring
    exact_mod_cast hnat
  let T0 := T.filter fun t => Rval t = 0
  let T1 := T.filter fun t => Rval t ≠ 0
  have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  -- Bound T0.card <= 3
  have hT0_card : T0.card ≤ 3 := by
    let pPoly : Polynomial ℝ :=
      Polynomial.C (c4 : ℝ) * Polynomial.X ^ 3 + Polynomial.C (c3 : ℝ) * Polynomial.X ^ 2 +
      Polynomial.C (c2 : ℝ) * Polynomial.X + Polynomial.C (c1 : ℝ)
    have hp_eval : ∀ s : ℝ, pPoly.eval s = (c4 : ℝ) * s ^ 3 + (c3 : ℝ) * s ^ 2 + (c2 : ℝ) * s + (c1 : ℝ) := by
      intro s; simp [pPoly]
    have hp_deg : pPoly.natDegree ≤ 3 := by dsimp [pPoly]; compute_degree!
    have hp_ne0 : pPoly ≠ 0 := by
      intro h0
      have he0 : pPoly.eval 0 = 0 := by rw [h0]; simp
      have he1 : pPoly.eval 1 = 0 := by rw [h0]; simp
      have hem1 : pPoly.eval (-1) = 0 := by rw [h0]; simp
      have he2 : pPoly.eval 2 = 0 := by rw [h0]; simp
      rw [hp_eval] at he0 he1 hem1 he2
      have hc4 : c4 = 0 := by exact_mod_cast (show (c4 : ℝ) = 0 by linarith)
      have hc3 : c3 = 0 := by exact_mod_cast (show (c3 : ℝ) = 0 by linarith)
      have hc2 : c2 = 0 := by exact_mod_cast (show (c2 : ℝ) = 0 by linarith)
      subst hc4; subst hc3; subst hc2
      exact hdelta_ne (by ring)
    let slopeOf (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℝ := (t.2.1 : ℝ) / (t.2.2 : ℝ)
    have hinj : Set.InjOn slopeOf T0 := by
      intro t1 ht1 t2 ht2 hseq
      have hd1 := hT_sub_d (mem_filter.mp ht1).1
      have hd2 := hT_sub_d (mem_filter.mp ht2).1
      have hcop1 := (mem_filter.mp hd1).2.1
      have hcop2 := (mem_filter.mp hd2).2.1
      have hv1_pos : (0 : ℝ) < (t1.2.2 : ℝ) := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).2).1
        exact_mod_cast (show 0 < t1.2.2 by omega)
      have hv2_pos : (0 : ℝ) < (t2.2.2 : ℝ) := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd2).1).2).2).1
        exact_mod_cast (show 0 < t2.2.2 by omega)
      have hcrossR : (t1.2.1 : ℝ) * (t2.2.2 : ℝ) = (t2.2.1 : ℝ) * (t1.2.2 : ℝ) := by
        dsimp [slopeOf] at hseq
        rwa [div_eq_div_iff hv1_pos.ne' hv2_pos.ne'] at hseq
      have hcross : t1.2.1 * t2.2.2 = t2.2.1 * t1.2.2 := by exact_mod_cast hcrossR
      have hu : t1.2.1 = t2.2.1 := Nat.dvd_antisymm
        (hcop1.dvd_of_dvd_mul_right ⟨t2.2.2, by linarith⟩)
        (hcop2.dvd_of_dvd_mul_right ⟨t1.2.2, by linarith⟩)
      have hu_pos : 0 < t1.2.1 := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd1).1).2).1).1; omega
      have hv : t1.2.2 = t2.2.2 := by rw [← hu] at hcross; exact Nat.eq_of_mul_eq_mul_left hu_pos hcross.symm
      exact diagSet_unique_ab hUV2 hd1 hd2 hu hv
    have himg : T0.image slopeOf ⊆ pPoly.roots.toFinset := by
      intro s hs
      rcases mem_image.mp hs with ⟨t, ht, rfl⟩
      have hR0 : Rval t = 0 := (mem_filter.mp ht).2
      have hd := hT_sub_d (mem_filter.mp ht).1
      have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp hd).1).2).2).1
        exact_mod_cast (show 0 < t.2.2 by omega)
      have heval0 : pPoly.eval (slopeOf t) = 0 := by
        rw [hp_eval]; dsimp [slopeOf]
        have hR0R : (c4 : ℝ) * (t.2.1 : ℝ) ^ 3 + (c3 : ℝ) * (t.2.1 : ℝ) ^ 2 * (t.2.2 : ℝ) +
            (c2 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ) ^ 2 + (c1 : ℝ) * (t.2.2 : ℝ) ^ 3 = 0 := by
          exact_mod_cast hR0
        field_simp [hv_pos.ne']
        linarith
      exact Multiset.mem_toFinset.mpr ((Polynomial.mem_roots hp_ne0).mpr heval0)
    calc
      T0.card = (T0.image slopeOf).card := (card_image_iff.mpr hinj).symm
      _ ≤ pPoly.roots.toFinset.card := card_le_card himg
      _ ≤ pPoly.roots.card := Multiset.toFinset_card_le _
      _ ≤ pPoly.natDegree := Polynomial.card_roots' _
      _ ≤ 3 := hp_deg
  -- Cover T1 by Mpos
  have hcov : T1 ⊆ Mpos.biUnion fun R => T1.filter fun t => Rval t = R := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hRne := (mem_filter.mp ht).2
    have hmem := Rval_mem_Mset hh1 hdelta_ne (hT_sub_d htT) (heq t htT)
    rcases hmem with h0 | hdvd
    · exact False.elim (hRne h0)
    · have hR_in : Rval t ∈ Mpos := by
        rcases lt_or_gt_of_ne hRne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
      exact mem_biUnion.mpr ⟨Rval t, hR_in, mem_filter.mpr ⟨ht, rfl⟩⟩
  have hfib : ∀ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) ≤
      29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
    intro R _
    set F := T1.filter fun t => Rval t = R
    by_cases hR0 : R = 0
    · have hFempty : F = ∅ := by
        ext t; simp only [F, mem_filter, notMem_empty, iff_false, not_and]
        intro ht1 hReq; exact (mem_filter.mp ht1).2 (hReq.trans hR0)
      rw [hFempty, card_empty, Nat.cast_zero]; positivity
    · have hinj : Set.InjOn (fun t : (ℕ × ℕ) × (ℕ × ℕ) => t.2) F := by
        intro t1 ht1 t2 ht2 h2eq
        have hd1 := hT_sub_d (mem_filter.mp (mem_filter.mp ht1).1).1
        have hd2 := hT_sub_d (mem_filter.mp (mem_filter.mp ht2).1).1
        exact diagSet_unique_ab hUV2 hd1 hd2 (congrArg Prod.fst h2eq) (congrArg Prod.snd h2eq)
      set S := F.image (fun t => t.2)
      have hcard_eq : F.card = S.card := (card_image_iff.mpr hinj).symm
      have hS_bd : (S.card : ℝ) ≤ 29 + 180 * ((3 * (U : ℝ) / (M : ℝ)) * (V : ℝ)) ^ ((1 : ℝ) / 3) := by
        apply card_noncube_cubic_sector hR0 hnoncube hU1 hV1 (by positivity : 0 < 3 * (U : ℝ) / (M : ℝ)) S
        intro uv huv
        rcases mem_image.mp huv with ⟨t, htF, rfl⟩
        have ht1 := (mem_filter.mp htF).1
        have hReq : Rval t = R := (mem_filter.mp htF).2
        have htp := hT_sub_p (mem_filter.mp ht1).1
        rcases mem_filter.mp htp with ⟨htd, hr_lo, hr_hi⟩
        rcases mem_product.mp (mem_product.mp (mem_filter.mp htd).1).2 with ⟨hu_m, hv_m⟩
        have hu_ico := mem_Ico.mp hu_m
        have hv_ico := mem_Ico.mp hv_m
        have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by exact_mod_cast (show 0 < t.2.2 by omega)
        have hv_hiR : (t.2.2 : ℝ) < 2 * (V : ℝ) := by exact_mod_cast hv_ico.2
        have hu_err : |(t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ)| ≤ 3 * (U : ℝ) / (M : ℝ) := by
          have h1 : 0 ≤ (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx := by linarith only [hr_lo]
          have h2 : (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx ≤ patchW U V M := by linarith only [hr_hi]
          have h3 : (t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ) =
              ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ) := by field_simp [hv_pos.ne']
          rw [h3, abs_of_nonneg (mul_nonneg h1 hv_pos.le)]
          calc
            ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ)
              ≤ patchW U V M * (2 * (V : ℝ)) := mul_le_mul h2 hv_hiR.le hv_pos.le hWI_pos.le
            _ = 3 * (U : ℝ) / (M : ℝ) := by dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
        exact ⟨hu_ico.1, hu_ico.2, hv_ico.1, hv_ico.2, hu_err, hReq⟩
      have h3pow : (3 : ℝ) ^ ((1 : ℝ) / 3) ≤ 3 / 2 := by
        have h3 : ((3 : ℝ) ^ ((1 : ℝ) / 3)) ^ 3 ≤ (3 / 2 : ℝ) ^ 3 := by
          rw [← Real.rpow_mul_natCast (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
        exact (pow_le_pow_iff_left₀ (by positivity) (by norm_num) (by norm_num : 3 ≠ 0)).mp h3
      have hrew : ((3 * (U : ℝ) / (M : ℝ)) * (V : ℝ)) ^ ((1 : ℝ) / 3) =
          (3 : ℝ) ^ ((1 : ℝ) / 3) * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) := by
        have : (3 * (U : ℝ) / (M : ℝ)) * (V : ℝ) = 3 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) := by ring
        rw [this, Real.mul_rpow (by norm_num) (by positivity)]
      rw [hcard_eq]
      rw [hrew] at hS_bd
      nlinarith [h3pow, hS_bd, show (0 : ℝ) ≤ ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity]
  have hT1_bd : (T1.card : ℝ) ≤ (2 * (Ndiv.divisors.card : ℝ)) *
      (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
    have h1 : (T1.card : ℝ) ≤ ∑ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    calc
      (T1.card : ℝ) ≤ ∑ _R ∈ Mpos, (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        h1.trans (sum_le_sum hfib)
      _ = (Mpos.card : ℝ) * (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
        rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Ndiv.divisors.card : ℝ)) * (29 + 270 * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
        mul_le_mul_of_nonneg_right hMpos_card (by positivity)
  have hsplitR : (T.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hsplit
  have hT0R : (T0.card : ℝ) ≤ 3 := by exact_mod_cast hT0_card
  set Z : ℝ := ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)
  have hZnn : 0 ≤ Z := by positivity
  have hτnn : (0 : ℝ) ≤ (Ndiv.divisors.card : ℝ) := Nat.cast_nonneg _
  nlinarith [hsplitR, hT0R, hT1_bd, hZnn, hτnn]

private lemma case3_cube_large_p_bound {X U V h M Q pN qN : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hpN1 : 1 ≤ pN) (hqN1 : 1 ≤ qN) (hcop_qpN : Nat.Coprime qN pN)
    (hQ_lt_p : Q < pN) (hUV2 : X ≤ (U * V) ^ 2)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT_sub_d : T ⊆ diagSet X U V h)
    {c1 c2 c3 c4 K1 K2 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0) (hK2_ne : K2 ≠ 0)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0)
    (hRval_cube : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
      K1 * (c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
        c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3) =
      K2 * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3)
    (hcase3_eqs : ∀ t ∈ T, (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ≠ 0 →
      let dN := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
      1 ≤ dN ∧ (dN : ℤ) = (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ∧
      t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) ∧
      t.1.2 * dN ^ 3 = h * qN ^ 2 * (2 * pN * t.2.1 - dN) ∧
      dN ≤ pN * t.2.1 ∧ U * pN < 6 * V * qN ∧ V * qN < 6 * U * pN ∧
      dN ∣ 2 * h * pN * qN) :
    (T.card : ℝ) ≤ 300 * (1 + 2 * ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ)) := by
  classical
  set Ndiv : ℕ := h * (c2 * c3 - c1 * c4).natAbs
  let Rval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
    c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
  let T0 := T.filter fun t => (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) = 0
  let T1 := T.filter fun t => (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ≠ 0
  have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  have hT0_le1 : T0.card ≤ 1 := by
    apply card_linear_uv_le_one (p := -(pN : ℤ)) (q := (qN : ℤ)) hUV2 T0 (Subset.trans (filter_subset _ _) hT_sub_d)
    · left; omega
    · intro t ht; linarith only [(mem_filter.mp ht).2]
  let Mpos : Finset ℤ := (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
    (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
  have hMpos_card : (Mpos.card : ℝ) ≤ 2 * (Ndiv.divisors.card : ℝ) := by
    have hnat : Mpos.card ≤ 2 * Ndiv.divisors.card := by
      calc
        Mpos.card ≤ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card +
            (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
        _ ≤ Ndiv.divisors.card + Ndiv.divisors.card := Nat.add_le_add card_image_le card_image_le
        _ = 2 * Ndiv.divisors.card := by ring
    exact_mod_cast hnat
  have hcov : T1 ⊆ Mpos.biUnion fun R => T1.filter fun t => Rval t = R := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hd_ne := (mem_filter.mp ht).2
    have hRne : Rval t ≠ 0 := by
      intro h0
      have hc := hRval_cube t
      change K1 * Rval t = K2 * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 at hc
      rw [h0, mul_zero] at hc
      have hcube0 : ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 = 0 :=
        (mul_eq_zero.mp hc.symm).resolve_left hK2_ne
      have hmul0 : ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) *
          (((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) *
          ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ))) = 0 := by
        linear_combination hcube0
      rcases mul_eq_zero.mp hmul0 with h1 | h1
      · exact hd_ne h1
      · rcases mul_eq_zero.mp h1 with h2 | h2 <;> exact hd_ne h2
    have hmem := Rval_mem_Mset hh1 hdelta_ne (hT_sub_d htT) (heq t htT)
    rcases hmem with h0 | hdvd
    · exact False.elim (hRne h0)
    · have hR_in : Rval t ∈ Mpos := by
        rcases lt_or_gt_of_ne hRne with hlt | hgt
        · exact mem_union_right _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
        · exact mem_union_left _ (mem_image.mpr ⟨(Rval t).natAbs, hdvd, by omega⟩)
      exact mem_biUnion.mpr ⟨Rval t, hR_in, mem_filter.mpr ⟨ht, rfl⟩⟩
  have h4X_le : 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pN : ℝ) ^ 2) ≤ 2 := by
    have hMUV : 20 * X ≤ M * (U * V) := by
      have h3 : (20 * X) ^ 3 ≤ (M * (U * V)) ^ 3 := by
        have hUV1 : 1 ≤ U * V := Nat.mul_pos hU1 hV1
        have h8000 : 8000 * X ^ 3 ≤ 8000 * h * X ^ 3 := by
          have := Nat.mul_le_mul_right (X ^ 3) (Nat.mul_le_mul_left 8000 hh1)
          linarith only [this, show 8000 * 1 * X ^ 3 = 8000 * X ^ 3 by ring]
        have h1 : 8000 * X ^ 3 ≤ M ^ 3 * (U * V) ^ 2 := le_trans h8000 (le_of_lt hM_spec)
        calc
          (20 * X) ^ 3 = 8000 * X ^ 3 := by ring
          _ ≤ M ^ 3 * (U * V) ^ 2 := h1
          _ = (M ^ 3 * (U * V) ^ 2) * 1 := (Nat.mul_one _).symm
          _ ≤ (M ^ 3 * (U * V) ^ 2) * (U * V) := Nat.mul_le_mul_left _ hUV1
          _ = (M * (U * V)) ^ 3 := by ring
      exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp h3
    have hU2Q2 : 2 * X ≤ U ^ 2 * pN ^ 2 := by
      have h1 : 2 * M * V * U ≤ 12 * Q ^ 2 * U ^ 2 := by
        have := Nat.mul_le_mul_right U (le_of_lt hQ_sq_gt)
        linarith only [this, show 12 * Q ^ 2 * U * U = 12 * Q ^ 2 * U ^ 2 by ring]
      have h2 : Q ^ 2 ≤ pN ^ 2 := Nat.pow_le_pow_left (le_of_lt hQ_lt_p) 2
      have h3 : 12 * Q ^ 2 * U ^ 2 ≤ 12 * pN ^ 2 * U ^ 2 :=
        Nat.mul_le_mul_right (U ^ 2) (Nat.mul_le_mul_left 12 h2)
      have h4 : 40 * X ≤ 12 * (U ^ 2 * pN ^ 2) := by
        linarith only [hMUV, h1, h3, show 2 * M * V * U = 2 * (M * (U * V)) by ring,
          show 12 * pN ^ 2 * U ^ 2 = 12 * (U ^ 2 * pN ^ 2) by ring]
      omega
    have hU2p2_pos : (0 : ℝ) < (U : ℝ) ^ 2 * (pN : ℝ) ^ 2 := by positivity
    rw [div_le_iff₀ hU2p2_pos]
    have hR : 2 * (X : ℝ) ≤ (U : ℝ) ^ 2 * (pN : ℝ) ^ 2 := by exact_mod_cast hU2Q2
    linarith
  have hfib : ∀ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) ≤ 3 := by
    intro R _
    set F := T1.filter fun t => Rval t = R
    by_cases hFne : F.Nonempty
    · obtain ⟨t0, ht0⟩ := hFne
      have ht0_1 := (mem_filter.mp ht0).1
      have ht0_T := (mem_filter.mp ht0_1).1
      have ht0_dne := (mem_filter.mp ht0_1).2
      have ht0_Req : Rval t0 = R := (mem_filter.mp ht0).2
      rcases hcase3_eqs t0 ht0_T ht0_dne with ⟨hdN1, hdN_eq, _, _, _, hq_lo_N, _, _⟩
      set d0 := ((qN : ℤ) * (t0.2.2 : ℤ) - (pN : ℤ) * (t0.2.1 : ℤ)).toNat
      have hF_bd : (F.card : ℝ) ≤ 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pN : ℝ) ^ 2) := by
        apply case3_fixed_pqd_card hX1 hU1 hV1 hh1 hpN1 hqN1 hdN1 hcop_qpN hUV2 hq_lo_N F
          (fun t ht => hT_sub_d (mem_filter.mp (mem_filter.mp ht).1).1)
        intro t ht
        have ht1 := (mem_filter.mp ht).1
        have htT := (mem_filter.mp ht1).1
        have htdne := (mem_filter.mp ht1).2
        have htReq : Rval t = R := (mem_filter.mp ht).2
        rcases hcase3_eqs t htT htdne with ⟨_, hd_eq', ha', hb', hle', _, _, _⟩
        set d' := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
        have hd_eq_d0 : d' = d0 := by
          have hc1 : K1 * Rval t = K2 * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 := hRval_cube t
          have hc0 : K1 * Rval t0 = K2 * ((qN : ℤ) * (t0.2.2 : ℤ) - (pN : ℤ) * (t0.2.1 : ℤ)) ^ 3 := hRval_cube t0
          rw [htReq] at hc1; rw [ht0_Req] at hc0
          have hcube_eq : ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 =
              ((qN : ℤ) * (t0.2.2 : ℤ) - (pN : ℤ) * (t0.2.1 : ℤ)) ^ 3 :=
            mul_left_cancel₀ hK2_ne (hc1.symm.trans hc0)
          rw [← hd_eq', ← hdN_eq] at hcube_eq
          have hnat : d' ^ 3 = d0 ^ 3 := by exact_mod_cast hcube_eq
          exact (Nat.pow_left_inj (by norm_num : 3 ≠ 0)).mp hnat
        rw [← hd_eq_d0]
        exact ⟨hd_eq', ha', hb', hle'⟩
      linarith
    · rw [Finset.not_nonempty_iff_eq_empty] at hFne
      rw [hFne, card_empty, Nat.cast_zero]; norm_num
  have hT1_bd : (T1.card : ℝ) ≤ 6 * (Ndiv.divisors.card : ℝ) := by
    have h1 : (T1.card : ℝ) ≤ ∑ R ∈ Mpos, ((T1.filter fun t => Rval t = R).card : ℝ) := by
      exact_mod_cast (card_le_card hcov).trans card_biUnion_le
    calc
      (T1.card : ℝ) ≤ ∑ _R ∈ Mpos, (3 : ℝ) := h1.trans (sum_le_sum hfib)
      _ = (Mpos.card : ℝ) * 3 := by rw [sum_const, nsmul_eq_mul]
      _ ≤ (2 * (Ndiv.divisors.card : ℝ)) * 3 := mul_le_mul_of_nonneg_right hMpos_card (by norm_num)
      _ = 6 * (Ndiv.divisors.card : ℝ) := by ring
  have hsplitR : (T.card : ℝ) = (T0.card : ℝ) + (T1.card : ℝ) := by exact_mod_cast hsplit
  have hT0R : (T0.card : ℝ) ≤ 1 := by exact_mod_cast hT0_le1
  have hτnn : (0 : ℝ) ≤ (Ndiv.divisors.card : ℝ) := Nat.cast_nonneg _
  linarith

private lemma case3_cube_patch_bound {X U V h M Q : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hUV2 : X ≤ (U * V) ^ 2) (hU8h : 8 * h ≤ U ^ 2)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hT_other : ∀ t ∈ T, t ∈ diagSet X U V h ∧ ¬ isCase3 U V h Q t)
    {c1 c2 c3 c4 : ℤ} (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    (hcube1 : 3 * c4 * c2 = c3 ^ 2) (hcube2 : 9 * c4 * c1 = c3 * c2) (hcube3 : 3 * c3 * c1 = c2 ^ 2)
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    (T.card : ℝ) ≤ 300 * (1 + 2 * ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ)) := by
  classical
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (hT_other t ht).1
  have hc4_ne : c4 ≠ 0 := by
    intro h0; rw [h0] at hcube1 hcube2
    have hc3 : c3 = 0 := by nlinarith
    rw [hc3] at hcube3
    have hc2 : c2 = 0 := by nlinarith
    exact hdelta_ne (by rw [h0, hc3, hc2]; ring)
  have hc3_ne : c3 ≠ 0 := by
    intro h0; rw [h0] at hcube2
    have hc1 : c1 = 0 := (mul_eq_zero.mp (show (9 * c4) * c1 = 0 by linarith)).resolve_left (by omega)
    exact hdelta_ne (by rw [h0, hc1]; ring)
  by_cases hsamesign : 0 < (3 * c4) * c3
  · -- Same sign: all c1, c2, c3, c4 have the same strict sign, so T = empty
    have hTempty : T = ∅ := by
      ext t; simp only [notMem_empty, iff_false]
      intro ht
      have hlin := heq t ht
      have htd := hT_sub_d ht
      rcases mem_product.mp (mem_filter.mp htd).1 with ⟨hab, huv⟩
      have ha : (0 : ℤ) < (t.1.1 : ℤ) := by have := (mem_Icc.mp (mem_product.mp hab).1).1; omega
      have hb : (0 : ℤ) < (t.1.2 : ℤ) := by have := (mem_Icc.mp (mem_product.mp hab).2).1; omega
      have hu : (0 : ℤ) < (t.2.1 : ℤ) := by have := (mem_Ico.mp (mem_product.mp huv).1).1; omega
      have hv : (0 : ℤ) < (t.2.2 : ℤ) := by have := (mem_Ico.mp (mem_product.mp huv).2).1; omega
      have hc2_ne : c2 ≠ 0 := by intro h0; rw [h0] at hcube1; exact hc3_ne (by nlinarith)
      rcases lt_or_gt_of_ne hc4_ne with hc4neg | hc4pos
      · have hc3neg : c3 < 0 := by nlinarith only [hsamesign, hc4neg]
        have hc2neg : c2 < 0 := by nlinarith only [hcube1, hc4neg, sq_pos_of_ne_zero hc3_ne]
        have hc1neg : c1 < 0 := by nlinarith only [hcube3, hc3neg, sq_pos_of_ne_zero hc2_ne]
        have h1 : c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc1neg (mul_pos ha hv)
        have h2 : c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc2neg (mul_pos ha hu)
        have h3 : c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc3neg (mul_pos hb hv)
        have h4 : c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) < 0 := mul_neg_of_neg_of_pos hc4neg (mul_pos hb hu)
        linarith only [hlin, h1, h2, h3, h4]
      · have hc3pos : 0 < c3 := by nlinarith only [hsamesign, hc4pos]
        have hc2pos : 0 < c2 := by nlinarith only [hcube1, hc4pos, sq_pos_of_ne_zero hc3_ne]
        have hc1pos : 0 < c1 := by nlinarith only [hcube3, hc3pos, sq_pos_of_ne_zero hc2_ne]
        have h1 : 0 < c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) := mul_pos hc1pos (mul_pos ha hv)
        have h2 : 0 < c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) := mul_pos hc2pos (mul_pos ha hu)
        have h3 : 0 < c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) := mul_pos hc3pos (mul_pos hb hv)
        have h4 : 0 < c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) := mul_pos hc4pos (mul_pos hb hu)
        linarith only [hlin, h1, h2, h3, h4]
    rw [hTempty, card_empty, Nat.cast_zero]; positivity
  · have hoppsign : (3 * c4) * c3 < 0 := by
      have hne : (3 * c4) * c3 ≠ 0 := mul_ne_zero (by omega) hc3_ne
      omega
    set g : ℕ := Nat.gcd (3 * c4).natAbs c3.natAbs
    have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right _ (Int.natAbs_pos.mpr hc3_ne)
    set pN : ℕ := (3 * c4).natAbs / g
    set qN : ℕ := c3.natAbs / g
    have hpN1 : 1 ≤ pN := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr (by omega)) (Nat.gcd_dvd_left _ _)) hg_pos
    have hqN1 : 1 ≤ qN := Nat.div_pos (Nat.le_of_dvd (Int.natAbs_pos.mpr hc3_ne) (Nat.gcd_dvd_right _ _)) hg_pos
    have hcop_qpN : Nat.Coprime qN pN := (Nat.coprime_div_gcd_div_gcd hg_pos).symm
    have hgp : g * pN = (3 * c4).natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hgq : g * qN = c3.natAbs := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    let s4 : ℤ := if 0 < c4 then 1 else -1
    have hs4_sq : s4 ^ 2 = 1 := by dsimp [s4]; split_ifs <;> norm_num
    have hs4_ne : s4 ≠ 0 := by dsimp [s4]; split_ifs <;> norm_num
    have h3c4_eq : 3 * c4 = s4 * (g : ℤ) * (pN : ℤ) := by
      have h1 : (g : ℤ) * (pN : ℤ) = ((3 * c4).natAbs : ℤ) := by exact_mod_cast hgp
      dsimp [s4]; split_ifs with hc
      · rw [one_mul, h1]; omega
      · rw [neg_one_mul, neg_mul, h1]; omega
    have hc3_eq : c3 = -s4 * (g : ℤ) * (qN : ℤ) := by
      have h1 : (g : ℤ) * (qN : ℤ) = (c3.natAbs : ℤ) := by exact_mod_cast hgq
      dsimp [s4]; split_ifs with hc
      · have : c3 < 0 := by nlinarith only [hoppsign, hc]
        rw [neg_one_mul, neg_mul, h1]; omega
      · have : 0 < c3 := by nlinarith only [hoppsign, hc, hc4_ne]
        rw [neg_neg, one_mul, h1]; omega
    have hcoeff4 : 27 * c4 ^ 2 * c4 = s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 3 := by
      calc 27 * c4 ^ 2 * c4 = (3 * c4) ^ 3 := by ring
        _ = (s4 * (g : ℤ) * (pN : ℤ)) ^ 3 := by rw [h3c4_eq]
        _ = s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 3 := by ring
        _ = s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 3 := by rw [hs4_sq]; ring
    have hcoeff3 : 27 * c4 ^ 2 * c3 = -3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 2 * (qN : ℤ) := by
      calc 27 * c4 ^ 2 * c3 = 3 * (3 * c4) ^ 2 * c3 := by ring
        _ = 3 * (s4 * (g : ℤ) * (pN : ℤ)) ^ 2 * (-s4 * (g : ℤ) * (qN : ℤ)) := by rw [h3c4_eq, hc3_eq]
        _ = -3 * s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 2 * (qN : ℤ) := by ring
        _ = -3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) ^ 2 * (qN : ℤ) := by rw [hs4_sq]; ring
    have hcoeff2 : 27 * c4 ^ 2 * c2 = 3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) * (qN : ℤ) ^ 2 := by
      calc 27 * c4 ^ 2 * c2 = 3 * (3 * c4) * (3 * c4 * c2) := by ring
        _ = 3 * (3 * c4) * c3 ^ 2 := by rw [hcube1]
        _ = 3 * (s4 * (g : ℤ) * (pN : ℤ)) * (-s4 * (g : ℤ) * (qN : ℤ)) ^ 2 := by rw [h3c4_eq, hc3_eq]
        _ = 3 * s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) * (qN : ℤ) ^ 2 := by ring
        _ = 3 * s4 * (g : ℤ) ^ 3 * (pN : ℤ) * (qN : ℤ) ^ 2 := by rw [hs4_sq]; ring
    have hcoeff1 : 27 * c4 ^ 2 * c1 = -s4 * (g : ℤ) ^ 3 * (qN : ℤ) ^ 3 := by
      calc 27 * c4 ^ 2 * c1 = 3 * c4 * (9 * c4 * c1) := by ring
        _ = 3 * c4 * (c3 * c2) := by rw [hcube2]
        _ = c3 * (3 * c4 * c2) := by ring
        _ = c3 * c3 ^ 2 := by rw [hcube1]
        _ = (-s4 * (g : ℤ) * (qN : ℤ)) ^ 3 := by rw [hc3_eq]; ring
        _ = -s4 ^ 2 * s4 * (g : ℤ) ^ 3 * (qN : ℤ) ^ 3 := by ring
        _ = -s4 * (g : ℤ) ^ 3 * (qN : ℤ) ^ 3 := by rw [hs4_sq]; ring
    have hlin0_all : ∀ t ∈ T, (qN : ℤ) ^ 3 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) -
        3 * (pN : ℤ) * (qN : ℤ) ^ 2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
        3 * (pN : ℤ) ^ 2 * (qN : ℤ) * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) -
        (pN : ℤ) ^ 3 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0 := by
      intro t ht
      have h0 := heq t ht
      have hfac : (-s4 * (g : ℤ) ^ 3) * ((qN : ℤ) ^ 3 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) -
          3 * (pN : ℤ) * (qN : ℤ) ^ 2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
          3 * (pN : ℤ) ^ 2 * (qN : ℤ) * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) -
          (pN : ℤ) ^ 3 * ((t.1.2 : ℤ) * (t.2.1 : ℤ))) = 0 := by
        linear_combination 27 * c4 ^ 2 * h0 - ((t.1.1 : ℤ) * (t.2.2 : ℤ)) * hcoeff1
          - ((t.1.1 : ℤ) * (t.2.1 : ℤ)) * hcoeff2 - ((t.1.2 : ℤ) * (t.2.2 : ℤ)) * hcoeff3
          - ((t.1.2 : ℤ) * (t.2.1 : ℤ)) * hcoeff4
      have hne_fac : -s4 * (g : ℤ) ^ 3 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs4_ne) (pow_ne_zero 3 (by omega))
      exact (mul_eq_zero.mp hfac).resolve_left hne_fac
    -- Helper: for any t in T with qN * v - pN * u != 0, extract case3 equations
    have hcase3_eqs : ∀ t ∈ T, (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ≠ 0 →
        let dN := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
        1 ≤ dN ∧ (dN : ℤ) = (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) ∧
        t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) ∧
        t.1.2 * dN ^ 3 = h * qN ^ 2 * (2 * pN * t.2.1 - dN) ∧
        dN ≤ pN * t.2.1 ∧ U * pN < 6 * V * qN ∧ V * qN < 6 * U * pN ∧
        dN ∣ 2 * h * pN * qN := by
      intro t ht hd_ne
      have htd := hT_sub_d ht
      rcases mem_filter.mp htd with ⟨hm, hcop_uv, heq_quad⟩
      rcases mem_product.mp hm with ⟨hab, huv⟩
      have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp hab).1).1
      have hb_pos : 1 ≤ t.1.2 := (mem_Icc.mp (mem_product.mp hab).2).1
      have hu_lo : U ≤ t.2.1 := (mem_Ico.mp (mem_product.mp huv).1).1
      have hu_hi : t.2.1 < 2 * U := (mem_Ico.mp (mem_product.mp huv).1).2
      have hv_lo : V ≤ t.2.2 := (mem_Ico.mp (mem_product.mp huv).2).1
      have hv_hi : t.2.2 < 2 * V := (mem_Ico.mp (mem_product.mp huv).2).2
      have hquadZ : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 - (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 = (h : ℤ) := by
        have : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 = (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 + (h : ℤ) := by exact_mod_cast heq_quad
        linarith only [this]
      have hlin0 := hlin0_all t ht
      have heq_a : (t.1.1 : ℤ) * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 =
          (h : ℤ) * (pN : ℤ) ^ 2 * (3 * (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) := by
        linear_combination ((pN : ℤ) ^ 2 * (3 * (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ))) * hquadZ
          + (t.2.2 : ℤ) ^ 2 * hlin0
      have heq_b : (t.1.2 : ℤ) * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 =
          (h : ℤ) * (qN : ℤ) ^ 2 * (3 * (pN : ℤ) * (t.2.1 : ℤ) - (qN : ℤ) * (t.2.2 : ℤ)) := by
        linear_combination ((qN : ℤ) ^ 2 * (3 * (pN : ℤ) * (t.2.1 : ℤ) - (qN : ℤ) * (t.2.2 : ℤ))) * hquadZ
          + (t.2.1 : ℤ) ^ 2 * hlin0
      have h8hu : 8 * h ≤ t.2.1 ^ 2 := le_trans hU8h (Nat.pow_le_pow_left hu_lo 2)
      obtain ⟨_, hd_pos, hlow, hhigh, hd_le_pu⟩ :=
        case3_pos_and_bounds ha_pos hb_pos (by omega) (by omega) hh1 (by exact_mod_cast hpN1) h8hu hd_ne heq_a heq_b
      set dN : ℕ := ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)).toNat
      have hdN_eq : (dN : ℤ) = (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) := Int.toNat_of_nonneg (by omega)
      have hdN1 : 1 ≤ dN := by omega
      have heq_aN : t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) := by
        have hZ : (t.1.1 : ℤ) * (dN : ℤ) ^ 3 = (h : ℤ) * (pN : ℤ) ^ 2 * (2 * (qN : ℤ) * (t.2.2 : ℤ) + (dN : ℤ)) := by
          rw [hdN_eq]; linarith only [heq_a]
        exact_mod_cast hZ
      have hdN_le : dN ≤ pN * t.2.1 := by
        have : (dN : ℤ) ≤ (pN : ℤ) * (t.2.1 : ℤ) := by rw [hdN_eq]; exact hd_le_pu
        exact_mod_cast this
      have hle2 : dN ≤ 2 * pN * t.2.1 :=
        calc dN ≤ pN * t.2.1 := hdN_le
        _ ≤ 2 * (pN * t.2.1) := Nat.le_mul_of_pos_left _ (by norm_num)
        _ = 2 * pN * t.2.1 := by ring
      have heq_bN : t.1.2 * dN ^ 3 = h * qN ^ 2 * (2 * pN * t.2.1 - dN) := by
        have hZ : (t.1.2 : ℤ) * (dN : ℤ) ^ 3 =
            (h : ℤ) * (qN : ℤ) ^ 2 * ((2 * pN * t.2.1 - dN : ℕ) : ℤ) := by
          have hsub : ((2 * pN * t.2.1 - dN : ℕ) : ℤ) = 2 * (pN : ℤ) * (t.2.1 : ℤ) - (dN : ℤ) := by
            rw [Nat.cast_sub hle2]; push_cast; ring
          rw [hsub, hdN_eq]; linarith only [heq_b]
        exact_mod_cast hZ
      have hd_dvd := case3_dvd_2hpq ha_pos hb_pos hh1 hpN1 hqN1 hdN1 hcop_uv hcop_qpN hdN_eq heq_aN heq_bN hle2
      have hq_lo_N : U * pN < 6 * V * qN := by
        have h1 : (pN : ℤ) * (U : ℤ) ≤ (pN : ℤ) * (t.2.1 : ℤ) := by exact_mod_cast Nat.mul_le_mul_left pN hu_lo
        have h2 : (qN : ℤ) * (t.2.2 : ℤ) ≤ (qN : ℤ) * (2 * (V : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left qN (le_of_lt hv_hi)
        have h4 : (U : ℤ) * (pN : ℤ) < 6 * (V : ℤ) * (qN : ℤ) := by
          linarith only [h1, h2, hlow, show (U : ℤ) * (pN : ℤ) = (pN : ℤ) * (U : ℤ) by ring,
            show 3 * ((qN : ℤ) * (2 * (V : ℤ))) = 6 * (V : ℤ) * (qN : ℤ) by ring]
        exact_mod_cast h4
      have hq_hi_N : V * qN < 6 * U * pN := by
        have h1 : (qN : ℤ) * (V : ℤ) ≤ (qN : ℤ) * (t.2.2 : ℤ) := by exact_mod_cast Nat.mul_le_mul_left qN hv_lo
        have h2 : (pN : ℤ) * (t.2.1 : ℤ) ≤ (pN : ℤ) * (2 * (U : ℤ)) := by exact_mod_cast Nat.mul_le_mul_left pN (le_of_lt hu_hi)
        have h4 : (V : ℤ) * (qN : ℤ) < 6 * (U : ℤ) * (pN : ℤ) := by
          linarith only [h1, h2, hhigh, show (V : ℤ) * (qN : ℤ) = (qN : ℤ) * (V : ℤ) by ring,
            show 3 * ((pN : ℤ) * (2 * (U : ℤ))) = 6 * (U : ℤ) * (pN : ℤ) by ring]
        exact_mod_cast h4
      exact ⟨hdN1, hdN_eq, heq_aN, heq_bN, hdN_le, hq_lo_N, hq_hi_N, hd_dvd⟩
    by_cases hpQ : pN ≤ Q
    · -- Subcase 3a: pN <= Q -> contradicts ¬ isCase3 unless qN*v - pN*u = 0
      have hd0_all : ∀ t ∈ T, (qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ) = 0 := by
        intro t ht
        by_contra hd_ne
        rcases hcase3_eqs t ht hd_ne with ⟨hdN1, hdN_eq, heq_aN, heq_bN, hdN_le, hq_lo_N, hq_hi_N, hd_dvd⟩
        apply (hT_other t ht).2
        have hq_le_box : qN ≤ 6 * U * Q / V + 1 := by
          have hmul : 6 * U * pN ≤ 6 * U * Q := Nat.mul_le_mul_left (6 * U) hpQ
          have hltQ : V * qN < 6 * U * Q := lt_of_lt_of_le hq_hi_N hmul
          have hdiv_le : qN ≤ (6 * U * Q) / V :=
            (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hltQ, show qN * V = V * qN by ring])
          omega
        have hpq_mem : (pN, qN) ∈ PQset U V Q := by
          dsimp [PQset]
          exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hpN1, hpQ⟩, mem_Icc.mpr ⟨hqN1, hq_le_box⟩⟩,
            hcop_qpN, hq_lo_N, hq_hi_N⟩
        have h2ne : 2 * h * pN * qN ≠ 0 := Nat.ne_of_gt (by positivity)
        exact ⟨(pN, qN), hpq_mem, _, Nat.mem_divisors.mpr ⟨hd_dvd, h2ne⟩, hdN_eq, heq_aN, heq_bN, hdN_le⟩
      have hT_le1 : T.card ≤ 1 := by
        apply card_linear_uv_le_one (p := -(pN : ℤ)) (q := (qN : ℤ)) hUV2 T hT_sub_d
        · left; omega
        · intro t ht; linarith only [hd0_all t ht]
      have h1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT_le1
      have hnn : (0 : ℝ) ≤ ((h * (c2 * c3 - c1 * c4).natAbs).divisors.card : ℝ) := Nat.cast_nonneg _
      linarith
    · have hQ_lt_p : Q < pN := Nat.lt_of_not_ge hpQ
      have hK2_ne : -s4 * (g : ℤ) ^ 3 ≠ 0 := mul_ne_zero (neg_ne_zero.mpr hs4_ne) (pow_ne_zero 3 (by omega))
      have hRval_cube : ∀ t : (ℕ × ℕ) × (ℕ × ℕ),
          (27 * c4 ^ 2) * (c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
            c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3) =
          (-s4 * (g : ℤ) ^ 3) * ((qN : ℤ) * (t.2.2 : ℤ) - (pN : ℤ) * (t.2.1 : ℤ)) ^ 3 := by
        intro t
        linear_combination (t.2.1 : ℤ) ^ 3 * hcoeff4 + ((t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ)) * hcoeff3
          + ((t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2) * hcoeff2 + (t.2.2 : ℤ) ^ 3 * hcoeff1
      exact case3_cube_large_p_bound hX1 hU1 hV1 hh1 hpN1 hqN1 hcop_qpN hQ_lt_p hUV2
        hM_spec hQ_sq_gt T hT_sub_d hdelta_ne hK2_ne heq hRval_cube hcase3_eqs

private lemma patch_other_bound {X U V h M Q idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hh6000 : h ^ 6000 ≤ X) (hUV2 : X ≤ (U * V) ^ 2) (hUV_lt_X : U * V ≤ X) (hU8h : 8 * h ≤ U ^ 2)
    (hU_lo : X ^ 28 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 40)
    (hV_lo : X ^ 28 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 40)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (S_other : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_other : ∀ t ∈ S_other, t ∈ diagSet X U V h ∧ ¬ isCase3 U V h Q t) :
    ∃ N_idx : ℕ, 1 ≤ N_idx ∧ N_idx ≤ 4608 * h * X ^ 6 ∧
      ((S_other ∩ patchSet X U V h M idx).card : ℝ) ≤
        max (1 + (h : ℝ) ^ 3)
          (300 * (1 + 2 * (N_idx.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) := by
  classical
  have h1hX6 : 1 ≤ 4608 * h * X ^ 6 := by
    have : 0 < 4608 * h * X ^ 6 := by positivity
    omega
  set T := S_other ∩ patchSet X U V h M idx
  have hT_sub_p : T ⊆ patchSet X U V h M idx := inter_subset_right
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (hS_other t (mem_inter.mp ht).1).1
  by_cases hT1 : T.card ≤ 1
  · refine ⟨1, le_rfl, h1hX6, le_trans ?_ (le_max_left _ _)⟩
    have h1 : (T.card : ℝ) ≤ 1 := by exact_mod_cast hT1
    have h2 : (0 : ℝ) ≤ (h : ℝ) ^ 3 := by positivity
    linarith
  · obtain ⟨s1, hs1, s2, hs2, hne12⟩ := Finset.one_lt_card.mp (by omega : 1 < T.card)
    have hnot1 : (vecOf s1).1 * (vecOf s2).2.1 ≠ (vecOf s1).2.1 * (vecOf s2).1 := by
      intro heq
      have ha1 : 1 ≤ s1.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hT_sub_d hs1)).1).1).1).1
      have ha2 : 1 ≤ s2.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hT_sub_d hs2)).1).1).1).1
      have hcrossZ : (s1.2.2 : ℤ) * (s2.2.1 : ℤ) = (s1.2.1 : ℤ) * (s2.2.2 : ℤ) := by
        dsimp [vecOf] at heq
        have ha12 : (s1.1.1 : ℤ) * (s2.1.1 : ℤ) ≠ 0 := by positivity
        have : ((s1.1.1 : ℤ) * (s2.1.1 : ℤ)) * ((s1.2.2 : ℤ) * (s2.2.1 : ℤ) - (s1.2.1 : ℤ) * (s2.2.2 : ℤ)) = 0 := by
          linear_combination heq
        linarith only [(mul_eq_zero.mp this).resolve_left ha12]
      have hcrossN : s1.2.1 * s2.2.2 = s2.2.1 * s1.2.2 := by
        have : (s1.2.1 : ℤ) * (s2.2.2 : ℤ) = (s2.2.1 : ℤ) * (s1.2.2 : ℤ) := by linarith only [hcrossZ]
        exact_mod_cast this
      have hcop1 : Nat.Coprime s1.2.1 s1.2.2 := (mem_filter.mp (hT_sub_d hs1)).2.1
      have hcop2 : Nat.Coprime s2.2.1 s2.2.2 := (mem_filter.mp (hT_sub_d hs2)).2.1
      have hu : s1.2.1 = s2.2.1 := Nat.dvd_antisymm
        (hcop1.dvd_of_dvd_mul_right ⟨s2.2.2, by linarith only [hcrossN]⟩)
        (hcop2.dvd_of_dvd_mul_right ⟨s1.2.2, by linarith only [hcrossN]⟩)
      have hu_pos : 0 < s1.2.1 := by
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hT_sub_d hs1)).1).2).1).1; omega
      have hv : s1.2.2 = s2.2.2 := by rw [← hu] at hcrossN; exact Nat.eq_of_mul_eq_mul_left hu_pos hcrossN.symm
      exact hne12 (diagSet_unique_ab hUV2 (hT_sub_d hs1) (hT_sub_d hs2) hu hv)
    have hvb := vecOf_bound (h := h) hX1 hU1 hV1 hU_lo hU_hi hV_lo hV_hi
    obtain ⟨c1, c2, c3, c4, hcne, hc1, hc2, hc3, hc4, hcortho⟩ :=
      exists_ortho_vec_of_det4_zero T vecOf (B := 2 * (X : ℤ)) (by omega)
        (fun s hs => hvb s (hT_sub_d hs))
        (fun a ha b hb c hc d hd => det4_zero_on_patch hX1 hU1 hV1 hh1 hMpos hh6000 hUV2 hUV_lt_X hM_spec
          (hT_sub_p ha) (hT_sub_p hb) (hT_sub_p hc) (hT_sub_p hd))
        ⟨s1, hs1, s2, hs2, hnot1⟩
    by_cases hdelta0 : c2 * c3 = c1 * c4
    · have hle := case1_bound hh1 hUV2 T hT_sub_d hcne hdelta0 hcortho
      have hleR : (T.card : ℝ) ≤ 1 + (h : ℝ) ^ 3 := by exact_mod_cast hle
      exact ⟨1, le_rfl, h1hX6, le_trans hleR (le_max_left _ _)⟩
    · have hdelta_ne : c2 * c3 - c1 * c4 ≠ 0 := sub_ne_zero.mpr hdelta0
      set N_idx := h * (c2 * c3 - c1 * c4).natAbs
      have hN_pos : 1 ≤ N_idx := Nat.mul_pos hh1 (Int.natAbs_pos.mpr hdelta_ne)
      have hN_hi : N_idx ≤ 4608 * h * X ^ 6 := by
        have hDc_le : |c2 * c3 - c1 * c4| ≤ 4608 * (X : ℤ) ^ 6 := by
          have h48 : (6 : ℤ) * (2 * (X : ℤ)) ^ 3 = 48 * (X : ℤ) ^ 3 := by ring
          have h1 : |c2 * c3| ≤ (48 * (X : ℤ) ^ 3) ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul (by linarith only [hc2, h48]) (by linarith only [hc3, h48]) (abs_nonneg _) (by positivity)
          have h2 : |c1 * c4| ≤ (48 * (X : ℤ) ^ 3) ^ 2 := by
            rw [abs_mul, sq]
            exact mul_le_mul (by linarith only [hc1, h48]) (by linarith only [hc4, h48]) (abs_nonneg _) (by positivity)
          have h3 := abs_sub (c2 * c3) (c1 * c4)
          linarith only [h1, h2, h3, show (48 * (X : ℤ) ^ 3) ^ 2 + (48 * (X : ℤ) ^ 3) ^ 2 = 4608 * (X : ℤ) ^ 6 by ring]
        have hnat : (c2 * c3 - c1 * c4).natAbs ≤ 4608 * X ^ 6 := by
          have : ((c2 * c3 - c1 * c4).natAbs : ℤ) ≤ 4608 * (X : ℤ) ^ 6 := by rw [← Int.abs_eq_natAbs]; exact hDc_le
          exact_mod_cast this
        dsimp [N_idx]
        have hmul := Nat.mul_le_mul_left h hnat
        linarith only [hmul, show h * (4608 * X ^ 6) = 4608 * h * X ^ 6 by ring]
      by_cases hnoncube : 3 * c4 * c2 ≠ c3 ^ 2 ∨ 9 * c4 * c1 ≠ c3 * c2 ∨ 3 * c3 * c1 ≠ c2 ^ 2
      · have hle := case2_jarnik_bound hU1 hV1 hh1 hMpos hUV2 T hT_sub_p hdelta_ne hnoncube hcortho
        exact ⟨N_idx, hN_pos, hN_hi, le_trans hle (le_max_right _ _)⟩
      · push Not at hnoncube
        have hle := case3_cube_patch_bound hX1 hU1 hV1 hh1 hUV2 hU8h hM_spec hQ_sq_gt T
          (fun t ht => hS_other t (mem_inter.mp ht).1) hdelta_ne hnoncube.1 hnoncube.2.1 hnoncube.2.2 hcortho
        have h1 : 300 * (1 + 2 * (N_idx.divisors.card : ℝ)) ≤
            300 * (1 + 2 * (N_idx.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) :=
          le_mul_of_one_le_right (by positivity) (by linarith [show (0 : ℝ) ≤ ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity])
        exact ⟨N_idx, hN_pos, hN_hi, le_trans (hle.trans h1) (le_max_right _ _)⟩

private lemma S_other_bound {Cdiv X U V h M : ℕ}
    (hCdiv1 : 1 ≤ Cdiv) (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hh6000 : h ^ 6000 ≤ X)
    (hUV_lo : X ^ 301 ≤ (U * V) ^ 500)
    (hM_hi : M ^ 3 * (U * V) ^ 2 ≤ 64000 * h * X ^ 3)
    (S_other : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_sub : S_other ⊆ diagSet X U V h)
    (hpatch_other : ∀ idx ∈ range M,
      ∃ N_idx : ℕ, 1 ≤ N_idx ∧ N_idx ≤ 4608 * h * X ^ 6 ∧
        ((S_other ∩ patchSet X U V h M idx).card : ℝ) ≤
          max (1 + (h : ℝ) ^ 3)
            (300 * (1 + 2 * (N_idx.divisors.card : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)))) :
    (S_other.card : ℝ) ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 := by
  classical
  have hX1 : 1 ≤ X := le_trans one_le_X0 hXbig
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hcover := patch_cover (X := X) (U := U) (V := V) (h := h) hU1 hV1 hMpos
  have hcov_other : S_other ⊆ (range M).biUnion fun idx => S_other ∩ patchSet X U V h M idx := by
    intro t ht
    rcases mem_biUnion.mp (hcover (hS_sub ht)) with ⟨idx, hidx, htp⟩
    exact mem_biUnion.mpr ⟨idx, hidx, mem_inter.mpr ⟨ht, htp⟩⟩
  have hsum_other : (S_other.card : ℝ) ≤
      ∑ idx ∈ range M, ((S_other ∩ patchSet X U V h M idx).card : ℝ) := by
    exact_mod_cast (card_le_card hcov_other).trans card_biUnion_le
  have hM_ne : (range M).Nonempty := ⟨0, mem_range.mpr hMpos⟩
  obtain ⟨idx0, hidx0, hmax_idx⟩ :=
    (range M).exists_max_image (fun idx => ((S_other ∩ patchSet X U V h M idx).card : ℝ)) hM_ne
  have hS_le_M : (S_other.card : ℝ) ≤ (M : ℝ) * ((S_other ∩ patchSet X U V h M idx0).card : ℝ) := by
    calc
      (S_other.card : ℝ) ≤ ∑ idx ∈ range M, ((S_other ∩ patchSet X U V h M idx).card : ℝ) := hsum_other
      _ ≤ ∑ _idx ∈ range M, ((S_other ∩ patchSet X U V h M idx0).card : ℝ) := sum_le_sum fun i hi => hmax_idx i hi
      _ = (M : ℝ) * ((S_other ∩ patchSet X U V h M idx0).card : ℝ) := by rw [sum_const, card_range, nsmul_eq_mul]
  obtain ⟨N0, hN0_pos, hN0_hi, hcard0⟩ := hpatch_other idx0 hidx0
  set τ0 := N0.divisors.card
  have hτ0_ge1 : 1 ≤ τ0 := Finset.card_pos.mpr ⟨1, Nat.one_mem_divisors.mpr (by omega)⟩
  have hτ0_6000 : (τ0 : ℝ) ^ 6000 ≤ (Cdiv : ℝ) * 4608 * (h : ℝ) * (X : ℝ) ^ 6 := by
    have h1 : τ0 ^ 6000 ≤ Cdiv * N0 := hdiv N0 hN0_pos
    have h2 : Cdiv * N0 ≤ Cdiv * (4608 * h * X ^ 6) := Nat.mul_le_mul_left Cdiv hN0_hi
    have h3 : (τ0 : ℝ) ^ 6000 ≤ ((Cdiv * (4608 * h * X ^ 6) : ℕ) : ℝ) := by exact_mod_cast le_trans h1 h2
    push_cast at h3; linarith only [h3]
  have hM_hiR : (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 ≤ 64000 * (h : ℝ) * (X : ℝ) ^ 3 := by exact_mod_cast hM_hi
  have hUV_loR : (X : ℝ) ^ 301 ≤ ((U : ℝ) * (V : ℝ)) ^ 500 := by exact_mod_cast hUV_lo
  have hh6000R : (h : ℝ) ^ 6000 ≤ (X : ℝ) := by exact_mod_cast hh6000
  have hM1500 : (M : ℝ) ^ 1500 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898 := by
    have h500 := pow_le_pow_left₀ (by positivity) hM_hiR 500
    have hUV1000 : (X : ℝ) ^ 602 ≤ (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
      calc
        (X : ℝ) ^ 602 = ((X : ℝ) ^ 301) ^ 2 := by rw [← pow_mul]
        _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 2 := pow_le_pow_left₀ (by positivity) hUV_loR 2
        _ = (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h1 : (M : ℝ) ^ 1500 * (X : ℝ) ^ 602 ≤ (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 :=
      mul_le_mul_of_nonneg_left hUV1000 (by positivity)
    have h2 : (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 =
        ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
      rw [mul_pow ((M : ℝ) ^ 3), ← pow_mul (M : ℝ) 3 500]
    have h3 : (64000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 500 =
        (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898 * (X : ℝ) ^ 602 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    have hcomb : (M : ℝ) ^ 1500 * (X : ℝ) ^ 602 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898 * (X : ℝ) ^ 602 := by
      linarith only [h1, h2, h500, h3]
    exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (X : ℝ) ^ 602)
  have hM18000 : (M : ℝ) ^ 18000 ≤ (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776 := by
    calc
      (M : ℝ) ^ 18000 = ((M : ℝ) ^ 1500) ^ 12 := by rw [← pow_mul]
      _ ≤ ((64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898) ^ 12 := pow_le_pow_left₀ (by positivity) hM1500 12
      _ = (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776 := by
          rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
  have hCdiv3 : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hCdiv1)
  rcases le_max_iff.mp hcard0 with hcase1 | hcase2
  · have hS1 : (S_other.card : ℝ) ≤ 2 * (M : ℝ) * (h : ℝ) ^ 3 := by
      have hh1R : (1 : ℝ) ≤ (h : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hh1)
      have h1 : ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤ 2 * (h : ℝ) ^ 3 := by linarith
      have h2 := mul_le_mul_of_nonneg_left h1 hMR.le
      linarith only [hS_le_M, h2]
    have hconst1 : (2 : ℝ) ^ 18000 * (64000 : ℝ) ^ 6000 ≤ (X : ℝ) := by
      have h64 : (64000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have h2X : (2 : ℝ) ^ 114000 ≤ (X : ℝ) := by
        have hnat : 2 ^ 114000 ≤ X := le_trans (two_pow_le_X0 114000 (by norm_num)) hXbig
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR; exact hR
      have hp := pow_le_pow_left₀ (by norm_num) h64 6000
      have hm := mul_le_mul_of_nonneg_left hp (show (0 : ℝ) ≤ (2 : ℝ) ^ 18000 by positivity)
      have heq : (2 : ℝ) ^ 18000 * ((2 : ℝ) ^ 16) ^ 6000 = (2 : ℝ) ^ 114000 := by
        rw [← pow_mul, ← pow_add, show 18000 + 16 * 6000 = 114000 by norm_num]
      exact (hm.trans_eq heq).trans h2X
    have hh60000 : (h : ℝ) ^ 60000 ≤ (X : ℝ) ^ 10 := by
      calc
        (h : ℝ) ^ 60000 = ((h : ℝ) ^ 6000) ^ 10 := by rw [← pow_mul]
        _ ≤ (X : ℝ) ^ 10 := pow_le_pow_left₀ (by positivity) hh6000R 10
    calc
      (S_other.card : ℝ) ^ 18000 ≤ (2 * (M : ℝ) * (h : ℝ) ^ 3) ^ 18000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS1 18000
      _ = (2 : ℝ) ^ 18000 * (M : ℝ) ^ 18000 * (h : ℝ) ^ 54000 := by rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ (2 : ℝ) ^ 18000 * ((64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776) * (h : ℝ) ^ 54000 :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hM18000 (by positivity)) (by positivity)
      _ = ((2 : ℝ) ^ 18000 * (64000 : ℝ) ^ 6000) * (h : ℝ) ^ 60000 * (X : ℝ) ^ 10776 := by
          have hh60 : (h : ℝ) ^ 6000 * (h : ℝ) ^ 54000 = (h : ℝ) ^ 60000 := by rw [← pow_add]
          calc
            (2 : ℝ) ^ 18000 * ((64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776) * (h : ℝ) ^ 54000
              = ((2 : ℝ) ^ 18000 * (64000 : ℝ) ^ 6000) * ((h : ℝ) ^ 6000 * (h : ℝ) ^ 54000) * (X : ℝ) ^ 10776 := by ac_rfl
            _ = _ := by rw [hh60]
      _ ≤ (X : ℝ) * (X : ℝ) ^ 10 * (X : ℝ) ^ 10776 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hconst1 hh60000 (by positivity) (by positivity)) (by positivity)
      _ = (X : ℝ) ^ 10787 := by rw [← pow_succ', ← pow_add]
      _ ≤ (X : ℝ) ^ 10836 := pow_le_pow_right₀ hXR (by norm_num)
      _ ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 := le_mul_of_one_le_left (by positivity) hCdiv3
  · have hτ0_1 : (1 : ℝ) ≤ (τ0 : ℝ) := by exact_mod_cast hτ0_ge1
    set B := (M : ℝ) * ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)
    have hB_nn : 0 ≤ B := by positivity
    have hS2 : (S_other.card : ℝ) ≤ 1800 * (τ0 : ℝ) * max (M : ℝ) B := by
      have h1 : 1 + 2 * (τ0 : ℝ) ≤ 3 * (τ0 : ℝ) := by linarith
      have h2 : (M : ℝ) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) ≤ 2 * max (M : ℝ) B := by
        have hrew : (M : ℝ) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) = (M : ℝ) + B := by dsimp [B]; ring
        rw [hrew]
        linarith [le_max_left (M : ℝ) B, le_max_right (M : ℝ) B]
      have h3 : ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤
          900 * (τ0 : ℝ) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) := by
        have hm := mul_le_mul_of_nonneg_left h1 (by norm_num : (0 : ℝ) ≤ 300)
        have hm2 := mul_le_mul_of_nonneg_right hm (show (0 : ℝ) ≤ 1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3) by positivity)
        linarith only [hcase2, hm2, show 300 * (3 * (τ0 : ℝ)) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) =
          900 * (τ0 : ℝ) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3)) by ring]
      calc
        (S_other.card : ℝ) ≤ (M : ℝ) * (900 * (τ0 : ℝ) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) :=
          hS_le_M.trans (mul_le_mul_of_nonneg_left h3 hMR.le)
        _ = 900 * (τ0 : ℝ) * ((M : ℝ) * (1 + ((U : ℝ) * (V : ℝ) / (M : ℝ)) ^ ((1 : ℝ) / 3))) := by ring
        _ ≤ 900 * (τ0 : ℝ) * (2 * max (M : ℝ) B) := mul_le_mul_of_nonneg_left h2 (by positivity)
        _ = 1800 * (τ0 : ℝ) * max (M : ℝ) B := by ring
    have hτ18000 : (τ0 : ℝ) ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * (4608 : ℝ) ^ 3 * (h : ℝ) ^ 3 * (X : ℝ) ^ 18 := by
      calc
        (τ0 : ℝ) ^ 18000 = ((τ0 : ℝ) ^ 6000) ^ 3 := by rw [← pow_mul]
        _ ≤ ((Cdiv : ℝ) * 4608 * (h : ℝ) * (X : ℝ) ^ 6) ^ 3 := pow_le_pow_left₀ (by positivity) hτ0_6000 3
        _ = (Cdiv : ℝ) ^ 3 * (4608 : ℝ) ^ 3 * (h : ℝ) ^ 3 * (X : ℝ) ^ 18 := by ring
    have hconst2 : (1800 : ℝ) ^ 18000 * (4608 : ℝ) ^ 3 * (64000 : ℝ) ^ 6000 ≤ (X : ℝ) := by
      have h1 : (1800 : ℝ) ≤ (2 : ℝ) ^ 11 := by norm_num
      have h2 : (4608 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
      have h3 : (64000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have h2X : (2 : ℝ) ^ 294039 ≤ (X : ℝ) := by
        have hnat : 2 ^ 294039 ≤ X := le_trans (two_pow_le_X0 294039 (by norm_num)) hXbig
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR; exact hR
      have hp1 := pow_le_pow_left₀ (by norm_num) h1 18000
      have hp2 := pow_le_pow_left₀ (by norm_num) h2 3
      have hp3 := pow_le_pow_left₀ (by norm_num) h3 6000
      have hm1 := mul_le_mul hp1 hp2 (pow_nonneg (by norm_num) 3) (pow_nonneg (by norm_num) 18000)
      have hm2 := mul_le_mul hm1 hp3 (pow_nonneg (by norm_num) 6000)
        (mul_nonneg (pow_nonneg (by norm_num) 18000) (pow_nonneg (by norm_num) 3))
      have heq : ((2 : ℝ) ^ 11) ^ 18000 * ((2 : ℝ) ^ 13) ^ 3 * ((2 : ℝ) ^ 16) ^ 6000 = (2 : ℝ) ^ 294039 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add,
          show 11 * 18000 + 13 * 3 + 16 * 6000 = 294039 by norm_num]
      exact (hm2.trans_eq heq).trans h2X
    have hB18000 : B ^ 18000 ≤ (64000 : ℝ) ^ 4000 * (h : ℝ) ^ 4000 * (X : ℝ) ^ 10796 := by
      have hBeq : B ^ 18000 = (M : ℝ) ^ 12000 * ((U : ℝ) * (V : ℝ)) ^ 6000 := by
        dsimp [B]
        rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
        have hexp : (1 : ℝ) / 3 * ((18000 : ℕ) : ℝ) = ((6000 : ℕ) : ℝ) := by push_cast; norm_num
        rw [hexp, Real.rpow_natCast, div_pow]
        have hM12 : (M : ℝ) ^ 18000 = (M : ℝ) ^ 12000 * (M : ℝ) ^ 6000 := by rw [← pow_add]
        rw [hM12]
        field_simp [hMR.ne']
      rw [hBeq]
      have h4000 := pow_le_pow_left₀ (by positivity) hM_hiR 4000
      have hUV2000 : (X : ℝ) ^ 1204 ≤ ((U : ℝ) * (V : ℝ)) ^ 2000 := by
        calc
          (X : ℝ) ^ 1204 = ((X : ℝ) ^ 301) ^ 4 := by rw [← pow_mul]
          _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 4 := pow_le_pow_left₀ (by positivity) hUV_loR 4
          _ = ((U : ℝ) * (V : ℝ)) ^ 2000 := by rw [← pow_mul]
      have h1 : (M : ℝ) ^ 12000 * ((U : ℝ) * (V : ℝ)) ^ 6000 * (X : ℝ) ^ 1204 ≤
          (M : ℝ) ^ 12000 * ((U : ℝ) * (V : ℝ)) ^ 6000 * ((U : ℝ) * (V : ℝ)) ^ 2000 :=
        mul_le_mul_of_nonneg_left hUV2000 (by positivity)
      have h2 : (M : ℝ) ^ 12000 * ((U : ℝ) * (V : ℝ)) ^ 6000 * ((U : ℝ) * (V : ℝ)) ^ 2000 =
          ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 4000 := by
        rw [mul_pow ((M : ℝ) ^ 3), ← pow_mul (M : ℝ) 3 4000, ← pow_mul ((U : ℝ) * (V : ℝ)) 2 4000,
          mul_assoc, ← pow_add]
      have h3 : (64000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 4000 =
          (64000 : ℝ) ^ 4000 * (h : ℝ) ^ 4000 * (X : ℝ) ^ 10796 * (X : ℝ) ^ 1204 := by
        rw [mul_pow, mul_pow, ← pow_mul, show 3 * 4000 = 10796 + 1204 by norm_num, pow_add]
        ring
      have hcomb : (M : ℝ) ^ 12000 * ((U : ℝ) * (V : ℝ)) ^ 6000 * (X : ℝ) ^ 1204 ≤
          (64000 : ℝ) ^ 4000 * (h : ℝ) ^ 4000 * (X : ℝ) ^ 10796 * (X : ℝ) ^ 1204 := by
        linarith only [h1, h2, h4000, h3]
      exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (X : ℝ) ^ 1204)
    have hmax18000 : (max (M : ℝ) B) ^ 18000 ≤ (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10796 := by
      rcases max_choice (M : ℝ) B with hm | hm
      · rw [hm]
        exact hM18000.trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hXR (by norm_num)) (by positivity))
      · rw [hm]
        have h64 : (64000 : ℝ) ^ 4000 ≤ (64000 : ℝ) ^ 6000 := pow_le_pow_right₀ (by norm_num) (by norm_num)
        have hh46 : (h : ℝ) ^ 4000 ≤ (h : ℝ) ^ 6000 := pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num)
        exact hB18000.trans (mul_le_mul_of_nonneg_right (mul_le_mul h64 hh46 (by positivity) (by positivity)) (by positivity))
    have hh6003 : (h : ℝ) ^ 6003 ≤ (X : ℝ) ^ 2 := by
      calc
        (h : ℝ) ^ 6003 ≤ (h : ℝ) ^ 12000 := pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num)
        _ = ((h : ℝ) ^ 6000) ^ 2 := by rw [← pow_mul]
        _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hh6000R 2
    calc
      (S_other.card : ℝ) ^ 18000
        ≤ (1800 * (τ0 : ℝ) * max (M : ℝ) B) ^ 18000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hS2 18000
      _ = (1800 : ℝ) ^ 18000 * (τ0 : ℝ) ^ 18000 * (max (M : ℝ) B) ^ 18000 := by rw [mul_pow, mul_pow]
      _ ≤ (1800 : ℝ) ^ 18000 * ((Cdiv : ℝ) ^ 3 * (4608 : ℝ) ^ 3 * (h : ℝ) ^ 3 * (X : ℝ) ^ 18) *
          ((64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10796) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ18000 (by positivity)) hmax18000 (by positivity) (by positivity)
      _ = ((1800 : ℝ) ^ 18000 * (4608 : ℝ) ^ 3 * (64000 : ℝ) ^ 6000) * (h : ℝ) ^ 6003 *
          (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10814 := by
          have hh_add : (h : ℝ) ^ 3 * (h : ℝ) ^ 6000 = (h : ℝ) ^ 6003 := by rw [← pow_add]
          have hX_add : (X : ℝ) ^ 18 * (X : ℝ) ^ 10796 = (X : ℝ) ^ 10814 := by rw [← pow_add]
          calc
            (1800 : ℝ) ^ 18000 * ((Cdiv : ℝ) ^ 3 * (4608 : ℝ) ^ 3 * (h : ℝ) ^ 3 * (X : ℝ) ^ 18) *
                ((64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10796)
              = ((1800 : ℝ) ^ 18000 * (4608 : ℝ) ^ 3 * (64000 : ℝ) ^ 6000) *
                ((h : ℝ) ^ 3 * (h : ℝ) ^ 6000) * (Cdiv : ℝ) ^ 3 * ((X : ℝ) ^ 18 * (X : ℝ) ^ 10796) := by ac_rfl
            _ = _ := by rw [hh_add, hX_add]
      _ ≤ (X : ℝ) * (X : ℝ) ^ 2 * (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10814 := by
          have h1 := mul_le_mul hconst2 hh6003 (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (show (0 : ℝ) ≤ (Cdiv : ℝ) ^ 3 by positivity)
          exact mul_le_mul_of_nonneg_right h2 (by positivity)
      _ = (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10817 := by
          have hX_add : (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 10814 = (X : ℝ) ^ 10817 := by
            rw [← pow_succ', ← pow_add]
          calc
            (X : ℝ) * (X : ℝ) ^ 2 * (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10814
              = (Cdiv : ℝ) ^ 3 * ((X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 10814) := by ac_rfl
            _ = _ := by rw [hX_add]
      _ ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hXR (by norm_num)) (by positivity)

private lemma S_case3_bound {Cdiv X U V h M Q : ℕ}
    (hCdiv1 : 1 ≤ Cdiv) (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hQ10 : 10 ≤ Q) (hQ_le_X : Q ≤ X) (hQ_sq_le : Q ^ 2 * (3 * U) ≤ 2 * M * V)
    (hlog6000 : (Nat.log 2 X + 1) ^ 6000 ≤ X) (hh6000 : h ^ 6000 ≤ X)
    (hUV2 : X ≤ (U * V) ^ 2) (hUV_lo : X ^ 301 ≤ (U * V) ^ 500)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    (hM_hi : M ^ 3 * (U * V) ^ 2 ≤ 64000 * h * X ^ 3)
    (S_case3 : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_case3 : ∀ t ∈ S_case3, t ∈ diagSet X U V h ∧ isCase3 U V h Q t) :
    (S_case3.card : ℝ) ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 := by
  classical
  have hX1 : 1 ≤ X := le_trans one_le_X0 hXbig
  have hXR : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  let fiber (pq : ℕ × ℕ) (d : ℕ) : Finset ((ℕ × ℕ) × (ℕ × ℕ)) :=
    (diagSet X U V h).filter fun t =>
      (d : ℤ) = (pq.2 : ℤ) * (t.2.2 : ℤ) - (pq.1 : ℤ) * (t.2.1 : ℤ) ∧
      t.1.1 * d ^ 3 = h * pq.1 ^ 2 * (2 * pq.2 * t.2.2 + d) ∧
      t.1.2 * d ^ 3 = h * pq.2 ^ 2 * (2 * pq.1 * t.2.1 - d) ∧
      d ≤ pq.1 * t.2.1
  have hcov3 : S_case3 ⊆ (PQset U V Q).biUnion fun pq => (2 * h * pq.1 * pq.2).divisors.biUnion (fiber pq) := by
    intro t ht
    rcases hS_case3 t ht with ⟨htd, pq, hpq, d, hd, hcond⟩
    exact mem_biUnion.mpr ⟨pq, hpq, mem_biUnion.mpr ⟨d, hd, mem_filter.mpr ⟨htd, hcond⟩⟩⟩
  have hsum3 : (S_case3.card : ℝ) ≤
      ∑ pq ∈ PQset U V Q, ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ) := by
    have hnat : S_case3.card ≤ ∑ pq ∈ PQset U V Q, ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, (fiber pq d).card := by
      calc
        S_case3.card ≤ ((PQset U V Q).biUnion fun pq => (2 * h * pq.1 * pq.2).divisors.biUnion (fiber pq)).card :=
          card_le_card hcov3
        _ ≤ ∑ pq ∈ PQset U V Q, ((2 * h * pq.1 * pq.2).divisors.biUnion (fiber pq)).card := card_biUnion_le
        _ ≤ ∑ pq ∈ PQset U V Q, ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, (fiber pq d).card :=
          sum_le_sum fun _ _ => card_biUnion_le
    exact_mod_cast hnat
  have hPQ_term : ∀ pq ∈ PQset U V Q,
      ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ) ≤
        ((2 * h * pq.1 * pq.2).divisors.card : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by
    intro pq hpq
    dsimp [PQset] at hpq
    rcases mem_filter.mp hpq with ⟨hmem, hcop_pq, hq_lo, _⟩
    rcases mem_product.mp hmem with ⟨hp_icc, hq_icc⟩
    have hp1 : 1 ≤ pq.1 := (mem_Icc.mp hp_icc).1
    have hq1 : 1 ≤ pq.2 := (mem_Icc.mp hq_icc).1
    calc
      ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ)
        ≤ ∑ _d ∈ (2 * h * pq.1 * pq.2).divisors, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by
          apply sum_le_sum
          intro d hd
          have hd1 : 1 ≤ d := Nat.pos_of_mem_divisors hd
          exact case3_fixed_pqd_card hX1 hU1 hV1 hh1 hp1 hq1 hd1 hcop_pq hUV2 hq_lo
            (fiber pq d) (filter_subset _ _) (fun t ht => (mem_filter.mp ht).2)
      _ = ((2 * h * pq.1 * pq.2).divisors.card : ℝ) *
            (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by
          rw [sum_const, nsmul_eq_mul]
  by_cases hPQ_empty : PQset U V Q = ∅
  · rw [hPQ_empty, sum_empty] at hsum3
    have hS0 : (S_case3.card : ℝ) = 0 := le_antisymm hsum3 (Nat.cast_nonneg _)
    rw [hS0, zero_pow (by norm_num)]
    positivity
  · obtain ⟨pq0, hpq0, hmax_pq⟩ :=
      (PQset U V Q).exists_max_image (fun pq => ((2 * h * pq.1 * pq.2).divisors.card : ℝ))
        (Finset.nonempty_iff_ne_empty.mpr hPQ_empty)
    set τ3 := (2 * h * pq0.1 * pq0.2).divisors.card
    have hpq0_mem := mem_product.mp (mem_filter.mp hpq0).1
    have hp0_lo : 1 ≤ pq0.1 := (mem_Icc.mp hpq0_mem.1).1
    have hp0_hi : pq0.1 ≤ Q := (mem_Icc.mp hpq0_mem.1).2
    have hq0_lo : 1 ≤ pq0.2 := (mem_Icc.mp hpq0_mem.2).1
    have hq0_hi : V * pq0.2 < 6 * U * pq0.1 := (mem_filter.mp hpq0).2.2.2
    have h2hpq0_le : 2 * h * pq0.1 * pq0.2 ≤ 8 * h * M := by
      have h1 : V * (pq0.1 * pq0.2) ≤ 6 * U * Q ^ 2 := by
        have hqle : V * pq0.2 ≤ 6 * U * Q :=
          le_trans (le_of_lt hq0_hi) (Nat.mul_le_mul_left (6 * U) hp0_hi)
        calc
          V * (pq0.1 * pq0.2) = pq0.1 * (V * pq0.2) := by ring
          _ ≤ Q * (6 * U * Q) := Nat.mul_le_mul hp0_hi hqle
          _ = 6 * U * Q ^ 2 := by ring
      have h2 : 6 * U * Q ^ 2 ≤ 4 * M * V := by
        have hmul := Nat.mul_le_mul_left 2 hQ_sq_le
        linarith only [hmul, show 2 * (Q ^ 2 * (3 * U)) = 6 * U * Q ^ 2 by ring,
                       show 2 * (2 * M * V) = 4 * M * V by ring]
      have h3 : pq0.1 * pq0.2 ≤ 4 * M := by
        have hVle : V * (pq0.1 * pq0.2) ≤ V * (4 * M) := by
          linarith only [h1, h2, show 4 * M * V = V * (4 * M) by ring]
        exact Nat.le_of_mul_le_mul_left hVle (by omega)
      have h4 := Nat.mul_le_mul_left (2 * h) h3
      linarith only [h4, show 2 * h * (pq0.1 * pq0.2) = 2 * h * pq0.1 * pq0.2 by ring,
                     show 2 * h * (4 * M) = 8 * h * M by ring]
    have hτ3_6000 : (τ3 : ℝ) ^ 6000 ≤ (Cdiv : ℝ) * 8 * (h : ℝ) * (M : ℝ) := by
      have hpos : 1 ≤ 2 * h * pq0.1 * pq0.2 := Nat.succ_le_of_lt (by positivity)
      have h1 : τ3 ^ 6000 ≤ Cdiv * (2 * h * pq0.1 * pq0.2) := hdiv _ hpos
      have h2 : Cdiv * (2 * h * pq0.1 * pq0.2) ≤ Cdiv * (8 * h * M) := Nat.mul_le_mul_left Cdiv h2hpq0_le
      have h3 : (τ3 : ℝ) ^ 6000 ≤ ((Cdiv * (8 * h * M) : ℕ) : ℝ) := by exact_mod_cast le_trans h1 h2
      push_cast at h3; linarith only [h3]
    have hsum_pq :
        ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) ≤
          5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by
      have hsub_PQ : PQset U V Q ⊆ (Icc 1 Q).biUnion fun p =>
          (Icc 1 (6 * U * p / V)).image fun q => (p, q) := by
        intro pq hpq
        dsimp [PQset] at hpq
        rcases mem_filter.mp hpq with ⟨hm, _, _, hqhi⟩
        rcases mem_product.mp hm with ⟨hp_icc, hq_icc⟩
        have hq_le : pq.2 ≤ 6 * U * pq.1 / V :=
          (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hqhi])
        exact mem_biUnion.mpr ⟨pq.1, hp_icc, mem_image.mpr ⟨pq.2, mem_Icc.mpr ⟨(mem_Icc.mp hq_icc).1, hq_le⟩, rfl⟩⟩
      have hdisj_PQ : (Icc 1 Q : Set ℕ).PairwiseDisjoint (fun p => (Icc 1 (6 * U * p / V)).image fun q => (p, q)) := by
        intro p1 _ p2 _ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro pq h1 h2
        rcases mem_image.mp h1 with ⟨_, _, rfl⟩
        rcases mem_image.mp h2 with ⟨_, _, h⟩
        exact hne (Prod.mk.inj h).1.symm
      have hle_sum :
          ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) ≤
            ∑ p ∈ Icc 1 Q, ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg (f := fun pq => 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) hsub_PQ (fun _ _ _ => by positivity)
        rw [Finset.sum_biUnion hdisj_PQ] at h1
        refine le_trans h1 (sum_le_sum fun p _ => ?_)
        calc
          ∑ pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)),
              (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2))
            = ∑ _pq ∈ ((Icc 1 (6 * U * p / V)).image fun q => (p, q)),
              (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by
              apply sum_congr rfl; intro pq hpq; rcases mem_image.mp hpq with ⟨q, _, rfl⟩; rfl
          _ = (((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card : ℝ) *
              (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by rw [sum_const, nsmul_eq_mul]
          _ ≤ ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := by
              apply mul_le_mul_of_nonneg_right _ (by positivity)
              have hcard : ((Icc 1 (6 * U * p / V)).image fun q => (p, q)).card ≤ 6 * U * p / V := by
                calc
                  _ ≤ (Icc 1 (6 * U * p / V)).card := card_image_le
                  _ = 6 * U * p / V := by rw [Nat.card_Icc, Nat.add_sub_cancel]
              exact_mod_cast hcard
      have hterm_le : ∀ p ∈ Icc 1 Q,
          ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) ≤
            6 * (U : ℝ) / (V : ℝ) * (p : ℝ) + 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
        intro p hp
        have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by have := (mem_Icc.mp hp).1; omega)
        have hdiv_le : ((6 * U * p / V : ℕ) : ℝ) ≤ 6 * (U : ℝ) * (p : ℝ) / (V : ℝ) := by
          rw [le_div_iff₀ hVR]
          have : (6 * U * p / V) * V ≤ 6 * U * p := Nat.div_mul_le_self _ _
          exact_mod_cast this
        have hmul := mul_le_mul_of_nonneg_right hdiv_le
          (show 0 ≤ 1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2) by positivity)
        have hring : (6 * (U : ℝ) * (p : ℝ) / (V : ℝ)) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) =
            6 * (U : ℝ) / (V : ℝ) * (p : ℝ) + 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((1 : ℝ) / (p : ℝ)) := by
          field_simp [hUR.ne', hVR.ne', hp_pos.ne']; ring
        linarith only [hmul, hring]
      have hsum_lin : ∑ p ∈ Icc 1 Q, (p : ℝ) ≤ (Q : ℝ) ^ 2 := by
        calc
          ∑ p ∈ Icc 1 Q, (p : ℝ) ≤ ∑ _p ∈ Icc 1 Q, (Q : ℝ) :=
            sum_le_sum fun p hp => by exact_mod_cast (mem_Icc.mp hp).2
          _ = (Q : ℝ) ^ 2 := by rw [sum_const, Nat.card_Icc, nsmul_eq_mul]; simp [sq]
      have hpart1 : 6 * (U : ℝ) / (V : ℝ) * (∑ p ∈ Icc 1 Q, (p : ℝ)) ≤ 5 * (M : ℝ) := by
        have hQsqR : (Q : ℝ) ^ 2 * (3 * (U : ℝ)) ≤ 2 * (M : ℝ) * (V : ℝ) := by exact_mod_cast hQ_sq_le
        have h1 : 6 * (U : ℝ) / (V : ℝ) * (∑ p ∈ Icc 1 Q, (p : ℝ)) ≤ 6 * (U : ℝ) / (V : ℝ) * (Q : ℝ) ^ 2 :=
          mul_le_mul_of_nonneg_left hsum_lin (by positivity)
        have h2 : 6 * (U : ℝ) / (V : ℝ) * (Q : ℝ) ^ 2 ≤ 4 * (M : ℝ) := by
          rw [div_mul_eq_mul_div, div_le_iff₀ hVR]; linarith only [hQsqR]
        linarith only [h1, h2, hMR]
      have hpart2 : 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * (∑ p ∈ Icc 1 Q, (1 : ℝ) / (p : ℝ)) ≤
          28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by
        have hh := harmonic_sum_le Q (by omega)
        have h1 := mul_le_mul_of_nonneg_left hh (show 0 ≤ 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) by positivity)
        have h2 : 0 ≤ 4 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by positivity
        linarith only [h1, h2,
          show 24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) +
               4 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) =
               28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) by ring]
      calc
        ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2))
          ≤ ∑ p ∈ Icc 1 Q, ((6 * U * p / V : ℕ) : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (p : ℝ) ^ 2)) := hle_sum
        _ ≤ ∑ p ∈ Icc 1 Q, (6 * (U : ℝ) / (V : ℝ) * (p : ℝ) +
              24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((1 : ℝ) / (p : ℝ))) := sum_le_sum hterm_le
        _ = 6 * (U : ℝ) / (V : ℝ) * (∑ p ∈ Icc 1 Q, (p : ℝ)) +
            24 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * (∑ p ∈ Icc 1 Q, (1 : ℝ) / (p : ℝ)) := by
            rw [sum_add_distrib, ← mul_sum, ← mul_sum]
        _ ≤ 5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) := by linarith only [hpart1, hpart2]
    have hS3_le : (S_case3.card : ℝ) ≤
        (τ3 : ℝ) * (5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2)) := by
      calc
        (S_case3.card : ℝ) ≤ ∑ pq ∈ PQset U V Q, ∑ d ∈ (2 * h * pq.1 * pq.2).divisors, ((fiber pq d).card : ℝ) := hsum3
        _ ≤ ∑ pq ∈ PQset U V Q, ((2 * h * pq.1 * pq.2).divisors.card : ℝ) *
              (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := sum_le_sum hPQ_term
        _ ≤ ∑ pq ∈ PQset U V Q, (τ3 : ℝ) * (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) :=
            sum_le_sum fun pq hpq => mul_le_mul_of_nonneg_right (hmax_pq pq hpq) (by positivity)
        _ = (τ3 : ℝ) * ∑ pq ∈ PQset U V Q, (1 + 4 * (X : ℝ) / ((U : ℝ) ^ 2 * (pq.1 : ℝ) ^ 2)) := by rw [← mul_sum]
        _ ≤ _ := mul_le_mul_of_nonneg_left hsum_pq (Nat.cast_nonneg _)
    have hlogQ : (Nat.log 2 Q : ℝ) + 2 ≤ 2 * ((Nat.log 2 X : ℝ) + 1) := by
      have : Nat.log 2 Q ≤ Nat.log 2 X := Nat.log_mono_right hQ_le_X
      have h1 : (Nat.log 2 Q : ℝ) ≤ (Nat.log 2 X : ℝ) := by exact_mod_cast this
      linarith only [h1]
    have hXUV_le_M : 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) ≤ 56 * (M : ℝ) := by
      have h1 : (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 X : ℝ) + 1) ≤ (M : ℝ) := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        have h3 : ((X : ℝ) * ((Nat.log 2 X : ℝ) + 1)) ^ 3 ≤ ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3 := by
          have hM3 : 8000 * (X : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 := by
            have h1' : 8000 * X ^ 3 ≤ 8000 * h * X ^ 3 := by
              have := Nat.mul_le_mul_right (X ^ 3) (Nat.mul_le_mul_left 8000 hh1)
              linarith only [this, show 8000 * 1 * X ^ 3 = 8000 * X ^ 3 by ring]
            exact_mod_cast le_trans h1' (le_of_lt hM_spec)
          have hlog3 : ((Nat.log 2 X : ℝ) + 1) ^ 3 ≤ (U : ℝ) * (V : ℝ) := by
            have h500 : ((Nat.log 2 X + 1) ^ 3) ^ 500 ≤ (U * V) ^ 500 := by
              calc
                ((Nat.log 2 X + 1) ^ 3) ^ 500 = (Nat.log 2 X + 1) ^ 1500 := by rw [← pow_mul]
                _ ≤ (Nat.log 2 X + 1) ^ 6000 := Nat.pow_le_pow_right (by omega) (by norm_num)
                _ ≤ X := hlog6000
                _ ≤ X ^ 301 := Nat.le_self_pow (by norm_num) X
                _ ≤ (U * V) ^ 500 := hUV_lo
            exact_mod_cast (Nat.pow_le_pow_iff_left (by norm_num : 500 ≠ 0)).mp h500
          have hrew : ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3 =
              ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) * ((U : ℝ) * (V : ℝ)) := by ring
          rw [hrew, mul_pow]
          have h1'' : (X : ℝ) ^ 3 ≤ (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 := by
            linarith only [hM3, show (0 : ℝ) ≤ (X : ℝ) ^ 3 by positivity]
          exact mul_le_mul h1'' hlog3 (by positivity) (by positivity)
        exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 3 ≠ 0)).mp h3
      have h2 := mul_le_mul_of_nonneg_left hlogQ (show 0 ≤ 28 * ((X : ℝ) / ((U : ℝ) * (V : ℝ))) by positivity)
      have h3 : 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) =
          28 * ((X : ℝ) / ((U : ℝ) * (V : ℝ))) * ((Nat.log 2 Q : ℝ) + 2) := by ring
      linarith only [h1, h2, h3]
    have hS3_simple : (S_case3.card : ℝ) ≤ 61 * (τ3 : ℝ) * (M : ℝ) := by
      have h1 : 5 * (M : ℝ) + 28 * (X : ℝ) / ((U : ℝ) * (V : ℝ)) * ((Nat.log 2 Q : ℝ) + 2) ≤ 61 * (M : ℝ) := by
        linarith only [hXUV_le_M]
      have h2 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg τ3)
      linarith only [hS3_le, h2]
    have hM_hiR : (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 ≤ 64000 * (h : ℝ) * (X : ℝ) ^ 3 := by exact_mod_cast hM_hi
    have hUV_loR : (X : ℝ) ^ 301 ≤ ((U : ℝ) * (V : ℝ)) ^ 500 := by exact_mod_cast hUV_lo
    have hh6000R : (h : ℝ) ^ 6000 ≤ (X : ℝ) := by exact_mod_cast hh6000
    have hM1500 : (M : ℝ) ^ 1500 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898 := by
      have h500 := pow_le_pow_left₀ (by positivity) hM_hiR 500
      have hUV1000 : (X : ℝ) ^ 602 ≤ (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
        calc
          (X : ℝ) ^ 602 = ((X : ℝ) ^ 301) ^ 2 := by rw [← pow_mul]
          _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 2 := pow_le_pow_left₀ (by positivity) hUV_loR 2
          _ = (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul, mul_comm]
      have h1 : (M : ℝ) ^ 1500 * (X : ℝ) ^ 602 ≤ (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 :=
        mul_le_mul_of_nonneg_left hUV1000 (by positivity)
      have h2 : (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 =
          ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
        rw [mul_pow ((M : ℝ) ^ 3), ← pow_mul (M : ℝ) 3 500]
      have h3 : (64000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 500 =
          (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898 * (X : ℝ) ^ 602 := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      have hcomb : (M : ℝ) ^ 1500 * (X : ℝ) ^ 602 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898 * (X : ℝ) ^ 602 := by
        linarith only [h1, h2, h500, h3]
      exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (X : ℝ) ^ 602)
    have hM18000 : (M : ℝ) ^ 18000 ≤ (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776 := by
      calc
        (M : ℝ) ^ 18000 = ((M : ℝ) ^ 1500) ^ 12 := by rw [← pow_mul]
        _ ≤ ((64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 898) ^ 12 := pow_le_pow_left₀ (by positivity) hM1500 12
        _ = (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776 := by rw [mul_pow, ← pow_mul, ← pow_mul, mul_pow]
    have hτ3_18000 : (τ3 : ℝ) ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * 512 * (h : ℝ) ^ 3 * (M : ℝ) ^ 3 := by
      calc
        (τ3 : ℝ) ^ 18000 = ((τ3 : ℝ) ^ 6000) ^ 3 := by rw [← pow_mul]
        _ ≤ ((Cdiv : ℝ) * 8 * (h : ℝ) * (M : ℝ)) ^ 3 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) 6000) hτ3_6000 3
        _ = (Cdiv : ℝ) ^ 3 * 512 * (h : ℝ) ^ 3 * (M : ℝ) ^ 3 := by ring
    have hM_le_X3 : (M : ℝ) ^ 3 ≤ (X : ℝ) ^ 3 := by
      have h1 : (M : ℝ) ^ 18000 ≤ (X : ℝ) ^ 18000 := by
        have h64h : (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 ≤ (X : ℝ) ^ 2 := by
          have ha : (64000 : ℝ) ^ 6000 ≤ (X : ℝ) := by
            have hnat : 64000 ^ 6000 ≤ X := by
              have h6 : 64000 ≤ 2 ^ 16 := by norm_num
              calc
                64000 ^ 6000 ≤ (2 ^ 16) ^ 6000 := Nat.pow_le_pow_left h6 6000
                _ = 2 ^ 96000 := by rw [← pow_mul, show 16 * 6000 = 96000 by norm_num]
                _ ≤ X0 := two_pow_le_X0 96000 (by norm_num)
                _ ≤ X := hXbig
            exact_mod_cast hnat
          exact (mul_le_mul ha hh6000R (by positivity) (by positivity)).trans_eq (by ring)
        calc
          (M : ℝ) ^ 18000 ≤ (64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776 := hM18000
          _ ≤ (X : ℝ) ^ 2 * (X : ℝ) ^ 10776 := mul_le_mul_of_nonneg_right h64h (by positivity)
          _ = (X : ℝ) ^ 10778 := by rw [← pow_add]
          _ ≤ (X : ℝ) ^ 18000 := pow_le_pow_right₀ hXR (by norm_num)
      have hMleX : (M : ℝ) ≤ (X : ℝ) := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 18000 ≠ 0)).mp h1
      exact pow_le_pow_left₀ (by positivity) hMleX 3
    have hconst3 : (61 : ℝ) ^ 18000 * (64000 : ℝ) ^ 6000 * 512 ≤ (X : ℝ) := by
      have h1 : (61 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      have h2 : (64000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have h3 : (512 : ℝ) ≤ (2 : ℝ) ^ 9 := by norm_num
      have h2X : (2 : ℝ) ^ 204009 ≤ (X : ℝ) := by
        have hnat : 2 ^ 204009 ≤ X := le_trans (two_pow_le_X0 204009 (by norm_num)) hXbig
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR; exact hR
      have hp1 := pow_le_pow_left₀ (by norm_num) h1 18000
      have hp2 := pow_le_pow_left₀ (by norm_num) h2 6000
      have hm1 := mul_le_mul hp1 hp2 (pow_nonneg (by norm_num) 6000) (pow_nonneg (by norm_num) 18000)
      have hm2 := mul_le_mul hm1 h3 (by norm_num)
        (mul_nonneg (pow_nonneg (by norm_num) 18000) (pow_nonneg (by norm_num) 6000))
      have heq : ((2 : ℝ) ^ 6) ^ 18000 * ((2 : ℝ) ^ 16) ^ 6000 * (2 : ℝ) ^ 9 = (2 : ℝ) ^ 204009 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show 6 * 18000 + 16 * 6000 + 9 = 204009 by norm_num]
      exact (hm2.trans_eq heq).trans h2X
    have hh6003 : (h : ℝ) ^ 6003 ≤ (X : ℝ) ^ 2 := by
      calc
        (h : ℝ) ^ 6003 ≤ (h : ℝ) ^ 12000 := pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num)
        _ = ((h : ℝ) ^ 6000) ^ 2 := by rw [← pow_mul]
        _ ≤ (X : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hh6000R 2
    calc
      (S_case3.card : ℝ) ^ 18000
        ≤ (61 * (τ3 : ℝ) * (M : ℝ)) ^ 18000 := pow_le_pow_left₀ (by positivity) hS3_simple 18000
      _ = (61 : ℝ) ^ 18000 * (τ3 : ℝ) ^ 18000 * (M : ℝ) ^ 18000 := by rw [mul_pow, mul_pow]
      _ ≤ (61 : ℝ) ^ 18000 * ((Cdiv : ℝ) ^ 3 * 512 * (h : ℝ) ^ 3 * (M : ℝ) ^ 3) *
          ((64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ3_18000 (by positivity)) hM18000 (by positivity) (by positivity)
      _ = ((61 : ℝ) ^ 18000 * (64000 : ℝ) ^ 6000 * 512) * (h : ℝ) ^ 6003 * (Cdiv : ℝ) ^ 3 * (M : ℝ) ^ 3 * (X : ℝ) ^ 10776 := by
          have hh_add : (h : ℝ) ^ 3 * (h : ℝ) ^ 6000 = (h : ℝ) ^ 6003 := by rw [← pow_add]
          calc
            (61 : ℝ) ^ 18000 * ((Cdiv : ℝ) ^ 3 * 512 * (h : ℝ) ^ 3 * (M : ℝ) ^ 3) *
                ((64000 : ℝ) ^ 6000 * (h : ℝ) ^ 6000 * (X : ℝ) ^ 10776)
              = ((61 : ℝ) ^ 18000 * (64000 : ℝ) ^ 6000 * 512) * ((h : ℝ) ^ 3 * (h : ℝ) ^ 6000) *
                (Cdiv : ℝ) ^ 3 * (M : ℝ) ^ 3 * (X : ℝ) ^ 10776 := by ac_rfl
            _ = _ := by rw [hh_add]
      _ ≤ (X : ℝ) * (X : ℝ) ^ 2 * (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 3 * (X : ℝ) ^ 10776 := by
          have h1 := mul_le_mul hconst3 hh6003 (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (Cdiv : ℝ) ^ 3 by positivity)
          have h3 := mul_le_mul h2 hM_le_X3 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10782 := by
          have hX_add : (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 3 * (X : ℝ) ^ 10776 = (X : ℝ) ^ 10782 := by
            rw [← pow_succ', ← pow_add, ← pow_add]
          calc
            (X : ℝ) * (X : ℝ) ^ 2 * (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 3 * (X : ℝ) ^ 10776
              = (Cdiv : ℝ) ^ 3 * ((X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 3 * (X : ℝ) ^ 10776) := by ac_rfl
            _ = _ := by rw [hX_add]
      _ ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hXR (by norm_num)) (by positivity)

private lemma main_large_X {Cdiv : ℕ} (hCdiv1 : 1 ≤ Cdiv)
    (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N)
    {X U V h : ℕ} (hXbig : X0 ≤ X)
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hU_lo : X ^ 28 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 40)
    (hV_lo : X ^ 28 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 40)
    (hUV_lo : X ^ 301 ≤ (U * V) ^ 500) (hUV_hi : (U * V) ^ 1000 ≤ X ^ 699)
    (hh_log : h ≤ Nat.log 2 X) :
    ((diagSet X U V h).card : ℝ) ^ 18000 ≤
      ((2 : ℝ) ^ 18000 * (Cdiv : ℝ) ^ 3) * (X : ℝ) ^ 10836 := by
  classical
  have hX1 : 1 ≤ X := le_trans one_le_X0 hXbig
  have hlog6000 : (Nat.log 2 X + 1) ^ 6000 ≤ X := log2_pow6000_le X hXbig
  have hh6000 : h ^ 6000 ≤ X := le_trans (Nat.pow_le_pow_left (by omega) 6000) hlog6000
  have hUV2 : X ≤ (U * V) ^ 2 := by
    have h1 : X ^ 500 ≤ ((U * V) ^ 2) ^ 500 := by
      calc
        X ^ 500 ≤ X ^ 602 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 301) ^ 2 := by rw [← pow_mul]
        _ ≤ ((U * V) ^ 500) ^ 2 := Nat.pow_le_pow_left hUV_lo 2
        _ = ((U * V) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 500 ≠ 0)).mp h1
  have hUV_lt_X : U * V ≤ X := by
    have h1 : (U * V) ^ 1000 ≤ X ^ 1000 := le_trans hUV_hi (Nat.pow_le_pow_right hX1 (by norm_num))
    exact (Nat.pow_le_pow_iff_left (by norm_num : 1000 ≠ 0)).mp h1
  have hU8h : 8 * h ≤ U ^ 2 := by
    have h1 : (8 * h) ^ 100 ≤ (U ^ 2) ^ 100 := by
      have h8 : 8 ^ 100 ≤ X := by
        calc
          8 ^ 100 = (2 ^ 3) ^ 100 := by rw [show (8 : ℕ) = 2 ^ 3 by norm_num]
          _ = 2 ^ 300 := by rw [← pow_mul]
          _ ≤ X0 := two_pow_le_X0 _ (by norm_num)
          _ ≤ X := hXbig
      have hh100 : h ^ 100 ≤ X := le_trans (Nat.pow_le_pow_right hh1 (by norm_num : 100 ≤ 6000)) hh6000
      calc
        (8 * h) ^ 100 = 8 ^ 100 * h ^ 100 := by rw [mul_pow]
        _ ≤ X * X := Nat.mul_le_mul h8 hh100
        _ = X ^ 2 := by ring
        _ ≤ X ^ 56 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 28) ^ 2 := by rw [← pow_mul]
        _ ≤ (U ^ 100) ^ 2 := Nat.pow_le_pow_left hU_lo 2
        _ = (U ^ 2) ^ 100 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h1
  have hexM : ∃ m : ℕ, 8000 * h * X ^ 3 < m ^ 3 * (U * V) ^ 2 := by
    refine ⟨8000 * h * X + 1, ?_⟩
    have h1 : 1 ≤ (U * V) ^ 2 := Nat.one_le_pow 2 (U * V) (Nat.mul_pos hU1 hV1)
    have h2 : 8000 * h * X ^ 3 < (8000 * h * X + 1) ^ 3 := by
      calc
        8000 * h * X ^ 3 ≤ (8000 * h) ^ 3 * X ^ 3 := Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
        _ = (8000 * h * X) ^ 3 := by ring
        _ < (8000 * h * X + 1) ^ 3 := Nat.pow_lt_pow_left (by omega) (by norm_num)
    exact lt_of_lt_of_le h2 (Nat.le_mul_of_pos_right _ (by omega))
  let M : ℕ := Nat.find hexM
  have hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2 := Nat.find_spec hexM
  have hM_ge20 : 20 ≤ M := by
    by_contra hlt
    have hM19 : M ≤ 19 := by omega
    have h1 : M ^ 3 * (U * V) ^ 2 ≤ 19 ^ 3 * X ^ 2 :=
      Nat.mul_le_mul (Nat.pow_le_pow_left hM19 3) (Nat.pow_le_pow_left hUV_lt_X 2)
    have h2 : 19 ^ 3 * X ^ 2 ≤ 8000 * h * X ^ 3 := by
      have h19 : 19 ^ 3 ≤ 8000 * h * X := by
        have h19' : 19 ^ 3 ≤ 8000 := by norm_num
        have h8 : 8000 ≤ 8000 * h * X := by
          have : 1 ≤ h * X := Nat.mul_pos hh1 hX1
          nlinarith only [this]
        omega
      have := Nat.mul_le_mul_right (X ^ 2) h19
      linarith only [this, show 8000 * h * X * X ^ 2 = 8000 * h * X ^ 3 by ring]
    omega
  have hM_min : (M - 1) ^ 3 * (U * V) ^ 2 ≤ 8000 * h * X ^ 3 := le_of_not_gt (Nat.find_min hexM (by omega))
  have hM_hi : M ^ 3 * (U * V) ^ 2 ≤ 64000 * h * X ^ 3 := by
    have h2m : M ≤ 2 * (M - 1) := by omega
    calc
      M ^ 3 * (U * V) ^ 2 ≤ (2 * (M - 1)) ^ 3 * (U * V) ^ 2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2m 3)
      _ = 8 * ((M - 1) ^ 3 * (U * V) ^ 2) := by ring
      _ ≤ 8 * (8000 * h * X ^ 3) := Nat.mul_le_mul_left 8 hM_min
      _ = 64000 * h * X ^ 3 := by ring
  have hMpos : 0 < M := by omega
  have hMVU : 300 * U ≤ 2 * M * V := by
    have h3 : (300 * U) ^ 3 ≤ (2 * M * V) ^ 3 := by
      have hpow : (300 * U) ^ 300 ≤ (2 * M * V) ^ 300 := by
        have h3' : 64000 * X ^ 3 * V ≤ (2 * M * V) ^ 3 * U ^ 2 := by
          have hmv := Nat.mul_le_mul_right V (le_of_lt hM_spec)
          have hhh : 8000 * X ^ 3 * V ≤ 8000 * h * X ^ 3 * V := by
            have := Nat.mul_le_mul_right (X ^ 3 * V) (Nat.mul_le_mul_left 8000 hh1)
            linarith only [this, show 8000 * 1 * (X ^ 3 * V) = 8000 * X ^ 3 * V by ring,
                           show 8000 * h * (X ^ 3 * V) = 8000 * h * X ^ 3 * V by ring]
          have h8 := Nat.mul_le_mul_left 8 (le_trans hhh hmv)
          linarith only [h8, show 8 * (M ^ 3 * (U * V) ^ 2 * V) = (2 * M * V) ^ 3 * U ^ 2 by ring,
                         show 8 * (8000 * X ^ 3 * V) = 64000 * X ^ 3 * V by ring]
        have h300 : 300 ^ 300 ≤ X ^ 100 := by
          have h1' : 300 ≤ 2 ^ 9 := by norm_num
          calc
            300 ^ 300 ≤ (2 ^ 9) ^ 300 := Nat.pow_le_pow_left h1' 300
            _ = 2 ^ 2700 := by rw [← pow_mul]
            _ ≤ X0 := two_pow_le_X0 _ (by norm_num)
            _ ≤ X := hXbig
            _ ≤ X ^ 100 := Nat.le_self_pow (by norm_num) X
        have hU5 : U ^ 500 ≤ X ^ 200 := by
          calc
            U ^ 500 = (U ^ 100) ^ 5 := by rw [← pow_mul]
            _ ≤ (X ^ 40) ^ 5 := Nat.pow_le_pow_left hU_hi 5
            _ = X ^ 200 := by rw [← pow_mul]
        have hbig : (300 * U) ^ 300 * U ^ 200 ≤ (64000 * X ^ 3 * V) ^ 100 := by
          calc
            (300 * U) ^ 300 * U ^ 200 = 300 ^ 300 * U ^ 500 := by rw [mul_pow]; ring
            _ ≤ X ^ 100 * X ^ 200 := Nat.mul_le_mul h300 hU5
            _ = X ^ 300 := by rw [← pow_add]
            _ ≤ (X ^ 3) ^ 100 * V ^ 100 := by rw [← pow_mul]; exact Nat.le_mul_of_pos_right _ (by positivity)
            _ = (X ^ 3 * V) ^ 100 := by rw [mul_pow]
            _ ≤ (64000 * X ^ 3 * V) ^ 100 := by
              apply Nat.pow_le_pow_left
              have : 1 * (X ^ 3 * V) ≤ 64000 * (X ^ 3 * V) := Nat.mul_le_mul_right _ (by norm_num)
              linarith only [this, show 64000 * (X ^ 3 * V) = 64000 * X ^ 3 * V by ring]
        have hbig2 : (64000 * X ^ 3 * V) ^ 100 ≤ (2 * M * V) ^ 300 * U ^ 200 := by
          calc
            (64000 * X ^ 3 * V) ^ 100 ≤ ((2 * M * V) ^ 3 * U ^ 2) ^ 100 := Nat.pow_le_pow_left h3' 100
            _ = (2 * M * V) ^ 300 * U ^ 200 := by rw [mul_pow, ← pow_mul, ← pow_mul]
        exact Nat.le_of_mul_le_mul_right (le_trans hbig hbig2) (by positivity)
      exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp (by simpa [← pow_mul] using hpow)
    exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp h3
  let Q : ℕ := Nat.sqrt ((2 * M * V) / (3 * U))
  have hQ_ge10 : 10 ≤ Q := by
    have h1 : 100 ≤ (2 * M * V) / (3 * U) := (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hMVU])
    exact Nat.le_sqrt.mpr (by omega)
  have hQ_sq_le : Q ^ 2 * (3 * U) ≤ 2 * M * V := by
    have h1 : Q ^ 2 ≤ (2 * M * V) / (3 * U) := by simpa [sq] using Nat.sqrt_le ((2 * M * V) / (3 * U))
    exact (Nat.le_div_iff_mul_le (by omega)).mp h1
  have hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U := by
    have h1 : (2 * M * V) / (3 * U) < (Q + 1) ^ 2 := by simpa [sq] using Nat.lt_succ_sqrt ((2 * M * V) / (3 * U))
    have h2 : 2 * M * V < (Q + 1) ^ 2 * (3 * U) := by
      have hdm := Nat.div_add_mod (2 * M * V) (3 * U)
      have hmod := Nat.mod_lt (2 * M * V) (show 0 < 3 * U by omega)
      have hmul : (3 * U) * ((2 * M * V) / (3 * U) + 1) ≤ (3 * U) * (Q + 1) ^ 2 := Nat.mul_le_mul_left (3 * U) h1
      linarith only [hdm, hmod, hmul, show (3 * U) * (Q + 1) ^ 2 = (Q + 1) ^ 2 * (3 * U) by ring]
    have h3 : (Q + 1) ^ 2 ≤ 4 * Q ^ 2 := by nlinarith only [hQ_ge10]
    have h4 := Nat.mul_le_mul_right (3 * U) h3
    linarith only [h2, h4, show 4 * Q ^ 2 * (3 * U) = 12 * Q ^ 2 * U by ring]
  have hQ_le_X : Q ≤ X := by
    have hM_le_X : M ≤ X := by
      have h3 : M ^ 3 ≤ X ^ 3 := by
        have h64 : 64000 * h ≤ (U * V) ^ 2 := by
          have h100 : (64000 * h) ^ 100 ≤ X ^ 2 := by
            have ha : 64000 ^ 100 ≤ X := by
              have : 64000 ≤ 2 ^ 16 := by norm_num
              calc
                64000 ^ 100 ≤ (2 ^ 16) ^ 100 := Nat.pow_le_pow_left this 100
                _ = 2 ^ 1600 := by rw [← pow_mul]
                _ ≤ X0 := two_pow_le_X0 _ (by norm_num)
                _ ≤ X := hXbig
            have hb : h ^ 100 ≤ X := le_trans (Nat.pow_le_pow_right hh1 (by norm_num : 100 ≤ 6000)) hh6000
            rw [mul_pow, sq]; exact Nat.mul_le_mul ha hb
          have : (64000 * h) ^ 100 ≤ ((U * V) ^ 2) ^ 100 := by
            calc
              (64000 * h) ^ 100 ≤ X ^ 2 := h100
              _ ≤ X ^ 100 := Nat.pow_le_pow_right hX1 (by norm_num)
              _ ≤ ((U * V) ^ 2) ^ 100 := Nat.pow_le_pow_left hUV2 100
          exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp this
        have hmul : M ^ 3 * (U * V) ^ 2 ≤ X ^ 3 * (U * V) ^ 2 := by
          have := Nat.mul_le_mul_right (X ^ 3) h64
          linarith only [hM_hi, this, show (U * V) ^ 2 * X ^ 3 = X ^ 3 * (U * V) ^ 2 by ring]
        exact Nat.le_of_mul_le_mul_right hmul (by positivity)
      exact (Nat.pow_le_pow_iff_left (by norm_num : 3 ≠ 0)).mp h3
    have hV_le_X : V ≤ X := by
      have : V ^ 100 ≤ X ^ 100 := le_trans hV_hi (Nat.pow_le_pow_right hX1 (by norm_num))
      exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp this
    have h2MV : 2 * M * V ≤ 2 * X ^ 2 := by
      have := Nat.mul_le_mul hM_le_X hV_le_X
      linarith only [this, show X * X = X ^ 2 by ring]
    have hQ2 : Q ^ 2 ≤ X ^ 2 := by
      have h3Q : 3 * Q ^ 2 ≤ Q ^ 2 * (3 * U) := by
        have := Nat.mul_le_mul_left (Q ^ 2) (Nat.mul_le_mul_left 3 hU1)
        linarith only [this, show Q ^ 2 * (3 * 1) = 3 * Q ^ 2 by ring]
      omega
    exact (Nat.pow_le_pow_iff_left (by norm_num : 2 ≠ 0)).mp hQ2
  let S_case3 := (diagSet X U V h).filter (isCase3 U V h Q)
  let S_other := (diagSet X U V h).filter fun t => ¬ isCase3 U V h Q t
  have hS_split : (diagSet X U V h).card = S_case3.card + S_other.card := (card_filter_add_card_filter_not _).symm
  have hS_other_bound : (S_other.card : ℝ) ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 :=
    S_other_bound hCdiv1 hdiv hXbig hU1 hV1 hh1 hMpos hh6000 hUV_lo hM_hi
      S_other (filter_subset _ _) fun idx _ =>
        patch_other_bound hX1 hU1 hV1 hh1 hMpos hh6000 hUV2 hUV_lt_X hU8h
          hU_lo hU_hi hV_lo hV_hi hM_spec hQ_sq_gt
          S_other (fun t ht => mem_filter.mp ht)
  have hS_case3_bound : (S_case3.card : ℝ) ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 :=
    S_case3_bound hCdiv1 hdiv hXbig hU1 hV1 hh1 hMpos hQ_ge10 hQ_le_X hQ_sq_le
      hlog6000 hh6000 hUV2 hUV_lo hM_spec hM_hi S_case3 (fun t ht => mem_filter.mp ht)
  have hsum_cast : ((diagSet X U V h).card : ℝ) = (S_case3.card : ℝ) + (S_other.card : ℝ) := by exact_mod_cast hS_split
  set m := max (S_case3.card : ℝ) (S_other.card : ℝ)
  have hle2m : ((diagSet X U V h).card : ℝ) ≤ 2 * m := by
    rw [hsum_cast]
    linarith only [le_max_left (S_case3.card : ℝ) (S_other.card : ℝ),
                   le_max_right (S_case3.card : ℝ) (S_other.card : ℝ)]
  have hm18000 : m ^ 18000 ≤ (Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836 := by
    rcases max_choice (S_case3.card : ℝ) (S_other.card : ℝ) with h1 | h2
    · dsimp [m]; rw [h1]; exact hS_case3_bound
    · dsimp [m]; rw [h2]; exact hS_other_bound
  calc
    ((diagSet X U V h).card : ℝ) ^ 18000
      ≤ (2 * m) ^ 18000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle2m 18000
    _ = (2 : ℝ) ^ 18000 * m ^ 18000 := by rw [mul_pow]
    _ ≤ (2 : ℝ) ^ 18000 * ((Cdiv : ℝ) ^ 3 * (X : ℝ) ^ 10836) :=
        mul_le_mul_of_nonneg_left hm18000 (pow_nonneg (by norm_num) _)
    _ = ((2 : ℝ) ^ 18000 * (Cdiv : ℝ) ^ 3) * (X : ℝ) ^ 10836 := by simp only [mul_assoc]

private lemma diagSet_card_trivial (X U V h : ℕ) : (diagSet X U V h).card ≤ X ^ 4 := by
  have hsub : diagSet X U V h ⊆
      ((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V))) :=
    filter_subset _ _
  by_cases hU : U ≤ X
  · by_cases hV : V ≤ X
    · have h1 : (Icc 1 (X / U ^ 2)).card ≤ X := by rw [Nat.card_Icc]; have := Nat.div_le_self X (U ^ 2); omega
      have h2 : (Icc 1 (X / V ^ 2)).card ≤ X := by rw [Nat.card_Icc]; have := Nat.div_le_self X (V ^ 2); omega
      have h3 : (Ico U (2 * U)).card ≤ X := by rw [Nat.card_Ico]; omega
      have h4 : (Ico V (2 * V)).card ≤ X := by rw [Nat.card_Ico]; omega
      calc
        (diagSet X U V h).card
          ≤ (((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).card :=
            card_le_card hsub
        _ = ((Icc 1 (X / U ^ 2)).card * (Icc 1 (X / V ^ 2)).card) *
            ((Ico U (2 * U)).card * (Ico V (2 * V)).card) := by rw [card_product, card_product, card_product]
        _ ≤ (X * X) * (X * X) := Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4)
        _ = X ^ 4 := by ring
    · have hU2 : X < V ^ 2 := by nlinarith
      have hdiv0 : X / V ^ 2 = 0 := Nat.div_eq_of_lt hU2
      have hemp : Icc 1 (X / V ^ 2) = ∅ := by rw [hdiv0]; simp
      have hcard0 : (diagSet X U V h).card = 0 := by
        have := card_le_card hsub; rw [hemp, product_empty, empty_product, card_empty] at this; omega
      omega
  · have hU2 : X < U ^ 2 := by nlinarith
    have hdiv0 : X / U ^ 2 = 0 := Nat.div_eq_of_lt hU2
    have hemp : Icc 1 (X / U ^ 2) = ∅ := by rw [hdiv0]; simp
    have hcard0 : (diagSet X U V h).card = 0 := by
      have := card_le_card hsub; rw [hemp, empty_product, empty_product, card_empty] at this; omega
    omega

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1.H2 := by
  obtain ⟨Cdiv, hCdiv1, hdiv⟩ :=
    OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.divisor_pow6000_le
  set K : ℝ := max ((2 : ℝ) ^ 18000 * (Cdiv : ℝ) ^ 3) ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.X0 : ℝ) ^ 2000)
  have hK1 : (1 : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 18000 * (Cdiv : ℝ) ^ 3 := by
      have hC : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hCdiv1)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 18000 := one_le_pow₀ (by norm_num)
      exact h2.trans (le_mul_of_one_le_right (pow_nonneg (by norm_num) 18000) hC)
    exact le_trans h1 (le_max_left _ _)
  refine ⟨K, by linarith only [hK1], ?_⟩
  intro X U V h hX100 hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hUV_lo hUV_hi hh_log
  change ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500 ≤ K * (X : ℝ) ^ 301
  by_cases hbig : OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.X0 ≤ X
  · have h18000 :=
      OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.main_large_X
        hCdiv1 hdiv hbig hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hUV_lo hUV_hi hh_log
    have h36 : (((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500) ^ 36 ≤ (K * (X : ℝ) ^ 301) ^ 36 := by
      have hK_ge : (2 : ℝ) ^ 18000 * (Cdiv : ℝ) ^ 3 ≤ K := le_max_left _ _
      have hK_pow : K ≤ K ^ 36 := le_self_pow₀ hK1 (by norm_num)
      calc
        (((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500) ^ 36
          = ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 18000 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ 18000 * (Cdiv : ℝ) ^ 3) * (X : ℝ) ^ 10836 := h18000
        _ ≤ K ^ 36 * (X : ℝ) ^ 10836 := mul_le_mul_of_nonneg_right (hK_ge.trans hK_pow) (pow_nonneg (Nat.cast_nonneg _) 10836)
        _ = (K * (X : ℝ) ^ 301) ^ 36 := by rw [mul_pow, ← pow_mul]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (Nat.cast_nonneg _) 500)
      (mul_nonneg (by linarith only [hK1]) (pow_nonneg (Nat.cast_nonneg _) 301))
      (by norm_num : 36 ≠ 0)).mp h36
  · have hXlt : X ≤ OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.X0 := le_of_not_ge hbig
    have htriv : ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ≤ (X : ℝ) ^ 4 := by
      exact_mod_cast OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet_card_trivial X U V h
    have hXle : (X : ℝ) ≤ (OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.X0 : ℝ) := by exact_mod_cast hXlt
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hX301 : (1 : ℝ) ≤ (X : ℝ) ^ 301 := one_le_pow₀ hX1
    calc
      ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500
        ≤ ((X : ℝ) ^ 4) ^ 500 := pow_le_pow_left₀ (Nat.cast_nonneg _) htriv 500
      _ = (X : ℝ) ^ 2000 := by rw [← pow_mul]
      _ ≤ ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H3_R1_H2.X0 : ℝ)) ^ 2000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXle 2000
      _ ≤ K := le_max_right _ _
      _ ≤ K * (X : ℝ) ^ 301 := le_mul_of_one_le_right (by linarith only [hK1]) hX301
