import OMAReductions.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Proof of the critical-strip diagonal quadratic count bound H2 via
a 4x4 approximate determinant method in (a*v, a*u, b*v, b*u), Dirichlet
approximation for 2D lattice slicing, Pell-box bounds for degenerate
bilinear forms, cubic root counting for non-cube forms, and exact
divisibility/spacing for perfect-cube forms. -/

namespace OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2
open Finset
open scoped BigOperators

/-! Section 1: Elementary arithmetic, log, harmonic, and divisor bounds -/

private def P0 : ℕ := 2 ^ 6000
private def X0 : ℕ := 2 ^ 150000

private lemma one_le_X0 : 1 ≤ X0 := by
  dsimp [X0]; exact Nat.one_le_pow 150000 2 (by norm_num)

private lemma two_pow_le_X0 (k : ℕ) (hk : k ≤ 150000) : 2 ^ k ≤ X0 := by
  dsimp [X0]; exact Nat.pow_le_pow_right (by norm_num) hk

private lemma two_pow_le_X0_sq (k : ℕ) (hk : k ≤ 300000) : 2 ^ k ≤ X0 ^ 2 := by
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
  have hk : 150000 ≤ k := by
    have h := Nat.log_mono_right (b := 2) (show 2 ^ 150000 ≤ X from hX)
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

private lemma exists_primitive_dirichlet (t₀ : ℝ) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∃ q p : ℤ, 1 ≤ p ∧ p ≤ (Q : ℤ) ∧ Int.gcd q p = 1 ∧ |((q : ℝ) - t₀ * (p : ℝ))| ≤ 1 / (Q : ℝ) := by
  have hQpos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
  let bucket : Fin (Q + 1) → Fin Q := fun i =>
    ⟨min (Q - 1) ⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * t₀)⌋₊, by omega⟩
  have hcard : Fintype.card (Fin Q) < Fintype.card (Fin (Q + 1)) := by simp
  obtain ⟨i, j, hij, hbeq⟩ := Fintype.exists_ne_map_eq_of_card_lt bucket hcard
  wlog hlt : i.val < j.val generalizing i j
  · have hgt : j.val < i.val := by
      have : i.val ≠ j.val := fun h => hij (Fin.ext h)
      omega
    exact this j i hij.symm hbeq.symm hgt
  have hbucket_val : ∀ k : Fin (Q + 1),
      ⌊(Q : ℝ) * Int.fract ((k.val : ℝ) * t₀)⌋₊ < Q := by
    intro k
    have hf1 : Int.fract ((k.val : ℝ) * t₀) < 1 := Int.fract_lt_one _
    have hmul : (Q : ℝ) * Int.fract ((k.val : ℝ) * t₀) < (Q : ℝ) := by nlinarith
    exact (Nat.floor_lt (mul_nonneg hQpos.le (Int.fract_nonneg _))).mpr hmul
  have hfl_eq :
      ⌊(Q : ℝ) * Int.fract ((i.val : ℝ) * t₀)⌋₊ =
      ⌊(Q : ℝ) * Int.fract ((j.val : ℝ) * t₀)⌋₊ := by
    have h1 : (bucket i).val = (bucket j).val := congrArg Fin.val hbeq
    dsimp [bucket] at h1
    have hi_lt := hbucket_val i
    have hj_lt := hbucket_val j
    omega
  have hdiff_fract : |Int.fract ((j.val : ℝ) * t₀) - Int.fract ((i.val : ℝ) * t₀)| ≤ 1 / (Q : ℝ) := by
    set fi := Int.fract ((i.val : ℝ) * t₀)
    set fj := Int.fract ((j.val : ℝ) * t₀)
    set b := ⌊(Q : ℝ) * fi⌋₊
    have hb_i1 : (b : ℝ) ≤ (Q : ℝ) * fi := Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hb_i2 : (Q : ℝ) * fi < (b : ℝ) + 1 := Nat.lt_floor_add_one _
    have hb_j1 : (b : ℝ) ≤ (Q : ℝ) * fj := by
      have hbeq : b = ⌊(Q : ℝ) * fj⌋₊ := hfl_eq
      rw [hbeq]; exact Nat.floor_le (mul_nonneg hQpos.le (Int.fract_nonneg _))
    have hb_j2 : (Q : ℝ) * fj < (b : ℝ) + 1 := by
      have hbeq : b = ⌊(Q : ℝ) * fj⌋₊ := hfl_eq
      rw [hbeq]; exact Nat.lt_floor_add_one _
    have hQdiff : |(Q : ℝ) * (fj - fi)| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith
    rw [abs_mul, abs_of_pos hQpos] at hQdiff
    exact (le_div_iff₀' hQpos).mpr (by linarith)
  set p' : ℤ := (j.val : ℤ) - (i.val : ℤ)
  set q' : ℤ := ⌊(j.val : ℝ) * t₀⌋ - ⌊(i.val : ℝ) * t₀⌋
  have hp'_lo : 1 ≤ p' := by omega
  have hp'_hi : p' ≤ (Q : ℤ) := by have := j.isLt; omega
  have happrox' : |((q' : ℝ) - t₀ * (p' : ℝ))| ≤ 1 / (Q : ℝ) := by
    have hrew : (q' : ℝ) - t₀ * (p' : ℝ) =
        -(Int.fract ((j.val : ℝ) * t₀) - Int.fract ((i.val : ℝ) * t₀)) := by
      dsimp only [q', p']
      rw [Int.fract, Int.fract]
      push_cast
      ring
    rw [hrew, abs_neg]
    exact hdiff_fract
  set g : ℕ := Int.gcd q' p'
  have hg_pos : 1 ≤ g := by
    have hg0 : g ≠ 0 := by
      intro h0
      have : p' = 0 := (Int.gcd_eq_zero_iff.mp h0).2
      omega
    omega
  have hg_dvd_q : (g : ℤ) ∣ q' := Int.gcd_dvd_left q' p'
  have hg_dvd_p : (g : ℤ) ∣ p' := Int.gcd_dvd_right q' p'
  set q : ℤ := q' / (g : ℤ)
  set p : ℤ := p' / (g : ℤ)
  have hq_mul : (g : ℤ) * q = q' := Int.mul_ediv_cancel' hg_dvd_q
  have hp_mul : (g : ℤ) * p = p' := Int.mul_ediv_cancel' hg_dvd_p
  have hp_lo : 1 ≤ p := by nlinarith
  have hp_hi : p ≤ (Q : ℤ) := by nlinarith
  have hcop : Int.gcd q p = 1 := by
    have hmul : Int.gcd ((g : ℤ) * q) ((g : ℤ) * p) = g * Int.gcd q p := by
      rw [Int.gcd_mul_left, Int.natAbs_natCast]
    rw [hq_mul, hp_mul] at hmul
    have h1 : g = g * Int.gcd q p := hmul
    nlinarith
  have happrox : |((q : ℝ) - t₀ * (p : ℝ))| ≤ 1 / (Q : ℝ) := by
    have hgR : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg_pos
    have hrew : (q' : ℝ) - t₀ * (p' : ℝ) = (g : ℝ) * ((q : ℝ) - t₀ * (p : ℝ)) := by
      have hqR : (g : ℝ) * (q : ℝ) = (q' : ℝ) := by exact_mod_cast hq_mul
      have hpR : (g : ℝ) * (p : ℝ) = (p' : ℝ) := by exact_mod_cast hp_mul
      rw [← hqR, ← hpR]; ring
    rw [hrew, abs_mul, abs_of_pos (by linarith)] at happrox'
    nlinarith [abs_nonneg ((q : ℝ) - t₀ * (p : ℝ))]
  exact ⟨q, p, hp_lo, hp_hi, hcop, happrox⟩

/-! Section 5: Cubic root bound and Case 1 / Case 2 / Case 3 lemmas -/

private lemma card_cubic_roots_le_three {a b c d : ℤ} (hne : a ≠ 0 ∨ b ≠ 0 ∨ c ≠ 0)
    (S : Finset ℤ) (hS : ∀ x ∈ S, a * x ^ 3 + b * x ^ 2 + c * x + d = 0) :
    S.card ≤ 3 := by
  by_contra hgt
  have h4 : 4 ≤ S.card := by omega
  obtain ⟨x1, hx1, S1, hS1_sub, hx1_not, hS1_card⟩ :
      ∃ x1 ∈ S, ∃ S1 ⊆ S, x1 ∉ S1 ∧ 3 ≤ S1.card := by
    obtain ⟨x1, hx1⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨x1, hx1, S.erase x1, erase_subset x1 S, notMem_erase x1 S, ?_⟩
    rw [card_erase_of_mem hx1]; omega
  obtain ⟨x2, hx2, S2, hS2_sub, hx2_not, hS2_card⟩ :
      ∃ x2 ∈ S1, ∃ S2 ⊆ S1, x2 ∉ S2 ∧ 2 ≤ S2.card := by
    obtain ⟨x2, hx2⟩ := Finset.card_pos.mp (by omega : 0 < S1.card)
    refine ⟨x2, hx2, S1.erase x2, erase_subset x2 S1, notMem_erase x2 S1, ?_⟩
    rw [card_erase_of_mem hx2]; omega
  obtain ⟨x3, hx3, S3, hS3_sub, hx3_not, hS3_card⟩ :
      ∃ x3 ∈ S2, ∃ S3 ⊆ S2, x3 ∉ S3 ∧ 1 ≤ S3.card := by
    obtain ⟨x3, hx3⟩ := Finset.card_pos.mp (by omega : 0 < S2.card)
    refine ⟨x3, hx3, S2.erase x3, erase_subset x3 S2, notMem_erase x3 S2, ?_⟩
    rw [card_erase_of_mem hx3]; omega
  obtain ⟨x4, hx4⟩ := Finset.card_pos.mp (by omega : 0 < S3.card)
  have h12 : x2 ≠ x1 := fun h => hx1_not (h ▸ hx2)
  have h13 : x3 ≠ x1 := fun h => hx1_not (hS2_sub (h ▸ hx3))
  have h14 : x4 ≠ x1 := fun h => hx1_not (hS2_sub (hS3_sub (h ▸ hx4)))
  have h23 : x3 ≠ x2 := fun h => hx2_not (h ▸ hx3)
  have h24 : x4 ≠ x2 := fun h => hx2_not (hS3_sub (h ▸ hx4))
  have h34 : x4 ≠ x3 := fun h => hx3_not (h ▸ hx4)
  have e1 := hS x1 hx1
  have e2 := hS x2 (hS1_sub hx2)
  have e3 := hS x3 (hS1_sub (hS2_sub hx3))
  have e4 := hS x4 (hS1_sub (hS2_sub (hS3_sub hx4)))
  have d12 : a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) + b * (x2 + x1) + c = 0 := by
    have hfac : (x2 - x1) * (a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) + b * (x2 + x1) + c) = 0 := by
      linarith [show (x2 - x1) * (a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) + b * (x2 + x1) + c) =
        (a * x2 ^ 3 + b * x2 ^ 2 + c * x2 + d) - (a * x1 ^ 3 + b * x1 ^ 2 + c * x1 + d) by ring]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h12)
  have d13 : a * (x3 ^ 2 + x3 * x1 + x1 ^ 2) + b * (x3 + x1) + c = 0 := by
    have hfac : (x3 - x1) * (a * (x3 ^ 2 + x3 * x1 + x1 ^ 2) + b * (x3 + x1) + c) = 0 := by
      linarith [show (x3 - x1) * (a * (x3 ^ 2 + x3 * x1 + x1 ^ 2) + b * (x3 + x1) + c) =
        (a * x3 ^ 3 + b * x3 ^ 2 + c * x3 + d) - (a * x1 ^ 3 + b * x1 ^ 2 + c * x1 + d) by ring]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h13)
  have d14 : a * (x4 ^ 2 + x4 * x1 + x1 ^ 2) + b * (x4 + x1) + c = 0 := by
    have hfac : (x4 - x1) * (a * (x4 ^ 2 + x4 * x1 + x1 ^ 2) + b * (x4 + x1) + c) = 0 := by
      linarith [show (x4 - x1) * (a * (x4 ^ 2 + x4 * x1 + x1 ^ 2) + b * (x4 + x1) + c) =
        (a * x4 ^ 3 + b * x4 ^ 2 + c * x4 + d) - (a * x1 ^ 3 + b * x1 ^ 2 + c * x1 + d) by ring]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h14)
  have dd23 : a * (x3 + x2 + x1) + b = 0 := by
    have hfac : (x3 - x2) * (a * (x3 + x2 + x1) + b) = 0 := by
      linarith [show (x3 - x2) * (a * (x3 + x2 + x1) + b) =
        (a * (x3 ^ 2 + x3 * x1 + x1 ^ 2) + b * (x3 + x1) + c) -
        (a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) + b * (x2 + x1) + c) by ring]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h23)
  have dd24 : a * (x4 + x2 + x1) + b = 0 := by
    have hfac : (x4 - x2) * (a * (x4 + x2 + x1) + b) = 0 := by
      linarith [show (x4 - x2) * (a * (x4 + x2 + x1) + b) =
        (a * (x4 ^ 2 + x4 * x1 + x1 ^ 2) + b * (x4 + x1) + c) -
        (a * (x2 ^ 2 + x2 * x1 + x1 ^ 2) + b * (x2 + x1) + c) by ring]
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h24)
  have ha0 : a = 0 := by
    have hfac : (x4 - x3) * a = 0 := by linarith
    exact (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr h34)
  have hb0 : b = 0 := by rw [ha0] at dd23; linarith
  have hc0 : c = 0 := by rw [ha0, hb0] at d12; linarith
  rcases hne with h | h | h <;> exact h (by assumption)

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

private lemma case2_bound {X U V h : ℕ} (hh : 1 ≤ h) (hUV2 : X ≤ (U * V) ^ 2)
    (T : Finset ((ℕ × ℕ) × (ℕ × ℕ))) (hT : T ⊆ diagSet X U V h)
    {c1 c2 c3 c4 q p u1 v1 : ℤ}
    (hdet_e : q * v1 - p * u1 = 1)
    (hdelta_ne : c2 * c3 - c1 * c4 ≠ 0)
    (hnoncube :
      let A3 := c4 * q ^ 3 + c3 * q ^ 2 * p + c2 * q * p ^ 2 + c1 * p ^ 3
      let A2 := 3 * c4 * q ^ 2 * u1 + c3 * (2 * q * p * u1 + q ^ 2 * v1) +
                c2 * (p ^ 2 * u1 + 2 * q * p * v1) + 3 * c1 * p ^ 2 * v1
      let A1 := 3 * c4 * q * u1 ^ 2 + c3 * (p * u1 ^ 2 + 2 * q * u1 * v1) +
                c2 * (2 * p * u1 * v1 + q * v1 ^ 2) + 3 * c1 * p * v1 ^ 2
      A3 ≠ 0 ∨ A2 ≠ 0 ∨ A1 ≠ 0)
    {Ymax : ℕ}
    (hy_bound : ∀ t ∈ T, |q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ)| ≤ (Ymax : ℤ))
    (heq : ∀ t ∈ T, c1 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) + c2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
      c3 * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) + c4 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0) :
    T.card ≤ 1 + 6 * Ymax * (1 + 2 * (h * (c2 * c3 - c1 * c4).natAbs).divisors.card) := by
  classical
  set Dc : ℤ := c2 * c3 - c1 * c4
  set Ndiv : ℕ := h * Dc.natAbs
  have hNdiv_pos : 1 ≤ Ndiv := Nat.mul_pos hh (Int.natAbs_pos.mpr hdelta_ne)
  let A3 := c4 * q ^ 3 + c3 * q ^ 2 * p + c2 * q * p ^ 2 + c1 * p ^ 3
  let A2 := 3 * c4 * q ^ 2 * u1 + c3 * (2 * q * p * u1 + q ^ 2 * v1) +
            c2 * (p ^ 2 * u1 + 2 * q * p * v1) + 3 * c1 * p ^ 2 * v1
  let A1 := 3 * c4 * q * u1 ^ 2 + c3 * (p * u1 ^ 2 + 2 * q * u1 * v1) +
            c2 * (2 * p * u1 * v1 + q * v1 ^ 2) + 3 * c1 * p * v1 ^ 2
  let A0 := c4 * u1 ^ 3 + c3 * u1 ^ 2 * v1 + c2 * u1 * v1 ^ 2 + c1 * v1 ^ 3
  let T0 := T.filter fun t => q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) = 0
  let T1 := T.filter fun t => q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) ≠ 0
  have hsplit : T.card = T0.card + T1.card := (card_filter_add_card_filter_not _).symm
  have hT0 : T0.card ≤ 1 := by
    apply card_linear_uv_le_one hUV2 T0 (Subset.trans (filter_subset _ _) hT) (p := -p) (q := q)
    · by_contra hall
      push_neg at hall
      have hp0 : p = 0 := by omega
      have hq0 : q = 0 := hall.2
      rw [hp0, hq0] at hdet_e
      omega
    · intro t ht
      have h0 := (mem_filter.mp ht).2
      linarith
  let Yset : Finset ℤ := (Icc (-(Ymax : ℤ)) (Ymax : ℤ)).filter (· ≠ 0)
  have hYcard : Yset.card ≤ 2 * Ymax := by
    have hsub : Yset ⊆ (Icc 1 Ymax).image (fun k : ℕ => (k : ℤ)) ∪
        (Icc 1 Ymax).image (fun k : ℕ => -(k : ℤ)) := by
      intro y hy
      rcases mem_filter.mp hy with ⟨hyi, hy0⟩
      rcases mem_Icc.mp hyi with ⟨hlo, hhi⟩
      rcases lt_or_gt_of_ne hy0 with hlt | hgt
      · refine mem_union_right _ (mem_image.mpr ⟨(-y).toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
      · refine mem_union_left _ (mem_image.mpr ⟨y.toNat, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩)
    calc
      Yset.card ≤ _ := card_le_card hsub
      _ ≤ ((Icc 1 Ymax).image (fun k : ℕ => (k : ℤ))).card +
          ((Icc 1 Ymax).image (fun k : ℕ => -(k : ℤ))).card := card_union_le _ _
      _ ≤ (Icc 1 Ymax).card + (Icc 1 Ymax).card := Nat.add_le_add card_image_le card_image_le
      _ = 2 * Ymax := by rw [Nat.card_Icc]; omega
  let Mset : Finset ℤ := {0} ∪ (Ndiv.divisors.image fun d : ℕ => (d : ℤ)) ∪
      (Ndiv.divisors.image fun d : ℕ => -(d : ℤ))
  have hMcard : Mset.card ≤ 1 + 2 * Ndiv.divisors.card := by
    calc
      Mset.card ≤ ({0} ∪ Ndiv.divisors.image (fun d : ℕ => (d : ℤ))).card +
          (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := card_union_le _ _
      _ ≤ (({0} : Finset ℤ).card + (Ndiv.divisors.image fun d : ℕ => (d : ℤ)).card) +
          (Ndiv.divisors.image fun d : ℕ => -(d : ℤ)).card := Nat.add_le_add_right (card_union_le _ _) _
      _ ≤ 1 + Ndiv.divisors.card + Ndiv.divisors.card := by
          have h1 : ({0} : Finset ℤ).card = 1 := card_singleton 0
          have h2 := card_image_le (f := fun d : ℕ => (d : ℤ)) (s := Ndiv.divisors)
          have h3 := card_image_le (f := fun d : ℕ => -(d : ℤ)) (s := Ndiv.divisors)
          omega
      _ = 1 + 2 * Ndiv.divisors.card := by ring
  let Rval (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ :=
    c4 * (t.2.1 : ℤ) ^ 3 + c3 * (t.2.1 : ℤ) ^ 2 * (t.2.2 : ℤ) +
    c2 * (t.2.1 : ℤ) * (t.2.2 : ℤ) ^ 2 + c1 * (t.2.2 : ℤ) ^ 3
  have hRmem : ∀ t ∈ T1, Rval t ∈ Mset := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have htd := hT htT
    rcases mem_filter.mp htd with ⟨hm, hcop, heq_quad⟩
    have ha_pos : 1 ≤ t.1.1 := (mem_Icc.mp (mem_product.mp (mem_product.mp hm).1).1).1
    have hquadZ : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 - (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 = (h : ℤ) := by
      have : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 = (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 + (h : ℤ) := by
        exact_mod_cast heq_quad
      linarith
    have hlin := heq t htT
    let L1 : ℤ := c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)
    let L2 : ℤ := -(c2 * (t.2.1 : ℤ) + c1 * (t.2.2 : ℤ))
    have haR : (t.1.1 : ℤ) * Rval t = (h : ℤ) * L1 := by
      dsimp [Rval, L1]
      linear_combination (c4 * (t.2.1 : ℤ) + c3 * (t.2.2 : ℤ)) * hquadZ + (t.2.2 : ℤ) ^ 2 * hlin
    have haL : (t.1.1 : ℤ) * L2 = (t.1.2 : ℤ) * L1 := by
      dsimp [L1, L2]; linarith
    by_cases hR0 : Rval t = 0
    · rw [hR0]; exact mem_union_left _ (mem_union_left _ (mem_singleton_self 0))
    · have hL1_ne : L1 ≠ 0 := by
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
          have := Int.natCast_dvd.mp hd1
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
        have hd2N : g ∣ Dc.natAbs * t.2.2 := by
          have := Int.natCast_dvd.mp hd2
          rwa [Int.natAbs_mul, Int.natAbs_natCast] at this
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
      have hR_dvd_hg : Rval t ∣ (h : ℤ) * (g : ℤ) := by
        refine ⟨k, ?_⟩
        have : l1 * (Rval t * k) = l1 * ((h : ℤ) * (g : ℤ)) := by
          calc
            l1 * (Rval t * k) = (l1 * k) * Rval t := by ring
            _ = (t.1.1 : ℤ) * Rval t := by rw [← hk]
            _ = (h : ℤ) * L1 := haR
            _ = (h : ℤ) * ((g : ℤ) * l1) := by rw [← hl1_mul]
            _ = l1 * ((h : ℤ) * (g : ℤ)) := by ring
        exact (mul_left_cancel₀ hl1_ne this).symm
      have hR_dvd_N : (Rval t).natAbs ∣ Ndiv := by
        have h1 : (Rval t).natAbs ∣ h * g := by
          have := Int.natAbs_dvd_natAbs.mpr hR_dvd_hg
          rwa [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_natCast] at this
        exact dvd_trans h1 (Nat.mul_dvd_mul_left h hg_dvd_Dc)
      have hmem_div : (Rval t).natAbs ∈ Ndiv.divisors :=
        Nat.mem_divisors.mpr ⟨hR_dvd_N, by omega⟩
      rcases Int.natAbs_eq (Rval t) with hpos | hneg
      · refine mem_union_left _ (mem_union_right _ (mem_image.mpr ⟨(Rval t).natAbs, hmem_div, hpos.symm⟩))
      · refine mem_union_right _ (mem_image.mpr ⟨(Rval t).natAbs, hmem_div, by linarith⟩)
  have hsub_T1 : T1 ⊆ (Yset ×ˢ Mset).biUnion fun ym =>
      T1.filter fun t => q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) = ym.1 ∧ Rval t = ym.2 := by
    intro t ht
    have htT := (mem_filter.mp ht).1
    have hy0 := (mem_filter.mp ht).2
    have hyb := hy_bound t htT
    have hy_mem : q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) ∈ Yset :=
      mem_filter.mpr ⟨mem_Icc.mpr (abs_le.mp hyb), hy0⟩
    exact mem_biUnion.mpr ⟨(q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ), Rval t),
      mem_product.mpr ⟨hy_mem, hRmem t ht⟩, mem_filter.mpr ⟨ht, rfl, rfl⟩⟩
  have hT1_le : T1.card ≤ 6 * Ymax * (1 + 2 * Ndiv.divisors.card) := by
    calc
      T1.card ≤ ((Yset ×ˢ Mset).biUnion fun ym =>
          T1.filter fun t => q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) = ym.1 ∧ Rval t = ym.2).card :=
        card_le_card hsub_T1
      _ ≤ ∑ ym ∈ Yset ×ˢ Mset,
          (T1.filter fun t => q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) = ym.1 ∧ Rval t = ym.2).card :=
        card_biUnion_le
      _ ≤ ∑ _ym ∈ Yset ×ˢ Mset, 3 := by
        apply sum_le_sum
        intro ym hym
        set F := T1.filter fun t => q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) = ym.1 ∧ Rval t = ym.2
        have hy_ne : ym.1 ≠ 0 := (mem_filter.mp (mem_product.mp hym).1).2
        let xof (t : (ℕ × ℕ) × (ℕ × ℕ)) : ℤ := v1 * (t.2.1 : ℤ) - u1 * (t.2.2 : ℤ)
        have hinj : Set.InjOn xof F := by
          intro t1 ht1 t2 ht2 hxeq
          have hy1 := (mem_filter.mp ht1).2.1
          have hy2 := (mem_filter.mp ht2).2.1
          have hu12 : (t1.2.1 : ℤ) = (t2.2.1 : ℤ) := by
            have hstep : (q * v1 - p * u1) * ((t1.2.1 : ℤ) - (t2.2.1 : ℤ)) = 0 := by
              linear_combination q * hxeq - u1 * (hy2 - hy1)
            rw [hdet_e, one_mul] at hstep; linarith
          have hv12 : (t1.2.2 : ℤ) = (t2.2.2 : ℤ) := by
            have hstep : (q * v1 - p * u1) * ((t1.2.2 : ℤ) - (t2.2.2 : ℤ)) = 0 := by
              linear_combination p * hxeq - v1 * (hy2 - hy1)
            rw [hdet_e, one_mul] at hstep; linarith
          have huN : t1.2.1 = t2.2.1 := by exact_mod_cast hu12
          have hvN : t1.2.2 = t2.2.2 := by exact_mod_cast hv12
          exact diagSet_unique_ab hUV2 (hT (mem_filter.mp (mem_filter.mp ht1).1).1)
            (hT (mem_filter.mp (mem_filter.mp ht2).1).1) huN hvN
        have hF_eq : F.card = (F.image xof).card := (Finset.card_image_of_injOn hinj).symm
        rw [hF_eq]
        apply card_cubic_roots_le_three (a := A3) (b := A2 * ym.1) (c := A1 * ym.1 ^ 2) (d := A0 * ym.1 ^ 3 - ym.2)
        · rcases hnoncube with h3 | h2 | h1
          · exact Or.inl h3
          · exact Or.inr (Or.inl (mul_ne_zero h2 hy_ne))
          · exact Or.inr (Or.inr (mul_ne_zero h1 (pow_ne_zero 2 hy_ne)))
        · intro x hx
          rcases mem_image.mp hx with ⟨t, htF, rfl⟩
          have hy_eq := (mem_filter.mp htF).2.1
          have hR_eq := (mem_filter.mp htF).2.2
          have hu_rep' : (t.2.1 : ℤ) = xof t * q + ym.1 * u1 := by
            dsimp [xof]; rw [← hy_eq]
            have : (q * v1 - p * u1) * (t.2.1 : ℤ) = (t.2.1 : ℤ) := by rw [hdet_e, one_mul]
            linarith
          have hv_rep' : (t.2.2 : ℤ) = xof t * p + ym.1 * v1 := by
            dsimp [xof]; rw [← hy_eq]
            have : (q * v1 - p * u1) * (t.2.2 : ℤ) = (t.2.2 : ℤ) := by rw [hdet_e, one_mul]
            linarith
          have hpoly : Rval t = A3 * (xof t) ^ 3 + (A2 * ym.1) * (xof t) ^ 2 +
              (A1 * ym.1 ^ 2) * (xof t) + A0 * ym.1 ^ 3 := by
            dsimp [Rval, A3, A2, A1, A0]
            rw [hu_rep', hv_rep']
            ring
          linarith
      _ = (Yset ×ˢ Mset).card * 3 := by rw [sum_const, smul_eq_mul, mul_comm]
      _ = Yset.card * Mset.card * 3 := by rw [card_product]
      _ ≤ (2 * Ymax) * (1 + 2 * Ndiv.divisors.card) * 3 :=
          Nat.mul_le_mul_right 3 (Nat.mul_le_mul hYcard hMcard)
      _ = 6 * Ymax * (1 + 2 * Ndiv.divisors.card) := by ring
  omega

/-! Section 5b: Case 3 (perfect cube R(u, v) = A0 * (q * v - p * u)^3) -/

private lemma cube_coeff_extract {c1 c2 c3 c4 A0 q p u1 v1 : ℤ}
    (hdet_e : q * v1 - p * u1 = 1)
    (hA3 : c4 * q ^ 3 + c3 * q ^ 2 * p + c2 * q * p ^ 2 + c1 * p ^ 3 = 0)
    (hA2 : 3 * c4 * q ^ 2 * u1 + c3 * (2 * q * p * u1 + q ^ 2 * v1) +
           c2 * (p ^ 2 * u1 + 2 * q * p * v1) + 3 * c1 * p ^ 2 * v1 = 0)
    (hA1 : 3 * c4 * q * u1 ^ 2 + c3 * (p * u1 ^ 2 + 2 * q * u1 * v1) +
           c2 * (2 * p * u1 * v1 + q * v1 ^ 2) + 3 * c1 * p * v1 ^ 2 = 0)
    (hA0 : c4 * u1 ^ 3 + c3 * u1 ^ 2 * v1 + c2 * u1 * v1 ^ 2 + c1 * v1 ^ 3 = A0) :
    c4 = -A0 * p ^ 3 ∧ c3 = 3 * A0 * p ^ 2 * q ∧ c2 = -3 * A0 * p * q ^ 2 ∧ c1 = A0 * q ^ 3 := by
  have hid : ∀ u v : ℤ, c4 * u ^ 3 + c3 * u ^ 2 * v + c2 * u * v ^ 2 + c1 * v ^ 3 =
      A0 * (q * v - p * u) ^ 3 := by
    intro u v
    set x := v1 * u - u1 * v
    set y := q * v - p * u
    have hu : u = x * q + y * u1 := by
      have : (q * v1 - p * u1) * u = u := by rw [hdet_e, one_mul]
      dsimp [x, y]; linarith
    have hv : v = x * p + y * v1 := by
      have : (q * v1 - p * u1) * v = v := by rw [hdet_e, one_mul]
      dsimp [x, y]; linarith
    rw [hu, hv]
    linear_combination x ^ 3 * hA3 + x ^ 2 * y * hA2 + x * y ^ 2 * hA1 + y ^ 3 * hA0
  have e1 := hid 1 0
  have e2 := hid 0 1
  have e3 := hid 1 1
  have e4 := hid 1 (-1)
  have hc4 : c4 = -A0 * p ^ 3 := by linear_combination e1
  have hc1 : c1 = A0 * q ^ 3 := by linear_combination e2
  have hc3 : c3 = 3 * A0 * p ^ 2 * q := by
    have : 2 * c3 = 2 * (3 * A0 * p ^ 2 * q) := by linear_combination e3 - e4 - 2 * hc1
    omega
  have hc2 : c2 = -3 * A0 * p * q ^ 2 := by
    have : 2 * c2 = 2 * (-3 * A0 * p * q ^ 2) := by linear_combination e3 + e4 - 2 * hc4
    omega
  exact ⟨hc4, hc3, hc2, hc1⟩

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
    (hU_lo : X ^ 28 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 39)
    (hV_lo : X ^ 28 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 39) :
    ∀ t ∈ diagSet X U V h,
      |(vecOf t).1| ≤ 2 * (X : ℤ) ∧ |(vecOf t).2.1| ≤ 2 * (X : ℤ) ∧
      |(vecOf t).2.2.1| ≤ 2 * (X : ℤ) ∧ |(vecOf t).2.2.2| ≤ 2 * (X : ℤ) := by
  have hV_le_U2 : V ≤ U ^ 2 := by
    have h100 : V ^ 100 ≤ (U ^ 2) ^ 100 := by
      calc
        V ^ 100 ≤ X ^ 39 := hV_hi
        _ ≤ X ^ 56 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 28) ^ 2 := by rw [← pow_mul]
        _ ≤ (U ^ 100) ^ 2 := Nat.pow_le_pow_left hU_lo 2
        _ = (U ^ 2) ^ 100 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 100 ≠ 0)).mp h100
  have hU_le_V2 : U ≤ V ^ 2 := by
    have h100 : U ^ 100 ≤ (V ^ 2) ^ 100 := by
      calc
        U ^ 100 ≤ X ^ 39 := hU_hi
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

private lemma patch_other_bound {X U V h M Q Ymax idx : ℕ}
    (hX1 : 1 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M) (hQ10 : 10 ≤ Q)
    (hh6000 : h ^ 6000 ≤ X) (hUV2 : X ≤ (U * V) ^ 2) (hUV_lt_X : U * V ≤ X) (hU8h : 8 * h ≤ U ^ 2)
    (hU_lo : X ^ 28 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 39)
    (hV_lo : X ^ 28 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 39)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    (hQ_sq_le : Q ^ 2 * (3 * U) ≤ 2 * M * V) (hQ_sq_gt : 2 * M * V < 12 * Q ^ 2 * U)
    (hYmax_sq : 60 * (U : ℝ) * (V : ℝ) / (M : ℝ) ≤ (Ymax : ℝ) ^ 2)
    (S_other : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_other : ∀ t ∈ S_other, t ∈ diagSet X U V h ∧ ¬ isCase3 U V h Q t) :
    ∃ N_idx : ℕ, 1 ≤ N_idx ∧ N_idx ≤ 4608 * h * X ^ 6 ∧
      ((S_other ∩ patchSet X U V h M idx).card : ℕ) ≤
        max (1 + h ^ 3) (1 + 6 * Ymax * (1 + 2 * N_idx.divisors.card)) := by
  classical
  have hUR : (0 : ℝ) < (U : ℝ) := by exact_mod_cast (show 0 < U by omega)
  have hVR : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (show 0 < V by omega)
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
  have hWI_pos : 0 < patchW U V M := by dsimp [patchW]; positivity
  have h1hX6 : 1 ≤ 4608 * h * X ^ 6 := by
    have : 0 < 4608 * h * X ^ 6 := by positivity
    omega
  set T := S_other ∩ patchSet X U V h M idx
  have hT_sub_p : T ⊆ patchSet X U V h M idx := inter_subset_right
  have hT_sub_d : T ⊆ diagSet X U V h := fun t ht => (hS_other t (mem_inter.mp ht).1).1
  by_cases hT1 : T.card ≤ 1
  · exact ⟨1, le_rfl, h1hX6, le_trans hT1 (le_max_of_le_left (by omega))⟩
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
        have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp (hT_sub_d hs1)).1).2).1).1
        omega
      have hv : s1.2.2 = s2.2.2 := by
        rw [← hu] at hcrossN
        exact Nat.eq_of_mul_eq_mul_left hu_pos hcrossN.symm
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
      exact ⟨1, le_rfl, h1hX6, le_trans hle (le_max_left _ _)⟩
    · have hdelta_ne : c2 * c3 - c1 * c4 ≠ 0 := sub_ne_zero.mpr hdelta0
      obtain ⟨q, p, hp_lo, hp_hi, hcop_qp, happrox⟩ := exists_primitive_dirichlet (patchT0 U V M idx) Q (by omega)
      let v1 : ℤ := Int.gcdA q p
      let u1 : ℤ := -Int.gcdB q p
      have hdet_e : q * v1 - p * u1 = 1 := by
        have hbez := Int.gcd_eq_gcd_ab q p
        rw [hcop_qp] at hbez
        dsimp [v1, u1]
        push_cast at hbez
        linear_combination -hbez
      have hy_bd : ∀ t ∈ T, |q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ)| ≤ (Ymax : ℤ) := by
        intro t ht
        have htp := hT_sub_p ht
        dsimp [patchSet] at htp
        rcases mem_filter.mp htp with ⟨htd, hr_lo, hr_hi⟩
        have hv_hi : (t.2.2 : ℝ) < 2 * (V : ℝ) := by
          exact_mod_cast (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp htd).1).2).2).2
        have hv_pos : (0 : ℝ) < (t.2.2 : ℝ) := by
          have := (mem_Ico.mp (mem_product.mp (mem_product.mp (mem_filter.mp htd).1).2).2).1
          exact_mod_cast (show 0 < t.2.2 by omega)
        have hu_err : |(t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ)| ≤ 3 * (U : ℝ) / (M : ℝ) := by
          have h1 : 0 ≤ (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx := by linarith only [hr_lo]
          have h2 : (t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx ≤ patchW U V M := by linarith only [hr_hi]
          have h3 : (t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ) =
              ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ) := by field_simp [hv_pos.ne']
          rw [h3, abs_of_nonneg (mul_nonneg h1 hv_pos.le)]
          calc
            ((t.2.1 : ℝ) / (t.2.2 : ℝ) - patchT0 U V M idx) * (t.2.2 : ℝ)
              ≤ patchW U V M * (2 * (V : ℝ)) := mul_le_mul h2 (le_of_lt hv_hi) hv_pos.le hWI_pos.le
            _ = 3 * (U : ℝ) / (M : ℝ) := by dsimp [patchW]; field_simp [hMR.ne', hVR.ne']
        have hpR_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
        have hpR_le : (p : ℝ) ≤ (Q : ℝ) := by exact_mod_cast hp_hi
        have hQR_pos : (0 : ℝ) < (Q : ℝ) := by exact_mod_cast (show 0 < Q by omega)
        have hyR : |((q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) : ℤ) : ℝ)| ≤ (Ymax : ℝ) := by
          have hrew : ((q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) : ℤ) : ℝ) =
              ((q : ℝ) - patchT0 U V M idx * (p : ℝ)) * (t.2.2 : ℝ) -
              (p : ℝ) * ((t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ)) := by
            push_cast; ring
          rw [hrew]
          have htri := abs_sub (((q : ℝ) - patchT0 U V M idx * (p : ℝ)) * (t.2.2 : ℝ))
            ((p : ℝ) * ((t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ)))
          have ht1 : |((q : ℝ) - patchT0 U V M idx * (p : ℝ)) * (t.2.2 : ℝ)| ≤ 2 * (V : ℝ) / (Q : ℝ) := by
            rw [abs_mul, abs_of_pos hv_pos]
            have hmul := mul_le_mul happrox (le_of_lt hv_hi) hv_pos.le (by positivity)
            linarith only [hmul, show 1 / (Q : ℝ) * (2 * (V : ℝ)) = 2 * (V : ℝ) / (Q : ℝ) by ring]
          have ht2 : |(p : ℝ) * ((t.2.1 : ℝ) - patchT0 U V M idx * (t.2.2 : ℝ))| ≤ 3 * (U : ℝ) * (Q : ℝ) / (M : ℝ) := by
            rw [abs_mul, abs_of_pos hpR_pos]
            have hmul := mul_le_mul hpR_le hu_err (abs_nonneg _) hQR_pos.le
            linarith only [hmul, show (Q : ℝ) * (3 * (U : ℝ) / (M : ℝ)) = 3 * (U : ℝ) * (Q : ℝ) / (M : ℝ) by ring]
          have hsum_sq : (2 * (V : ℝ) / (Q : ℝ) + 3 * (U : ℝ) * (Q : ℝ) / (M : ℝ)) ^ 2 ≤ (Ymax : ℝ) ^ 2 := by
            have hQsq1 : (Q : ℝ) ^ 2 * (3 * (U : ℝ)) ≤ 2 * (M : ℝ) * (V : ℝ) := by exact_mod_cast hQ_sq_le
            have hQsq2 : 2 * (M : ℝ) * (V : ℝ) ≤ 12 * (Q : ℝ) ^ 2 * (U : ℝ) := by exact_mod_cast le_of_lt hQ_sq_gt
            have ha2 : (2 * (V : ℝ) / (Q : ℝ)) ^ 2 ≤ 24 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by
              rw [div_pow, div_le_div_iff₀ (by positivity) hMR]
              have hmul := mul_le_mul_of_nonneg_left hQsq2 (show (0 : ℝ) ≤ 2 * (V : ℝ) by positivity)
              linarith only [hmul,
                show (2 * (V : ℝ)) ^ 2 * (M : ℝ) = 2 * (V : ℝ) * (2 * (M : ℝ) * (V : ℝ)) by ring,
                show 2 * (V : ℝ) * (12 * (Q : ℝ) ^ 2 * (U : ℝ)) = 24 * (U : ℝ) * (V : ℝ) * (Q : ℝ) ^ 2 by ring]
            have hb2 : (3 * (U : ℝ) * (Q : ℝ) / (M : ℝ)) ^ 2 ≤ 6 * (U : ℝ) * (V : ℝ) / (M : ℝ) := by
              rw [div_pow, div_le_div_iff₀ (by positivity) hMR]
              have hmul := mul_le_mul_of_nonneg_left hQsq1 (show (0 : ℝ) ≤ 3 * (U : ℝ) * (M : ℝ) by positivity)
              linarith only [hmul,
                show (3 * (U : ℝ) * (Q : ℝ)) ^ 2 * (M : ℝ) = 3 * (U : ℝ) * (M : ℝ) * ((Q : ℝ) ^ 2 * (3 * (U : ℝ))) by ring,
                show 3 * (U : ℝ) * (M : ℝ) * (2 * (M : ℝ) * (V : ℝ)) = 6 * (U : ℝ) * (V : ℝ) * (M : ℝ) ^ 2 by ring]
            have hab : (2 * (V : ℝ) / (Q : ℝ) + 3 * (U : ℝ) * (Q : ℝ) / (M : ℝ)) ^ 2 ≤
                2 * (2 * (V : ℝ) / (Q : ℝ)) ^ 2 + 2 * (3 * (U : ℝ) * (Q : ℝ) / (M : ℝ)) ^ 2 := by
              nlinarith only [sq_nonneg (2 * (V : ℝ) / (Q : ℝ) - 3 * (U : ℝ) * (Q : ℝ) / (M : ℝ))]
            linarith only [hab, ha2, hb2, hYmax_sq,
              show 2 * (24 * (U : ℝ) * (V : ℝ) / (M : ℝ)) + 2 * (6 * (U : ℝ) * (V : ℝ) / (M : ℝ)) =
                   60 * (U : ℝ) * (V : ℝ) / (M : ℝ) by ring]
          have hsum_le : 2 * (V : ℝ) / (Q : ℝ) + 3 * (U : ℝ) * (Q : ℝ) / (M : ℝ) ≤ (Ymax : ℝ) :=
            (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 2 ≠ 0)).mp hsum_sq
          linarith only [htri, ht1, ht2, hsum_le]
        exact_mod_cast hyR
      let A3 := c4 * q ^ 3 + c3 * q ^ 2 * p + c2 * q * p ^ 2 + c1 * p ^ 3
      let A2 := 3 * c4 * q ^ 2 * u1 + c3 * (2 * q * p * u1 + q ^ 2 * v1) +
                c2 * (p ^ 2 * u1 + 2 * q * p * v1) + 3 * c1 * p ^ 2 * v1
      let A1 := 3 * c4 * q * u1 ^ 2 + c3 * (p * u1 ^ 2 + 2 * q * u1 * v1) +
                c2 * (2 * p * u1 * v1 + q * v1 ^ 2) + 3 * c1 * p * v1 ^ 2
      let A0 := c4 * u1 ^ 3 + c3 * u1 ^ 2 * v1 + c2 * u1 * v1 ^ 2 + c1 * v1 ^ 3
      by_cases hnoncube : A3 ≠ 0 ∨ A2 ≠ 0 ∨ A1 ≠ 0
      · have hle := case2_bound hh1 hUV2 T hT_sub_d hdet_e hdelta_ne hnoncube hy_bd hcortho
        set N_idx := h * (c2 * c3 - c1 * c4).natAbs
        have hN_pos : 1 ≤ N_idx := by
          have h1 : 1 ≤ (c2 * c3 - c1 * c4).natAbs := Int.natAbs_pos.mpr hdelta_ne
          exact Nat.mul_pos hh1 h1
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
            have : ((c2 * c3 - c1 * c4).natAbs : ℤ) ≤ 4608 * (X : ℤ) ^ 6 := by
              rw [← Int.abs_eq_natAbs]; exact hDc_le
            exact_mod_cast this
          dsimp [N_idx]
          have hmul := Nat.mul_le_mul_left h hnat
          linarith only [hmul, show h * (4608 * X ^ 6) = 4608 * h * X ^ 6 by ring]
        exact ⟨N_idx, hN_pos, hN_hi, le_trans hle (le_max_right _ _)⟩
      · push_neg at hnoncube
        have hcoeff := cube_coeff_extract hdet_e hnoncube.1 hnoncube.2.1 hnoncube.2.2 (rfl : _ = A0)
        have hA0_ne : A0 ≠ 0 := by
          intro h0
          rw [h0] at hcoeff
          rcases hcne with h | h | h | h
          · apply h; linarith only [hcoeff.2.2.2]
          · apply h; linarith only [hcoeff.2.2.1]
          · apply h; linarith only [hcoeff.2.1]
          · apply h; linarith only [hcoeff.1]
        have hd0_all : ∀ t ∈ T, q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) = 0 := by
          intro t ht
          by_contra hd_ne
          have hnot3 : ¬ isCase3 U V h Q t := (hS_other t (mem_inter.mp ht).1).2
          apply hnot3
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
            have : (t.1.1 : ℤ) * (t.2.1 : ℤ) ^ 2 = (t.1.2 : ℤ) * (t.2.2 : ℤ) ^ 2 + (h : ℤ) := by
              exact_mod_cast heq_quad
            linarith only [this]
          have hlin0 : q ^ 3 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) - 3 * p * q ^ 2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
              3 * p ^ 2 * q * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) - p ^ 3 * ((t.1.2 : ℤ) * (t.2.1 : ℤ)) = 0 := by
            have hlin := hcortho t ht
            dsimp [vecOf] at hlin
            rw [hcoeff.1, hcoeff.2.1, hcoeff.2.2.1, hcoeff.2.2.2] at hlin
            have hfac : A0 * (q ^ 3 * ((t.1.1 : ℤ) * (t.2.2 : ℤ)) - 3 * p * q ^ 2 * ((t.1.1 : ℤ) * (t.2.1 : ℤ)) +
                3 * p ^ 2 * q * ((t.1.2 : ℤ) * (t.2.2 : ℤ)) - p ^ 3 * ((t.1.2 : ℤ) * (t.2.1 : ℤ))) = 0 := by
              rw [← hlin]; ring
            exact (mul_eq_zero.mp hfac).resolve_left hA0_ne
          have heq_a : (t.1.1 : ℤ) * (q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ)) ^ 3 =
              (h : ℤ) * p ^ 2 * (3 * q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ)) := by
            linear_combination (p ^ 2 * (3 * q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ))) * hquadZ
              + (t.2.2 : ℤ) ^ 2 * hlin0
          have heq_b : (t.1.2 : ℤ) * (q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ)) ^ 3 =
              (h : ℤ) * q ^ 2 * (3 * p * (t.2.1 : ℤ) - q * (t.2.2 : ℤ)) := by
            linear_combination (q ^ 2 * (3 * p * (t.2.1 : ℤ) - q * (t.2.2 : ℤ))) * hquadZ
              + (t.2.1 : ℤ) ^ 2 * hlin0
          have h8hu : 8 * h ≤ t.2.1 ^ 2 := le_trans hU8h (Nat.pow_le_pow_left hu_lo 2)
          obtain ⟨hq_pos, hd_pos, hlow, hhigh, hd_le_pu⟩ :=
            case3_pos_and_bounds ha_pos hb_pos (by omega) (by omega) hh1 hp_lo h8hu hd_ne heq_a heq_b
          set pN : ℕ := p.toNat
          set qN : ℕ := q.toNat
          set dN : ℕ := (q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ)).toNat
          have hpN_eq : (pN : ℤ) = p := Int.toNat_of_nonneg (by omega)
          have hqN_eq : (qN : ℤ) = q := Int.toNat_of_nonneg (by omega)
          have hdN_eq : (dN : ℤ) = q * (t.2.2 : ℤ) - p * (t.2.1 : ℤ) := Int.toNat_of_nonneg (by omega)
          have hpN1 : 1 ≤ pN := by omega
          have hqN1 : 1 ≤ qN := by omega
          have hdN1 : 1 ≤ dN := by omega
          have hcop_qpN : Nat.Coprime qN pN := by
            rw [Nat.Coprime]
            have h1 := hcop_qp
            rw [← hqN_eq, ← hpN_eq, Int.gcd_natCast_natCast] at h1
            exact h1
          have heq_aN : t.1.1 * dN ^ 3 = h * pN ^ 2 * (2 * qN * t.2.2 + dN) := by
            have hZ : (t.1.1 : ℤ) * (dN : ℤ) ^ 3 = (h : ℤ) * (pN : ℤ) ^ 2 * (2 * (qN : ℤ) * (t.2.2 : ℤ) + (dN : ℤ)) := by
              rw [hdN_eq, hpN_eq, hqN_eq]; linarith only [heq_a]
            exact_mod_cast hZ
          have hdN_le : dN ≤ pN * t.2.1 := by
            have : (dN : ℤ) ≤ (pN : ℤ) * (t.2.1 : ℤ) := by rw [hdN_eq, hpN_eq]; exact hd_le_pu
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
              rw [hsub, hdN_eq, hpN_eq, hqN_eq]; linarith only [heq_b]
            exact_mod_cast hZ
          have hd_dvd := case3_dvd_2hpq ha_pos hb_pos hh1 hpN1 hqN1 hdN1 hcop_uv hcop_qpN
            (by rw [hdN_eq, hpN_eq, hqN_eq]) heq_aN heq_bN hle2
          have hq_lo_N : U * pN < 6 * V * qN := by
            have h1 : (pN : ℤ) * (U : ℤ) ≤ (pN : ℤ) * (t.2.1 : ℤ) := by
              exact_mod_cast Nat.mul_le_mul_left pN hu_lo
            have h2 : (qN : ℤ) * (t.2.2 : ℤ) ≤ (qN : ℤ) * (2 * (V : ℤ)) := by
              exact_mod_cast Nat.mul_le_mul_left qN (le_of_lt hv_hi)
            have h3 : (pN : ℤ) * (t.2.1 : ℤ) < 3 * (qN : ℤ) * (t.2.2 : ℤ) := by rw [hpN_eq, hqN_eq]; exact hlow
            have h4 : (U : ℤ) * (pN : ℤ) < 6 * (V : ℤ) * (qN : ℤ) := by
              linarith only [h1, h2, h3,
                show (U : ℤ) * (pN : ℤ) = (pN : ℤ) * (U : ℤ) by ring,
                show 3 * ((qN : ℤ) * (2 * (V : ℤ))) = 6 * (V : ℤ) * (qN : ℤ) by ring]
            exact_mod_cast h4
          have hq_hi_N : V * qN < 6 * U * pN := by
            have h1 : (qN : ℤ) * (V : ℤ) ≤ (qN : ℤ) * (t.2.2 : ℤ) := by
              exact_mod_cast Nat.mul_le_mul_left qN hv_lo
            have h2 : (pN : ℤ) * (t.2.1 : ℤ) ≤ (pN : ℤ) * (2 * (U : ℤ)) := by
              exact_mod_cast Nat.mul_le_mul_left pN (le_of_lt hu_hi)
            have h3 : (qN : ℤ) * (t.2.2 : ℤ) < 3 * (pN : ℤ) * (t.2.1 : ℤ) := by rw [hpN_eq, hqN_eq]; exact hhigh
            have h4 : (V : ℤ) * (qN : ℤ) < 6 * (U : ℤ) * (pN : ℤ) := by
              linarith only [h1, h2, h3,
                show (V : ℤ) * (qN : ℤ) = (qN : ℤ) * (V : ℤ) by ring,
                show 3 * ((pN : ℤ) * (2 * (U : ℤ))) = 6 * (U : ℤ) * (pN : ℤ) by ring]
            exact_mod_cast h4
          have hq_le_box : qN ≤ 6 * U * Q / V + 1 := by
            have hpQ : pN ≤ Q := by omega
            have hmul : 6 * U * pN ≤ 6 * U * Q := Nat.mul_le_mul_left (6 * U) hpQ
            have hltQ : V * qN < 6 * U * Q := lt_of_lt_of_le hq_hi_N hmul
            have hdiv_le : qN ≤ (6 * U * Q) / V :=
              (Nat.le_div_iff_mul_le (by omega)).mpr (by linarith only [hltQ, show qN * V = V * qN by ring])
            omega
          have hpq_mem : (pN, qN) ∈ PQset U V Q := by
            dsimp [PQset]
            refine mem_filter.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hpN1, by omega⟩,
              mem_Icc.mpr ⟨hqN1, hq_le_box⟩⟩, hcop_qpN, hq_lo_N, hq_hi_N⟩
          have h2ne : 2 * h * pN * qN ≠ 0 := Nat.ne_of_gt (by positivity)
          exact ⟨(pN, qN), hpq_mem, dN, Nat.mem_divisors.mpr ⟨hd_dvd, h2ne⟩,
            by rw [hdN_eq, hpN_eq, hqN_eq], heq_aN, heq_bN, hdN_le⟩
        have hT_le1 : T.card ≤ 1 := by
          apply card_linear_uv_le_one (p := -p) (q := q) hUV2 T hT_sub_d
          · left; omega
          · intro t ht; linarith only [hd0_all t ht]
        exact ⟨1, le_rfl, h1hX6, le_trans hT_le1 (le_max_of_le_left (by omega))⟩

private lemma S_other_bound {Cdiv X U V h M Q Ymax : ℕ}
    (hCdiv1 : 1 ≤ Cdiv) (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hYmax_ge1 : 1 ≤ Ymax)
    (hh6000 : h ^ 6000 ≤ X)
    (hUV_lo : X ^ 309 ≤ (U * V) ^ 500) (hUV_hi : (U * V) ^ 1000 ≤ X ^ 691)
    (hM_hi : M ^ 3 * (U * V) ^ 2 ≤ 64000 * h * X ^ 3)
    (hYmax_le : (Ymax : ℝ) ^ 2 ≤ 240 * (U : ℝ) * (V : ℝ) / (M : ℝ) + 4)
    (S_other : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_sub : S_other ⊆ diagSet X U V h)
    (hpatch_other : ∀ idx ∈ range M,
      ∃ N_idx : ℕ, 1 ≤ N_idx ∧ N_idx ≤ 4608 * h * X ^ 6 ∧
        ((S_other ∩ patchSet X U V h M idx).card : ℕ) ≤
          max (1 + h ^ 3) (1 + 6 * Ymax * (1 + 2 * N_idx.divisors.card))) :
    (S_other.card : ℝ) ^ 12000 ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 := by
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
  have hτ0_6000 : (τ0 : ℝ) ^ 6000 ≤ (Cdiv : ℝ) * 4608 * (h : ℝ) * (X : ℝ) ^ 6 := by
    have h1 : τ0 ^ 6000 ≤ Cdiv * N0 := hdiv N0 hN0_pos
    have h2 : Cdiv * N0 ≤ Cdiv * (4608 * h * X ^ 6) := Nat.mul_le_mul_left Cdiv hN0_hi
    have h3 : (τ0 : ℝ) ^ 6000 ≤ ((Cdiv * (4608 * h * X ^ 6) : ℕ) : ℝ) := by exact_mod_cast le_trans h1 h2
    push_cast at h3; linarith only [h3]
  have hM_hiR : (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 ≤ 64000 * (h : ℝ) * (X : ℝ) ^ 3 := by
    exact_mod_cast hM_hi
  have hUV_loR : (X : ℝ) ^ 309 ≤ ((U : ℝ) * (V : ℝ)) ^ 500 := by exact_mod_cast hUV_lo
  have hUV_hiR : ((U : ℝ) * (V : ℝ)) ^ 1000 ≤ (X : ℝ) ^ 691 := by exact_mod_cast hUV_hi
  have hh6000R : (h : ℝ) ^ 6000 ≤ (X : ℝ) := by exact_mod_cast hh6000
  have hM1500 : (M : ℝ) ^ 1500 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 := by
    have h500 := pow_le_pow_left₀ (by positivity) hM_hiR 500
    have hUV1000 : (X : ℝ) ^ 618 ≤ (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
      calc
        (X : ℝ) ^ 618 = ((X : ℝ) ^ 309) ^ 2 := by rw [← pow_mul]
        _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 2 := pow_le_pow_left₀ (by positivity) hUV_loR 2
        _ = (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul, mul_comm]
    have h1 : (M : ℝ) ^ 1500 * (X : ℝ) ^ 618 ≤ (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 :=
      mul_le_mul_of_nonneg_left hUV1000 (by positivity)
    have h2 : (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 =
        ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
      rw [mul_pow ((M : ℝ) ^ 3), ← pow_mul (M : ℝ) 3 500]
    have h3 : (64000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 500 =
        (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 * (X : ℝ) ^ 618 := by
      rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
    have hcomb : (M : ℝ) ^ 1500 * (X : ℝ) ^ 618 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 * (X : ℝ) ^ 618 := by
      linarith only [h1, h2, h500, h3]
    exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (X : ℝ) ^ 618)
  rcases le_max_iff.mp hcard0 with hcase1 | hcase2
  · have hS1 : (S_other.card : ℝ) ≤ (M : ℝ) * (2 * (h : ℝ) ^ 3) := by
      have h1 : ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤ 1 + (h : ℝ) ^ 3 := by exact_mod_cast hcase1
      have h2 : (1 : ℝ) ≤ (h : ℝ) ^ 3 := one_le_pow₀ (by exact_mod_cast hh1)
      have h3 := mul_le_mul_of_nonneg_left (show ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤ 2 * (h : ℝ) ^ 3 by linarith only [h1, h2]) hMR.le
      linarith only [hS_le_M, h3]
    have hpow12000 : ((M : ℝ) * (2 * (h : ℝ) ^ 3)) ^ 12000 ≤
        (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 := by
      have hM12000 : (M : ℝ) ^ 12000 ≤ (64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056 := by
        calc
          (M : ℝ) ^ 12000 = ((M : ℝ) ^ 1500) ^ 8 := by rw [← pow_mul]
          _ ≤ ((64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882) ^ 8 := pow_le_pow_left₀ (by positivity) hM1500 8
          _ = (64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056 := by rw [mul_pow, ← pow_mul, ← pow_mul]
      have h2_12000 : (2 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000 ≤ (X : ℝ) ^ 2 := by
        have h64 : (64000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
        have h2X : (2 : ℝ) ^ 76000 ≤ (X : ℝ) ^ 2 := by
          have hnat : 2 ^ 76000 ≤ X ^ 2 :=
            le_trans (le_trans (two_pow_le_X0 76000 (by norm_num)) hXbig) (Nat.le_self_pow (by norm_num) X)
          have hR := (Nat.cast_le (α := ℝ)).mpr hnat
          push_cast at hR
          exact hR
        calc
          (2 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000
            ≤ (2 : ℝ) ^ 12000 * ((2 : ℝ) ^ 16) ^ 4000 :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) h64 4000) (pow_nonneg (by norm_num) 12000)
          _ = (2 : ℝ) ^ 76000 := by rw [← pow_mul, ← pow_add, show 12000 + 16 * 4000 = 76000 by norm_num]
          _ ≤ (X : ℝ) ^ 2 := h2X
      have hh40000 : (h : ℝ) ^ 40000 ≤ (X : ℝ) ^ 7 := by
        calc
          (h : ℝ) ^ 40000 ≤ (h : ℝ) ^ 42000 := pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num)
          _ = ((h : ℝ) ^ 6000) ^ 7 := by rw [← pow_mul]
          _ ≤ (X : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hh6000R 7
      have hC2 : (1 : ℝ) ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 := by
        have hC : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hCdiv1)
        linarith only [hC]
      calc
        ((M : ℝ) * (2 * (h : ℝ) ^ 3)) ^ 12000
          = (M : ℝ) ^ 12000 * ((2 : ℝ) ^ 12000 * (h : ℝ) ^ 36000) := by
              rw [mul_pow, mul_pow, ← pow_mul]
        _ ≤ ((64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056) * ((2 : ℝ) ^ 12000 * (h : ℝ) ^ 36000) :=
            mul_le_mul_of_nonneg_right hM12000 (by positivity)
        _ = ((2 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000) * (h : ℝ) ^ 40000 * (X : ℝ) ^ 7056 := by
            rw [mul_pow]
            have hh_add : (h : ℝ) ^ 4000 * (h : ℝ) ^ 36000 = (h : ℝ) ^ 40000 := by rw [← pow_add]
            calc
              (64000 : ℝ) ^ 4000 * (h : ℝ) ^ 4000 * (X : ℝ) ^ 7056 * ((2 : ℝ) ^ 12000 * (h : ℝ) ^ 36000)
                = ((2 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000) * ((h : ℝ) ^ 4000 * (h : ℝ) ^ 36000) * (X : ℝ) ^ 7056 := by
                  ac_rfl
              _ = ((2 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000) * (h : ℝ) ^ 40000 * (X : ℝ) ^ 7056 := by rw [hh_add]
        _ ≤ (X : ℝ) ^ 2 * (X : ℝ) ^ 7 * (X : ℝ) ^ 7056 :=
            mul_le_mul_of_nonneg_right (mul_le_mul h2_12000 hh40000 (by positivity) (by positivity)) (by positivity)
        _ = (X : ℝ) ^ 7065 := by rw [← pow_add, ← pow_add]
        _ ≤ (X : ℝ) ^ 7416 := pow_le_pow_right₀ hXR (by norm_num)
        _ ≤ ((400000 : ℝ) * (Cdiv : ℝ) ^ 2) * (X : ℝ) ^ 7416 :=
            le_mul_of_one_le_left (by positivity) hC2
    exact (pow_le_pow_left₀ (by positivity) hS1 12000).trans hpow12000
  · have hτ0_ge1 : 1 ≤ τ0 := by
      have : 1 ∈ N0.divisors := Nat.one_mem_divisors.mpr (by omega)
      exact Finset.card_pos.mpr ⟨1, this⟩
    have hS2 : (S_other.card : ℝ) ≤ 24 * ((M : ℝ) * (Ymax : ℝ)) * (τ0 : ℝ) := by
      have h1 : ((S_other ∩ patchSet X U V h M idx0).card : ℝ) ≤ 1 + 6 * (Ymax : ℝ) * (1 + 2 * (τ0 : ℝ)) := by
        exact_mod_cast hcase2
      have hY1 : (1 : ℝ) ≤ (Ymax : ℝ) := by exact_mod_cast hYmax_ge1
      have hT1 : (1 : ℝ) ≤ (τ0 : ℝ) := by exact_mod_cast hτ0_ge1
      have h2 : 1 + 6 * (Ymax : ℝ) * (1 + 2 * (τ0 : ℝ)) ≤ 24 * (Ymax : ℝ) * (τ0 : ℝ) := by
        nlinarith only [hY1, hT1]
      have h3 := mul_le_mul_of_nonneg_left (h1.trans h2) hMR.le
      linarith only [hS_le_M, h3]
    have hM_le_UV : (M : ℝ) ≤ (U : ℝ) * (V : ℝ) := by
      have h1500 : (M : ℝ) ^ 1500 ≤ ((U : ℝ) * (V : ℝ)) ^ 1500 := by
        have h64h : (64000 * (h : ℝ)) ^ 500 ≤ (X : ℝ) ^ 5 := by
          have h64 : (64000 : ℝ) ^ 500 ≤ (X : ℝ) ^ 2 := by
            have hnat : 64000 ^ 500 ≤ X ^ 2 := by
              have h6 : 64000 ≤ 2 ^ 16 := by norm_num
              calc
                64000 ^ 500 ≤ (2 ^ 16) ^ 500 := Nat.pow_le_pow_left h6 500
                _ = 2 ^ 8000 := by rw [← pow_mul, show 16 * 500 = 8000 by norm_num]
                _ ≤ X0 := two_pow_le_X0 _ (by norm_num)
                _ ≤ X := hXbig
                _ ≤ X ^ 2 := Nat.le_self_pow (by norm_num) X
            exact_mod_cast hnat
          have hh500 : (h : ℝ) ^ 500 ≤ (X : ℝ) ^ 3 := by
            have : (h : ℝ) ^ 500 ≤ (h : ℝ) ^ 6000 := pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num)
            exact this.trans (hh6000R.trans (le_self_pow₀ hXR (by norm_num)))
          rw [mul_pow]; exact (mul_le_mul h64 hh500 (by positivity) (by positivity)).trans_eq (by ring)
        calc
          (M : ℝ) ^ 1500 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 := hM1500
          _ ≤ (X : ℝ) ^ 5 * (X : ℝ) ^ 882 := mul_le_mul_of_nonneg_right h64h (by positivity)
          _ = (X : ℝ) ^ 887 := by rw [← pow_add]
          _ ≤ (X : ℝ) ^ 927 := pow_le_pow_right₀ hXR (by norm_num)
          _ = ((X : ℝ) ^ 309) ^ 3 := by rw [← pow_mul]
          _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 3 := pow_le_pow_left₀ (by positivity) hUV_loR 3
          _ = ((U : ℝ) * (V : ℝ)) ^ 1500 := by rw [← pow_mul]
      exact (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 1500 ≠ 0)).mp h1500
    have hMY_sq : ((M : ℝ) * (Ymax : ℝ)) ^ 2 ≤ 244 * ((M : ℝ) * ((U : ℝ) * (V : ℝ))) := by
      have h1 : (M : ℝ) ^ 2 * (Ymax : ℝ) ^ 2 ≤ (M : ℝ) ^ 2 * (240 * (U : ℝ) * (V : ℝ) / (M : ℝ) + 4) :=
        mul_le_mul_of_nonneg_left hYmax_le (by positivity)
      have h2 : (M : ℝ) ^ 2 * (240 * (U : ℝ) * (V : ℝ) / (M : ℝ) + 4) =
          240 * ((M : ℝ) * ((U : ℝ) * (V : ℝ))) + 4 * (M : ℝ) ^ 2 := by
        field_simp [hMR.ne']
      have h3 : (M : ℝ) ^ 2 ≤ (M : ℝ) * ((U : ℝ) * (V : ℝ)) := by
        have := mul_le_mul_of_nonneg_left hM_le_UV hMR.le
        linarith only [this, show (M : ℝ) * (M : ℝ) = (M : ℝ) ^ 2 by ring]
      rw [mul_pow]; linarith only [h1, h2, h3]
    have hMUV6000 : ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 6000 ≤
        (64000 * (h : ℝ)) ^ 2000 * (X : ℝ) ^ 7382 := by
      have h3 : ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3 ≤
          64000 * (h : ℝ) * (X : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) := by
        have hrew : ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3 =
            ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) * ((U : ℝ) * (V : ℝ)) := by ring
        rw [hrew]
        exact mul_le_mul_of_nonneg_right hM_hiR (by positivity)
      have hUV2000 : ((U : ℝ) * (V : ℝ)) ^ 2000 ≤ (X : ℝ) ^ 1382 := by
        calc
          ((U : ℝ) * (V : ℝ)) ^ 2000 = (((U : ℝ) * (V : ℝ)) ^ 1000) ^ 2 := by rw [← pow_mul]
          _ ≤ ((X : ℝ) ^ 691) ^ 2 := pow_le_pow_left₀ (by positivity) hUV_hiR 2
          _ = (X : ℝ) ^ 1382 := by rw [← pow_mul]
      calc
        ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 6000
          = (((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 3) ^ 2000 := by rw [← pow_mul]
        _ ≤ (64000 * (h : ℝ) * (X : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ))) ^ 2000 :=
            pow_le_pow_left₀ (by positivity) h3 2000
        _ = (64000 * (h : ℝ)) ^ 2000 * (X : ℝ) ^ 6000 * ((U : ℝ) * (V : ℝ)) ^ 2000 := by
            rw [mul_pow, mul_pow, ← pow_mul]
        _ ≤ (64000 * (h : ℝ)) ^ 2000 * (X : ℝ) ^ 6000 * (X : ℝ) ^ 1382 :=
            mul_le_mul_of_nonneg_left hUV2000 (by positivity)
        _ = (64000 * (h : ℝ)) ^ 2000 * (X : ℝ) ^ 7382 := by
            rw [mul_assoc, ← pow_add]
    have hτ12000 : (τ0 : ℝ) ^ 12000 ≤ (Cdiv : ℝ) ^ 2 * (4608 : ℝ) ^ 2 * (h : ℝ) ^ 2 * (X : ℝ) ^ 12 := by
      calc
        (τ0 : ℝ) ^ 12000 = ((τ0 : ℝ) ^ 6000) ^ 2 := by rw [← pow_mul]
        _ ≤ ((Cdiv : ℝ) * 4608 * (h : ℝ) * (X : ℝ) ^ 6) ^ 2 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) 6000) hτ0_6000 2
        _ = (Cdiv : ℝ) ^ 2 * (4608 : ℝ) ^ 2 * (h : ℝ) ^ 2 * (X : ℝ) ^ 12 := by ring
    have hconst_X : (24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * (64000 : ℝ) ^ 2000 * (4608 : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := by
      have h1 : (24 : ℝ) ≤ (2 : ℝ) ^ 5 := by norm_num
      have h2 : (244 : ℝ) ≤ (2 : ℝ) ^ 8 := by norm_num
      have h3 : (64000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have h4 : (4608 : ℝ) ≤ (2 : ℝ) ^ 13 := by norm_num
      have h2X : (2 : ℝ) ^ 140026 ≤ (X : ℝ) ^ 2 := by
        have hnat : 2 ^ 140026 ≤ X ^ 2 :=
          le_trans (two_pow_le_X0_sq 140026 (by norm_num)) (Nat.pow_le_pow_left hXbig 2)
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR
        exact hR
      have hp1 : (24 : ℝ) ^ 12000 ≤ ((2 : ℝ) ^ 5) ^ 12000 := pow_le_pow_left₀ (by norm_num) h1 12000
      have hp2 : (244 : ℝ) ^ 6000 ≤ ((2 : ℝ) ^ 8) ^ 6000 := pow_le_pow_left₀ (by norm_num) h2 6000
      have hp3 : (64000 : ℝ) ^ 2000 ≤ ((2 : ℝ) ^ 16) ^ 2000 := pow_le_pow_left₀ (by norm_num) h3 2000
      have hp4 : (4608 : ℝ) ^ 2 ≤ ((2 : ℝ) ^ 13) ^ 2 := pow_le_pow_left₀ (by norm_num) h4 2
      have hm1 := mul_le_mul hp1 hp2 (pow_nonneg (by norm_num) 6000) (pow_nonneg (by norm_num) 12000)
      have hm2 := mul_le_mul hm1 hp3 (pow_nonneg (by norm_num) 2000)
        (mul_nonneg (pow_nonneg (by norm_num) 12000) (pow_nonneg (by norm_num) 6000))
      have hm3 := mul_le_mul hm2 hp4 (pow_nonneg (by norm_num) 2)
        (mul_nonneg (mul_nonneg (pow_nonneg (by norm_num) 12000) (pow_nonneg (by norm_num) 6000)) (pow_nonneg (by norm_num) 2000))
      have heq : ((2 : ℝ) ^ 5) ^ 12000 * ((2 : ℝ) ^ 8) ^ 6000 * ((2 : ℝ) ^ 16) ^ 2000 * ((2 : ℝ) ^ 13) ^ 2 = (2 : ℝ) ^ 140026 := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul, ← pow_add, ← pow_add, ← pow_add,
            show 5 * 12000 + 8 * 6000 + 16 * 2000 + 13 * 2 = 140026 by norm_num]
      exact (hm3.trans_eq heq).trans h2X
    have hh2002 : (h : ℝ) ^ 2002 ≤ (X : ℝ) :=
      (pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num : 2002 ≤ 6000)).trans hh6000R
    calc
      (S_other.card : ℝ) ^ 12000
        ≤ (24 * ((M : ℝ) * (Ymax : ℝ)) * (τ0 : ℝ)) ^ 12000 := pow_le_pow_left₀ (by positivity) hS2 12000
      _ = (24 : ℝ) ^ 12000 * (((M : ℝ) * (Ymax : ℝ)) ^ 2) ^ 6000 * (τ0 : ℝ) ^ 12000 := by
          rw [mul_pow, mul_pow, ← pow_mul]
      _ ≤ (24 : ℝ) ^ 12000 * (244 * ((M : ℝ) * ((U : ℝ) * (V : ℝ)))) ^ 6000 * (τ0 : ℝ) ^ 12000 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hMY_sq 6000) (by positivity))
            (by positivity)
      _ = (24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * ((M : ℝ) * ((U : ℝ) * (V : ℝ))) ^ 6000 * (τ0 : ℝ) ^ 12000 := by
          rw [mul_pow]; simp only [mul_assoc]
      _ ≤ (24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * ((64000 * (h : ℝ)) ^ 2000 * (X : ℝ) ^ 7382) *
          ((Cdiv : ℝ) ^ 2 * (4608 : ℝ) ^ 2 * (h : ℝ) ^ 2 * (X : ℝ) ^ 12) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hMUV6000 (by positivity)) hτ12000 (by positivity) (by positivity)
      _ = ((24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * (64000 : ℝ) ^ 2000 * (4608 : ℝ) ^ 2) *
          (h : ℝ) ^ 2002 * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7394 := by
          rw [mul_pow]
          have hh_add : (h : ℝ) ^ 2000 * (h : ℝ) ^ 2 = (h : ℝ) ^ 2002 := by rw [← pow_add]
          have hX_add : (X : ℝ) ^ 7382 * (X : ℝ) ^ 12 = (X : ℝ) ^ 7394 := by rw [← pow_add]
          calc
            (24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * ((64000 : ℝ) ^ 2000 * (h : ℝ) ^ 2000 * (X : ℝ) ^ 7382) *
                ((Cdiv : ℝ) ^ 2 * (4608 : ℝ) ^ 2 * (h : ℝ) ^ 2 * (X : ℝ) ^ 12)
              = ((24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * (64000 : ℝ) ^ 2000 * (4608 : ℝ) ^ 2) *
                ((h : ℝ) ^ 2000 * (h : ℝ) ^ 2) * (Cdiv : ℝ) ^ 2 * ((X : ℝ) ^ 7382 * (X : ℝ) ^ 12) := by
                ac_rfl
            _ = ((24 : ℝ) ^ 12000 * (244 : ℝ) ^ 6000 * (64000 : ℝ) ^ 2000 * (4608 : ℝ) ^ 2) *
                (h : ℝ) ^ 2002 * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7394 := by rw [hh_add, hX_add]
      _ ≤ (X : ℝ) ^ 2 * (X : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7394 :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right (mul_le_mul hconst_X hh2002 (by positivity) (by positivity)) (by positivity))
            (by positivity)
      _ = (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7397 := by
          have hX_add : (X : ℝ) ^ 2 * (X : ℝ) * (X : ℝ) ^ 7394 = (X : ℝ) ^ 7397 := by
            rw [← pow_succ, ← pow_add]
          calc
            (X : ℝ) ^ 2 * (X : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7394
              = (Cdiv : ℝ) ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) * (X : ℝ) ^ 7394) := by
                ac_rfl
            _ = (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7397 := by rw [hX_add]
      _ ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 := by
          have h1 : (X : ℝ) ^ 7397 ≤ (X : ℝ) ^ 7416 := pow_le_pow_right₀ hXR (by norm_num)
          have h2 : (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7397 ≤ (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith only [h2, show (0 : ℝ) ≤ (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 by positivity]

private lemma S_case3_bound {Cdiv X U V h M Q : ℕ}
    (hCdiv1 : 1 ≤ Cdiv) (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N)
    (hXbig : X0 ≤ X) (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h) (hMpos : 0 < M)
    (hQ10 : 10 ≤ Q) (hQ_le_X : Q ≤ X) (hQ_sq_le : Q ^ 2 * (3 * U) ≤ 2 * M * V)
    (hlog6000 : (Nat.log 2 X + 1) ^ 6000 ≤ X) (hh6000 : h ^ 6000 ≤ X)
    (hUV2 : X ≤ (U * V) ^ 2) (hUV_lo : X ^ 309 ≤ (U * V) ^ 500)
    (hM_spec : 8000 * h * X ^ 3 < M ^ 3 * (U * V) ^ 2)
    (hM_hi : M ^ 3 * (U * V) ^ 2 ≤ 64000 * h * X ^ 3)
    (S_case3 : Finset ((ℕ × ℕ) × (ℕ × ℕ)))
    (hS_case3 : ∀ t ∈ S_case3, t ∈ diagSet X U V h ∧ isCase3 U V h Q t) :
    (S_case3.card : ℝ) ^ 12000 ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 := by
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
              apply sum_congr rfl
              intro pq hpq
              rcases mem_image.mp hpq with ⟨q, _, rfl⟩
              rfl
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
                _ ≤ X ^ 309 := Nat.le_self_pow (by norm_num) X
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
    have hM_hiR : (M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2 ≤ 64000 * (h : ℝ) * (X : ℝ) ^ 3 := by
      exact_mod_cast hM_hi
    have hUV_loR : (X : ℝ) ^ 309 ≤ ((U : ℝ) * (V : ℝ)) ^ 500 := by exact_mod_cast hUV_lo
    have hh6000R : (h : ℝ) ^ 6000 ≤ (X : ℝ) := by exact_mod_cast hh6000
    have hM1500 : (M : ℝ) ^ 1500 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 := by
      have h500 := pow_le_pow_left₀ (by positivity) hM_hiR 500
      have hUV1000 : (X : ℝ) ^ 618 ≤ (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
        calc
          (X : ℝ) ^ 618 = ((X : ℝ) ^ 309) ^ 2 := by rw [← pow_mul]
          _ ≤ (((U : ℝ) * (V : ℝ)) ^ 500) ^ 2 := pow_le_pow_left₀ (by positivity) hUV_loR 2
          _ = (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul, mul_comm]
      have h1 : (M : ℝ) ^ 1500 * (X : ℝ) ^ 618 ≤ (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 :=
        mul_le_mul_of_nonneg_left hUV1000 (by positivity)
      have h2 : (M : ℝ) ^ 1500 * (((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 =
          ((M : ℝ) ^ 3 * ((U : ℝ) * (V : ℝ)) ^ 2) ^ 500 := by
        rw [mul_pow ((M : ℝ) ^ 3), ← pow_mul (M : ℝ) 3 500]
      have h3 : (64000 * (h : ℝ) * (X : ℝ) ^ 3) ^ 500 =
          (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 * (X : ℝ) ^ 618 := by
        rw [mul_pow, ← pow_mul, mul_assoc, ← pow_add]
      have hcomb : (M : ℝ) ^ 1500 * (X : ℝ) ^ 618 ≤ (64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882 * (X : ℝ) ^ 618 := by
        linarith only [h1, h2, h500, h3]
      exact le_of_mul_le_mul_right hcomb (by positivity : (0 : ℝ) < (X : ℝ) ^ 618)
    have hM12000 : (M : ℝ) ^ 12000 ≤ (64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056 := by
      calc
        (M : ℝ) ^ 12000 = ((M : ℝ) ^ 1500) ^ 8 := by rw [← pow_mul]
        _ ≤ ((64000 * (h : ℝ)) ^ 500 * (X : ℝ) ^ 882) ^ 8 := pow_le_pow_left₀ (by positivity) hM1500 8
        _ = (64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056 := by rw [mul_pow, ← pow_mul, ← pow_mul]
    have hτ3_12000 : (τ3 : ℝ) ^ 12000 ≤ (Cdiv : ℝ) ^ 2 * 64 * (h : ℝ) ^ 2 * (M : ℝ) ^ 2 := by
      calc
        (τ3 : ℝ) ^ 12000 = ((τ3 : ℝ) ^ 6000) ^ 2 := by rw [← pow_mul]
        _ ≤ ((Cdiv : ℝ) * 8 * (h : ℝ) * (M : ℝ)) ^ 2 := pow_le_pow_left₀ (pow_nonneg (Nat.cast_nonneg _) 6000) hτ3_6000 2
        _ = (Cdiv : ℝ) ^ 2 * 64 * (h : ℝ) ^ 2 * (M : ℝ) ^ 2 := by ring
    have hM_le_X2 : (M : ℝ) ^ 2 ≤ (X : ℝ) ^ 2 := by
      have h1 : (M : ℝ) ^ 12000 ≤ (X : ℝ) ^ 12000 := by
        have h64h : (64000 * (h : ℝ)) ^ 4000 ≤ (X : ℝ) ^ 10 := by
          have ha : (64000 : ℝ) ^ 4000 ≤ (X : ℝ) ^ 5 := by
            have hnat : 64000 ^ 4000 ≤ X ^ 5 := by
              have h6 : 64000 ≤ 2 ^ 16 := by norm_num
              calc
                64000 ^ 4000 ≤ (2 ^ 16) ^ 4000 := Nat.pow_le_pow_left h6 4000
                _ = 2 ^ 64000 := by rw [← pow_mul, show 16 * 4000 = 64000 by norm_num]
                _ ≤ X0 := two_pow_le_X0 _ (by norm_num)
                _ ≤ X := hXbig
                _ ≤ X ^ 5 := Nat.le_self_pow (by norm_num) X
            exact_mod_cast hnat
          have hb : (h : ℝ) ^ 4000 ≤ (X : ℝ) ^ 5 :=
            ((pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num : 4000 ≤ 6000)).trans hh6000R).trans
              (le_self_pow₀ hXR (by norm_num))
          rw [mul_pow]; exact (mul_le_mul ha hb (by positivity) (by positivity)).trans_eq (by ring)
        calc
          (M : ℝ) ^ 12000 ≤ (64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056 := hM12000
          _ ≤ (X : ℝ) ^ 10 * (X : ℝ) ^ 7056 := mul_le_mul_of_nonneg_right h64h (by positivity)
          _ = (X : ℝ) ^ 7066 := by rw [← pow_add]
          _ ≤ (X : ℝ) ^ 12000 := pow_le_pow_right₀ hXR (by norm_num)
      have hMleX : (M : ℝ) ≤ (X : ℝ) := (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : 12000 ≠ 0)).mp h1
      exact pow_le_pow_left₀ (by positivity) hMleX 2
    have hconst3 : (61 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000 * 64 ≤ (X : ℝ) ^ 2 := by
      have h1 : (61 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      have h2 : (64000 : ℝ) ≤ (2 : ℝ) ^ 16 := by norm_num
      have h3 : (64 : ℝ) ≤ (2 : ℝ) ^ 6 := by norm_num
      have h2X : (2 : ℝ) ^ 136006 ≤ (X : ℝ) ^ 2 := by
        have hnat : 2 ^ 136006 ≤ X ^ 2 :=
          le_trans (two_pow_le_X0_sq 136006 (by norm_num)) (Nat.pow_le_pow_left hXbig 2)
        have hR := (Nat.cast_le (α := ℝ)).mpr hnat
        push_cast at hR
        exact hR
      have hp1 : (61 : ℝ) ^ 12000 ≤ ((2 : ℝ) ^ 6) ^ 12000 := pow_le_pow_left₀ (by norm_num) h1 12000
      have hp2 : (64000 : ℝ) ^ 4000 ≤ ((2 : ℝ) ^ 16) ^ 4000 := pow_le_pow_left₀ (by norm_num) h2 4000
      have hm1 := mul_le_mul hp1 hp2 (pow_nonneg (by norm_num) 4000) (pow_nonneg (by norm_num) 12000)
      have hm2 := mul_le_mul hm1 h3 (by norm_num)
        (mul_nonneg (pow_nonneg (by norm_num) 12000) (pow_nonneg (by norm_num) 4000))
      have heq : ((2 : ℝ) ^ 6) ^ 12000 * ((2 : ℝ) ^ 16) ^ 4000 * (2 : ℝ) ^ 6 = (2 : ℝ) ^ 136006 := by
        rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add, show 6 * 12000 + 16 * 4000 + 6 = 136006 by norm_num]
      exact (hm2.trans_eq heq).trans h2X
    have hh4002 : (h : ℝ) ^ 4002 ≤ (X : ℝ) :=
      (pow_le_pow_right₀ (by exact_mod_cast hh1) (by norm_num : 4002 ≤ 6000)).trans hh6000R
    calc
      (S_case3.card : ℝ) ^ 12000
        ≤ (61 * (τ3 : ℝ) * (M : ℝ)) ^ 12000 := pow_le_pow_left₀ (by positivity) hS3_simple 12000
      _ = (61 : ℝ) ^ 12000 * (τ3 : ℝ) ^ 12000 * (M : ℝ) ^ 12000 := by rw [mul_pow, mul_pow]
      _ ≤ (61 : ℝ) ^ 12000 * ((Cdiv : ℝ) ^ 2 * 64 * (h : ℝ) ^ 2 * (M : ℝ) ^ 2) *
          ((64000 * (h : ℝ)) ^ 4000 * (X : ℝ) ^ 7056) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hτ3_12000 (by positivity)) hM12000 (by positivity) (by positivity)
      _ = ((61 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000 * 64) * (h : ℝ) ^ 4002 * (Cdiv : ℝ) ^ 2 * (M : ℝ) ^ 2 * (X : ℝ) ^ 7056 := by
          rw [mul_pow]
          have hh_add : (h : ℝ) ^ 2 * (h : ℝ) ^ 4000 = (h : ℝ) ^ 4002 := by rw [← pow_add]
          calc
            (61 : ℝ) ^ 12000 * ((Cdiv : ℝ) ^ 2 * 64 * (h : ℝ) ^ 2 * (M : ℝ) ^ 2) *
                ((64000 : ℝ) ^ 4000 * (h : ℝ) ^ 4000 * (X : ℝ) ^ 7056)
              = ((61 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000 * 64) * ((h : ℝ) ^ 2 * (h : ℝ) ^ 4000) *
                (Cdiv : ℝ) ^ 2 * (M : ℝ) ^ 2 * (X : ℝ) ^ 7056 := by
                ac_rfl
            _ = ((61 : ℝ) ^ 12000 * (64000 : ℝ) ^ 4000 * 64) * (h : ℝ) ^ 4002 * (Cdiv : ℝ) ^ 2 * (M : ℝ) ^ 2 * (X : ℝ) ^ 7056 := by
                rw [hh_add]
      _ ≤ (X : ℝ) ^ 2 * (X : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 2 * (X : ℝ) ^ 7056 := by
          have h1 := mul_le_mul hconst3 hh4002 (by positivity) (by positivity)
          have h2 := mul_le_mul_of_nonneg_right h1 (show 0 ≤ (Cdiv : ℝ) ^ 2 by positivity)
          have h3 := mul_le_mul h2 hM_le_X2 (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right h3 (by positivity)
      _ = (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7061 := by
          have hX_add : (X : ℝ) ^ 2 * (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 7056 = (X : ℝ) ^ 7061 := by
            rw [← pow_succ, ← pow_add, ← pow_add]
          calc
            (X : ℝ) ^ 2 * (X : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 2 * (X : ℝ) ^ 7056
              = (Cdiv : ℝ) ^ 2 * ((X : ℝ) ^ 2 * (X : ℝ) * (X : ℝ) ^ 2 * (X : ℝ) ^ 7056) := by
                ac_rfl
            _ = (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7061 := by rw [hX_add]
      _ ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 := by
          have h1 : (X : ℝ) ^ 7061 ≤ (X : ℝ) ^ 7416 := pow_le_pow_right₀ hXR (by norm_num)
          have h2 : (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7061 ≤ (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 :=
            mul_le_mul_of_nonneg_left h1 (by positivity)
          linarith only [h2, show (0 : ℝ) ≤ (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 by positivity]

private lemma main_large_X {Cdiv : ℕ} (hCdiv1 : 1 ≤ Cdiv)
    (hdiv : ∀ N : ℕ, 1 ≤ N → N.divisors.card ^ 6000 ≤ Cdiv * N)
    {X U V h : ℕ} (hXbig : X0 ≤ X)
    (hU1 : 1 ≤ U) (hV1 : 1 ≤ V) (hh1 : 1 ≤ h)
    (hU_lo : X ^ 28 ≤ U ^ 100) (hU_hi : U ^ 100 ≤ X ^ 39)
    (hV_lo : X ^ 28 ≤ V ^ 100) (hV_hi : V ^ 100 ≤ X ^ 39)
    (hUV_lo : X ^ 309 ≤ (U * V) ^ 500) (hUV_hi : (U * V) ^ 1000 ≤ X ^ 691)
    (hh_log : h ≤ Nat.log 2 X) :
    ((diagSet X U V h).card : ℝ) ^ 12000 ≤
      ((2 : ℝ) ^ 12000 * (400000 : ℝ) * (Cdiv : ℝ) ^ 2) * (X : ℝ) ^ 7416 := by
  classical
  have hX1 : 1 ≤ X := le_trans one_le_X0 hXbig
  have hlog6000 : (Nat.log 2 X + 1) ^ 6000 ≤ X := log2_pow6000_le X hXbig
  have hh6000 : h ^ 6000 ≤ X := le_trans (Nat.pow_le_pow_left (by omega) 6000) hlog6000
  have hUV2 : X ≤ (U * V) ^ 2 := by
    have h1 : X ^ 500 ≤ ((U * V) ^ 2) ^ 500 := by
      calc
        X ^ 500 ≤ X ^ 618 := Nat.pow_le_pow_right hX1 (by norm_num)
        _ = (X ^ 309) ^ 2 := by rw [← pow_mul]
        _ ≤ ((U * V) ^ 500) ^ 2 := Nat.pow_le_pow_left hUV_lo 2
        _ = ((U * V) ^ 2) ^ 500 := by rw [← pow_mul, ← pow_mul, mul_comm]
    exact (Nat.pow_le_pow_iff_left (by norm_num : 500 ≠ 0)).mp h1
  have hUV_lt_X : U * V ≤ X := by
    have h1 : (U * V) ^ 1000 ≤ X ^ 1000 :=
      le_trans hUV_hi (Nat.pow_le_pow_right hX1 (by norm_num))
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
        8000 * h * X ^ 3 ≤ (8000 * h) ^ 3 * X ^ 3 :=
          Nat.mul_le_mul_right _ (Nat.le_self_pow (by norm_num) _)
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
  have hM_min : (M - 1) ^ 3 * (U * V) ^ 2 ≤ 8000 * h * X ^ 3 :=
    le_of_not_gt (Nat.find_min hexM (by omega))
  have hM_hi : M ^ 3 * (U * V) ^ 2 ≤ 64000 * h * X ^ 3 := by
    have h2m : M ≤ 2 * (M - 1) := by omega
    calc
      M ^ 3 * (U * V) ^ 2 ≤ (2 * (M - 1)) ^ 3 * (U * V) ^ 2 :=
        Nat.mul_le_mul_right _ (Nat.pow_le_pow_left h2m 3)
      _ = 8 * ((M - 1) ^ 3 * (U * V) ^ 2) := by ring
      _ ≤ 8 * (8000 * h * X ^ 3) := Nat.mul_le_mul_left 8 hM_min
      _ = 64000 * h * X ^ 3 := by ring
  have hMpos : 0 < M := by omega
  have hMR : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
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
        have hU5 : U ^ 500 ≤ X ^ 195 := by
          calc
            U ^ 500 = (U ^ 100) ^ 5 := by rw [← pow_mul]
            _ ≤ (X ^ 39) ^ 5 := Nat.pow_le_pow_left hU_hi 5
            _ = X ^ 195 := by rw [← pow_mul]
        have hbig : (300 * U) ^ 300 * U ^ 200 ≤ (64000 * X ^ 3 * V) ^ 100 := by
          calc
            (300 * U) ^ 300 * U ^ 200 = 300 ^ 300 * U ^ 500 := by rw [mul_pow]; ring
            _ ≤ X ^ 100 * X ^ 195 := Nat.mul_le_mul h300 hU5
            _ = X ^ 295 := by rw [← pow_add]
            _ ≤ X ^ 300 := Nat.pow_le_pow_right hX1 (by norm_num)
            _ ≤ (X ^ 3) ^ 100 * V ^ 100 := by
              rw [← pow_mul]; exact Nat.le_mul_of_pos_right _ (by positivity)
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
    have h1 : (2 * M * V) / (3 * U) < (Q + 1) ^ 2 := by
      simpa [sq] using Nat.lt_succ_sqrt ((2 * M * V) / (3 * U))
    have h2 : 2 * M * V < (Q + 1) ^ 2 * (3 * U) := by
      have hdm := Nat.div_add_mod (2 * M * V) (3 * U)
      have hmod := Nat.mod_lt (2 * M * V) (show 0 < 3 * U by omega)
      have hmul : (3 * U) * ((2 * M * V) / (3 * U) + 1) ≤ (3 * U) * (Q + 1) ^ 2 :=
        Nat.mul_le_mul_left (3 * U) h1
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
  let Ymax : ℕ := Nat.sqrt (60 * U * V / M) + 1
  have hYmax_ge1 : 1 ≤ Ymax := by dsimp [Ymax]; omega
  have hYmax_sq : 60 * (U : ℝ) * (V : ℝ) / (M : ℝ) ≤ (Ymax : ℝ) ^ 2 := by
    have h1 : 60 * U * V / M < Ymax ^ 2 := by
      dsimp [Ymax]; simpa [sq] using Nat.lt_succ_sqrt (60 * U * V / M)
    have h2 : 60 * U * V < Ymax ^ 2 * M := by
      have hdm := Nat.div_add_mod (60 * U * V) M
      have hmod := Nat.mod_lt (60 * U * V) hMpos
      have hmul : M * (60 * U * V / M + 1) ≤ M * Ymax ^ 2 := Nat.mul_le_mul_left M h1
      linarith only [hdm, hmod, hmul, show M * Ymax ^ 2 = Ymax ^ 2 * M by ring]
    have h2R : 60 * (U : ℝ) * (V : ℝ) < (Ymax : ℝ) ^ 2 * (M : ℝ) := by exact_mod_cast h2
    exact (div_le_iff₀ hMR).mpr (le_of_lt h2R)
  have hYmax_le : (Ymax : ℝ) ^ 2 ≤ 240 * (U : ℝ) * (V : ℝ) / (M : ℝ) + 4 := by
    have h1 : (Nat.sqrt (60 * U * V / M)) ^ 2 ≤ 60 * U * V / M := by
      simpa [sq] using Nat.sqrt_le (60 * U * V / M)
    have h2 : (Nat.sqrt (60 * U * V / M)) ^ 2 * M ≤ 60 * U * V :=
      le_trans (Nat.mul_le_mul_right M h1) (Nat.div_mul_le_self (60 * U * V) M)
    have h2R : ((Nat.sqrt (60 * U * V / M) : ℕ) : ℝ) ^ 2 * (M : ℝ) ≤ 60 * (U : ℝ) * (V : ℝ) := by
      exact_mod_cast h2
    have h3 : ((Nat.sqrt (60 * U * V / M) : ℕ) : ℝ) ^ 2 ≤ 60 * (U : ℝ) * (V : ℝ) / (M : ℝ) :=
      (le_div_iff₀ hMR).mpr h2R
    dsimp [Ymax]
    push_cast
    nlinarith only [h3, sq_nonneg (((Nat.sqrt (60 * U * V / M) : ℕ) : ℝ) - 1),
                    show (0 : ℝ) ≤ 60 * (U : ℝ) * (V : ℝ) / (M : ℝ) by positivity,
                    show 240 * (U : ℝ) * (V : ℝ) / (M : ℝ) = 4 * (60 * (U : ℝ) * (V : ℝ) / (M : ℝ)) by ring]
  let S_case3 := (diagSet X U V h).filter (isCase3 U V h Q)
  let S_other := (diagSet X U V h).filter fun t => ¬ isCase3 U V h Q t
  have hS_split : (diagSet X U V h).card = S_case3.card + S_other.card :=
    (card_filter_add_card_filter_not _).symm
  have hS_other_bound : (S_other.card : ℝ) ^ 12000 ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 :=
    S_other_bound (Q := Q) hCdiv1 hdiv hXbig hU1 hV1 hh1 hMpos hYmax_ge1 hh6000 hUV_lo hUV_hi hM_hi hYmax_le
      S_other (filter_subset _ _) fun idx _ =>
        patch_other_bound hX1 hU1 hV1 hh1 hMpos hQ_ge10 hh6000 hUV2 hUV_lt_X hU8h
          hU_lo hU_hi hV_lo hV_hi hM_spec hQ_sq_le hQ_sq_gt hYmax_sq
          S_other (fun t ht => mem_filter.mp ht)
  have hS_case3_bound : (S_case3.card : ℝ) ^ 12000 ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 :=
    S_case3_bound hCdiv1 hdiv hXbig hU1 hV1 hh1 hMpos hQ_ge10 hQ_le_X hQ_sq_le
      hlog6000 hh6000 hUV2 hUV_lo hM_spec hM_hi S_case3 (fun t ht => mem_filter.mp ht)
  have hsum_cast : ((diagSet X U V h).card : ℝ) = (S_case3.card : ℝ) + (S_other.card : ℝ) := by
    exact_mod_cast hS_split
  set m := max (S_case3.card : ℝ) (S_other.card : ℝ)
  have hle2m : ((diagSet X U V h).card : ℝ) ≤ 2 * m := by
    rw [hsum_cast]
    linarith only [le_max_left (S_case3.card : ℝ) (S_other.card : ℝ),
                   le_max_right (S_case3.card : ℝ) (S_other.card : ℝ)]
  have hm12000 : m ^ 12000 ≤ (400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416 := by
    rcases max_choice (S_case3.card : ℝ) (S_other.card : ℝ) with h1 | h2
    · dsimp [m]; rw [h1]; exact hS_case3_bound
    · dsimp [m]; rw [h2]; exact hS_other_bound
  calc
    ((diagSet X U V h).card : ℝ) ^ 12000
      ≤ (2 * m) ^ 12000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hle2m 12000
    _ = (2 : ℝ) ^ 12000 * m ^ 12000 := by rw [mul_pow]
    _ ≤ (2 : ℝ) ^ 12000 * ((400000 : ℝ) * (Cdiv : ℝ) ^ 2 * (X : ℝ) ^ 7416) :=
        mul_le_mul_of_nonneg_left hm12000 (by positivity)
    _ = ((2 : ℝ) ^ 12000 * (400000 : ℝ) * (Cdiv : ℝ) ^ 2) * (X : ℝ) ^ 7416 := by simp only [mul_assoc]

private lemma diagSet_card_trivial (X U V h : ℕ) : (diagSet X U V h).card ≤ X ^ 4 := by
  have hsub : diagSet X U V h ⊆
      ((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V))) :=
    filter_subset _ _
  by_cases hU : U ≤ X
  · by_cases hV : V ≤ X
    · have h1 : (Icc 1 (X / U ^ 2)).card ≤ X := by
        rw [Nat.card_Icc]; have := Nat.div_le_self X (U ^ 2); omega
      have h2 : (Icc 1 (X / V ^ 2)).card ≤ X := by
        rw [Nat.card_Icc]; have := Nat.div_le_self X (V ^ 2); omega
      have h3 : (Ico U (2 * U)).card ≤ X := by rw [Nat.card_Ico]; omega
      have h4 : (Ico V (2 * V)).card ≤ X := by rw [Nat.card_Ico]; omega
      calc
        (diagSet X U V h).card
          ≤ (((Icc 1 (X / U ^ 2)) ×ˢ (Icc 1 (X / V ^ 2))) ×ˢ ((Ico U (2 * U)) ×ˢ (Ico V (2 * V)))).card :=
            card_le_card hsub
        _ = ((Icc 1 (X / U ^ 2)).card * (Icc 1 (X / V ^ 2)).card) *
            ((Ico U (2 * U)).card * (Ico V (2 * V)).card) := by
            rw [card_product, card_product, card_product]
        _ ≤ (X * X) * (X * X) :=
            Nat.mul_le_mul (Nat.mul_le_mul h1 h2) (Nat.mul_le_mul h3 h4)
        _ = X ^ 4 := by ring
    · have hU2 : X < V ^ 2 := by nlinarith
      have hdiv0 : X / V ^ 2 = 0 := Nat.div_eq_of_lt hU2
      have hemp : Icc 1 (X / V ^ 2) = ∅ := by rw [hdiv0]; simp
      have hcard0 : (diagSet X U V h).card = 0 := by
        have := card_le_card hsub
        rw [hemp, product_empty, empty_product, card_empty] at this
        omega
      omega
  · have hU2 : X < U ^ 2 := by nlinarith
    have hdiv0 : X / U ^ 2 = 0 := Nat.div_eq_of_lt hU2
    have hemp : Icc 1 (X / U ^ 2) = ∅ := by rw [hdiv0]; simp
    have hcard0 : (diagSet X U V h).card = 0 := by
      have := card_le_card hsub
      rw [hemp, empty_product, empty_product, card_empty] at this
      omega
    omega

end OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2

theorem OMA.solution :
    OMA.R_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H2 := by
  obtain ⟨Cdiv, hCdiv1, hdiv⟩ :=
    OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.divisor_pow6000_le
  set K : ℝ := max ((2 : ℝ) ^ 12000 * (400000 : ℝ) * (Cdiv : ℝ) ^ 2) ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.X0 : ℝ) ^ 2000)
  have hK1 : (1 : ℝ) ≤ K := by
    have h1 : (1 : ℝ) ≤ (2 : ℝ) ^ 12000 * (400000 : ℝ) * (Cdiv : ℝ) ^ 2 := by
      have hC : (1 : ℝ) ≤ (Cdiv : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hCdiv1)
      have h2 : (1 : ℝ) ≤ (2 : ℝ) ^ 12000 := one_le_pow₀ (by norm_num)
      have h2_nn : (0 : ℝ) ≤ (2 : ℝ) ^ 12000 := pow_nonneg (by norm_num) 12000
      have h3 : (1 : ℝ) ≤ (2 : ℝ) ^ 12000 * (400000 : ℝ) :=
        h2.trans (le_mul_of_one_le_right h2_nn (by norm_num))
      exact h3.trans (le_mul_of_one_le_right (mul_nonneg h2_nn (by norm_num)) hC)
    exact le_trans h1 (le_max_left _ _)
  refine ⟨K, by linarith only [hK1], ?_⟩
  intro X U V h hX100 hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hUV_lo hUV_hi hh_log
  change ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500 ≤ K * (X : ℝ) ^ 309
  by_cases hbig : OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.X0 ≤ X
  · have h12000 :=
      OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.main_large_X
        hCdiv1 hdiv hbig hU1 hV1 hh1 hU_lo hU_hi hV_lo hV_hi hUV_lo hUV_hi hh_log
    have h24 : (((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500) ^ 24 ≤ (K * (X : ℝ) ^ 309) ^ 24 := by
      have hK_ge : (2 : ℝ) ^ 12000 * (400000 : ℝ) * (Cdiv : ℝ) ^ 2 ≤ K := le_max_left _ _
      have hK_pow : K ≤ K ^ 24 := le_self_pow₀ hK1 (by norm_num)
      calc
        (((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500) ^ 24
          = ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 12000 := by rw [← pow_mul]
        _ ≤ ((2 : ℝ) ^ 12000 * (400000 : ℝ) * (Cdiv : ℝ) ^ 2) * (X : ℝ) ^ 7416 := h12000
        _ ≤ K ^ 24 * (X : ℝ) ^ 7416 := mul_le_mul_of_nonneg_right (hK_ge.trans hK_pow) (pow_nonneg (Nat.cast_nonneg _) 7416)
        _ = (K * (X : ℝ) ^ 309) ^ 24 := by rw [mul_pow, ← pow_mul]
    exact (pow_le_pow_iff_left₀ (pow_nonneg (Nat.cast_nonneg _) 500)
      (mul_nonneg (by linarith only [hK1]) (pow_nonneg (Nat.cast_nonneg _) 309))
      (by norm_num : 24 ≠ 0)).mp h24
  · have hXlt : X ≤ OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.X0 := le_of_not_ge hbig
    have htriv : ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ≤ (X : ℝ) ^ 4 := by
      exact_mod_cast OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet_card_trivial X U V h
    have hXle : (X : ℝ) ≤ (OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.X0 : ℝ) := by exact_mod_cast hXlt
    have hX1 : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast (show 1 ≤ X by omega)
    have hX309 : (1 : ℝ) ≤ (X : ℝ) ^ 309 := one_le_pow₀ hX1
    calc
      ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.diagSet X U V h).card : ℝ) ^ 500
        ≤ ((X : ℝ) ^ 4) ^ 500 := pow_le_pow_left₀ (Nat.cast_nonneg _) htriv 500
      _ = (X : ℝ) ^ 2000 := by rw [← pow_mul]
      _ ≤ ((OMA.P_Erdos145_erdos_145_R1_H2_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2.X0 : ℝ)) ^ 2000 := pow_le_pow_left₀ (Nat.cast_nonneg _) hXle 2000
      _ ≤ K := le_max_right _ _
      _ ≤ K * (X : ℝ) ^ 309 := le_mul_of_one_le_right (by linarith only [hK1]) hX309
