import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of the principal-character (`χ = 1`) discrepancy bound (`H1` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1.H2.R1`).
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma moebius_sq_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : (μ k) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma abs_moebius_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : |μ k| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, abs_pow, abs_neg, abs_one, one_pow]

/-- Universal Selberg sieve weights satisfy `|lam m| ≤ 1` for all squarefree `m ≤ z`. -/
private lemma selberg_lam_abs_le_one {z : ℕ} (hz : 1 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∀ m ∈ S, |lam m| ≤ 1 := by
  intro S G lam m hm
  have hS_pos : ∀ k ∈ S, 0 < k := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hS_le : ∀ k ∈ S, k ≤ z := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hS_sq : ∀ k ∈ S, Squarefree k := fun k hk => (Finset.mem_filter.mp hk).2
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  have hm_pos : 0 < m := hS_pos m hm
  have hm_sq : Squarefree m := hS_sq m hm
  let Sm := S.filter (fun k => k ≤ z / m ∧ Nat.Coprime k m)
  have hlam_alt : lam m = ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) := by
    have hbij : ∑ r ∈ S.filter (fun r => m ∣ r),
        ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) =
        ∑ k ∈ Sm, ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
      refine Finset.sum_nbij (fun r => r / m) ?_ ?_ ?_ ?_
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        have hr_sq := hS_sq r hrS
        have hr_le := hS_le r hrS
        have hk_pos : 0 < r / m := Nat.div_pos (Nat.le_of_dvd (hS_pos r hrS) hmr) hm_pos
        have hk_le_z : r / m ≤ z := (Nat.div_le_self r m).trans hr_le
        have hk_le_zm : r / m ≤ z / m := Nat.div_le_div_right hr_le
        have hk_sq : Squarefree (r / m) := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hk_cop_m : Nat.Coprime (r / m) m := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd (r / m) m * Nat.gcd (r / m) m ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left (r / m) m) (Nat.gcd_dvd_right (r / m) m)
            rwa [Nat.div_mul_cancel hmr] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le_z⟩, hk_sq⟩,
          hk_le_zm, hk_cop_m⟩
      · intro r₁ hr₁ r₂ hr₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
        rw [heq] at h1
        exact h1.symm.trans h2
      · intro k hk
        obtain ⟨hkS, hkle, hkcopm⟩ := Finset.mem_filter.mp hk
        have hmk_pos : 0 < m * k := Nat.mul_pos hm_pos (hS_pos k hkS)
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        have hmk_sq : Squarefree (m * k) :=
          (Nat.squarefree_mul hkcopm.symm).mpr ⟨hm_sq, hS_sq k hkS⟩
        refine ⟨m * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨hmk_pos, hmk_le⟩, hmk_sq⟩, dvd_mul_right m k⟩,
          Nat.mul_div_cancel_left k hm_pos⟩
      · intro r hr
        obtain ⟨hrS, hmr⟩ := Finset.mem_filter.mp hr
        set k := r / m
        have hmk : m * k = r := Nat.mul_div_cancel' hmr
        have hr_sq := hS_sq r hrS
        have hk_sq : Squarefree k := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd hmr)
        have hcop_mk : Nat.Coprime m k := by
          rw [Nat.coprime_iff_gcd_eq_one]
          have hg : Nat.gcd m k * Nat.gcd m k ∣ r := by
            have h1 := mul_dvd_mul (Nat.gcd_dvd_left m k) (Nat.gcd_dvd_right m k)
            rwa [hmk] at h1
          exact Nat.isUnit_iff.mp (hr_sq _ hg)
        have hmu_mul : μ r = μ m * μ k := by
          rw [← hmk]
          exact isMultiplicative_moebius.map_mul_of_coprime hcop_mk
        have hmu_k_sq : ((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) = 1 := by
          have : (μ k) ^ 2 = 1 := moebius_sq_eq_one_of_sqf hk_sq
          have h1 : ((μ k : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ k : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient r : ℝ) = (Nat.totient m : ℝ) * (Nat.totient k : ℝ) := by
          rw [← hmk, Nat.totient_mul hcop_mk, Nat.cast_mul]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        calc ((μ k : ℤ) : ℝ) * (((μ m : ℤ) : ℝ) * ((μ k : ℤ) : ℝ) /
              (G * ((Nat.totient m : ℝ) * (Nat.totient k : ℝ))))
            = (((μ k : ℤ) : ℝ) * ((μ k : ℤ) : ℝ)) * ((μ m : ℤ) : ℝ) /
              (G * (Nat.totient m : ℝ) * (Nat.totient k : ℝ)) := by ring
          _ = ((μ m : ℤ) : ℝ) / (G * (Nat.totient m : ℝ)) * ((1 : ℝ) / (Nat.totient k : ℝ)) := by
              rw [hmu_k_sq]; ring
    dsimp only [lam]
    rw [hbij, ← Finset.mul_sum]
    ring
  rw [hlam_alt]
  have hsum_div : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) / (Nat.totient m : ℝ) :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hm_sq
  have hprod_le : (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) ≤ G := by
    rw [← hsum_div, Finset.sum_mul]
    have hpair : ∑ a ∈ m.divisors, ((1 : ℝ) / (Nat.totient a : ℝ)) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
        ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      have hkcop : Nat.Coprime k m := (Finset.mem_filter.mp hk).2.2
      have hacop : Nat.Coprime a k := (hkcop.coprime_dvd_right ham).symm
      rw [Nat.totient_mul hacop, Nat.cast_mul]
      ring
    rw [hpair]
    have himg_sub : (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2) ⊆ S := by
      intro r hr
      obtain ⟨⟨a, k⟩, hp, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hp
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      obtain ⟨hkS, hkle, hkcop⟩ := Finset.mem_filter.mp hk
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
      have ha_le : a ≤ m := Nat.le_of_dvd hm_pos ham
      have hk_pos : 0 < k := hS_pos k hkS
      have hak_le : a * k ≤ z := by
        have hmk_le : m * k ≤ z := by
          have := (Nat.le_div_iff_mul_le hm_pos).mp hkle
          linarith
        exact (Nat.mul_le_mul_right k ha_le).trans hmk_le
      have hacop : Nat.Coprime a k := (hkcop.coprime_dvd_right ham).symm
      have hak_sq : Squarefree (a * k) :=
        (Nat.squarefree_mul hacop).mpr ⟨hm_sq.squarefree_of_dvd ham, hS_sq k hkS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos ha_pos hk_pos, hak_le⟩, hak_sq⟩
    have hinj : Set.InjOn (fun p : ℕ × ℕ => p.1 * p.2) (↑(m.divisors ×ˢ Sm) : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, k₁⟩ h1 ⟨a₂, k₂⟩ h2 heq
      dsimp only at heq
      obtain ⟨ha₁, hk₁⟩ := Finset.mem_product.mp h1
      obtain ⟨ha₂, hk₂⟩ := Finset.mem_product.mp h2
      have hcop1 : Nat.Coprime k₁ m := (Finset.mem_filter.mp hk₁).2.2
      have hcop2 : Nat.Coprime k₂ m := (Finset.mem_filter.mp hk₂).2.2
      have hgcd1 : Nat.gcd (a₁ * k₁) m = a₁ := by
        rw [mul_comm, hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₁)]
      have hgcd2 : Nat.gcd (a₂ * k₂) m = a₂ := by
        rw [mul_comm, hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left (Nat.dvd_of_mem_divisors ha₂)]
      have ha_eq : a₁ = a₂ := by rw [← hgcd1, heq, hgcd2]
      have ha_pos : 0 < a₁ := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors ha₁) hm_pos
      have hk_eq : k₁ = k₂ := Nat.eq_of_mul_eq_mul_left ha_pos (by rwa [ha_eq] at heq ⊢)
      exact Prod.ext ha_eq hk_eq
    have hsum_img : ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) =
        ∑ r ∈ (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
      (Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ)) hinj).symm
    rw [hsum_img]
    exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub fun _ _ _ => by positivity
  have hrew : ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
      ((μ m : ℤ) : ℝ) * (((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G) := by
    ring
  rw [hrew, abs_mul]
  have hmu_abs : |((μ m : ℤ) : ℝ)| = 1 := by
    have : |μ m| = 1 := abs_moebius_eq_one_of_sqf hm_sq
    exact_mod_cast this
  rw [hmu_abs, one_mul]
  have hnn : 0 ≤ ((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G := by
    refine div_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)) hG_pos.le
  rw [abs_of_nonneg hnn, div_le_one hG_pos]
  exact hprod_le

private lemma harmonic_le_one_add_log {n : ℕ} (hn : 1 ≤ n) :
    ∑ k ∈ Finset.Icc 1 n, (1 : ℝ) / (k : ℝ) ≤ 1 + Real.log (n : ℝ) := by
  induction n with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp
    · have hm : 1 ≤ m' + 1 := by omega
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have hstep : (1 : ℝ) / ((m' + 2 : ℕ) : ℝ) ≤
          Real.log ((m' + 2 : ℕ) : ℝ) - Real.log ((m' + 1 : ℕ) : ℝ) := by
        have hpos1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
        have hpos2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos (div_pos hpos1 hpos2)
        rw [Real.log_div hpos1.ne' hpos2.ne'] at hlog
        have hdiff : ((m' + 1 : ℕ) : ℝ) / ((m' + 2 : ℕ) : ℝ) - 1 =
            -((1 : ℝ) / ((m' + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith [ih hm]

private lemma totient_sq_ge_of_odd_sqf : ∀ d : ℕ, Squarefree d → ¬ 2 ∣ d → d ≤ (Nat.totient d) ^ 2 := by
  intro d
  induction d using Nat.strong_induction_on with
  | h d ih =>
    intro hsq hodd
    have hd_pos : 0 < d := Nat.pos_of_ne_zero hsq.ne_zero
    by_cases hd1 : d = 1
    · subst hd1; simp
    · set p := d.minFac
      have hp : p.Prime := Nat.minFac_prime hd1
      have hpd : p ∣ d := Nat.minFac_dvd d
      have hp_ne2 : p ≠ 2 := by
        intro h2; rw [h2] at hpd; exact hodd hpd
      have hp3 : 3 ≤ p := by have := hp.two_le; omega
      set k := d / p
      have hpk : p * k = d := Nat.mul_div_cancel' hpd
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (by rwa [hpk] : 0 < p * k)
      have hk_lt : k < d := by
        have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        linarith
      have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpd)
      have hk_odd : ¬ 2 ∣ k := fun h => hodd (h.trans (Nat.div_dvd_of_dvd hpd))
      have hcop : Nat.Coprime p k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : Nat.gcd p k * Nat.gcd p k ∣ d := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left p k) (Nat.gcd_dvd_right p k)
          rwa [hpk] at h1
        exact Nat.isUnit_iff.mp (hsq _ hg)
      have hk_ih : k ≤ (Nat.totient k) ^ 2 := ih k hk_lt hk_sq hk_odd
      have hp_le : p ≤ (Nat.totient p) ^ 2 := by
        rw [Nat.totient_prime hp]
        have : p = (p - 1) + 1 := by omega
        nlinarith
      have hphi_mul : Nat.totient d = Nat.totient p * Nat.totient k := by
        rw [← hpk, Nat.totient_mul hcop]
      rw [hphi_mul, mul_pow, ← hpk]
      exact Nat.mul_le_mul hp_le hk_ih

private lemma two_mul_totient_sq_ge_of_sqf {d : ℕ} (hsq : Squarefree d) :
    d ≤ 2 * (Nat.totient d) ^ 2 := by
  by_cases h2 : 2 ∣ d
  · set k := d / 2
    have h2k : 2 * k = d := Nat.mul_div_cancel' h2
    have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2)
    have hk_odd : ¬ 2 ∣ k := by
      intro h2k'
      have h4 : 2 * 2 ∣ d := by rw [← h2k]; exact mul_dvd_mul_left 2 h2k'
      exact (show ¬ IsUnit (2 : ℕ) by decide) (hsq 2 h4)
    have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd
    have hphi : Nat.totient d = Nat.totient k := by
      rw [← h2k, Nat.totient_mul hcop, Nat.totient_two, one_mul]
    rw [hphi, ← h2k]
    exact Nat.mul_le_mul_left 2 (totient_sq_ge_of_odd_sqf k hk_sq hk_odd)
  · have h := totient_sq_ge_of_odd_sqf d hsq h2
    omega

private lemma sum_inv_sqrt_diff_le_one (B : ℕ) :
    ∑ d ∈ Finset.Icc 2 B, ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) ≤ 1 := by
  induction B with
  | zero => simp
  | succ m ih =>
    by_cases hm : m < 1
    · have : Finset.Icc 2 (m + 1) = ∅ := by
        ext k; simp only [Finset.mem_Icc, Finset.notMem_empty, iff_false]; omega
      rw [this, Finset.sum_empty]; norm_num
    · have htel : ∀ k : ℕ, ∑ d ∈ Finset.Icc 2 (k + 1),
          ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) =
          1 - (1 : ℝ) / Real.sqrt ((k + 1 : ℕ) : ℝ) := by
        intro k
        induction k with
        | zero =>
          have : Finset.Icc 2 1 = ∅ := by simp
          rw [this, Finset.sum_empty]; simp
        | succ r ihr =>
          have hIcc : Finset.Icc 2 (r + 2) = insert (r + 2) (Finset.Icc 2 (r + 1)) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          have hnot : r + 2 ∉ Finset.Icc 2 (r + 1) := by simp
          rw [hIcc, Finset.sum_insert hnot, ihr]
          have hsub : r + 2 - 1 = r + 1 := by omega
          rw [hsub]; ring
      rw [htel m]
      have hnn : 0 ≤ (1 : ℝ) / Real.sqrt ((m + 1 : ℕ) : ℝ) := by positivity
      linarith

private lemma sum_inv_mul_totient_le_five (N : ℕ) :
    ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 5 := by
  have hterm : ∀ d ∈ (Finset.Icc 1 N).filter Squarefree,
      (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
      Real.sqrt 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := by
    intro d hd
    obtain ⟨hdIcc, hdsq⟩ := Finset.mem_filter.mp hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp hdIcc).1
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    have hsq : (d : ℝ) ≤ 2 * (Nat.totient d : ℝ) ^ 2 := by exact_mod_cast two_mul_totient_sq_ge_of_sqf hdsq
    have hsqrt : Real.sqrt (d : ℝ) ≤ Real.sqrt 2 * (Nat.totient d : ℝ) := by
      have h1 := Real.sqrt_le_sqrt hsq
      rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), Real.sqrt_sq hphi_pos.le] at h1
      exact h1
    rw [mul_one_div, div_le_div_iff₀ (mul_pos hd_r hphi_pos) (mul_pos hd_r (Real.sqrt_pos.mpr hd_r))]
    nlinarith
  have hstep1 : ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
      Real.sqrt 2 * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := by
    calc ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
        ≤ ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
            Real.sqrt 2 * ((1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ))) := Finset.sum_le_sum hterm
      _ = Real.sqrt 2 * ∑ d ∈ (Finset.Icc 1 N).filter Squarefree,
            (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := (Finset.mul_sum _ _ _).symm
      _ ≤ Real.sqrt 2 * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) :=
          mul_le_mul_of_nonneg_left
            (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity)
            (Real.sqrt_nonneg _)
  have hsum3 : ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤ 3 := by
    by_cases hN0 : N = 0
    · subst hN0; simp
    · have hIcc : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : 1 ∉ Finset.Icc 2 N := by simp
      rw [hIcc, Finset.sum_insert hnot]
      have h1 : (1 : ℝ) / ((1 : ℕ) : ℝ) * Real.sqrt ((1 : ℕ) : ℝ) = 1 := by simp
      have htail : ∑ d ∈ Finset.Icc 2 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) ≤
          2 * ∑ d ∈ Finset.Icc 2 N,
            ((1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_le_sum fun d hd => ?_
        have hd2 : 2 ≤ d := (Finset.mem_Icc.mp hd).1
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (show 0 < d by omega)
        have hd1_pos : (0 : ℝ) < ((d - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < d - 1 by omega)
        have hs1 : 0 < Real.sqrt ((d - 1 : ℕ) : ℝ) := Real.sqrt_pos.mpr hd1_pos
        have hs2 : 0 < Real.sqrt (d : ℝ) := Real.sqrt_pos.mpr hd_pos
        have hs_le : Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ Real.sqrt (d : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (show d - 1 ≤ d by omega))
        have hdiff_sq : Real.sqrt (d : ℝ) ^ 2 - Real.sqrt ((d - 1 : ℕ) : ℝ) ^ 2 = 1 := by
          rw [Real.sq_sqrt hd_pos.le, Real.sq_sqrt hd1_pos.le]
          have : ((d - 1 : ℕ) : ℝ) + 1 = (d : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ d)
          linarith
        have hprod_diff : (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) *
            (Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ)) = 1 := by linarith
        have hsum_le : Real.sqrt (d : ℝ) + Real.sqrt ((d - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (d : ℝ) := by linarith
        have hsub_ge : (1 : ℝ) / (2 * Real.sqrt (d : ℝ)) ≤
            Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ) := by
          rw [div_le_iff₀ (by positivity)]
          nlinarith
        have hdiff_eq : (1 : ℝ) / Real.sqrt ((d - 1 : ℕ) : ℝ) - (1 : ℝ) / Real.sqrt (d : ℝ) =
            (Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ)) := by
          field_simp [hs1.ne', hs2.ne']
        rw [hdiff_eq]
        have hden : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ (d : ℝ) := by
          have : Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ) ≤ Real.sqrt (d : ℝ) * Real.sqrt (d : ℝ) :=
            mul_le_mul_of_nonneg_right hs_le hs2.le
          rwa [Real.mul_self_sqrt hd_pos.le] at this
        have hstep : 2 * ((1 : ℝ) / (2 * Real.sqrt (d : ℝ)) / (d : ℝ)) ≤
            2 * ((Real.sqrt (d : ℝ) - Real.sqrt ((d - 1 : ℕ) : ℝ)) /
              (Real.sqrt ((d - 1 : ℕ) : ℝ) * Real.sqrt (d : ℝ))) := by
          refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
          exact (div_le_div_of_nonneg_right hsub_ge hd_pos.le).trans
            (div_le_div_of_nonneg_left (by linarith [hsub_ge, show (0 : ℝ) ≤ 1 / (2 * Real.sqrt (d : ℝ)) by positivity])
              (mul_pos hs1 hs2) hden)
        have heq : 2 * ((1 : ℝ) / (2 * Real.sqrt (d : ℝ)) / (d : ℝ)) =
            (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := by field_simp [hd_pos.ne', hs2.ne']
        linarith
      have htel := sum_inv_sqrt_diff_le_one N
      simp only [Nat.cast_one, Real.sqrt_one, mul_one, div_one]
      linarith
  have hsq2 : Real.sqrt 2 ≤ 5 / 3 := by
    have h1 : (2 : ℝ) ≤ (5 / 3 : ℝ) ^ 2 := by norm_num
    have h2 := Real.sqrt_le_sqrt h1
    rwa [Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 5 / 3)] at h2
  have hnn : 0 ≤ ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) :=
    Finset.sum_nonneg fun _ _ => by positivity
  calc ∑ d ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))
      ≤ Real.sqrt 2 * ∑ d ∈ Finset.Icc 1 N, (1 : ℝ) / ((d : ℝ) * Real.sqrt (d : ℝ)) := hstep1
    _ ≤ (5 / 3 : ℝ) * 3 := mul_le_mul hsq2 hsum3 hnn (by norm_num)
    _ = 5 := by norm_num

private lemma sum_inv_totient_sqf_le {N : ℕ} (hN : 1 ≤ N) :
    ∑ n ∈ (Finset.Icc 1 N).filter Squarefree, (1 : ℝ) / (Nat.totient n : ℝ) ≤
      5 * (1 + Real.log (N : ℝ)) := by
  let S := (Finset.Icc 1 N).filter Squarefree
  have hexp : ∑ n ∈ S, (1 : ℝ) / (Nat.totient n : ℝ) =
      ∑ n ∈ S, ∑ d ∈ n.divisors, (1 : ℝ) / ((n : ℝ) * (Nat.totient d : ℝ)) := by
    refine Finset.sum_congr rfl fun n hn => ?_
    obtain ⟨hnIcc, hnsq⟩ := Finset.mem_filter.mp hn
    have hn_pos : 0 < n := (Finset.mem_Icc.mp hnIcc).1
    have hn_ne : (n : ℝ) ≠ 0 := by exact_mod_cast hn_pos.ne'
    have hdiv := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hnsq
    have h1 : ∑ d ∈ n.divisors, (1 : ℝ) / ((n : ℝ) * (Nat.totient d : ℝ)) =
        ((1 : ℝ) / (n : ℝ)) * ∑ d ∈ n.divisors, (1 : ℝ) / (Nat.totient d : ℝ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1, hdiv]
    field_simp [hn_ne]
  rw [hexp]
  have hswap : ∑ n ∈ S, ∑ d ∈ n.divisors, (1 : ℝ) / ((n : ℝ) * (Nat.totient d : ℝ)) ≤
      (∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
      (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) := by
    let P := S.sigma (fun n => n.divisors)
    let f : (n : ℕ) × ℕ → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
    have hL : ∑ n ∈ S, ∑ d ∈ n.divisors, (1 : ℝ) / ((n : ℝ) * (Nat.totient d : ℝ)) =
        ∑ p ∈ P, (1 : ℝ) / (((f p).1 : ℝ) * (Nat.totient (f p).1 : ℝ)) * ((1 : ℝ) / ((f p).2 : ℝ)) := by
      rw [Finset.sum_sigma]
      refine Finset.sum_congr rfl fun n _ => Finset.sum_congr rfl fun d hd => ?_
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
      have hmul_r : (d : ℝ) * ((n / d : ℕ) : ℝ) = (n : ℝ) := by exact_mod_cast hmul
      dsimp only [f]
      rw [← hmul_r]
      ring
    rw [hL]
    have himg : P.image f ⊆ S ×ˢ Finset.Icc 1 N := by
      intro q hq
      obtain ⟨⟨n, d⟩, hp, rfl⟩ := Finset.mem_image.mp hq
      obtain ⟨hnS, hd⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hnIcc, hnsq⟩ := Finset.mem_filter.mp hnS
      have hn_pos : 0 < n := (Finset.mem_Icc.mp hnIcc).1
      have hn_le : n ≤ N := (Finset.mem_Icc.mp hnIcc).2
      have hdn : d ∣ n := Nat.dvd_of_mem_divisors hd
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn hn_pos
      have hd_le : d ≤ N := (Nat.le_of_dvd hn_pos hdn).trans hn_le
      have hm_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd hn_pos hdn) hd_pos
      have hm_le : n / d ≤ N := (Nat.div_le_self n d).trans hn_le
      exact Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hnsq.squarefree_of_dvd hdn⟩,
        Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩
    have hinj : Set.InjOn f (↑P : Set ((n : ℕ) × ℕ)) := by
      rintro ⟨n₁, d₁⟩ h1 ⟨n₂, d₂⟩ h2 heq
      dsimp only [f] at heq
      have hd : d₁ = d₂ := congrArg Prod.fst heq
      have hm : n₁ / d₁ = n₂ / d₂ := congrArg Prod.snd heq
      have hn1 : d₁ * (n₁ / d₁) = n₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h1).2)
      have hn2 : d₂ * (n₂ / d₂) = n₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h2).2)
      have hn : n₁ = n₂ := by rw [← hn1, ← hn2, hm, hd]
      subst hn; subst hd; rfl
    rw [← Finset.sum_image (f := fun q : ℕ × ℕ =>
      (1 : ℝ) / ((q.1 : ℝ) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ))) hinj]
    have hle := Finset.sum_le_sum_of_subset_of_nonneg himg
      (f := fun q : ℕ × ℕ => (1 : ℝ) / ((q.1 : ℝ) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ)))
      (fun _ _ _ => by positivity)
    have hprod : ∑ q ∈ S ×ˢ Finset.Icc 1 N,
        (1 : ℝ) / ((q.1 : ℝ) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (q.2 : ℝ)) =
        (∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) *
        (∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ)) := by
      rw [Finset.sum_product, Finset.sum_mul]
      refine Finset.sum_congr rfl fun d _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm
    exact hle.trans_eq hprod
  have h1 := sum_inv_mul_totient_le_five N
  have h2 := harmonic_le_one_add_log hN
  have hnn : 0 ≤ ∑ m ∈ Finset.Icc 1 N, (1 : ℝ) / (m : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
  exact hswap.trans (mul_le_mul h1 h2 hnn (by norm_num))

private lemma sum_inv_sq_tail_le {M z : ℕ} (hM : 1 ≤ M) :
    ∑ m ∈ Finset.Icc M z, (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 / (M : ℝ) := by
  by_cases hMz : z < M
  · have : Finset.Icc M z = ∅ := by ext k; simp; omega
    rw [this, Finset.sum_empty]; positivity
  · have hMle : M ≤ z := by omega
    have hsplit : Finset.Icc M z = insert M (Finset.Icc (M + 1) z) := by
      ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnot : M ∉ Finset.Icc (M + 1) z := by simp
    rw [hsplit, Finset.sum_insert hnot]
    have hMpos : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM
    have hMge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hfirst : (1 : ℝ) / ((M : ℝ) ^ 2) ≤ 1 / (M : ℝ) := by
      rw [div_le_div_iff₀ (sq_pos_of_pos hMpos) hMpos]
      nlinarith
    have htail : ∑ m ∈ Finset.Icc (M + 1) z, (1 : ℝ) / ((m : ℝ) ^ 2) ≤
        ∑ m ∈ Finset.Icc (M + 1) z, ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) := by
      refine Finset.sum_le_sum fun m hm => ?_
      have hm2 : 2 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast (show 0 < m by omega)
      have hm1_pos : (0 : ℝ) < ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < m - 1 by omega)
      have hsub : ((m - 1 : ℕ) : ℝ) + 1 = (m : ℝ) := by exact_mod_cast Nat.sub_add_cancel (by omega : 1 ≤ m)
      have hdiff : (1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ) =
          1 / (((m - 1 : ℕ) : ℝ) * (m : ℝ)) := by
        field_simp [hm1_pos.ne', hm_pos.ne']; linarith
      rw [hdiff]
      exact one_div_le_one_div_of_le (mul_pos hm1_pos hm_pos) (by nlinarith)
    have htel : ∀ k : ℕ, ∑ m ∈ Finset.Icc (M + 1) (M + k),
        ((1 : ℝ) / ((m - 1 : ℕ) : ℝ) - (1 : ℝ) / (m : ℝ)) =
        (1 : ℝ) / (M : ℝ) - (1 : ℝ) / ((M + k : ℕ) : ℝ) := by
      intro k
      induction k with
      | zero =>
        have : Finset.Icc (M + 1) (M + 0) = ∅ := by simp
        rw [this, Finset.sum_empty, Nat.add_zero, sub_self]
      | succ r ihr =>
        have hIcc : Finset.Icc (M + 1) (M + (r + 1)) =
            insert (M + (r + 1)) (Finset.Icc (M + 1) (M + r)) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        have hnot' : M + (r + 1) ∉ Finset.Icc (M + 1) (M + r) := by simp
        rw [hIcc, Finset.sum_insert hnot', ihr]
        have hsub : M + (r + 1) - 1 = M + r := by omega
        rw [hsub]; ring
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hMle
    rw [htel k] at htail
    have hnn : 0 ≤ (1 : ℝ) / ((M + k : ℕ) : ℝ) := by positivity
    have h2 : (1 : ℝ) / (M : ℝ) + ((1 : ℝ) / (M : ℝ) - (1 : ℝ) / ((M + k : ℕ) : ℝ)) ≤ 2 / (M : ℝ) := by
      have : (1 : ℝ) / (M : ℝ) + (1 : ℝ) / (M : ℝ) = 2 / (M : ℝ) := by ring
      linarith
    exact (add_le_add hfirst htail).trans h2

private lemma sum_inv_mul_totient_tail_le {z : ℕ} {Y : ℝ} (hY : 0 < Y) :
    ∑ g ∈ ((Finset.Icc 1 z).filter Squarefree).filter (fun g : ℕ => Y ≤ (g : ℝ)),
      (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) ≤ 20 / Y := by
  let S := (Finset.Icc 1 z).filter Squarefree
  let Stail := S.filter (fun g : ℕ => Y ≤ (g : ℝ))
  have hexp : ∑ g ∈ Stail, (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) =
      ∑ g ∈ Stail, ∑ d ∈ g.divisors, (1 : ℝ) / (((g : ℝ) ^ 2) * (Nat.totient d : ℝ)) := by
    refine Finset.sum_congr rfl fun g hg => ?_
    obtain ⟨hgS, _⟩ := Finset.mem_filter.mp hg
    obtain ⟨hgIcc, hgsq⟩ := Finset.mem_filter.mp hgS
    have hg_pos : 0 < g := (Finset.mem_Icc.mp hgIcc).1
    have hg_ne : (g : ℝ) ≠ 0 := by exact_mod_cast hg_pos.ne'
    have hdiv := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hgsq
    have h1 : ∑ d ∈ g.divisors, (1 : ℝ) / (((g : ℝ) ^ 2) * (Nat.totient d : ℝ)) =
        ((1 : ℝ) / ((g : ℝ) ^ 2)) * ∑ d ∈ g.divisors, (1 : ℝ) / (Nat.totient d : ℝ) := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun d _ => by ring
    rw [h1, hdiv]
    field_simp [hg_ne]
  rw [hexp]
  let P := Stail.sigma (fun g => g.divisors)
  let f : (g : ℕ) × ℕ → ℕ × ℕ := fun p => (p.2, p.1 / p.2)
  let Tset := (S ×ˢ Finset.Icc 1 z).filter (fun q => Y ≤ ((q.1 : ℝ) * (q.2 : ℝ)))
  have hL : ∑ g ∈ Stail, ∑ d ∈ g.divisors, (1 : ℝ) / (((g : ℝ) ^ 2) * (Nat.totient d : ℝ)) =
      ∑ p ∈ P, (1 : ℝ) / (((f p).1 : ℝ) ^ 2 * (Nat.totient (f p).1 : ℝ)) *
        ((1 : ℝ) / (((f p).2 : ℝ) ^ 2)) := by
    rw [Finset.sum_sigma]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun d hd => ?_
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hmul : d * (g / d) = g := Nat.mul_div_cancel' hdg
    have hmul_r : (d : ℝ) * ((g / d : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast hmul
    dsimp only [f]
    rw [← hmul_r]
    ring
  rw [hL]
  have himg : P.image f ⊆ Tset := by
    intro q hq
    obtain ⟨⟨g, d⟩, hp, rfl⟩ := Finset.mem_image.mp hq
    obtain ⟨hgSt, hd⟩ := Finset.mem_sigma.mp hp
    obtain ⟨hgS, hgY⟩ := Finset.mem_filter.mp hgSt
    obtain ⟨hgIcc, hgsq⟩ := Finset.mem_filter.mp hgS
    have hg_pos : 0 < g := (Finset.mem_Icc.mp hgIcc).1
    have hg_le : g ≤ z := (Finset.mem_Icc.mp hgIcc).2
    have hdg : d ∣ g := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdg hg_pos
    have hd_le : d ≤ z := (Nat.le_of_dvd hg_pos hdg).trans hg_le
    have hm_pos : 0 < g / d := Nat.div_pos (Nat.le_of_dvd hg_pos hdg) hd_pos
    have hm_le : g / d ≤ z := (Nat.div_le_self g d).trans hg_le
    have hmul_r : (d : ℝ) * ((g / d : ℕ) : ℝ) = (g : ℝ) := by exact_mod_cast Nat.mul_div_cancel' hdg
    exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_filter.mpr
      ⟨Finset.mem_Icc.mpr ⟨hd_pos, hd_le⟩, hgsq.squarefree_of_dvd hdg⟩,
      Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩⟩, by linarith⟩
  have hinj : Set.InjOn f (↑P : Set ((g : ℕ) × ℕ)) := by
    rintro ⟨g₁, d₁⟩ h1 ⟨g₂, d₂⟩ h2 heq
    dsimp only [f] at heq
    have hd : d₁ = d₂ := congrArg Prod.fst heq
    have hm : g₁ / d₁ = g₂ / d₂ := congrArg Prod.snd heq
    have hg1 : d₁ * (g₁ / d₁) = g₁ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h1).2)
    have hg2 : d₂ * (g₂ / d₂) = g₂ := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors (Finset.mem_sigma.mp h2).2)
    have hg : g₁ = g₂ := by rw [← hg1, ← hg2, hm, hd]
    subst hg; subst hd; rfl
  rw [← Finset.sum_image (f := fun q : ℕ × ℕ =>
    (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (((q.2 : ℝ) ^ 2)))) hinj]
  have hle1 : ∑ q ∈ P.image f,
      (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (((q.2 : ℝ) ^ 2))) ≤
      ∑ q ∈ Tset,
        (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (((q.2 : ℝ) ^ 2))) :=
    Finset.sum_le_sum_of_subset_of_nonneg himg fun _ _ _ => by positivity
  have hT_eq : ∑ q ∈ Tset,
      (1 : ℝ) / (((q.1 : ℝ) ^ 2) * (Nat.totient q.1 : ℝ)) * ((1 : ℝ) / (((q.2 : ℝ) ^ 2))) =
      ∑ d ∈ S, ((1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ))) *
        ∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)), (1 : ℝ) / ((m : ℝ) ^ 2) := by
    dsimp only [Tset]
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun d _ => ?_
    conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun m _ => by dsimp only; split_ifs <;> ring
  have hinner_bd : ∀ d ∈ S,
      ((1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ))) *
        ∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)), (1 : ℝ) / ((m : ℝ) ^ 2) ≤
      (4 / Y) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) := by
    intro d hd
    have hd_pos : 0 < d := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).1
    have hd_r : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd_pos
    have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd_pos
    by_cases hdY : (d : ℝ) ≤ Y
    · set M := Nat.ceil (Y / (d : ℝ))
      have hM_ge : Y / (d : ℝ) ≤ (M : ℝ) := Nat.le_ceil _
      have hM1 : 1 ≤ M := by
        have h1 : (1 : ℝ) ≤ Y / (d : ℝ) := (one_le_div hd_r).mpr hdY
        have h2 : (1 : ℝ) ≤ (M : ℝ) := h1.trans hM_ge
        exact_mod_cast h2
      have hsub : (Finset.Icc 1 z).filter (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)) ⊆ Finset.Icc M z := by
        intro m hm
        obtain ⟨hmIcc, hmY⟩ := Finset.mem_filter.mp hm
        refine Finset.mem_Icc.mpr ⟨?_, (Finset.mem_Icc.mp hmIcc).2⟩
        exact Nat.ceil_le.mpr ((div_le_iff₀ hd_r).mpr (by linarith))
      have hsum_m : ∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)), (1 : ℝ) / ((m : ℝ) ^ 2) ≤
          2 * (d : ℝ) / Y := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
          (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) (fun _ _ _ => by positivity)
        have h2 := sum_inv_sq_tail_le (z := z) hM1
        have h3 : 2 / (M : ℝ) ≤ 2 * (d : ℝ) / Y := by
          have h4 := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) (div_pos hY hd_r) hM_ge
          linarith [show (2 : ℝ) / (Y / (d : ℝ)) = 2 * (d : ℝ) / Y by field_simp [hd_r.ne', hY.ne']]
        exact h1.trans (h2.trans h3)
      have hmul := mul_le_mul_of_nonneg_left hsum_m
        (show (0 : ℝ) ≤ (1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ)) by positivity)
      have heq : ((1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ))) * (2 * (d : ℝ) / Y) =
          (2 / Y) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) := by
        field_simp [hd_r.ne', hphi_pos.ne', hY.ne']
      have h24 : (2 / Y) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) ≤
          (4 / Y) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) :=
        mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right (by norm_num) hY.le) (by positivity)
      linarith
    · have hsum_m : ∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)), (1 : ℝ) / ((m : ℝ) ^ 2) ≤ 2 := by
        have h1 := Finset.sum_le_sum_of_subset_of_nonneg
          (Finset.filter_subset (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)) (Finset.Icc 1 z))
          (f := fun m : ℕ => (1 : ℝ) / ((m : ℝ) ^ 2)) (fun _ _ _ => by positivity)
        have h2 := sum_inv_sq_tail_le (M := 1) (z := z) le_rfl
        simp only [Nat.cast_one, div_one] at h2
        exact h1.trans h2
      have hmul := mul_le_mul_of_nonneg_left hsum_m
        (show (0 : ℝ) ≤ (1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ)) by positivity)
      have hinv : (1 : ℝ) / (d : ℝ) ≤ 1 / Y := one_div_le_one_div_of_le hY (by linarith)
      have heq : ((1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ))) * 2 =
          (2 * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) := by
        field_simp [hd_r.ne', hphi_pos.ne']
      have hstep : (2 * ((1 : ℝ) / (d : ℝ))) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) ≤
          (4 / Y) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        linarith [show (2 : ℝ) * (1 / Y) = 2 / Y by ring,
          show (2 : ℝ) / Y ≤ 4 / Y from div_le_div_of_nonneg_right (by norm_num) hY.le]
      linarith
  calc ∑ q ∈ P.image f, _
      ≤ ∑ d ∈ S, ((1 : ℝ) / (((d : ℝ) ^ 2) * (Nat.totient d : ℝ))) *
          ∑ m ∈ (Finset.Icc 1 z).filter (fun m : ℕ => Y ≤ (d : ℝ) * (m : ℝ)), (1 : ℝ) / ((m : ℝ) ^ 2) :=
        hle1.trans_eq hT_eq
    _ ≤ ∑ d ∈ S, (4 / Y) * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) := Finset.sum_le_sum hinner_bd
    _ = (4 / Y) * ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) := (Finset.mul_sum _ _ _).symm
    _ ≤ (4 / Y) * 5 := mul_le_mul_of_nonneg_left (sum_inv_mul_totient_le_five z) (by positivity)
    _ = 20 / Y := by ring

/-- Mobius formula `∑_{e ∣ D} μ(e) / e = φ(D) / D` for squarefree `D`. -/
private lemma sum_moebius_div_eq_totient_div :
    ∀ D : ℕ, Squarefree D →
      ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) / (e : ℝ) = (Nat.totient D : ℝ) / (D : ℝ) := by
  intro D
  induction D using Nat.strong_induction_on with
  | h D ih =>
    intro hsq
    have hDpos : 0 < D := Nat.pos_of_ne_zero hsq.ne_zero
    by_cases hD1 : D = 1
    · subst hD1; simp
    · set p := D.minFac
      have hp : p.Prime := Nat.minFac_prime hD1
      have hpD : p ∣ D := Nat.minFac_dvd D
      set k := D / p
      have hpk : p * k = D := Nat.mul_div_cancel' hpD
      have hk_pos : 0 < k := Nat.pos_of_mul_pos_left (by rwa [hpk] : 0 < p * k)
      have hk_lt : k < D := by
        have := hp.two_le
        have : 1 * k < p * k := Nat.mul_lt_mul_of_pos_right (by omega) hk_pos
        linarith
      have hk_sq : Squarefree k := hsq.squarefree_of_dvd (Nat.div_dvd_of_dvd hpD)
      have hcop : Nat.Coprime p k := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : Nat.gcd p k * Nat.gcd p k ∣ D := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left p k) (Nat.gcd_dvd_right p k)
          rwa [hpk] at h1
        exact Nat.isUnit_iff.mp (hsq _ hg)
      have hih := ih k hk_lt hk_sq
      have hmul_sum :
          ∑ e ∈ (p * k).divisors, ((μ e : ℤ) : ℝ) / (e : ℝ) =
          (∑ a ∈ p.divisors, ((μ a : ℤ) : ℝ) / (a : ℝ)) *
          (∑ b ∈ k.divisors, ((μ b : ℤ) : ℝ) / (b : ℝ)) := by
        rw [hcop.divisors_mul, Finset.sum_map]
        have h1 :
            ∑ x ∈ (p.divisors ×ˢ k.divisors).attach,
              ((μ (x.1.1 * x.1.2) : ℤ) : ℝ) / ((x.1.1 * x.1.2 : ℕ) : ℝ) =
            ∑ x ∈ p.divisors ×ˢ k.divisors,
              ((μ (x.1 * x.2) : ℤ) : ℝ) / ((x.1 * x.2 : ℕ) : ℝ) :=
          Finset.sum_attach (p.divisors ×ˢ k.divisors)
            (fun x : ℕ × ℕ => ((μ (x.1 * x.2) : ℤ) : ℝ) / ((x.1 * x.2 : ℕ) : ℝ))
        change ∑ x ∈ (p.divisors ×ˢ k.divisors).attach,
            ((μ (x.1.1 * x.1.2) : ℤ) : ℝ) / ((x.1.1 * x.1.2 : ℕ) : ℝ) = _
        rw [h1, Finset.sum_product, Finset.sum_mul]
        refine Finset.sum_congr rfl fun a ha => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun b hb => ?_
        have hacop : Nat.Coprime a b :=
          (hcop.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)).coprime_dvd_right
            (Nat.dvd_of_mem_divisors hb)
        rw [isMultiplicative_moebius.map_mul_of_coprime hacop, Int.cast_mul, Nat.cast_mul]
        ring
      have hp_sum : ∑ a ∈ p.divisors, ((μ a : ℤ) : ℝ) / (a : ℝ) =
          (Nat.totient p : ℝ) / (p : ℝ) := by
        rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, ArithmeticFunction.moebius_apply_one,
          ArithmeticFunction.moebius_apply_prime hp, Nat.totient_prime hp]
        have hp1 : 1 ≤ p := hp.one_le
        have hp_ne : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
        rw [Nat.cast_sub hp1]
        push_cast
        field_simp [hp_ne]
        ring
      rw [← hpk, hmul_sum, hp_sum, hih, Nat.totient_mul hcop, Nat.cast_mul, Nat.cast_mul]
      ring

private lemma card_mult_in_ap_Ioc_one {x M : ℕ} (hM : 1 ≤ M) :
    |((((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M])).card : ℝ) -
      ((x : ℝ) / 2) / (M : ℝ))| ≤ 3 := by
  have h1 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.card_mult_in_ap
    (x := x) (d := M) (k := 1) hM le_rfl (Nat.coprime_one_left M)
  have h2 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.card_mult_in_ap
    (x := x / 2) (d := M) (k := 1) hM le_rfl (Nat.coprime_one_left M)
  simp only [one_dvd, and_true, mul_one] at h1 h2
  let P : ℕ → Prop := fun n => n ≡ 1 [MOD M]
  have hdisj : Disjoint ((Finset.Icc 1 (x / 2)).filter P) ((Finset.Ioc (x / 2) x).filter P) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1).1
    omega
  have hunion : (Finset.Icc 1 x).filter P =
      (Finset.Icc 1 (x / 2)).filter P ∪ (Finset.Ioc (x / 2) x).filter P := by
    ext n; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨a1, a2⟩, hP⟩
      by_cases hle : n ≤ x / 2
      · exact Or.inl ⟨⟨a1, hle⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, a2⟩, hP⟩
    · rintro (⟨⟨a1, a2⟩, hP⟩ | ⟨⟨a1, a2⟩, hP⟩)
      · exact ⟨⟨a1, by omega⟩, hP⟩
      · exact ⟨⟨by omega, a2⟩, hP⟩
  have hcard_r : (((Finset.Ioc (x / 2) x).filter P).card : ℝ) =
      (((Finset.Icc 1 x).filter P).card : ℝ) - (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) := by
    have hcard : ((Finset.Icc 1 x).filter P).card =
        ((Finset.Icc 1 (x / 2)).filter P).card + ((Finset.Ioc (x / 2) x).filter P).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have : (((Finset.Icc 1 x).filter P).card : ℝ) =
        (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) + (((Finset.Ioc (x / 2) x).filter P).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  have hhalf_err : |((x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2) / (M : ℝ)| ≤ 1 := by
    have hM_ge1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
    have hnum_lo : (0 : ℝ) ≤ (x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2 := by
      have : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast Nat.mul_div_le x 2
      linarith
    have hnum_hi : (x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2 ≤ 1 := by
      have : (x : ℝ) ≤ (2 : ℝ) * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast (show x ≤ 2 * (x / 2) + 1 by omega)
      linarith
    rw [abs_of_nonneg (div_nonneg hnum_lo (by linarith)), div_le_one (by linarith)]
    linarith
  rw [hcard_r]
  have hdecomp :
      (((Finset.Icc 1 x).filter P).card : ℝ) - (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) -
        ((x : ℝ) / 2) / (M : ℝ) =
      ((((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) / (M : ℝ)) -
      ((((Finset.Icc 1 (x / 2)).filter P).card : ℝ) - ((x / 2 : ℕ) : ℝ) / (M : ℝ)) +
      ((x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2) / (M : ℝ) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (((((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) / (M : ℝ)) -
      ((((Finset.Icc 1 (x / 2)).filter P).card : ℝ) - ((x / 2 : ℕ) : ℝ) / (M : ℝ)))
    (((x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2) / (M : ℝ))
  have htri2 := abs_sub
    ((((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) / (M : ℝ))
    ((((Finset.Icc 1 (x / 2)).filter P).card : ℝ) - ((x / 2 : ℕ) : ℝ) / (M : ℝ))
  linarith

private lemma sum_triple_rem_le {z : ℕ} {K : ℝ} (hK : 1 ≤ K) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let f : ℕ → ℝ := fun e => if (e : ℝ) < K then 3 else K / (e : ℝ)
    ∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
      f (g * e₁ * e₂) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) ≤
      1875 * (1 + Real.log K) ^ 3 := by
  intro S f
  have hKpos : 0 < K := by linarith
  have hlogK_nn : 0 ≤ Real.log K := Real.log_nonneg hK
  have h1logK : 1 ≤ 1 + Real.log K := by linarith
  set Kf := Nat.floor K
  have hKf1 : 1 ≤ Kf := Nat.le_floor (by exact_mod_cast hK)
  have hKf_le : (Kf : ℝ) ≤ K := Nat.floor_le hKpos.le
  have hSK_bd : ∑ k ∈ S.filter (fun k : ℕ => (k : ℝ) < K), (1 : ℝ) / (Nat.totient k : ℝ) ≤
      5 * (1 + Real.log K) := by
    have hsub : S.filter (fun k : ℕ => (k : ℝ) < K) ⊆ (Finset.Icc 1 Kf).filter Squarefree := by
      intro k hk
      obtain ⟨hkS, hkK⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkIcc, hksq⟩ := Finset.mem_filter.mp hkS
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨(Finset.mem_Icc.mp hkIcc).1,
        Nat.le_floor hkK.le⟩, hksq⟩
    have h1 := Finset.sum_le_sum_of_subset_of_nonneg hsub
      (f := fun k : ℕ => (1 : ℝ) / (Nat.totient k : ℝ)) (fun _ _ _ => by positivity)
    have h2 := sum_inv_totient_sqf_le hKf1
    have hlog_le : Real.log (Kf : ℝ) ≤ Real.log K :=
      Real.log_le_log (by exact_mod_cast hKf1) hKf_le
    linarith
  have h5_all : ∑ k ∈ S, (1 : ℝ) / ((k : ℝ) * (Nat.totient k : ℝ)) ≤ 5 :=
    sum_inv_mul_totient_le_five z
  -- Split the triple sum pointwise into 4 pieces
  have hpt : ∀ g ∈ S, ∀ e₁ ∈ S, ∀ e₂ ∈ S,
      f (g * e₁ * e₂) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) ≤
      (if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K then
        3 / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) else 0) +
      (if K ≤ (g : ℝ) then
        K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
          ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) +
      (if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
        K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
          ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) +
      (if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
        K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
          ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) := by
    intro g hg e₁ he₁ e₂ he₂
    have hg1 : 1 ≤ g := (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
    have he1 : 1 ≤ e₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
    have he2 : 1 ≤ e₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp he₂).1).1
    have hg_r : (1 : ℝ) ≤ (g : ℝ) := by exact_mod_cast hg1
    have he1_r : (1 : ℝ) ≤ (e₁ : ℝ) := by exact_mod_cast he1
    have he2_r : (1 : ℝ) ≤ (e₂ : ℝ) := by exact_mod_cast he2
    have hnn0 : (0 : ℝ) ≤ if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K then
        3 / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) else 0 := by
      split_ifs <;> positivity
    have hnn1 : (0 : ℝ) ≤ if K ≤ (g : ℝ) then
        K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
          ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0 := by
      split_ifs <;> positivity
    have hnn2 : (0 : ℝ) ≤ if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
        K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
          ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0 := by
      split_ifs <;> positivity
    have hnn3 : (0 : ℝ) ≤ if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
        K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
          ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0 := by
      split_ifs <;> positivity
    dsimp only [f]
    by_cases hlt : ((g * e₁ * e₂ : ℕ) : ℝ) < K
    · rw [if_pos hlt]
      have hcast : ((g * e₁ * e₂ : ℕ) : ℝ) = (g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ) := by push_cast; ring
      rw [hcast] at hlt
      have h1 : (g : ℝ) < K := by
        have ha : (g : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) := le_mul_of_one_le_right (by linarith) he1_r
        have hb : (g : ℝ) * (e₁ : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ) :=
          le_mul_of_one_le_right (by positivity) he2_r
        linarith
      have h2 : (e₁ : ℝ) < K := by
        have ha : (e₁ : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) := le_mul_of_one_le_left (by linarith) hg_r
        have hb : (g : ℝ) * (e₁ : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ) :=
          le_mul_of_one_le_right (by positivity) he2_r
        linarith
      have h3 : (e₂ : ℝ) < K := by
        have ha : (1 : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) := one_le_mul_of_one_le_of_one_le hg_r he1_r
        have hb : (e₂ : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ) := le_mul_of_one_le_left (by linarith) ha
        linarith
      have hcond : (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K := ⟨h1, h2, h3⟩
      rw [if_pos hcond]
      linarith
    · rw [if_neg hlt]
      have hge : K ≤ (g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ) := by
        have hcast : ((g * e₁ * e₂ : ℕ) : ℝ) = (g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ) := by push_cast; ring
        linarith
      have hval : K / ((g * e₁ * e₂ : ℕ) : ℝ) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) =
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) := by
        push_cast; ring
      rw [hval]
      by_cases hgK : K ≤ (g : ℝ)
      · rw [if_pos hgK]; linarith
      · have hg_lt : (g : ℝ) < K := by linarith
        by_cases hge1 : K ≤ (g : ℝ) * (e₁ : ℝ)
        · have hdiv1 : K / (g : ℝ) ≤ (e₁ : ℝ) := (div_le_iff₀ (by linarith)).mpr (by linarith)
          have h2eq : (if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) := if_pos ⟨hg_lt, hdiv1⟩
          linarith
        · have he1_lt : (e₁ : ℝ) < K := by
            have ha : (e₁ : ℝ) ≤ (g : ℝ) * (e₁ : ℝ) := le_mul_of_one_le_left (by linarith) hg_r
            linarith
          have hdiv2 : K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) :=
            (div_le_iff₀ (by positivity)).mpr (by rw [mul_comm]; exact hge)
          have h3eq : (if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) := if_pos ⟨hg_lt, he1_lt, hdiv2⟩
          linarith
  have hsum_le :
      ∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        f (g * e₁ * e₂) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) ≤
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K then
          3 / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) else 0) +
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if K ≤ (g : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) +
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) +
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) := by
    simp_rw [← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun e₁ he₁ => Finset.sum_le_sum fun e₂ he₂ =>
      hpt g hg e₁ he₁ e₂ he₂
  -- Bound piece 0
  have hp0 :
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K then
          3 / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) else 0) ≤
      375 * (1 + Real.log K) ^ 3 := by
    have heq : (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K then
          3 / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) else 0) =
        3 * (∑ k ∈ S.filter (fun k : ℕ => (k : ℝ) < K), (1 : ℝ) / (Nat.totient k : ℝ)) ^ 3 := by
      have hfactor : ∀ g ∈ S, ∀ e₁ ∈ S, ∀ e₂ ∈ S,
          (if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ (e₂ : ℝ) < K then
            3 / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) else 0) =
          3 * ((if (g : ℝ) < K then (1 : ℝ) / (Nat.totient g : ℝ) else 0) *
               ((if (e₁ : ℝ) < K then (1 : ℝ) / (Nat.totient e₁ : ℝ) else 0) *
                (if (e₂ : ℝ) < K then (1 : ℝ) / (Nat.totient e₂ : ℝ) else 0))) := by
        intro g _ e₁ _ e₂ _
        by_cases h1 : (g : ℝ) < K <;> by_cases h2 : (e₁ : ℝ) < K <;> by_cases h3 : (e₂ : ℝ) < K <;>
          simp [h1, h2, h3] <;> ring
      rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun e₁ he₁ =>
        Finset.sum_congr rfl fun e₂ he₂ => hfactor g hg e₁ he₁ e₂ he₂]
      simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [← Finset.sum_mul, ← Finset.sum_filter]
      ring
    rw [heq]
    have hnn : 0 ≤ ∑ k ∈ S.filter (fun k : ℕ => (k : ℝ) < K), (1 : ℝ) / (Nat.totient k : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hcube := pow_le_pow_left₀ hnn hSK_bd 3
    linarith [show (5 * (1 + Real.log K)) ^ 3 = 125 * (1 + Real.log K) ^ 3 by ring]
  -- Bound piece 1
  have hp1 :
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if K ≤ (g : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) ≤ 500 := by
    have heq : (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if K ≤ (g : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
        K * (∑ g ∈ S.filter (fun g : ℕ => K ≤ (g : ℝ)), (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ))) *
          (∑ e₁ ∈ S, (1 : ℝ) / ((e₁ : ℝ) * (Nat.totient e₁ : ℝ))) *
          (∑ e₂ ∈ S, (1 : ℝ) / ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) := by
      have hfactor : ∀ g ∈ S, ∀ e₁ ∈ S, ∀ e₂ ∈ S,
          (if K ≤ (g : ℝ) then
            K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
              ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
          K * ((if K ≤ (g : ℝ) then (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) else 0) *
               (((1 : ℝ) / ((e₁ : ℝ) * (Nat.totient e₁ : ℝ))) *
                ((1 : ℝ) / ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))))) := by
        intro g _ e₁ _ e₂ _
        by_cases h1 : K ≤ (g : ℝ) <;> simp [h1] <;> ring
      rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun e₁ he₁ =>
        Finset.sum_congr rfl fun e₂ he₂ => hfactor g hg e₁ he₁ e₂ he₂]
      simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
      ring
    rw [heq]
    have ht := sum_inv_mul_totient_tail_le (z := z) hKpos
    have hnn1 : 0 ≤ ∑ g ∈ S.filter (fun g : ℕ => K ≤ (g : ℝ)), (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hnn2 : 0 ≤ ∑ e ∈ S, (1 : ℝ) / ((e : ℝ) * (Nat.totient e : ℝ)) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hA : K * (∑ g ∈ S.filter (fun g : ℕ => K ≤ (g : ℝ)), (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ))) ≤ 20 := by
      have h1 := mul_le_mul_of_nonneg_left ht hKpos.le
      have h2 : K * (20 / K) = 20 := by field_simp [hKpos.ne']
      linarith
    have hB : K * (∑ g ∈ S.filter (fun g : ℕ => K ≤ (g : ℝ)), (1 : ℝ) / ((g : ℝ) * (Nat.totient g : ℝ))) *
        (∑ e₁ ∈ S, (1 : ℝ) / ((e₁ : ℝ) * (Nat.totient e₁ : ℝ))) ≤ 100 := by
      have h1 := mul_le_mul hA h5_all hnn2 (by norm_num)
      linarith
    have hC := mul_le_mul hB h5_all hnn2 (by norm_num)
    linarith
  -- Bound piece 2
  have hp2 :
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) ≤ 500 * (1 + Real.log K) := by
    have houter : ∀ g ∈ S,
        (∑ e₁ ∈ S, ∑ e₂ ∈ S,
          if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
            K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
              ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) ≤
        if (g : ℝ) < K then 100 * ((1 : ℝ) / (Nat.totient g : ℝ)) else 0 := by
      intro g hg
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      by_cases hgK : (g : ℝ) < K
      · rw [if_pos hgK]
        have heq : (∑ e₁ ∈ S, ∑ e₂ ∈ S,
            if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
            (K / ((g : ℝ) * (Nat.totient g : ℝ))) *
              (∑ e₁ ∈ S.filter (fun e₁ : ℕ => K / (g : ℝ) ≤ (e₁ : ℝ)), (1 : ℝ) / ((e₁ : ℝ) * (Nat.totient e₁ : ℝ))) *
              (∑ e₂ ∈ S, (1 : ℝ) / ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) := by
          have hf : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
              (if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
                K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                  ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
              (K / ((g : ℝ) * (Nat.totient g : ℝ))) *
                ((if K / (g : ℝ) ≤ (e₁ : ℝ) then (1 : ℝ) / ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) else 0) *
                  ((1 : ℝ) / ((e₂ : ℝ) * (Nat.totient e₂ : ℝ)))) := by
            intro e₁ _ e₂ _
            by_cases h1 : K / (g : ℝ) ≤ (e₁ : ℝ) <;> simp [hgK, h1] <;> ring
          rw [Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => hf e₁ he₁ e₂ he₂]
          simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.sum_filter]
          ring
        rw [heq]
        have ht := sum_inv_mul_totient_tail_le (z := z) (div_pos hKpos hg_pos)
        have hnn2 : 0 ≤ ∑ e₂ ∈ S, (1 : ℝ) / ((e₂ : ℝ) * (Nat.totient e₂ : ℝ)) :=
          Finset.sum_nonneg fun _ _ => by positivity
        have hA : (K / ((g : ℝ) * (Nat.totient g : ℝ))) *
            (∑ e₁ ∈ S.filter (fun e₁ : ℕ => K / (g : ℝ) ≤ (e₁ : ℝ)), (1 : ℝ) / ((e₁ : ℝ) * (Nat.totient e₁ : ℝ))) ≤
            20 * ((1 : ℝ) / (Nat.totient g : ℝ)) := by
          have h1 := mul_le_mul_of_nonneg_left ht
            (show (0 : ℝ) ≤ K / ((g : ℝ) * (Nat.totient g : ℝ)) by positivity)
          have h2 : (K / ((g : ℝ) * (Nat.totient g : ℝ))) * (20 / (K / (g : ℝ))) =
              20 * ((1 : ℝ) / (Nat.totient g : ℝ)) := by
            field_simp [hKpos.ne', hg_pos.ne']
          linarith
        have hB := mul_le_mul hA h5_all hnn2 (by positivity)
        linarith
      · rw [if_neg hgK]
        have hzero : ∀ e₁ ∈ S, ∀ e₂ ∈ S,
            (if (g : ℝ) < K ∧ K / (g : ℝ) ≤ (e₁ : ℝ) then
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) = 0 := by
          intro e₁ _ e₂ _; rw [if_neg (fun h => hgK h.1)]
        rw [Finset.sum_congr rfl fun e₁ he₁ => Finset.sum_congr rfl fun e₂ he₂ => hzero e₁ he₁ e₂ he₂]
        simp
    calc ∑ g ∈ S, _
        ≤ ∑ g ∈ S, (if (g : ℝ) < K then 100 * ((1 : ℝ) / (Nat.totient g : ℝ)) else 0) :=
          Finset.sum_le_sum houter
      _ = 100 * ∑ g ∈ S.filter (fun g : ℕ => (g : ℝ) < K), (1 : ℝ) / (Nat.totient g : ℝ) := by
          rw [← Finset.sum_filter, ← Finset.mul_sum]
      _ ≤ 100 * (5 * (1 + Real.log K)) := mul_le_mul_of_nonneg_left hSK_bd (by norm_num)
      _ = 500 * (1 + Real.log K) := by ring
  -- Bound piece 3
  have hp3 :
      (∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
          K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
            ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) ≤ 500 * (1 + Real.log K) ^ 2 := by
    have hinner : ∀ g ∈ S, ∀ e₁ ∈ S,
        (∑ e₂ ∈ S,
          if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
            K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
              ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) ≤
        if (g : ℝ) < K ∧ (e₁ : ℝ) < K then
          20 * (((1 : ℝ) / (Nat.totient g : ℝ)) * ((1 : ℝ) / (Nat.totient e₁ : ℝ))) else 0 := by
      intro g hg e₁ he₁
      have hg_pos : (0 : ℝ) < (g : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hg).1).1
      have he1_pos : (0 : ℝ) < (e₁ : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp he₁).1).1
      by_cases hge : (g : ℝ) < K ∧ (e₁ : ℝ) < K
      · rw [if_pos hge]
        have heq : (∑ e₂ ∈ S,
            if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) =
            (K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)))) *
              ∑ e₂ ∈ S.filter (fun e₂ : ℕ => K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ)),
                (1 : ℝ) / ((e₂ : ℝ) * (Nat.totient e₂ : ℝ)) := by
          conv_rhs => rw [Finset.sum_filter, Finset.mul_sum]
          refine Finset.sum_congr rfl fun e₂ _ => ?_
          by_cases h2 : K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) <;> simp [hge.1, hge.2, h2] <;> ring
        rw [heq]
        have ht := sum_inv_mul_totient_tail_le (z := z) (div_pos hKpos (mul_pos hg_pos he1_pos))
        have h1 := mul_le_mul_of_nonneg_left ht
          (show (0 : ℝ) ≤ K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ))) by positivity)
        have h2 : (K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)))) *
            (20 / (K / ((g : ℝ) * (e₁ : ℝ)))) =
            20 * (((1 : ℝ) / (Nat.totient g : ℝ)) * ((1 : ℝ) / (Nat.totient e₁ : ℝ))) := by
          field_simp [hKpos.ne', hg_pos.ne', he1_pos.ne']
        linarith
      · rw [if_neg hge]
        have hzero : ∀ e₂ ∈ S,
            (if (g : ℝ) < K ∧ (e₁ : ℝ) < K ∧ K / ((g : ℝ) * (e₁ : ℝ)) ≤ (e₂ : ℝ) then
              K / (((g : ℝ) * (Nat.totient g : ℝ)) * ((e₁ : ℝ) * (Nat.totient e₁ : ℝ)) *
                ((e₂ : ℝ) * (Nat.totient e₂ : ℝ))) else 0) = 0 := by
          intro e₂ _; rw [if_neg (fun h => hge ⟨h.1, h.2.1⟩)]
        rw [Finset.sum_congr rfl hzero]; simp
    have hsum3 :
        ∑ g ∈ S, ∑ e₁ ∈ S, (if (g : ℝ) < K ∧ (e₁ : ℝ) < K then
          20 * (((1 : ℝ) / (Nat.totient g : ℝ)) * ((1 : ℝ) / (Nat.totient e₁ : ℝ))) else 0) =
        20 * (∑ k ∈ S.filter (fun k : ℕ => (k : ℝ) < K), (1 : ℝ) / (Nat.totient k : ℝ)) ^ 2 := by
      have hf : ∀ g ∈ S, ∀ e₁ ∈ S,
          (if (g : ℝ) < K ∧ (e₁ : ℝ) < K then
            20 * (((1 : ℝ) / (Nat.totient g : ℝ)) * ((1 : ℝ) / (Nat.totient e₁ : ℝ))) else 0) =
          20 * ((if (g : ℝ) < K then (1 : ℝ) / (Nat.totient g : ℝ) else 0) *
                (if (e₁ : ℝ) < K then (1 : ℝ) / (Nat.totient e₁ : ℝ) else 0)) := by
        intro g _ e₁ _
        by_cases h1 : (g : ℝ) < K <;> by_cases h2 : (e₁ : ℝ) < K <;> simp [h1, h2] <;> ring
      rw [Finset.sum_congr rfl fun g hg => Finset.sum_congr rfl fun e₁ he₁ => hf g hg e₁ he₁]
      simp_rw [← Finset.mul_sum]
      congr 1
      simp_rw [← Finset.sum_mul, ← Finset.sum_filter]
      ring
    have hnn : 0 ≤ ∑ k ∈ S.filter (fun k : ℕ => (k : ℝ) < K), (1 : ℝ) / (Nat.totient k : ℝ) :=
      Finset.sum_nonneg fun _ _ => by positivity
    have hsq := pow_le_pow_left₀ hnn hSK_bd 2
    calc ∑ g ∈ S, ∑ e₁ ∈ S, _
        ≤ ∑ g ∈ S, ∑ e₁ ∈ S, (if (g : ℝ) < K ∧ (e₁ : ℝ) < K then
            20 * (((1 : ℝ) / (Nat.totient g : ℝ)) * ((1 : ℝ) / (Nat.totient e₁ : ℝ))) else 0) :=
          Finset.sum_le_sum fun g hg => Finset.sum_le_sum fun e₁ he₁ => hinner g hg e₁ he₁
      _ = 20 * (∑ k ∈ S.filter (fun k : ℕ => (k : ℝ) < K), (1 : ℝ) / (Nat.totient k : ℝ)) ^ 2 := hsum3
      _ ≤ 20 * (5 * (1 + Real.log K)) ^ 2 := mul_le_mul_of_nonneg_left hsq (by norm_num)
      _ = 500 * (1 + Real.log K) ^ 2 := by ring
  have h1_le_3 : (1 : ℝ) ≤ (1 + Real.log K) ^ 3 := one_le_pow₀ h1logK
  have h1_le_2 : (1 + Real.log K) ≤ (1 + Real.log K) ^ 3 := by
    calc (1 + Real.log K) = (1 + Real.log K) ^ 1 := (pow_one _).symm
      _ ≤ (1 + Real.log K) ^ 3 := pow_le_pow_right₀ h1logK (by norm_num)
  have h2_le_3 : (1 + Real.log K) ^ 2 ≤ (1 + Real.log K) ^ 3 :=
    pow_le_pow_right₀ h1logK (by norm_num)
  linarith

private lemma coprime_split_prod_eq {a b c : ℕ} (hcop : Nat.Coprime b c) (hdvd : a ∣ b * c) :
    Nat.gcd a b * Nat.gcd a c = a := by
  have hcop_g : Nat.Coprime (Nat.gcd a b) (Nat.gcd a c) :=
    (hcop.coprime_dvd_left (Nat.gcd_dvd_right a b)).coprime_dvd_right (Nat.gcd_dvd_right a c)
  have hd1 : Nat.gcd a b * Nat.gcd a c ∣ a :=
    hcop_g.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left a b) (Nat.gcd_dvd_left a c)
  have hd2 : a ∣ Nat.gcd a b * Nat.gcd a c := by
    have h1 : a ∣ a * c := dvd_mul_right a c
    have h2 : a ∣ b * c := hdvd
    have h3 : a ∣ Nat.gcd (a * c) (b * c) := Nat.dvd_gcd h1 h2
    rw [Nat.gcd_mul_right] at h3
    have h4 : a ∣ Nat.gcd a b * a := dvd_mul_left a _
    have h5 : a ∣ Nat.gcd (Nat.gcd a b * a) (Nat.gcd a b * c) := Nat.dvd_gcd h4 h3
    rwa [Nat.gcd_mul_left] at h5
  exact Nat.dvd_antisymm hd1 hd2

private lemma sum_lcm_divisors_le_sixfold {z : ℕ} (f : ℕ → ℝ) (hf : ∀ n, 0 ≤ f n) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    ∑ d₁ ∈ S, ∑ d₂ ∈ S, ((1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) *
      ∑ e ∈ (Nat.lcm d₁ d₂).divisors, f e ≤
    (∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ)) ^ 3 *
      ∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        f (g * e₁ * e₂) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) := by
  intro S
  let P := (S ×ˢ S).sigma (fun p => (Nat.lcm p.1 p.2).divisors)
  let phi6 : (p : ℕ × ℕ) × ℕ → (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) := fun x =>
    let d₁ := x.1.1
    let d₂ := x.1.2
    let e := x.2
    let g := Nat.gcd d₁ d₂
    let u := d₁ / g
    let v := d₂ / g
    let m := Nat.lcm d₁ d₂ / e
    ((Nat.gcd g e, Nat.gcd u e, Nat.gcd v e), (Nat.gcd g m, Nat.gcd u m, Nat.gcd v m))
  let val6 : (ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ) → ℝ := fun q =>
    (f (q.1.1 * q.1.2.1 * q.1.2.2) /
      ((Nat.totient q.1.1 : ℝ) * (Nat.totient q.1.2.1 : ℝ) * (Nat.totient q.1.2.2 : ℝ))) *
    ((1 : ℝ) / ((Nat.totient q.2.1 : ℝ) * (Nat.totient q.2.2.1 : ℝ) * (Nat.totient q.2.2.2 : ℝ)))
  have hS_props : ∀ k ∈ S, 0 < k ∧ k ≤ z ∧ Squarefree k := fun k hk =>
    ⟨(Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1,
     (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2,
     (Finset.mem_filter.mp hk).2⟩
  have htriple : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      let g := Nat.gcd d₁ d₂
      let u := d₁ / g
      let v := d₂ / g
      g ∈ S ∧ u ∈ S ∧ v ∈ S ∧
      Nat.Coprime g u ∧ Nat.Coprime g v ∧ Nat.Coprime u v ∧
      g * u = d₁ ∧ g * v = d₂ ∧ g * u * v = Nat.lcm d₁ d₂ ∧ Squarefree (Nat.lcm d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    obtain ⟨h1p, h1l, h1sq⟩ := hS_props d₁ hd₁
    obtain ⟨h2p, h2l, h2sq⟩ := hS_props d₂ hd₂
    set g := Nat.gcd d₁ d₂
    set u := d₁ / g
    set v := d₂ / g
    have hgp : 0 < g := Nat.gcd_pos_of_pos_left d₂ h1p
    have hgu : g * u = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have hgv : g * v = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hup : 0 < u := Nat.pos_of_mul_pos_left (by rwa [hgu] : 0 < g * u)
    have hvp : 0 < v := Nat.pos_of_mul_pos_left (by rwa [hgv] : 0 < g * v)
    have hgS : g ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hgp, (Nat.le_of_dvd h1p (Nat.gcd_dvd_left d₁ d₂)).trans h1l⟩,
      h1sq.squarefree_of_dvd (Nat.gcd_dvd_left d₁ d₂)⟩
    have huS : u ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hup, (Nat.div_le_self d₁ g).trans h1l⟩,
      h1sq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_left d₁ d₂))⟩
    have hvS : v ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hvp, (Nat.div_le_self d₂ g).trans h2l⟩,
      h2sq.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂))⟩
    have hc_gu : Nat.Coprime g u := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg2 : Nat.gcd g u * Nat.gcd g u ∣ d₁ := by
        have := mul_dvd_mul (Nat.gcd_dvd_left g u) (Nat.gcd_dvd_right g u); rwa [hgu] at this
      exact Nat.isUnit_iff.mp (h1sq _ hg2)
    have hc_gv : Nat.Coprime g v := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg2 : Nat.gcd g v * Nat.gcd g v ∣ d₂ := by
        have := mul_dvd_mul (Nat.gcd_dvd_left g v) (Nat.gcd_dvd_right g v); rwa [hgv] at this
      exact Nat.isUnit_iff.mp (h2sq _ hg2)
    have hc_uv : Nat.Coprime u v := Nat.coprime_div_gcd_div_gcd hgp
    have hlcm : g * u * v = Nat.lcm d₁ d₂ := by
      have hmul : g * (g * u * v) = g * Nat.lcm d₁ d₂ := by
        calc g * (g * u * v) = (g * u) * (g * v) := by ring
          _ = d₁ * d₂ := by rw [hgu, hgv]
          _ = g * Nat.lcm d₁ d₂ := (Nat.gcd_mul_lcm d₁ d₂).symm
      exact Nat.eq_of_mul_eq_mul_left hgp hmul
    have hsq_lcm : Squarefree (Nat.lcm d₁ d₂) := by
      rw [← hlcm]
      have hsq_gu : Squarefree (g * u) := (Nat.squarefree_mul hc_gu).mpr ⟨(hS_props g hgS).2.2, (hS_props u huS).2.2⟩
      exact (Nat.squarefree_mul (hc_gv.mul_left hc_uv)).mpr ⟨hsq_gu, (hS_props v hvS).2.2⟩
    exact ⟨hgS, huS, hvS, hc_gu, hc_gv, hc_uv, hgu, hgv, hlcm, hsq_lcm⟩
  have hmem_props : ∀ x ∈ P,
      phi6 x ∈ (S ×ˢ (S ×ˢ S)) ×ˢ (S ×ˢ (S ×ˢ S)) ∧
      ((phi6 x).1.1 * (phi6 x).1.2.1 * (phi6 x).1.2.2 = x.2) ∧
      ((phi6 x).1.1 * (phi6 x).2.1 = Nat.gcd x.1.1 x.1.2) ∧
      ((phi6 x).1.2.1 * (phi6 x).2.2.1 = x.1.1 / Nat.gcd x.1.1 x.1.2) ∧
      ((phi6 x).1.2.2 * (phi6 x).2.2.2 = x.1.2 / Nat.gcd x.1.1 x.1.2) ∧
      (val6 (phi6 x) = f x.2 / (Nat.totient (Nat.lcm x.1.1 x.1.2) : ℝ)) := by
    rintro ⟨⟨d₁, d₂⟩, e⟩ hx
    obtain ⟨hp, he⟩ := Finset.mem_sigma.mp hx
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    obtain ⟨hgS, huS, hvS, hc_gu, hc_gv, hc_uv, hgu, hgv, hlcm, hsq_lcm⟩ := htriple d₁ hd₁ d₂ hd₂
    set g := Nat.gcd d₁ d₂
    set u := d₁ / g
    set v := d₂ / g
    set D := Nat.lcm d₁ d₂
    set m := D / e
    have hDpos : 0 < D := Nat.lcm_pos (hS_props d₁ hd₁).1 (hS_props d₂ hd₂).1
    have heD : e ∣ D := Nat.dvd_of_mem_divisors he
    have hem : e * m = D := Nat.mul_div_cancel' heD
    have hc_em : Nat.Coprime e m := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg2 : Nat.gcd e m * Nat.gcd e m ∣ D := by
        have := mul_dvd_mul (Nat.gcd_dvd_left e m) (Nat.gcd_dvd_right e m); rwa [hem] at this
      exact Nat.isUnit_iff.mp (hsq_lcm _ hg2)
    have hge : Nat.gcd g e * Nat.gcd g m = g :=
      coprime_split_prod_eq hc_em (by rw [hem, ← hlcm]; exact dvd_mul_of_dvd_left (dvd_mul_right g u) v)
    have hue : Nat.gcd u e * Nat.gcd u m = u :=
      coprime_split_prod_eq hc_em (by rw [hem, ← hlcm]; exact dvd_mul_of_dvd_left (dvd_mul_left u g) v)
    have hve : Nat.gcd v e * Nat.gcd v m = v :=
      coprime_split_prod_eq hc_em (by rw [hem, ← hlcm]; exact dvd_mul_left v (g * u))
    have he_eq : Nat.gcd g e * Nat.gcd u e * Nat.gcd v e = e := by
      have h1 : Nat.gcd e (g * u) * Nat.gcd e v = e :=
        coprime_split_prod_eq (hc_gv.mul_left hc_uv) (by rw [hlcm]; exact heD)
      have h2 : Nat.gcd (Nat.gcd e (g * u)) g * Nat.gcd (Nat.gcd e (g * u)) u = Nat.gcd e (g * u) :=
        coprime_split_prod_eq hc_gu (Nat.gcd_dvd_right e (g * u))
      have h2a : Nat.gcd (Nat.gcd e (g * u)) g = Nat.gcd g e := by
        rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right g u), Nat.gcd_comm]
      have h2b : Nat.gcd (Nat.gcd e (g * u)) u = Nat.gcd u e := by
        rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left u g), Nat.gcd_comm]
      rw [h2a, h2b] at h2
      rw [h2, Nat.gcd_comm v e]; exact h1
    have hm_eq : Nat.gcd g m * Nat.gcd u m * Nat.gcd v m = m := by
      have hmD : m ∣ D := Nat.div_dvd_of_dvd heD
      have h1 : Nat.gcd m (g * u) * Nat.gcd m v = m :=
        coprime_split_prod_eq (hc_gv.mul_left hc_uv) (by rw [hlcm]; exact hmD)
      have h2 : Nat.gcd (Nat.gcd m (g * u)) g * Nat.gcd (Nat.gcd m (g * u)) u = Nat.gcd m (g * u) :=
        coprime_split_prod_eq hc_gu (Nat.gcd_dvd_right m (g * u))
      have h2a : Nat.gcd (Nat.gcd m (g * u)) g = Nat.gcd g m := by
        rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_right g u), Nat.gcd_comm]
      have h2b : Nat.gcd (Nat.gcd m (g * u)) u = Nat.gcd u m := by
        rw [Nat.gcd_assoc, Nat.gcd_eq_right (dvd_mul_left u g), Nat.gcd_comm]
      rw [h2a, h2b] at h2
      rw [h2, Nat.gcd_comm v m]; exact h1
    have hdivS : ∀ a ∈ S, ∀ b : ℕ, Nat.gcd a b ∈ S := by
      intro a ha b
      obtain ⟨hap, hal, hasq⟩ := hS_props a ha
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.gcd_pos_of_pos_left b hap,
        (Nat.le_of_dvd hap (Nat.gcd_dvd_left a b)).trans hal⟩, hasq.squarefree_of_dvd (Nat.gcd_dvd_left a b)⟩
    have hphi_D : Nat.totient D =
        Nat.totient (Nat.gcd g e) * Nat.totient (Nat.gcd u e) * Nat.totient (Nat.gcd v e) *
        (Nat.totient (Nat.gcd g m) * Nat.totient (Nat.gcd u m) * Nat.totient (Nat.gcd v m)) := by
      have h1 : Nat.totient D = Nat.totient e * Nat.totient m := by rw [← hem, Nat.totient_mul hc_em]
      have hc12e : Nat.Coprime (Nat.gcd g e) (Nat.gcd u e) :=
        (hc_gu.coprime_dvd_left (Nat.gcd_dvd_left g e)).coprime_dvd_right (Nat.gcd_dvd_left u e)
      have hc13e : Nat.Coprime (Nat.gcd g e) (Nat.gcd v e) :=
        (hc_gv.coprime_dvd_left (Nat.gcd_dvd_left g e)).coprime_dvd_right (Nat.gcd_dvd_left v e)
      have hc23e : Nat.Coprime (Nat.gcd u e) (Nat.gcd v e) :=
        (hc_uv.coprime_dvd_left (Nat.gcd_dvd_left u e)).coprime_dvd_right (Nat.gcd_dvd_left v e)
      have h2 : Nat.totient e = Nat.totient (Nat.gcd g e) * Nat.totient (Nat.gcd u e) * Nat.totient (Nat.gcd v e) := by
        conv_lhs => rw [← he_eq]
        rw [Nat.totient_mul (hc13e.mul_left hc23e), Nat.totient_mul hc12e]
      have hc12m : Nat.Coprime (Nat.gcd g m) (Nat.gcd u m) :=
        (hc_gu.coprime_dvd_left (Nat.gcd_dvd_left g m)).coprime_dvd_right (Nat.gcd_dvd_left u m)
      have hc13m : Nat.Coprime (Nat.gcd g m) (Nat.gcd v m) :=
        (hc_gv.coprime_dvd_left (Nat.gcd_dvd_left g m)).coprime_dvd_right (Nat.gcd_dvd_left v m)
      have hc23m : Nat.Coprime (Nat.gcd u m) (Nat.gcd v m) :=
        (hc_uv.coprime_dvd_left (Nat.gcd_dvd_left u m)).coprime_dvd_right (Nat.gcd_dvd_left v m)
      have h3 : Nat.totient m = Nat.totient (Nat.gcd g m) * Nat.totient (Nat.gcd u m) * Nat.totient (Nat.gcd v m) := by
        conv_lhs => rw [← hm_eq]
        rw [Nat.totient_mul (hc13m.mul_left hc23m), Nat.totient_mul hc12m]
      rw [h1, h2, h3]
    refine ⟨Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨hdivS g hgS e, Finset.mem_product.mpr ⟨hdivS u huS e, hdivS v hvS e⟩⟩,
        Finset.mem_product.mpr ⟨hdivS g hgS m, Finset.mem_product.mpr ⟨hdivS u huS m, hdivS v hvS m⟩⟩⟩,
      he_eq, hge, hue, hve, ?_⟩
    dsimp only [val6, phi6]
    rw [he_eq, hphi_D]
    push_cast
    ring
  have hinj : Set.InjOn phi6 (↑P : Set ((p : ℕ × ℕ) × ℕ)) := by
    intro x hx y hy heq
    obtain ⟨_, hxe, hxg, hxu, hxv, _⟩ := hmem_props x hx
    obtain ⟨_, hye, hyg, hyu, hyv, _⟩ := hmem_props y hy
    have he_eq : x.2 = y.2 := by rw [← hxe, ← hye, heq]
    have hg_eq : Nat.gcd x.1.1 x.1.2 = Nat.gcd y.1.1 y.1.2 := by rw [← hxg, ← hyg, heq]
    have hu_eq : x.1.1 / Nat.gcd x.1.1 x.1.2 = y.1.1 / Nat.gcd y.1.1 y.1.2 := by rw [← hxu, ← hyu, heq]
    have hv_eq : x.1.2 / Nat.gcd x.1.1 x.1.2 = y.1.2 / Nat.gcd y.1.1 y.1.2 := by rw [← hxv, ← hyv, heq]
    have hd1 : x.1.1 = y.1.1 := by
      calc x.1.1 = Nat.gcd x.1.1 x.1.2 * (x.1.1 / Nat.gcd x.1.1 x.1.2) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)).symm
        _ = Nat.gcd y.1.1 y.1.2 * (y.1.1 / Nat.gcd y.1.1 y.1.2) := by rw [hu_eq, hg_eq]
        _ = y.1.1 := Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
    have hd2 : x.1.2 = y.1.2 := by
      calc x.1.2 = Nat.gcd x.1.1 x.1.2 * (x.1.2 / Nat.gcd x.1.1 x.1.2) :=
            (Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)).symm
        _ = Nat.gcd y.1.1 y.1.2 * (y.1.2 / Nat.gcd y.1.1 y.1.2) := by rw [hv_eq, hg_eq]
        _ = y.1.2 := Nat.mul_div_cancel' (Nat.gcd_dvd_right _ _)
    rcases x with ⟨⟨a1, b1⟩, e1⟩
    rcases y with ⟨⟨a2, b2⟩, e2⟩
    dsimp only at hd1 hd2 he_eq
    subst hd1; subst hd2; subst he_eq; rfl
  have himg : P.image phi6 ⊆ (S ×ˢ (S ×ˢ S)) ×ˢ (S ×ˢ (S ×ˢ S)) := by
    intro q hq
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hq
    exact (hmem_props x hx).1
  have hLHS : ∑ d₁ ∈ S, ∑ d₂ ∈ S, ((1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) *
        ∑ e ∈ (Nat.lcm d₁ d₂).divisors, f e =
      ∑ x ∈ P, val6 (phi6 x) := by
    have h1 : ∑ d₁ ∈ S, ∑ d₂ ∈ S, ((1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) *
          ∑ e ∈ (Nat.lcm d₁ d₂).divisors, f e =
        ∑ x ∈ P, f x.2 / (Nat.totient (Nat.lcm x.1.1 x.1.2) : ℝ) := by
      rw [Finset.sum_sigma, Finset.sum_product]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [h1]
    exact Finset.sum_congr rfl fun x hx => (hmem_props x hx).2.2.2.2.2.symm
  rw [hLHS, ← Finset.sum_image (f := val6) hinj]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg himg (f := val6) (fun q _ _ => by
    dsimp only [val6]; exact mul_nonneg (div_nonneg (hf _) (by positivity)) (by positivity))
  have hRHS : ∑ q ∈ (S ×ˢ (S ×ˢ S)) ×ˢ (S ×ˢ (S ×ˢ S)), val6 q =
      (∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ)) ^ 3 *
      ∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        f (g * e₁ * e₂) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) := by
    rw [Finset.sum_product]
    have hinner : ∀ a ∈ S ×ˢ (S ×ˢ S),
        ∑ b ∈ S ×ˢ (S ×ˢ S), val6 (a, b) =
        (f (a.1 * a.2.1 * a.2.2) /
          ((Nat.totient a.1 : ℝ) * (Nat.totient a.2.1 : ℝ) * (Nat.totient a.2.2 : ℝ))) *
        (∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ)) ^ 3 := by
      intro a _
      dsimp only [val6]
      rw [← Finset.mul_sum]
      congr 1
      rw [Finset.sum_product]
      simp_rw [Finset.sum_product]
      have h3 : ∀ x ∈ S, ∑ y ∈ S, ∑ w ∈ S,
          (1 : ℝ) / ((Nat.totient x : ℝ) * (Nat.totient y : ℝ) * (Nat.totient w : ℝ)) =
          ((1 : ℝ) / (Nat.totient x : ℝ)) *
            ((∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ)) * (∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ))) := by
        intro x _
        rw [Finset.sum_mul, Finset.mul_sum]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun w _ => by ring
      rw [Finset.sum_congr rfl h3, ← Finset.sum_mul]
      ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, mul_comm]
    congr 1
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun g _ => Finset.sum_product _ _ _
  exact hle.trans_eq hRHS

private lemma card_primes_Ioc_four_lower :
    ∃ T₀ : ℝ, 65536 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t →
      (1 / 4 : ℝ) * t / Real.log t ≤ (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) := by
  have hup := Chebyshev.eventually_primeCounting_le (ε := 1 / 100) (by norm_num)
  rw [Filter.eventually_atTop] at hup
  obtain ⟨M₁, hM₁⟩ := hup
  have hlog_o := Real.isLittleO_log_id_atTop.bound (show (0 : ℝ) < 1 / 1000 by norm_num)
  rw [Filter.eventually_atTop] at hlog_o
  obtain ⟨M₂, hM₂⟩ := hlog_o
  set T₀ := max (max (4 * M₁) (4 * M₂)) 65536
  refine ⟨T₀, le_max_right _ _, fun t ht => ?_⟩
  have ht65536 : 65536 ≤ t := (le_max_right _ _).trans ht
  have ht4M₁ : 4 * M₁ ≤ t := ((le_max_left _ _).trans (le_max_left _ _)).trans ht
  have ht4M₂ : 4 * M₂ ≤ t := ((le_max_right _ _).trans (le_max_left _ _)).trans ht
  have ht_pos : 0 < t := by linarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlog4_lt : Real.log 4 < 1.39 := by
    have h4 : (4 : ℝ) = 2 ^ 2 := by norm_num
    rw [h4, Real.log_pow]; push_cast; linarith [Real.log_two_lt_d9]
  have hlogt_ge : 8 * Real.log 4 ≤ Real.log t := by
    have hpow : (4 : ℝ) ^ 8 ≤ t := by norm_num; linarith
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogt4 : (7 / 8 : ℝ) * Real.log t ≤ Real.log (t / 4) := by
    rw [Real.log_div ht_pos.ne' (by norm_num)]; linarith
  have hlogt4_pos : 0 < Real.log (t / 4) := by linarith
  have hlo : (65 / 100 : ℝ) * t / Real.log t ≤ (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
    have hpi := Chebyshev.pi_ge' (x := t) (by linarith)
    have hlogt2 : Real.log (t + 2) ≤ (1 / 1000 : ℝ) * (t + 2) := by
      have h := hM₂ (t + 2) (by linarith)
      dsimp only [id] at h
      rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg (by linarith)),
        abs_of_nonneg (by linarith)] at h
      exact h
    have hnum : (65 / 100 : ℝ) * t ≤ (t - 1) * Real.log 2 - Real.log (t + 2) := by
      have h2 := Real.log_two_gt_d9; nlinarith
    exact (div_le_div_of_nonneg_right hnum hlogt_pos.le).trans hpi
  have hhi : (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) ≤ (40 / 100 : ℝ) * t / Real.log t := by
    have hpi := hM₁ (t / 4) (by linarith)
    have hnum : (Real.log 4 + 1 / 100) * (t / 4) ≤ (35 / 100 : ℝ) * t := by
      nlinarith only [hlog4_lt, ht_pos]
    calc (Nat.primeCounting ⌊t / 4⌋₊ : ℝ)
        ≤ (Real.log 4 + 1 / 100) * (t / 4) / Real.log (t / 4) := hpi
      _ ≤ (35 / 100 : ℝ) * t / Real.log (t / 4) := div_le_div_of_nonneg_right hnum hlogt4_pos.le
      _ ≤ (35 / 100 : ℝ) * t / ((7 / 8 : ℝ) * Real.log t) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hlogt4
      _ = (40 / 100 : ℝ) * t / Real.log t := by ring
  have hcard_eq : ((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card + Nat.primeCounting ⌊t / 4⌋₊ =
      Nat.primeCounting ⌊t⌋₊ := by
    rw [← Nat.primesLE_card_eq_primeCounting, ← Nat.primesLE_card_eq_primeCounting,
      Nat.primesLE_eq_filter_Icc_one, Nat.primesLE_eq_filter_Icc_one]
    have hle : ⌊t / 4⌋₊ ≤ ⌊t⌋₊ := Nat.floor_mono (by linarith)
    have hunion : (Finset.Icc 1 ⌊t⌋₊).filter Nat.Prime =
        (Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime ∪ (Finset.Icc 1 ⌊t / 4⌋₊).filter Nat.Prime := by
      ext p; simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hp⟩
        by_cases hle' : p ≤ ⌊t / 4⌋₊
        · exact Or.inr ⟨⟨h1, hle'⟩, hp⟩
        · exact Or.inl ⟨⟨by omega, h2⟩, hp⟩
      · rintro (⟨⟨h1, h2⟩, hp⟩ | ⟨⟨h1, h2⟩, hp⟩)
        · exact ⟨⟨by omega, h2⟩, hp⟩
        · exact ⟨⟨h1, by omega⟩, hp⟩
    have hdisj : Disjoint ((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime)
        ((Finset.Icc 1 ⌊t / 4⌋₊).filter Nat.Prime) := by
      rw [Finset.disjoint_left]
      intro p hp1 hp2
      have h1 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp1).1).1
      have h2 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hp2).1).2
      omega
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_r : (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) =
      (Nat.primeCounting ⌊t⌋₊ : ℝ) - (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) := by
    have : (((Finset.Ioc ⌊t / 4⌋₊ ⌊t⌋₊).filter Nat.Prime).card : ℝ) +
        (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) = (Nat.primeCounting ⌊t⌋₊ : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  rw [hcard_r]
  have hsub : (65 / 100 : ℝ) * t / Real.log t - (40 / 100 : ℝ) * t / Real.log t =
      (1 / 4 : ℝ) * t / Real.log t := by ring
  linarith

private lemma sum_inv_Q_lower :
    ∃ U_Q : ℕ, 2 ≤ U_Q ∧ ∀ u : ℕ, U_Q ≤ u →
      let x : ℕ := u ^ 13
      let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
      (1 / 4 : ℝ) / Real.log (x : ℝ) ≤ ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
  obtain ⟨T₀, hT₀, hpi⟩ := card_primes_Ioc_four_lower
  refine ⟨max (Nat.ceil T₀) 2, le_max_right _ _, fun u hu => ?_⟩
  have hu2 : 2 ≤ u := le_trans (le_max_right _ _) hu
  have huT₀ : T₀ ≤ (u : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast le_trans (le_max_left _ _) hu)
  set x : ℕ := u ^ 13
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set t : ℝ := ((4 * u ^ 4 : ℕ) : ℝ)
  have ht_ge_T₀ : T₀ ≤ t := by
    have hu_le : u ≤ 4 * u ^ 4 := by
      have : u ≤ u ^ 4 := by
        calc u = u ^ 1 := (pow_one u).symm
          _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
      omega
    exact huT₀.trans (show (u : ℝ) ≤ t by dsimp only [t]; exact_mod_cast hu_le)
  have h4u4_le_x : 4 * u ^ 4 ≤ x := by
    dsimp only [x]
    calc 4 * u ^ 4 = 2 ^ 2 * u ^ 4 := by norm_num
      _ ≤ u ^ 2 * u ^ 4 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hu2 2)
      _ = u ^ 6 := by rw [← pow_add]
      _ ≤ u ^ 13 := Nat.pow_le_pow_right (by omega) (by omega)
  have hsub : (Finset.Ioc (u ^ 4) (4 * u ^ 4)).filter Nat.Prime ⊆ Q := by
    intro q hq
    obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hq
    obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioc.mp hqIoc
    refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hqlo, hqhi.trans h4u4_le_x⟩, hqp, ?_⟩
    have hpow : q ^ 500 ≤ (4 * u ^ 4) ^ 500 := Nat.pow_le_pow_left hqhi 500
    have hlt : (4 * u ^ 4) ^ 500 < x ^ 251 := by
      dsimp only [x]
      have h1 : (4 * u ^ 4) ^ 500 = 2 ^ 1000 * u ^ 2000 := by
        calc (4 * u ^ 4) ^ 500 = 4 ^ 500 * (u ^ 4) ^ 500 := mul_pow 4 (u ^ 4) 500
          _ = (2 ^ 2) ^ 500 * u ^ (4 * 500) := by rw [← pow_mul]; norm_num
          _ = 2 ^ 1000 * u ^ 2000 := by rw [← pow_mul]
      have h2 : (u ^ 13) ^ 251 = u ^ 1263 * u ^ 2000 := by rw [← pow_mul, ← pow_add]
      have h3 : 2 ^ 1000 < u ^ 1263 := by
        calc 2 ^ 1000 < 2 ^ 1263 := Nat.pow_lt_pow_right (by omega) (by omega)
          _ ≤ u ^ 1263 := Nat.pow_le_pow_left hu2 1263
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right h3 (pow_pos (by omega : 0 < u) 2000)
    exact lt_of_le_of_lt hpow hlt
  have hfl1 : ⌊t⌋₊ = 4 * u ^ 4 := Nat.floor_natCast (4 * u ^ 4)
  have hfl2 : ⌊t / 4⌋₊ = u ^ 4 := by
    have ht4 : t / 4 = ((u ^ 4 : ℕ) : ℝ) := by dsimp only [t]; push_cast; ring
    rw [ht4, Nat.floor_natCast]
  have hcard_lo : (1 / 4 : ℝ) * t / Real.log t ≤
      (((Finset.Ioc (u ^ 4) (4 * u ^ 4)).filter Nat.Prime).card : ℝ) := by
    have h := hpi t ht_ge_T₀; rwa [hfl1, hfl2] at h
  have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht_ge_T₀
  have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
  have hlogt_le : Real.log t ≤ Real.log (x : ℝ) :=
    Real.log_le_log ht_pos (show t ≤ (x : ℝ) by dsimp only [t]; exact_mod_cast h4u4_le_x)
  have hsum_sub : (1 / 4 : ℝ) / Real.log t ≤
      ∑ q ∈ (Finset.Ioc (u ^ 4) (4 * u ^ 4)).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    calc (1 / 4 : ℝ) / Real.log t
        = ((1 / 4 : ℝ) * t / Real.log t) * ((1 : ℝ) / t) := by field_simp
      _ ≤ (((Finset.Ioc (u ^ 4) (4 * u ^ 4)).filter Nat.Prime).card : ℝ) * ((1 : ℝ) / t) :=
          mul_le_mul_of_nonneg_right hcard_lo (by positivity)
      _ = ∑ _q ∈ (Finset.Ioc (u ^ 4) (4 * u ^ 4)).filter Nat.Prime, (1 : ℝ) / t := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ∑ q ∈ (Finset.Ioc (u ^ 4) (4 * u ^ 4)).filter Nat.Prime, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hq
          have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
            have := hqp.two_le; exact_mod_cast (show 0 < q - 1 by omega)
          have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ t := by
            have hqhi := (Finset.mem_Ioc.mp hqIoc).2
            dsimp only [t]; exact_mod_cast (show q - 1 ≤ 4 * u ^ 4 by omega)
          exact one_div_le_one_div_of_le hq1_pos hq1_le
  have hlog_inv : (1 / 4 : ℝ) / Real.log (x : ℝ) ≤ (1 / 4 : ℝ) / Real.log t :=
    div_le_div_of_nonneg_left (by norm_num) hlogt_pos hlogt_le
  exact hlog_inv.trans (hsum_sub.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))

private lemma sum_q_split_bound
    {x z L a : ℕ} {Q : Finset ℕ}
    (hx_pos : (0 : ℝ) < (x : ℝ)) (hz1 : 1 ≤ z) (hL_ge : 13 ≤ L)
    (hL_ge_half_log : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ (L : ℝ))
    (hlogz_le_2L : 1 + Real.log (z : ℝ) ≤ 3 * (L : ℝ))
    (ha_pos : 0 < a) (hQ_prime : ∀ q ∈ Q, q.Prime) :
    (∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
      234375 * (1 + Real.log (z : ℝ)) ^ 3 *
        (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3) ≤
    (170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
     6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3)) * ((1 : ℝ) / (a : ℝ)) := by
  have ha_r : (0 : ℝ) < (a : ℝ) := by exact_mod_cast ha_pos
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  let Q1 := (Q.filter (fun q => a * q ≤ x / L ^ 6)).filter (fun q => a * q ≤ x / L ^ 10)
  let Q2 := (Q.filter (fun q => a * q ≤ x / L ^ 6)).filter (fun q => ¬ (a * q ≤ x / L ^ 10))
  rw [← Finset.sum_filter_add_sum_filter_not (Q.filter (fun q => a * q ≤ x / L ^ 6)) (fun q => a * q ≤ x / L ^ 10)]
  have h1logz_nn : 0 ≤ 1 + Real.log (z : ℝ) := by
    have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz1); linarith
  have hz_cube : (1 + Real.log (z : ℝ)) ^ 3 ≤ 27 * (L : ℝ) ^ 3 := by
    have := pow_le_pow_left₀ h1logz_nn hlogz_le_2L 3
    linarith [show (3 * (L : ℝ)) ^ 3 = 27 * (L : ℝ) ^ 3 by ring]
  have hQ1_card : (Q1.card : ℝ) ≤ ((x : ℝ) / (L : ℝ) ^ 10) * ((1 : ℝ) / (a : ℝ)) := by
    have hsub : Q1 ⊆ Finset.Icc 1 (x / (a * L ^ 10)) := by
      intro q hq
      obtain ⟨hq0, hq10⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := hQ_prime q (Finset.mem_filter.mp hq0).1
      refine Finset.mem_Icc.mpr ⟨hqp.pos, ?_⟩
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos ha_pos (pow_pos (by omega : 0 < L) 10))).mpr ?_
      have h1 : a * q * L ^ 10 ≤ x := (Nat.mul_le_mul_right (L ^ 10) hq10).trans (Nat.div_mul_le_self x (L ^ 10))
      linarith
    have hc : Q1.card ≤ x / (a * L ^ 10) := (Finset.card_le_card hsub).trans (by simp)
    have hcr : (Q1.card : ℝ) ≤ ((x / (a * L ^ 10) : ℕ) : ℝ) := by exact_mod_cast hc
    have hdiv_le : ((x / (a * L ^ 10) : ℕ) : ℝ) ≤ (x : ℝ) / ((a * L ^ 10 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast Nat.mul_pos ha_pos (pow_pos (by omega : 0 < L) 10))]
      exact_mod_cast Nat.div_mul_le_self x (a * L ^ 10)
    have heq : (x : ℝ) / ((a * L ^ 10 : ℕ) : ℝ) = ((x : ℝ) / (L : ℝ) ^ 10) * ((1 : ℝ) / (a : ℝ)) := by
      push_cast; field_simp [ha_r.ne', hL_pos.ne']
    linarith
  have hQ2_card : (Q2.card : ℝ) ≤ ((x : ℝ) / (L : ℝ) ^ 6) * ((1 : ℝ) / (a : ℝ)) := by
    have hsub : Q2 ⊆ Finset.Icc 1 (x / (a * L ^ 6)) := by
      intro q hq
      have hq0 := (Finset.mem_filter.mp hq).1
      have hq6 := (Finset.mem_filter.mp hq0).2
      have hqp : q.Prime := hQ_prime q (Finset.mem_filter.mp hq0).1
      refine Finset.mem_Icc.mpr ⟨hqp.pos, ?_⟩
      refine (Nat.le_div_iff_mul_le (Nat.mul_pos ha_pos (pow_pos (by omega : 0 < L) 6))).mpr ?_
      have h1 : a * q * L ^ 6 ≤ x := (Nat.mul_le_mul_right (L ^ 6) hq6).trans (Nat.div_mul_le_self x (L ^ 6))
      linarith
    have hc : Q2.card ≤ x / (a * L ^ 6) := (Finset.card_le_card hsub).trans (by simp)
    have hcr : (Q2.card : ℝ) ≤ ((x / (a * L ^ 6) : ℕ) : ℝ) := by exact_mod_cast hc
    have hdiv_le : ((x / (a * L ^ 6) : ℕ) : ℝ) ≤ (x : ℝ) / ((a * L ^ 6 : ℕ) : ℝ) := by
      rw [le_div_iff₀ (by exact_mod_cast Nat.mul_pos ha_pos (pow_pos (by omega : 0 < L) 6))]
      exact_mod_cast Nat.div_mul_le_self x (a * L ^ 6)
    have heq : (x : ℝ) / ((a * L ^ 6 : ℕ) : ℝ) = ((x : ℝ) / (L : ℝ) ^ 6) * ((1 : ℝ) / (a : ℝ)) := by
      push_cast; field_simp [ha_r.ne', hL_pos.ne']
    linarith
  have hpart1 :
      ∑ q ∈ Q1, 234375 * (1 + Real.log (z : ℝ)) ^ 3 *
        (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 ≤
      170859375 * ((x : ℝ) / (L : ℝ) ^ 4) * ((1 : ℝ) / (a : ℝ)) := by
    have hterm : ∀ q ∈ Q1,
        234375 * (1 + Real.log (z : ℝ)) ^ 3 *
          (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 ≤
        170859375 * (L : ℝ) ^ 6 := by
      intro q hq
      have hq0 := (Finset.mem_filter.mp hq).1
      have hqp : q.Prime := hQ_prime q (Finset.mem_filter.mp hq0).1
      have h2aq_ge1 : (1 : ℝ) ≤ ((2 * (a * q) : ℕ) : ℝ) := by
        exact_mod_cast (show 1 ≤ 2 * (a * q) by have := Nat.mul_pos ha_pos hqp.pos; omega)
      have hK_le : (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ) ≤ (x : ℝ) := div_le_self hx_pos.le h2aq_ge1
      have hK_pos : 0 < (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ) := div_pos hx_pos (by linarith)
      have hlogK_le : 1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ)) ≤ 3 * (L : ℝ) := by
        have h1 := Real.log_le_log hK_pos hK_le
        have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
        linarith
      have hK_ge1 : 1 ≤ (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ) := by
        have haq6 := (Finset.mem_filter.mp hq0).2
        have h1 : a * q * L ^ 6 ≤ x := (Nat.mul_le_mul_right (L ^ 6) haq6).trans (Nat.div_mul_le_self x (L ^ 6))
        have hL6 : 2 ≤ L ^ 6 := by calc 2 ≤ 13 ^ 6 := by norm_num
          _ ≤ L ^ 6 := Nat.pow_le_pow_left hL_ge 6
        have h2aq_le : 2 * (a * q) ≤ x :=
          (Nat.mul_le_mul_right (a * q) hL6).trans (by rw [mul_comm]; exact h1)
        exact (one_le_div (by linarith)).mpr (by exact_mod_cast h2aq_le)
      have h1logK_nn : 0 ≤ 1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ)) := by
        linarith [Real.log_nonneg hK_ge1]
      have hK_cube : (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 ≤ 27 * (L : ℝ) ^ 3 := by
        have := pow_le_pow_left₀ h1logK_nn hlogK_le 3
        linarith [show (3 * (L : ℝ)) ^ 3 = 27 * (L : ℝ) ^ 3 by ring]
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hz_cube (by norm_num : (0 : ℝ) ≤ 234375)) hK_cube
        (pow_nonneg h1logK_nn 3) (by positivity)
      linarith [show (234375 : ℝ) * (27 * (L : ℝ) ^ 3) * (27 * (L : ℝ) ^ 3) = 170859375 * (L : ℝ) ^ 6 by ring]
    calc ∑ q ∈ Q1, _
        ≤ ∑ _q ∈ Q1, (170859375 * (L : ℝ) ^ 6) := Finset.sum_le_sum hterm
      _ = (Q1.card : ℝ) * (170859375 * (L : ℝ) ^ 6) := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((x : ℝ) / (L : ℝ) ^ 10) * ((1 : ℝ) / (a : ℝ))) * (170859375 * (L : ℝ) ^ 6) :=
          mul_le_mul_of_nonneg_right hQ1_card (by positivity)
      _ = 170859375 * ((x : ℝ) / (L : ℝ) ^ 4) * ((1 : ℝ) / (a : ℝ)) := by
          field_simp [hL_pos.ne', ha_r.ne']
  have hpart2 :
      ∑ q ∈ Q2, 234375 * (1 + Real.log (z : ℝ)) ^ 3 *
        (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 ≤
      6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) * ((1 : ℝ) / (a : ℝ)) := by
    have hterm : ∀ q ∈ Q2,
        234375 * (1 + Real.log (z : ℝ)) ^ 3 *
          (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 ≤
        6328125 * (L : ℝ) ^ 3 * (1 + 10 * Real.log (L : ℝ)) ^ 3 := by
      intro q hq
      obtain ⟨hq0, hnot10⟩ := Finset.mem_filter.mp hq
      have hqp : q.Prime := hQ_prime q (Finset.mem_filter.mp hq0).1
      have hgt10 : x / L ^ 10 < a * q := by omega
      have h2aq_ge : x < 2 * (a * q) * L ^ 10 := by
        have h1 : x / L ^ 10 + 1 ≤ a * q := hgt10
        have h2 : x < (x / L ^ 10 + 1) * L ^ 10 := by
          have hdm := Nat.div_add_mod x (L ^ 10)
          have hmod := Nat.mod_lt x (pow_pos (by omega : 0 < L) 10)
          have hdist : (x / L ^ 10 + 1) * L ^ 10 = L ^ 10 * (x / L ^ 10) + L ^ 10 := by ring
          omega
        have h3 : (x / L ^ 10 + 1) * L ^ 10 ≤ a * q * L ^ 10 := Nat.mul_le_mul_right _ h1
        have h4 : a * q * L ^ 10 ≤ 2 * (a * q) * L ^ 10 := Nat.mul_le_mul_right _ (by omega)
        exact lt_of_lt_of_le h2 (h3.trans h4)
      have h2aq_pos : (0 : ℝ) < ((2 * (a * q) : ℕ) : ℝ) := by
        exact_mod_cast (show 0 < 2 * (a * q) by have := Nat.mul_pos ha_pos hqp.pos; omega)
      have hK_le : (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ) ≤ (L : ℝ) ^ 10 := by
        rw [div_le_iff₀ h2aq_pos]
        have hcast : (x : ℝ) < ((2 * (a * q) : ℕ) : ℝ) * (L : ℝ) ^ 10 := by exact_mod_cast h2aq_ge
        linarith
      have hK_ge1 : 1 ≤ (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ) := by
        have haq6 := (Finset.mem_filter.mp hq0).2
        have h1 : a * q * L ^ 6 ≤ x := (Nat.mul_le_mul_right (L ^ 6) haq6).trans (Nat.div_mul_le_self x (L ^ 6))
        have hL6 : 2 ≤ L ^ 6 := by calc 2 ≤ 13 ^ 6 := by norm_num
          _ ≤ L ^ 6 := Nat.pow_le_pow_left hL_ge 6
        have h2aq_le : 2 * (a * q) ≤ x :=
          (Nat.mul_le_mul_right (a * q) hL6).trans (by rw [mul_comm]; exact h1)
        exact (one_le_div h2aq_pos).mpr (by exact_mod_cast h2aq_le)
      have hlogK_le : 1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ)) ≤ 1 + 10 * Real.log (L : ℝ) := by
        have h1 := Real.log_le_log (by linarith) hK_le
        rw [Real.log_pow, Nat.cast_ofNat] at h1
        linarith
      have h1logK_nn : 0 ≤ 1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ)) := by
        linarith [Real.log_nonneg hK_ge1]
      have hK_cube : (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 ≤
          (1 + 10 * Real.log (L : ℝ)) ^ 3 := pow_le_pow_left₀ h1logK_nn hlogK_le 3
      have hmul := mul_le_mul (mul_le_mul_of_nonneg_left hz_cube (by norm_num : (0 : ℝ) ≤ 234375)) hK_cube
        (pow_nonneg h1logK_nn 3) (by positivity)
      linarith [show (234375 : ℝ) * (27 * (L : ℝ) ^ 3) * (1 + 10 * Real.log (L : ℝ)) ^ 3 =
        6328125 * (L : ℝ) ^ 3 * (1 + 10 * Real.log (L : ℝ)) ^ 3 by ring]
    have h1logL_nn : 0 ≤ 1 + 10 * Real.log (L : ℝ) := by
      have : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
      linarith
    calc ∑ q ∈ Q2, _
        ≤ ∑ _q ∈ Q2, (6328125 * (L : ℝ) ^ 3 * (1 + 10 * Real.log (L : ℝ)) ^ 3) := Finset.sum_le_sum hterm
      _ = (Q2.card : ℝ) * (6328125 * (L : ℝ) ^ 3 * (1 + 10 * Real.log (L : ℝ)) ^ 3) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (((x : ℝ) / (L : ℝ) ^ 6) * ((1 : ℝ) / (a : ℝ))) *
            (6328125 * (L : ℝ) ^ 3 * (1 + 10 * Real.log (L : ℝ)) ^ 3) :=
          mul_le_mul_of_nonneg_right hQ2_card (by positivity)
      _ = 6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) * ((1 : ℝ) / (a : ℝ)) := by
          field_simp [hL_pos.ne', ha_r.ne']
  linarith

private lemma coeff_fourth_root_bound
    {x L : ℕ} (hx_pos : (0 : ℝ) < (x : ℝ)) (hlogx_pos : 0 < Real.log (x : ℝ))
    (hL_ge : 13 ≤ L) (hL_ge_half_log : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ (L : ℝ))
    (hL_ge_big : (10000000000000000000 : ℝ) ^ 4 ≤ (L : ℝ)) :
    170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
    6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) ≤
    (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
  set s : ℝ := Real.sqrt (Real.sqrt (L : ℝ))
  have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
  have hs4 : s ^ 4 = (L : ℝ) := by
    dsimp only [s]
    calc (Real.sqrt (Real.sqrt (L : ℝ))) ^ 4 = ((Real.sqrt (Real.sqrt (L : ℝ))) ^ 2) ^ 2 := by ring
      _ = (Real.sqrt (L : ℝ)) ^ 2 := by rw [Real.sq_sqrt (Real.sqrt_nonneg _)]
      _ = (L : ℝ) := Real.sq_sqrt hL_pos.le
  have hs_ge : (10000000000000000000 : ℝ) ≤ s := by
    by_contra! hlt
    have : s ^ 4 < (10000000000000000000 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hs_pos.le (by norm_num)
    linarith
  have hlogL_le : Real.log (L : ℝ) ≤ 4 * s := by
    have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
    have h2 : Real.log s = (1 / 4 : ℝ) * Real.log (L : ℝ) := by
      dsimp only [s]; rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hL_pos.le]; ring
    linarith
  have h1log_le : 1 + 10 * Real.log (L : ℝ) ≤ 41 * s := by linarith
  have h1log_nn : 0 ≤ 1 + 10 * Real.log (L : ℝ) := by
    have : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    linarith
  have hcube_le : (1 + 10 * Real.log (L : ℝ)) ^ 3 ≤ 68921 * s ^ 3 := by
    calc (1 + 10 * Real.log (L : ℝ)) ^ 3 ≤ (41 * s) ^ 3 := pow_le_pow_left₀ h1log_nn h1log_le 3
      _ = 68921 * s ^ 3 := by ring
  have hlogx_sq : (Real.log (x : ℝ)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
    have : Real.log (x : ℝ) ≤ 2 * (L : ℝ) := by linarith
    have := pow_le_pow_left₀ hlogx_pos.le this 2
    linarith [show (2 * (L : ℝ)) ^ 2 = 4 * (L : ℝ) ^ 2 by ring]
  have hRHS_ge : (x : ℝ) / (1536000 * (L : ℝ) ^ 2) ≤
      (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
    have heq : (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) =
        (x : ℝ) / (384000 * (Real.log (x : ℝ)) ^ 2) := by field_simp [hlogx_pos.ne']; ring
    rw [heq]
    exact div_le_div_of_nonneg_left hx_pos.le (mul_pos (by norm_num) (sq_pos_of_pos hlogx_pos))
      (by linarith)
  have hterm1 : 170859375 * ((x : ℝ) / (L : ℝ) ^ 4) ≤ (1 / 2 : ℝ) * ((x : ℝ) / (1536000 * (L : ℝ) ^ 2)) := by
    have h1 : 170859375 * ((x : ℝ) / (L : ℝ) ^ 4) = (170859375 * (x : ℝ)) / (L : ℝ) ^ 4 := by ring
    have h2 : (1 / 2 : ℝ) * ((x : ℝ) / (1536000 * (L : ℝ) ^ 2)) = (x : ℝ) / (3072000 * (L : ℝ) ^ 2) := by ring
    rw [h1, h2, div_le_div_iff₀ (pow_pos hL_pos 4) (mul_pos (by norm_num) (sq_pos_of_pos hL_pos))]
    have hL2 : (170859375 * 3072000 : ℝ) ≤ (L : ℝ) ^ 2 := by
      have hL_ge' : (1000000000000 : ℝ) ≤ (L : ℝ) := by linarith
      nlinarith
    have hmul := mul_le_mul_of_nonneg_right hL2 (mul_nonneg hx_pos.le (sq_nonneg (L : ℝ)))
    linarith
  have hterm2 : 6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) ≤
      (1 / 2 : ℝ) * ((x : ℝ) / (1536000 * (L : ℝ) ^ 2)) := by
    have h1 : 6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) ≤
        (6328125 * 68921 * s ^ 3 * (x : ℝ)) / (L : ℝ) ^ 3 := by
      have hmul := mul_le_mul_of_nonneg_left hcube_le (by norm_num : (0 : ℝ) ≤ 6328125)
      have hmul2 := mul_le_mul_of_nonneg_right hmul (div_nonneg hx_pos.le (pow_nonneg hL_pos.le 3))
      linarith [show (6328125 : ℝ) * (68921 * s ^ 3) * ((x : ℝ) / (L : ℝ) ^ 3) =
        (6328125 * 68921 * s ^ 3 * (x : ℝ)) / (L : ℝ) ^ 3 by ring]
    have h2 : (6328125 * 68921 * s ^ 3 * (x : ℝ)) / (L : ℝ) ^ 3 ≤
        (x : ℝ) / (3072000 * (L : ℝ) ^ 2) := by
      rw [div_le_div_iff₀ (pow_pos hL_pos 3) (mul_pos (by norm_num) (sq_pos_of_pos hL_pos))]
      have hnum : (6328125 * 68921 * 3072000 : ℝ) ≤ s := by linarith
      have hmul := mul_le_mul_of_nonneg_right hnum
        (mul_nonneg (pow_nonneg hs_pos.le 3) (mul_nonneg hx_pos.le (sq_nonneg (L : ℝ))))
      have hL3 : s * (s ^ 3 * ((x : ℝ) * (L : ℝ) ^ 2)) = (x : ℝ) * (L : ℝ) ^ 3 := by
        have : s * s ^ 3 = s ^ 4 := by ring
        calc s * (s ^ 3 * ((x : ℝ) * (L : ℝ) ^ 2)) = (s * s ^ 3) * (x : ℝ) * (L : ℝ) ^ 2 := by ring
          _ = s ^ 4 * (x : ℝ) * (L : ℝ) ^ 2 := by rw [this]
          _ = (L : ℝ) * (x : ℝ) * (L : ℝ) ^ 2 := by rw [hs4]
          _ = (x : ℝ) * (L : ℝ) ^ 3 := by ring
      linarith
    have h3 : (1 / 2 : ℝ) * ((x : ℝ) / (1536000 * (L : ℝ) ^ 2)) = (x : ℝ) / (3072000 * (L : ℝ) ^ 2) := by ring
    linarith
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
open OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H1 := by
  obtain ⟨U_Q, hUQ2, hQ_lo⟩ := sum_inv_Q_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log (2 * (10000000000000000000 : ℝ) ^ 4)
  refine ⟨max (max U_Q U_log) 2, fun u hu => ?_⟩
  have huQ : U_Q ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huL : U_log ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : 2 ≤ u := le_trans (le_max_right _ _) hu
  set x : ℕ := u ^ 13
  set z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
  set L : ℕ := Nat.log 2 x
  set S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
  set Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
  set G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  set lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
    ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
  set c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
    if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  have hx_ge : 2 ^ 13 ≤ x := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hz1 : 1 ≤ z :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) by
      simpa using Real.one_le_rpow hx_ge1 (by norm_num))
  have hz_le_x : z ≤ x := by
    refine Nat.floor_le_of_le ?_
    have h1 : (x : ℝ) ^ (499 / 1000 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    simpa using h1
  have hL_ge : 13 ≤ L := by
    have := Nat.log_mono_right (b := 2) hx_ge
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have hlogx_ge : (26 * (10000000000000000000 : ℝ) ^ 4) ≤ Real.log (x : ℝ) := by
    have hlogu := hUlog u huL
    have hlogx_eq : Real.log (x : ℝ) = 13 * Real.log (u : ℝ) := by
      dsimp only [x]; push_cast; rw [Real.log_pow]; ring
    linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hL_ge_half_log : (1 / 2 : ℝ) * Real.log (x : ℝ) ≤ (L : ℝ) := by
    have hlt : x < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) x
    have hlog_lt : Real.log (x : ℝ) < Real.log (((2 ^ (L + 1) : ℕ) : ℝ)) :=
      Real.log_lt_log hx_pos (by exact_mod_cast hlt)
    have hlog_pow : Real.log (((2 ^ (L + 1) : ℕ) : ℝ)) = ((L + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    have hL1 : ((L + 1 : ℕ) : ℝ) ≤ 2 * (L : ℝ) := by
      push_cast
      have : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
      linarith
    have hmul : ((L + 1 : ℕ) : ℝ) * Real.log 2 ≤ 2 * (L : ℝ) := by nlinarith
    linarith
  have hL_ge_big : (10000000000000000000 : ℝ) ^ 4 ≤ (L : ℝ) := by linarith
  have hlam_bd : ∀ m ∈ S, |lam m| ≤ 1 := selberg_lam_abs_le_one hz1
  have hA_props : ∀ a ∈ A, 0 < a ∧ ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ ≤ u ^ 4 ∧ r₂ ≤ u ^ 4 ∧ a = r₁ * r₂ := by
    intro a ha
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁Icc := (Finset.mem_filter.mp hr₁).1
    have hr₂Icc := (Finset.mem_filter.mp hr₂).1
    have hr₁p := (Finset.mem_filter.mp hr₁).2.1
    have hr₂p := (Finset.mem_filter.mp hr₂).2.1
    exact ⟨Nat.mul_pos hr₁p.pos hr₂p.pos, r₁, r₂, hr₁p, hr₂p,
      (Finset.mem_Icc.mp hr₁Icc).2, (Finset.mem_Icc.mp hr₂Icc).2, rfl⟩
  -- Step 1: Mobius expansion for each (D, a, q) with Coprime D (a * q)
  have hinner_mob : ∀ D ∈ Dlo, ∀ a ∈ A, ∀ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
      Nat.Coprime D (a * q) →
      |((((Finset.Ioc (x / 2) x).filter
          (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
        - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))| ≤
      ((1 : ℝ) / (Nat.totient D : ℝ)) *
        ∑ e ∈ D.divisors,
          if (e : ℝ) < (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ) then (3 : ℝ)
          else ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ)) / (e : ℝ) := by
    intro D hD a ha q hq hcop
    obtain ⟨hDIoc, hDsq, hDodd⟩ := Finset.mem_filter.mp hD
    have hDpos : 0 < D := by have := (Finset.mem_Ioc.mp hDIoc).1; omega
    have hphi_pos : (0 : ℝ) < (Nat.totient D : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hDpos
    have ha_pos : 0 < a := (hA_props a ha).1
    have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
    set M := 2 * (a * q)
    have hMpos : 1 ≤ M := by have := Nat.mul_pos ha_pos hqp.pos; omega
    have hcop_DM : Nat.Coprime D M := (Nat.prime_two.coprime_iff_not_dvd.mpr hDodd).symm.mul_right hcop
    let Nset := (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M])
    have hcnt_mob :
        (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.Coprime (n - 1) D)).card : ℝ) =
        ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) *
          (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (M * e)])).card : ℝ) := by
      have hfilt : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.Coprime (n - 1) D) =
          Nset.filter (fun n => Nat.Coprime (n - 1) D) := by
        ext n; simp [Nset, and_assoc]
      have hpt : ∀ n ∈ Nset,
          (if Nat.Coprime (n - 1) D then (1 : ℝ) else 0) =
          ∑ e ∈ D.divisors, if e ∣ n - 1 then ((μ e : ℤ) : ℝ) else 0 := by
        intro n hn
        have hn_gt : x / 2 < n := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn).1).1
        have hn1_pos : 0 < n - 1 := by omega
        have hg_pos : 0 < Nat.gcd (n - 1) D := Nat.gcd_pos_of_pos_left D hn1_pos
        have hdiv_eq : (Nat.gcd (n - 1) D).divisors = D.divisors.filter (fun e => e ∣ n - 1) := by
          ext e; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
          constructor
          · rintro ⟨⟨h1, h2⟩, _⟩; exact ⟨⟨h2, hDpos.ne'⟩, h1⟩
          · rintro ⟨⟨h2, _⟩, h1⟩; exact ⟨⟨h1, h2⟩, hg_pos.ne'⟩
        have hmoeb : ∑ e ∈ (Nat.gcd (n - 1) D).divisors, μ e = if Nat.gcd (n - 1) D = 1 then 1 else 0 := by
          have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd (n - 1) D)
          rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
          exact h
        rw [← Finset.sum_filter, ← hdiv_eq, ← Int.cast_sum, hmoeb]
        by_cases hc : Nat.Coprime (n - 1) D
        · have hg1 : Nat.gcd (n - 1) D = 1 := hc
          rw [if_pos hc, if_pos hg1, Int.cast_one]
        · have hg1 : Nat.gcd (n - 1) D ≠ 1 := hc
          rw [if_neg hc, if_neg hg1, Int.cast_zero]
      have h1 : (((Nset.filter (fun n => Nat.Coprime (n - 1) D)).card : ℝ)) =
          ∑ n ∈ Nset, if Nat.Coprime (n - 1) D then (1 : ℝ) else 0 := by
        rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hfilt, h1, Finset.sum_congr rfl hpt, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e he => ?_
      have heD : e ∣ D := Nat.dvd_of_mem_divisors he
      have hcop_eM : Nat.Coprime e M := hcop_DM.coprime_dvd_left heD
      have hfilt_e : Nset.filter (fun n => e ∣ n - 1) =
          (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (M * e)]) := by
        ext n; simp only [Nset, Finset.mem_filter]
        constructor
        · rintro ⟨⟨hI, hmod⟩, he_dvd⟩
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hI).1; omega
          have hM_dvd : M ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
          have hMe_dvd : M * e ∣ n - 1 := hcop_eM.symm.mul_dvd_of_dvd_of_dvd hM_dvd he_dvd
          exact ⟨hI, ((Nat.modEq_iff_dvd' hn1).mpr hMe_dvd).symm⟩
        · rintro ⟨hI, hmodMe⟩
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp hI).1; omega
          have hMe_dvd : M * e ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmodMe.symm
          exact ⟨⟨hI, hmodMe.of_dvd (dvd_mul_right M e)⟩, (dvd_mul_left e M).trans hMe_dvd⟩
      rw [← Finset.sum_filter, hfilt_e, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hmt_mob : ((x : ℝ) / 2) / ((M * D : ℕ) : ℝ) =
        ((1 : ℝ) / (Nat.totient D : ℝ)) *
          ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) * (((x : ℝ) / 2) / ((M * e : ℕ) : ℝ)) := by
      have hmu := sum_moebius_div_eq_totient_div D hDsq
      have h1 : ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) * (((x : ℝ) / 2) / ((M * e : ℕ) : ℝ)) =
          (((x : ℝ) / 2) / (M : ℝ)) * ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) / (e : ℝ) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun e _ => by push_cast; ring
      rw [h1, hmu]
      have hphi_ne : (Nat.totient D : ℝ) ≠ 0 := hphi_pos.ne'
      have hD_ne : (D : ℝ) ≠ 0 := by exact_mod_cast hDpos.ne'
      have hM_ne : (M : ℝ) ≠ 0 := by exact_mod_cast (show M ≠ 0 by omega)
      push_cast
      field_simp [hphi_ne, hD_ne, hM_ne]
    rw [hcnt_mob, hmt_mob]
    have hdiff_eq :
        (∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) *
          (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (M * e)])).card : ℝ)) / (Nat.totient D : ℝ) -
        ((1 : ℝ) / (Nat.totient D : ℝ)) *
          ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) * (((x : ℝ) / 2) / ((M * e : ℕ) : ℝ)) =
        ((1 : ℝ) / (Nat.totient D : ℝ)) *
          ∑ e ∈ D.divisors, ((μ e : ℤ) : ℝ) *
            ((((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (M * e)])).card : ℝ) -
              ((x : ℝ) / 2) / ((M * e : ℕ) : ℝ)) := by
      rw [div_eq_mul_inv, mul_comm _ (Nat.totient D : ℝ)⁻¹, one_div, ← mul_sub, ← Finset.sum_sub_distrib]
      congr 1
      refine Finset.sum_congr rfl fun e _ => by ring
    rw [hdiff_eq, abs_mul, abs_of_pos (div_pos one_pos hphi_pos)]
    refine mul_le_mul_of_nonneg_left ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun e he => ?_))
      (div_nonneg zero_le_one hphi_pos.le)
    have heD : e ∣ D := Nat.dvd_of_mem_divisors he
    have he_pos : 1 ≤ e := Nat.pos_of_dvd_of_pos heD hDpos
    have hmu_abs : |((μ e : ℤ) : ℝ)| = 1 := by
      have : |μ e| = 1 := abs_moebius_eq_one_of_sqf (hDsq.squarefree_of_dvd heD)
      exact_mod_cast this
    rw [abs_mul, hmu_abs, one_mul]
    by_cases hlt : (e : ℝ) < (x : ℝ) / (M : ℝ)
    · rw [if_pos hlt]
      exact card_mult_in_ap_Ioc_one (Nat.mul_pos hMpos he_pos)
    · rw [if_neg hlt]
      have hMe_ge : x ≤ M * e := by
        have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
        have h1 : (x : ℝ) ≤ (M : ℝ) * (e : ℝ) := by
          have := not_lt.mp hlt
          exact (div_le_iff₀ hM_r).mp this |>.trans_eq (mul_comm _ _)
        exact_mod_cast h1
      have hempty : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (M * e)]) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro n hn hmod
        obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
        have hn1 : 1 ≤ n := by omega
        have hn_pos : 0 < n - 1 := by omega
        have hdvd : M * e ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
        have hle := Nat.le_of_dvd hn_pos hdvd
        omega
      rw [hempty, Finset.card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      have hM_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hMpos
      have he_r : (0 : ℝ) < (e : ℝ) := by exact_mod_cast he_pos
      have hrew : ((x : ℝ) / (M : ℝ)) / (e : ℝ) = (x : ℝ) / ((M * e : ℕ) : ℝ) := by
        push_cast; field_simp [hM_r.ne', he_r.ne']
      rw [hrew]
      exact div_le_div_of_nonneg_right (by linarith) (by positivity)
  -- Step 2: Swap (a, q) outside D ∈ Dlo and apply the 6-fold injection + triple bound
  have hswap_bd :
      (∑ D ∈ Dlo, c D *
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0)) ≤
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        234375 * (1 + Real.log (z : ℝ)) ^ 3 *
          (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 := by
    have hpull :
        (∑ D ∈ Dlo, c D *
          ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
            (if Nat.Coprime D (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
                - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
            else 0)) =
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          ∑ D ∈ Dlo, c D *
            (if Nat.Coprime D (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
                - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
            else 0) := by
      have h1 : ∀ D ∈ Dlo,
          c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
            (if Nat.Coprime D (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
                - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
            else 0) =
          ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
            c D * (if Nat.Coprime D (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
                - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
            else 0) := by
        intro D _
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => Finset.mul_sum _ _ _
      rw [Finset.sum_congr rfl h1, Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => Finset.sum_comm
    rw [hpull]
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun q hq => ?_
    set K : ℝ := (x : ℝ) / ((2 * (a * q) : ℕ) : ℝ)
    have hK_ge1 : 1 ≤ K := by
      have haq_le : a * q ≤ x / L ^ 6 := (Finset.mem_filter.mp hq).2
      have ha_pos : 0 < a := (hA_props a ha).1
      have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
      have h2aq_pos : 0 < 2 * (a * q) := by have := Nat.mul_pos ha_pos hqp.pos; omega
      have h2aq_le : 2 * (a * q) ≤ x := by
        have h1 : a * q * L ^ 6 ≤ x := by
          have := Nat.mul_le_mul_right (L ^ 6) haq_le
          exact this.trans (Nat.div_mul_le_self x (L ^ 6))
        have hL6 : 2 ≤ L ^ 6 := by
          calc 2 ≤ 13 ^ 6 := by norm_num
            _ ≤ L ^ 6 := Nat.pow_le_pow_left hL_ge 6
        nlinarith
      dsimp only [K]
      exact (one_le_div (by exact_mod_cast h2aq_pos)).mpr (by exact_mod_cast h2aq_le)
    let f : ℕ → ℝ := fun e => if (e : ℝ) < K then 3 else K / (e : ℝ)
    have hf_nn : ∀ e, 0 ≤ f e := fun e => by dsimp only [f]; split_ifs <;> positivity
    have hstep1 :
        (∑ D ∈ Dlo, c D *
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ Nat.Coprime (n - 1) D)).card : ℝ) / (Nat.totient D : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0)) ≤
        ∑ D ∈ Dlo, |c D| * (((1 : ℝ) / (Nat.totient D : ℝ)) * ∑ e ∈ D.divisors, f e) := by
      refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun D hD => ?_))
      rw [abs_mul]
      refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
      by_cases hcop : Nat.Coprime D (a * q)
      · rw [if_pos hcop]
        exact hinner_mob D hD a ha q hq hcop
      · rw [if_neg hcop, abs_zero]
        exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hf_nn e)
    have hc_le : ∀ D ∈ Dlo, |c D| ≤
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ = D then (1 : ℝ) else 0 := by
      intro D _
      dsimp only [c]
      have h1 : |∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0| ≤
          ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ = D then (1 : ℝ) else 0 := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
        split_ifs
        · rw [abs_mul]
          have h1' := hlam_bd d₁ (Finset.mem_filter.mp hd₁).1
          have h2' := hlam_bd d₂ (Finset.mem_filter.mp hd₂).1
          nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
        · simp
      have hsub : Sodd ⊆ S := Finset.filter_subset _ _
      exact h1.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
        Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num) |>.trans
        (Finset.sum_le_sum fun _ _ => Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ =>
          by split_ifs <;> norm_num)
    have hstep2 :
        ∑ D ∈ Dlo, |c D| * (((1 : ℝ) / (Nat.totient D : ℝ)) * ∑ e ∈ D.divisors, f e) ≤
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, ((1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) *
          ∑ e ∈ (Nat.lcm d₁ d₂).divisors, f e := by
      have hA : ∑ D ∈ Dlo, |c D| * (((1 : ℝ) / (Nat.totient D : ℝ)) * ∑ e ∈ D.divisors, f e) ≤
          ∑ D ∈ Dlo, (∑ d₁ ∈ S, ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ = D then (1 : ℝ) else 0) *
            (((1 : ℝ) / (Nat.totient D : ℝ)) * ∑ e ∈ D.divisors, f e) :=
        Finset.sum_le_sum fun D hD => mul_le_mul_of_nonneg_right (hc_le D hD)
          (mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hf_nn e))
      have hB : ∑ D ∈ Dlo, (∑ d₁ ∈ S, ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ = D then (1 : ℝ) else 0) *
            (((1 : ℝ) / (Nat.totient D : ℝ)) * ∑ e ∈ D.divisors, f e) =
          ∑ d₁ ∈ S, ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ ∈ Dlo then
            ((1 : ℝ) / (Nat.totient (Nat.lcm d₁ d₂) : ℝ)) * ∑ e ∈ (Nat.lcm d₁ d₂).divisors, f e
          else 0 := by
        simp_rw [Finset.sum_mul, ite_mul, one_mul, zero_mul]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        rw [Finset.sum_ite_eq]
      exact hA.trans (hB.le.trans (Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum fun d₂ _ => by
        split_ifs
        · exact le_rfl
        · exact mul_nonneg (by positivity) (Finset.sum_nonneg fun e _ => hf_nn e)))
    have hstep3 := sum_lcm_divisors_le_sixfold (z := z) f hf_nn
    have hG_bd : ∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ) ≤ 5 * (1 + Real.log (z : ℝ)) :=
      sum_inv_totient_sqf_le hz1
    have hG_cube : (∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ)) ^ 3 ≤ 125 * (1 + Real.log (z : ℝ)) ^ 3 := by
      have hnn : 0 ≤ ∑ k ∈ S, (1 : ℝ) / (Nat.totient k : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      have := pow_le_pow_left₀ hnn hG_bd 3
      linarith [show (5 * (1 + Real.log (z : ℝ))) ^ 3 = 125 * (1 + Real.log (z : ℝ)) ^ 3 by ring]
    have htrip := sum_triple_rem_le (z := z) hK_ge1
    have htrip_nn : 0 ≤ ∑ g ∈ S, ∑ e₁ ∈ S, ∑ e₂ ∈ S,
        f (g * e₁ * e₂) / ((Nat.totient g : ℝ) * (Nat.totient e₁ : ℝ) * (Nat.totient e₂ : ℝ)) :=
      Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ =>
        div_nonneg (hf_nn _) (by positivity)
    have hprod := mul_le_mul hG_cube htrip htrip_nn (by
      have : 0 ≤ Real.log (z : ℝ) := Real.log_nonneg (by exact_mod_cast hz1)
      positivity)
    linarith [hstep1, hstep2, hstep3, hprod]
  -- Step 3: Split q ∈ Q (a * q ≤ x / L ^ 6) at a * q ≤ x / L ^ 10
  have hlogz_le_2L : 1 + Real.log (z : ℝ) ≤ 3 * (L : ℝ) := by
    have hz_r : (z : ℝ) ≤ (x : ℝ) := by exact_mod_cast hz_le_x
    have hlogz : Real.log (z : ℝ) ≤ Real.log (x : ℝ) := Real.log_le_log (by exact_mod_cast hz1) hz_r
    have hL1 : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L by omega)
    linarith
  have hsum_q_bd : ∀ a ∈ A,
      (∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        234375 * (1 + Real.log (z : ℝ)) ^ 3 *
          (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3) ≤
      (170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
       6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3)) * ((1 : ℝ) / (a : ℝ)) :=
    fun a ha => sum_q_split_bound hx_pos hz1 hL_ge hL_ge_half_log hlogz_le_2L (hA_props a ha).1
      (fun q hq => (Finset.mem_filter.mp hq).2.1)
  -- Step 4: Compare constants via fourth-root bound on L
  have hcoeff :
      170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
      6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) ≤
      (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) :=
    coeff_fourth_root_bound hx_pos hlogx_pos hL_ge hL_ge_half_log hL_ge_big
  -- Step 5: Combine and factor totient
  have hsumA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
    refine Finset.sum_le_sum fun a ha => ?_
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr (hA_props a ha).1)
      (by exact_mod_cast Nat.totient_le a)
  have htot_factor :
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) =
      (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) *
      (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨_, r₁, r₂, hr₁, hr₂, hr₁_le, hr₂_le, ha_eq⟩ := hA_props a ha
    obtain ⟨hqIoc, hqp, _⟩ := Finset.mem_filter.mp hq
    have hqgt : u ^ 4 < q := (Finset.mem_Ioc.mp hqIoc).1
    have hcop : Nat.Coprime a q := by
      rw [ha_eq]
      have hc1 : Nat.Coprime r₁ q := by
        rw [Nat.coprime_comm]
        exact hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₁.pos (by omega))
      have hc2 : Nat.Coprime r₂ q := by
        rw [Nat.coprime_comm]
        exact hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₂.pos (by omega))
      exact hc1.mul_left hc2
    rw [Nat.totient_mul hcop, Nat.totient_prime hqp]
    push_cast; ring
  have hQ_ge := hQ_lo u huQ
  have hSA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) :=
    Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)
  have hcoeff_nn : 0 ≤ 170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
      6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3) := by
    have : 0 ≤ Real.log (L : ℝ) := Real.log_nonneg (by exact_mod_cast (show 1 ≤ L by omega))
    positivity
  calc ∑ D ∈ Dlo, c D * _
      ≤ ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          234375 * (1 + Real.log (z : ℝ)) ^ 3 *
            (1 + Real.log ((x : ℝ) / ((2 * (a * q) : ℕ) : ℝ))) ^ 3 := hswap_bd
    _ ≤ ∑ a ∈ A, (170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
          6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3)) * ((1 : ℝ) / (a : ℝ)) :=
        Finset.sum_le_sum hsum_q_bd
    _ = (170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
          6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3)) *
          ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := (Finset.mul_sum _ _ _).symm
    _ ≤ (170859375 * ((x : ℝ) / (L : ℝ) ^ 4) +
          6328125 * (1 + 10 * Real.log (L : ℝ)) ^ 3 * ((x : ℝ) / (L : ℝ) ^ 3)) *
          ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := mul_le_mul_of_nonneg_left hsumA_le hcoeff_nn
    _ ≤ ((1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) *
          ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := mul_le_mul_of_nonneg_right hcoeff hSA_nn
    _ = (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) := by ring
    _ ≤ (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hQ_ge hSA_nn)
          (mul_nonneg (by norm_num) (div_nonneg (div_nonneg hx_pos.le (by norm_num)) hlogx_pos.le))
    _ = (1 / 48000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by rw [htot_factor]

