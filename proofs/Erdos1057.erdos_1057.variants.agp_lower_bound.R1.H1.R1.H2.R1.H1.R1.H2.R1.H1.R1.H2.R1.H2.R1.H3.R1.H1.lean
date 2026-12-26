import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of the tiny-divisor regime (`1 ≤ D ≤ (Nat.log 2 x)^3`) of the centered odd-progression
universal Selberg discrepancy (`H1` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1`).
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1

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

private lemma card_mult_in_ap_Ioc {x M D : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D) (hcop : Nat.Coprime D M) :
    |((((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ D ∣ n)).card : ℝ) -
      ((x : ℝ) / 2) / ((M * D : ℕ) : ℝ))| ≤ 3 := by
  let P : ℕ → Prop := fun n => n ≡ 1 [MOD M] ∧ D ∣ n
  have hdisj : Disjoint ((Finset.Icc 1 (x / 2)).filter P) ((Finset.Ioc (x / 2) x).filter P) := by
    rw [Finset.disjoint_left]
    intro n hn1 hn2
    have h1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn1).1).2
    have h2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn2).1).1
    omega
  have hunion : (Finset.Icc 1 x).filter P =
      (Finset.Icc 1 (x / 2)).filter P ∪ (Finset.Ioc (x / 2) x).filter P := by
    ext n
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hP⟩
      by_cases hle : n ≤ x / 2
      · exact Or.inl ⟨⟨h1, hle⟩, hP⟩
      · exact Or.inr ⟨⟨by omega, h2⟩, hP⟩
    · rintro (⟨⟨h1, h2⟩, hP⟩ | ⟨⟨h1, h2⟩, hP⟩)
      · exact ⟨⟨h1, by omega⟩, hP⟩
      · exact ⟨⟨by omega, h2⟩, hP⟩
  have hcard_eq : ((Finset.Icc 1 x).filter P).card =
      ((Finset.Icc 1 (x / 2)).filter P).card + ((Finset.Ioc (x / 2) x).filter P).card := by
    rw [hunion, Finset.card_union_of_disjoint hdisj]
  have hcard_r : (((Finset.Ioc (x / 2) x).filter P).card : ℝ) =
      (((Finset.Icc 1 x).filter P).card : ℝ) - (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) := by
    have : (((Finset.Icc 1 x).filter P).card : ℝ) =
        (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) + (((Finset.Ioc (x / 2) x).filter P).card : ℝ) := by
      exact_mod_cast hcard_eq
    linarith
  have h1 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.card_mult_in_ap
    (x := x) hM hD hcop
  have h2 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.card_mult_in_ap
    (x := x / 2) hM hD hcop
  have hhalf_err : |((x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2) / ((M * D : ℕ) : ℝ)| ≤ 1 := by
    have hMD_ge1 : (1 : ℝ) ≤ ((M * D : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos hM hD
    have hnum_lo : (0 : ℝ) ≤ (x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2 := by
      have : 2 * (x / 2) ≤ x := Nat.mul_div_le x 2
      have hcast : (2 : ℝ) * ((x / 2 : ℕ) : ℝ) ≤ (x : ℝ) := by exact_mod_cast this
      linarith
    have hnum_hi : (x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2 ≤ 1 := by
      have : x ≤ 2 * (x / 2) + 1 := by omega
      have hcast : (x : ℝ) ≤ (2 : ℝ) * ((x / 2 : ℕ) : ℝ) + 1 := by exact_mod_cast this
      linarith
    rw [abs_of_nonneg (div_nonneg hnum_lo (by linarith)), div_le_one (by linarith)]
    linarith
  rw [hcard_r]
  have hdecomp :
      (((Finset.Icc 1 x).filter P).card : ℝ) - (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) -
        ((x : ℝ) / 2) / ((M * D : ℕ) : ℝ) =
      ((((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) / ((M * D : ℕ) : ℝ)) -
      ((((Finset.Icc 1 (x / 2)).filter P).card : ℝ) - ((x / 2 : ℕ) : ℝ) / ((M * D : ℕ) : ℝ)) +
      ((x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2) / ((M * D : ℕ) : ℝ) := by ring
  rw [hdecomp]
  have htri1 := abs_add_le
    (((((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) / ((M * D : ℕ) : ℝ)) -
      ((((Finset.Icc 1 (x / 2)).filter P).card : ℝ) - ((x / 2 : ℕ) : ℝ) / ((M * D : ℕ) : ℝ)))
    (((x : ℝ) - ((x / 2 : ℕ) : ℝ) - (x : ℝ) / 2) / ((M * D : ℕ) : ℝ))
  have htri2 := abs_sub
    ((((Finset.Icc 1 x).filter P).card : ℝ) - (x : ℝ) / ((M * D : ℕ) : ℝ))
    ((((Finset.Icc 1 (x / 2)).filter P).card : ℝ) - ((x / 2 : ℕ) : ℝ) / ((M * D : ℕ) : ℝ))
  linarith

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

private lemma sum_inv_lcm_le_harmonic_cube {K : ℕ} :
    let I := Finset.Icc 1 K
    ∑ d₁ ∈ I, ∑ d₂ ∈ I, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤
      (∑ k ∈ I, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  intro I
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hlcm_eq : ∀ d₁ ∈ I, ∀ d₂ ∈ I,
      Nat.lcm d₁ d₂ = Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    have h1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1_pos
    have h1 : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have h2 : Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hmul : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ =
        Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) := by
      calc Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
        _ = (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂)) * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by
            rw [h1, h2]
        _ = Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hLHS : ∑ d₁ ∈ I, ∑ d₂ ∈ I, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ p ∈ I ×ˢ I, (1 : ℝ) / ((f p).1 * (f p).2.1 * (f p).2.2 : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [hlcm_eq d₁ hd₁ d₂ hd₂]
    dsimp only [f]; push_cast; rfl
  rw [hLHS]
  have himg_sub : (I ×ˢ I).image f ⊆ I ×ˢ (I ×ˢ I) := by
    intro t ht
    obtain ⟨⟨d₁, d₂⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    have h1_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
    have h2_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
    have h1_le : d₁ ≤ K := (Finset.mem_Icc.mp hd₁).2
    have h2_le : d₂ ≤ K := (Finset.mem_Icc.mp hd₂).2
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ h1_pos
    have hg_le : Nat.gcd d₁ d₂ ≤ K := (Nat.le_of_dvd h1_pos (Nat.gcd_dvd_left d₁ d₂)).trans h1_le
    have he1_pos : 0 < d₁ / Nat.gcd d₁ d₂ := Nat.div_pos (Nat.le_of_dvd h1_pos (Nat.gcd_dvd_left d₁ d₂)) hg_pos
    have he2_pos : 0 < d₂ / Nat.gcd d₁ d₂ := Nat.div_pos (Nat.le_of_dvd h2_pos (Nat.gcd_dvd_right d₁ d₂)) hg_pos
    have he1_le : d₁ / Nat.gcd d₁ d₂ ≤ K := (Nat.div_le_self _ _).trans h1_le
    have he2_le : d₂ / Nat.gcd d₁ d₂ ≤ K := (Nat.div_le_self _ _).trans h2_le
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1_pos, he1_le⟩,
        Finset.mem_Icc.mpr ⟨he2_pos, he2_le⟩⟩⟩
  have hinj : Set.InjOn f (↑(I ×ˢ I) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    dsimp only [f] at heq
    have hg : Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := congrArg Prod.fst heq
    have h1 : a₁ / Nat.gcd a₁ b₁ = a₂ / Nat.gcd a₂ b₂ := congrArg (fun t => t.2.1) heq
    have h2 : b₁ / Nat.gcd a₁ b₁ = b₂ / Nat.gcd a₂ b₂ := congrArg (fun t => t.2.2) heq
    have ha : a₁ = a₂ := by
      calc a₁ = Nat.gcd a₁ b₁ * (a₁ / Nat.gcd a₁ b₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁)).symm
        _ = Nat.gcd a₂ b₂ * (a₂ / Nat.gcd a₂ b₂) := by rw [h1, hg]
        _ = a₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)
    have hb : b₁ = b₂ := by
      calc b₁ = Nat.gcd a₁ b₁ * (b₁ / Nat.gcd a₁ b₁) := (Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁)).symm
        _ = Nat.gcd a₂ b₂ * (b₂ / Nat.gcd a₂ b₂) := by rw [h2, hg]
        _ = b₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)
    exact Prod.ext ha hb
  have hsum_img : ∑ p ∈ I ×ˢ I, (1 : ℝ) / ((f p).1 * (f p).2.1 * (f p).2.2 : ℝ) =
      ∑ t ∈ (I ×ˢ I).image f, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
    (Finset.sum_image (f := fun t : ℕ × ℕ × ℕ => (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ))) hinj).symm
  rw [hsum_img]
  have hle := Finset.sum_le_sum_of_subset_of_nonneg himg_sub
    (f := fun t : ℕ × ℕ × ℕ => (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)))
    (fun _ _ _ => by positivity)
  have hcube : ∑ t ∈ I ×ˢ (I ×ˢ I), (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) =
      (∑ k ∈ I, (1 : ℝ) / (k : ℝ)) ^ 3 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have hinner : ∀ g ∈ I, ∑ e₁ ∈ I, ∑ e₂ ∈ I, (1 : ℝ) / ((g : ℝ) * (e₁ : ℝ) * (e₂ : ℝ)) =
        ((1 : ℝ) / (g : ℝ)) * ((∑ k ∈ I, (1 : ℝ) / (k : ℝ)) * (∑ k ∈ I, (1 : ℝ) / (k : ℝ))) := by
      intro g _
      rw [Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₁ _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun e₂ _ => by ring
    rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul]
    ring
  exact hle.trans_eq hcube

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
    rw [h4, Real.log_pow]
    push_cast
    linarith [Real.log_two_lt_d9]
  have hlogt_ge : 8 * Real.log 4 ≤ Real.log t := by
    have hpow : (4 : ℝ) ^ 8 ≤ t := by norm_num; linarith
    have := Real.log_le_log (by positivity) hpow
    rwa [Real.log_pow, Nat.cast_ofNat] at this
  have hlogt4 : (7 / 8 : ℝ) * Real.log t ≤ Real.log (t / 4) := by
    rw [Real.log_div ht_pos.ne' (by norm_num)]
    linarith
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
      have h2 := Real.log_two_gt_d9
      nlinarith
    exact (div_le_div_of_nonneg_right hnum hlogt_pos.le).trans hpi
  have hhi : (Nat.primeCounting ⌊t / 4⌋₊ : ℝ) ≤ (40 / 100 : ℝ) * t / Real.log t := by
    have hpi := hM₁ (t / 4) (by linarith)
    have hnum : (Real.log 4 + 1 / 100) * (t / 4) ≤ (35 / 100 : ℝ) * t := by
      nlinarith only [hlog4_lt, ht_pos]
    calc (Nat.primeCounting ⌊t / 4⌋₊ : ℝ)
        ≤ (Real.log 4 + 1 / 100) * (t / 4) / Real.log (t / 4) := hpi
      _ ≤ (35 / 100 : ℝ) * t / Real.log (t / 4) :=
          div_le_div_of_nonneg_right hnum hlogt4_pos.le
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
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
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
    have h := hpi t ht_ge_T₀
    rwa [hfl1, hfl2] at h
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
            have := hqp.two_le
            exact_mod_cast (show 0 < q - 1 by omega)
          have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ t := by
            have hqhi := (Finset.mem_Ioc.mp hqIoc).2
            dsimp only [t]
            exact_mod_cast (show q - 1 ≤ 4 * u ^ 4 by omega)
          exact one_div_le_one_div_of_le hq1_pos hq1_le
  have hlog_inv : (1 / 4 : ℝ) / Real.log (x : ℝ) ≤ (1 / 4 : ℝ) / Real.log t :=
    div_le_div_of_nonneg_left (by norm_num) hlogt_pos hlogt_le
  exact hlog_inv.trans (hsum_sub.trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity))

end OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta
open OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1.H1 := by
  obtain ⟨U_Q, hUQ2, hQ_lo⟩ := sum_inv_Q_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log (2 * (4000000000 : ℝ) ^ 4)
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
  set Dtiny : Finset ℕ := (Finset.Icc 1 (L ^ 3)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  have hx_ge : 2 ^ 13 ≤ x := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hz1 : 1 ≤ z :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) by
      simpa using Real.one_le_rpow hx_ge1 (by norm_num))
  have hL_ge : 13 ≤ L := by
    have := Nat.log_mono_right (b := 2) hx_ge
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have hlogx_ge : (26 * (4000000000 : ℝ) ^ 4) ≤ Real.log (x : ℝ) := by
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
  have hL_ge_big : (4000000000 : ℝ) ^ 4 ≤ (L : ℝ) := by linarith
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
  -- Step 1: Uniform bound on the inner sum over (a, q) for each D ∈ Dtiny
  have hinner_bd : ∀ D ∈ Dtiny,
      |∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (if Nat.Coprime D (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
        else 0)| ≤
      3 * ((x : ℝ) / (L : ℝ) ^ 6) * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := by
    intro D hD
    obtain ⟨hDIcc, _, hDodd⟩ := Finset.mem_filter.mp hD
    have hD_pos : 1 ≤ D := (Finset.mem_Icc.mp hDIcc).1
    have hcop2 : Nat.Coprime D 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hDodd).symm
    have hrew : 3 * ((x : ℝ) / (L : ℝ) ^ 6) * ∑ a ∈ A, (1 : ℝ) / (a : ℝ) =
        ∑ a ∈ A, 3 * ((x : ℝ) / ((a * L ^ 6 : ℕ) : ℝ)) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast; ring
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun a ha => ?_)
    have ha_pos : 0 < a := (hA_props a ha).1
    let Qsub := Q.filter (fun q => a * q ≤ x / L ^ 6)
    have hcard_le : (Qsub.card : ℝ) ≤ (x : ℝ) / ((a * L ^ 6 : ℕ) : ℝ) := by
      have hsub : Qsub ⊆ Finset.Icc 1 (x / (a * L ^ 6)) := by
        intro q hq
        obtain ⟨hqQ, haq_le⟩ := Finset.mem_filter.mp hq
        have hq_pos : 1 ≤ q := (Finset.mem_filter.mp hqQ).2.1.one_le
        have hL6_pos : 0 < L ^ 6 := pow_pos (by omega) 6
        have h1 : a * q * L ^ 6 ≤ x := by
          have := (Nat.le_div_iff_mul_le hL6_pos).mp haq_le
          linarith
        have h2 : q ≤ x / (a * L ^ 6) :=
          (Nat.le_div_iff_mul_le (Nat.mul_pos ha_pos hL6_pos)).mpr (by linarith)
        exact Finset.mem_Icc.mpr ⟨hq_pos, h2⟩
      have hc : Qsub.card ≤ x / (a * L ^ 6) := by
        calc Qsub.card ≤ (Finset.Icc 1 (x / (a * L ^ 6))).card := Finset.card_le_card hsub
          _ = x / (a * L ^ 6) := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      have hc_r : (Qsub.card : ℝ) ≤ ((x / (a * L ^ 6) : ℕ) : ℝ) := by exact_mod_cast hc
      have hdiv_r : ((x / (a * L ^ 6) : ℕ) : ℝ) ≤ (x : ℝ) / ((a * L ^ 6 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((a * L ^ 6 : ℕ) : ℝ) := by
          exact_mod_cast Nat.mul_pos ha_pos (pow_pos (by omega : 0 < L) 6)
        rw [le_div_iff₀ hpos]
        exact_mod_cast Nat.div_mul_le_self x (a * L ^ 6)
      exact hc_r.trans hdiv_r
    calc |∑ q ∈ Qsub, (if Nat.Coprime D (a * q) then _ else 0)|
        ≤ ∑ q ∈ Qsub, |if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _q ∈ Qsub, (3 : ℝ) := by
          refine Finset.sum_le_sum fun q hq => ?_
          by_cases hcop : Nat.Coprime D (a * q)
          · rw [if_pos hcop]
            have hqp : q.Prime := (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).2.1
            have h2aq_pos : 1 ≤ 2 * (a * q) := by
              have := Nat.mul_pos ha_pos hqp.pos
              omega
            exact card_mult_in_ap_Ioc h2aq_pos hD_pos (hcop2.mul_right hcop)
          · rw [if_neg hcop, abs_zero]; norm_num
      _ = 3 * (Qsub.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
      _ ≤ 3 * ((x : ℝ) / ((a * L ^ 6 : ℕ) : ℝ)) := mul_le_mul_of_nonneg_left hcard_le (by norm_num)
  -- Step 2: Bound ∑ D ∈ Dtiny, |c D| ≤ L^3 * (1 + log(L^3))^3
  have hc_sum_le : ∑ D ∈ Dtiny, |c D| ≤ (L : ℝ) ^ 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 := by
    have hstepA : ∑ D ∈ Dtiny, |c D| ≤
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0 := by
      have h1 : ∑ D ∈ Dtiny, |c D| ≤
          ∑ D ∈ Dtiny, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ = D then (1 : ℝ) else 0 := by
        refine Finset.sum_le_sum fun D _ => ?_
        dsimp only [c]
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₁ hd₁ => ?_)
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun d₂ hd₂ => ?_)
        split_ifs
        · have hd₁S : d₁ ∈ S := (Finset.mem_filter.mp hd₁).1
          have hd₂S : d₂ ∈ S := (Finset.mem_filter.mp hd₂).1
          rw [abs_mul]
          have b1 := hlam_bd d₁ hd₁S
          have b2 := hlam_bd d₂ hd₂S
          nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
        · simp
      have h2 : (∑ D ∈ Dtiny, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ = D then (1 : ℝ) else 0) ≤
          ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0 := by
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun d₁ _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_le_sum fun d₂ _ => ?_
        rw [Finset.sum_ite_eq]
        by_cases hmem : Nat.lcm d₁ d₂ ∈ Dtiny
        · have hle : Nat.lcm d₁ d₂ ≤ L ^ 3 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hmem).1).2
          rw [if_pos hmem, if_pos hle]
        · rw [if_neg hmem]
          split_ifs <;> norm_num
      exact h1.trans h2
    let I := Finset.Icc 1 (L ^ 3)
    have hstepB : (∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0) ≤
        (L : ℝ) ^ 3 * ∑ d₁ ∈ I, ∑ d₂ ∈ I, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) := by
      have hsub_le : (∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0) ≤
          ∑ d₁ ∈ I, ∑ d₂ ∈ I, if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0 := by
        have hinner1 : ∀ d₁ ∈ Sodd,
            (∑ d₂ ∈ Sodd, if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0) =
            ∑ d₂ ∈ Sodd.filter (fun d => d ≤ L ^ 3), if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0 := by
          intro d₁ hd₁
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun d₂ hd₂ hnot => ?_
          have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).1).1
          have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).1).1
          have hgt : L ^ 3 < d₂ := by
            by_contra! hle
            exact hnot (Finset.mem_filter.mpr ⟨hd₂, hle⟩)
          have hlcm_ge : d₂ ≤ Nat.lcm d₁ d₂ :=
            Nat.le_of_dvd (Nat.lcm_pos hd₁_pos hd₂_pos) (Nat.dvd_lcm_right d₁ d₂)
          rw [if_neg (by omega)]
        rw [Finset.sum_congr rfl hinner1]
        have houter1 : (∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd.filter (fun d => d ≤ L ^ 3),
              if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0) =
            ∑ d₁ ∈ Sodd.filter (fun d => d ≤ L ^ 3), ∑ d₂ ∈ Sodd.filter (fun d => d ≤ L ^ 3),
              if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0 := by
          symm
          refine Finset.sum_subset (Finset.filter_subset _ _) fun d₁ hd₁ hnot => ?_
          refine Finset.sum_eq_zero fun d₂ hd₂ => ?_
          have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₁).1).1).1
          have hd₂_pos : 0 < d₂ :=
            (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hd₂).1).1).1).1
          have hgt : L ^ 3 < d₁ := by
            by_contra! hle
            exact hnot (Finset.mem_filter.mpr ⟨hd₁, hle⟩)
          have hlcm_ge : d₁ ≤ Nat.lcm d₁ d₂ :=
            Nat.le_of_dvd (Nat.lcm_pos hd₁_pos hd₂_pos) (Nat.dvd_lcm_left d₁ d₂)
          rw [if_neg (by omega)]
        rw [houter1]
        have hsubI : Sodd.filter (fun d => d ≤ L ^ 3) ⊆ I := by
          intro d hd
          obtain ⟨hdOdd, hdle⟩ := Finset.mem_filter.mp hd
          have hd1 : 1 ≤ d := (Finset.mem_Icc.mp (Finset.mem_filter.mp (Finset.mem_filter.mp hdOdd).1).1).1
          exact Finset.mem_Icc.mpr ⟨hd1, hdle⟩
        calc ∑ d₁ ∈ Sodd.filter (fun d => d ≤ L ^ 3), ∑ d₂ ∈ Sodd.filter (fun d => d ≤ L ^ 3),
                (if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0)
            ≤ ∑ d₁ ∈ Sodd.filter (fun d => d ≤ L ^ 3), ∑ d₂ ∈ I,
                (if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0) :=
              Finset.sum_le_sum fun d₁ _ =>
                Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ => by split_ifs <;> norm_num
          _ ≤ ∑ d₁ ∈ I, ∑ d₂ ∈ I, (if Nat.lcm d₁ d₂ ≤ L ^ 3 then (1 : ℝ) else 0) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsubI fun _ _ _ =>
                Finset.sum_nonneg fun _ _ => by split_ifs <;> norm_num
      refine hsub_le.trans ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d₁ hd₁ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_le_sum fun d₂ hd₂ => ?_
      have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp hd₁).1
      have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp hd₂).1
      have hlcm_pos : (0 : ℝ) < (Nat.lcm d₁ d₂ : ℝ) := by exact_mod_cast Nat.lcm_pos hd₁_pos hd₂_pos
      split_ifs with hle
      · have hle_r : (Nat.lcm d₁ d₂ : ℝ) ≤ (L : ℝ) ^ 3 := by exact_mod_cast hle
        rw [mul_one_div, one_le_div hlcm_pos]
        exact hle_r
      · positivity
    have hstepC : ∑ d₁ ∈ I, ∑ d₂ ∈ I, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤
        (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 := by
      have h1 := sum_inv_lcm_le_harmonic_cube (K := L ^ 3)
      have h2 := harmonic_le_one_add_log (Nat.one_le_pow 3 L (by omega))
      have hnn : 0 ≤ ∑ k ∈ I, (1 : ℝ) / (k : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
      exact h1.trans (pow_le_pow_left₀ hnn h2 3)
    exact hstepA.trans (hstepB.trans (mul_le_mul_of_nonneg_left hstepC (pow_nonneg (Nat.cast_nonneg _) 3)))
  -- Step 3: Compare constants via elementary fourth-root log bound
  have hsumA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos : 0 < a := (hA_props a ha).1
    exact one_div_le_one_div_of_le (by exact_mod_cast Nat.totient_pos.mpr ha_pos)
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
  have h1logL3_nn : 0 ≤ 1 + Real.log ((L ^ 3 : ℕ) : ℝ) := by
    have hL1 : (1 : ℝ) ≤ ((L ^ 3 : ℕ) : ℝ) := by
      exact_mod_cast (pow_pos (by omega : 0 < L) 3)
    linarith [Real.log_nonneg hL1]
  have hcoeff :
      (L : ℝ) ^ 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 * (3 * ((x : ℝ) / (L : ℝ) ^ 6)) ≤
      (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
    have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
    set s : ℝ := Real.sqrt (Real.sqrt (L : ℝ))
    have hs_pos : 0 < s := Real.sqrt_pos.mpr (Real.sqrt_pos.mpr hL_pos)
    have hs4 : s ^ 4 = (L : ℝ) := by
      dsimp only [s]
      have h1 : (Real.sqrt (Real.sqrt (L : ℝ))) ^ 2 = Real.sqrt (L : ℝ) :=
        Real.sq_sqrt (Real.sqrt_nonneg _)
      calc (Real.sqrt (Real.sqrt (L : ℝ))) ^ 4
          = ((Real.sqrt (Real.sqrt (L : ℝ))) ^ 2) ^ 2 := by ring
        _ = (Real.sqrt (L : ℝ)) ^ 2 := by rw [h1]
        _ = (L : ℝ) := Real.sq_sqrt hL_pos.le
    have hs_ge : (4000000000 : ℝ) ≤ s := by
      by_contra! hlt
      have : s ^ 4 < (4000000000 : ℝ) ^ 4 := pow_lt_pow_left₀ hlt hs_pos.le (by norm_num)
      linarith
    have hlogL_le : Real.log (L : ℝ) ≤ 4 * s := by
      have h1 : Real.log s ≤ s - 1 := Real.log_le_sub_one_of_pos hs_pos
      have h2 : Real.log s = (1 / 4 : ℝ) * Real.log (L : ℝ) := by
        dsimp only [s]
        rw [Real.log_sqrt (Real.sqrt_nonneg _), Real.log_sqrt hL_pos.le]
        ring
      linarith
    have hlogL3 : Real.log ((L ^ 3 : ℕ) : ℝ) = 3 * Real.log (L : ℝ) := by
      push_cast; rw [Real.log_pow]; ring
    have h1log_le : 1 + Real.log ((L ^ 3 : ℕ) : ℝ) ≤ 13 * s := by
      rw [hlogL3]
      linarith
    have hcube_le : (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 ≤ 2197 * s ^ 3 := by
      calc (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3
          ≤ (13 * s) ^ 3 := pow_le_pow_left₀ h1logL3_nn h1log_le 3
        _ = 2197 * s ^ 3 := by ring
    have hLHS_eq : (L : ℝ) ^ 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 * (3 * ((x : ℝ) / (L : ℝ) ^ 6)) =
        (3 * (x : ℝ) * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3) / (L : ℝ) ^ 3 := by
      field_simp [hL_pos.ne']
    have hRHS_eq : (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) =
        (x : ℝ) / (128000 * (Real.log (x : ℝ)) ^ 2) := by
      field_simp [hlogx_pos.ne']; ring
    rw [hLHS_eq, hRHS_eq, div_le_div_iff₀ (pow_pos hL_pos 3) (mul_pos (by norm_num) (sq_pos_of_pos hlogx_pos))]
    have hlogx_sq : (Real.log (x : ℝ)) ^ 2 ≤ 4 * (L : ℝ) ^ 2 := by
      have : Real.log (x : ℝ) ≤ 2 * (L : ℝ) := by linarith
      have := pow_le_pow_left₀ hlogx_pos.le this 2
      linarith [show (2 * (L : ℝ)) ^ 2 = 4 * (L : ℝ) ^ 2 by ring]
    have hcore : 3 * 128000 * (2197 * s ^ 3) * (4 * (L : ℝ) ^ 2) ≤ (L : ℝ) ^ 3 := by
      have hnum : (3374592000 : ℝ) ≤ s := by linarith
      have hmul := mul_le_mul_of_nonneg_right hnum
        (mul_nonneg (pow_nonneg hs_pos.le 3) (sq_nonneg (L : ℝ)))
      calc 3 * 128000 * (2197 * s ^ 3) * (4 * (L : ℝ) ^ 2)
          = 3374592000 * (s ^ 3 * (L : ℝ) ^ 2) := by ring
        _ ≤ s * (s ^ 3 * (L : ℝ) ^ 2) := hmul
        _ = s ^ 4 * (L : ℝ) ^ 2 := by ring
        _ = (L : ℝ) ^ 3 := by rw [hs4]; ring
    have hpart1 : 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 * (128000 * (Real.log (x : ℝ)) ^ 2) ≤
        (L : ℝ) ^ 3 := by
      calc 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 * (128000 * (Real.log (x : ℝ)) ^ 2)
          ≤ 3 * (2197 * s ^ 3) * (128000 * (4 * (L : ℝ) ^ 2)) := by
            refine mul_le_mul (mul_le_mul_of_nonneg_left hcube_le (by norm_num))
              (mul_le_mul_of_nonneg_left hlogx_sq (by norm_num))
              (mul_nonneg (by norm_num) (sq_nonneg _))
              (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) (pow_nonneg hs_pos.le 3)))
        _ = 3 * 128000 * (2197 * s ^ 3) * (4 * (L : ℝ) ^ 2) := by ring
        _ ≤ (L : ℝ) ^ 3 := hcore
    have hmulx := mul_le_mul_of_nonneg_left hpart1 hx_pos.le
    linarith
  -- Step 4: Conclude
  have hmain :
      (∑ D ∈ Dtiny, c D *
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          (if Nat.Coprime D (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
          else 0)) ≤
      (∑ D ∈ Dtiny, |c D|) * (3 * ((x : ℝ) / (L : ℝ) ^ 6) * ∑ a ∈ A, (1 : ℝ) / (a : ℝ)) := by
    refine (le_abs_self _).trans ((Finset.abs_sum_le_sum_abs _ _).trans ?_)
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun D hD => ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (hinner_bd D hD) (abs_nonneg _)
  have h3xL6_nn : (0 : ℝ) ≤ 3 * ((x : ℝ) / (L : ℝ) ^ 6) :=
    mul_nonneg (by norm_num) (div_nonneg hx_pos.le (pow_nonneg (Nat.cast_nonneg _) 6))
  have hL3c_nn : (0 : ℝ) ≤ (L : ℝ) ^ 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 :=
    mul_nonneg (pow_nonneg (Nat.cast_nonneg _) 3) (pow_nonneg h1logL3_nn 3)
  calc ∑ D ∈ Dtiny, c D * _
      ≤ (∑ D ∈ Dtiny, |c D|) * (3 * ((x : ℝ) / (L : ℝ) ^ 6) * ∑ a ∈ A, (1 : ℝ) / (a : ℝ)) := hmain
    _ ≤ ((L : ℝ) ^ 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3) *
          (3 * ((x : ℝ) / (L : ℝ) ^ 6) * ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) := by
        refine mul_le_mul hc_sum_le (mul_le_mul_of_nonneg_left hsumA_le h3xL6_nn)
          (mul_nonneg h3xL6_nn (Finset.sum_nonneg fun _ _ => div_nonneg zero_le_one (Nat.cast_nonneg _)))
          hL3c_nn
    _ = ((L : ℝ) ^ 3 * (1 + Real.log ((L ^ 3 : ℕ) : ℝ)) ^ 3 * (3 * ((x : ℝ) / (L : ℝ) ^ 6))) *
          ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by ring
    _ ≤ ((1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) *
          ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) :=
        mul_le_mul_of_nonneg_right hcoeff hSA_nn
    _ = (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) := by ring
    _ ≤ (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_
          (mul_nonneg (by norm_num) (div_nonneg (div_nonneg hx_pos.le (by norm_num)) hlogx_pos.le))
        exact mul_le_mul_of_nonneg_left hQ_ge hSA_nn
    _ = (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by rw [htot_factor]
