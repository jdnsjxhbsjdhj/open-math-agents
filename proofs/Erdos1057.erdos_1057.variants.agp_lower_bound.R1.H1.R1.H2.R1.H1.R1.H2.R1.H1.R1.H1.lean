import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Proof of the coprime-drop correction bound for universal Selberg weights (`R1.H1`)

We prove that for `u ≥ 10^10`, `x = u^13`, `z = floor(x^(499/1000))`, and every
`a = r₁ * r₂ ∈ A` and `q ∈ Q`, the non-coprime portion of the universal Selberg
quadratic form is bounded in absolute value by `(2/1000) / log x`.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open Finset Real ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

private lemma moebius_sq_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : (μ k) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma abs_moebius_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : |μ k| = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, abs_pow, abs_neg, abs_one, one_pow]

private lemma sum_inv_totient_divisors_sqf {m : ℕ} (hm : Squarefree m) :
    ∑ d ∈ m.divisors, (1 : ℝ) / (Nat.totient d : ℝ) = (m : ℝ) / (Nat.totient m : ℝ) := by
  have hm_pos : 0 < m := Nat.pos_of_ne_zero hm.ne_zero
  have hphi_pos : 0 < Nat.totient m := Nat.totient_pos.mpr hm_pos
  have hphi_ne : (Nat.totient m : ℝ) ≠ 0 := by exact_mod_cast hphi_pos.ne'
  rw [eq_div_iff hphi_ne, Finset.sum_mul]
  have hterm : ∀ d ∈ m.divisors,
      (1 : ℝ) / (Nat.totient d : ℝ) * (Nat.totient m : ℝ) = (Nat.totient (m / d) : ℝ) := by
    intro d hd
    have hdm : d ∣ m := Nat.dvd_of_mem_divisors hd
    have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdm hm_pos
    have hcop : Nat.Coprime d (m / d) := by
      rw [Nat.coprime_iff_gcd_eq_one]
      have hg : Nat.gcd d (m / d) * Nat.gcd d (m / d) ∣ m := by
        have h1 := mul_dvd_mul (Nat.gcd_dvd_left d (m / d)) (Nat.gcd_dvd_right d (m / d))
        rwa [Nat.mul_div_cancel' hdm] at h1
      exact Nat.isUnit_iff.mp (hm _ hg)
    have hmul : Nat.totient m = Nat.totient d * Nat.totient (m / d) := by
      conv_lhs => rw [← Nat.mul_div_cancel' hdm]
      exact Nat.totient_mul hcop
    have hphid_ne : (Nat.totient d : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hd_pos).ne'
    rw [hmul, Nat.cast_mul]
    field_simp
  rw [Finset.sum_congr rfl hterm]
  have hbij : ∑ d ∈ m.divisors, (Nat.totient (m / d) : ℝ) = ∑ k ∈ m.divisors, (Nat.totient k : ℝ) := by
    refine Finset.sum_nbij (fun d => m / d) ?_ ?_ ?_ ?_
    · intro d hd
      exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd), hm_pos.ne'⟩
    · intro d₁ hd₁ d₂ hd₂ heq
      dsimp only at heq
      have h1 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₁)
      have h2 := Nat.mul_div_cancel' (Nat.dvd_of_mem_divisors hd₂)
      have hq_pos : 0 < m / d₁ := Nat.div_pos (Nat.le_of_dvd hm_pos (Nat.dvd_of_mem_divisors hd₁))
        (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hd₁) hm_pos)
      rw [heq] at h1
      exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
    · intro k hk
      have hkm := Nat.dvd_of_mem_divisors hk
      exact ⟨m / k, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hkm, hm_pos.ne'⟩,
        Nat.div_div_self hkm hm_pos.ne'⟩
    · intro _ _; rfl
  rw [hbij, ← Nat.cast_sum, Nat.sum_totient m]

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
  have hprod_le : (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) ≤ G := by
    rw [← sum_inv_totient_divisors_sqf hm_sq, Finset.sum_mul]
    have hpair : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
        ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ) := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun k hk => ?_
      have hcop_ak : Nat.Coprime a k :=
        (Finset.mem_filter.mp hk).2.2.symm.coprime_dvd_left (Nat.dvd_of_mem_divisors ha)
      rw [Nat.totient_mul hcop_ak, Nat.cast_mul, one_div_mul_one_div]
    rw [hpair]
    have himg_sub : (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2) ⊆ S := by
      intro r hr
      obtain ⟨⟨a, k⟩, hak, rfl⟩ := Finset.mem_image.mp hr
      obtain ⟨ha, hk⟩ := Finset.mem_product.mp hak
      obtain ⟨hkS, hkle, hkcopm⟩ := Finset.mem_filter.mp hk
      have hadvd := Nat.dvd_of_mem_divisors ha
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos hadvd hm_pos
      have ha_le : a ≤ m := Nat.le_of_dvd hm_pos hadvd
      have hak_pos : 0 < a * k := Nat.mul_pos ha_pos (hS_pos k hkS)
      have hak_le : a * k ≤ z := (Nat.mul_le_mul ha_le hkle).trans (Nat.mul_div_le z m)
      have hcop_ak : Nat.Coprime a k := hkcopm.symm.coprime_dvd_left hadvd
      have hak_sq : Squarefree (a * k) :=
        (Nat.squarefree_mul hcop_ak).mpr ⟨hm_sq.squarefree_of_dvd hadvd, hS_sq k hkS⟩
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hak_pos, hak_le⟩, hak_sq⟩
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
    calc ∑ p ∈ m.divisors ×ˢ Sm, (1 : ℝ) / (Nat.totient (p.1 * p.2) : ℝ)
        = ∑ r ∈ (m.divisors ×ˢ Sm).image (fun p => p.1 * p.2), (1 : ℝ) / (Nat.totient r : ℝ) :=
          (Finset.sum_image (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
            (fun x hx y hy hxy => hinj hx hy hxy)).symm
      _ ≤ ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)
  have hmu_abs : |((μ m : ℤ) : ℝ)| = 1 := by
    have : |μ m| = 1 := abs_moebius_eq_one_of_sqf hm_sq
    exact_mod_cast this
  have hnonneg : 0 ≤ (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) :=
    mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => by positivity)
  have heq_abs : |((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
      ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)| =
      ((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G := by
    have hre : ((μ m : ℤ) : ℝ) * (m : ℝ) / ((Nat.totient m : ℝ) * G) *
        ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) =
        ((μ m : ℤ) : ℝ) * (((m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ)) / G) := by
      ring
    rw [hre, abs_mul, hmu_abs, one_mul, abs_of_nonneg (div_nonneg hnonneg hG_pos.le)]
  rw [heq_abs, div_le_one hG_pos]
  exact hprod_le

private lemma harmonic_le_one_add_log {z : ℕ} (hz : 1 ≤ z) :
    ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (z : ℝ) := by
  induction z with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 0
    · subst hk; simp
    · have hk1 : 1 ≤ k := by omega
      have hprev := ih hk1
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
      have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤
          Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk1
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
        have h1 := Real.log_le_sub_one_of_pos (div_pos hk_pos hk1_pos)
        rw [Real.log_div hk_pos.ne' hk1_pos.ne'] at h1
        have h2 : (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 = -((1 : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        linarith
      linarith

private lemma sum_inv_lcm_le_harmonic_cube (z : ℕ) :
    ∑ k₁ ∈ Finset.Icc 1 z, ∑ k₂ ∈ Finset.Icc 1 z, (1 : ℝ) / (Nat.lcm k₁ k₂ : ℝ) ≤
      (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 := by
  let I := Finset.Icc 1 z
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p =>
    (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have himg_sub : (I ×ˢ I).image f ⊆ I ×ˢ (I ×ˢ I) := by
    intro t ht
    obtain ⟨⟨k₁, k₂⟩, hk, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hk
    obtain ⟨hk₁_pos, hk₁_le⟩ := Finset.mem_Icc.mp hk₁
    obtain ⟨hk₂_pos, hk₂_le⟩ := Finset.mem_Icc.mp hk₂
    have hg_pos : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left k₂ hk₁_pos
    have hg_le : Nat.gcd k₁ k₂ ≤ z := (Nat.gcd_le_left k₂ hk₁_pos).trans hk₁_le
    have ha₁_pos : 0 < k₁ / Nat.gcd k₁ k₂ :=
      Nat.div_pos (Nat.gcd_le_left k₂ hk₁_pos) hg_pos
    have ha₂_pos : 0 < k₂ / Nat.gcd k₁ k₂ :=
      Nat.div_pos (Nat.gcd_le_right k₁ hk₂_pos) hg_pos
    have ha₁_le : k₁ / Nat.gcd k₁ k₂ ≤ z := (Nat.div_le_self _ _).trans hk₁_le
    have ha₂_le : k₂ / Nat.gcd k₁ k₂ ≤ z := (Nat.div_le_self _ _).trans hk₂_le
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨ha₁_pos, ha₁_le⟩,
        Finset.mem_Icc.mpr ⟨ha₂_pos, ha₂_le⟩⟩⟩
  have hinj : Set.InjOn f (↑(I ×ˢ I) : Set (ℕ × ℕ)) := by
    rintro ⟨a₁, b₁⟩ _ ⟨a₂, b₂⟩ _ heq
    have h1 : Nat.gcd a₁ b₁ = Nat.gcd a₂ b₂ := congr_arg Prod.fst heq
    have h2 : a₁ / Nat.gcd a₁ b₁ = a₂ / Nat.gcd a₂ b₂ := congr_arg (fun t => t.2.1) heq
    have h3 : b₁ / Nat.gcd a₁ b₁ = b₂ / Nat.gcd a₂ b₂ := congr_arg (fun t => t.2.2) heq
    have ha : a₁ = a₂ := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_left a₁ b₁), h2, h1,
        Nat.mul_div_cancel' (Nat.gcd_dvd_left a₂ b₂)]
    have hb : b₁ = b₂ := by
      rw [← Nat.mul_div_cancel' (Nat.gcd_dvd_right a₁ b₁), h3, h1,
        Nat.mul_div_cancel' (Nat.gcd_dvd_right a₂ b₂)]
    exact Prod.ext ha hb
  have hlcm_eq : ∀ p ∈ I ×ˢ I,
      Nat.lcm p.1 p.2 = (f p).1 * (f p).2.1 * (f p).2.2 := by
    rintro ⟨k₁, k₂⟩ hk
    obtain ⟨hk₁, hk₂⟩ := Finset.mem_product.mp hk
    have hk₁_pos : 0 < k₁ := (Finset.mem_Icc.mp hk₁).1
    have hg_pos : 0 < Nat.gcd k₁ k₂ := Nat.gcd_pos_of_pos_left k₂ hk₁_pos
    have hmul := Nat.gcd_mul_lcm k₁ k₂
    have hk1 : Nat.gcd k₁ k₂ * (k₁ / Nat.gcd k₁ k₂) = k₁ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_left k₁ k₂)
    have hk2 : Nat.gcd k₁ k₂ * (k₂ / Nat.gcd k₁ k₂) = k₂ :=
      Nat.mul_div_cancel' (Nat.gcd_dvd_right k₁ k₂)
    have hprod : Nat.gcd k₁ k₂ * Nat.lcm k₁ k₂ =
        Nat.gcd k₁ k₂ * (Nat.gcd k₁ k₂ * (k₁ / Nat.gcd k₁ k₂) * (k₂ / Nat.gcd k₁ k₂)) := by
      calc Nat.gcd k₁ k₂ * Nat.lcm k₁ k₂ = k₁ * k₂ := hmul
        _ = (Nat.gcd k₁ k₂ * (k₁ / Nat.gcd k₁ k₂)) * (Nat.gcd k₁ k₂ * (k₂ / Nat.gcd k₁ k₂)) := by
            rw [hk1, hk2]
        _ = Nat.gcd k₁ k₂ * (Nat.gcd k₁ k₂ * (k₁ / Nat.gcd k₁ k₂) * (k₂ / Nat.gcd k₁ k₂)) := by
            ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hprod
  have hsum_eq : ∑ k₁ ∈ I, ∑ k₂ ∈ I, (1 : ℝ) / (Nat.lcm k₁ k₂ : ℝ) =
      ∑ t ∈ (I ×ˢ I).image f, (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) := by
    rw [← Finset.sum_product']
    rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy)]
    refine Finset.sum_congr rfl fun p hp => ?_
    rw [hlcm_eq p hp]
  have hcube : ∑ t ∈ I ×ˢ (I ×ˢ I), (1 : ℝ) / ((t.1 * t.2.1 * t.2.2 : ℕ) : ℝ) =
      (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) ^ 3 := by
    rw [Finset.sum_product]
    simp_rw [Finset.sum_product]
    have h1 : ∀ a ∈ I, ∀ b ∈ I, ∀ c ∈ I,
        (1 : ℝ) / ((a * b * c : ℕ) : ℝ) = ((1 : ℝ) / (a : ℝ)) * (((1 : ℝ) / (b : ℝ)) * ((1 : ℝ) / (c : ℝ))) := by
      intro a _ b _ c _
      push_cast; ring
    have hrew : ∑ a ∈ I, ∑ b ∈ I, ∑ c ∈ I, (1 : ℝ) / ((a * b * c : ℕ) : ℝ) =
        ∑ a ∈ I, ((1 : ℝ) / (a : ℝ)) *
          (∑ b ∈ I, ((1 : ℝ) / (b : ℝ)) * ∑ c ∈ I, (1 : ℝ) / (c : ℝ)) := by
      refine Finset.sum_congr rfl fun a ha => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun b hb => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun c hc => h1 a ha b hb c hc
    rw [hrew, ← Finset.sum_mul, ← Finset.sum_mul]
    ring
  rw [hsum_eq, ← hcube]
  exact Finset.sum_le_sum_of_subset_of_nonneg himg_sub (fun _ _ _ => by positivity)

private lemma lcm_mul_left_of_prime_not_dvd {p k d : ℕ} (hp : p.Prime) (hk : 0 < k) (_hd : 0 < d)
    (hnd : ¬ p ∣ d) : Nat.lcm (p * k) d = p * Nat.lcm k d := by
  have hcop : Nat.Coprime p d := hp.coprime_iff_not_dvd.mpr hnd
  have hgcd : Nat.gcd (p * k) d = Nat.gcd k d := hcop.gcd_mul_left_cancel k
  have hg_pos : 0 < Nat.gcd k d := Nat.gcd_pos_of_pos_left d hk
  have h1 : Nat.gcd k d * Nat.lcm (p * k) d = Nat.gcd k d * (p * Nat.lcm k d) := by
    calc Nat.gcd k d * Nat.lcm (p * k) d
        = Nat.gcd (p * k) d * Nat.lcm (p * k) d := by rw [hgcd]
      _ = (p * k) * d := Nat.gcd_mul_lcm (p * k) d
      _ = p * (k * d) := by ring
      _ = p * (Nat.gcd k d * Nat.lcm k d) := by rw [Nat.gcd_mul_lcm k d]
      _ = Nat.gcd k d * (p * Nat.lcm k d) := by ring
  exact Nat.eq_of_mul_eq_mul_left hg_pos h1

private lemma sum_inv_lcm_dvd_prime_le (z : ℕ) {p : ℕ} (hp : p.Prime) :
    ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
      (if p ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤
    (3 / (p : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 := by
  let I := Finset.Icc 1 z
  let H3 := ∑ k₁ ∈ I, ∑ k₂ ∈ I, (1 : ℝ) / (Nat.lcm k₁ k₂ : ℝ)
  have h1 : ∑ d₁ ∈ I, ∑ d₂ ∈ I, (if p ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤
      (∑ d₁ ∈ I, ∑ d₂ ∈ I, if p ∣ d₁ ∧ ¬ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) +
      (∑ d₁ ∈ I, ∑ d₂ ∈ I, if ¬ p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) +
      (∑ d₁ ∈ I, ∑ d₂ ∈ I, if p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d₁ _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun d₂ _ => ?_
    by_cases h1 : p ∣ d₁ <;> by_cases h2 : p ∣ d₂
    · have hl : p ∣ Nat.lcm d₁ d₂ := h1.trans (Nat.dvd_lcm_left d₁ d₂)
      simp [h1, h2, hl]
    · have hl : p ∣ Nat.lcm d₁ d₂ := h1.trans (Nat.dvd_lcm_left d₁ d₂)
      simp [h1, h2, hl]
    · have hl : p ∣ Nat.lcm d₁ d₂ := h2.trans (Nat.dvd_lcm_right d₁ d₂)
      simp [h1, h2, hl]
    · have hnl : ¬ p ∣ Nat.lcm d₁ d₂ := by
        intro hl
        rcases hp.dvd_mul.mp (hl.trans (Nat.lcm_dvd_mul d₁ d₂)) with h | h
        · exact h1 h
        · exact h2 h
      simp [h1, h2, hnl]
  -- Case 1: p ∣ d₁ ∧ ¬ p ∣ d₂
  have hcase1 : ∑ d₁ ∈ I, ∑ d₂ ∈ I,
      (if p ∣ d₁ ∧ ¬ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤ (1 / (p : ℝ)) * H3 := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    let C1 := (I ×ˢ I).filter (fun q => p ∣ q.1 ∧ ¬ p ∣ q.2)
    have hsub : C1.image (fun q => (q.1 / p, q.2)) ⊆ I ×ˢ I := by
      intro t ht
      obtain ⟨⟨d₁, d₂⟩, hq, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hprod, h1, _⟩ := Finset.mem_filter.mp hq
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hprod
      have hd₁_pos := (Finset.mem_Icc.mp hd₁).1
      have hd₁_le := (Finset.mem_Icc.mp hd₁).2
      exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr
        ⟨Nat.div_pos (Nat.le_of_dvd hd₁_pos h1) hp.pos, (Nat.div_le_self _ _).trans hd₁_le⟩, hd₂⟩
    have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1 / p, q.2)) (↑C1 : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      have hf1 : p ∣ a₁ := (Finset.mem_filter.mp h1).2.1
      have hf2 : p ∣ a₂ := (Finset.mem_filter.mp h2).2.1
      have hfst : a₁ / p = a₂ / p := congr_arg Prod.fst heq
      have hsnd : b₁ = b₂ := congr_arg Prod.snd heq
      have ha : a₁ = a₂ := by
        rw [← Nat.mul_div_cancel' hf1, hfst, Nat.mul_div_cancel' hf2]
      exact Prod.ext ha hsnd
    have hterm : ∑ q ∈ C1, (1 : ℝ) / (Nat.lcm q.1 q.2 : ℝ) =
        (1 / (p : ℝ)) * ∑ t ∈ C1.image (fun q => (q.1 / p, q.2)), (1 : ℝ) / (Nat.lcm t.1 t.2 : ℝ) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨hprod, h1, h2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hprod
      have hd₁_pos := (Finset.mem_Icc.mp hd₁).1
      have hd₂_pos := (Finset.mem_Icc.mp hd₂).1
      have hk_pos : 0 < q.1 / p := Nat.div_pos (Nat.le_of_dvd hd₁_pos h1) hp.pos
      have hlcm : Nat.lcm q.1 q.2 = p * Nat.lcm (q.1 / p) q.2 := by
        conv_lhs => rw [← Nat.mul_div_cancel' h1]
        exact lcm_mul_left_of_prime_not_dvd hp hk_pos hd₂_pos h2
      rw [hlcm, Nat.cast_mul]
      ring
    rw [hterm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show H3 = ∑ t ∈ I ×ˢ I, (1 : ℝ) / (Nat.lcm t.1 t.2 : ℝ) from (Finset.sum_product' _ _ _).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  -- Case 2: ¬ p ∣ d₁ ∧ p ∣ d₂
  have hcase2 : ∑ d₁ ∈ I, ∑ d₂ ∈ I,
      (if ¬ p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤ (1 / (p : ℝ)) * H3 := by
    have hsym : ∑ d₁ ∈ I, ∑ d₂ ∈ I,
        (if ¬ p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) =
        ∑ d₁ ∈ I, ∑ d₂ ∈ I,
        (if p ∣ d₁ ∧ ¬ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Nat.lcm_comm]
      by_cases hp1 : p ∣ d₁ <;> by_cases hp2 : p ∣ d₂ <;> simp [hp1, hp2]
    rw [hsym]
    exact hcase1
  -- Case 3: p ∣ d₁ ∧ p ∣ d₂
  have hcase3 : ∑ d₁ ∈ I, ∑ d₂ ∈ I,
      (if p ∣ d₁ ∧ p ∣ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤ (1 / (p : ℝ)) * H3 := by
    rw [← Finset.sum_product', ← Finset.sum_filter]
    let C3 := (I ×ˢ I).filter (fun q => p ∣ q.1 ∧ p ∣ q.2)
    have hsub : C3.image (fun q => (q.1 / p, q.2 / p)) ⊆ I ×ˢ I := by
      intro t ht
      obtain ⟨⟨d₁, d₂⟩, hq, rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨hprod, h1, h2⟩ := Finset.mem_filter.mp hq
      obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hprod
      exact Finset.mem_product.mpr
        ⟨Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hd₁).1 h1) hp.pos,
          (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hd₁).2⟩,
         Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd (Finset.mem_Icc.mp hd₂).1 h2) hp.pos,
          (Nat.div_le_self _ _).trans (Finset.mem_Icc.mp hd₂).2⟩⟩
    have hinj : Set.InjOn (fun q : ℕ × ℕ => (q.1 / p, q.2 / p)) (↑C3 : Set (ℕ × ℕ)) := by
      rintro ⟨a₁, b₁⟩ h1 ⟨a₂, b₂⟩ h2 heq
      have ha₁ : p ∣ a₁ := (Finset.mem_filter.mp h1).2.1
      have hb₁ : p ∣ b₁ := (Finset.mem_filter.mp h1).2.2
      have ha₂ : p ∣ a₂ := (Finset.mem_filter.mp h2).2.1
      have hb₂ : p ∣ b₂ := (Finset.mem_filter.mp h2).2.2
      have hfst : a₁ / p = a₂ / p := congr_arg Prod.fst heq
      have hsnd : b₁ / p = b₂ / p := congr_arg Prod.snd heq
      exact Prod.ext
        (by rw [← Nat.mul_div_cancel' ha₁, hfst, Nat.mul_div_cancel' ha₂])
        (by rw [← Nat.mul_div_cancel' hb₁, hsnd, Nat.mul_div_cancel' hb₂])
    have hterm : ∑ q ∈ C3, (1 : ℝ) / (Nat.lcm q.1 q.2 : ℝ) =
        (1 / (p : ℝ)) * ∑ t ∈ C3.image (fun q => (q.1 / p, q.2 / p)), (1 : ℝ) / (Nat.lcm t.1 t.2 : ℝ) := by
      rw [Finset.sum_image (fun x hx y hy hxy => hinj hx hy hxy), Finset.mul_sum]
      refine Finset.sum_congr rfl fun q hq => ?_
      obtain ⟨_, h1, h2⟩ := Finset.mem_filter.mp hq
      have hlcm : Nat.lcm q.1 q.2 = p * Nat.lcm (q.1 / p) (q.2 / p) := by
        conv_lhs => rw [← Nat.mul_div_cancel' h1, ← Nat.mul_div_cancel' h2]
        exact Nat.lcm_mul_left p (q.1 / p) (q.2 / p)
      rw [hlcm, Nat.cast_mul]
      ring
    rw [hterm]
    refine mul_le_mul_of_nonneg_left ?_ (by positivity)
    rw [show H3 = ∑ t ∈ I ×ˢ I, (1 : ℝ) / (Nat.lcm t.1 t.2 : ℝ) from (Finset.sum_product' _ _ _).symm]
    exact Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
  have hH3_le : H3 ≤ (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) ^ 3 := sum_inv_lcm_le_harmonic_cube z
  have hsum3 : (1 / (p : ℝ)) * H3 + (1 / (p : ℝ)) * H3 + (1 / (p : ℝ)) * H3 = (3 / (p : ℝ)) * H3 := by ring
  have hmul : (3 / (p : ℝ)) * H3 ≤ (3 / (p : ℝ)) * (∑ n ∈ I, (1 : ℝ) / (n : ℝ)) ^ 3 :=
    mul_le_mul_of_nonneg_left hH3_le (by positivity)
  linarith

private lemma log_le_two_sqrt {t : ℝ} (ht : 0 < t) : Real.log t ≤ 2 * Real.sqrt t := by
  have hs_pos : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have h1 : Real.log (Real.sqrt t) ≤ Real.sqrt t - 1 := Real.log_le_sub_one_of_pos hs_pos
  have h2 : Real.log t = 2 * Real.log (Real.sqrt t) := by
    have hsq : Real.sqrt t ^ 2 = t := Real.sq_sqrt ht.le
    conv_lhs => rw [← hsq]
    rw [Real.log_pow]
    ring
  linarith

end OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1

open Finset Real ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  refine ⟨10 ^ 10, fun u hu => ?_⟩
  set x : ℕ := u ^ 13
  set z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
  set S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
  set G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  set lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
    ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  have hu2 : 2 ≤ u := by omega
  have hx_ge : 2 ≤ x := by
    dsimp only [x]
    calc 2 ≤ 2 ^ 13 := by norm_num
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hz1 : 1 ≤ z := by
    have h1 : ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
      simpa using Real.one_le_rpow hx_ge1 (by norm_num)
    exact Nat.le_floor h1
  have hz_le_x : z ≤ x := by
    have h1 : (z : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) ^ (499 / 1000 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    rw [Real.rpow_one] at h2
    exact_mod_cast h1.trans h2
  have hlam_abs : ∀ m ∈ S, |lam m| ≤ 1 :=
    OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.selberg_lam_abs_le_one hz1
  change ∀ a ∈ A, ∀ q ∈ Q,
    |∑ d₁ ∈ S, ∑ d₂ ∈ S,
      if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
        lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
      else 0| ≤ (2 / 1000 : ℝ) / Real.log (x : ℝ)
  intro a ha q hq
  obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
  obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
  obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
  obtain ⟨_, hr₁_p, hr₁_lo, _⟩ := Finset.mem_filter.mp hr₁
  obtain ⟨_, hr₂_p, hr₂_lo, _⟩ := Finset.mem_filter.mp hr₂
  dsimp only at hr₁_p hr₁_lo hr₂_p hr₂_lo
  obtain ⟨hq_Ioc, hq_p, _⟩ := Finset.mem_filter.mp hq
  -- Lower bound r₁, r₂, q ≥ u ^ 3
  have hr_ge : ∀ r : ℕ, x ^ 249 < r ^ 1000 → u ^ 3 ≤ r := by
    intro r hr
    by_contra! hlt
    have h1 : r ^ 1000 ≤ (u ^ 3) ^ 1000 := Nat.pow_le_pow_left hlt.le 1000
    have h2 : (u ^ 3) ^ 1000 ≤ x ^ 249 := by
      dsimp only [x]
      rw [← pow_mul, ← pow_mul]
      exact Nat.pow_le_pow_right (by omega) (by norm_num)
    omega
  have hr₁_ge : u ^ 3 ≤ r₁ := hr_ge r₁ hr₁_lo
  have hr₂_ge : u ^ 3 ≤ r₂ := hr_ge r₂ hr₂_lo
  have hq_ge : u ^ 3 ≤ q := by
    have h1 : u ^ 4 < q := (Finset.mem_Ioc.mp hq_Ioc).1
    have h2 : u ^ 3 ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
    omega
  -- Triangle inequality + union bound over {r₁, r₂, q}
  have hS_sub : S ⊆ Finset.Icc 1 z := Finset.filter_subset _ _
  have habs_le :
      |∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then
          lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
        else 0| ≤
      (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        if r₁ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) +
      (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        if r₂ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) +
      (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
        if q ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
    have htri : |∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then
            lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          else 0| ≤
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then
            (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
          else 0 := by
      calc |∑ d₁ ∈ S, ∑ d₂ ∈ S, _|
          ≤ ∑ d₁ ∈ S, |∑ d₂ ∈ S, _| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, |if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then
              lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0| :=
            Finset.sum_le_sum fun _ _ => Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then
                (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)
              else 0 := by
            refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
            split_ifs
            · simp
            · have hnn : (0 : ℝ) ≤ (Nat.lcm d₁ d₂ : ℝ) := Nat.cast_nonneg _
              rw [abs_div, abs_mul, abs_of_nonneg hnn]
              have h12 : |lam d₁| * |lam d₂| ≤ 1 :=
                mul_le_one₀ (hlam_abs d₁ hd₁) (abs_nonneg _) (hlam_abs d₂ hd₂)
              exact div_le_div_of_nonneg_right h12 (Nat.cast_nonneg _)
    have hsub_sum :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          (if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          (if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
      refine (Finset.sum_le_sum fun d₁ _ => Finset.sum_le_sum_of_subset_of_nonneg hS_sub
        (fun _ _ _ => by split_ifs <;> positivity)).trans ?_
      exact Finset.sum_le_sum_of_subset_of_nonneg hS_sub
        (fun _ _ _ => Finset.sum_nonneg fun _ _ => by split_ifs <;> positivity)
    have hunion :
        ∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          (if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q) then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          if r₁ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) +
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          if r₂ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) +
        (∑ d₁ ∈ Finset.Icc 1 z, ∑ d₂ ∈ Finset.Icc 1 z,
          if q ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d₁ _ => ?_
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_le_sum fun d₂ _ => ?_
      by_cases hnc : ¬ Nat.Coprime (Nat.lcm d₁ d₂) (r₁ * r₂ * q)
      · have hor : r₁ ∣ Nat.lcm d₁ d₂ ∨ r₂ ∣ Nat.lcm d₁ d₂ ∨ q ∣ Nat.lcm d₁ d₂ := by
          by_contra! hnone
          obtain ⟨h1, h2, h3⟩ := hnone
          have hc1 : Nat.Coprime (Nat.lcm d₁ d₂) r₁ :=
            (hr₁_p.coprime_iff_not_dvd.mpr h1).symm
          have hc2 : Nat.Coprime (Nat.lcm d₁ d₂) r₂ :=
            (hr₂_p.coprime_iff_not_dvd.mpr h2).symm
          have hc3 : Nat.Coprime (Nat.lcm d₁ d₂) q :=
            (hq_p.coprime_iff_not_dvd.mpr h3).symm
          exact hnc ((hc1.mul_right hc2).mul_right hc3)
        rw [if_pos hnc]
        rcases hor with h1 | h2 | h3
        · rw [if_pos h1]
          have ha : 0 ≤ if r₂ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
            split_ifs <;> positivity
          have hb : 0 ≤ if q ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
            split_ifs <;> positivity
          linarith
        · rw [if_pos h2]
          have ha : 0 ≤ if r₁ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
            split_ifs <;> positivity
          have hb : 0 ≤ if q ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
            split_ifs <;> positivity
          linarith
        · rw [if_pos h3]
          have ha : 0 ≤ if r₁ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
            split_ifs <;> positivity
          have hb : 0 ≤ if r₂ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
            split_ifs <;> positivity
          linarith
      · rw [if_neg hnc]
        have ha : 0 ≤ if r₁ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
          split_ifs <;> positivity
        have hb : 0 ≤ if r₂ ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
          split_ifs <;> positivity
        have hc : 0 ≤ if q ∣ Nat.lcm d₁ d₂ then (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
          split_ifs <;> positivity
        linarith
    exact htri.trans (hsub_sum.trans hunion)
  -- Apply sum_inv_lcm_dvd_prime_le to r₁, r₂, q
  have hb1 := OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.sum_inv_lcm_dvd_prime_le z hr₁_p
  have hb2 := OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.sum_inv_lcm_dvd_prime_le z hr₂_p
  have hb3 := OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.sum_inv_lcm_dvd_prime_le z hq_p
  have hu3_pos : (0 : ℝ) < (u : ℝ) ^ 3 := by positivity
  have hinv1 : 3 / (r₁ : ℝ) ≤ 3 / (u : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) hu3_pos (by exact_mod_cast hr₁_ge)
  have hinv2 : 3 / (r₂ : ℝ) ≤ 3 / (u : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) hu3_pos (by exact_mod_cast hr₂_ge)
  have hinv3 : 3 / (q : ℝ) ≤ 3 / (u : ℝ) ^ 3 :=
    div_le_div_of_nonneg_left (by norm_num) hu3_pos (by exact_mod_cast hq_ge)
  have hharm : ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) ≤ 1 + Real.log (x : ℝ) := by
    have h1 := OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.harmonic_le_one_add_log hz1
    have h2 : Real.log (z : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by exact_mod_cast hz1) (by exact_mod_cast hz_le_x)
    linarith
  have hharm_nn : 0 ≤ ∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hcube_le : (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 ≤ (1 + Real.log (x : ℝ)) ^ 3 :=
    pow_le_pow_left₀ hharm_nn hharm 3
  have h9_le : (3 / (r₁ : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 +
      (3 / (r₂ : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 +
      (3 / (q : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 ≤
      (9 / (u : ℝ) ^ 3) * (1 + Real.log (x : ℝ)) ^ 3 := by
    have h39 : (3 : ℝ) / (u : ℝ) ^ 3 + 3 / (u : ℝ) ^ 3 + 3 / (u : ℝ) ^ 3 = 9 / (u : ℝ) ^ 3 := by ring
    have hsum_coeff : 3 / (r₁ : ℝ) + 3 / (r₂ : ℝ) + 3 / (q : ℝ) ≤ 9 / (u : ℝ) ^ 3 := by linarith
    have hfact : (3 / (r₁ : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 +
        (3 / (r₂ : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 +
        (3 / (q : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 =
        (3 / (r₁ : ℝ) + 3 / (r₂ : ℝ) + 3 / (q : ℝ)) * (∑ n ∈ Finset.Icc 1 z, (1 : ℝ) / (n : ℝ)) ^ 3 := by
      ring
    rw [hfact]
    exact mul_le_mul hsum_coeff hcube_le (pow_nonneg hharm_nn 3) (by positivity)
  -- Final elementary numerical bound using log u ≤ 2 * sqrt u
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hfinal : (9 / (u : ℝ) ^ 3) * (1 + Real.log (x : ℝ)) ^ 3 ≤ (2 / 1000 : ℝ) / Real.log (x : ℝ) := by
    have hu_pos : (0 : ℝ) < (u : ℝ) := by exact_mod_cast (show 0 < u by omega)
    have hlogu : Real.log (u : ℝ) ≤ 2 * Real.sqrt (u : ℝ) :=
      OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1.log_le_two_sqrt hu_pos
    have hlogx_eq : Real.log (x : ℝ) = 13 * Real.log (u : ℝ) := by
      dsimp only [x]; push_cast; rw [Real.log_pow]; ring
    have hsqrt_ge1 : (1 : ℝ) ≤ Real.sqrt (u : ℝ) := by
      rw [Real.le_sqrt (by norm_num) hu_pos.le]
      have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast (show 1 ≤ u by omega)
      linarith
    have hlogx_le : Real.log (x : ℝ) ≤ 26 * Real.sqrt (u : ℝ) := by linarith
    have h1logx_le : 1 + Real.log (x : ℝ) ≤ 27 * Real.sqrt (u : ℝ) := by linarith
    have hpow3 : (1 + Real.log (x : ℝ)) ^ 3 ≤ (27 * Real.sqrt (u : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (by linarith) h1logx_le 3
    have hprod : Real.log (x : ℝ) * (1 + Real.log (x : ℝ)) ^ 3 ≤
        (26 * Real.sqrt (u : ℝ)) * (27 * Real.sqrt (u : ℝ)) ^ 3 :=
      mul_le_mul hlogx_le hpow3 (by positivity) (by positivity)
    have hsq : Real.sqrt (u : ℝ) ^ 2 = (u : ℝ) := Real.sq_sqrt hu_pos.le
    have hsqrt4 : (26 * Real.sqrt (u : ℝ)) * (27 * Real.sqrt (u : ℝ)) ^ 3 =
        511758 * (u : ℝ) ^ 2 := by
      have h4 : Real.sqrt (u : ℝ) ^ 4 = (u : ℝ) ^ 2 := by
        calc Real.sqrt (u : ℝ) ^ 4 = (Real.sqrt (u : ℝ) ^ 2) ^ 2 := by ring
          _ = (u : ℝ) ^ 2 := by rw [hsq]
      calc (26 * Real.sqrt (u : ℝ)) * (27 * Real.sqrt (u : ℝ)) ^ 3
          = 511758 * Real.sqrt (u : ℝ) ^ 4 := by ring
        _ = 511758 * (u : ℝ) ^ 2 := by rw [h4]
    have hu_r : (10000000000 : ℝ) ≤ (u : ℝ) := by
      have h1 : ((10 ^ 10 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      push_cast at h1
      linarith
    have hcore : 9000 * (Real.log (x : ℝ) * (1 + Real.log (x : ℝ)) ^ 3) ≤ 2 * (u : ℝ) ^ 3 := by
      have hle : Real.log (x : ℝ) * (1 + Real.log (x : ℝ)) ^ 3 ≤ 511758 * (u : ℝ) ^ 2 := by
        linarith [hprod, hsqrt4]
      have hu2_nn : (0 : ℝ) ≤ (u : ℝ) ^ 2 := sq_nonneg _
      nlinarith
    rw [div_mul_eq_mul_div, div_le_div_iff₀ hu3_pos hlogx_pos]
    linarith
  linarith [habs_le, hb1, hb2, hb3, h9_le, hfinal]
