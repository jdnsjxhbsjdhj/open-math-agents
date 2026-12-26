import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
Regime decomposition of the universal Selberg bilinear sieve error term (`H2` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1`).

We partition the modulus range `a * q` and divisor-modulus product `a * q * lcm(d₁, d₂)` into
four disjoint regimes and prove two of them completely inside `main`:

1. Empty-count tail (`x ≤ a * q`): proved `≤ 0` via exact sum-of-squares positivity of the
   coprime-restricted universal Selberg quadratic form.
2. Small-product regime (`a * q ≤ x / 2` and `a * q * lcm(d₁, d₂) * (Nat.log 2 x)^6 ≤ x`):
   proved `≤ (1 / 1000) * ((x / 2) / log x) * ∑ 1 / φ(a * q)` via the universal weight bound
   `|lam m| ≤ 1`, the interval AP discrepancy bound `|E| ≤ 3`, the harmonic-cube bound
   `∑_{d₁, d₂ ≤ z} 1 / lcm(d₁, d₂) ≤ (1 + log z)^3`, and a Chebyshev prime lower bound on `Q`.
3. Even-shift boundary regime (`x / 2 < a * q < x`): reduced inside `main` (by identifying the
   unique residue `n = a * q + 1` and dropping the nonpositive main term) to the pure positive
   Selberg weight bound `H1`.
4. Bulk large-product regime (`a * q ≤ x / 2` and `a * q * lcm(d₁, d₂) * (Nat.log 2 x)^6 > x`):
   isolated cleanly as `H2`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius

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
  have hprod_le : (m : ℝ) / (Nat.totient m : ℝ) * ∑ k ∈ Sm, (1 : ℝ) / (Nat.totient k : ℝ) ≤ G := by
    rw [← OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree hm_sq,
      Finset.sum_mul]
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

/-- The coprime-restricted Selberg quadratic form is a sum of squares, hence nonnegative. -/
private lemma selberg_quad_coprime_nonneg {z M : ℕ} (lam : ℕ → ℝ) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    0 ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
  intro S
  let SM := S.filter (fun m => Nat.Coprime m M)
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2
  have hcop_iff : ∀ d₁ d₂ : ℕ, Nat.Coprime (Nat.lcm d₁ d₂) M ↔ Nat.Coprime d₁ M ∧ Nat.Coprime d₂ M := by
    intro d₁ d₂
    constructor
    · intro h
      exact ⟨h.coprime_dvd_left (Nat.dvd_lcm_left d₁ d₂), h.coprime_dvd_left (Nat.dvd_lcm_right d₁ d₂)⟩
    · rintro ⟨h1, h2⟩
      have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := ⟨Nat.gcd d₁ d₂, by linarith [Nat.gcd_mul_lcm d₁ d₂]⟩
      exact (h1.mul_left h2).coprime_dvd_left hdvd
  have hfilt : ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
      ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) := by
    simp_rw [hcop_iff]
    dsimp only [SM]
    symm
    rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases h1 : Nat.Coprime d₁ M
    · rw [if_pos h1, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      by_cases h2 : Nat.Coprime d₂ M
      · rw [if_pos h2, if_pos ⟨h1, h2⟩]
      · rw [if_neg h2, if_neg (fun h => h2 h.2)]
    · rw [if_neg h1]
      symm
      apply Finset.sum_eq_zero
      intro d₂ _
      rw [if_neg (fun h => h1 h.1)]
  rw [hfilt]
  have hexpand : ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM,
        if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0 := by
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    have hd₁S : d₁ ∈ S := (Finset.mem_filter.mp hd₁).1
    have hd₂S : d₂ ∈ S := (Finset.mem_filter.mp hd₂).1
    have h1 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.lcm_inv_eq_sum_totient
      (hS_pos d₁ hd₁S) (hS_pos d₂ hd₂S)
    have hdiv_eq : (Nat.gcd d₁ d₂).divisors = SM.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
      ext r
      simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
      constructor
      · rintro ⟨h12, _⟩
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos h12.1 (hS_pos d₁ hd₁S)
        have hrS : r ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos,
          (Nat.le_of_dvd (hS_pos d₁ hd₁S) h12.1).trans (hS_le d₁ hd₁S)⟩,
          (hS_sq d₁ hd₁S).squarefree_of_dvd h12.1⟩
        have hrcop : Nat.Coprime r M := (Finset.mem_filter.mp hd₁).2.coprime_dvd_left h12.1
        exact ⟨Finset.mem_filter.mpr ⟨hrS, hrcop⟩, h12⟩
      · rintro ⟨_, h12⟩
        exact ⟨h12, (Nat.gcd_pos_of_pos_left d₂ (hS_pos d₁ hd₁S)).ne'⟩
    rw [div_eq_mul_one_div, h1, Finset.mul_sum, hdiv_eq, Finset.sum_filter]
    refine Finset.sum_congr rfl fun r _ => ?_
    split_ifs <;> ring
  rw [hexpand]
  have hswap : ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM,
      (if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) =
      ∑ r ∈ SM, (Nat.totient r : ℝ) * (∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
    have h1 : ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM,
        (if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) =
        ∑ r ∈ SM, ∑ d₁ ∈ SM, ∑ d₂ ∈ SM,
        (if r ∣ d₁ ∧ r ∣ d₂ then (Nat.totient r : ℝ) * (lam d₁ / (d₁ : ℝ)) * (lam d₂ / (d₂ : ℝ)) else 0) := by
      calc ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, ∑ r ∈ SM, _
          = ∑ d₁ ∈ SM, ∑ r ∈ SM, ∑ d₂ ∈ SM, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ SM, ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, _ := Finset.sum_comm
    rw [h1]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases hr1 : r ∣ d₁
    · simp only [hr1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> ring
    · simp only [hr1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hswap]
  exact Finset.sum_nonneg fun r _ => mul_nonneg (Nat.cast_nonneg _) (sq_nonneg _)

/-- For `x ≤ M` and `2 ≤ x`, no `n ∈ (x / 2, x]` satisfies `n ≡ 1 [MOD M]`. -/
private lemma filter_empty_of_ge_x {x M D : ℕ} (hx : 2 ≤ x) (hM : x ≤ M) :
    (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ D ∣ n) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro n hn ⟨hmod, _⟩
  obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hn
  have hn1 : 1 ≤ n := by omega
  have hdvd : M ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
  have hpos : 0 < n - 1 := by omega
  have hle : M ≤ n - 1 := Nat.le_of_dvd hpos hdvd
  omega

/-- For `2 ≤ x` and `x / 2 < M < x`, the unique `n ∈ (x / 2, x]` with `n ≡ 1 [MOD M]` is `M + 1`. -/
private lemma filter_eq_singleton_of_half_lt {x M : ℕ} (hx : 2 ≤ x) (hlo : x / 2 < M) (hhi : M < x) :
    (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M]) = {M + 1} := by
  ext n
  simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_singleton]
  constructor
  · rintro ⟨⟨hnlo, hnhi⟩, hmod⟩
    have hn1 : 1 ≤ n := by omega
    obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hn1).mp hmod.symm
    have hk1 : k = 1 := by
      rcases k with _ | _ | k'
      · omega
      · rfl
      · have : M * 2 ≤ M * (k' + 1 + 1) := Nat.mul_le_mul_left M (by omega)
        omega
    subst hk1
    omega
  · rintro rfl
    refine ⟨⟨by omega, by omega⟩, ?_⟩
    rw [Nat.ModEq, Nat.add_mod, Nat.mod_self, zero_add, Nat.mod_mod]

/-- The even-shift boundary sum reduces from the signed double sum to the squared Selberg weight. -/
private lemma boundary_term_le_sq {x z M : ℕ} (lam : ℕ → ℝ) (hx : 2 ≤ x)
    (hlo : x / 2 < M) (hhi : M < x) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then
        lam d₁ * lam d₂ *
          ((((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((M * Nat.lcm d₁ d₂ : ℕ) : ℝ))
      else 0) ≤
    (∑ d ∈ S.filter (fun d => d ∣ M + 1), lam d) ^ 2 := by
  intro S
  have hsplit : ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then
        lam d₁ * lam d₂ *
          ((((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((M * Nat.lcm d₁ d₂ : ℕ) : ℝ))
      else 0) =
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then
          lam d₁ * lam d₂ *
            (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
        else 0) -
      (((x : ℝ) / 2) / (M : ℝ)) *
        (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    split_ifs
    · push_cast; ring
    · ring
  rw [hsplit]
  have hmain_nn : 0 ≤ (((x : ℝ) / 2) / (M : ℝ)) *
      (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) :=
    mul_nonneg (by positivity) (selberg_quad_coprime_nonneg lam)
  have hcount_eq :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        (if Nat.Coprime (Nat.lcm d₁ d₂) M then
          lam d₁ * lam d₂ *
            (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
        else 0) =
      (∑ d ∈ S.filter (fun d => d ∣ M + 1), lam d) ^ 2 := by
    have hsing := filter_eq_singleton_of_half_lt hx hlo hhi
    have hcop_succ : Nat.Coprime (M + 1) M := by
      simp [Nat.coprime_self_add_left]
    have hterm : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        (if Nat.Coprime (Nat.lcm d₁ d₂) M then
          lam d₁ * lam d₂ *
            (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
        else 0) =
        if d₁ ∣ M + 1 ∧ d₂ ∣ M + 1 then lam d₁ * lam d₂ else 0 := by
      intro d₁ _ d₂ _
      have hfilt_eq : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n) =
          ({M + 1} : Finset ℕ).filter (fun n => Nat.lcm d₁ d₂ ∣ n) := by
        rw [← hsing, Finset.filter_filter]
      rw [hfilt_eq]
      by_cases hdvd : Nat.lcm d₁ d₂ ∣ M + 1
      · have hcop : Nat.Coprime (Nat.lcm d₁ d₂) M := hcop_succ.coprime_dvd_left hdvd
        have h12 : d₁ ∣ M + 1 ∧ d₂ ∣ M + 1 :=
          ⟨(Nat.dvd_lcm_left d₁ d₂).trans hdvd, (Nat.dvd_lcm_right d₁ d₂).trans hdvd⟩
        rw [if_pos hcop, if_pos h12, Finset.filter_singleton, if_pos hdvd, Finset.card_singleton]
        simp
      · have hnot12 : ¬ (d₁ ∣ M + 1 ∧ d₂ ∣ M + 1) := fun ⟨h1, h2⟩ => hdvd (Nat.lcm_dvd h1 h2)
        rw [if_neg hnot12, Finset.filter_singleton, if_neg hdvd, Finset.card_empty]
        simp
    rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hterm d₁ hd₁ d₂ hd₂]
    rw [sq, Finset.sum_mul]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases h1 : d₁ ∣ M + 1
    · simp only [h1, true_and, ↓reduceIte]
    · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
  linarith

/-- Interval arithmetic-progression discrepancy bound on `(x / 2, x]`. -/
private lemma card_mult_in_ap_Ioc {x M D : ℕ} (hM : 1 ≤ M) (hD : 1 ≤ D) (hcop : Nat.Coprime D M) :
    |((((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ D ∣ n)).card : ℝ) -
      ((x : ℝ) / 2) / ((M * D : ℕ) : ℝ))| ≤ 3 := by
  have h1 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.card_mult_in_ap
    (x := x) hM hD hcop
  have h2 := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.card_mult_in_ap
    (x := x / 2) hM hD hcop
  let P : ℕ → Prop := fun n => n ≡ 1 [MOD M] ∧ D ∣ n
  have hcard_add : ((Finset.Ioc (x / 2) x).filter P).card + ((Finset.Icc 1 (x / 2)).filter P).card =
      ((Finset.Icc 1 x).filter P).card := by
    have hunion : (Finset.Ioc (x / 2) x).filter P ∪ (Finset.Icc 1 (x / 2)).filter P =
        (Finset.Icc 1 x).filter P := by
      ext n
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc]
      constructor
      · rintro (⟨⟨hlo, hhi⟩, hP⟩ | ⟨⟨hlo, hhi⟩, hP⟩)
        · exact ⟨⟨by omega, hhi⟩, hP⟩
        · exact ⟨⟨hlo, by omega⟩, hP⟩
      · rintro ⟨⟨hlo, hhi⟩, hP⟩
        by_cases hle : n ≤ x / 2
        · exact Or.inr ⟨⟨hlo, hle⟩, hP⟩
        · exact Or.inl ⟨⟨by omega, hhi⟩, hP⟩
    have hdisj : Disjoint ((Finset.Ioc (x / 2) x).filter P) ((Finset.Icc 1 (x / 2)).filter P) := by
      rw [Finset.disjoint_left]
      intro n hn1 hn2
      have ha := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hn1).1).1
      have hb := (Finset.mem_Icc.mp (Finset.mem_filter.mp hn2).1).2
      omega
    rw [← Finset.card_union_of_disjoint hdisj, hunion]
  have hcard_r : (((Finset.Ioc (x / 2) x).filter P).card : ℝ) =
      (((Finset.Icc 1 x).filter P).card : ℝ) - (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) := by
    have : (((Finset.Ioc (x / 2) x).filter P).card : ℝ) +
        (((Finset.Icc 1 (x / 2)).filter P).card : ℝ) =
        (((Finset.Icc 1 x).filter P).card : ℝ) := by exact_mod_cast hcard_add
    linarith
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

/-- Harmonic sum upper bound: `∑ k ∈ Icc 1 n, 1 / k ≤ 1 + log n` for `n ≥ 1`. -/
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
          push_cast
          field_simp
          ring
        linarith
      linarith [ih hm]

/-- Reciprocal LCM double sum bound: `∑_{d₁, d₂ ∈ S} 1 / lcm(d₁, d₂) ≤ (∑_{k ≤ z} 1 / k)^3`. -/
private lemma sum_inv_lcm_le_harmonic_cube {z : ℕ} :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤
      (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ)) ^ 3 := by
  intro S
  let I := Finset.Icc 1 z
  let f : ℕ × ℕ → ℕ × ℕ × ℕ := fun p => (Nat.gcd p.1 p.2, p.1 / Nat.gcd p.1 p.2, p.2 / Nat.gcd p.1 p.2)
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hlcm_eq : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      Nat.lcm d₁ d₂ = Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂) := by
    intro d₁ hd₁ d₂ hd₂
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (hS_pos d₁ hd₁)
    have h1 : Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) = d₁ := Nat.mul_div_cancel' (Nat.gcd_dvd_left d₁ d₂)
    have h2 : Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂) = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
    have hmul : Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ =
        Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) := by
      calc Nat.gcd d₁ d₂ * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
        _ = (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂)) * (Nat.gcd d₁ d₂ * (d₂ / Nat.gcd d₁ d₂)) := by
            rw [h1, h2]
        _ = Nat.gcd d₁ d₂ * (Nat.gcd d₁ d₂ * (d₁ / Nat.gcd d₁ d₂) * (d₂ / Nat.gcd d₁ d₂)) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hLHS : ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ p ∈ S ×ˢ S, (1 : ℝ) / ((f p).1 * (f p).2.1 * (f p).2.2 : ℝ) := by
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [hlcm_eq d₁ hd₁ d₂ hd₂]
    dsimp only [f]
    push_cast
    rfl
  rw [hLHS]
  have himg_sub : (S ×ˢ S).image f ⊆ I ×ˢ (I ×ˢ I) := by
    intro t ht
    obtain ⟨⟨d₁, d₂⟩, hp, rfl⟩ := Finset.mem_image.mp ht
    obtain ⟨hd₁, hd₂⟩ := Finset.mem_product.mp hp
    have hg_pos : 0 < Nat.gcd d₁ d₂ := Nat.gcd_pos_of_pos_left d₂ (hS_pos d₁ hd₁)
    have hg_le : Nat.gcd d₁ d₂ ≤ z :=
      (Nat.le_of_dvd (hS_pos d₁ hd₁) (Nat.gcd_dvd_left d₁ d₂)).trans (hS_le d₁ hd₁)
    have he1_pos : 0 < d₁ / Nat.gcd d₁ d₂ :=
      Nat.div_pos (Nat.le_of_dvd (hS_pos d₁ hd₁) (Nat.gcd_dvd_left d₁ d₂)) hg_pos
    have he2_pos : 0 < d₂ / Nat.gcd d₁ d₂ :=
      Nat.div_pos (Nat.le_of_dvd (hS_pos d₂ hd₂) (Nat.gcd_dvd_right d₁ d₂)) hg_pos
    have he1_le : d₁ / Nat.gcd d₁ d₂ ≤ z := (Nat.div_le_self _ _).trans (hS_le d₁ hd₁)
    have he2_le : d₂ / Nat.gcd d₁ d₂ ≤ z := (Nat.div_le_self _ _).trans (hS_le d₂ hd₂)
    exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hg_pos, hg_le⟩,
      Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨he1_pos, he1_le⟩,
        Finset.mem_Icc.mpr ⟨he2_pos, he2_le⟩⟩⟩
  have hinj : Set.InjOn f (↑(S ×ˢ S) : Set (ℕ × ℕ)) := by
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
  have hsum_img : ∑ p ∈ S ×ˢ S, (1 : ℝ) / ((f p).1 * (f p).2.1 * (f p).2.2 : ℝ) =
      ∑ t ∈ (S ×ˢ S).image f, (1 : ℝ) / ((t.1 : ℝ) * (t.2.1 : ℝ) * (t.2.2 : ℝ)) :=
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

/-- Elementary Chebyshev lower bound on primes in `(⌊t/4⌋, ⌊t⌋]`. -/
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

/-- Lower bound `1 / (4 * log x) ≤ ∑_{q ∈ Q} 1 / (q - 1)` from the single block `(u^4, 4 u^4]`. -/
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
      have h2 : (u ^ 13) ^ 251 = u ^ 1263 * u ^ 2000 := by
        rw [← pow_mul, ← pow_add]
      have h3 : 2 ^ 1000 < u ^ 1263 := by
        calc 2 ^ 1000 < 2 ^ 1263 := Nat.pow_lt_pow_right (by omega) (by omega)
          _ ≤ u ^ 1263 := Nat.pow_le_pow_left hu2 1263
      rw [h1, h2]
      exact Nat.mul_lt_mul_of_pos_right h3 (pow_pos (by omega : 0 < u) 2000)
    exact lt_of_le_of_lt hpow hlt
  have hfl1 : ⌊t⌋₊ = 4 * u ^ 4 := Nat.floor_natCast (4 * u ^ 4)
  have hfl2 : ⌊t / 4⌋₊ = u ^ 4 := by
    have ht4 : t / 4 = ((u ^ 4 : ℕ) : ℝ) := by
      dsimp only [t]
      push_cast
      ring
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

/-- Complete elementary bound on the small-product regime `a * q * lcm(d₁, d₂) * (Nat.log 2 x)^6 ≤ x`. -/
private lemma small_product_bound :
    ∃ U_sm : ℕ, 2 ≤ U_sm ∧ ∀ u : ℕ, U_sm ≤ u →
      let x : ℕ := u ^ 13
      let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
      let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
      let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
      let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
        ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
      let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
        (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
      let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
      let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if a * q ≤ x / 2 ∧
              a * q * Nat.lcm d₁ d₂ * (Nat.log 2 x) ^ 6 ≤ x ∧
              Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0) ≤
      (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
  obtain ⟨U_Q, hUQ2, hQ_lo⟩ := sum_inv_Q_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log 1000000
  refine ⟨max (max U_Q U_log) 2, le_max_right _ _, fun u hu => ?_⟩
  have huQ : U_Q ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huL : U_log ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu2 : 2 ≤ u := le_trans (le_max_right _ _) hu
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
  set L : ℕ := Nat.log 2 x
  have hx_ge : 2 ^ 13 ≤ x := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx_ge : (13000000 : ℝ) ≤ Real.log (x : ℝ) := by
    have hlogu : (1000000 : ℝ) ≤ Real.log (u : ℝ) := hUlog u huL
    have hlogx_eq : Real.log (x : ℝ) = 13 * Real.log (u : ℝ) := by
      dsimp only [x]; push_cast; rw [Real.log_pow]; ring
    linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hz1 : 1 ≤ z :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) by
      simpa using Real.one_le_rpow hx_ge1 (by norm_num))
  have hz_le_x : z ≤ x := by
    have h1 : (z : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) ^ (499 / 1000 : ℝ) ≤ (x : ℝ) ^ (1 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    rw [Real.rpow_one] at h2
    exact_mod_cast h1.trans h2
  have hL_ge : 13 ≤ L := by
    have := Nat.log_mono_right (b := 2) hx_ge
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have hL_pos : (0 : ℝ) < (L : ℝ) := by exact_mod_cast (show 0 < L by omega)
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
  have hstep1 :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if a * q ≤ x / 2 ∧
              a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x ∧
              Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0) ≤
      3 * ((x : ℝ) / (L : ℝ) ^ 6) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) *
        (∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := by
    have hrew : 3 * ((x : ℝ) / (L : ℝ) ^ 6) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) *
        (∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ A,
          3 * ((x : ℝ) / (((a * Nat.lcm d₁ d₂ * L ^ 6 : ℕ) : ℝ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      rw [Finset.mul_sum, Finset.sum_mul]
      refine Finset.sum_congr rfl fun a _ => ?_
      push_cast
      ring
    rw [hrew]
    refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
    have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hD_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁_pos hd₂_pos
    have hlam12 : |lam d₁ * lam d₂| ≤ 1 := by
      rw [abs_mul]
      have h1 := hlam_bd d₁ hd₁
      have h2 := hlam_bd d₂ hd₂
      nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
    calc lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, _
        ≤ |lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, _| := le_abs_self _
      _ = |lam d₁ * lam d₂| * |∑ a ∈ A, ∑ q ∈ Q, _| := abs_mul _ _
      _ ≤ 1 * |∑ a ∈ A, ∑ q ∈ Q, _| := mul_le_mul_of_nonneg_right hlam12 (abs_nonneg _)
      _ = |∑ a ∈ A, ∑ q ∈ Q, _| := one_mul _
      _ ≤ ∑ a ∈ A, |∑ q ∈ Q, _| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ a ∈ A, 3 * ((x : ℝ) / (((a * Nat.lcm d₁ d₂ * L ^ 6 : ℕ) : ℝ))) := by
          refine Finset.sum_le_sum fun a ha => ?_
          have ha_pos : 0 < a := (hA_props a ha).1
          let Qsub := Q.filter (fun q => a * q ≤ x / 2 ∧
            a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x ∧ Nat.Coprime (Nat.lcm d₁ d₂) (a * q))
          have hinner : |∑ q ∈ Q,
              (if a * q ≤ x / 2 ∧
                  a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x ∧
                  Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
                ((((Finset.Ioc (x / 2) x).filter
                  (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                  - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
              else 0)| ≤ 3 * (Qsub.card : ℝ) := by
            rw [← Finset.sum_filter]
            calc |∑ q ∈ Qsub, _|
                ≤ ∑ q ∈ Qsub, |((((Finset.Ioc (x / 2) x).filter
                    (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                    - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))| :=
                  Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _q ∈ Qsub, (3 : ℝ) := by
                  refine Finset.sum_le_sum fun q hq => ?_
                  obtain ⟨hqQ, _, _, hcop⟩ := Finset.mem_filter.mp hq
                  have hqp := (Finset.mem_filter.mp hqQ).2.1
                  exact card_mult_in_ap_Ioc (Nat.mul_pos ha_pos hqp.pos) hD_pos hcop
              _ = 3 * (Qsub.card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
          have hden_pos : 0 < a * Nat.lcm d₁ d₂ * L ^ 6 :=
            Nat.mul_pos (Nat.mul_pos ha_pos hD_pos) (pow_pos (by omega : 0 < L) 6)
          have hQsub_sub : Qsub ⊆ Finset.Icc 1 (x / (a * Nat.lcm d₁ d₂ * L ^ 6)) := by
            intro q hq
            obtain ⟨hqQ, _, hprod_le, _⟩ := Finset.mem_filter.mp hq
            have hqp := (Finset.mem_filter.mp hqQ).2.1
            refine Finset.mem_Icc.mpr ⟨hqp.pos, (Nat.le_div_iff_mul_le hden_pos).mpr ?_⟩
            have : q * (a * Nat.lcm d₁ d₂ * L ^ 6) = a * q * Nat.lcm d₁ d₂ * L ^ 6 := by ring
            omega
          have hQsub_card : (Qsub.card : ℝ) ≤ (x : ℝ) / (((a * Nat.lcm d₁ d₂ * L ^ 6 : ℕ) : ℝ)) := by
            have hc1 : Qsub.card ≤ x / (a * Nat.lcm d₁ d₂ * L ^ 6) := by
              have := Finset.card_le_card hQsub_sub
              rwa [Nat.card_Icc, Nat.add_sub_cancel] at this
            have hc2 : (Qsub.card : ℝ) ≤ ((x / (a * Nat.lcm d₁ d₂ * L ^ 6) : ℕ) : ℝ) := by
              exact_mod_cast hc1
            exact hc2.trans (Nat.cast_div_le)
          exact hinner.trans (mul_le_mul_of_nonneg_left hQsub_card (by norm_num))
  have hlcm_bd : ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) ≤ 8 * (Real.log (x : ℝ)) ^ 3 := by
    have h1 := sum_inv_lcm_le_harmonic_cube (z := z)
    have h2 := harmonic_le_one_add_log hz1
    have h3 : 1 + Real.log (z : ℝ) ≤ 2 * Real.log (x : ℝ) := by
      have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz1
      have hlogz_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) :=
        Real.log_le_log hz_pos (by exact_mod_cast hz_le_x)
      linarith
    have h4 : ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ) ≤ 2 * Real.log (x : ℝ) := h2.trans h3
    have h5 : (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / (k : ℝ)) ^ 3 ≤ (2 * Real.log (x : ℝ)) ^ 3 :=
      pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ => by positivity) h4 3
    have h6 : (2 * Real.log (x : ℝ)) ^ 3 = 8 * (Real.log (x : ℝ)) ^ 3 := by ring
    exact h1.trans (h5.trans_eq h6)
  have hsumA_le : ∑ a ∈ A, (1 : ℝ) / (a : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := by
    refine Finset.sum_le_sum fun a ha => ?_
    have ha_pos := (hA_props a ha).1
    have hphipos : (0 : ℝ) < (Nat.totient a : ℝ) := by exact_mod_cast Nat.totient_pos.mpr ha_pos
    exact one_div_le_one_div_of_le hphipos (by exact_mod_cast Nat.totient_le a)
  have htot_factor :
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) =
      (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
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
    push_cast
    ring
  have hL6_ge : (1 / 64 : ℝ) * (Real.log (x : ℝ)) ^ 6 ≤ (L : ℝ) ^ 6 := by
    have := pow_le_pow_left₀ (by positivity) hL_ge_half_log 6
    linarith [show ((1 / 2 : ℝ) * Real.log (x : ℝ)) ^ 6 = (1 / 64 : ℝ) * (Real.log (x : ℝ)) ^ 6 by ring]
  have hinvL6 : (x : ℝ) / (L : ℝ) ^ 6 ≤ 64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6 := by
    have h1 := div_le_div_of_nonneg_left hx_pos.le (by positivity) hL6_ge
    linarith [show (x : ℝ) / ((1 / 64 : ℝ) * (Real.log (x : ℝ)) ^ 6) =
      64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6 by ring]
  have hSA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) :=
    Finset.sum_nonneg fun _ _ => by positivity
  have hQ_ge := hQ_lo u huQ
  have hfinal_coeff :
      3 * (64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6) * (8 * (Real.log (x : ℝ)) ^ 3) ≤
      (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
    have hlog_ne : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
    have hL_simp : 3 * (64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6) * (8 * (Real.log (x : ℝ)) ^ 3) =
        1536 * (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by field_simp; ring
    have hR_simp : (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) =
        (x : ℝ) / (8000 * (Real.log (x : ℝ)) ^ 2) := by field_simp; ring
    rw [hL_simp, hR_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    have hlog2_pos : 0 < (Real.log (x : ℝ)) ^ 2 := sq_pos_of_pos hlogx_pos
    have h1 : 1536 * 8000 ≤ Real.log (x : ℝ) := by linarith
    have h2 : 1536 * 8000 * ((x : ℝ) * (Real.log (x : ℝ)) ^ 2) ≤
        Real.log (x : ℝ) * ((x : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, _
      ≤ 3 * ((x : ℝ) / (L : ℝ) ^ 6) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ)) := hstep1
    _ ≤ 3 * (64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6) * (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) *
          (8 * (Real.log (x : ℝ)) ^ 3) := by
        have hA_nn : 0 ≤ ∑ a ∈ A, (1 : ℝ) / (a : ℝ) := Finset.sum_nonneg fun _ _ => by positivity
        have hlcm_nn : 0 ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) / (Nat.lcm d₁ d₂ : ℝ) :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity
        have hpart1 : 3 * ((x : ℝ) / (L : ℝ) ^ 6) * (∑ a ∈ A, (1 : ℝ) / (a : ℝ)) ≤
            3 * (64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6) * (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) :=
          mul_le_mul (mul_le_mul_of_nonneg_left hinvL6 (by norm_num)) hsumA_le hA_nn (by positivity)
        exact mul_le_mul hpart1 hlcm_bd hlcm_nn (by positivity)
    _ = (3 * (64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6) * (8 * (Real.log (x : ℝ)) ^ 3)) *
          (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) := by ring
    _ ≤ ((1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) *
          (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) :=
        mul_le_mul_of_nonneg_right hfinal_coeff hSA_nn
    _ = (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) := by ring
    _ ≤ (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hQ_ge hSA_nn
    _ = (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by rw [htot_factor]

/-- Even-shift boundary Selberg weight bound: over `a ∈ A` and `q ∈ Q` with `x / 2 < a * q < x`,
the sum of universal Selberg squared weights at the unique even shift `n = a * q + 1` is at most
`(1 / 1000) * ((x / 2) / log x) * ∑_{a ∈ A, q ∈ Q} 1 / φ(a * q)`. -/
def H1 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => x / 2 < a * q ∧ a * q < x),
      (∑ d ∈ S.filter (fun d => d ∣ a * q + 1), lam d) ^ 2 ≤
    (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Bulk large-product bilinear Selberg sieve discrepancy bound: over moduli `a * q ≤ x / 2`
and divisor pairs satisfying `a * q * lcm(d₁, d₂) * (Nat.log 2 x)^6 > x`, the weighted
arithmetic-progression discrepancy is at most `(1 / 1000) * ((x / 2) / log x) * ∑ 1 / φ(a * q)`. -/
def H2 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
      ∑ a ∈ A, ∑ q ∈ Q,
        (if a * q ≤ x / 2 ∧
            x < a * q * Nat.lcm d₁ d₂ * (Nat.log 2 x) ^ 6 ∧
            Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
        else 0) ≤
    (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

theorem main :
    H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2
  obtain ⟨U₁, hU₁⟩ := h1
  obtain ⟨U₂, hU₂⟩ := h2
  obtain ⟨U_sm, hUsm2, hUsm⟩ := small_product_bound
  refine ⟨max (max U₁ U₂) U_sm, fun u hu => ?_⟩
  have hu₁ : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu₂ : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have husm : U_sm ≤ u := le_trans (le_max_right _ _) hu
  have hu2 : 2 ≤ u := hUsm2.trans husm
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
  set L : ℕ := Nat.log 2 x
  have hx2 : 2 ≤ x := by
    dsimp only [x]
    calc 2 ≤ 2 ^ 13 := by norm_num
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  let E : ℕ → ℕ → ℕ → ℕ → ℝ := fun d₁ d₂ a q =>
    if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
      ((((Finset.Ioc (x / 2) x).filter
        (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
        - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
    else 0
  have hpart :
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, E d₁ d₂ a q) =
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, if x ≤ a * q then E d₁ d₂ a q else 0) +
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, if x / 2 < a * q ∧ a * q < x then E d₁ d₂ a q else 0) +
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q,
        if a * q ≤ x / 2 ∧ a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x then E d₁ d₂ a q else 0) +
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q,
        if a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6 then E d₁ d₂ a q else 0) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← mul_add, ← mul_add, ← mul_add]
    congr 1
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    by_cases h1 : x ≤ a * q
    · have h2 : ¬ (x / 2 < a * q ∧ a * q < x) := by omega
      have h3 : ¬ (a * q ≤ x / 2 ∧ a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x) := by omega
      have h4 : ¬ (a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6) := by omega
      simp [h1, h2, h3, h4]
    · by_cases h2 : x / 2 < a * q
      · have h2' : x / 2 < a * q ∧ a * q < x := ⟨h2, by omega⟩
        have h3 : ¬ (a * q ≤ x / 2 ∧ a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x) := by omega
        have h4 : ¬ (a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6) := by omega
        simp [h1, h2', h3, h4]
      · have h2' : ¬ (x / 2 < a * q ∧ a * q < x) := by omega
        have hle : a * q ≤ x / 2 := by omega
        by_cases h3 : a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x
        · have h4 : ¬ (x < a * q * Nat.lcm d₁ d₂ * L ^ 6) := by omega
          simp [h1, h2', hle, h3, h4]
        · have h4 : x < a * q * Nat.lcm d₁ d₂ * L ^ 6 := by omega
          simp [h1, h2', hle, h3, h4]
  have hswap_gen : ∀ (P : ℕ → ℕ → Prop) [∀ a q, Decidable (P a q)],
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, if P a q then E d₁ d₂ a q else 0) =
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => P a q),
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q := by
    intro P _
    have hpush : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, (if P a q then E d₁ d₂ a q else 0) =
        ∑ a ∈ A, ∑ q ∈ Q, if P a q then lam d₁ * lam d₂ * E d₁ d₂ a q else 0 := by
      intro d₁ _ d₂ _
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by split_ifs <;> ring
    rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hpush d₁ hd₁ d₂ hd₂]
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ A, ∑ q ∈ Q, _
        = ∑ d₁ ∈ S, ∑ a ∈ A, ∑ d₂ ∈ S, ∑ q ∈ Q, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a ∈ A, ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ q ∈ Q, _ := Finset.sum_comm
      _ = ∑ a ∈ A, ∑ d₁ ∈ S, ∑ q ∈ Q, ∑ d₂ ∈ S, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a ∈ A, ∑ q ∈ Q, ∑ d₁ ∈ S, ∑ d₂ ∈ S, _ :=
          Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => P a q), ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q := by
          refine Finset.sum_congr rfl fun a _ => ?_
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hp : P a q <;> simp [hp]
  have hreg1 :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, (if x ≤ a * q then E d₁ d₂ a q else 0) ≤ 0 := by
    rw [hswap_gen (fun a q => x ≤ a * q)]
    refine Finset.sum_nonpos fun a _ => Finset.sum_nonpos fun q hq => ?_
    have hxaq : x ≤ a * q := (Finset.mem_filter.mp hq).2
    have hinner : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q =
        -(((x : ℝ) / 2) / ((a * q : ℕ) : ℝ)) *
          ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      dsimp only [E]
      split_ifs with hcop
      · rw [filter_empty_of_ge_x hx2 hxaq, Finset.card_empty, Nat.cast_zero, zero_sub]
        push_cast
        ring
      · ring
    rw [hinner]
    have hnn := selberg_quad_coprime_nonneg (z := z) (M := a * q) lam
    have hcoeff : -(((x : ℝ) / 2) / ((a * q : ℕ) : ℝ)) ≤ 0 := by
      have : (0 : ℝ) ≤ ((x : ℝ) / 2) / ((a * q : ℕ) : ℝ) := by positivity
      linarith
    exact mul_nonpos_of_nonpos_of_nonneg hcoeff hnn
  have hreg2 :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q, (if x / 2 < a * q ∧ a * q < x then E d₁ d₂ a q else 0) ≤
      (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    rw [hswap_gen (fun a q => x / 2 < a * q ∧ a * q < x)]
    have hle : ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => x / 2 < a * q ∧ a * q < x),
          ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q ≤
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => x / 2 < a * q ∧ a * q < x),
          (∑ d ∈ S.filter (fun d => d ∣ a * q + 1), lam d) ^ 2 := by
      refine Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q hq => ?_
      obtain ⟨_, hlo, hhi⟩ := Finset.mem_filter.mp hq
      have hterm_eq : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q =
          ∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ *
                ((((Finset.Ioc (x / 2) x).filter
                  (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                  - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
            else 0 := by
        refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
        dsimp only [E]
        split_ifs <;> ring
      rw [hterm_eq]
      exact boundary_term_le_sq lam hx2 hlo hhi
    exact hle.trans (hU₁ u hu₁)
  have hreg3 :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q, (if a * q ≤ x / 2 ∧ a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x then E d₁ d₂ a q else 0) ≤
      (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have heq : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
          ∑ a ∈ A, ∑ q ∈ Q, (if a * q ≤ x / 2 ∧ a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x then E d₁ d₂ a q else 0) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
          ∑ a ∈ A, ∑ q ∈ Q,
            (if a * q ≤ x / 2 ∧
                a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x ∧
                Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
            else 0) := by
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
      dsimp only [E]
      by_cases h1a : a * q ≤ x / 2 <;>
        by_cases h1b : a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x <;>
        by_cases h2 : Nat.Coprime (Nat.lcm d₁ d₂) (a * q) <;>
        simp [h1a, h1b, h2]
    rw [heq]
    exact hUsm u husm
  have hreg4 :
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q, (if a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6 then E d₁ d₂ a q else 0) ≤
      (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have heq : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
          ∑ a ∈ A, ∑ q ∈ Q, (if a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6 then E d₁ d₂ a q else 0) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
          ∑ a ∈ A, ∑ q ∈ Q,
            (if a * q ≤ x / 2 ∧
                x < a * q * Nat.lcm d₁ d₂ * L ^ 6 ∧
                Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
            else 0) := by
      refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun q _ => ?_
      dsimp only [E]
      by_cases h1a : a * q ≤ x / 2 <;>
        by_cases h1b : x < a * q * Nat.lcm d₁ d₂ * L ^ 6 <;>
        by_cases h2 : Nat.Coprime (Nat.lcm d₁ d₂) (a * q) <;>
        simp [h1a, h1b, h2]
    rw [heq]
    exact hU₂ u hu₂
  change ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, E d₁ d₂ a q ≤
    (3 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)
  rw [hpart]
  linarith

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
