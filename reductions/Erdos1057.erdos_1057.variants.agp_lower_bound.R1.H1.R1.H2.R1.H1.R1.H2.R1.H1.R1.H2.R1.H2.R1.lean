import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1
-- Credit: @bigdegenenergy

/-!
Parity elimination and regime decomposition of the bulk universal Selberg sieve error term

We reduce `H2` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1`
to three cleaner components without any `lcm`, `Coprime`, or inner `(Nat.log 2 x)^6` cutoff:

* `H1`: Even-parity universal Selberg weight bound over `a * q ≤ x / 2` and `2 ∣ n`.
* `H2`: Near-boundary odd-progression Selberg weight bound over `x / (Nat.log 2 x)^6 < a * q ≤ x / 2`,
  with the negative main term dropped completely.
* `H3`: Deep bulk odd-progression universal Selberg discrepancy bound over `a * q ≤ x / (Nat.log 2 x)^6`,
  with clean main term `(x / 2) / ((a * q) * G)` and odd squarefree divisors `Sodd`.

Inside `main`, we prove completely:
1. Elimination of the small-product cutoff `x < a * q * Nat.lcm d₁ d₂ * (Nat.log 2 x)^6`
   via the absolute bound `|S_sm| ≤ (1 / 4000) * RHS_scale`.
2. The exact universal Selberg lower bound
   `∑_{d₁, d₂ ∈ S, Coprime (lcm d₁ d₂) M} lam d₁ * lam d₂ / lcm d₁ d₂ ≥ 1 / G`
   for every `z ≥ 1` and `M ≥ 1` (via Mobius inversion and the bijection `k ↦ (k / gcd k M, gcd k M)`).
3. Exact collapse of the fourfold divisor-modulus sum into squared Selberg weights on
   `(x / 2, x]`, parity split into `2 ∣ n` and `n ≡ 1 [MOD (2 * (a * q))]`, and modulus
   split at `x / (Nat.log 2 x)^6`, combining `1/4000 + 1/4000 + 1/4000 + 1/4000 = 1/1000`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1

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
  have hsum_div : ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) / (Nat.totient m : ℝ) := by
    have hphi_pos : (0 : ℝ) < (Nat.totient m : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hm_pos
    have htot_eq : ∑ a ∈ m.divisors, (Nat.totient (m / a) : ℝ) = (m : ℝ) := by
      have hbij2 : ∑ a ∈ m.divisors, Nat.totient (m / a) = ∑ b ∈ m.divisors, Nat.totient b := by
        refine Finset.sum_nbij (fun a => m / a) ?_ ?_ ?_ (fun _ _ => rfl)
        · intro a ha
          exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors ha), hm_pos.ne'⟩
        · intro a₁ ha₁ a₂ ha₂ heq
          dsimp only at heq
          have h1 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₁) hm_pos.ne'
          have h2 := Nat.div_div_self (Nat.dvd_of_mem_divisors ha₂) hm_pos.ne'
          rw [← h1, ← h2, heq]
        · intro b hb
          refine ⟨m / b, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hb), hm_pos.ne'⟩,
            Nat.div_div_self (Nat.dvd_of_mem_divisors hb) hm_pos.ne'⟩
      have hnat : ∑ a ∈ m.divisors, Nat.totient (m / a) = m := hbij2.trans (Nat.sum_totient m)
      exact_mod_cast hnat
    have hmul : (Nat.totient m : ℝ) * ∑ a ∈ m.divisors, (1 : ℝ) / (Nat.totient a : ℝ) = (m : ℝ) := by
      rw [Finset.mul_sum, ← htot_eq]
      refine Finset.sum_congr rfl fun a ha => ?_
      have ham : a ∣ m := Nat.dvd_of_mem_divisors ha
      have hcop : Nat.Coprime a (m / a) := by
        rw [Nat.coprime_iff_gcd_eq_one]
        have hg : Nat.gcd a (m / a) * Nat.gcd a (m / a) ∣ m := by
          have h1 := mul_dvd_mul (Nat.gcd_dvd_left a (m / a)) (Nat.gcd_dvd_right a (m / a))
          rwa [Nat.mul_div_cancel' ham] at h1
        exact Nat.isUnit_iff.mp (hm_sq _ hg)
      have hphi_split : (Nat.totient m : ℝ) = (Nat.totient a : ℝ) * (Nat.totient (m / a) : ℝ) := by
        have h1 : m = a * (m / a) := (Nat.mul_div_cancel' ham).symm
        conv_lhs => rw [h1]
        rw [Nat.totient_mul hcop, Nat.cast_mul]
      have ha_pos : 0 < a := Nat.pos_of_dvd_of_pos ham hm_pos
      have hpa_ne : (Nat.totient a : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr ha_pos).ne'
      rw [hphi_split]
      field_simp
    exact (eq_div_iff hphi_pos.ne').mpr (by linarith)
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

/-- Mobius inversion identity for the universal Selberg weights: for every `r ∈ S`,
`∑_{m ∈ S, r ∣ m} lam m / m = μ r / (G * φ(r))`. -/
private lemma selberg_mobius_inv {z : ℕ} :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∀ r ∈ S, ∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ) =
      ((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)) := by
  intro S G lam r hr
  have hS_pos : ∀ k ∈ S, 0 < k := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).1
  have hS_le : ∀ k ∈ S, k ≤ z := fun k hk => (Finset.mem_Icc.mp (Finset.mem_filter.mp hk).1).2
  have hS_sq : ∀ k ∈ S, Squarefree k := fun k hk => (Finset.mem_filter.mp hk).2
  let u : ℕ → ℝ := fun t => ((μ t : ℤ) : ℝ) / (G * (Nat.totient t : ℝ))
  have hinner : ∀ m ∈ S.filter (fun m => r ∣ m),
      lam m / (m : ℝ) = ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t := by
    intro m hm
    have hm_ne : (m : ℝ) ≠ 0 := by exact_mod_cast (hS_pos m (Finset.mem_filter.mp hm).1).ne'
    dsimp only [lam, u]
    field_simp
  rw [Finset.sum_congr rfl hinner]
  have hswap : ∑ m ∈ S.filter (fun m => r ∣ m), ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t =
      ∑ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t := by
    have hL : ∑ m ∈ S.filter (fun m => r ∣ m), ∑ t ∈ S.filter (fun t => m ∣ t), ((μ (t / m) : ℤ) : ℝ) * u t =
        ∑ m ∈ S, ∑ t ∈ S, if r ∣ m ∧ m ∣ t then ((μ (t / m) : ℤ) : ℝ) * u t else 0 := by
      simp_rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun m _ => ?_
      by_cases hrm : r ∣ m <;> simp [hrm]
    have hR : ∑ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
        ∑ t ∈ S, ∑ m ∈ S, if r ∣ m ∧ m ∣ t then ((μ (t / m) : ℤ) : ℝ) * u t else 0 := by
      simp_rw [Finset.sum_filter, Finset.sum_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      by_cases hrt : r ∣ t
      · simp only [hrt, ↓reduceIte]
        refine Finset.sum_congr rfl fun m _ => by split_ifs <;> ring
      · simp only [hrt, ↓reduceIte]
        symm
        refine Finset.sum_eq_zero fun m _ => ?_
        rw [if_neg (fun h => hrt (h.1.trans h.2))]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hkronecker : ∀ t ∈ S.filter (fun t => r ∣ t),
      (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) = if t = r then 1 else 0 := by
    intro t ht
    obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp ht
    have ht_pos : 0 < t := hS_pos t htS
    have hr_pos : 0 < r := hS_pos r hr
    have hq_pos : 0 < t / r := Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr_pos
    have hbij : ∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ) =
        ∑ d ∈ (t / r).divisors, ((μ d : ℤ) : ℝ) := by
      refine Finset.sum_nbij (fun m => t / m) ?_ ?_ ?_ (fun _ _ => rfl)
      · intro m hm
        obtain ⟨_, hrm, hmt⟩ := Finset.mem_filter.mp hm
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        obtain ⟨a, ha⟩ := hrm
        obtain ⟨b, hb⟩ := hmt
        have hab : r * (a * b) = t := by rw [hb, ha]; ring
        have ht_m : t / m = b := by
          have hm_pos : 0 < m := hS_pos m (Finset.mem_filter.mp hm).1
          rw [hb, Nat.mul_div_cancel_left b hm_pos]
        have ht_r : t / r = a * b := by
          rw [← hab, Nat.mul_div_cancel_left (a * b) hr_pos]
        rw [ht_m, ht_r]
        exact dvd_mul_left b a
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have h1 := Nat.div_div_self (Finset.mem_filter.mp hm₁).2.2 ht_pos.ne'
        have h2 := Nat.div_div_self (Finset.mem_filter.mp hm₂).2.2 ht_pos.ne'
        rw [← h1, ← h2, heq]
      · intro d hd
        have hd_dvd : d ∣ t / r := Nat.dvd_of_mem_divisors hd
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd hq_pos
        have hd_t : d ∣ t := hd_dvd.trans (Nat.div_dvd_of_dvd hrt)
        have htd_pos : 0 < t / d := Nat.div_pos (Nat.le_of_dvd ht_pos hd_t) hd_pos
        have htd_le : t / d ≤ z := (Nat.div_le_self t d).trans (hS_le t htS)
        have htd_sq : Squarefree (t / d) := (hS_sq t htS).squarefree_of_dvd (Nat.div_dvd_of_dvd hd_t)
        have hr_td : r ∣ t / d := by
          obtain ⟨c, hc⟩ := hd_dvd
          have hrc : r * c * d = t := by
            calc r * c * d = r * (d * c) := by ring
              _ = r * (t / r) := by rw [← hc]
              _ = t := Nat.mul_div_cancel' hrt
          have htd_eq : t / d = r * c := by
            rw [← hrc, Nat.mul_div_cancel _ hd_pos]
          rw [htd_eq]
          exact dvd_mul_right r c
        refine ⟨t / d, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨htd_pos, htd_le⟩, htd_sq⟩, hr_td, Nat.div_dvd_of_dvd hd_t⟩,
          Nat.div_div_self hd_t ht_pos.ne'⟩
    rw [hbij]
    have hmoeb : ∑ d ∈ (t / r).divisors, μ d = if t / r = 1 then 1 else 0 := by
      have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (t / r)
      rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
      exact h
    have hcast : ∑ d ∈ (t / r).divisors, ((μ d : ℤ) : ℝ) = if t / r = 1 then (1 : ℝ) else 0 := by
      rw [← Int.cast_sum, hmoeb]
      split_ifs <;> simp
    rw [hcast]
    have heq_iff : t / r = 1 ↔ t = r := by
      constructor
      · intro h1
        have := Nat.mul_div_cancel' hrt
        rw [h1, mul_one] at this
        exact this.symm
      · rintro rfl
        exact Nat.div_self hr_pos
    by_cases htr : t = r
    · rw [if_pos htr, if_pos (heq_iff.mpr htr)]
    · rw [if_neg htr, if_neg (fun h => htr (heq_iff.mp h))]
  have hsum_single : ∑ t ∈ S.filter (fun t => r ∣ t),
      (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t = u r := by
    have hcongr : ∀ t ∈ S.filter (fun t => r ∣ t),
        (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
        if t = r then u r else 0 := by
      intro t ht
      rw [hkronecker t ht]
      split_ifs with htr
      · subst htr; ring
      · ring
    rw [Finset.sum_congr rfl hcongr, Finset.sum_ite_eq']
    rw [if_pos (Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩)]
  exact hsum_single

/-- Exact universal Selberg coprime-restricted lower bound: for every `z ≥ 1` and `M ≥ 1`,
`∑_{d₁, d₂ ∈ S, Coprime (lcm d₁ d₂) M} lam d₁ * lam d₂ / lcm d₁ d₂ ≥ 1 / G`. -/
private lemma selberg_quad_coprime_ge_inv_G {z M : ℕ} (hz : 1 ≤ z) (hM : 1 ≤ M) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    (1 : ℝ) / G ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0 := by
  intro S G lam
  let SM := S.filter (fun m => Nat.Coprime m M)
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  -- Step 1: Diagonalize the coprime-restricted quadratic form into ∑ r ∈ SM, φ(r) * (y_r^{(M)})^2
  have hdiag : (∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
      ∑ r ∈ SM, (Nat.totient r : ℝ) * (∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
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
  rw [hdiag]
  -- Step 2: Evaluate y_r^{(M)} via Mobius inversion on Nat.gcd d M
  let T : ℕ → Finset ℕ := fun r => M.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z)
  have hy_eval : ∀ r ∈ SM,
      ∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ) =
      (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) := by
    intro r hr
    obtain ⟨hrS, hrcop⟩ := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := hS_pos r hrS
    have hr_sq : Squarefree r := hS_sq r hrS
    have hcop_ind : ∀ d ∈ S.filter (fun d => r ∣ d),
        (if Nat.Coprime d M then lam d / (d : ℝ) else 0) =
        ∑ t ∈ M.divisors, if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0 := by
      intro d hd
      have hd_pos : 0 < d := hS_pos d (Finset.mem_filter.mp hd).1
      have hg_pos : 0 < Nat.gcd d M := Nat.gcd_pos_of_pos_left M hd_pos
      have hdiv_eq : (Nat.gcd d M).divisors = M.divisors.filter (fun t => t ∣ d) := by
        ext t
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨htd, htM⟩, _⟩
          exact ⟨⟨htM, (by omega : M ≠ 0)⟩, htd⟩
        · rintro ⟨⟨htM, _⟩, htd⟩
          exact ⟨⟨htd, htM⟩, hg_pos.ne'⟩
      have hmoeb : ∑ t ∈ (Nat.gcd d M).divisors, μ t = if Nat.gcd d M = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd d M)
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have hsum_real : ∑ t ∈ M.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ) =
          if Nat.Coprime d M then 1 else 0 := by
        rw [← hdiv_eq, ← Int.cast_sum, hmoeb]
        by_cases hcop : Nat.Coprime d M
        · have hg1 : Nat.gcd d M = 1 := hcop
          rw [if_pos hg1, if_pos hcop, Int.cast_one]
        · have hg1 : Nat.gcd d M ≠ 1 := hcop
          rw [if_neg hg1, if_neg hcop, Int.cast_zero]
      calc (if Nat.Coprime d M then lam d / (d : ℝ) else 0)
          = (if Nat.Coprime d M then (1 : ℝ) else 0) * (lam d / (d : ℝ)) := by split_ifs <;> ring
        _ = (∑ t ∈ M.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ)) * (lam d / (d : ℝ)) := by rw [hsum_real]
        _ = ∑ t ∈ M.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) := Finset.sum_mul _ _ _
        _ = ∑ t ∈ M.divisors, if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0 := Finset.sum_filter _ _
    have hfilt_eq : SM.filter (fun d => r ∣ d) = (S.filter (fun d => r ∣ d)).filter (fun d => Nat.Coprime d M) := by
      ext d
      simp only [SM, Finset.mem_filter]
      tauto
    rw [hfilt_eq, Finset.sum_filter, Finset.sum_congr rfl hcop_ind, Finset.sum_comm]
    have hterm : ∀ t ∈ M.divisors,
        (∑ d ∈ S.filter (fun d => r ∣ d), if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0) =
        if Squarefree t ∧ r * t ≤ z then
          (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ((1 : ℝ) / (Nat.totient t : ℝ))
        else 0 := by
      intro t ht
      have htM : t ∣ M := Nat.dvd_of_mem_divisors ht
      have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htM hM
      have hrt_cop : Nat.Coprime r t := hrcop.coprime_dvd_right htM
      have hpull : ∑ d ∈ S.filter (fun d => r ∣ d), (if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0) =
          ((μ t : ℤ) : ℝ) * ∑ d ∈ S.filter (fun d => r * t ∣ d), lam d / (d : ℝ) := by
        rw [← Finset.sum_filter, ← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr ?_ fun _ _ => rfl
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hdS, hrd⟩, htd⟩
          exact ⟨hdS, hrt_cop.mul_dvd_of_dvd_of_dvd hrd htd⟩
        · rintro ⟨hdS, hrtd⟩
          exact ⟨⟨hdS, (dvd_mul_right r t).trans hrtd⟩, (dvd_mul_left t r).trans hrtd⟩
      rw [hpull]
      by_cases hcond : Squarefree t ∧ r * t ≤ z
      · rw [if_pos hcond]
        have hrtS : r * t ∈ S := Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hr_pos ht_pos, hcond.2⟩,
           (Nat.squarefree_mul hrt_cop).mpr ⟨hr_sq, hcond.1⟩⟩
        rw [selberg_mobius_inv (z := z) (r * t) hrtS]
        have hmu_mul : μ (r * t) = μ r * μ t := isMultiplicative_moebius.map_mul_of_coprime hrt_cop
        have hmu_t_sq : ((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) = 1 := by
          have : (μ t) ^ 2 = 1 := moebius_sq_eq_one_of_sqf hcond.1
          have h1 : ((μ t : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ t : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient (r * t) : ℝ) = (Nat.totient r : ℝ) * (Nat.totient t : ℝ) := by
          rw [Nat.totient_mul hrt_cop, Nat.cast_mul]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        calc ((μ t : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) /
              (G * ((Nat.totient r : ℝ) * (Nat.totient t : ℝ))))
            = (((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ)) * ((μ r : ℤ) : ℝ) /
              (G * (Nat.totient r : ℝ) * (Nat.totient t : ℝ)) := by ring
          _ = (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
              rw [hmu_t_sq]; ring
      · rw [if_neg hcond]
        by_cases hsqt : Squarefree t
        · have hgt : z < r * t := by
            have hnot : ¬ (r * t ≤ z) := fun h => hcond ⟨hsqt, h⟩
            omega
          have hemp : S.filter (fun d => r * t ∣ d) = ∅ := by
            rw [Finset.filter_eq_empty_iff]
            intro d hd hrtd
            have hd_pos := hS_pos d hd
            have hd_le := hS_le d hd
            have := Nat.le_of_dvd hd_pos hrtd
            omega
          rw [hemp, Finset.sum_empty, mul_zero]
        · have hmu0 : μ t = 0 := ArithmeticFunction.moebius_eq_zero_of_not_squarefree hsqt
          rw [hmu0, Int.cast_zero, zero_mul]
    rw [Finset.sum_congr rfl hterm, ← Finset.sum_filter, ← Finset.mul_sum]
  -- Step 3: Bound ∑ r ∈ SM, φ(r) * (y_r^{(M)})^2 ≥ (1/G^2) * ∑ r ∈ SM, ∑ t ∈ T r, 1 / φ(r * t)
  have hge_lin : (1 / G ^ 2) * ∑ r ∈ SM, ∑ t ∈ T r, (1 : ℝ) / (Nat.totient (r * t) : ℝ) ≤
      ∑ r ∈ SM, (Nat.totient r : ℝ) * (∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    obtain ⟨hrS, hrcop⟩ := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := hS_pos r hrS
    have hr_sq : Squarefree r := hS_sq r hrS
    have hphi_r_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hr_pos
    rw [hy_eval r hr]
    set sT : ℝ := ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ)
    have h1Tr : 1 ∈ T r := by
      refine Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd M, by omega⟩, squarefree_one, ?_⟩
      simpa using hS_le r hrS
    have hsT_ge1 : (1 : ℝ) ≤ sT := by
      have h1 := Finset.single_le_sum (f := fun t => (1 : ℝ) / (Nat.totient t : ℝ))
        (fun _ _ => by positivity) h1Tr
      simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
      exact h1
    have hsT_le_sq : sT ≤ sT ^ 2 := by nlinarith
    have hmu_r_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_sqf hr_sq
    have hterm_eq : (Nat.totient r : ℝ) * ((((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * sT) ^ 2 =
        (1 / G ^ 2) * ((1 : ℝ) / (Nat.totient r : ℝ)) * sT ^ 2 := by
      have hne : (Nat.totient r : ℝ) ≠ 0 := hphi_r_pos.ne'
      have hGne : G ≠ 0 := hG_pos.ne'
      rw [mul_pow, div_pow, hmu_r_sq]
      field_simp
    have hsum_eq : ∑ t ∈ T r, (1 : ℝ) / (Nat.totient (r * t) : ℝ) =
        ((1 : ℝ) / (Nat.totient r : ℝ)) * sT := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun t ht => ?_
      have htM : t ∣ M := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht).1
      have hrt_cop : Nat.Coprime r t := hrcop.coprime_dvd_right htM
      rw [Nat.totient_mul hrt_cop, Nat.cast_mul]
      ring
    rw [hterm_eq, hsum_eq, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hsT_le_sq (by positivity)
  -- Step 4: Bijection Σ r ∈ SM, T r ≃ S gives ∑ r ∈ SM, ∑ t ∈ T r, 1 / φ(r * t) = G
  have hbij_G : ∑ r ∈ SM, ∑ t ∈ T r, (1 : ℝ) / (Nat.totient (r * t) : ℝ) = G := by
    rw [Finset.sum_sigma' SM T (fun r t => (1 : ℝ) / (Nat.totient (r * t) : ℝ))]
    refine Finset.sum_nbij (fun p => p.1 * p.2) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro p hp
      obtain ⟨hr, ht⟩ := Finset.mem_sigma.mp hp
      obtain ⟨hrS, hrcop⟩ := Finset.mem_filter.mp hr
      obtain ⟨htdiv, htsq, hrtle⟩ := Finset.mem_filter.mp ht
      have htM : p.2 ∣ M := Nat.dvd_of_mem_divisors htdiv
      have ht_pos : 0 < p.2 := Nat.pos_of_dvd_of_pos htM hM
      have hrt_cop : Nat.Coprime p.1 p.2 := hrcop.coprime_dvd_right htM
      exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos (hS_pos p.1 hrS) ht_pos, hrtle⟩,
        (Nat.squarefree_mul hrt_cop).mpr ⟨hS_sq p.1 hrS, htsq⟩⟩
    · intro p₁ hp₁ p₂ hp₂ heq
      dsimp only at heq
      obtain ⟨hr₁, ht₁⟩ := Finset.mem_sigma.mp hp₁
      obtain ⟨hr₂, ht₂⟩ := Finset.mem_sigma.mp hp₂
      have hcop1 : Nat.Coprime p₁.1 M := (Finset.mem_filter.mp hr₁).2
      have hcop2 : Nat.Coprime p₂.1 M := (Finset.mem_filter.mp hr₂).2
      have ht1M : p₁.2 ∣ M := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht₁).1
      have ht2M : p₂.2 ∣ M := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp ht₂).1
      have hg1 : Nat.gcd (p₁.1 * p₁.2) M = p₁.2 := by
        rw [hcop1.gcd_mul_left_cancel, Nat.gcd_eq_left ht1M]
      have hg2 : Nat.gcd (p₂.1 * p₂.2) M = p₂.2 := by
        rw [hcop2.gcd_mul_left_cancel, Nat.gcd_eq_left ht2M]
      have h2eq : p₁.2 = p₂.2 := by rw [← hg1, heq, hg2]
      have ht1_pos : 0 < p₁.2 := Nat.pos_of_dvd_of_pos ht1M hM
      have h1eq : p₁.1 = p₂.1 := Nat.eq_of_mul_eq_mul_right ht1_pos (by rwa [h2eq] at heq ⊢)
      cases p₁; cases p₂; dsimp only at h1eq h2eq; subst h1eq; subst h2eq; rfl
    · intro k hk
      have hk_pos : 0 < k := hS_pos k hk
      have hk_le : k ≤ z := hS_le k hk
      have hk_sq : Squarefree k := hS_sq k hk
      set t := Nat.gcd k M
      set r := k / t
      have htk : t ∣ k := Nat.gcd_dvd_left k M
      have htM : t ∣ M := Nat.gcd_dvd_right k M
      have ht_pos : 0 < t := Nat.gcd_pos_of_pos_left M hk_pos
      have hrt_eq : r * t = k := Nat.div_mul_cancel htk
      have hr_pos : 0 < r := Nat.pos_of_mul_pos_right (by rwa [hrt_eq] : 0 < r * t)
      have hr_le : r ≤ z := (Nat.div_le_self k t).trans hk_le
      have hr_sq : Squarefree r := hk_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd htk)
      have ht_sq : Squarefree t := hk_sq.squarefree_of_dvd htk
      have hrcop : Nat.Coprime r M := by
        rw [Nat.coprime_iff_gcd_eq_one]
        set g := Nat.gcd r M
        have hgr : g ∣ r := Nat.gcd_dvd_left r M
        have hgM : g ∣ M := Nat.gcd_dvd_right r M
        have hgk : g ∣ k := hgr.trans (Nat.div_dvd_of_dvd htk)
        have hgt : g ∣ t := Nat.dvd_gcd hgk hgM
        have hg2 : g * g ∣ k := by
          have := mul_dvd_mul hgr hgt
          rwa [hrt_eq] at this
        exact Nat.isUnit_iff.mp (hk_sq g hg2)
      refine ⟨⟨r, t⟩, Finset.mem_sigma.mpr ⟨Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_sq⟩, hrcop⟩,
        Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨htM, by omega⟩, ht_sq, by rw [hrt_eq]; exact hk_le⟩⟩,
        hrt_eq⟩
  have h1G : (1 : ℝ) / G = (1 / G ^ 2) * G := by
    have hGne : G ≠ 0 := hG_pos.ne'
    field_simp
  calc (1 : ℝ) / G
      = (1 / G ^ 2) * G := h1G
    _ = (1 / G ^ 2) * ∑ r ∈ SM, ∑ t ∈ T r, (1 : ℝ) / (Nat.totient (r * t) : ℝ) := by rw [hbij_G]
    _ ≤ ∑ r ∈ SM, (Nat.totient r : ℝ) * (∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := hge_lin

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
    dsimp only [f]; push_cast; rfl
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

/-- Absolute bound on the small-product regime `a * q * lcm(d₁, d₂) * (Nat.log 2 x)^6 ≤ x`
with constant `1 / 4000`, allowing exact removal of the inner product cutoff. -/
private lemma small_product_abs_bound :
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
      |∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if a * q ≤ x / 2 ∧
              a * q * Nat.lcm d₁ d₂ * (Nat.log 2 x) ^ 6 ≤ x ∧
              Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0)| ≤
      (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
  obtain ⟨U_Q, hUQ2, hQ_lo⟩ := sum_inv_Q_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log 4000000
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
  have hlogx_ge : (52000000 : ℝ) ≤ Real.log (x : ℝ) := by
    have hlogu : (4000000 : ℝ) ≤ Real.log (u : ℝ) := hUlog u huL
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
      |∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if a * q ≤ x / 2 ∧
              a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x ∧
              Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0)| ≤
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
      push_cast; ring
    rw [hrew]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun d₁ hd₁ => ?_
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    refine Finset.sum_le_sum fun d₂ hd₂ => ?_
    have hd₁_pos : 0 < d₁ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₁).1).1
    have hd₂_pos : 0 < d₂ := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd₂).1).1
    have hD_pos : 0 < Nat.lcm d₁ d₂ := Nat.lcm_pos hd₁_pos hd₂_pos
    have hlam12 : |lam d₁ * lam d₂| ≤ 1 := by
      rw [abs_mul]
      have h1 := hlam_bd d₁ hd₁
      have h2 := hlam_bd d₂ hd₂
      nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
    calc |lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, _|
        = |lam d₁ * lam d₂| * |∑ a ∈ A, ∑ q ∈ Q, _| := abs_mul _ _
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
    push_cast; ring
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
      (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) := by
    have hlog_ne : Real.log (x : ℝ) ≠ 0 := hlogx_pos.ne'
    have hL_simp : 3 * (64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 6) * (8 * (Real.log (x : ℝ)) ^ 3) =
        1536 * (x : ℝ) / (Real.log (x : ℝ)) ^ 3 := by field_simp; ring
    have hR_simp : (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ)) =
        (x : ℝ) / (32000 * (Real.log (x : ℝ)) ^ 2) := by field_simp; ring
    rw [hL_simp, hR_simp, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : 1536 * 32000 ≤ Real.log (x : ℝ) := by linarith
    have h2 : 1536 * 32000 * ((x : ℝ) * (Real.log (x : ℝ)) ^ 2) ≤
        Real.log (x : ℝ) * ((x : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  calc |∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, _|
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
    _ ≤ ((1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) *
          (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) :=
        mul_le_mul_of_nonneg_right hfinal_coeff hSA_nn
    _ = (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * ((1 / 4 : ℝ) / Real.log (x : ℝ))) := by ring
    _ ≤ (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ((∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ))) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact mul_le_mul_of_nonneg_left hQ_ge hSA_nn
    _ = (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by rw [htot_factor]

/-- If `¬ Nat.Coprime D M`, no integer `n` satisfies `n ≡ 1 [MOD M]` and `D ∣ n`. -/
private lemma filter_empty_of_not_coprime {x M D : ℕ} (hnc : ¬ Nat.Coprime D M) :
    (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ D ∣ n) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro n _ ⟨hmod, hdvd⟩
  apply hnc
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd D M
  have hgD : g ∣ D := Nat.gcd_dvd_left D M
  have hgM : g ∣ M := Nat.gcd_dvd_right D M
  have hgn : g ∣ n := hgD.trans hdvd
  have hmodg : n ≡ 1 [MOD g] := hmod.of_dvd hgM
  have hn_mod_g : n % g = 0 := Nat.mod_eq_zero_of_dvd hgn
  have h1_mod_g : 1 % g = 0 := by rw [← hn_mod_g]; exact hmodg.symm
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mod_eq_zero h1_mod_g)

/-- For any modulus `M` and `z ≥ 1`, collapsing the coprime-restricted double sum of counts
recovers the sum of squared universal Selberg weights over `n ∈ (x / 2, x]`, `n ≡ 1 [MOD M]`. -/
private lemma sum_count_eq_sum_selberg_sq {x z M : ℕ} (lam : ℕ → ℝ) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then
        lam d₁ * lam d₂ *
          (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
      else 0) =
    ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M]),
      (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 := by
  intro S
  have hdrop : ∑ d₁ ∈ S, ∑ d₂ ∈ S,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then
        lam d₁ * lam d₂ *
          (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
      else 0) =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        lam d₁ * lam d₂ *
          (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hcop : Nat.Coprime (Nat.lcm d₁ d₂) M
    · rw [if_pos hcop]
    · rw [if_neg hcop, filter_empty_of_not_coprime hcop, Finset.card_empty, Nat.cast_zero, mul_zero]
  rw [hdrop]
  let Nset := (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M])
  have hexp : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
      lam d₁ * lam d₂ *
        (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
      ∑ n ∈ Nset, if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
    intro d₁ _ d₂ _
    have hfilt : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n) =
        Nset.filter (fun n => d₁ ∣ n ∧ d₂ ∣ n) := by
      ext n
      simp only [Nset, Finset.mem_filter]
      constructor
      · rintro ⟨hI, hmod, hlcm⟩
        exact ⟨⟨hI, hmod⟩, (Nat.dvd_lcm_left d₁ d₂).trans hlcm, (Nat.dvd_lcm_right d₁ d₂).trans hlcm⟩
      · rintro ⟨⟨hI, hmod⟩, h1, h2⟩
        exact ⟨hI, hmod, Nat.lcm_dvd h1 h2⟩
    rw [hfilt, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hexp d₁ hd₁ d₂ hd₂]
  have hswap : ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ Nset, (if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0) =
      ∑ n ∈ Nset, ∑ d₁ ∈ S, ∑ d₂ ∈ S, (if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0) := by
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ Nset, _
        = ∑ d₁ ∈ S, ∑ n ∈ Nset, ∑ d₂ ∈ S, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n ∈ Nset, ∑ d₁ ∈ S, ∑ d₂ ∈ S, _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  by_cases h1 : d₁ ∣ n
  · simp only [h1, true_and, ↓reduceIte]
  · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]

/-- Even-parity universal Selberg weight bound over `a * q ≤ x / 2` and `2 ∣ n`. -/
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
    ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
      ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n),
        (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 ≤
    (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Near-boundary odd-progression universal Selberg weight bound over
`x / (Nat.log 2 x)^6 < a * q ≤ x / 2`, with the negative main term dropped. -/
def H2 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => x / (Nat.log 2 x) ^ 6 < a * q ∧ a * q ≤ x / 2),
      ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
        (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2 ≤
    (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Deep bulk odd-progression universal Selberg discrepancy bound over
`a * q ≤ x / (Nat.log 2 x)^6`, with clean main term `(x / 2) / ((a * q) * G)`. -/
def H3 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / (Nat.log 2 x) ^ 6),
      ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
          (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
        - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G)) ≤
    (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

theorem main :
    H1 → H2 → H3 →
      OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 h3
  obtain ⟨U₁, hU₁⟩ := h1
  obtain ⟨U₂, hU₂⟩ := h2
  obtain ⟨U₃, hU₃⟩ := h3
  obtain ⟨U_sm, hUsm2, hUsm⟩ := small_product_abs_bound
  refine ⟨max (max U₁ U₂) (max U₃ U_sm), fun u hu => ?_⟩
  have hu₁ : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu₂ : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu₃ : U₃ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have husm : U_sm ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
  have hu2 : 2 ≤ u := hUsm2.trans husm
  set x : ℕ := u ^ 13
  set z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
  set S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
  set Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
  set G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
  set lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
    ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
  set R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
    (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
  set A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set L : ℕ := Nat.log 2 x
  have hx_ge : 2 ^ 13 ≤ x := Nat.pow_le_pow_left hu2 13
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hz1 : 1 ≤ z :=
    Nat.le_floor (show ((1 : ℕ) : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) by
      simpa using Real.one_le_rpow hx_ge1 (by norm_num))
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1' : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1'
    linarith
  have hL_ge : 13 ≤ L := by
    have := Nat.log_mono_right (b := 2) hx_ge
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have hL6_ge2 : 2 ≤ L ^ 6 := by
    have : 2 ^ 6 ≤ L ^ 6 := Nat.pow_le_pow_left (by omega) 6
    omega
  have hxL6_le_half : x / L ^ 6 ≤ x / 2 := Nat.div_le_div_left hL6_ge2 (by omega)
  have haq_props : ∀ a ∈ A, ∀ q ∈ Q, 1 ≤ a * q ∧ ¬ (2 ∣ a * q) := by
    intro a ha q hq
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have h2_lt : 2 ^ 1000 < x ^ 249 := by
      dsimp only [x]
      rw [← pow_mul]
      calc 2 ^ 1000 < 2 ^ (13 * 249) := Nat.pow_lt_pow_right (by norm_num) (by omega)
        _ ≤ u ^ (13 * 249) := Nat.pow_le_pow_left hu2 _
    have hr₁_gt2 : 2 < r₁ := by
      have hpow : x ^ 249 < r₁ ^ 1000 := (Finset.mem_filter.mp hr₁).2.2.1
      by_contra! hle
      have := Nat.pow_le_pow_left hle 1000
      omega
    have hr₂_gt2 : 2 < r₂ := by
      have hpow : x ^ 249 < r₂ ^ 1000 := (Finset.mem_filter.mp hr₂).2.2.1
      by_contra! hle
      have := Nat.pow_le_pow_left hle 1000
      omega
    have hq_gt2 : 2 < q := by
      have hqgt : u ^ 4 < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have : 2 ≤ u ^ 4 := by
        calc 2 ≤ 2 ^ 4 := by norm_num
          _ ≤ u ^ 4 := Nat.pow_le_pow_left hu2 4
      omega
    have hr₁_odd : r₁ % 2 = 1 := by rcases hr₁p.eq_two_or_odd with h | h <;> omega
    have hr₂_odd : r₂ % 2 = 1 := by rcases hr₂p.eq_two_or_odd with h | h <;> omega
    have hq_odd : q % 2 = 1 := by rcases hqp.eq_two_or_odd with h | h <;> omega
    refine ⟨Nat.mul_pos (Nat.mul_pos hr₁p.pos hr₂p.pos) hqp.pos, ?_⟩
    rw [Nat.dvd_iff_mod_eq_zero]
    simp [Nat.mul_mod, hr₁_odd, hr₂_odd, hq_odd]
  let E : ℕ → ℕ → ℕ → ℕ → ℝ := fun d₁ d₂ a q =>
    if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
      ((((Finset.Ioc (x / 2) x).filter
        (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
        - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
    else 0
  -- Step 1: Split target = S_full - S_sm
  have hsplit_sm :
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6 ∧ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0)) =
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q, if a * q ≤ x / 2 then E d₁ d₂ a q else 0) -
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if a * q ≤ x / 2 ∧ a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x ∧ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← mul_sub]
    congr 1
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    dsimp only [E]
    by_cases h1 : a * q ≤ x / 2
    · by_cases h2 : a * q * Nat.lcm d₁ d₂ * L ^ 6 ≤ x
      · have h2' : ¬ (x < a * q * Nat.lcm d₁ d₂ * L ^ 6) := by omega
        by_cases h3 : Nat.Coprime (Nat.lcm d₁ d₂) (a * q) <;> simp [h1, h2, h2', h3]
      · have h2' : x < a * q * Nat.lcm d₁ d₂ * L ^ 6 := by omega
        by_cases h3 : Nat.Coprime (Nat.lcm d₁ d₂) (a * q) <;> simp [h1, h2, h2', h3]
    · simp [h1]
  -- Step 2: Collapse S_full and apply Q(a * q) ≥ 1 / G
  have hswap_full :
      (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q, if a * q ≤ x / 2 then E d₁ d₂ a q else 0) =
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q := by
    have hpush : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
        lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q, (if a * q ≤ x / 2 then E d₁ d₂ a q else 0) =
        ∑ a ∈ A, ∑ q ∈ Q, if a * q ≤ x / 2 then lam d₁ * lam d₂ * E d₁ d₂ a q else 0 := by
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
      _ = ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2), ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q := by
          refine Finset.sum_congr rfl fun a _ => ?_
          symm
          rw [Finset.sum_filter]
          refine Finset.sum_congr rfl fun q _ => ?_
          by_cases hle : a * q ≤ x / 2 <;> simp [hle]
  have hfull_le :
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q) ≤
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)]),
            (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G)) := by
    refine Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun q hq => ?_
    have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
    have haq_pos : 1 ≤ a * q := (haq_props a ha q hqQ).1
    have hdecomp_inner :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * E d₁ d₂ a q =
        (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            lam d₁ * lam d₂ *
              (((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
          else 0) -
        (((x : ℝ) / 2) / ((a * q : ℕ) : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
            else 0) := by
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      dsimp only [E]
      split_ifs
      · push_cast; ring
      · ring
    rw [hdecomp_inner, sum_count_eq_sum_selberg_sq (x := x) (z := z) (M := a * q) lam]
    have hQge : (1 : ℝ) / G ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
          lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
        else 0 := selberg_quad_coprime_ge_inv_G hz1 haq_pos
    have hmul_ge : ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G) ≤
        (((x : ℝ) / 2) / ((a * q : ℕ) : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
            else 0) := by
      have h1' := mul_le_mul_of_nonneg_left hQge (by positivity : (0 : ℝ) ≤ ((x : ℝ) / 2) / ((a * q : ℕ) : ℝ))
      linarith [show (((x : ℝ) / 2) / ((a * q : ℕ) : ℝ)) * ((1 : ℝ) / G) =
        ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G) by ring]
    linarith
  -- Step 3: Split by parity of n and by modulus threshold x / L ^ 6
  have hparity_split :
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)]),
            (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) ≤
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n),
          (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2) +
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => x / L ^ 6 < a * q ∧ a * q ≤ x / 2),
        ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
          (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2) +
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) := by
    rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun a ha => ?_
    have hsplit_n : ∀ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)]),
          (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 =
        (∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n),
          (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2) +
        (∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
          (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2) := by
      intro q hq
      have hqQ : q ∈ Q := (Finset.mem_filter.mp hq).1
      have haq_odd : ¬ (2 ∣ a * q) := (haq_props a ha q hqQ).2
      have hcop2 : Nat.Coprime 2 (a * q) := Nat.prime_two.coprime_iff_not_dvd.mpr haq_odd
      have hunion : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)]) =
          (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n) ∪
          (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]) := by
        ext n
        simp only [Finset.mem_union, Finset.mem_filter]
        constructor
        · rintro ⟨hI, hmod⟩
          by_cases h2n : 2 ∣ n
          · exact Or.inl ⟨hI, hmod, h2n⟩
          · refine Or.inr ⟨hI, (Nat.modEq_and_modEq_iff_modEq_mul hcop2).mp ⟨?_, hmod⟩⟩
            have : n % 2 = 1 := by omega
            exact this
        · rintro (⟨hI, hmod, _⟩ | ⟨hI, hmod2⟩)
          · exact ⟨hI, hmod⟩
          · exact ⟨hI, hmod2.of_dvd (dvd_mul_left (a * q) 2)⟩
      have hdisj : Disjoint
          ((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n))
          ((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))])) := by
        rw [Finset.disjoint_left]
        intro n hn1 hn2
        have h2n : 2 ∣ n := (Finset.mem_filter.mp hn1).2.2
        have hmod2 : n ≡ 1 [MOD 2] := (Finset.mem_filter.mp hn2).2.of_dvd (dvd_mul_right 2 (a * q))
        have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
        have h1 : n % 2 = 1 := hmod2
        omega
      rw [hunion, Finset.sum_union hdisj]
      congr 1
      refine Finset.sum_congr rfl fun n hn => ?_
      have hmod2 : n ≡ 1 [MOD 2] := (Finset.mem_filter.mp hn).2.of_dvd (dvd_mul_right 2 (a * q))
      have hnot2n : ¬ (2 ∣ n) := by
        intro h2n
        have h0 : n % 2 = 0 := Nat.mod_eq_zero_of_dvd h2n
        have h1 : n % 2 = 1 := hmod2
        omega
      congr 1
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext d
      simp only [Sodd, Finset.mem_filter]
      constructor
      · rintro ⟨hdS, hdn⟩
        exact ⟨⟨hdS, fun h2d => hnot2n (h2d.trans hdn)⟩, hdn⟩
      · rintro ⟨⟨hdS, _⟩, hdn⟩
        exact ⟨hdS, hdn⟩
    have hsplit_q : Q.filter (fun q => a * q ≤ x / 2) =
        Q.filter (fun q => x / L ^ 6 < a * q ∧ a * q ≤ x / 2) ∪
        Q.filter (fun q => a * q ≤ x / L ^ 6) := by
      ext q
      simp only [Finset.mem_union, Finset.mem_filter]
      constructor
      · rintro ⟨hqQ, hle⟩
        by_cases hgt : x / L ^ 6 < a * q
        · exact Or.inl ⟨hqQ, hgt, hle⟩
        · exact Or.inr ⟨hqQ, by omega⟩
      · rintro (⟨hqQ, _, hle⟩ | ⟨hqQ, hle⟩)
        · exact ⟨hqQ, hle⟩
        · exact ⟨hqQ, hle.trans hxL6_le_half⟩
    have hdisj_q : Disjoint
        (Q.filter (fun q => x / L ^ 6 < a * q ∧ a * q ≤ x / 2))
        (Q.filter (fun q => a * q ≤ x / L ^ 6)) := by
      rw [Finset.disjoint_left]
      intro q hq1 hq2
      have h1 := (Finset.mem_filter.mp hq1).2.1
      have h2 := (Finset.mem_filter.mp hq2).2
      omega
    have hrew_a :
        (∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
          ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)]),
              (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2)
            - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) =
        (∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
          ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n),
            (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2) +
        (∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
          ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
              (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
            - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun q hq => ?_
      rw [hsplit_n q hq]
      ring
    rw [hrew_a]
    have hodd_le :
        (∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
          ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
              (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
            - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) ≤
        (∑ q ∈ Q.filter (fun q => x / L ^ 6 < a * q ∧ a * q ≤ x / 2),
          ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2) +
        (∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
              (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
            - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) := by
      rw [hsplit_q, Finset.sum_union hdisj_q]
      refine add_le_add ?_ le_rfl
      refine Finset.sum_le_sum fun q _ => ?_
      have hmt_nn : 0 ≤ ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G) := by positivity
      linarith
    linarith
  -- Step 4: Combine all four 1/4000 bounds
  have hb_sm := (neg_le_abs _).trans (hUsm u husm)
  have hb1 := hU₁ u hu₁
  have hb2 := hU₂ u hu₂
  have hb3 := hU₃ u hu₃
  change ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
      ∑ a ∈ A, ∑ q ∈ Q,
        (if a * q ≤ x / 2 ∧ x < a * q * Nat.lcm d₁ d₂ * L ^ 6 ∧ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
        else 0) ≤
    (1 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)
  rw [hsplit_sm, hswap_full]
  linarith

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
