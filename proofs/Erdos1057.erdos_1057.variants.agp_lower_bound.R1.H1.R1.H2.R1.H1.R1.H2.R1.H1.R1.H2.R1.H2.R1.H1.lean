import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Even-parity universal Selberg weight bound over `a * q ≤ x / 2`

We prove `H1` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1`.

For every `n ∈ (x / 2, x]`, unique prime factorization and the exponent bounds
`r > x^(249/1000)` and `q > u^4 = x^(4/13)` force at most one pair `(a, q) ∈ A × Q`
with `a * q ∣ n - 1` (since `3 * 249 / 1000 + 4 / 13 > 1` and `2 * 249 / 1000 + 8 / 13 > 1`).
Consequently, the even-parity sum over `a * q ≤ x / 2` is bounded by the full even-integer
mean-square Selberg sum `∑_{n ≤ x, 2 ∣ n} (∑_{d ∣ n} lam d)^2 ≤ 4 * x / (log z)^2 + z^2`,
which is `O(x / (log x)^2)` while the right-hand side is `Ω(x / log x)`.
-/

namespace OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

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

/-- Odd part of a squarefree natural number: removes a single factor of 2 if present. -/
private def oddPart (n : ℕ) : ℕ := if 2 ∣ n then n / 2 else n

private lemma oddPart_pos {n : ℕ} (hn : 0 < n) : 0 < oddPart n := by
  unfold oddPart
  split_ifs with h
  · exact Nat.div_pos (Nat.le_of_dvd hn h) (by norm_num)
  · exact hn

private lemma oddPart_dvd (n : ℕ) : oddPart n ∣ n := by
  unfold oddPart
  split_ifs with h
  · exact Nat.div_dvd_of_dvd h
  · exact dvd_refl n

private lemma oddPart_not_two_dvd {n : ℕ} (hsq : Squarefree n) : ¬ (2 ∣ oddPart n) := by
  unfold oddPart
  split_ifs with h
  · intro h2
    have h4 : 2 * 2 ∣ n := by
      have hmul := mul_dvd_mul_left 2 h2
      rwa [Nat.mul_div_cancel' h] at hmul
    have hu : IsUnit (2 : ℕ) := hsq 2 h4
    exact absurd (Nat.isUnit_iff.mp hu) (by norm_num)
  · exact h

private lemma lcm_two_eq_two_mul_lcm_oddPart {d₁ d₂ : ℕ}
    (hsq1 : Squarefree d₁) (hsq2 : Squarefree d₂) :
    Nat.lcm 2 (Nat.lcm d₁ d₂) = 2 * Nat.lcm (oddPart d₁) (oddPart d₂) := by
  set L' := Nat.lcm (oddPart d₁) (oddPart d₂)
  have hL'_odd : ¬ (2 ∣ L') := by
    intro h2L
    have hmul_dvd : 2 ∣ oddPart d₁ * oddPart d₂ := h2L.trans (by
      exact ⟨Nat.gcd (oddPart d₁) (oddPart d₂), by linarith [Nat.gcd_mul_lcm (oddPart d₁) (oddPart d₂)]⟩)
    rcases Nat.prime_two.dvd_mul.mp hmul_dvd with ha | hb
    · exact oddPart_not_two_dvd hsq1 ha
    · exact oddPart_not_two_dvd hsq2 hb
  have hcop : Nat.Coprime 2 L' := Nat.prime_two.coprime_iff_not_dvd.mpr hL'_odd
  have hdvd_left : Nat.lcm 2 (Nat.lcm d₁ d₂) ∣ 2 * L' := by
    refine Nat.lcm_dvd (dvd_mul_right 2 L') (Nat.lcm_dvd ?_ ?_)
    · by_cases h2d : 2 ∣ d₁
      · have heq : d₁ = 2 * (d₁ / 2) := (Nat.mul_div_cancel' h2d).symm
        rw [heq]
        refine mul_dvd_mul_left 2 ?_
        have : oddPart d₁ = d₁ / 2 := by simp [oddPart, h2d]
        rw [← this]
        exact Nat.dvd_lcm_left _ _
      · have : oddPart d₁ = d₁ := by simp [oddPart, h2d]
        rw [← this]
        exact (Nat.dvd_lcm_left _ _).trans (dvd_mul_left L' 2)
    · by_cases h2d : 2 ∣ d₂
      · have heq : d₂ = 2 * (d₂ / 2) := (Nat.mul_div_cancel' h2d).symm
        rw [heq]
        refine mul_dvd_mul_left 2 ?_
        have : oddPart d₂ = d₂ / 2 := by simp [oddPart, h2d]
        rw [← this]
        exact Nat.dvd_lcm_right _ _
      · have : oddPart d₂ = d₂ := by simp [oddPart, h2d]
        rw [← this]
        exact (Nat.dvd_lcm_right _ _).trans (dvd_mul_left L' 2)
  have hdvd_right : 2 * L' ∣ Nat.lcm 2 (Nat.lcm d₁ d₂) := by
    refine hcop.mul_dvd_of_dvd_of_dvd (Nat.dvd_lcm_left _ _) ?_
    refine Nat.lcm_dvd ?_ ?_
    · exact (oddPart_dvd d₁).trans ((Nat.dvd_lcm_left d₁ d₂).trans (Nat.dvd_lcm_right 2 _))
    · exact (oddPart_dvd d₂).trans ((Nat.dvd_lcm_right d₁ d₂).trans (Nat.dvd_lcm_right 2 _))
  exact Nat.dvd_antisymm hdvd_left hdvd_right

/-- Mobius inversion identity for the universal Selberg weights. -/
private lemma selberg_mobius_inv {z : ℕ} :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∀ r ∈ S, ∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ) =
      ((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)) := by
  intro S G lam r hr
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2
  let u (t : ℕ) : ℝ := ((μ t : ℤ) : ℝ) / (G * (Nat.totient t : ℝ))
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
        apply Finset.sum_eq_zero
        intro m _
        have : ¬ (r ∣ m ∧ m ∣ t) := fun h => hrt (h.1.trans h.2)
        simp [this]
    rw [hL, hR, Finset.sum_comm]
  rw [hswap]
  have hcollapse : ∀ t ∈ S.filter (fun t => r ∣ t),
      (∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ)) * u t =
      if t = r then u r else 0 := by
    intro t ht
    obtain ⟨htS, hrt⟩ := Finset.mem_filter.mp ht
    have hr_pos := hS_pos r hr
    have ht_pos := hS_pos t htS
    set q := t / r
    have hq_pos : 0 < q := Nat.div_pos (Nat.le_of_dvd ht_pos hrt) hr_pos
    have hbij : ∑ m ∈ S.filter (fun m => r ∣ m ∧ m ∣ t), ((μ (t / m) : ℤ) : ℝ) =
        ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) := by
      refine Finset.sum_nbij (fun m => t / m) ?_ ?_ ?_ ?_
      · intro m hm
        obtain ⟨hmS, hrm, hmt⟩ := Finset.mem_filter.mp hm
        refine Nat.mem_divisors.mpr ⟨?_, hq_pos.ne'⟩
        obtain ⟨a, rfl⟩ := hrm
        obtain ⟨b, hb⟩ := hmt
        have hqeq : q = a * b := by
          have : r * (a * b) = t := by linarith
          dsimp only [q]
          rw [← this, Nat.mul_div_cancel_left _ hr_pos]
        have htm : t / (r * a) = b := by
          have : r * a * b = t := hb.symm
          rw [← this, Nat.mul_div_cancel_left _ (hS_pos (r * a) hmS)]
        rw [hqeq, htm]
        exact dvd_mul_left b a
      · intro m₁ hm₁ m₂ hm₂ heq
        dsimp only at heq
        have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₁).2.2
        have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hm₂).2.2
        have hd_pos : 0 < t / m₁ := Nat.div_pos (Nat.le_of_dvd ht_pos (Finset.mem_filter.mp hm₁).2.2)
          (hS_pos m₁ (Finset.mem_filter.mp hm₁).1)
        rw [heq] at h1
        exact Nat.eq_of_mul_eq_mul_right (by rwa [← heq]) (h1.trans h2.symm)
      · intro k hk
        have hkq : k ∣ q := Nat.dvd_of_mem_divisors hk
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos hkq hq_pos
        have hkt : k ∣ t := hkq.trans (Nat.div_dvd_of_dvd hrt)
        refine ⟨t / k, ?_, Nat.div_div_self hkt ht_pos.ne'⟩
        have htk_dvd : t / k ∣ t := Nat.div_dvd_of_dvd hkt
        have htk_pos : 0 < t / k := Nat.div_pos (Nat.le_of_dvd ht_pos hkt) hk_pos
        have htk_le : t / k ≤ z := (Nat.le_of_dvd ht_pos htk_dvd).trans (hS_le t htS)
        have htk_sq : Squarefree (t / k) := (hS_sq t htS).squarefree_of_dvd htk_dvd
        have hr_dvd_tk : r ∣ t / k := by
          obtain ⟨c, hc⟩ := hkq
          refine ⟨c, ?_⟩
          have h1 : t = r * (k * c) := by
            have := Nat.mul_div_cancel' hrt
            rw [← this]; change r * q = r * (k * c); rw [hc]
          have h2 : k * (r * c) = t := by linarith
          rw [← h2, Nat.mul_div_cancel_left _ hk_pos]
        exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
          ⟨Finset.mem_Icc.mpr ⟨htk_pos, htk_le⟩, htk_sq⟩, hr_dvd_tk, htk_dvd⟩
      · intro _ _; rfl
    rw [hbij]
    have hmz : ∑ k ∈ q.divisors, (μ k : ℤ) = if q = 1 then 1 else 0 := by
      have h1 := congr_arg (fun f : ArithmeticFunction ℤ => f q) moebius_mul_coe_zeta
      rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
      have h2 : ∑ x ∈ q.divisorsAntidiagonal, μ x.1 * (ζ : ArithmeticFunction ℤ) x.2 =
          ∑ k ∈ q.divisors, μ k := by
        rw [Nat.sum_divisorsAntidiagonal (fun a b => μ a * (ζ : ArithmeticFunction ℤ) b)]
        refine Finset.sum_congr rfl fun k hk => ?_
        have hne : q / k ≠ 0 := (Nat.div_pos (Nat.le_of_dvd hq_pos (Nat.dvd_of_mem_divisors hk))
          (Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hq_pos)).ne'
        simp [ArithmeticFunction.zeta_apply, hne]
      rw [← h2]
      exact h1
    have hmz_r : ∑ k ∈ q.divisors, ((μ k : ℤ) : ℝ) = if q = 1 then 1 else 0 := by
      rw [← Int.cast_sum, hmz]
      split_ifs <;> simp
    rw [hmz_r]
    have hq1_iff : q = 1 ↔ t = r := by
      constructor
      · intro hq1
        have := Nat.mul_div_cancel' hrt
        change r * q = t at this
        rw [hq1, mul_one] at this
        exact this.symm
      · rintro rfl
        exact Nat.div_self hr_pos
    by_cases htr : t = r
    · rw [if_pos (hq1_iff.mpr htr), if_pos htr, one_mul, htr]
    · rw [if_neg (fun h => htr (hq1_iff.mp h)), if_neg htr, zero_mul]
  rw [Finset.sum_congr rfl hcollapse, Finset.sum_ite_eq']
  have hmem : r ∈ S.filter (fun t => r ∣ t) := Finset.mem_filter.mpr ⟨hr, dvd_refl r⟩
  simp [hmem, u]

/-- Exact identity for the even-restricted universal Selberg quadratic form: all odd `r ≤ z / 2`
cancel identically via `f(r) + f(2r) = 0`, leaving only the upper tail `z / 2 < r ≤ z`. -/
private lemma selberg_even_quad_identity {z : ℕ} (hz : 1 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ) =
      (1 / (2 * G ^ 2)) *
        ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (1 : ℝ) / (Nat.totient r : ℝ) := by
  intro S G lam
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
  let Sodd : Finset ℕ := S.filter (fun r => ¬ (2 ∣ r))
  have hdvd_oddPart_iff : ∀ {r d : ℕ}, ¬ (2 ∣ r) → (r ∣ oddPart d ↔ r ∣ d) := by
    intro r d hr_odd
    unfold oddPart
    split_ifs with h2d
    · have hcop : Nat.Coprime r 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr hr_odd).symm
      constructor
      · intro h; exact h.trans (Nat.div_dvd_of_dvd h2d)
      · intro h
        have h' : r ∣ 2 * (d / 2) := by rwa [Nat.mul_div_cancel' h2d]
        exact hcop.dvd_of_dvd_mul_left h'
    · rfl
  have hexpand : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ) =
      (1 / 2 : ℝ) * ∑ r ∈ Sodd, (Nat.totient r : ℝ) *
        (∑ d ∈ S.filter (fun d => r ∣ d), lam d / (oddPart d : ℝ)) ^ 2 := by
    have hstep1 : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ r ∈ Sodd,
          if r ∣ d₁ ∧ r ∣ d₂ then
            (1 / 2 : ℝ) * (Nat.totient r : ℝ) * (lam d₁ / (oddPart d₁ : ℝ)) * (lam d₂ / (oddPart d₂ : ℝ))
          else 0 := by
      refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
      have hpos1 := hS_pos d₁ hd₁
      have hpos2 := hS_pos d₂ hd₂
      have hsq1 := hS_sq d₁ hd₁
      have hsq2 := hS_sq d₂ hd₂
      have hlcm_eq := lcm_two_eq_two_mul_lcm_oddPart hsq1 hsq2
      rw [hlcm_eq, Nat.cast_mul, Nat.cast_ofNat]
      have htot := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.lcm_inv_eq_sum_totient
        (oddPart_pos hpos1) (oddPart_pos hpos2)
      have hdiv_eq : (Nat.gcd (oddPart d₁) (oddPart d₂)).divisors =
          Sodd.filter (fun r => r ∣ d₁ ∧ r ∣ d₂) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, Sodd]
        constructor
        · rintro ⟨⟨hr1, hr2⟩, _⟩
          have hr_odd : ¬ (2 ∣ r) := fun h2r => oddPart_not_two_dvd hsq1 (h2r.trans hr1)
          have hr_dvd1 : r ∣ d₁ := (hdvd_oddPart_iff hr_odd).mp hr1
          have hr_dvd2 : r ∣ d₂ := (hdvd_oddPart_iff hr_odd).mp hr2
          have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr_dvd1 hpos1
          have hr_le : r ≤ z := (Nat.le_of_dvd hpos1 hr_dvd1).trans (hS_le d₁ hd₁)
          have hr_sq : Squarefree r := hsq1.squarefree_of_dvd hr_dvd1
          exact ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos, hr_le⟩, hr_sq⟩, hr_odd⟩,
            hr_dvd1, hr_dvd2⟩
        · rintro ⟨⟨_, hr_odd⟩, hr1, hr2⟩
          exact ⟨⟨(hdvd_oddPart_iff hr_odd).mpr hr1, (hdvd_oddPart_iff hr_odd).mpr hr2⟩,
            (Nat.gcd_pos_of_pos_left _ (oddPart_pos hpos1)).ne'⟩
      calc lam d₁ * lam d₂ / (2 * (Nat.lcm (oddPart d₁) (oddPart d₂) : ℝ))
          = (1 / 2 : ℝ) * (lam d₁ * lam d₂) * ((1 : ℝ) / (Nat.lcm (oddPart d₁) (oddPart d₂) : ℝ)) := by ring
        _ = (1 / 2 : ℝ) * (lam d₁ * lam d₂) *
            ∑ r ∈ (Nat.gcd (oddPart d₁) (oddPart d₂)).divisors,
              (Nat.totient r : ℝ) / ((oddPart d₁ : ℝ) * (oddPart d₂ : ℝ)) := by rw [htot]
        _ = ∑ r ∈ Sodd.filter (fun r => r ∣ d₁ ∧ r ∣ d₂),
            (1 / 2 : ℝ) * (lam d₁ * lam d₂) *
              ((Nat.totient r : ℝ) / ((oddPart d₁ : ℝ) * (oddPart d₂ : ℝ))) := by
            rw [hdiv_eq, Finset.mul_sum]
        _ = ∑ r ∈ Sodd, if r ∣ d₁ ∧ r ∣ d₂ then
              (1 / 2 : ℝ) * (Nat.totient r : ℝ) * (lam d₁ / (oddPart d₁ : ℝ)) * (lam d₂ / (oddPart d₂ : ℝ))
            else 0 := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun r _ => ?_
            split_ifs <;> ring
    rw [hstep1]
    have hswap : ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ r ∈ Sodd,
        (if r ∣ d₁ ∧ r ∣ d₂ then
          (1 / 2 : ℝ) * (Nat.totient r : ℝ) * (lam d₁ / (oddPart d₁ : ℝ)) * (lam d₂ / (oddPart d₂ : ℝ))
        else 0) =
        ∑ r ∈ Sodd, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
        (if r ∣ d₁ ∧ r ∣ d₂ then
          (1 / 2 : ℝ) * (Nat.totient r : ℝ) * (lam d₁ / (oddPart d₁ : ℝ)) * (lam d₂ / (oddPart d₂ : ℝ))
        else 0) := by
      calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ r ∈ Sodd, _
          = ∑ d₁ ∈ S, ∑ r ∈ Sodd, ∑ d₂ ∈ S, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ r ∈ Sodd, ∑ d₁ ∈ S, ∑ d₂ ∈ S, _ := Finset.sum_comm
    rw [hswap, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    rw [sq, Finset.sum_mul, Finset.mul_sum]
    simp_rw [Finset.mul_sum, Finset.sum_filter]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    by_cases hr1 : r ∣ d₁
    · simp only [hr1, true_and, ↓reduceIte]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs <;> ring
    · simp only [hr1, false_and, ↓reduceIte, Finset.sum_const_zero]
  rw [hexpand]
  have hmob := selberg_mobius_inv (z := z)
  have hinner_eval : ∀ r ∈ Sodd,
      ∑ d ∈ S.filter (fun d => r ∣ d), lam d / (oddPart d : ℝ) =
        if z < 2 * r then ((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)) else 0 := by
    intro r hr
    obtain ⟨hrS, hr_odd⟩ := Finset.mem_filter.mp hr
    have hcop2r : Nat.Coprime 2 r := Nat.prime_two.coprime_iff_not_dvd.mpr hr_odd
    have hsplit_oddPart : ∑ d ∈ S.filter (fun d => r ∣ d), lam d / (oddPart d : ℝ) =
        (∑ d ∈ S.filter (fun d => r ∣ d), lam d / (d : ℝ)) +
        (∑ d ∈ S.filter (fun d => 2 * r ∣ d), lam d / (d : ℝ)) := by
      have hterm : ∀ d ∈ S.filter (fun d => r ∣ d),
          lam d / (oddPart d : ℝ) =
            lam d / (d : ℝ) + if 2 * r ∣ d then lam d / (d : ℝ) else 0 := by
        intro d hd
        obtain ⟨hdS, hrd⟩ := Finset.mem_filter.mp hd
        have hd_pos : 0 < d := hS_pos d hdS
        unfold oddPart
        by_cases h2d : 2 ∣ d
        · have h2rd : 2 * r ∣ d := hcop2r.mul_dvd_of_dvd_of_dvd h2d hrd
          rw [if_pos h2d, if_pos h2rd]
          have hd_eq : (d : ℝ) = 2 * ((d / 2 : ℕ) : ℝ) := by
            have := (Nat.mul_div_cancel' h2d).symm
            exact_mod_cast this
          have hd2_ne : ((d / 2 : ℕ) : ℝ) ≠ 0 := by
            exact_mod_cast (Nat.div_pos (Nat.le_of_dvd hd_pos h2d) (by norm_num)).ne'
          rw [hd_eq]
          field_simp
          ring
        · have hn2rd : ¬ (2 * r ∣ d) := fun h => h2d ((dvd_mul_right 2 r).trans h)
          rw [if_neg h2d, if_neg hn2rd, add_zero]
      rw [Finset.sum_congr rfl hterm, Finset.sum_add_distrib]
      congr 1
      rw [← Finset.sum_filter, Finset.filter_filter]
      congr 1
      ext d
      simp only [Finset.mem_filter]
      constructor
      · rintro ⟨hdS, _, h2rd⟩; exact ⟨hdS, h2rd⟩
      · rintro ⟨hdS, h2rd⟩; exact ⟨hdS, (dvd_mul_left r 2).trans h2rd, h2rd⟩
    rw [hsplit_oddPart, hmob r hrS]
    by_cases h2r_gt : z < 2 * r
    · rw [if_pos h2r_gt]
      have hempty : S.filter (fun d => 2 * r ∣ d) = ∅ := by
        rw [Finset.filter_eq_empty_iff]
        intro d hd h2rd
        have hd_pos := hS_pos d hd
        have hd_le := hS_le d hd
        have := Nat.le_of_dvd hd_pos h2rd
        omega
      rw [hempty, Finset.sum_empty, add_zero]
    · rw [if_neg h2r_gt]
      have h2r_le : 2 * r ≤ z := by omega
      have h2r_pos : 0 < 2 * r := Nat.mul_pos (by norm_num) (hS_pos r hrS)
      have h2r_sq : Squarefree (2 * r) :=
        (Nat.squarefree_mul hcop2r).mpr ⟨Nat.prime_two.squarefree, hS_sq r hrS⟩
      have h2rS : 2 * r ∈ S :=
        Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨h2r_pos, h2r_le⟩, h2r_sq⟩
      rw [hmob (2 * r) h2rS]
      have hmu2r : μ (2 * r) = -μ r := by
        rw [isMultiplicative_moebius.map_mul_of_coprime hcop2r,
          ArithmeticFunction.moebius_apply_prime Nat.prime_two]
        ring
      have hphi2r : Nat.totient (2 * r) = Nat.totient r := by
        rw [Nat.totient_mul hcop2r, Nat.totient_prime Nat.prime_two]
        simp
      rw [hmu2r, hphi2r, Int.cast_neg]
      ring
  have hsum_eval : ∑ r ∈ Sodd, (Nat.totient r : ℝ) *
        (∑ d ∈ S.filter (fun d => r ∣ d), lam d / (oddPart d : ℝ)) ^ 2 =
      (1 / G ^ 2) * ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r),
        (1 : ℝ) / (Nat.totient r : ℝ) := by
    have hfilt_eq : S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r) = Sodd.filter (fun r => z < 2 * r) := by
      ext r; simp [Sodd, and_assoc]
    rw [hfilt_eq, Finset.mul_sum]
    conv_rhs => rw [Finset.sum_filter]
    refine Finset.sum_congr rfl fun r hr => ?_
    rw [hinner_eval r hr]
    obtain ⟨hrS, _⟩ := Finset.mem_filter.mp hr
    by_cases h2r : z < 2 * r
    · rw [if_pos h2r, if_pos h2r]
      have hmu_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by
        have := moebius_sq_eq_one_of_sqf (hS_sq r hrS)
        exact_mod_cast this
      have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := by
        exact_mod_cast (Nat.totient_pos.mpr (hS_pos r hrS)).ne'
      have hG_ne : G ≠ 0 := hG_pos.ne'
      field_simp
      rw [hmu_sq]
    · rw [if_neg h2r, if_neg h2r]
      ring
  rw [hsum_eval]
  ring

/-- Elementary telescoping bound `∑_{k=1}^z 1 / k^2 ≤ 2 - 1 / z`. -/
private lemma sum_inv_sq_le_two_sub {z : ℕ} (hz : 1 ≤ z) :
    ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 - 1 / (z : ℝ) := by
  induction z with
  | zero => omega
  | succ m ih =>
    rcases m with _ | m'
    · simp; norm_num
    · have hm : 1 ≤ m' + 1 := by omega
      have hIcc : Finset.Icc 1 (m' + 2) = insert (m' + 2) (Finset.Icc 1 (m' + 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnotmem : m' + 2 ∉ Finset.Icc 1 (m' + 1) := by simp
      rw [hIcc, Finset.sum_insert hnotmem]
      have h1 : (0 : ℝ) < ((m' + 1 : ℕ) : ℝ) := by positivity
      have h2 : (0 : ℝ) < ((m' + 2 : ℕ) : ℝ) := by positivity
      have hstep : (1 : ℝ) / (((m' + 2 : ℕ) : ℝ) ^ 2) ≤
          1 / ((m' + 1 : ℕ) : ℝ) - 1 / ((m' + 2 : ℕ) : ℝ) := by
        have hdiff : 1 / ((m' + 1 : ℕ) : ℝ) - 1 / ((m' + 2 : ℕ) : ℝ) =
            1 / (((m' + 1 : ℕ) : ℝ) * ((m' + 2 : ℕ) : ℝ)) := by
          push_cast; field_simp; ring
        rw [hdiff]
        refine one_div_le_one_div_of_le (by positivity) ?_
        have hle : ((m' + 1 : ℕ) : ℝ) ≤ ((m' + 2 : ℕ) : ℝ) := by exact_mod_cast (show m' + 1 ≤ m' + 2 by omega)
        nlinarith
      linarith [ih hm]

/-- Upper tail bound on `∑_{z/2 < r ≤ z, r sqf odd} 1 / φ(r) ≤ 8`. -/
private lemma tail_inv_totient_le_eight {z : ℕ} (hz : 1 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (1 : ℝ) / (Nat.totient r : ℝ) ≤ 8 := by
  intro S
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_le : ∀ m ∈ S, m ≤ z := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).2
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2
  have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast hz
  have hstep1 : ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (1 : ℝ) / (Nat.totient r : ℝ) ≤
      (2 / (z : ℝ)) * ∑ r ∈ S, (r : ℝ) / (Nat.totient r : ℝ) := by
    have h1 : ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (1 : ℝ) / (Nat.totient r : ℝ) ≤
        ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (2 / (z : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by
      refine Finset.sum_le_sum fun r hr => ?_
      have h2r : (z : ℝ) ≤ 2 * (r : ℝ) := by
        exact_mod_cast (Finset.mem_filter.mp hr).2.2.le
      have hphi_pos : (0 : ℝ) < (Nat.totient r : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr (hS_pos r (Finset.mem_filter.mp hr).1)
      have hmul : (1 : ℝ) ≤ (2 / (z : ℝ)) * (r : ℝ) := by
        rw [div_mul_eq_mul_div, one_le_div hz_pos]
        linarith
      calc (1 : ℝ) / (Nat.totient r : ℝ)
          = 1 * ((1 : ℝ) / (Nat.totient r : ℝ)) := by ring
        _ ≤ ((2 / (z : ℝ)) * (r : ℝ)) * ((1 : ℝ) / (Nat.totient r : ℝ)) :=
            mul_le_mul_of_nonneg_right hmul (by positivity)
        _ = (2 / (z : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) := by ring
    have h2 : ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (2 / (z : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) ≤
        ∑ r ∈ S, (2 / (z : ℝ)) * ((r : ℝ) / (Nat.totient r : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ => by positivity
    rw [Finset.mul_sum]
    exact h1.trans h2
  have hstep2 : (2 / (z : ℝ)) * ∑ r ∈ S, (r : ℝ) / (Nat.totient r : ℝ) ≤
      2 * ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) := by
    have hexp : ∑ r ∈ S, (r : ℝ) / (Nat.totient r : ℝ) =
        ∑ d ∈ S, (1 : ℝ) / (Nat.totient d : ℝ) * (((S.filter (fun r => d ∣ r)).card : ℝ)) := by
      have h1 : ∑ r ∈ S, (r : ℝ) / (Nat.totient r : ℝ) =
          ∑ r ∈ S, ∑ d ∈ S, if d ∣ r then (1 : ℝ) / (Nat.totient d : ℝ) else 0 := by
        refine Finset.sum_congr rfl fun r hr => ?_
        rw [← OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree (hS_sq r hr)]
        have hdiv : r.divisors = S.filter (fun d => d ∣ r) := by
          ext d
          simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc, S]
          constructor
          · rintro ⟨hdr, _⟩
            exact ⟨⟨⟨Nat.pos_of_dvd_of_pos hdr (hS_pos r hr),
              (Nat.le_of_dvd (hS_pos r hr) hdr).trans (hS_le r hr)⟩,
              (hS_sq r hr).squarefree_of_dvd hdr⟩, hdr⟩
          · rintro ⟨_, hdr⟩
            exact ⟨hdr, (hS_pos r hr).ne'⟩
        rw [hdiv, Finset.sum_filter]
      rw [h1, Finset.sum_comm]
      refine Finset.sum_congr rfl fun d _ => ?_
      rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    rw [hexp, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun d hd => ?_
    have hd_pos : 0 < d := hS_pos d hd
    have hcard_le : ((S.filter (fun r => d ∣ r)).card : ℝ) ≤ (z : ℝ) / (d : ℝ) := by
      have hsub : S.filter (fun r => d ∣ r) ⊆ (Finset.Icc 1 (z / d)).image (fun m => d * m) := by
        intro r hr
        obtain ⟨hrS, hdr⟩ := Finset.mem_filter.mp hr
        obtain ⟨m, rfl⟩ := hdr
        refine Finset.mem_image.mpr ⟨m, Finset.mem_Icc.mpr ⟨?_, ?_⟩, rfl⟩
        · exact Nat.pos_of_mul_pos_left (hS_pos (d * m) hrS)
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hS_le (d * m) hrS)
      have hc1 : (S.filter (fun r => d ∣ r)).card ≤ z / d := by
        calc (S.filter (fun r => d ∣ r)).card
            ≤ ((Finset.Icc 1 (z / d)).image (fun m => d * m)).card := Finset.card_le_card hsub
          _ ≤ (Finset.Icc 1 (z / d)).card := Finset.card_image_le
          _ = z / d := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact (show ((S.filter (fun r => d ∣ r)).card : ℝ) ≤ ((z / d : ℕ) : ℝ) by exact_mod_cast hc1).trans
        Nat.cast_div_le
    calc (2 / (z : ℝ)) * ((1 : ℝ) / (Nat.totient d : ℝ) * ((S.filter (fun r => d ∣ r)).card : ℝ))
        ≤ (2 / (z : ℝ)) * ((1 : ℝ) / (Nat.totient d : ℝ) * ((z : ℝ) / (d : ℝ))) := by
          refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcard_le (by positivity)) (by positivity)
      _ = 2 * ((1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ))) := by
          have hz_ne : (z : ℝ) ≠ 0 := hz_pos.ne'
          field_simp
  have hstep3 : ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
      (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2)) ^ 2 := by
    have h1 : ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
        ∑ d ∈ Finset.Icc 1 z, ∑ k ∈ d.divisors, (1 : ℝ) / ((d : ℝ) ^ 2) := by
      have hterm : ∀ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤
          ∑ k ∈ d.divisors, (1 : ℝ) / ((d : ℝ) ^ 2) := by
        intro d hd
        have hd_pos : 0 < d := hS_pos d hd
        have hd_ne : (d : ℝ) ≠ 0 := by exact_mod_cast hd_pos.ne'
        have heq : (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) =
            (1 / (d : ℝ) ^ 2) * ((d : ℝ) / (Nat.totient d : ℝ)) := by field_simp
        rw [heq, ← OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.sum_inv_totient_divisors_of_squarefree (hS_sq d hd),
          Finset.mul_sum]
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_pos : 0 < k := Nat.pos_of_dvd_of_pos (Nat.dvd_of_mem_divisors hk) hd_pos
        have hphi1 : (1 : ℝ) ≤ (Nat.totient k : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hk_pos
        have hinv1 : (1 : ℝ) / (Nat.totient k : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        calc (1 / (d : ℝ) ^ 2) * ((1 : ℝ) / (Nat.totient k : ℝ))
            ≤ (1 / (d : ℝ) ^ 2) * 1 := mul_le_mul_of_nonneg_left hinv1 (by positivity)
          _ = 1 / (d : ℝ) ^ 2 := mul_one _
      exact (Finset.sum_le_sum hterm).trans
        (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
          Finset.sum_nonneg fun _ _ => by positivity)
    have h2 : ∑ d ∈ Finset.Icc 1 z, ∑ k ∈ d.divisors, (1 : ℝ) / ((d : ℝ) ^ 2) ≤
        (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2)) ^ 2 := by
      have hswap : ∑ d ∈ Finset.Icc 1 z, ∑ k ∈ d.divisors, (1 : ℝ) / ((d : ℝ) ^ 2) =
          ∑ k ∈ Finset.Icc 1 z, ∑ d ∈ (Finset.Icc 1 z).filter (fun d => k ∣ d), (1 : ℝ) / ((d : ℝ) ^ 2) := by
        have hL : ∑ d ∈ Finset.Icc 1 z, ∑ k ∈ d.divisors, (1 : ℝ) / ((d : ℝ) ^ 2) =
            ∑ d ∈ Finset.Icc 1 z, ∑ k ∈ Finset.Icc 1 z, if k ∣ d then (1 : ℝ) / ((d : ℝ) ^ 2) else 0 := by
          refine Finset.sum_congr rfl fun d hd => ?_
          have hd_pos : 0 < d := (Finset.mem_Icc.mp hd).1
          have hd_le : d ≤ z := (Finset.mem_Icc.mp hd).2
          have hdiv : d.divisors = (Finset.Icc 1 z).filter (fun k => k ∣ d) := by
            ext k
            simp only [Nat.mem_divisors, Finset.mem_filter, Finset.mem_Icc]
            constructor
            · rintro ⟨hkd, _⟩
              exact ⟨⟨Nat.pos_of_dvd_of_pos hkd hd_pos, (Nat.le_of_dvd hd_pos hkd).trans hd_le⟩, hkd⟩
            · rintro ⟨_, hkd⟩
              exact ⟨hkd, hd_pos.ne'⟩
          rw [hdiv, Finset.sum_filter]
        rw [hL, Finset.sum_comm]
        refine Finset.sum_congr rfl fun k _ => (Finset.sum_filter _ _).symm
      rw [hswap, sq, Finset.sum_mul]
      refine Finset.sum_le_sum fun k hk => ?_
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hk).1
      rw [Finset.mul_sum]
      have hbij : ∑ d ∈ (Finset.Icc 1 z).filter (fun d => k ∣ d), (1 : ℝ) / ((d : ℝ) ^ 2) =
          ∑ m ∈ (Finset.Icc 1 (z / k)), (1 : ℝ) / ((k : ℝ) ^ 2) * ((1 : ℝ) / ((m : ℝ) ^ 2)) := by
        refine Finset.sum_nbij (fun d => d / k) ?_ ?_ ?_ ?_
        · intro d hd
          obtain ⟨hdIcc, hkd⟩ := Finset.mem_filter.mp hd
          obtain ⟨hd1, hdz⟩ := Finset.mem_Icc.mp hdIcc
          exact Finset.mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hd1 hkd) hk_pos, Nat.div_le_div_right hdz⟩
        · intro d₁ hd₁ d₂ hd₂ heq
          dsimp only at heq
          have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₁).2
          have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hd₂).2
          rw [heq] at h1
          exact h1.symm.trans h2
        · intro m hm
          obtain ⟨hm1, hmz⟩ := Finset.mem_Icc.mp hm
          have hkm_le : k * m ≤ z := by
            have := (Nat.le_div_iff_mul_le hk_pos).mp hmz
            linarith
          refine ⟨k * m, Finset.mem_filter.mpr
            ⟨Finset.mem_Icc.mpr ⟨Nat.mul_pos hk_pos hm1, hkm_le⟩, dvd_mul_right k m⟩,
            Nat.mul_div_cancel_left m hk_pos⟩
        · intro d hd
          have hkd := (Finset.mem_filter.mp hd).2
          have hdeq : (d : ℝ) = (k : ℝ) * ((d / k : ℕ) : ℝ) := by
            have := (Nat.mul_div_cancel' hkd).symm
            exact_mod_cast this
          rw [hdeq]
          ring
      rw [hbij]
      refine Finset.sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => by positivity
      intro m hm
      obtain ⟨hm1, hmz⟩ := Finset.mem_Icc.mp hm
      exact Finset.mem_Icc.mpr ⟨hm1, hmz.trans (Nat.div_le_self z k)⟩
    exact h1.trans h2
  have hsq2 : (∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2)) ^ 2 ≤ 4 := by
    have hsum_le : ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2) ≤ 2 := by
      have := sum_inv_sq_le_two_sub hz
      have hpos : (0 : ℝ) < 1 / (z : ℝ) := by positivity
      linarith
    have hnn : 0 ≤ ∑ k ∈ Finset.Icc 1 z, (1 : ℝ) / ((k : ℝ) ^ 2) :=
      Finset.sum_nonneg fun _ _ => by positivity
    nlinarith
  have h2_le : 2 * ∑ d ∈ S, (1 : ℝ) / ((d : ℝ) * (Nat.totient d : ℝ)) ≤ 8 := by
    linarith [hstep3.trans hsq2]
  exact hstep1.trans (hstep2.trans h2_le)

/-- Mean-square bound on the universal Selberg sieve weight over all even `n ≤ x`. -/
private lemma sum_even_selberg_sq_le {x z : ℕ} (hz : 2 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n),
      (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 ≤
      4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2 + (z : ℝ) ^ 2 := by
  intro S G lam
  have hz1 : 1 ≤ z := by omega
  have hS_pos : ∀ m ∈ S, 0 < m := fun m hm => (Finset.mem_Icc.mp (Finset.mem_filter.mp hm).1).1
  have hS_sq : ∀ m ∈ S, Squarefree m := fun m hm => (Finset.mem_filter.mp hm).2
  have hG_ge_log : Real.log (z : ℝ) ≤ G := by
    have h := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.selberg_G_lower_bound
      (d := 1) le_rfl hz1
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    have heq : (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m 1) = S := by
      ext m; simp [S]
    rwa [heq] at h
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  have hG_pos : 0 < G := lt_of_lt_of_le hlogz_pos hG_ge_log
  have hexpand : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n),
        (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ((x / Nat.lcm 2 (Nat.lcm d₁ d₂) : ℕ) : ℝ) := by
    have h1 : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n),
          (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 =
        ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n), ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      refine Finset.sum_congr rfl fun n _ => ?_
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ n
      · simp only [h1, true_and, ↓reduceIte]
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [h1]
    have hswap : ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n), ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          (if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0) =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n),
          if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      calc ∑ n ∈ _, ∑ d₁ ∈ S, ∑ d₂ ∈ S, _
          = ∑ d₁ ∈ S, ∑ n ∈ _, ∑ d₂ ∈ S, _ := Finset.sum_comm
        _ = ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ n ∈ _, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    refine Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => ?_
    set M := Nat.lcm 2 (Nat.lcm d₁ d₂)
    have hM_pos : 0 < M := Nat.lcm_pos (by norm_num) (Nat.lcm_pos (hS_pos d₁ hd₁) (hS_pos d₂ hd₂))
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    congr 1
    have hfilt_eq : ((Finset.Icc 1 x).filter (fun n => 2 ∣ n)).filter (fun n => d₁ ∣ n ∧ d₂ ∣ n) =
        (Finset.Icc 1 (x / M)).image (fun k => M * k) := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_image]
      constructor
      · rintro ⟨⟨⟨hn1, hnx⟩, h2n⟩, hd1n, hd2n⟩
        have hMn : M ∣ n := Nat.lcm_dvd h2n (Nat.lcm_dvd hd1n hd2n)
        obtain ⟨k, rfl⟩ := hMn
        refine ⟨k, ⟨Nat.pos_of_mul_pos_left hn1, (Nat.le_div_iff_mul_le hM_pos).mpr (by rw [mul_comm]; exact hnx)⟩, rfl⟩
      · rintro ⟨k, ⟨hk1, hkx⟩, rfl⟩
        have hle : M * k ≤ x := by
          have := (Nat.le_div_iff_mul_le hM_pos).mp hkx
          linarith
        refine ⟨⟨⟨Nat.mul_pos hM_pos hk1, hle⟩, (Nat.dvd_lcm_left 2 _).trans (dvd_mul_right M k)⟩,
          ((Nat.dvd_lcm_left d₁ d₂).trans (Nat.dvd_lcm_right 2 _)).trans (dvd_mul_right M k),
          ((Nat.dvd_lcm_right d₁ d₂).trans (Nat.dvd_lcm_right 2 _)).trans (dvd_mul_right M k)⟩
    rw [hfilt_eq, Finset.card_image_of_injOn]
    · rw [Nat.card_Icc, Nat.add_sub_cancel]
    · intro a _ b _ hab
      exact Nat.eq_of_mul_eq_mul_left hM_pos hab
  rw [hexpand]
  have hsplit : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ * ((x / Nat.lcm 2 (Nat.lcm d₁ d₂) : ℕ) : ℝ) =
      (x : ℝ) * (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ)) +
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((x / Nat.lcm 2 (Nat.lcm d₁ d₂) : ℕ) : ℝ) - (x : ℝ) / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ)) := by
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => by ring
  rw [hsplit]
  have hmain : (x : ℝ) * (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ)) ≤
      4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2 := by
    rw [selberg_even_quad_identity hz1]
    have htail := tail_inv_totient_le_eight hz1
    have hG2 : (Real.log (z : ℝ)) ^ 2 ≤ G ^ 2 :=
      pow_le_pow_left₀ hlogz_pos.le hG_ge_log 2
    have h1 : (1 / (2 * G ^ 2)) *
          ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (1 : ℝ) / (Nat.totient r : ℝ) ≤
        4 / G ^ 2 := by
      have hmul := mul_le_mul_of_nonneg_left htail (show (0 : ℝ) ≤ 1 / (2 * G ^ 2) by positivity)
      linarith [show (1 / (2 * G ^ 2)) * 8 = 4 / G ^ 2 by ring]
    have h2 : 4 / G ^ 2 ≤ 4 / (Real.log (z : ℝ)) ^ 2 :=
      div_le_div_of_nonneg_left (by norm_num) (sq_pos_of_pos hlogz_pos) hG2
    calc (x : ℝ) * ((1 / (2 * G ^ 2)) *
            ∑ r ∈ S.filter (fun r => ¬ (2 ∣ r) ∧ z < 2 * r), (1 : ℝ) / (Nat.totient r : ℝ))
        ≤ (x : ℝ) * (4 / (Real.log (z : ℝ)) ^ 2) :=
          mul_le_mul_of_nonneg_left (h1.trans h2) (Nat.cast_nonneg x)
      _ = 4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2 := by ring
  have herr : ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((x / Nat.lcm 2 (Nat.lcm d₁ d₂) : ℕ) : ℝ) - (x : ℝ) / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ)) ≤
      (z : ℝ) ^ 2 := by
    have hlam := selberg_lam_abs_le_one hz1
    have hScard : (S.card : ℝ) ≤ (z : ℝ) := by
      have h1 : S.card ≤ z := by
        calc S.card ≤ (Finset.Icc 1 z).card := Finset.card_filter_le _ _
          _ = z := by rw [Nat.card_Icc, Nat.add_sub_cancel]
      exact_mod_cast h1
    calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
            (((x / Nat.lcm 2 (Nat.lcm d₁ d₂) : ℕ) : ℝ) - (x : ℝ) / (Nat.lcm 2 (Nat.lcm d₁ d₂) : ℝ))
        ≤ ∑ d₁ ∈ S, ∑ d₂ ∈ S, (1 : ℝ) := by
          refine Finset.sum_le_sum fun d₁ hd₁ => Finset.sum_le_sum fun d₂ hd₂ => ?_
          set M := Nat.lcm 2 (Nat.lcm d₁ d₂)
          have hM_pos : 0 < M := Nat.lcm_pos (by norm_num) (Nat.lcm_pos (hS_pos d₁ hd₁) (hS_pos d₂ hd₂))
          have hM_pos_r : (0 : ℝ) < (M : ℝ) := by exact_mod_cast hM_pos
          have hdiff : |((x / M : ℕ) : ℝ) - (x : ℝ) / (M : ℝ)| ≤ 1 := by
            rw [abs_le]
            have hhi : ((x / M : ℕ) : ℝ) ≤ (x : ℝ) / (M : ℝ) := Nat.cast_div_le
            have hlo : (x : ℝ) / (M : ℝ) - 1 ≤ ((x / M : ℕ) : ℝ) := by
              have hdiv_add : x < M * (x / M + 1) := by
                have := Nat.div_add_mod x M
                have hmod := Nat.mod_lt x hM_pos
                nlinarith
              have hcast : (x : ℝ) < (M : ℝ) * (((x / M : ℕ) : ℝ) + 1) := by exact_mod_cast hdiv_add
              rw [sub_le_iff_le_add, div_le_iff₀ hM_pos_r]
              linarith
            constructor <;> linarith
          have hlam12 : |lam d₁ * lam d₂| ≤ 1 := by
            rw [abs_mul]
            have h1 := hlam d₁ hd₁
            have h2 := hlam d₂ hd₂
            nlinarith [abs_nonneg (lam d₁), abs_nonneg (lam d₂)]
          have habs : |lam d₁ * lam d₂ * (((x / M : ℕ) : ℝ) - (x : ℝ) / (M : ℝ))| ≤ 1 := by
            rw [abs_mul]
            nlinarith [abs_nonneg (lam d₁ * lam d₂), abs_nonneg (((x / M : ℕ) : ℝ) - (x : ℝ) / (M : ℝ))]
          exact (le_abs_self _).trans habs
      _ = (S.card : ℝ) ^ 2 := by
          simp only [Finset.sum_const, nsmul_eq_mul, mul_one, sq]
      _ ≤ (z : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hScard 2
  linarith


/-- Four pairwise distinct primes dividing `m` have product dividing `m`. -/
private lemma four_primes_mul_dvd {p₁ p₂ p₃ p₄ m : ℕ}
    (hp₁ : p₁.Prime) (hp₂ : p₂.Prime) (hp₃ : p₃.Prime) (hp₄ : p₄.Prime)
    (h12 : p₁ ≠ p₂) (h13 : p₁ ≠ p₃) (h14 : p₁ ≠ p₄)
    (h23 : p₂ ≠ p₃) (h24 : p₂ ≠ p₄) (h34 : p₃ ≠ p₄)
    (d₁ : p₁ ∣ m) (d₂ : p₂ ∣ m) (d₃ : p₃ ∣ m) (d₄ : p₄ ∣ m) :
    p₁ * p₂ * p₃ * p₄ ∣ m := by
  have c12 : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp₁ hp₂).mpr h12
  have c13 : Nat.Coprime p₁ p₃ := (Nat.coprime_primes hp₁ hp₃).mpr h13
  have c23 : Nat.Coprime p₂ p₃ := (Nat.coprime_primes hp₂ hp₃).mpr h23
  have c14 : Nat.Coprime p₁ p₄ := (Nat.coprime_primes hp₁ hp₄).mpr h14
  have c24 : Nat.Coprime p₂ p₄ := (Nat.coprime_primes hp₂ hp₄).mpr h24
  have c34 : Nat.Coprime p₃ p₄ := (Nat.coprime_primes hp₃ hp₄).mpr h34
  have d12 : p₁ * p₂ ∣ m := c12.mul_dvd_of_dvd_of_dvd d₁ d₂
  have d123 : p₁ * p₂ * p₃ ∣ m := (c13.mul_left c23).mul_dvd_of_dvd_of_dvd d12 d₃
  exact ((c14.mul_left c24).mul_left c34).mul_dvd_of_dvd_of_dvd d123 d₄

/-- Uniqueness of `(a, q) ∈ A × Q` dividing `n - 1` for `n ∈ (x / 2, x]` bounds the
even-parity sum over `a * q ≤ x / 2` by the full even-integer mean-square Selberg sum. -/
private lemma even_parity_le_sum_even_selberg_sq {u : ℕ} (hu : 2 ≤ u) :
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
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n),
      (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 := by
  intro x z S G lam R A Q
  let EvenIoc : Finset ℕ := (Finset.Ioc (x / 2) x).filter (fun n => 2 ∣ n)
  let w : ℕ → ℝ := fun n => (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2
  have hx_ge : 2 ^ 13 ≤ x := Nat.pow_le_pow_left hu 13
  have hA_props : ∀ a ∈ A, ∃ r₁ r₂ : ℕ, r₁.Prime ∧ r₂.Prime ∧ r₁ < r₂ ∧
      r₁ ≤ u ^ 4 ∧ r₂ ≤ u ^ 4 ∧ x ^ 249 < r₁ ^ 1000 ∧ x ^ 249 < r₂ ^ 1000 ∧ a = r₁ * r₂ := by
    intro a ha
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, hlt⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hr₁le : r₁ ≤ u ^ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2
    have hr₂le : r₂ ≤ u ^ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
    have hr₁pow : x ^ 249 < r₁ ^ 1000 := (Finset.mem_filter.mp hr₁).2.2.1
    have hr₂pow : x ^ 249 < r₂ ^ 1000 := (Finset.mem_filter.mp hr₂).2.2.1
    exact ⟨r₁, r₂, hr₁p, hr₂p, hlt, hr₁le, hr₂le, hr₁pow, hr₂pow, rfl⟩
  have hswap :
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n), w n =
      ∑ n ∈ EvenIoc,
        (((A ×ˢ Q).filter (fun p => p.1 * p.2 ≤ x / 2 ∧ n ≡ 1 [MOD (p.1 * p.2)])).card : ℝ) * w n := by
    have h1 :
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
          ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n), w n =
        ∑ p ∈ A ×ˢ Q, ∑ n ∈ EvenIoc,
          if p.1 * p.2 ≤ x / 2 ∧ n ≡ 1 [MOD (p.1 * p.2)] then w n else 0 := by
      rw [Finset.sum_product]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun q _ => ?_
      by_cases hle : a * q ≤ x / 2
      · rw [if_pos hle]
        have hfilt : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n) =
            EvenIoc.filter (fun n => n ≡ 1 [MOD (a * q)]) := by
          ext n; simp only [EvenIoc, Finset.mem_filter]; tauto
        rw [hfilt, Finset.sum_filter]
        refine Finset.sum_congr rfl fun n _ => by simp [hle]
      · rw [if_neg hle]
        symm
        refine Finset.sum_eq_zero fun n _ => by simp [hle]
    rw [h1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  have hcard_le_one : ∀ n ∈ EvenIoc,
      ((A ×ˢ Q).filter (fun p => p.1 * p.2 ≤ x / 2 ∧ n ≡ 1 [MOD (p.1 * p.2)])).card ≤ 1 := by
    intro n hn
    have hn_Ioc := (Finset.mem_filter.mp hn).1
    have hn_lo : x / 2 < n := (Finset.mem_Ioc.mp hn_Ioc).1
    have hn_hi : n ≤ x := (Finset.mem_Ioc.mp hn_Ioc).2
    have hn1 : 1 ≤ n := by omega
    have hn_sub_pos : 0 < n - 1 := by omega
    have hn_sub_lt : n - 1 < x := by omega
    refine Finset.card_le_one.mpr ?_
    rintro ⟨a₁, q₁⟩ h1 ⟨a₂, q₂⟩ h2
    obtain ⟨haq1, _, hmod1⟩ := Finset.mem_filter.mp h1
    obtain ⟨haq2, _, hmod2⟩ := Finset.mem_filter.mp h2
    obtain ⟨ha1, hq1⟩ := Finset.mem_product.mp haq1
    obtain ⟨ha2, hq2⟩ := Finset.mem_product.mp haq2
    obtain ⟨r₁, r₂, hr₁p, hr₂p, hr12, hr₁le, hr₂le, hr₁pow, hr₂pow, rfl⟩ := hA_props a₁ ha1
    obtain ⟨s₁, s₂, hs₁p, hs₂p, hs12, hs₁le, hs₂le, hs₁pow, hs₂pow, rfl⟩ := hA_props a₂ ha2
    have hq₁p : q₁.Prime := (Finset.mem_filter.mp hq1).2.1
    have hq₂p : q₂.Prime := (Finset.mem_filter.mp hq2).2.1
    have hq₁gt : u ^ 4 < q₁ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1).1
    have hq₂gt : u ^ 4 < q₂ := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1).1
    have hdvd1 : r₁ * r₂ * q₁ ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmod1.symm
    have hdvd2 : s₁ * s₂ * q₂ ∣ n - 1 := (Nat.modEq_iff_dvd' hn1).mp hmod2.symm
    have dr₁ : r₁ ∣ n - 1 := ((dvd_mul_right r₁ r₂).trans (dvd_mul_right (r₁ * r₂) q₁)).trans hdvd1
    have dr₂ : r₂ ∣ n - 1 := ((dvd_mul_left r₂ r₁).trans (dvd_mul_right (r₁ * r₂) q₁)).trans hdvd1
    have dq₁ : q₁ ∣ n - 1 := (dvd_mul_left q₁ (r₁ * r₂)).trans hdvd1
    have ds₁ : s₁ ∣ n - 1 := ((dvd_mul_right s₁ s₂).trans (dvd_mul_right (s₁ * s₂) q₂)).trans hdvd2
    have ds₂ : s₂ ∣ n - 1 := ((dvd_mul_left s₂ s₁).trans (dvd_mul_right (s₁ * s₂) q₂)).trans hdvd2
    have dq₂ : q₂ ∣ n - 1 := (dvd_mul_left q₂ (s₁ * s₂)).trans hdvd2
    have hq_eq : q₁ = q₂ := by
      by_contra hqne
      have hd4 : r₁ * r₂ * q₁ * q₂ ∣ n - 1 :=
        four_primes_mul_dvd hr₁p hr₂p hq₁p hq₂p
          (by omega) (by omega) (by omega) (by omega) (by omega) hqne dr₁ dr₂ dq₁ dq₂
      have hlt_x : r₁ * r₂ * q₁ * q₂ < x := lt_of_le_of_lt (Nat.le_of_dvd hn_sub_pos hd4) hn_sub_lt
      have hpow_lt : (r₁ * r₂ * q₁ * q₂) ^ 1000 < x ^ 1000 := Nat.pow_lt_pow_left hlt_x (by norm_num)
      have hq₁pow : (u ^ 4) ^ 1000 < q₁ ^ 1000 := Nat.pow_lt_pow_left hq₁gt (by norm_num)
      have hq₂pow : (u ^ 4) ^ 1000 < q₂ ^ 1000 := Nat.pow_lt_pow_left hq₂gt (by norm_num)
      have hpow_gt : x ^ 1000 < (r₁ * r₂ * q₁ * q₂) ^ 1000 := by
        have hmul1 : x ^ 249 * x ^ 249 < r₁ ^ 1000 * r₂ ^ 1000 := Nat.mul_lt_mul_of_lt_of_lt hr₁pow hr₂pow
        have hmul2 : (u ^ 4) ^ 1000 * (u ^ 4) ^ 1000 < q₁ ^ 1000 * q₂ ^ 1000 := Nat.mul_lt_mul_of_lt_of_lt hq₁pow hq₂pow
        have hmul3 : (x ^ 249 * x ^ 249) * ((u ^ 4) ^ 1000 * (u ^ 4) ^ 1000) <
            (r₁ ^ 1000 * r₂ ^ 1000) * (q₁ ^ 1000 * q₂ ^ 1000) := Nat.mul_lt_mul_of_lt_of_lt hmul1 hmul2
        have hR : (r₁ ^ 1000 * r₂ ^ 1000) * (q₁ ^ 1000 * q₂ ^ 1000) = (r₁ * r₂ * q₁ * q₂) ^ 1000 := by
          simp only [mul_pow]; ring
        have hL : x ^ 1000 ≤ (x ^ 249 * x ^ 249) * ((u ^ 4) ^ 1000 * (u ^ 4) ^ 1000) := by
          dsimp only [x]
          simp only [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by norm_num)
        exact lt_of_le_of_lt hL (by rw [← hR]; exact hmul3)
      omega
    have hmem_pair : ∀ s : ℕ, s.Prime → s ≤ u ^ 4 → x ^ 249 < s ^ 1000 → s ∣ n - 1 → s = r₁ ∨ s = r₂ := by
      intro s hsp hsle hspow hsdvd
      by_contra hnot
      push_neg at hnot
      obtain ⟨hsne1, hsne2⟩ := hnot
      have hd4 : r₁ * r₂ * s * q₁ ∣ n - 1 :=
        four_primes_mul_dvd hr₁p hr₂p hsp hq₁p
          (by omega) hsne1.symm (by omega) hsne2.symm (by omega) (by omega) dr₁ dr₂ hsdvd dq₁
      have hlt_x : r₁ * r₂ * s * q₁ < x := lt_of_le_of_lt (Nat.le_of_dvd hn_sub_pos hd4) hn_sub_lt
      have hpow_lt : (r₁ * r₂ * s * q₁) ^ 1000 < x ^ 1000 := Nat.pow_lt_pow_left hlt_x (by norm_num)
      have hq₁pow : (u ^ 4) ^ 1000 < q₁ ^ 1000 := Nat.pow_lt_pow_left hq₁gt (by norm_num)
      have hpow_gt : x ^ 1000 < (r₁ * r₂ * s * q₁) ^ 1000 := by
        have hmul1 : x ^ 249 * x ^ 249 < r₁ ^ 1000 * r₂ ^ 1000 := Nat.mul_lt_mul_of_lt_of_lt hr₁pow hr₂pow
        have hmul2 : x ^ 249 * (u ^ 4) ^ 1000 < s ^ 1000 * q₁ ^ 1000 := Nat.mul_lt_mul_of_lt_of_lt hspow hq₁pow
        have hmul3 : (x ^ 249 * x ^ 249) * (x ^ 249 * (u ^ 4) ^ 1000) <
            (r₁ ^ 1000 * r₂ ^ 1000) * (s ^ 1000 * q₁ ^ 1000) := Nat.mul_lt_mul_of_lt_of_lt hmul1 hmul2
        have hR : (r₁ ^ 1000 * r₂ ^ 1000) * (s ^ 1000 * q₁ ^ 1000) = (r₁ * r₂ * s * q₁) ^ 1000 := by
          simp only [mul_pow]; ring
        have hL : x ^ 1000 ≤ (x ^ 249 * x ^ 249) * (x ^ 249 * (u ^ 4) ^ 1000) := by
          dsimp only [x]
          simp only [← pow_mul, ← pow_add]
          exact Nat.pow_le_pow_right (by omega) (by norm_num)
        exact lt_of_le_of_lt hL (by rw [← hR]; exact hmul3)
      omega
    have hs1_or := hmem_pair s₁ hs₁p hs₁le hs₁pow ds₁
    have hs2_or := hmem_pair s₂ hs₂p hs₂le hs₂pow ds₂
    have ha_eq : r₁ * r₂ = s₁ * s₂ := by
      rcases hs1_or with h1 | h1 <;> rcases hs2_or with h2 | h2
      · omega
      · rw [h1, h2]
      · omega
      · omega
    exact Prod.ext ha_eq hq_eq
  have hle_even :
      ∑ n ∈ EvenIoc,
        (((A ×ˢ Q).filter (fun p => p.1 * p.2 ≤ x / 2 ∧ n ≡ 1 [MOD (p.1 * p.2)])).card : ℝ) * w n ≤
      ∑ n ∈ EvenIoc, w n := by
    refine Finset.sum_le_sum fun n hn => ?_
    have hc : (((A ×ˢ Q).filter (fun p => p.1 * p.2 ≤ x / 2 ∧ n ≡ 1 [MOD (p.1 * p.2)])).card : ℝ) ≤ 1 := by
      exact_mod_cast hcard_le_one n hn
    have hwnn : 0 ≤ w n := sq_nonneg _
    nlinarith
  have hsub : EvenIoc ⊆ (Finset.Icc 1 x).filter (fun n => 2 ∣ n) := by
    intro n hn
    obtain ⟨hIoc, h2n⟩ := Finset.mem_filter.mp hn
    obtain ⟨hlo, hhi⟩ := Finset.mem_Ioc.mp hIoc
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, hhi⟩, h2n⟩
  have hsub_le : ∑ n ∈ EvenIoc, w n ≤ ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n), w n :=
    Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => sq_nonneg _
  change ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
      ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n), w n ≤
    ∑ n ∈ (Finset.Icc 1 x).filter (fun n => 2 ∣ n), w n
  rw [hswap]
  exact hle_even.trans hsub_le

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

/-- Positive constant lower bound `1 / 24 ≤ ∑_{q ∈ Q} 1 / (q - 1)` by summing disjoint
factor-of-4 blocks `(4^k u^4, 4^(k+1) u^4]` inside `(u^4, u^6] ⊆ Q`. -/
private lemma sum_inv_Q_const_lower :
    ∃ U_Q : ℕ, 16 ≤ U_Q ∧ ∀ u : ℕ, U_Q ≤ u →
      let x : ℕ := u ^ 13
      let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
      (1 / 24 : ℝ) ≤ ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
  obtain ⟨T₀, hT₀, hpi⟩ := card_primes_Ioc_four_lower
  refine ⟨max (Nat.ceil T₀) 16, le_max_right _ _, fun u hu => ?_⟩
  have hu16 : 16 ≤ u := (le_max_right _ _).trans hu
  have huT₀ : T₀ ≤ (u : ℝ) := (Nat.le_ceil T₀).trans (by exact_mod_cast (le_max_left _ _).trans hu)
  set x : ℕ := u ^ 13
  set Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
  set K : ℕ := Nat.log 2 u
  have hK_ge4 : 4 ≤ K := by
    have h1 : 2 ^ 4 ≤ u := by norm_num; omega
    have := Nat.log_mono_right (b := 2) h1
    rwa [Nat.log_pow (by norm_num : 1 < 2)] at this
  have h4K_le_u2 : 4 ^ K ≤ u ^ 2 := by
    have h2K : 2 ^ K ≤ u := Nat.pow_log_le_self 2 (by omega)
    calc 4 ^ K = (2 ^ 2) ^ K := by norm_num
      _ = (2 ^ K) ^ 2 := by rw [← pow_mul, mul_comm, pow_mul]
      _ ≤ u ^ 2 := Nat.pow_le_pow_left h2K 2
  have hu6_le_x : u ^ 6 ≤ x := Nat.pow_le_pow_right (by omega) (by omega)
  let B : ℕ → Finset ℕ := fun k => (Finset.Ioc (4 ^ k * u ^ 4) (4 ^ (k + 1) * u ^ 4)).filter Nat.Prime
  have hdisj : Set.PairwiseDisjoint (↑(Finset.range K) : Set ℕ) B := by
    intro k₁ _ k₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro q hq1 hq2
    have h1 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq1).1
    have h2 := Finset.mem_Ioc.mp (Finset.mem_filter.mp hq2).1
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hpow : 4 ^ (k₁ + 1) ≤ 4 ^ k₂ := Nat.pow_le_pow_right (by norm_num) hlt
      have : 4 ^ (k₁ + 1) * u ^ 4 ≤ 4 ^ k₂ * u ^ 4 := Nat.mul_le_mul_right _ hpow
      omega
    · have hpow : 4 ^ (k₂ + 1) ≤ 4 ^ k₁ := Nat.pow_le_pow_right (by norm_num) hgt
      have : 4 ^ (k₂ + 1) * u ^ 4 ≤ 4 ^ k₁ * u ^ 4 := Nat.mul_le_mul_right _ hpow
      omega
  have hbiUnion_sub : (Finset.range K).biUnion B ⊆ Q := by
    intro q hq
    obtain ⟨k, hk, hqBk⟩ := Finset.mem_biUnion.mp hq
    have hk_lt : k < K := Finset.mem_range.mp hk
    obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hqBk
    obtain ⟨hqlo, hqhi⟩ := Finset.mem_Ioc.mp hqIoc
    have h4k_ge1 : 1 ≤ 4 ^ k := Nat.one_le_pow k 4 (by norm_num)
    have hq_gt_u4 : u ^ 4 < q := by
      have : u ^ 4 ≤ 4 ^ k * u ^ 4 := Nat.le_mul_of_pos_left _ h4k_ge1
      omega
    have hq_le_u6 : q ≤ u ^ 6 := by
      have hpow : 4 ^ (k + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hk_lt
      calc q ≤ 4 ^ (k + 1) * u ^ 4 := hqhi
        _ ≤ 4 ^ K * u ^ 4 := Nat.mul_le_mul_right _ hpow
        _ ≤ u ^ 2 * u ^ 4 := Nat.mul_le_mul_right _ h4K_le_u2
        _ = u ^ 6 := by rw [← pow_add]
    have hq500 : q ^ 500 < x ^ 251 := by
      calc q ^ 500 ≤ (u ^ 6) ^ 500 := Nat.pow_le_pow_left hq_le_u6 500
        _ = u ^ 3000 := by rw [← pow_mul]
        _ < u ^ 3263 := Nat.pow_lt_pow_right (by omega) (by omega)
        _ = (u ^ 13) ^ 251 := by rw [← pow_mul]
    exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hq_gt_u4, hq_le_u6.trans hu6_le_x⟩, hqp, hq500⟩
  have hlogu_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < u by omega))
  have hblock_lo : ∀ k ∈ Finset.range K,
      (1 / 24 : ℝ) / Real.log (u : ℝ) ≤ ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    intro k hk
    have hk_lt : k < K := Finset.mem_range.mp hk
    set t : ℝ := ((4 ^ (k + 1) * u ^ 4 : ℕ) : ℝ)
    have ht_le_u6 : 4 ^ (k + 1) * u ^ 4 ≤ u ^ 6 := by
      have hpow : 4 ^ (k + 1) ≤ 4 ^ K := Nat.pow_le_pow_right (by norm_num) hk_lt
      calc 4 ^ (k + 1) * u ^ 4 ≤ 4 ^ K * u ^ 4 := Nat.mul_le_mul_right _ hpow
        _ ≤ u ^ 2 * u ^ 4 := Nat.mul_le_mul_right _ h4K_le_u2
        _ = u ^ 6 := by rw [← pow_add]
    have ht_ge_T₀ : T₀ ≤ t := by
      have hu_le : u ≤ 4 ^ (k + 1) * u ^ 4 := by
        have h1 : 1 ≤ 4 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
        have h2 : u ≤ u ^ 4 := by
          calc u = u ^ 1 := (pow_one u).symm
            _ ≤ u ^ 4 := Nat.pow_le_pow_right (by omega) (by omega)
        exact h2.trans (Nat.le_mul_of_pos_left _ h1)
      exact huT₀.trans (by dsimp only [t]; exact_mod_cast hu_le)
    have ht_pos : 0 < t := lt_of_lt_of_le (by linarith) ht_ge_T₀
    have hlogt_pos : 0 < Real.log t := Real.log_pos (by linarith)
    have hfl1 : ⌊t⌋₊ = 4 ^ (k + 1) * u ^ 4 := Nat.floor_natCast _
    have hfl2 : ⌊t / 4⌋₊ = 4 ^ k * u ^ 4 := by
      have ht4 : t / 4 = ((4 ^ k * u ^ 4 : ℕ) : ℝ) := by
        dsimp only [t]
        rw [pow_succ]
        push_cast
        ring
      rw [ht4, Nat.floor_natCast]
    have hcard_lo : (1 / 4 : ℝ) * t / Real.log t ≤ ((B k).card : ℝ) := by
      have h := hpi t ht_ge_T₀
      rwa [hfl1, hfl2] at h
    have hlogt_le : Real.log t ≤ 6 * Real.log (u : ℝ) := by
      have h1 : Real.log t ≤ Real.log ((u ^ 6 : ℕ) : ℝ) :=
        Real.log_le_log ht_pos (by dsimp only [t]; exact_mod_cast ht_le_u6)
      have h2 : Real.log ((u ^ 6 : ℕ) : ℝ) = 6 * Real.log (u : ℝ) := by
        push_cast; rw [Real.log_pow]; ring
      linarith
    have hsum_block : (1 / 4 : ℝ) / Real.log t ≤ ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
      calc (1 / 4 : ℝ) / Real.log t
          = ((1 / 4 : ℝ) * t / Real.log t) * ((1 : ℝ) / t) := by field_simp
        _ ≤ ((B k).card : ℝ) * ((1 : ℝ) / t) := mul_le_mul_of_nonneg_right hcard_lo (by positivity)
        _ = ∑ _q ∈ B k, (1 : ℝ) / t := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
            refine Finset.sum_le_sum fun q hq => ?_
            obtain ⟨hqIoc, hqp⟩ := Finset.mem_filter.mp hq
            have hq1_pos : (0 : ℝ) < ((q - 1 : ℕ) : ℝ) := by
              have := hqp.two_le
              exact_mod_cast (show 0 < q - 1 by omega)
            have hq1_le : ((q - 1 : ℕ) : ℝ) ≤ t := by
              have hqhi := (Finset.mem_Ioc.mp hqIoc).2
              dsimp only [t]
              exact_mod_cast (show q - 1 ≤ 4 ^ (k + 1) * u ^ 4 by omega)
            exact one_div_le_one_div_of_le hq1_pos hq1_le
    have hlog_cmp : (1 / 24 : ℝ) / Real.log (u : ℝ) ≤ (1 / 4 : ℝ) / Real.log t := by
      have h1 : (1 / 4 : ℝ) / (6 * Real.log (u : ℝ)) ≤ (1 / 4 : ℝ) / Real.log t :=
        div_le_div_of_nonneg_left (by norm_num) hlogt_pos hlogt_le
      linarith [show (1 / 4 : ℝ) / (6 * Real.log (u : ℝ)) = (1 / 24 : ℝ) / Real.log (u : ℝ) by ring]
    exact hlog_cmp.trans hsum_block
  have hlogu_le_K : Real.log (u : ℝ) ≤ (K : ℝ) := by
    have hlt : u < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by norm_num : 1 < 2) u
    have hlog_lt : Real.log (u : ℝ) < Real.log (((2 ^ (K + 1) : ℕ) : ℝ)) :=
      Real.log_lt_log (by positivity) (by exact_mod_cast hlt)
    have hlog_pow : Real.log (((2 ^ (K + 1) : ℕ) : ℝ)) = ((K + 1 : ℕ) : ℝ) * Real.log 2 := by
      rw [Nat.cast_pow, Real.log_pow, Nat.cast_ofNat]
    have hlog2 : Real.log 2 < 7 / 10 := by linarith [Real.log_two_lt_d9]
    have hK_r : (4 : ℝ) ≤ (K : ℝ) := by exact_mod_cast hK_ge4
    have hcast : ((K + 1 : ℕ) : ℝ) = (K : ℝ) + 1 := by push_cast; ring
    have hmul : ((K + 1 : ℕ) : ℝ) * Real.log 2 < ((K + 1 : ℕ) : ℝ) * (7 / 10) :=
      mul_lt_mul_of_pos_left hlog2 (by positivity)
    linarith
  have hsum_biUnion : (1 / 24 : ℝ) ≤
      ∑ q ∈ (Finset.range K).biUnion B, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := by
    rw [Finset.sum_biUnion hdisj]
    calc (1 / 24 : ℝ)
        ≤ (K : ℝ) * ((1 / 24 : ℝ) / Real.log (u : ℝ)) := by
          rw [mul_div_assoc', le_div_iff₀ hlogu_pos]
          linarith
      _ = ∑ _k ∈ Finset.range K, (1 / 24 : ℝ) / Real.log (u : ℝ) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      _ ≤ ∑ k ∈ Finset.range K, ∑ q ∈ B k, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) :=
          Finset.sum_le_sum hblock_lo
  exact hsum_biUnion.trans (Finset.sum_le_sum_of_subset_of_nonneg hbiUnion_sub fun _ _ _ => by positivity)

end OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H1 := by
  open Finset Real ArithmeticFunction in
  open scoped BigOperators Classical ArithmeticFunction.Moebius in
  obtain ⟨U_A, hUA10, hA_lo⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1.Helpers.sum_inv_totient_A_lower
  obtain ⟨U_Q, hUQ16, hQ_lo⟩ :=
    OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.sum_inv_Q_const_lower
  obtain ⟨U_log, hUlog⟩ :=
    OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.exists_large_log (10 ^ 21 : ℝ)
  refine ⟨max (max U_A U_Q) U_log, fun u hu => ?_⟩
  have huA : U_A ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have huQ : U_Q ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have huL : U_log ≤ u := le_trans (le_max_right _ _) hu
  have hu16 : 16 ≤ u := hUQ16.trans huQ
  have hu2 : 2 ≤ u := by omega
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
  have hx_ge : 2 ^ 13 ≤ x := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx_ge : (13 * 10 ^ 21 : ℝ) ≤ Real.log (x : ℝ) := by
    have hlogu : (10 ^ 21 : ℝ) ≤ Real.log (u : ℝ) := hUlog u huL
    have hlogx_eq : Real.log (x : ℝ) = 13 * Real.log (u : ℝ) := by
      dsimp only [x]; push_cast; rw [Real.log_pow]; ring
    linarith
  have hlogx_pos : 0 < Real.log (x : ℝ) := by linarith
  have hx_quarter_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
    have h1 : (2 : ℝ) ^ (4 : ℝ) ≤ (x : ℝ) := by
      have hnat : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 16 ≤ x by omega)
      have h24 : (2 : ℝ) ^ (4 : ℝ) = 16 := by norm_num
      linarith
    have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 4)
    rw [← Real.rpow_mul (by positivity)] at h2
    norm_num at h2
    exact h2
  have hz_ge_quarter : (x : ℝ) ^ (1 / 4 : ℝ) ≤ (z : ℝ) := by
    have hpow2 : (2 : ℝ) ≤ (x : ℝ) ^ (249 / 1000 : ℝ) := by
      have h1 : (2 : ℝ) ^ (1000 : ℝ) ≤ (x : ℝ) ^ (249 : ℝ) := by
        have hnat : 2 ^ 1000 ≤ x ^ 249 := by
          dsimp only [x]
          rw [← pow_mul]
          calc 2 ^ 1000 ≤ 2 ^ (13 * 249) := Nat.pow_le_pow_right (by norm_num) (by omega)
            _ ≤ u ^ (13 * 249) := Nat.pow_le_pow_left hu2 _
        have hcast : ((2 : ℝ) ^ (1000 : ℕ)) ≤ ((x : ℝ) ^ (249 : ℕ)) := by exact_mod_cast hnat
        have hL : (2 : ℝ) ^ (1000 : ℝ) = (2 : ℝ) ^ (1000 : ℕ) := by
          rw [show (1000 : ℝ) = ((1000 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hR : (x : ℝ) ^ (249 : ℝ) = (x : ℝ) ^ (249 : ℕ) := by
          rw [show (249 : ℝ) = ((249 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        rw [hL, hR]
        exact hcast
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ 1 / 1000)
      rw [← Real.rpow_mul (by positivity), ← Real.rpow_mul hx_pos.le] at h2
      norm_num at h2
      exact h2
    have hmul : 2 * (x : ℝ) ^ (1 / 4 : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
      have hprod : (x : ℝ) ^ (249 / 1000 : ℝ) * (x : ℝ) ^ (1 / 4 : ℝ) = (x : ℝ) ^ (499 / 1000 : ℝ) := by
        rw [← Real.rpow_add hx_pos]
        norm_num
      rw [← hprod]
      exact mul_le_mul_of_nonneg_right hpow2 (by positivity)
    have hlt : (x : ℝ) ^ (499 / 1000 : ℝ) - 1 < (z : ℝ) := by
      have := Nat.lt_floor_add_one ((x : ℝ) ^ (499 / 1000 : ℝ))
      linarith
    linarith
  have hz2 : 2 ≤ z := by
    have : ((2 : ℕ) : ℝ) ≤ (z : ℝ) := by push_cast; linarith
    exact_mod_cast this
  have hlogz_ge : (1 / 4 : ℝ) * Real.log (x : ℝ) ≤ Real.log (z : ℝ) := by
    have h1 := Real.log_le_log (by positivity : (0 : ℝ) < (x : ℝ) ^ (1 / 4 : ℝ)) hz_ge_quarter
    rw [Real.log_rpow hx_pos] at h1
    linarith
  have hLHS_le : ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
        ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n),
          (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 ≤
      4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2 + (z : ℝ) ^ 2 :=
    (OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.even_parity_le_sum_even_selberg_sq hu2).trans
      (OMA.P_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1.sum_even_selberg_sq_le hz2)
  have hterm1 : 4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2 ≤
      (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hsq : (1 / 16 : ℝ) * (Real.log (x : ℝ)) ^ 2 ≤ (Real.log (z : ℝ)) ^ 2 := by
      have := pow_le_pow_left₀ (by positivity) hlogz_ge 2
      linarith [show ((1 / 4 : ℝ) * Real.log (x : ℝ)) ^ 2 = (1 / 16 : ℝ) * (Real.log (x : ℝ)) ^ 2 by ring]
    have h1 : 4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2 ≤ 64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
      calc 4 * (x : ℝ) / (Real.log (z : ℝ)) ^ 2
          ≤ 4 * (x : ℝ) / ((1 / 16 : ℝ) * (Real.log (x : ℝ)) ^ 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hsq
        _ = 64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by ring
    have h2 : 64 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤
        (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
      rw [show (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) =
          (x : ℝ) / ((16 * 10 ^ 14 : ℝ) * Real.log (x : ℝ)) by ring]
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hcoeff : 64 * (16 * 10 ^ 14 : ℝ) ≤ Real.log (x : ℝ) := by linarith
      have hmul := mul_le_mul_of_nonneg_right hcoeff (show (0 : ℝ) ≤ (x : ℝ) * Real.log (x : ℝ) by positivity)
      linarith
    exact h1.trans h2
  have hterm2 : (z : ℝ) ^ 2 ≤ (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
    have hz_le : (z : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have hz2_le : (z : ℝ) ^ 2 ≤ (x : ℝ) ^ (998 / 1000 : ℝ) := by
      have h1 := pow_le_pow_left₀ (Nat.cast_nonneg z) hz_le 2
      have h2 : ((x : ℝ) ^ (499 / 1000 : ℝ)) ^ 2 = (x : ℝ) ^ (998 / 1000 : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]
        norm_num
      linarith
    have hexp_ge : (16 * 10 ^ 14 : ℝ) * Real.log (x : ℝ) ≤ (x : ℝ) ^ (2 / 1000 : ℝ) := by
      set t : ℝ := Real.log (x : ℝ) / 500
      have ht_nn : 0 ≤ t := by positivity
      have h1 : t / 2 + 1 ≤ Real.exp (t / 2) := by linarith [Real.add_one_le_exp (t / 2)]
      have h2 : (t / 2 + 1) ^ 2 ≤ Real.exp t := by
        have hsq := pow_le_pow_left₀ (by positivity) h1 2
        rw [← Real.exp_nat_mul] at hsq
        have hmul : (2 : ℕ) * (t / 2) = t := by push_cast; ring
        rwa [hmul] at hsq
      have h3 : (Real.log (x : ℝ)) ^ 2 / 1000000 ≤ Real.exp t := by
        dsimp only [t] at h2 ⊢
        nlinarith
      have h4 : Real.exp t = (x : ℝ) ^ (2 / 1000 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]
        congr 1
        dsimp only [t]
        ring
      rw [← h4]
      have h5 : (16 * 10 ^ 14 : ℝ) * 1000000 ≤ Real.log (x : ℝ) := by linarith
      have h6 : (16 * 10 ^ 14 : ℝ) * 1000000 * Real.log (x : ℝ) ≤ (Real.log (x : ℝ)) ^ 2 := by
        nlinarith
      linarith
    have hprod : (x : ℝ) ^ (998 / 1000 : ℝ) * (x : ℝ) ^ (2 / 1000 : ℝ) = (x : ℝ) := by
      rw [← Real.rpow_add hx_pos]
      norm_num
    have hmul : (x : ℝ) ^ (998 / 1000 : ℝ) * ((16 * 10 ^ 14 : ℝ) * Real.log (x : ℝ)) ≤ (x : ℝ) := by
      calc (x : ℝ) ^ (998 / 1000 : ℝ) * ((16 * 10 ^ 14 : ℝ) * Real.log (x : ℝ))
          ≤ (x : ℝ) ^ (998 / 1000 : ℝ) * (x : ℝ) ^ (2 / 1000 : ℝ) :=
            mul_le_mul_of_nonneg_left hexp_ge (by positivity)
        _ = (x : ℝ) := hprod
    have hdiv : (x : ℝ) ^ (998 / 1000 : ℝ) ≤
        (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by
      rw [show (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) =
          (x : ℝ) / ((16 * 10 ^ 14 : ℝ) * Real.log (x : ℝ)) by ring]
      rw [le_div_iff₀ (by positivity)]
      exact hmul
    exact hz2_le.trans hdiv
  have htot_factor :
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) =
      (∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ)) * (∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ)) := by
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun q hq => ?_
    obtain ⟨⟨r₁, r₂⟩, hmem, ha_eq⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hr₁_le : r₁ ≤ u ^ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₁).1).2
    have hr₂_le : r₂ ≤ u ^ 4 := (Finset.mem_Icc.mp (Finset.mem_filter.mp hr₂).1).2
    obtain ⟨hqIoc, hqp, _⟩ := Finset.mem_filter.mp hq
    have hqgt : u ^ 4 < q := (Finset.mem_Ioc.mp hqIoc).1
    have hcop : Nat.Coprime a q := by
      rw [← ha_eq]
      have hc1 : Nat.Coprime r₁ q := by
        rw [Nat.coprime_comm]
        exact hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₁p.pos (by omega))
      have hc2 : Nat.Coprime r₂ q := by
        rw [Nat.coprime_comm]
        exact hqp.coprime_iff_not_dvd.mpr (Nat.not_dvd_of_pos_of_lt hr₂p.pos (by omega))
      exact hc1.mul_left hc2
    rw [Nat.totient_mul hcop, Nat.totient_prime hqp]
    push_cast
    ring
  have hAQ_lo : (1 / (96 * 10 ^ 9 : ℝ)) ≤ ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    rw [htot_factor]
    have h1 : (1 / 4000000000 : ℝ) ≤ ∑ a ∈ A, (1 : ℝ) / (Nat.totient a : ℝ) := hA_lo u huA
    have h2 : (1 / 24 : ℝ) ≤ ∑ q ∈ Q, (1 : ℝ) / ((q - 1 : ℕ) : ℝ) := hQ_lo u huQ
    have hmul := mul_le_mul h1 h2 (by norm_num) (by linarith)
    linarith [show (1 / 4000000000 : ℝ) * (1 / 24 : ℝ) = 1 / (96 * 10 ^ 9 : ℝ) by norm_num]
  have hRHS_lo : (1 / (8 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) ≤
      (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have h1 : (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * (1 / (96 * 10 ^ 9 : ℝ)) ≤
        (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) :=
      mul_le_mul_of_nonneg_left hAQ_lo (by positivity)
    have h2 : (1 / (8 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) ≤
        (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * (1 / (96 * 10 ^ 9 : ℝ)) := by
      have hpos : (0 : ℝ) ≤ (x : ℝ) / Real.log (x : ℝ) := by positivity
      have heq : (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * (1 / (96 * 10 ^ 9 : ℝ)) =
          (1 / (768 * 10 ^ 12 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
      rw [heq]
      refine mul_le_mul_of_nonneg_right ?_ hpos
      norm_num
    exact h2.trans h1
  have hsum_terms : (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) +
      (1 / (16 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) =
      (1 / (8 * 10 ^ 14 : ℝ)) * ((x : ℝ) / Real.log (x : ℝ)) := by ring
  change ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / 2),
      ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (a * q)] ∧ 2 ∣ n),
        (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 ≤
    (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)
  linarith [hLHS_le, hterm1, hterm2, hRHS_lo, hsum_terms]
