import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1
-- Credit: @bigdegenenergy

/-!
# Universal Selberg sieve reduction of the Friedlander bilinear average Brun-Titchmarsh bound

We reduce `H1` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1`
to two clean components via the universal Selberg lambda-squared sieve of level
`z = floor(x^(499/1000))` (with weights `lam` completely independent of the
moduli `a * q`):

* `H1`: Coprime-drop correction bound showing that dropping non-coprime divisor pairs
  `(d₁, d₂)` with `¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q)` perturbs the universal
  Selberg quadratic form by at most `(2/1000) / log x`.
* `H2`: Average bilinear Selberg sieve error term with universal weights `lam`
  pulled outside the sum over `a ∈ A` and `q ∈ Q`.

Inside `main`, we prove completely:
1. Universal Selberg weight identities (`lam 1 = 1`, Mobius inversion, and
   `∑ lam d₁ * lam d₂ / lcm d₁ d₂ = 1 / G`).
2. Lower bound `Real.log z ≤ G` via the ancestor `BrunTitchmarsh.selberg_G_lower_bound`.
3. Asymptotic log ratio `(1 / Real.log z) ≤ (2005 / 1000) / Real.log x` for `u ≥ 2 ^ 500`.
4. Exact decomposition of the sifted prime sum into main term, coprime-drop correction,
   and universal bilinear error term, combining `2005/1000 + 2/1000 + 3/1000 = 201/100`.
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1

open Finset Real ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma moebius_sq_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : (μ k) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, ← pow_mul, mul_comm, pow_mul]
  norm_num

private lemma lcm_inv_eq_sum_totient_aux {m₁ m₂ : ℕ} (h₁ : 0 < m₁) (h₂ : 0 < m₂) :
    (1 : ℝ) / (Nat.lcm m₁ m₂ : ℝ) =
      ∑ r ∈ (Nat.gcd m₁ m₂).divisors, (Nat.totient r : ℝ) / ((m₁ : ℝ) * (m₂ : ℝ)) := by
  rw [← Finset.sum_div, ← Nat.cast_sum, Nat.sum_totient]
  have hmul : Nat.gcd m₁ m₂ * Nat.lcm m₁ m₂ = m₁ * m₂ := Nat.gcd_mul_lcm m₁ m₂
  have hmul_r : (Nat.gcd m₁ m₂ : ℝ) * (Nat.lcm m₁ m₂ : ℝ) = (m₁ : ℝ) * (m₂ : ℝ) := by
    exact_mod_cast hmul
  have hlcm_ne : (Nat.lcm m₁ m₂ : ℝ) ≠ 0 := by exact_mod_cast (Nat.lcm_pos h₁ h₂).ne'
  have hm_ne : (m₁ : ℝ) * (m₂ : ℝ) ≠ 0 := by positivity
  rw [div_eq_div_iff hlcm_ne hm_ne]
  linarith

private lemma universal_selberg_props {z : ℕ} (hz : 1 ≤ z) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    0 < G ∧ Real.log (z : ℝ) ≤ G ∧ lam 1 = 1 ∧
      (∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) = 1 / G) := by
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
  have hG_ge_log : Real.log (z : ℝ) ≤ G := by
    have h := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.selberg_G_lower_bound
      (d := 1) le_rfl hz
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    have heq : (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m 1) = S := by
      ext m
      simp [S, Nat.coprime_one_right]
    rwa [heq] at h
  have hlam_one : lam 1 = 1 := by
    dsimp only [lam]
    have hfilt : S.filter (fun r => 1 ∣ r) = S := by
      ext r; simp
    rw [hfilt, Nat.cast_one, one_mul]
    have hterm : ∀ r ∈ S,
        ((μ (r / 1) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) =
        (1 / G) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      rw [Nat.div_one]
      have hmu_sq : ((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ) = 1 := by
        have : (μ r) ^ 2 = 1 := moebius_sq_eq_one_of_sqf (hS_sq r hr)
        have h1 : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
        linarith [sq ((μ r : ℤ) : ℝ)]
      calc ((μ r : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
          = (((μ r : ℤ) : ℝ) * ((μ r : ℤ) : ℝ)) / (G * (Nat.totient r : ℝ)) := by ring
        _ = 1 / (G * (Nat.totient r : ℝ)) := by rw [hmu_sq]
        _ = (1 / G) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by ring
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (1 / G) * G = 1
    field_simp
  let u (t : ℕ) : ℝ := ((μ t : ℤ) : ℝ) / (G * (Nat.totient t : ℝ))
  have hmob_inv : ∀ r ∈ S, ∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ) = u r := by
    intro r hr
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
      by_cases htr : t = r
      · have hq1 : q = 1 := by simp [q, htr, Nat.div_self hr_pos]
        simp [htr, hq1]
      · have hqne1 : q ≠ 1 := by
          intro hq1
          have := Nat.mul_div_cancel' hrt
          rw [show t / r = 1 from hq1, mul_one] at this
          exact htr this.symm
        simp [htr, hqne1]
    rw [Finset.sum_congr rfl hcollapse]
    simp [Finset.mem_filter.mpr ⟨hr, dvd_rfl⟩]
  have hquad : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) = 1 / G := by
    have hexpand : ∑ m₁ ∈ S, ∑ m₂ ∈ S, lam m₁ * lam m₂ / (Nat.lcm m₁ m₂ : ℝ) =
        ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
          if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0 := by
      refine Finset.sum_congr rfl fun m₁ hm₁ => Finset.sum_congr rfl fun m₂ hm₂ => ?_
      have h1 := lcm_inv_eq_sum_totient_aux (hS_pos m₁ hm₁) (hS_pos m₂ hm₂)
      have hdiv_sub : (Nat.gcd m₁ m₂).divisors ⊆ S := by
        intro r hr
        have hdvd := Nat.dvd_of_mem_divisors hr
        have hr1 : r ∣ m₁ := hdvd.trans (Nat.gcd_dvd_left _ _)
        have hr_pos : 0 < r := Nat.pos_of_dvd_of_pos hr1 (hS_pos m₁ hm₁)
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hr_pos,
          (Nat.le_of_dvd (hS_pos m₁ hm₁) hr1).trans (hS_le m₁ hm₁)⟩,
          (hS_sq m₁ hm₁).squarefree_of_dvd hr1⟩
      have hdiv_eq : (Nat.gcd m₁ m₂).divisors = S.filter (fun r => r ∣ m₁ ∧ r ∣ m₂) := by
        ext r
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨h12, hne⟩
          exact ⟨hdiv_sub (Nat.mem_divisors.mpr ⟨Nat.dvd_gcd h12.1 h12.2, hne⟩), h12⟩
        · rintro ⟨_, h12⟩
          exact ⟨h12, (Nat.gcd_pos_of_pos_left m₂ (hS_pos m₁ hm₁)).ne'⟩
      rw [div_eq_mul_one_div, h1, Finset.mul_sum, hdiv_eq, Finset.sum_filter]
      refine Finset.sum_congr rfl fun r _ => ?_
      split_ifs <;> ring
    rw [hexpand]
    have hswap : ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
        (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) =
        ∑ r ∈ S, (Nat.totient r : ℝ) * (∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ)) ^ 2 := by
      have h1 : ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S,
          (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) =
          ∑ r ∈ S, ∑ m₁ ∈ S, ∑ m₂ ∈ S,
          (if r ∣ m₁ ∧ r ∣ m₂ then (Nat.totient r : ℝ) * (lam m₁ / (m₁ : ℝ)) * (lam m₂ / (m₂ : ℝ)) else 0) := by
        calc ∑ m₁ ∈ S, ∑ m₂ ∈ S, ∑ r ∈ S, _
            = ∑ m₁ ∈ S, ∑ r ∈ S, ∑ m₂ ∈ S, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
          _ = ∑ r ∈ S, ∑ m₁ ∈ S, ∑ m₂ ∈ S, _ := Finset.sum_comm
      rw [h1]
      refine Finset.sum_congr rfl fun r _ => ?_
      rw [sq, Finset.sum_mul, Finset.mul_sum]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun m₁ _ => ?_
      by_cases h1 : r ∣ m₁
      · simp only [h1, true_and, ↓reduceIte]
        refine Finset.sum_congr rfl fun m₂ _ => ?_
        split_ifs <;> ring
      · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]
    rw [hswap]
    have hterm : ∀ r ∈ S,
        (Nat.totient r : ℝ) * (∑ m ∈ S.filter (fun m => r ∣ m), lam m / (m : ℝ)) ^ 2 =
        (1 / G ^ 2) * ((1 : ℝ) / (Nat.totient r : ℝ)) := by
      intro r hr
      rw [hmob_inv r hr]
      dsimp only [u]
      have hmu_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by
        have : (μ r) ^ 2 = 1 := moebius_sq_eq_one_of_sqf (hS_sq r hr)
        exact_mod_cast this
      have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (hS_pos r hr)).ne'
      rw [div_pow, hmu_sq, mul_pow]
      field_simp
    rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
    change (1 / G ^ 2) * G = 1 / G
    field_simp
  exact ⟨hG_pos, hG_ge_log, hlam_one, hquad⟩

private lemma prime_card_le_sieve_sum {x M z : ℕ} {lam : ℕ → ℝ}
    (hz1 : 1 ≤ z) (hzx : z ≤ x / 2) (hlam1 : lam 1 = 1) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD M])).card : ℝ) ≤
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
  intro S
  let B := (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M])
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one⟩
  have hsub : (Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD M]) ⊆
      B.filter (fun n => ∀ d ∈ S, d ∣ n → d = 1) := by
    intro p hp
    obtain ⟨hpIoc, hpp, hpmod⟩ := Finset.mem_filter.mp hp
    refine Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr ⟨hpIoc, hpmod⟩, fun d hd hdp => ?_⟩
    rcases hpp.eq_one_or_self_of_dvd d hdp with rfl | rfl
    · rfl
    · have hgt : x / 2 < d := (Finset.mem_Ioc.mp hpIoc).1
      have hle : d ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hd).1).2
      omega
  have hcard_le : (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD M])).card : ℝ) ≤
      ((B.filter (fun n => ∀ d ∈ S, d ∣ n → d = 1)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  have hsieve : ((B.filter (fun n => ∀ d ∈ S, d ∣ n → d = 1)).card : ℝ) ≤
      ∑ n ∈ B, (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 := by
    have hle : ∑ n ∈ B, (if ∀ d ∈ S, d ∣ n → d = 1 then (1 : ℝ) else 0) ≤
        ∑ n ∈ B, (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 := by
      refine Finset.sum_le_sum fun n _ => ?_
      split_ifs with hgood
      · have hfilt : S.filter (fun d => d ∣ n) = {1} := by
          ext d
          simp only [Finset.mem_filter, Finset.mem_singleton]
          constructor
          · rintro ⟨hdS, hdn⟩; exact hgood d hdS hdn
          · rintro rfl; exact ⟨h1S, one_dvd n⟩
        rw [hfilt, Finset.sum_singleton, hlam1, one_pow]
      · exact sq_nonneg _
    simpa [Finset.sum_boole] using hle
  have hexp : ∑ n ∈ B, (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 =
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    have hstep1 : ∀ n ∈ B, (∑ d ∈ S.filter (fun d => d ∣ n), lam d) ^ 2 =
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, if Nat.lcm d₁ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
      intro n _
      rw [sq, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Finset.sum_filter]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      by_cases h1 : d₁ ∣ n
      · simp only [h1, ↓reduceIte]
        refine Finset.sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : d₂ ∣ n
        · simp [h2, Nat.lcm_dvd h1 h2]
        · have : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h2 ((Nat.dvd_lcm_right d₁ d₂).trans h)
          simp [h2, this]
      · simp only [h1, ↓reduceIte]
        symm
        apply Finset.sum_eq_zero
        intro d₂ _
        have : ¬ Nat.lcm d₁ d₂ ∣ n := fun h => h1 ((Nat.dvd_lcm_left d₁ d₂).trans h)
        simp [this]
    rw [Finset.sum_congr rfl hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_comm]
    have hfilt : B.filter (fun n => Nat.lcm d₁ d₂ ∣ n) =
        (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ Nat.lcm d₁ d₂ ∣ n) := by
      ext n; simp [B, and_assoc]
    rw [hfilt]
  exact hcard_le.trans (hsieve.trans hexp.le)

private lemma filter_empty_of_not_coprime {x M D : ℕ} (hnc : ¬ Nat.Coprime D M) :
    (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD M] ∧ D ∣ n) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro n _ ⟨hmod, hDn⟩
  have hcop_n : Nat.Coprime n M := by
    rw [Nat.Coprime, hmod.gcd_eq, Nat.gcd_one_left]
  exact hnc (hcop_n.coprime_dvd_left hDn)

private lemma log_z_ratio_bound {u : ℕ} (hu : 2 ^ 500 ≤ u) :
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    2 ≤ z ∧ z ≤ x / 2 ∧
      (1 : ℝ) / Real.log (z : ℝ) ≤ (2005 / 1000 : ℝ) / Real.log (x : ℝ) := by
  intro x z
  have hu2 : 2 ≤ u := le_trans (by
    calc 2 = 2 ^ 1 := (pow_one 2).symm
      _ ≤ 2 ^ 500 := Nat.pow_le_pow_right (by omega) (by omega)) hu
  have hx_ge : 8192 ≤ x := by
    dsimp only [x]
    calc 8192 = 2 ^ 13 := by norm_num
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlogx_ge : (4500 : ℝ) ≤ Real.log (x : ℝ) := by
    have h1 : ((2 ^ 500 : ℕ) : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    have h2 : Real.log ((2 ^ 500 : ℕ) : ℝ) ≤ Real.log (u : ℝ) :=
      Real.log_le_log (by positivity) h1
    have h3 : Real.log ((2 ^ 500 : ℕ) : ℝ) = 500 * Real.log 2 := by
      push_cast
      rw [Real.log_pow]
      ring
    have hlog2 : (693 / 1000 : ℝ) < Real.log 2 := by
      linarith [Real.log_two_gt_d9]
    have hlogu : (3465 / 10 : ℝ) ≤ Real.log (u : ℝ) := by linarith
    have hlogx_eq : Real.log (x : ℝ) = 13 * Real.log (u : ℝ) := by
      dsimp only [x]
      push_cast
      rw [Real.log_pow]
      ring
    linarith
  have hrpow_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := by
    have hlog_ge : Real.log 2 ≤ (499 / 1000 : ℝ) * Real.log (x : ℝ) := by
      have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
      linarith
    have h1 : Real.exp (Real.log 2) ≤ Real.exp ((499 / 1000 : ℝ) * Real.log (x : ℝ)) :=
      Real.exp_le_exp.mpr hlog_ge
    rw [Real.exp_log (by positivity)] at h1
    rwa [Real.rpow_def_of_pos hx_pos, mul_comm]
  have hz2 : 2 ≤ z := Nat.le_floor hrpow_ge2
  have hzx : z ≤ x / 2 := by
    have h1 : (z : ℝ) ≤ (x : ℝ) ^ (499 / 1000 : ℝ) := Nat.floor_le (by positivity)
    have h2 : (x : ℝ) ^ (499 / 1000 : ℝ) ≤ (x : ℝ) ^ (1 / 2 : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le hx_ge1 (by norm_num)
    have h3 : (x : ℝ) ^ (1 / 2 : ℝ) ≤ (x : ℝ) / 4 := by
      have hsq : ((x : ℝ) ^ (1 / 2 : ℝ)) ^ 2 ≤ ((x : ℝ) / 4) ^ 2 := by
        rw [← Real.rpow_natCast ((x : ℝ) ^ (1 / 2 : ℝ)) 2, ← Real.rpow_mul hx_pos.le]
        have h12 : (1 / 2 : ℝ) * ((2 : ℕ) : ℝ) = 1 := by norm_num
        rw [h12, Real.rpow_one]
        have hx16 : (16 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 16 ≤ x by omega)
        nlinarith
      exact le_of_pow_le_pow_left₀ (by norm_num) (by positivity) hsq
    have h4 : (z : ℝ) ≤ (x : ℝ) / 4 := h1.trans (h2.trans h3)
    have h5 : 4 * z ≤ x := by
      have : (4 * z : ℝ) ≤ (x : ℝ) := by linarith
      exact_mod_cast this
    omega
  have hlogz_ge : (1000 / 2005 : ℝ) * Real.log (x : ℝ) ≤ Real.log (z : ℝ) := by
    have hz_gt : (x : ℝ) ^ (499 / 1000 : ℝ) - 1 < (z : ℝ) := by
      have := Nat.lt_floor_add_one ((x : ℝ) ^ (499 / 1000 : ℝ))
      linarith
    have hhalf_le : (1 / 2 : ℝ) * (x : ℝ) ^ (499 / 1000 : ℝ) ≤ (z : ℝ) := by linarith
    have hlog_le := Real.log_le_log (by positivity : (0 : ℝ) < (1 / 2 : ℝ) * (x : ℝ) ^ (499 / 1000 : ℝ)) hhalf_le
    rw [Real.log_mul (by positivity) (by positivity), Real.log_rpow hx_pos,
      one_div, Real.log_inv] at hlog_le
    have hlog2 : Real.log 2 < 1 := by linarith [Real.log_two_lt_d9]
    linarith
  have hlogz_pos : 0 < Real.log (z : ℝ) := by linarith
  have hratio : (1 : ℝ) / Real.log (z : ℝ) ≤ (2005 / 1000 : ℝ) / Real.log (x : ℝ) := by
    rw [div_le_div_iff₀ hlogz_pos hlogx_pos]
    linarith
  exact ⟨hz2, hzx, hratio⟩

/-- Coprime-drop correction for universal Selberg weights relative to moduli `a * q`
with `a ∈ A` and `q ∈ Q`. -/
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
    ∀ a ∈ A, ∀ q ∈ Q,
      |∑ d₁ ∈ S, ∑ d₂ ∈ S,
        if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
          lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
        else 0| ≤
      (2 / 1000 : ℝ) / Real.log (x : ℝ)

/-- Average bilinear Selberg sieve error term with universal weights `lam`
pulled outside the sum over `a ∈ A` and `q ∈ Q`. -/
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
        (if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
        else 0) ≤
    (3 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

theorem main :
    H1 → H2 → OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2
  obtain ⟨U₁, hU₁⟩ := h1
  obtain ⟨U₂, hU₂⟩ := h2
  refine ⟨max (max U₁ U₂) (2 ^ 500), fun u hu => ?_⟩
  have hu₁ : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu₂ : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu500 : 2 ^ 500 ≤ u := le_trans (le_max_right _ _) hu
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
  obtain ⟨hz2, hzx, hlog_ratio⟩ := log_z_ratio_bound hu500
  change 2 ≤ z at hz2
  change z ≤ x / 2 at hzx
  change (1 : ℝ) / Real.log (z : ℝ) ≤ (2005 / 1000 : ℝ) / Real.log (x : ℝ) at hlog_ratio
  have hz1 : 1 ≤ z := by omega
  obtain ⟨hG_pos, hlogz_le_G, hlam1, hquad⟩ := universal_selberg_props hz1
  have hx_ge2 : 2 ≤ x := by
    have hu2 : 2 ≤ u := le_trans (by
      calc 2 = 2 ^ 1 := (pow_one 2).symm
        _ ≤ 2 ^ 500 := Nat.pow_le_pow_right (by omega) (by omega)) hu500
    dsimp only [x]
    calc 2 ≤ 2 ^ 13 := by norm_num
      _ ≤ u ^ 13 := Nat.pow_le_pow_left hu2 13
  have hx_pos : (0 : ℝ) < (x : ℝ) := by exact_mod_cast (show 0 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hlogz_pos : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
  -- Step 1: Upper bound prime count by universal Selberg sum
  have hstep1 :
      ∑ a ∈ A, ∑ q ∈ Q,
        (((Finset.Ioc (x / 2) x).filter (fun p => p.Prime ∧ p ≡ 1 [MOD (a * q)])).card : ℝ) ≤
      ∑ a ∈ A, ∑ q ∈ Q, ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((Finset.Ioc (x / 2) x).filter
          (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) :=
    Finset.sum_le_sum fun a _ => Finset.sum_le_sum fun q _ =>
      prime_card_le_sieve_sum hz1 hzx hlam1
  -- Step 2: Algebraic decomposition into Main Term - Coprime Drop + Universal Error Term
  have hdecomp :
      ∑ a ∈ A, ∑ q ∈ Q, ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        (((Finset.Ioc (x / 2) x).filter
          (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
      ((x : ℝ) / 2) * (1 / G) *
        (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / ((a * q : ℕ) : ℝ)) -
      ((x : ℝ) / 2) * ∑ a ∈ A, ∑ q ∈ Q, ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
        (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          else 0) +
      ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
        ∑ a ∈ A, ∑ q ∈ Q,
          (if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            ((((Finset.Ioc (x / 2) x).filter
              (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
              - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0) := by
    have herr_swap :
        ∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ *
          ∑ a ∈ A, ∑ q ∈ Q,
            (if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
            else 0) =
        ∑ a ∈ A, ∑ q ∈ Q, ∑ d₁ ∈ S, ∑ d₂ ∈ S,
          (if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            lam d₁ * lam d₂ *
              ((((Finset.Ioc (x / 2) x).filter
                (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
          else 0) := by
      have h1' : ∀ d₁ ∈ S, ∀ d₂ ∈ S,
          lam d₁ * lam d₂ *
            ∑ a ∈ A, ∑ q ∈ Q,
              (if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
                ((((Finset.Ioc (x / 2) x).filter
                  (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                  - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
              else 0) =
          ∑ a ∈ A, ∑ q ∈ Q,
            (if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ *
                ((((Finset.Ioc (x / 2) x).filter
                  (fun n => n ≡ 1 [MOD (a * q)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
                  - ((x : ℝ) / 2) / (((a * q) * Nat.lcm d₁ d₂ : ℕ) : ℝ))
            else 0) := by
        intro d₁ _ d₂ _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun q _ => ?_
        split_ifs <;> ring
      rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => h1' d₁ hd₁ d₂ hd₂]
      calc ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ a ∈ A, ∑ q ∈ Q, _
          = ∑ d₁ ∈ S, ∑ a ∈ A, ∑ d₂ ∈ S, ∑ q ∈ Q, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ A, ∑ d₁ ∈ S, ∑ d₂ ∈ S, ∑ q ∈ Q, _ := Finset.sum_comm
        _ = ∑ a ∈ A, ∑ d₁ ∈ S, ∑ q ∈ Q, ∑ d₂ ∈ S, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ a ∈ A, ∑ q ∈ Q, ∑ d₁ ∈ S, ∑ d₂ ∈ S, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [herr_swap]
    have hmt_rew :
        ((x : ℝ) / 2) * (1 / G) *
          (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / ((a * q : ℕ) : ℝ)) =
        ∑ a ∈ A, ∑ q ∈ Q, ((x : ℝ) / 2) * ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)) := by
      rw [hquad, Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    have hdrop_rew :
        ((x : ℝ) / 2) * ∑ a ∈ A, ∑ q ∈ Q, ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
            else 0) =
        ∑ a ∈ A, ∑ q ∈ Q, ((x : ℝ) / 2) * ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
            else 0) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun q _ => by ring
    rw [hmt_rew, hdrop_rew, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.mul_sum, Finset.mul_sum]
    simp_rw [Finset.mul_sum]
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₁ _ => ?_
    rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hcop : Nat.Coprime (Nat.lcm d₁ d₂) (a * q)
    · rw [if_neg (not_not.mpr hcop), if_pos hcop, mul_zero, sub_zero]
      push_cast
      ring
    · rw [if_pos hcop, if_neg hcop, add_zero, sub_self,
        filter_empty_of_not_coprime hcop, Finset.card_empty, Nat.cast_zero, mul_zero]
  -- Helper: 1 / (a * q) ≤ 1 / φ(a * q) for a ∈ A, q ∈ Q
  have hinv_le : ∀ a ∈ A, ∀ q ∈ Q,
      (1 : ℝ) / ((a * q : ℕ) : ℝ) ≤ (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    intro a ha q hq
    obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
    obtain ⟨hprod, _⟩ := Finset.mem_filter.mp hmem
    obtain ⟨hr₁, hr₂⟩ := Finset.mem_product.mp hprod
    have hr₁p : r₁.Prime := (Finset.mem_filter.mp hr₁).2.1
    have hr₂p : r₂.Prime := (Finset.mem_filter.mp hr₂).2.1
    have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
    have hpos : 0 < r₁ * r₂ * q := Nat.mul_pos (Nat.mul_pos hr₁p.pos hr₂p.pos) hqp.pos
    have hphipos : (0 : ℝ) < (Nat.totient (r₁ * r₂ * q) : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr hpos
    have hle : (Nat.totient (r₁ * r₂ * q) : ℝ) ≤ ((r₁ * r₂ * q : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_le (r₁ * r₂ * q)
    exact one_div_le_one_div_of_le hphipos hle
  have hsum_inv_le :
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / ((a * q : ℕ) : ℝ) ≤
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) :=
    Finset.sum_le_sum fun a ha => Finset.sum_le_sum fun q hq => hinv_le a ha q hq
  -- Step 3: Bound Main Term
  have hinvG_le : (1 : ℝ) / G ≤ (2005 / 1000 : ℝ) / Real.log (x : ℝ) :=
    (one_div_le_one_div_of_le hlogz_pos hlogz_le_G).trans hlog_ratio
  have hMT_le :
      ((x : ℝ) / 2) * (1 / G) *
        (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / ((a * q : ℕ) : ℝ)) ≤
      (2005 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have h1' : ((x : ℝ) / 2) * (1 / G) *
          (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / ((a * q : ℕ) : ℝ)) ≤
        ((x : ℝ) / 2) * ((2005 / 1000 : ℝ) / Real.log (x : ℝ)) *
          (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hinvG_le (by positivity)) hsum_inv_le
        (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
    linarith [show ((x : ℝ) / 2) * ((2005 / 1000 : ℝ) / Real.log (x : ℝ)) *
        (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)) =
        (2005 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        (∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)) by ring]
  -- Step 4: Bound Coprime-Drop Term via H1
  have hdrop_le :
      -(((x : ℝ) / 2) * ∑ a ∈ A, ∑ q ∈ Q, ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
        (∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          else 0)) ≤
      (2 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have hinner :
        -(∑ a ∈ A, ∑ q ∈ Q, ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
          (∑ d₁ ∈ S, ∑ d₂ ∈ S,
            if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
              lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
            else 0)) ≤
        ((2 / 1000 : ℝ) / Real.log (x : ℝ)) *
          ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun a ha => ?_
      rw [← Finset.sum_neg_distrib, Finset.mul_sum]
      refine Finset.sum_le_sum fun q hq => ?_
      have habs := hU₁ u hu₁ a ha q hq
      have hneg : -(∑ d₁ ∈ S, ∑ d₂ ∈ S,
          if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
            lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
          else 0) ≤ (2 / 1000 : ℝ) / Real.log (x : ℝ) :=
        (neg_le_abs _).trans habs
      calc -(((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
            (∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
                lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
              else 0))
          = ((1 : ℝ) / ((a * q : ℕ) : ℝ)) *
            -(∑ d₁ ∈ S, ∑ d₂ ∈ S,
              if ¬ Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then
                lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ)
              else 0) := by ring
        _ ≤ ((1 : ℝ) / ((a * q : ℕ) : ℝ)) * ((2 / 1000 : ℝ) / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_left hneg (by positivity)
        _ ≤ ((1 : ℝ) / (Nat.totient (a * q) : ℝ)) * ((2 / 1000 : ℝ) / Real.log (x : ℝ)) :=
            mul_le_mul_of_nonneg_right (hinv_le a ha q hq) (by positivity)
        _ = ((2 / 1000 : ℝ) / Real.log (x : ℝ)) * ((1 : ℝ) / (Nat.totient (a * q) : ℝ)) := by ring
    have hmul := mul_le_mul_of_nonneg_left hinner (by positivity : (0 : ℝ) ≤ (x : ℝ) / 2)
    linarith [show ((x : ℝ) / 2) * (((2 / 1000 : ℝ) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)) =
        (2 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) by ring]
  -- Step 5: Bound Universal Error Term via H2
  have hET_le := hU₂ u hu₂
  -- Combine all three bounds
  have hcomb :
      (2005 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) +
      (2 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) +
      (3 / 1000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) =
      (201 / 100 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by ring
  linarith [hstep1, hdecomp, hMT_le, hdrop_le, hET_le, hcomb]

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1
