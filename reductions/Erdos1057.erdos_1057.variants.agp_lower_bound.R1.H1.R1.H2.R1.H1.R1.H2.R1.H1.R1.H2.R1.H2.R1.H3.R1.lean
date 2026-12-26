import OMAReductions.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1
import Mathlib

-- Reduction Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1.H3.R1
-- Credit: @bigdegenenergy

/-!
Exact Selberg odd-coprime quadratic form replacement and divisor-scale decomposition
of the deep bulk odd-progression discrepancy (`H3` of
`Erdos1057.erdos_1057.variants.agp_lower_bound.R1.H1.R1.H2.R1.H1.R1.H2.R1.H1.R1.H2.R1.H2.R1`).

Inside `main`, we prove completely:
1. Exact Selberg odd-coprime quadratic form upper bound: for `M = r₁ * r₂ * q` with
   distinct odd primes `100 ≤ r₁ < r₂ < q`,
   `Q_{2M} := ∑_{d₁, d₂ ∈ Sodd, Coprime (lcm d₁ d₂) M} lam d₁ * lam d₂ / lcm d₁ d₂`
   satisfies `Q_{2M} ≤ 2 / G + 30 / ((r₁ - 1) * G)`.
   (Proved via Mobius inversion, exact `G = 2 * G₁ + G₂` parity decomposition, and
   divisor counting on `2 * r₁ * r₂ * q`.)
2. Asymptotic replacement of the mismatched main term `(x / 2) / ((a * q) * G)` by the
   exact Selberg main term `((x / 2) / (2 * a * q)) * Q_{2 a q}`, with total error
   at most `(1 / 16000) * RHS_scale`.
3. Exact `lcm`-grouping collapse of the centered discrepancy into a single sum over odd
   squarefree divisors `D ∈ [1, z^2]` with Selberg weights
   `c D = ∑_{d₁, d₂ ∈ Sodd, lcm d₁ d₂ = D} lam d₁ * lam d₂`, partitioned into three scales:
   * `H1`: Tiny-divisor regime `1 ≤ D ≤ (Nat.log 2 x)^3`.
   * `H2`: Below-sqrt regime `(Nat.log 2 x)^3 < D ≤ z` (Large Sieve / Bombieri-Vinogradov scale).
   * `H3`: Beyond-sqrt regime `z < D ≤ z^2` (Bombieri-Friedlander-Iwaniec dispersion scale).
-/

namespace OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1

open Finset Real Filter ArithmeticFunction
open scoped BigOperators Classical ArithmeticFunction.Moebius ArithmeticFunction.zeta

private lemma moebius_sq_eq_one_of_sqf {k : ℕ} (hk : Squarefree k) : (μ k) ^ 2 = 1 := by
  rw [ArithmeticFunction.moebius_apply_of_squarefree hk, ← pow_mul, mul_comm, pow_mul]
  norm_num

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

/-- Exact diagonal formula for the coprime-restricted universal Selberg quadratic form. -/
private lemma selberg_quad_coprime_eq_diag {z M₂ : ℕ} (hz : 1 ≤ z) (hM₂ : 1 ≤ M₂) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let SM : Finset ℕ := S.filter (fun m => Nat.Coprime m M₂)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ r ∈ SM, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) *
        (∑ t ∈ M₂.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z),
          (1 : ℝ) / (Nat.totient t : ℝ)) ^ 2 := by
  intro S SM G lam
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
  have hdiag : ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) =
      ∑ r ∈ SM, (Nat.totient r : ℝ) * (∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ)) ^ 2 := by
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
          have hrcop : Nat.Coprime r M₂ := (Finset.mem_filter.mp hd₁).2.coprime_dvd_left h12.1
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
  let T : ℕ → Finset ℕ := fun r => M₂.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z)
  have hy_eval : ∀ r ∈ SM,
      ∑ d ∈ SM.filter (fun d => r ∣ d), lam d / (d : ℝ) =
      (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ∑ t ∈ T r, (1 : ℝ) / (Nat.totient t : ℝ) := by
    intro r hr
    obtain ⟨hrS, hrcop⟩ := Finset.mem_filter.mp hr
    have hr_pos : 0 < r := hS_pos r hrS
    have hr_sq : Squarefree r := hS_sq r hrS
    have hcop_ind : ∀ d ∈ S.filter (fun d => r ∣ d),
        (if Nat.Coprime d M₂ then lam d / (d : ℝ) else 0) =
        ∑ t ∈ M₂.divisors, if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0 := by
      intro d hd
      have hd_pos : 0 < d := hS_pos d (Finset.mem_filter.mp hd).1
      have hg_pos : 0 < Nat.gcd d M₂ := Nat.gcd_pos_of_pos_left M₂ hd_pos
      have hdiv_eq : (Nat.gcd d M₂).divisors = M₂.divisors.filter (fun t => t ∣ d) := by
        ext t
        simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff]
        constructor
        · rintro ⟨⟨htd, htM⟩, _⟩
          exact ⟨⟨htM, (by omega : M₂ ≠ 0)⟩, htd⟩
        · rintro ⟨⟨htM, _⟩, htd⟩
          exact ⟨⟨htd, htM⟩, hg_pos.ne'⟩
      have hmoeb : ∑ t ∈ (Nat.gcd d M₂).divisors, μ t = if Nat.gcd d M₂ = 1 then 1 else 0 := by
        have h := congrFun (congrArg DFunLike.coe ArithmeticFunction.moebius_mul_coe_zeta) (Nat.gcd d M₂)
        rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at h
        exact h
      have hsum_real : ∑ t ∈ M₂.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ) =
          if Nat.Coprime d M₂ then 1 else 0 := by
        rw [← hdiv_eq, ← Int.cast_sum, hmoeb]
        by_cases hcop : Nat.Coprime d M₂
        · have hg1 : Nat.gcd d M₂ = 1 := hcop
          rw [if_pos hg1, if_pos hcop, Int.cast_one]
        · have hg1 : Nat.gcd d M₂ ≠ 1 := hcop
          rw [if_neg hg1, if_neg hcop, Int.cast_zero]
      calc (if Nat.Coprime d M₂ then lam d / (d : ℝ) else 0)
          = (if Nat.Coprime d M₂ then (1 : ℝ) else 0) * (lam d / (d : ℝ)) := by split_ifs <;> ring
        _ = (∑ t ∈ M₂.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ)) * (lam d / (d : ℝ)) := by rw [hsum_real]
        _ = ∑ t ∈ M₂.divisors.filter (fun t => t ∣ d), ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) := Finset.sum_mul _ _ _
        _ = ∑ t ∈ M₂.divisors, if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0 := Finset.sum_filter _ _
    have hfilt_eq : SM.filter (fun d => r ∣ d) = (S.filter (fun d => r ∣ d)).filter (fun d => Nat.Coprime d M₂) := by
      ext d
      simp only [SM, Finset.mem_filter]
      tauto
    rw [hfilt_eq, Finset.sum_filter, Finset.sum_congr rfl hcop_ind, Finset.sum_comm]
    have hterm_t : ∀ t ∈ M₂.divisors,
        (∑ d ∈ S.filter (fun d => r ∣ d), if t ∣ d then ((μ t : ℤ) : ℝ) * (lam d / (d : ℝ)) else 0) =
        if Squarefree t ∧ r * t ≤ z then
          (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ((1 : ℝ) / (Nat.totient t : ℝ))
        else 0 := by
      intro t ht
      have htM : t ∣ M₂ := Nat.dvd_of_mem_divisors ht
      have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htM (by omega)
      have hcop_rt : Nat.Coprime r t := hrcop.coprime_dvd_right htM
      have hlcm_eq : Nat.lcm r t = r * t := hcop_rt.lcm_eq_mul
      have hfilt_rt : (S.filter (fun d => r ∣ d)).filter (fun d => t ∣ d) = S.filter (fun d => r * t ∣ d) := by
        ext d
        simp only [Finset.mem_filter]
        constructor
        · rintro ⟨⟨hdS, hrd⟩, htd⟩
          exact ⟨hdS, hlcm_eq ▸ Nat.lcm_dvd hrd htd⟩
        · rintro ⟨hdS, hrtd⟩
          exact ⟨⟨hdS, (dvd_mul_right r t).trans hrtd⟩, (dvd_mul_left t r).trans hrtd⟩
      rw [← Finset.sum_filter, hfilt_rt, ← Finset.mul_sum]
      by_cases hcond : Squarefree t ∧ r * t ≤ z
      · rw [if_pos hcond]
        have hrt_pos : 0 < r * t := Nat.mul_pos hr_pos ht_pos
        have hrt_sq : Squarefree (r * t) := (Nat.squarefree_mul hcop_rt).mpr ⟨hr_sq, hcond.1⟩
        have hrtS : r * t ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hrt_pos, hcond.2⟩, hrt_sq⟩
        rw [selberg_mobius_inv (r * t) hrtS]
        have hmu_mul : μ (r * t) = μ r * μ t := isMultiplicative_moebius.map_mul_of_coprime hcop_rt
        have hmu_t_sq : ((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) = 1 := by
          have : (μ t) ^ 2 = 1 := moebius_sq_eq_one_of_sqf hcond.1
          have h1 : ((μ t : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast this
          linarith [sq ((μ t : ℤ) : ℝ)]
        have hphi_mul : (Nat.totient (r * t) : ℝ) = (Nat.totient r : ℝ) * (Nat.totient t : ℝ) := by
          rw [Nat.totient_mul hcop_rt, Nat.cast_mul]
        rw [hmu_mul, Int.cast_mul, hphi_mul]
        calc ((μ t : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) * ((μ t : ℤ) : ℝ) /
              (G * ((Nat.totient r : ℝ) * (Nat.totient t : ℝ))))
            = (((μ t : ℤ) : ℝ) * ((μ t : ℤ) : ℝ)) * ((μ r : ℤ) : ℝ) /
              (G * (Nat.totient r : ℝ) * (Nat.totient t : ℝ)) := by ring
          _ = (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ))) * ((1 : ℝ) / (Nat.totient t : ℝ)) := by
              rw [hmu_t_sq]; ring
      · rw [if_neg hcond]
        have hempty : S.filter (fun d => r * t ∣ d) = ∅ := by
          rw [Finset.filter_eq_empty_iff]
          intro d hdS hrtd
          apply hcond
          refine ⟨(hS_sq d hdS).squarefree_of_dvd ((dvd_mul_left t r).trans hrtd), ?_⟩
          exact (Nat.le_of_dvd (hS_pos d hdS) hrtd).trans (hS_le d hdS)
        rw [hempty, Finset.sum_empty, mul_zero]
    rw [Finset.sum_congr rfl hterm_t, ← Finset.sum_filter, ← Finset.mul_sum]
  refine Finset.sum_congr rfl fun r hr => ?_
  rw [hy_eval r hr]
  have hrS : r ∈ S := (Finset.mem_filter.mp hr).1
  have hr_pos : 0 < r := hS_pos r hrS
  have hphi_ne : (Nat.totient r : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hr_pos).ne'
  have hG_ne : G ≠ 0 := hG_pos.ne'
  have hmu_sq : ((μ r : ℤ) : ℝ) ^ 2 = 1 := by exact_mod_cast moebius_sq_eq_one_of_sqf (hS_sq r hrS)
  rw [mul_pow, div_pow, hmu_sq]
  dsimp only [T]
  field_simp [hphi_ne, hG_ne]

/-- Exact parity decomposition `G = 2 * G₁ + G₂` for the universal Selberg normalizer. -/
private lemma selberg_G_parity_split {z : ℕ} :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let G₁ : ℝ := ∑ r ∈ Sodd.filter (fun r => 2 * r ≤ z), (1 : ℝ) / (Nat.totient r : ℝ)
    let G₂ : ℝ := ∑ r ∈ Sodd.filter (fun r => ¬ (2 * r ≤ z)), (1 : ℝ) / (Nat.totient r : ℝ)
    G = 2 * G₁ + G₂ := by
  intro S Sodd G G₁ G₂
  have hsplit_S : G = (∑ r ∈ Sodd, (1 : ℝ) / (Nat.totient r : ℝ)) +
      (∑ r ∈ S.filter (fun d => 2 ∣ d), (1 : ℝ) / (Nat.totient r : ℝ)) := by
    dsimp only [G, Sodd]
    rw [add_comm]
    exact (Finset.sum_filter_add_sum_filter_not S (fun d => 2 ∣ d)
      (fun r => (1 : ℝ) / (Nat.totient r : ℝ))).symm
  have hsplit_odd : ∑ r ∈ Sodd, (1 : ℝ) / (Nat.totient r : ℝ) = G₁ + G₂ :=
    (Finset.sum_filter_add_sum_filter_not Sodd (fun r => 2 * r ≤ z)
      (fun r => (1 : ℝ) / (Nat.totient r : ℝ))).symm
  have heven_eq : ∑ r ∈ S.filter (fun d => 2 ∣ d), (1 : ℝ) / (Nat.totient r : ℝ) = G₁ := by
    dsimp only [G₁]
    refine Finset.sum_nbij (fun r => r / 2) ?_ ?_ ?_ ?_
    · intro r hr
      obtain ⟨hrS, h2r⟩ := Finset.mem_filter.mp hr
      obtain ⟨hrIcc, hr_sq⟩ := Finset.mem_filter.mp hrS
      obtain ⟨hr1, hrz⟩ := Finset.mem_Icc.mp hrIcc
      have hk_pos : 0 < r / 2 := Nat.div_pos (Nat.le_of_dvd (by omega) h2r) (by omega)
      have hk_le : r / 2 ≤ z := (Nat.div_le_self r 2).trans hrz
      have hk_sq : Squarefree (r / 2) := hr_sq.squarefree_of_dvd (Nat.div_dvd_of_dvd h2r)
      have hk_odd : ¬ (2 ∣ r / 2) := by
        intro h2k
        have h4r : 2 * 2 ∣ r := by
          obtain ⟨m, hm⟩ := h2k
          refine ⟨m, ?_⟩
          have := Nat.mul_div_cancel' h2r
          linarith
        have h2u : IsUnit (2 : ℕ) := hr_sq 2 h4r
        rw [Nat.isUnit_iff] at h2u
        omega
      have h2k_le : 2 * (r / 2) ≤ z := by
        rw [Nat.mul_div_cancel' h2r]
        exact hrz
      exact Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hk_sq⟩, hk_odd⟩, h2k_le⟩
    · intro r₁ hr₁ r₂ hr₂ heq
      dsimp only at heq
      have h1 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₁).2
      have h2 := Nat.mul_div_cancel' (Finset.mem_filter.mp hr₂).2
      rw [heq] at h1
      exact h1.symm.trans h2
    · intro k hk
      obtain ⟨hkOdd, h2k_le⟩ := Finset.mem_filter.mp hk
      obtain ⟨hkS, hk_odd⟩ := Finset.mem_filter.mp hkOdd
      obtain ⟨hkIcc, hk_sq⟩ := Finset.mem_filter.mp hkS
      have hk_pos : 0 < k := (Finset.mem_Icc.mp hkIcc).1
      have hcop : Nat.Coprime 2 k := Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd
      have h2k_sq : Squarefree (2 * k) :=
        (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_two.squarefree, hk_sq⟩
      refine ⟨2 * k, Finset.mem_filter.mpr ⟨Finset.mem_filter.mpr
        ⟨Finset.mem_Icc.mpr ⟨by omega, h2k_le⟩, h2k_sq⟩, dvd_mul_right 2 k⟩,
        Nat.mul_div_cancel_left k (by omega)⟩
    · intro r hr
      obtain ⟨hrS, h2r⟩ := Finset.mem_filter.mp hr
      have hr_sq : Squarefree r := (Finset.mem_filter.mp hrS).2
      have hk_odd : ¬ (2 ∣ r / 2) := by
        intro h2k
        have h4r : 2 * 2 ∣ r := by
          obtain ⟨m, hm⟩ := h2k
          refine ⟨m, ?_⟩
          have := Nat.mul_div_cancel' h2r
          linarith
        have h2u : IsUnit (2 : ℕ) := hr_sq 2 h4r
        rw [Nat.isUnit_iff] at h2u
        omega
      have hcop : Nat.Coprime 2 (r / 2) := Nat.prime_two.coprime_iff_not_dvd.mpr hk_odd
      have hphi : Nat.totient r = Nat.totient (r / 2) := by
        conv_lhs => rw [← Nat.mul_div_cancel' h2r]
        rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two]
        simp
      rw [hphi]
  linarith

/-- Upper bound on the odd-coprime universal Selberg quadratic form for a product of
three distinct large odd primes `M = r₁ * r₂ * q`. -/
private lemma selberg_quad_odd_triple_le {z r₁ r₂ q : ℕ} (hz : 1 ≤ z)
    (hr₁ : r₁.Prime) (hr₂ : r₂.Prime) (hq : q.Prime)
    (h100 : 100 ≤ r₁) (h12 : r₁ < r₂) (h2q : r₂ < q) :
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let M : ℕ := r₁ * r₂ * q
    (∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) ≤
      (2 : ℝ) / G + (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G) := by
  intro S Sodd G lam M
  set M₂ : ℕ := 2 * M
  have hM_pos : 1 ≤ M := Nat.mul_pos (Nat.mul_pos hr₁.pos hr₂.pos) hq.pos
  have hM₂_pos : 1 ≤ M₂ := by omega
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1 : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1
    linarith
  set SM : Finset ℕ := S.filter (fun m => Nat.Coprime m M₂)
  have hSM_eq : SM = Sodd.filter (fun m => Nat.Coprime m M) := by
    ext m
    simp only [SM, Sodd, M₂, Finset.mem_filter, Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hmS, hc2, hcM⟩
      exact ⟨⟨hmS, fun h2m => by
        have := Nat.dvd_gcd h2m dvd_rfl
        rw [hc2.gcd_eq_one] at this
        omega⟩, hcM⟩
    · rintro ⟨⟨hmS, h2m⟩, hcM⟩
      exact ⟨hmS, (Nat.prime_two.coprime_iff_not_dvd.mpr h2m).symm, hcM⟩
  have hcop_lcm : ∀ d₁ d₂ : ℕ, Nat.Coprime (Nat.lcm d₁ d₂) M ↔ Nat.Coprime d₁ M ∧ Nat.Coprime d₂ M := by
    intro d₁ d₂
    constructor
    · intro h
      exact ⟨h.coprime_dvd_left (Nat.dvd_lcm_left d₁ d₂), h.coprime_dvd_left (Nat.dvd_lcm_right d₁ d₂)⟩
    · rintro ⟨h1, h2⟩
      have hdvd : Nat.lcm d₁ d₂ ∣ d₁ * d₂ := ⟨Nat.gcd d₁ d₂, by linarith [Nat.gcd_mul_lcm d₁ d₂]⟩
      exact (h1.mul_left h2).coprime_dvd_left hdvd
  have hLHS_eq : (∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.Coprime (Nat.lcm d₁ d₂) M then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0) =
      ∑ d₁ ∈ SM, ∑ d₂ ∈ SM, lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) := by
    rw [hSM_eq]
    simp_rw [hcop_lcm]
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
      refine Finset.sum_eq_zero fun d₂ _ => ?_
      rw [if_neg (fun h => h1 h.1)]
  rw [hLHS_eq, selberg_quad_coprime_eq_diag hz hM₂_pos]
  -- Pairwise coprimality of 2, r₁, r₂, q and card(M₂.divisors) = 16
  have hc21 : Nat.Coprime 2 r₁ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr₁).mp h; omega)
  have hc22 : Nat.Coprime 2 r₂ := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hr₂).mp h; omega)
  have hc2q : Nat.Coprime 2 q := Nat.prime_two.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h; omega)
  have hc12 : Nat.Coprime r₁ r₂ := hr₁.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq hr₁ hr₂).mp h; omega)
  have hc1q : Nat.Coprime r₁ q := hr₁.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq hr₁ hq).mp h; omega)
  have hc2_q : Nat.Coprime r₂ q := hr₂.coprime_iff_not_dvd.mpr (by
    intro h; have := (Nat.prime_dvd_prime_iff_eq hr₂ hq).mp h; omega)
  have hM₂_sq : Squarefree M₂ := by
    have hsq12 : Squarefree (r₁ * r₂) := (Nat.squarefree_mul hc12).mpr ⟨hr₁.squarefree, hr₂.squarefree⟩
    have hsqM : Squarefree M := (Nat.squarefree_mul (hc1q.mul_left hc2_q)).mpr ⟨hsq12, hq.squarefree⟩
    exact (Nat.squarefree_mul ((hc21.mul_right hc22).mul_right hc2q)).mpr ⟨Nat.prime_two.squarefree, hsqM⟩
  have hdiv_card : M₂.divisors.card = 16 := by
    have hcop_2_M : Nat.Coprime 2 M := (hc21.mul_right hc22).mul_right hc2q
    have hcop_12_q : Nat.Coprime (r₁ * r₂) q := hc1q.mul_left hc2_q
    have h1 : M₂.divisors.card = (2 : ℕ).divisors.card * M.divisors.card := by
      dsimp only [M₂]
      rw [hcop_2_M.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]
    have h2 : M.divisors.card = (r₁ * r₂).divisors.card * q.divisors.card := by
      dsimp only [M]
      rw [hcop_12_q.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]
    have h3 : (r₁ * r₂).divisors.card = r₁.divisors.card * r₂.divisors.card := by
      rw [hc12.divisors_mul, Finset.card_map, Finset.card_attach, Finset.card_product]
    have hp_card : ∀ p : ℕ, p.Prime → p.divisors.card = 2 := fun p hp => by
      rw [hp.divisors, Finset.card_pair hp.ne_one.symm]
    rw [h1, h2, h3, hp_card 2 Nat.prime_two, hp_card r₁ hr₁, hp_card r₂ hr₂, hp_card q hq]
  -- Bound the squared inner divisor sum for each r ∈ SM
  have hinner_bd : ∀ r ∈ SM,
      (∑ t ∈ M₂.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z), (1 : ℝ) / (Nat.totient t : ℝ)) ^ 2 ≤
      if 2 * r ≤ z then 4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) else 1 := by
    intro r hr
    have hrS : r ∈ S := (Finset.mem_filter.mp hr).1
    have hr_pos : 0 < r := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).1
    have hr_le : r ≤ z := (Finset.mem_Icc.mp (Finset.mem_filter.mp hrS).1).2
    by_cases h2r : 2 * r ≤ z
    · rw [if_pos h2r]
      let T := M₂.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z)
      have hsplit : ∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ) =
          (∑ t ∈ T.filter (fun t => t ∣ 2), (1 : ℝ) / (Nat.totient t : ℝ)) +
          (∑ t ∈ T.filter (fun t => ¬ (t ∣ 2)), (1 : ℝ) / (Nat.totient t : ℝ)) :=
        (Finset.sum_filter_add_sum_filter_not T (fun t => t ∣ 2) _).symm
      have hpart1 : ∑ t ∈ T.filter (fun t => t ∣ 2), (1 : ℝ) / (Nat.totient t : ℝ) ≤ 2 := by
        have hsub : T.filter (fun t => t ∣ 2) ⊆ {1, 2} := by
          intro t ht
          have ht2 : t ∣ 2 := (Finset.mem_filter.mp ht).2
          have ht_mem : t ∈ (2 : ℕ).divisors := Nat.mem_divisors.mpr ⟨ht2, by norm_num⟩
          rw [Nat.prime_two.divisors] at ht_mem
          exact ht_mem
        calc ∑ t ∈ T.filter (fun t => t ∣ 2), (1 : ℝ) / (Nat.totient t : ℝ)
            ≤ ∑ t ∈ ({1, 2} : Finset ℕ), (1 : ℝ) / (Nat.totient t : ℝ) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = 2 := by
              rw [Finset.sum_pair (by norm_num : (1 : ℕ) ≠ 2)]
              simp [Nat.totient_one, Nat.totient_prime Nat.prime_two]
              norm_num
      have hpart2 : ∑ t ∈ T.filter (fun t => ¬ (t ∣ 2)), (1 : ℝ) / (Nat.totient t : ℝ) ≤
          (14 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) := by
        have hcard_le : (T.filter (fun t => ¬ (t ∣ 2))).card ≤ 14 := by
          have hsub : T.filter (fun t => ¬ (t ∣ 2)) ⊆ M₂.divisors.filter (fun t => ¬ (t ∣ 2)) := by
            intro t ht
            obtain ⟨htT, hnt2⟩ := Finset.mem_filter.mp ht
            exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp htT).1, hnt2⟩
          have h1mem : 1 ∈ M₂.divisors.filter (fun t => t ∣ 2) :=
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨one_dvd M₂, by omega⟩, one_dvd 2⟩
          have h2mem : 2 ∈ M₂.divisors.filter (fun t => t ∣ 2) :=
            Finset.mem_filter.mpr ⟨Nat.mem_divisors.mpr ⟨dvd_mul_right 2 M, by omega⟩, dvd_rfl⟩
          have hcard2 : 2 ≤ (M₂.divisors.filter (fun t => t ∣ 2)).card := by
            have hsub2 : ({1, 2} : Finset ℕ) ⊆ M₂.divisors.filter (fun t => t ∣ 2) := by
              intro t ht
              rcases Finset.mem_insert.mp ht with rfl | ht'
              · exact h1mem
              · rcases Finset.mem_singleton.mp ht' with rfl
                exact h2mem
            calc 2 = ({1, 2} : Finset ℕ).card := (Finset.card_pair (by norm_num)).symm
              _ ≤ (M₂.divisors.filter (fun t => t ∣ 2)).card := Finset.card_le_card hsub2
          have hsum_card : (M₂.divisors.filter (fun t => t ∣ 2)).card +
              (M₂.divisors.filter (fun t => ¬ (t ∣ 2))).card = M₂.divisors.card := by
            simpa using Finset.sum_filter_add_sum_filter_not M₂.divisors (fun t => t ∣ 2) (fun _ => (1 : ℕ))
          have := Finset.card_le_card hsub
          omega
        have hterm_le : ∀ t ∈ T.filter (fun t => ¬ (t ∣ 2)),
            (1 : ℝ) / (Nat.totient t : ℝ) ≤ (1 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) := by
          intro t ht
          obtain ⟨htT, hnt2⟩ := Finset.mem_filter.mp ht
          have htM₂ : t ∣ M₂ := Nat.dvd_of_mem_divisors (Finset.mem_filter.mp htT).1
          have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htM₂ (by omega)
          have ht_sq : Squarefree t := hM₂_sq.squarefree_of_dvd htM₂
          have hex_p : ∃ p : ℕ, p.Prime ∧ r₁ ≤ p ∧ p ∣ t := by
            by_contra! hno
            have hc1 : Nat.Coprime t r₁ := (hr₁.coprime_iff_not_dvd.mpr (hno r₁ hr₁ le_rfl)).symm
            have hc2 : Nat.Coprime t r₂ := (hr₂.coprime_iff_not_dvd.mpr (hno r₂ hr₂ h12.le)).symm
            have hcq : Nat.Coprime t q := (hq.coprime_iff_not_dvd.mpr (hno q hq (h12.trans h2q).le)).symm
            have hcM : Nat.Coprime t M := (hc1.mul_right hc2).mul_right hcq
            exact hnt2 (hcM.dvd_of_dvd_mul_right htM₂)
          obtain ⟨p, hp, hr₁p, hpt⟩ := hex_p
          have hcop_pt : Nat.Coprime p (t / p) := by
            rw [Nat.coprime_iff_gcd_eq_one]
            have hg : Nat.gcd p (t / p) * Nat.gcd p (t / p) ∣ t := by
              have h1 := mul_dvd_mul (Nat.gcd_dvd_left p (t / p)) (Nat.gcd_dvd_right p (t / p))
              rwa [Nat.mul_div_cancel' hpt] at h1
            exact Nat.isUnit_iff.mp (ht_sq _ hg)
          have hphi_ge : r₁ - 1 ≤ Nat.totient t := by
            have htp_pos : 0 < t / p := Nat.div_pos (Nat.le_of_dvd ht_pos hpt) hp.pos
            have hphi_tp : 1 ≤ Nat.totient (t / p) := Nat.totient_pos.mpr htp_pos
            have hphi_eq : Nat.totient t = (p - 1) * Nat.totient (t / p) := by
              conv_lhs => rw [← Nat.mul_div_cancel' hpt]
              rw [Nat.totient_mul hcop_pt, Nat.totient_prime hp]
            calc r₁ - 1 ≤ p - 1 := by omega
              _ = (p - 1) * 1 := (mul_one _).symm
              _ ≤ (p - 1) * Nat.totient (t / p) := Nat.mul_le_mul_left _ hphi_tp
              _ = Nat.totient t := hphi_eq.symm
          exact one_div_le_one_div_of_le (by exact_mod_cast (show 0 < r₁ - 1 by omega))
            (by exact_mod_cast hphi_ge)
        calc ∑ t ∈ T.filter (fun t => ¬ (t ∣ 2)), (1 : ℝ) / (Nat.totient t : ℝ)
            ≤ ∑ _t ∈ T.filter (fun t => ¬ (t ∣ 2)), (1 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) :=
              Finset.sum_le_sum hterm_le
          _ = ((T.filter (fun t => ¬ (t ∣ 2))).card : ℝ) * ((1 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) := by
              rw [Finset.sum_const, nsmul_eq_mul]
          _ ≤ (14 : ℝ) * ((1 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) :=
              mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_le) (by positivity)
          _ = (14 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) := by ring
      have hsum_nn : 0 ≤ ∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ) :=
        Finset.sum_nonneg fun _ _ => by positivity
      have hsum_le : ∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ) ≤ 2 + (14 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) := by
        linarith
      have hsq_le : (∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ)) ^ 2 ≤
          (2 + (14 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) ^ 2 :=
        pow_le_pow_left₀ hsum_nn hsum_le 2
      have hr₁_ge : (99 : ℝ) ≤ ((r₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 99 ≤ r₁ - 1 by omega)
      have hinv_le : (196 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) ^ 2 ≤ (4 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) := by
        have hpos : (0 : ℝ) < ((r₁ - 1 : ℕ) : ℝ) := by linarith
        rw [div_le_div_iff₀ (sq_pos_of_pos hpos) hpos]
        nlinarith
      have hexp : (2 + (14 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) ^ 2 =
          4 + (56 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) + (196 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) ^ 2 := by ring
      have hadd : (56 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) + (4 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) =
          (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) := by ring
      change (∑ t ∈ T, (1 : ℝ) / (Nat.totient t : ℝ)) ^ 2 ≤ 4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)
      linarith only [hsq_le, hexp, hinv_le, hadd]
    · rw [if_neg h2r]
      have hT_eq : M₂.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z) = {1} := by
        ext t
        simp only [Finset.mem_filter, Nat.mem_divisors, Finset.mem_singleton]
        constructor
        · rintro ⟨⟨htM₂, _⟩, _, hrt⟩
          have ht_pos : 0 < t := Nat.pos_of_dvd_of_pos htM₂ (by omega)
          by_contra hne1
          have ht2 : 2 ≤ t := by omega
          have : 2 * r ≤ r * t := by nlinarith
          omega
        · rintro rfl
          exact ⟨⟨one_dvd M₂, by omega⟩, squarefree_one, by linarith⟩
      rw [hT_eq, Finset.sum_singleton]
      simp [Nat.totient_one]
  -- Bound the full diagonal sum using SM ⊆ Sodd and G = 2 * G₁ + G₂
  set G₁ : ℝ := ∑ r ∈ Sodd.filter (fun r => 2 * r ≤ z), (1 : ℝ) / (Nat.totient r : ℝ)
  set G₂ : ℝ := ∑ r ∈ Sodd.filter (fun r => ¬ (2 * r ≤ z)), (1 : ℝ) / (Nat.totient r : ℝ)
  have hG_eq : G = 2 * G₁ + G₂ := selberg_G_parity_split
  have hG₁_nn : 0 ≤ G₁ := Finset.sum_nonneg fun _ _ => by positivity
  have hG₂_nn : 0 ≤ G₂ := Finset.sum_nonneg fun _ _ => by positivity
  have hSM_sub : SM ⊆ Sodd := by rw [hSM_eq]; exact Finset.filter_subset _ _
  have hbound1 :
      ∑ r ∈ SM, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) *
        (∑ t ∈ M₂.divisors.filter (fun t => Squarefree t ∧ r * t ≤ z),
          (1 : ℝ) / (Nat.totient t : ℝ)) ^ 2 ≤
      ∑ r ∈ Sodd, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) *
        (if 2 * r ≤ z then 4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) else 1) := by
    calc ∑ r ∈ SM, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) * _
        ≤ ∑ r ∈ SM, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) *
            (if 2 * r ≤ z then 4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) else 1) :=
          Finset.sum_le_sum fun r hr =>
            mul_le_mul_of_nonneg_left (hinner_bd r hr) (by positivity)
      _ ≤ ∑ r ∈ Sodd, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) *
            (if 2 * r ≤ z then 4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) else 1) :=
          Finset.sum_le_sum_of_subset_of_nonneg hSM_sub fun r _ _ => by
            refine mul_nonneg (by positivity) ?_
            split_ifs <;> positivity
  have hbound2 :
      ∑ r ∈ Sodd, ((1 : ℝ) / (G ^ 2 * (Nat.totient r : ℝ))) *
        (if 2 * r ≤ z then 4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) else 1) =
      ((4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) / G ^ 2) * G₁ + (1 / G ^ 2) * G₂ := by
    rw [← Finset.sum_filter_add_sum_filter_not Sodd (fun r => 2 * r ≤ z)]
    congr 1
    · dsimp only [G₁]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [if_pos (Finset.mem_filter.mp hr).2]
      ring
    · dsimp only [G₂]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun r hr => ?_
      rw [if_neg (Finset.mem_filter.mp hr).2]
      ring
  have hbound3 :
      ((4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) / G ^ 2) * G₁ + (1 / G ^ 2) * G₂ ≤
      (2 : ℝ) / G + (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G) := by
    have h2G₁ : 2 * G₁ ≤ G := by linarith
    have hG_ne : G ≠ 0 := hG_pos.ne'
    have hpartA : (4 / G ^ 2) * G₁ + (1 / G ^ 2) * G₂ ≤ (2 : ℝ) / G := by
      have heq : (4 / G ^ 2) * G₁ + (1 / G ^ 2) * G₂ =
          (2 * (2 * G₁ + G₂) - G₂) / G ^ 2 := by ring
      rw [heq, ← hG_eq]
      have h1 : (2 * G - G₂) / G ^ 2 ≤ (2 * G) / G ^ 2 :=
        div_le_div_of_nonneg_right (by linarith) (sq_nonneg G)
      have h2 : (2 * G) / G ^ 2 = (2 : ℝ) / G := by field_simp [hG_ne]
      linarith
    have hpartB : (((60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) / G ^ 2) * G₁ ≤
        (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G) := by
      have hpos_r : (0 : ℝ) < ((r₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r₁ - 1 by omega)
      have h1 : (((60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) / G ^ 2) * G₁ =
          ((30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G ^ 2)) * (2 * G₁) := by ring
      have h2 : ((30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G ^ 2)) * (2 * G₁) ≤
          ((30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G ^ 2)) * G :=
        mul_le_mul_of_nonneg_left h2G₁ (by positivity)
      have h3 : ((30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G ^ 2)) * G =
          (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G) := by field_simp [hG_ne, hpos_r.ne']
      linarith
    linarith [show ((4 + (60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) / G ^ 2) * G₁ + (1 / G ^ 2) * G₂ =
      ((4 / G ^ 2) * G₁ + (1 / G ^ 2) * G₂) +
      (((60 : ℝ) / ((r₁ - 1 : ℕ) : ℝ)) / G ^ 2) * G₁ by ring]
  exact hbound1.trans (hbound2.le.trans hbound3)

private lemma filter_empty_of_not_coprime_odd {x M D : ℕ} (hnc : ¬ Nat.Coprime D M) :
    (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * M)] ∧ D ∣ n) = ∅ := by
  rw [Finset.filter_eq_empty_iff]
  intro n _ ⟨hmod, hdvd⟩
  apply hnc
  rw [Nat.coprime_iff_gcd_eq_one]
  set g := Nat.gcd D M
  have hgD : g ∣ D := Nat.gcd_dvd_left D M
  have hgM : g ∣ M := Nat.gcd_dvd_right D M
  have hgn : g ∣ n := hgD.trans hdvd
  have hmodg : n ≡ 1 [MOD g] := (hmod.of_dvd (dvd_mul_left M 2)).of_dvd hgM
  have hn_mod_g : n % g = 0 := Nat.mod_eq_zero_of_dvd hgn
  have h1_mod_g : 1 % g = 0 := by rw [← hn_mod_g]; exact hmodg.symm
  exact Nat.eq_one_of_dvd_one (Nat.dvd_of_mod_eq_zero h1_mod_g)

private lemma sum_count_eq_sum_selberg_sq_odd {x z M : ℕ} (lam : ℕ → ℝ) :
    let Sodd : Finset ℕ := ((Finset.Icc 1 z).filter Squarefree).filter (fun d => ¬ 2 ∣ d)
    ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then
        lam d₁ * lam d₂ *
          (((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * M)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
      else 0) =
    ∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * M)]),
      (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2 := by
  intro Sodd
  have hdrop : ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      (if Nat.Coprime (Nat.lcm d₁ d₂) M then
        lam d₁ * lam d₂ *
          (((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * M)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ)
      else 0) =
      ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
        lam d₁ * lam d₂ *
          (((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * M)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) := by
    refine Finset.sum_congr rfl fun d₁ _ => Finset.sum_congr rfl fun d₂ _ => ?_
    by_cases hcop : Nat.Coprime (Nat.lcm d₁ d₂) M
    · rw [if_pos hcop]
    · rw [if_neg hcop, filter_empty_of_not_coprime_odd hcop, Finset.card_empty, Nat.cast_zero, mul_zero]
  rw [hdrop]
  let Nset := (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * M)])
  have hexp : ∀ d₁ ∈ Sodd, ∀ d₂ ∈ Sodd,
      lam d₁ * lam d₂ *
        (((Finset.Ioc (x / 2) x).filter
          (fun n => n ≡ 1 [MOD (2 * M)] ∧ Nat.lcm d₁ d₂ ∣ n)).card : ℝ) =
      ∑ n ∈ Nset, if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0 := by
    intro d₁ _ d₂ _
    have hfilt : (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * M)] ∧ Nat.lcm d₁ d₂ ∣ n) =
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
  have hswap : ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, ∑ n ∈ Nset, (if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0) =
      ∑ n ∈ Nset, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, (if d₁ ∣ n ∧ d₂ ∣ n then lam d₁ * lam d₂ else 0) := by
    calc ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, ∑ n ∈ Nset, _
        = ∑ d₁ ∈ Sodd, ∑ n ∈ Nset, ∑ d₂ ∈ Sodd, _ := Finset.sum_congr rfl fun _ _ => Finset.sum_comm
      _ = ∑ n ∈ Nset, ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, _ := Finset.sum_comm
  rw [hswap]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [sq, Finset.sum_mul]
  simp_rw [Finset.mul_sum, Finset.sum_filter]
  refine Finset.sum_congr rfl fun d₁ _ => ?_
  by_cases h1 : d₁ ∣ n
  · simp only [h1, true_and, ↓reduceIte]
  · simp only [h1, false_and, ↓reduceIte, Finset.sum_const_zero]

private lemma lcm_mem_Dset {z d₁ d₂ : ℕ}
    (hd₁ : d₁ ∈ ((Finset.Icc 1 z).filter Squarefree).filter (fun d => ¬ 2 ∣ d))
    (hd₂ : d₂ ∈ ((Finset.Icc 1 z).filter Squarefree).filter (fun d => ¬ 2 ∣ d)) :
    Nat.lcm d₁ d₂ ∈ (Finset.Icc 1 (z * z)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D) := by
  obtain ⟨hd₁S, hodd₁⟩ := Finset.mem_filter.mp hd₁
  obtain ⟨hd₂S, hodd₂⟩ := Finset.mem_filter.mp hd₂
  obtain ⟨hd₁Icc, hsq₁⟩ := Finset.mem_filter.mp hd₁S
  obtain ⟨hd₂Icc, hsq₂⟩ := Finset.mem_filter.mp hd₂S
  obtain ⟨h1_pos, h1_le⟩ := Finset.mem_Icc.mp hd₁Icc
  obtain ⟨h2_pos, h2_le⟩ := Finset.mem_Icc.mp hd₂Icc
  set g := Nat.gcd d₁ d₂
  set e₂ := d₂ / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left d₂ h1_pos
  have hge₂ : g * e₂ = d₂ := Nat.mul_div_cancel' (Nat.gcd_dvd_right d₁ d₂)
  have hlcm_eq : Nat.lcm d₁ d₂ = d₁ * e₂ := by
    have hmul : g * Nat.lcm d₁ d₂ = g * (d₁ * e₂) := by
      calc g * Nat.lcm d₁ d₂ = d₁ * d₂ := Nat.gcd_mul_lcm d₁ d₂
        _ = d₁ * (g * e₂) := by rw [hge₂]
        _ = g * (d₁ * e₂) := by ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos hmul
  have hcop : Nat.Coprime d₁ e₂ := by
    rw [Nat.coprime_iff_gcd_eq_one]
    by_contra hne
    obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
    have hp1 : p ∣ d₁ := hpd.trans (Nat.gcd_dvd_left d₁ e₂)
    have hpe₂ : p ∣ e₂ := hpd.trans (Nat.gcd_dvd_right d₁ e₂)
    have hp2 : p ∣ d₂ := hpe₂.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂))
    have hpg : p ∣ g := Nat.dvd_gcd hp1 hp2
    have hpp : p * p ∣ d₂ := by
      have := mul_dvd_mul hpg hpe₂
      rwa [hge₂] at this
    exact hp.not_isUnit (hsq₂ p hpp)
  have he₂_sq : Squarefree e₂ := hsq₂.squarefree_of_dvd (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂))
  have hlcm_sq : Squarefree (Nat.lcm d₁ d₂) := by
    rw [hlcm_eq]
    exact (Nat.squarefree_mul hcop).mpr ⟨hsq₁, he₂_sq⟩
  have hlcm_odd : ¬ (2 ∣ Nat.lcm d₁ d₂) := by
    rw [hlcm_eq]
    intro h2
    rcases Nat.prime_two.dvd_mul.mp h2 with h | h
    · exact hodd₁ h
    · exact hodd₂ (h.trans (Nat.div_dvd_of_dvd (Nat.gcd_dvd_right d₁ d₂)))
  have hlcm_le : Nat.lcm d₁ d₂ ≤ z * z := by
    rw [hlcm_eq]
    exact Nat.mul_le_mul h1_le ((Nat.div_le_self d₂ g).trans h2_le)
  exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨Nat.lcm_pos h1_pos h2_pos, hlcm_le⟩, hlcm_sq, hlcm_odd⟩

/-- Tiny-divisor regime `1 ≤ D ≤ (Nat.log 2 x)^3` of the centered odd-progression
universal Selberg discrepancy. -/
def H1 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let Dtiny : Finset ℕ := (Finset.Icc 1 (L ^ 3)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
    ∑ D ∈ Dtiny, c D *
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (if Nat.Coprime D (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
        else 0) ≤
    (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Below-sqrt divisor regime `(Nat.log 2 x)^3 < D ≤ z` (Large Sieve / Bombieri-Vinogradov scale)
of the centered odd-progression universal Selberg discrepancy. -/
def H2 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
    ∑ D ∈ Dlo, c D *
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (if Nat.Coprime D (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
        else 0) ≤
    (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

/-- Beyond-sqrt divisor regime `z < D ≤ z^2` (Bombieri-Friedlander-Iwaniec dispersion scale)
of the centered odd-progression universal Selberg discrepancy. -/
def H3 : Prop :=
  ∃ U₀ : ℕ, ∀ u : ℕ, U₀ ≤ u →
    let x : ℕ := u ^ 13
    let z : ℕ := Nat.floor ((x : ℝ) ^ (499 / 1000 : ℝ))
    let L : ℕ := Nat.log 2 x
    let S : Finset ℕ := (Finset.Icc 1 z).filter Squarefree
    let Sodd : Finset ℕ := S.filter (fun d => ¬ 2 ∣ d)
    let G : ℝ := ∑ r ∈ S, (1 : ℝ) / (Nat.totient r : ℝ)
    let lam : ℕ → ℝ := fun m => (m : ℝ) * ∑ r ∈ S.filter (fun r => m ∣ r),
      ((μ (r / m) : ℤ) : ℝ) * (((μ r : ℤ) : ℝ) / (G * (Nat.totient r : ℝ)))
    let c : ℕ → ℝ := fun D => ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.lcm d₁ d₂ = D then lam d₁ * lam d₂ else 0
    let R : Finset ℕ := (Finset.Icc 1 (u ^ 4)).filter
      (fun r => r.Prime ∧ x ^ 249 < r ^ 1000 ∧ r ^ 2000 ≤ x ^ 499)
    let A : Finset ℕ := ((R ×ˢ R).filter (fun p => p.1 < p.2)).image (fun p => p.1 * p.2)
    let Q : Finset ℕ := (Finset.Ioc (u ^ 4) x).filter (fun q => q.Prime ∧ q ^ 500 < x ^ 251)
    let Dhi : Finset ℕ := (Finset.Ioc z (z * z)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
    ∑ D ∈ Dhi, c D *
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (if Nat.Coprime D (a * q) then
          ((((Finset.Ioc (x / 2) x).filter
            (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
            - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
        else 0) ≤
    (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
      ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)

theorem main :
    H1 → H2 → H3 →
      OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 h3
  obtain ⟨U₁, hU₁⟩ := h1
  obtain ⟨U₂, hU₂⟩ := h2
  obtain ⟨U₃, hU₃⟩ := h3
  refine ⟨max (max U₁ U₂) (max U₃ 200), fun u hu => ?_⟩
  have hu₁ : U₁ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hu
  have hu₂ : U₂ ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hu
  have hu₃ : U₃ ≤ u := le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hu
  have hu200 : 200 ≤ u := le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hu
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
  set Dset : Finset ℕ := (Finset.Icc 1 (z * z)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  set Dtiny : Finset ℕ := (Finset.Icc 1 (L ^ 3)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  set Dlo : Finset ℕ := (Finset.Ioc (L ^ 3) z).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  set Dhi : Finset ℕ := (Finset.Ioc z (z * z)).filter (fun D => Squarefree D ∧ ¬ 2 ∣ D)
  have hu_pos : 0 < u := by omega
  have hx_pos : 0 < x := pow_pos hu_pos 13
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx_pos
  have hx_pos_r : (0 : ℝ) < (x : ℝ) := by exact_mod_cast hx_pos
  have hu6_le_z : u ^ 6 ≤ z := by
    refine Nat.le_floor ?_
    have h1 : (((u ^ 6 : ℕ) : ℝ)) = (u : ℝ) ^ (6 : ℝ) := by
      rw [Nat.cast_pow, ← Real.rpow_natCast]
      norm_num
    have h2 : (x : ℝ) ^ (499 / 1000 : ℝ) = (u : ℝ) ^ ((13 : ℝ) * (499 / 1000 : ℝ)) := by
      dsimp only [x]
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg u)]
      norm_num
    rw [h1, h2]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ u by omega)) (by norm_num)
  have hz1 : 1 ≤ z := le_trans (Nat.one_le_pow 6 u hu_pos) hu6_le_z
  have hz_ge2 : 2 ≤ z := by
    have : 2 ≤ u ^ 6 := by
      calc 2 ≤ 200 ^ 6 := by norm_num
        _ ≤ u ^ 6 := Nat.pow_le_pow_left hu200 6
    omega
  have h1S : 1 ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨le_rfl, hz1⟩, squarefree_one⟩
  have hG_pos : 0 < G := by
    have h1' : (1 : ℝ) / (Nat.totient 1 : ℝ) ≤ G :=
      Finset.single_le_sum (f := fun r => (1 : ℝ) / (Nat.totient r : ℝ))
        (fun _ _ => by positivity) h1S
    simp only [Nat.totient_one, Nat.cast_one, div_one] at h1'
    linarith
  have hG_ge_logz : Real.log (z : ℝ) ≤ G := by
    have h := OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1.BrunTitchmarsh.selberg_G_lower_bound
      (d := 1) le_rfl hz1
    simp only [Nat.totient_one, Nat.cast_one, div_one, one_mul] at h
    have heq : (Finset.Icc 1 z).filter (fun m => Squarefree m ∧ Nat.Coprime m 1) = S := by
      ext m; simp [S]
    rwa [heq] at h
  have hlogx_pos : 0 < Real.log (x : ℝ) := by
    have : (1 : ℝ) < (x : ℝ) := by
      have : 1 < x := by
        calc 1 < 200 ^ 13 := by norm_num
          _ ≤ u ^ 13 := Nat.pow_le_pow_left hu200 13
      exact_mod_cast this
    exact Real.log_pos this
  have hlogz_ge : (1 / 3 : ℝ) * Real.log (x : ℝ) ≤ Real.log (z : ℝ) := by
    have h1 : (x : ℝ) ^ (1 / 3 : ℝ) ≤ (z : ℝ) := by
      have hu13 : (x : ℝ) ^ (1 / 3 : ℝ) = (u : ℝ) ^ ((13 : ℝ) * (1 / 3 : ℝ)) := by
        dsimp only [x]
        rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg u)]
        norm_num
      have hu6 : ((u ^ 6 : ℕ) : ℝ) = (u : ℝ) ^ (6 : ℝ) := by
        rw [Nat.cast_pow, ← Real.rpow_natCast]
        norm_num
      calc (x : ℝ) ^ (1 / 3 : ℝ)
          = (u : ℝ) ^ ((13 : ℝ) * (1 / 3 : ℝ)) := hu13
        _ ≤ (u : ℝ) ^ (6 : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast (show 1 ≤ u by omega)) (by norm_num)
        _ = ((u ^ 6 : ℕ) : ℝ) := hu6.symm
        _ ≤ (z : ℝ) := by exact_mod_cast hu6_le_z
    have h2 := Real.log_le_log (Real.rpow_pos_of_pos hx_pos_r _) h1
    rwa [Real.log_rpow hx_pos_r] at h2
  have hinvG_le : (1 : ℝ) / G ≤ (3 : ℝ) / Real.log (x : ℝ) := by
    have hG_ge : (1 / 3 : ℝ) * Real.log (x : ℝ) ≤ G := hlogz_ge.trans hG_ge_logz
    have h1 := one_div_le_one_div_of_le (mul_pos (by norm_num) hlogx_pos) hG_ge
    linarith [show (1 : ℝ) / ((1 / 3 : ℝ) * Real.log (x : ℝ)) = (3 : ℝ) / Real.log (x : ℝ) by ring]
  -- Check L^3 ≤ z for u ≥ 200
  have hL3_le_z : L ^ 3 ≤ z := by
    have hL_le : L ≤ 13 * u := by
      have hx_lt : x < 2 ^ (13 * u) := by
        dsimp only [x]
        have hu_lt : u < 2 ^ u := Nat.lt_two_pow_self
        calc u ^ 13 < (2 ^ u) ^ 13 := Nat.pow_lt_pow_left hu_lt (by norm_num)
          _ = 2 ^ (u * 13) := (Nat.pow_mul 2 u 13).symm
          _ = 2 ^ (13 * u) := by rw [mul_comm]
      have hlog_lt := Nat.log_lt_of_lt_pow (by omega : x ≠ 0) hx_lt
      omega
    have h1 : L ^ 3 ≤ (13 * u) ^ 3 := Nat.pow_le_pow_left hL_le 3
    have h2 : (13 * u) ^ 3 ≤ u ^ 6 := by
      have h13 : 13 ^ 3 ≤ u ^ 3 := by
        calc 13 ^ 3 ≤ 200 ^ 3 := by norm_num
          _ ≤ u ^ 3 := Nat.pow_le_pow_left hu200 3
      calc (13 * u) ^ 3 = 13 ^ 3 * u ^ 3 := mul_pow 13 u 3
        _ ≤ u ^ 3 * u ^ 3 := Nat.mul_le_mul_right _ h13
        _ = u ^ 6 := by rw [← pow_add]
    exact h1.trans (h2.trans hu6_le_z)
  have hz_le_z2 : z ≤ z * z := Nat.le_mul_self z
  -- Step 1: Main-term replacement bound using selberg_quad_odd_triple_le
  let Qmat : ℕ → ℕ → ℝ := fun a q =>
    ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd,
      if Nat.Coprime (Nat.lcm d₁ d₂) (a * q) then lam d₁ * lam d₂ / (Nat.lcm d₁ d₂ : ℝ) else 0
  have hMT_diff :
      ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G)) ≤
      (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := by
    have hterm : ∀ a ∈ A, ∀ q ∈ Q,
        ((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G) ≤
        (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 : ℝ) / (Nat.totient (a * q) : ℝ)) := by
      intro a ha q hq
      obtain ⟨⟨r₁, r₂⟩, hmem, rfl⟩ := Finset.mem_image.mp ha
      obtain ⟨hprod, hlt12⟩ := Finset.mem_filter.mp hmem
      obtain ⟨hr₁m, hr₂m⟩ := Finset.mem_product.mp hprod
      have hr₁Icc := (Finset.mem_filter.mp hr₁m).1
      have hr₂Icc := (Finset.mem_filter.mp hr₂m).1
      have hr₁p : r₁.Prime := (Finset.mem_filter.mp hr₁m).2.1
      have hr₂p : r₂.Prime := (Finset.mem_filter.mp hr₂m).2.1
      have hr₁_pow : x ^ 249 < r₁ ^ 1000 := (Finset.mem_filter.mp hr₁m).2.2.1
      have hqp : q.Prime := (Finset.mem_filter.mp hq).2.1
      have hq_gt : u ^ 4 < q := (Finset.mem_Ioc.mp (Finset.mem_filter.mp hq).1).1
      have hr₂_le : r₂ ≤ u ^ 4 := (Finset.mem_Icc.mp hr₂Icc).2
      have h2q : r₂ < q := lt_of_le_of_lt hr₂_le hq_gt
      have hr₁_ge_u3 : u ^ 3 ≤ r₁ := by
        by_contra! hlt
        have h1 : r₁ ^ 1000 < (u ^ 3) ^ 1000 := Nat.pow_lt_pow_left hlt (by norm_num)
        have h2 : (u ^ 3) ^ 1000 ≤ x ^ 249 := by
          dsimp only [x]
          rw [← pow_mul, ← pow_mul]
          exact Nat.pow_le_pow_right hu_pos (by norm_num)
        omega
      have hr₁_ge_big : 8000000 ≤ r₁ := by
        calc 8000000 = 200 ^ 3 := by norm_num
          _ ≤ u ^ 3 := Nat.pow_le_pow_left hu200 3
          _ ≤ r₁ := hr₁_ge_u3
      have hQle : Qmat (r₁ * r₂) q ≤ (2 : ℝ) / G + (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G) :=
        selberg_quad_odd_triple_le hz1 hr₁p hr₂p hqp (by omega) hlt12 h2q
      have hM_pos : 0 < r₁ * r₂ * q := Nat.mul_pos (Nat.mul_pos hr₁p.pos hr₂p.pos) hqp.pos
      have hM_pos_r : (0 : ℝ) < ((r₁ * r₂ * q : ℕ) : ℝ) := by exact_mod_cast hM_pos
      have hphi_pos : (0 : ℝ) < (Nat.totient (r₁ * r₂ * q) : ℝ) := by
        exact_mod_cast Nat.totient_pos.mpr hM_pos
      have hinv_le : (1 : ℝ) / ((r₁ * r₂ * q : ℕ) : ℝ) ≤ (1 : ℝ) / (Nat.totient (r₁ * r₂ * q) : ℝ) :=
        one_div_le_one_div_of_le hphi_pos (by exact_mod_cast Nat.totient_le _)
      have hrew1 : ((x : ℝ) / 2) / ((2 * (r₁ * r₂ * q) : ℕ) : ℝ) *
          ((2 : ℝ) / G + (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G)) -
          ((x : ℝ) / 2) / (((r₁ * r₂ * q : ℕ) : ℝ) * G) =
          (15 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) * ((1 : ℝ) / G) *
            ((x : ℝ) / 2) * ((1 : ℝ) / ((r₁ * r₂ * q : ℕ) : ℝ)) := by
        push_cast; ring
      have h15_le : (15 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) ≤ (1 / 48000 : ℝ) := by
        have hpos : (0 : ℝ) < ((r₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < r₁ - 1 by omega)
        have hge : (720000 : ℝ) ≤ ((r₁ - 1 : ℕ) : ℝ) := by exact_mod_cast (show 720000 ≤ r₁ - 1 by omega)
        rw [div_le_iff₀ hpos]
        linarith
      have hx2_nn : (0 : ℝ) ≤ (x : ℝ) / 2 := div_nonneg hx_pos_r.le (by norm_num)
      have h2M_nn : (0 : ℝ) ≤ ((2 * (r₁ * r₂ * q) : ℕ) : ℝ) := Nat.cast_nonneg _
      have hinvG_nn : (0 : ℝ) ≤ (1 : ℝ) / G := div_nonneg zero_le_one hG_pos.le
      have hinvM_nn : (0 : ℝ) ≤ (1 : ℝ) / ((r₁ * r₂ * q : ℕ) : ℝ) := div_nonneg zero_le_one hM_pos_r.le
      have hlog3_nn : (0 : ℝ) ≤ (3 : ℝ) / Real.log (x : ℝ) := div_nonneg (by norm_num) hlogx_pos.le
      calc ((x : ℝ) / 2) / ((2 * (r₁ * r₂ * q) : ℕ) : ℝ) * Qmat (r₁ * r₂) q -
              ((x : ℝ) / 2) / (((r₁ * r₂ * q : ℕ) : ℝ) * G)
          ≤ ((x : ℝ) / 2) / ((2 * (r₁ * r₂ * q) : ℕ) : ℝ) *
              ((2 : ℝ) / G + (30 : ℝ) / (((r₁ - 1 : ℕ) : ℝ) * G)) -
              ((x : ℝ) / 2) / (((r₁ * r₂ * q : ℕ) : ℝ) * G) := by
            linarith [mul_le_mul_of_nonneg_left hQle (div_nonneg hx2_nn h2M_nn)]
        _ = (15 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) * ((1 : ℝ) / G) *
              ((x : ℝ) / 2) * ((1 : ℝ) / ((r₁ * r₂ * q : ℕ) : ℝ)) := hrew1
        _ ≤ (1 / 48000 : ℝ) * ((3 : ℝ) / Real.log (x : ℝ)) *
              ((x : ℝ) / 2) * ((1 : ℝ) / (Nat.totient (r₁ * r₂ * q) : ℝ)) := by
            have hA : (15 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) * ((1 : ℝ) / G) ≤
                (1 / 48000 : ℝ) * ((3 : ℝ) / Real.log (x : ℝ)) :=
              mul_le_mul h15_le hinvG_le hinvG_nn (by norm_num)
            have hB : (15 : ℝ) / ((r₁ - 1 : ℕ) : ℝ) * ((1 : ℝ) / G) * ((x : ℝ) / 2) ≤
                (1 / 48000 : ℝ) * ((3 : ℝ) / Real.log (x : ℝ)) * ((x : ℝ) / 2) :=
              mul_le_mul_of_nonneg_right hA hx2_nn
            exact mul_le_mul hB hinv_le hinvM_nn
              (mul_nonneg (mul_nonneg (by norm_num) hlog3_nn) hx2_nn)
        _ = (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
              ((1 : ℝ) / (Nat.totient (r₁ * r₂ * q) : ℝ)) := by ring
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun a ha => ?_
    rw [Finset.mul_sum]
    calc ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
            (((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))
        ≤ ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
            (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 : ℝ) / (Nat.totient (a * q) : ℝ)) :=
          Finset.sum_le_sum fun q hq => hterm a ha q (Finset.mem_filter.mp hq).1
      _ ≤ ∑ q ∈ Q,
            (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) * ((1 : ℝ) / (Nat.totient (a * q) : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ =>
            mul_nonneg (mul_nonneg (by norm_num)
              (div_nonneg (div_nonneg hx_pos_r.le (by norm_num)) hlogx_pos.le))
              (div_nonneg zero_le_one (Nat.cast_nonneg _))
  -- Step 2: Exact expansion & lcm-grouping collapse of the centered discrepancy
  let E : ℕ → ℕ → ℕ → ℝ := fun D a q =>
    if Nat.Coprime D (a * q) then
      ((((Finset.Ioc (x / 2) x).filter
        (fun n => n ≡ 1 [MOD (2 * (a * q))] ∧ D ∣ n)).card : ℝ)
        - ((x : ℝ) / 2) / ((2 * (a * q) * D : ℕ) : ℝ))
    else 0
  have hcollapse :
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q)) =
      ∑ D ∈ Dset, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q := by
    have hinner_eq : ∀ a ∈ A, ∀ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q) =
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * E (Nat.lcm d₁ d₂) a q := by
      intro a _ q _
      rw [← sum_count_eq_sum_selberg_sq_odd (x := x) (z := z) (M := a * q) lam]
      dsimp only [Qmat, E]
      rw [Finset.mul_sum]
      simp_rw [Finset.mul_sum]
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun d₂ _ => ?_
      split_ifs
      · push_cast; ring
      · ring
    rw [Finset.sum_congr rfl fun a ha => Finset.sum_congr rfl fun q hq => hinner_eq a ha q hq]
    have hswap :
        ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
          ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * E (Nat.lcm d₁ d₂) a q =
        ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ *
          ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E (Nat.lcm d₁ d₂) a q := by
      have hpush : ∀ d₁ ∈ Sodd, ∀ d₂ ∈ Sodd,
          lam d₁ * lam d₂ * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E (Nat.lcm d₁ d₂) a q =
          ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), lam d₁ * lam d₂ * E (Nat.lcm d₁ d₂) a q := by
        intro d₁ _ d₂ _
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [Finset.mul_sum]
      rw [Finset.sum_congr rfl fun d₁ hd₁ => Finset.sum_congr rfl fun d₂ hd₂ => hpush d₁ hd₁ d₂ hd₂]
      calc ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, _
          = ∑ a ∈ A, ∑ d₁ ∈ Sodd, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), ∑ d₂ ∈ Sodd, _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d₁ ∈ Sodd, ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), ∑ d₂ ∈ Sodd, _ :=
            Finset.sum_comm
        _ = ∑ d₁ ∈ Sodd, ∑ a ∈ A, ∑ d₂ ∈ Sodd, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => Finset.sum_comm
        _ = ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), _ :=
            Finset.sum_congr rfl fun _ _ => Finset.sum_comm
    rw [hswap]
    let F : ℕ → ℝ := fun D => ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q
    change ∑ d₁ ∈ Sodd, ∑ d₂ ∈ Sodd, lam d₁ * lam d₂ * F (Nat.lcm d₁ d₂) =
      ∑ D ∈ Dset, c D * F D
    symm
    dsimp only [c]
    simp_rw [Finset.sum_mul, ite_mul, zero_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₁ hd₁ => ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d₂ hd₂ => ?_
    rw [Finset.sum_ite_eq, if_pos (lcm_mem_Dset hd₁ hd₂)]
  -- Step 3: Partition Dset into Dtiny, Dlo, Dhi
  have hD_part : Dset = (Dtiny ∪ Dlo) ∪ Dhi := by
    ext D
    simp only [Dset, Dtiny, Dlo, Dhi, Finset.mem_union, Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]
    constructor
    · rintro ⟨⟨h1, h2⟩, hsq, hodd⟩
      by_cases hA : D ≤ L ^ 3
      · exact Or.inl (Or.inl ⟨⟨h1, hA⟩, hsq, hodd⟩)
      · by_cases hB : D ≤ z
        · exact Or.inl (Or.inr ⟨⟨by omega, hB⟩, hsq, hodd⟩)
        · exact Or.inr ⟨⟨by omega, h2⟩, hsq, hodd⟩
    · rintro ((⟨⟨h1, h2⟩, hsq, hodd⟩ | ⟨⟨h1, h2⟩, hsq, hodd⟩) | ⟨⟨h1, h2⟩, hsq, hodd⟩)
      · exact ⟨⟨h1, h2.trans (hL3_le_z.trans hz_le_z2)⟩, hsq, hodd⟩
      · exact ⟨⟨by omega, h2.trans hz_le_z2⟩, hsq, hodd⟩
      · exact ⟨⟨by omega, h2⟩, hsq, hodd⟩
  have hdisj1 : Disjoint Dtiny Dlo := by
    rw [Finset.disjoint_left]
    intro D h1' h2'
    have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1').1).2
    have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2').1).1
    omega
  have hdisj2 : Disjoint (Dtiny ∪ Dlo) Dhi := by
    rw [Finset.disjoint_left]
    intro D h12 h3'
    have a3 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h3').1).1
    rcases Finset.mem_union.mp h12 with h1' | h2'
    · have a1 := (Finset.mem_Icc.mp (Finset.mem_filter.mp h1').1).2
      omega
    · have a2 := (Finset.mem_Ioc.mp (Finset.mem_filter.mp h2').1).2
      omega
  have hsum_part :
      (∑ D ∈ Dset, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) =
      (∑ D ∈ Dtiny, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) +
      (∑ D ∈ Dlo, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) +
      (∑ D ∈ Dhi, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) := by
    rw [hD_part, Finset.sum_union hdisj2, Finset.sum_union hdisj1]
  -- Step 4: Combine main-term diff + H1 + H2 + H3
  have hsplit_target :
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) =
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q)) +
      (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        (((x : ℝ) / 2) / ((2 * (a * q) : ℕ) : ℝ) * Qmat a q
          - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ => by ring
  have hb1 : (∑ D ∈ Dtiny, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) ≤
      (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := hU₁ u hu₁
  have hb2 : (∑ D ∈ Dlo, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) ≤
      (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := hU₂ u hu₂
  have hb3 : (∑ D ∈ Dhi, c D * ∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6), E D a q) ≤
      (1 / 16000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ) := hU₃ u hu₃
  change (∑ a ∈ A, ∑ q ∈ Q.filter (fun q => a * q ≤ x / L ^ 6),
        ((∑ n ∈ (Finset.Ioc (x / 2) x).filter (fun n => n ≡ 1 [MOD (2 * (a * q))]),
            (∑ d ∈ Sodd.filter (fun d => d ∣ n), lam d) ^ 2)
          - ((x : ℝ) / 2) / (((a * q : ℕ) : ℝ) * G))) ≤
      (1 / 4000 : ℝ) * (((x : ℝ) / 2) / Real.log (x : ℝ)) *
        ∑ a ∈ A, ∑ q ∈ Q, (1 : ℝ) / (Nat.totient (a * q) : ℝ)
  rw [hsplit_target, hcollapse, hsum_part]
  linarith only [hb1, hb2, hb3, hMT_diff]

end OMA.R_Erdos1057_erdos_1057_variants_agp_lower_bound_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H2_R1_H2_R1_H3_R1
