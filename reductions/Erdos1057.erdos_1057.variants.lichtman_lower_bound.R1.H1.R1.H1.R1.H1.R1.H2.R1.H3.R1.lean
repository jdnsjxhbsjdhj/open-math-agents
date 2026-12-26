import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3`
(Quadrilinear stopped Type II sieve estimate for `r in {0, 1}` at fixed endpoint `X = floor(c * x)`).

We reduce the stopped Buchstab sums (for both `r = 0` and `r = 1`) to two canonical analytic
number theory inputs:
1. `H1`: Siegel-Walfisz equidistribution for `U`-rough integers in dyadic intervals `(N, N']`
   with `x^(1/10) <= N <= N' <= 4 * N <= 4 * x`, `U <= 2 * x^(1/7 + 1/1000)`, and `d <= (log x)^B`.
2. `H2`: Lichtman quadrilinear Type II bilinear estimate (Lichtman Proposition 5.1 / Maynard
   Proposition 7.1) for bounded `alpha` on `(M, M']` and Siegel-Walfisz `beta` on `(N, N']` with
   `x^(3/7 - 1/500) <= M, N`, `M' <= 2 * M`, `N' <= 2 * N`, `M' * N' <= 2 * x`.

Inside `main`, we completely formalize:
1. Elementary Euler totient upper bound `sum_{u in box} 1 / phi(q(u)) <= 256`.
2. Divisor-moment Cauchy-Schwarz master bound `error_set_bound` controlling any subset
   `S subseteq (1, X]` of cardinality `O(X / (log x)^80)`.
3. Geometric interval partitions `J_j` of `(z_0, z]` and `A_i` of `(w, w * z]` (relative step
   `eta = (log x)^(-82)`) plus dyadic partition of `b in (X_0 / M_i, X / M_i']`.
4. Exact unified decoupling (parameterized by `D_0 = {1}` for `r = 0` and
   `D_0 = primes in (z, w]` for `r = 1`), showing `W_exact - W_dec` vanishes outside
   `S_low union S_high union S_mf` of cardinality `<= 4 * X / (log x)^80`.
5. Exact Mobius-inversion lift of `H1` to the `k`-coprime Siegel-Walfisz hypothesis of `H2`.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R1.H1.R1.H1.R1.H1.R1.H2.R1.H3.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1

/-- Siegel-Walfisz equidistribution for `U`-rough integers in dyadic intervals `(N, N']`
with `x^(1/10) <= N <= N' <= 4 * N <= 4 * x`, `U <= 2 * x^(1/7 + 1/1000)`, and `d <= (log x)^B`. -/
def H1 : Prop :=
  ∀ (A B : ℕ),
    ∀ᶠ x : ℝ in atTop,
      ∀ (N N' U d r : ℕ),
        x ^ ((1 : ℝ) / 10) ≤ (N : ℝ) → N ≤ N' → N' ≤ 4 * N → (N' : ℝ) ≤ 4 * x →
        (U : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ) →
        1 ≤ d → (d : ℝ) ≤ Real.log x ^ B → Nat.Coprime r d →
        |(∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p),
            (1 : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p),
              (1 : ℝ))| ≤
          (N' : ℝ) / Real.log x ^ A

/-- Quadrilinear Type II bilinear estimate (Lichtman Proposition 5.1 / Maynard Proposition 7.1)
for bounded `alpha` on `(M, M']` and Siegel-Walfisz `beta` on `(N, N']`. -/
def H2 : Prop :=
  ∀ θ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ C : ℝ,
    33 / 64 < θ → θ < 17 / 32 →
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 → 1 ≤ C →
    ∀ A : ℕ, ∃ B A' : ℕ,
      ∀ᶠ x : ℝ in atTop,
        let I (a b α : ℝ) := Finset.Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊
        let αr := 1 / 32 - (17 / 32 - θ) / 2
        let αs := 1 / 64 - 3 * (17 / 32 - θ) / 4
        let box := I r₁ r₂ αr ×ˢ (I s₁ s₂ αs ×ˢ (I t₁ t₂ αs ×ˢ I m₁ m₂ (1 - θ)))
        let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
        let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
          (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
          (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
        ∀ (M M' N N' : ℕ) (α β : ℕ → ℝ),
          x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
          x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (N : ℝ) → N ≤ N' → N' ≤ 2 * N →
          ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
          (∀ a ∈ Finset.Ioc M M', |α a| ≤ C) →
          (∀ b ∈ Finset.Ioc N N', |β b| ≤ 1) →
          (∀ (d r k : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log x ^ B → Nat.Coprime r d →
            1 ≤ k → (k : ℝ) ≤ 2 * x →
            |(∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
              ((1 : ℝ) / (Nat.totient d : ℝ)) *
                (∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
              (k.divisors.card : ℝ) * (N' : ℝ) / Real.log x ^ A') →
          |∑ u ∈ box, ∑ a ∈ Finset.Ioc M M', α a *
            ∑ b ∈ Finset.Ioc N N', β b * Δ (a * b) u| ≤
            x / Real.log x ^ A

section Helpers

/- Section 1: Elementary Euler totient upper bound on `box` -/

private lemma totient_mul_ge (a b : ℕ) : Nat.totient a * Nat.totient b ≤ Nat.totient (a * b) := by
  by_cases ha : a = 0
  · simp [ha]
  · by_cases hb : b = 0
    · simp [hb]
    · have hgpos : 0 < a.gcd b := Nat.gcd_pos_of_pos_left b (Nat.pos_of_ne_zero ha)
      have hgtot_pos : 0 < (a.gcd b).totient := Nat.totient_pos.mpr hgpos
      have hgtot_le : (a.gcd b).totient ≤ a.gcd b := Nat.totient_le _
      have heq := Nat.totient_gcd_mul_totient_mul a b
      have hmul : (a.gcd b).totient * (a.totient * b.totient) ≤ (a.gcd b).totient * (a * b).totient := by
        calc (a.gcd b).totient * (a.totient * b.totient)
            ≤ (a.gcd b) * (a.totient * b.totient) := Nat.mul_le_mul_right _ hgtot_le
          _ = a.totient * b.totient * a.gcd b := by ring
          _ = (a.gcd b).totient * (a * b).totient := heq.symm
      exact Nat.le_of_mul_le_mul_left hmul hgtot_pos

private lemma nat_div_totient_eq_powerset_sum {n : ℕ} (hn : 1 ≤ n) :
    (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ n.primeFactors.powerset, ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
  have hprod : ((Nat.totient n : ℝ) * ∏ p ∈ n.primeFactors, (p : ℝ)) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, ((p - 1 : ℕ) : ℝ) := by
    have hnat : ((Nat.totient n * ∏ p ∈ n.primeFactors, p : ℕ) : ℝ) =
        ((n * ∏ p ∈ n.primeFactors, (p - 1) : ℕ) : ℝ) := by
      exact_mod_cast Nat.totient_mul_prod_primeFactors n
    simpa only [Nat.cast_mul, Nat.cast_prod] using hnat
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < n)
  have hpm1_pos : ∀ p ∈ n.primeFactors, (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    exact_mod_cast (by omega : 0 < p - 1)
  have hratio : (n : ℝ) / (Nat.totient n : ℝ) =
      ∏ p ∈ n.primeFactors, ((p : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    rw [Finset.prod_div_distrib, div_eq_div_iff hphi_pos.ne' (Finset.prod_pos hpm1_pos).ne']
    linarith
  rw [hratio]
  have hone : ∀ p ∈ n.primeFactors,
      (p : ℝ) / ((p - 1 : ℕ) : ℝ) = 1 + (1 : ℝ) / ((p - 1 : ℕ) : ℝ) := by
    intro p hp
    have hp2 : 2 ≤ p := (Nat.prime_of_mem_primeFactors hp).two_le
    have hp_cast : (p : ℝ) = ((p - 1 : ℕ) : ℝ) + 1 := by
      have : p = (p - 1) + 1 := by omega
      exact_mod_cast this
    have hne : ((p - 1 : ℕ) : ℝ) ≠ 0 := (hpm1_pos p hp).ne'
    rw [hp_cast]; field_simp
  rw [Finset.prod_congr rfl hone, Finset.prod_one_add]

private lemma sum_div_totient_le (B : ℕ) :
    ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) ≤ 3 * (B : ℝ) := by
  let P := (Finset.Icc 1 B).filter Nat.Prime
  have hsub_pf : ∀ n ∈ Finset.Icc 1 B, n.primeFactors ⊆ P := by
    intro n hn p hp
    have hnI := Finset.mem_Icc.mp hn
    have hpr := Nat.prime_of_mem_primeFactors hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le,
      le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp)) hnI.2⟩, hpr⟩
  have hrewrite : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
      ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) := by
    have hstep1 : ∑ n ∈ Finset.Icc 1 B, (n : ℝ) / (Nat.totient n : ℝ) =
        ∑ n ∈ Finset.Icc 1 B, ∑ T ∈ P.powerset,
          if (∏ p ∈ T, p) ∣ n then ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) else 0 := by
      refine Finset.sum_congr rfl (fun n hn => ?_)
      rw [nat_div_totient_eq_powerset_sum (Finset.mem_Icc.mp hn).1, ← Finset.sum_filter]
      congr 1; ext T; simp only [Finset.mem_powerset, Finset.mem_filter]
      constructor
      · intro hTn
        refine ⟨hTn.trans (hsub_pf n hn), Finset.prod_primes_dvd n
          (fun p hp => (Nat.prime_of_mem_primeFactors (hTn hp)).prime)
          (fun p hp => Nat.dvd_of_mem_primeFactors (hTn hp))⟩
      · rintro ⟨hTP, hdvd⟩ p hpT
        have hp_prime : p.Prime := (Finset.mem_filter.mp (hTP hpT)).2
        exact Nat.mem_primeFactors.mpr ⟨hp_prime, dvd_trans (Finset.dvd_prod_of_mem _ hpT) hdvd,
          by have := (Finset.mem_Icc.mp hn).1; omega⟩
    rw [hstep1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  rw [hrewrite]
  have hmult_card : ∀ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) ≤
        (B : ℝ) / (∏ p ∈ T, (p : ℝ)) := by
    intro T hTP
    set d := ∏ p ∈ T, p
    have hd_pos : 0 < d := Finset.prod_pos (fun p hp => (Finset.mem_filter.mp (Finset.mem_powerset.mp hTP hp)).2.pos)
    have hcard_nat : ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card ≤ B / d := by
      have himg : (Finset.Icc 1 B).filter (fun n => d ∣ n) ⊆ (Finset.Icc 1 (B / d)).image (fun k => d * k) := by
        intro n hn
        simp only [Finset.mem_filter, Finset.mem_Icc] at hn
        obtain ⟨⟨hn1, hnB⟩, k, rfl⟩ := hn
        exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * k),
          (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnB)⟩, rfl⟩
      calc ((Finset.Icc 1 B).filter (fun n => d ∣ n)).card
          ≤ ((Finset.Icc 1 (B / d)).image (fun k => d * k)).card := Finset.card_le_card himg
        _ ≤ (Finset.Icc 1 (B / d)).card := Finset.card_image_le
        _ ≤ B / d := by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_refl]
    have hcast : (∏ p ∈ T, (p : ℝ)) = (d : ℝ) := by simp [d]
    rw [hcast]
    exact le_trans (by exact_mod_cast hcard_nat) Nat.cast_div_le
  have hbound1 : ∑ T ∈ P.powerset,
      (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
        (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) ≤
      (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
    rw [Finset.prod_one_add, Finset.mul_sum]
    refine Finset.sum_le_sum (fun T hTP => ?_)
    have hprod_nn : 0 ≤ ∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ) :=
      Finset.prod_nonneg (fun _ _ => by positivity)
    calc (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
        ≤ ((B : ℝ) / (∏ p ∈ T, (p : ℝ))) * (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ)) :=
          mul_le_mul_of_nonneg_right (hmult_card T hTP) hprod_nn
      _ = (B : ℝ) * ∏ p ∈ T, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)) := by
          rw [div_mul_eq_mul_div, mul_div_assoc, ← Finset.prod_div_distrib]
          congr 1; refine Finset.prod_congr rfl (fun p _ => by ring)
  have hprod_le_exp : ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) ≤ Real.exp 1 := by
    calc ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))
        ≤ ∏ p ∈ P, Real.exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := by
          refine Finset.prod_le_prod (fun p _ => by positivity) (fun p _ => ?_)
          linarith [Real.add_one_le_exp ((1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ)))]
      _ = Real.exp (∑ p ∈ P, (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := (Real.exp_sum P _).symm
      _ ≤ Real.exp 1 := by
          apply Real.exp_le_exp.mpr
          have hsub2 : P ⊆ Finset.Icc 2 B := by
            intro p hp
            exact Finset.mem_Icc.mpr ⟨(Finset.mem_filter.mp hp).2.two_le, (Finset.mem_Icc.mp (Finset.mem_filter.mp hp).1).2⟩
          have htel : ∑ n ∈ Finset.Icc 2 B, (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) ≤ 1 := by
            induction B with
            | zero => simp
            | succ k ih =>
              by_cases hk : k = 0
              · subst hk; simp
              · by_cases hk1 : k = 1
                · subst hk1; norm_num
                · have htel_eq : ∑ n ∈ Finset.Icc 2 (k + 1), (1 : ℝ) / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) =
                      1 - (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
                    have hk_ge1 : 1 ≤ k := by omega
                    clear ih hsub2 hbound1 hmult_card hrewrite hsub_pf hk hk1
                    induction k, hk_ge1 using Nat.le_induction with
                    | base => norm_num
                    | succ m hm ihm =>
                      rw [Finset.sum_Icc_succ_top (by omega : 2 ≤ m + 1 + 1), ihm]
                      have hm1 : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
                      have hm2 : ((m + 2 : ℕ) : ℝ) ≠ 0 := by positivity
                      have hsub : ((m + 1 + 1 - 1 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) := by norm_cast
                      have hadd : ((m + 1 + 1 : ℕ) : ℝ) = ((m + 2 : ℕ) : ℝ) := by norm_cast
                      rw [hsub, hadd]
                      have hdiff : ((m + 2 : ℕ) : ℝ) = ((m + 1 : ℕ) : ℝ) + 1 := by push_cast; ring
                      field_simp; linarith
                  rw [htel_eq]; have : (0 : ℝ) ≤ 1 / ((k + 1 : ℕ) : ℝ) := by positivity
                  linarith
          exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub2 (fun _ _ _ => by positivity)) htel
  have hexp3 : Real.exp 1 ≤ 3 := le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)
  calc ∑ T ∈ P.powerset,
        (((Finset.Icc 1 B).filter (fun n => (∏ p ∈ T, p) ∣ n)).card : ℝ) *
          (∏ p ∈ T, (1 : ℝ) / ((p - 1 : ℕ) : ℝ))
      ≤ (B : ℝ) * ∏ p ∈ P, (1 + (1 : ℝ) / ((p : ℝ) * ((p - 1 : ℕ) : ℝ))) := hbound1
    _ ≤ (B : ℝ) * 3 := mul_le_mul_of_nonneg_left (le_trans hprod_le_exp hexp3) (Nat.cast_nonneg B)
    _ = 3 * (B : ℝ) := by ring

private lemma sum_Ioc_inv_totient_le {a b Y : ℝ} (ha1 : 1 ≤ a) (hb : b ≤ 9 / 8) (hY : 16 ≤ Y) :
    ∑ n ∈ Finset.Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊, (1 : ℝ) / (Nat.totient n : ℝ) ≤ 4 := by
  have hYpos : 0 < Y := by linarith
  by_cases hb0 : 0 ≤ b
  · have hfloor_pos : 1 ≤ ⌊a * Y⌋₊ := Nat.le_floor (by norm_cast; nlinarith)
    have hsub : Finset.Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊ ⊆ Finset.Icc 1 ⌊b * Y⌋₊ := by
      intro n hn; have h := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have hle_n : ∀ n ∈ Finset.Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊,
        (1 : ℝ) / (Nat.totient n : ℝ) ≤ ((n : ℝ) / (Nat.totient n : ℝ)) / Y := by
      intro n hn
      have hgt : a * Y < (n : ℝ) := (Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hn).1
      have hYn : Y ≤ (n : ℝ) := by nlinarith
      have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := by
        have : 1 ≤ n := by have := (Finset.mem_Ioc.mp hn).1; omega
        exact_mod_cast Nat.totient_pos.mpr (by omega)
      rw [div_div, div_le_div_iff₀ hphi_pos (by positivity)]
      nlinarith
    calc ∑ n ∈ Finset.Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊, (1 : ℝ) / (Nat.totient n : ℝ)
        ≤ ∑ n ∈ Finset.Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊, ((n : ℝ) / (Nat.totient n : ℝ)) / Y := Finset.sum_le_sum hle_n
      _ = (∑ n ∈ Finset.Ioc ⌊a * Y⌋₊ ⌊b * Y⌋₊, (n : ℝ) / (Nat.totient n : ℝ)) / Y := (Finset.sum_div _ _ _).symm
      _ ≤ (∑ n ∈ Finset.Icc 1 ⌊b * Y⌋₊, (n : ℝ) / (Nat.totient n : ℝ)) / Y :=
          div_le_div_of_nonneg_right
            (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)) hYpos.le
      _ ≤ (3 * ((⌊b * Y⌋₊ : ℕ) : ℝ)) / Y :=
          div_le_div_of_nonneg_right (sum_div_totient_le _) hYpos.le
      _ ≤ (3 * (b * Y)) / Y :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (Nat.floor_le (mul_nonneg hb0 hYpos.le)) (by norm_num)) hYpos.le
      _ = 3 * b := by field_simp
      _ ≤ 4 := by linarith
  · have hfl0 : ⌊b * Y⌋₊ = 0 := Nat.floor_eq_zero.mpr (by nlinarith)
    rw [hfl0, Finset.Ioc_eq_empty (Nat.not_lt_zero _), Finset.sum_empty]
    norm_num

private lemma sum_box_inv_totient_le (Ir Is It Im : Finset ℕ)
    (hr : ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) ≤ 4)
    (hs : ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) ≤ 4)
    (ht : ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) ≤ 4)
    (hm : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4)
    (hrp : ∀ r ∈ Ir, 1 ≤ r) (hsp : ∀ s ∈ Is, 1 ≤ s)
    (htp : ∀ t ∈ It, 1 ≤ t) (hmp : ∀ m ∈ Im, 1 ≤ m) :
    ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 := by
  have hpoint : ∀ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤
        ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
        ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by
    intro u hu
    have hu1 : u.1 ∈ Ir := (Finset.mem_product.mp hu).1
    have hu2 : u.2.1 ∈ Is := (Finset.mem_product.mp (Finset.mem_product.mp hu).2).1
    have hu3 : u.2.2.1 ∈ It := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).1
    have hu4 : u.2.2.2 ∈ Im := (Finset.mem_product.mp (Finset.mem_product.mp (Finset.mem_product.mp hu).2).2).2
    have h1 : 0 < Nat.totient u.1 := Nat.totient_pos.mpr (hrp u.1 hu1)
    have h2 : 0 < Nat.totient u.2.1 := Nat.totient_pos.mpr (hsp u.2.1 hu2)
    have h3 : 0 < Nat.totient u.2.2.1 := Nat.totient_pos.mpr (htp u.2.2.1 hu3)
    have h4 : 0 < Nat.totient u.2.2.2 := Nat.totient_pos.mpr (hmp u.2.2.2 hu4)
    have hle : Nat.totient u.1 * Nat.totient u.2.1 * Nat.totient u.2.2.1 * Nat.totient u.2.2.2 ≤
        Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) := by
      calc Nat.totient u.1 * Nat.totient u.2.1 * Nat.totient u.2.2.1 * Nat.totient u.2.2.2
          ≤ Nat.totient (u.1 * u.2.1) * Nat.totient u.2.2.1 * Nat.totient u.2.2.2 := by
            gcongr; exact totient_mul_ge _ _
        _ ≤ Nat.totient (u.1 * u.2.1 * u.2.2.1) * Nat.totient u.2.2.2 := by
            gcongr; exact totient_mul_ge _ _
        _ ≤ Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) := totient_mul_ge _ _
    have hle_r : (Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
        (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ) ≤
        (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) := by exact_mod_cast hle
    have hprod_pos : (0 : ℝ) < (Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
        (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ) := by positivity
    calc (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
        ≤ 1 / ((Nat.totient u.1 : ℝ) * (Nat.totient u.2.1 : ℝ) *
          (Nat.totient u.2.2.1 : ℝ) * (Nat.totient u.2.2.2 : ℝ)) :=
          one_div_le_one_div_of_le hprod_pos hle_r
      _ = ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) := by ring
  calc ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
        (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ)
      ≤ ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
          ((1 : ℝ) / (Nat.totient u.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.1 : ℝ)) *
          ((1 : ℝ) / (Nat.totient u.2.2.1 : ℝ)) * ((1 : ℝ) / (Nat.totient u.2.2.2 : ℝ)) :=
        Finset.sum_le_sum hpoint
    _ = (∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ)) *
        (∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ)) *
        (∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ)) *
        (∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ)) := by
        rw [Finset.sum_product]
        simp_rw [Finset.sum_product]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
        simp_rw [← Finset.mul_sum, ← Finset.sum_mul]
    _ ≤ 4 * 4 * 4 * 4 := by
        have p1 : 0 ≤ ∑ r ∈ Ir, (1 : ℝ) / (Nat.totient r : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have p2 : 0 ≤ ∑ s ∈ Is, (1 : ℝ) / (Nat.totient s : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have p3 : 0 ≤ ∑ t ∈ It, (1 : ℝ) / (Nat.totient t : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        have p4 : 0 ≤ ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) := Finset.sum_nonneg (fun _ _ => by positivity)
        gcongr
    _ = 256 := by norm_num

/- Section 2: Divisor function moments and Cauchy-Schwarz error-set bound -/

private def tau : ℕ → ℕ → ℕ
  | 0, n => if n = 0 then 0 else 1
  | k + 1, n => ∑ d ∈ n.divisors, tau k d

private lemma tau_zero_right (k : ℕ) : tau k 0 = 0 := by
  cases k with
  | zero => simp [tau]
  | succ k => simp [tau]

private lemma tau_one_eq_card_divisors (n : ℕ) : tau 1 n = n.divisors.card := by
  simp only [tau]
  by_cases hn : n = 0
  · simp [hn]
  · have : ∀ d ∈ n.divisors, (if d = 0 then 0 else 1) = 1 := by
      intro d hd
      have hd0 : d ≠ 0 := Nat.ne_of_gt (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp hd).1 (Nat.pos_of_ne_zero hn))
      simp [hd0]
    rw [Finset.sum_congr rfl this, Finset.sum_const, smul_eq_mul, mul_one]

private lemma tau_mul_le (k a b : ℕ) : tau k (a * b) ≤ tau k a * tau k b := by
  induction k generalizing a b with
  | zero =>
    simp only [tau]
    by_cases ha : a = 0
    · simp [ha]
    · by_cases hb : b = 0
      · simp [hb]
      · simp [ha, hb]
  | succ k ih =>
    simp only [tau]
    have hsub : (a * b).divisors ⊆ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2) := by
      intro d hd
      rw [Nat.mem_divisors] at hd
      obtain ⟨hdab, hab0⟩ := hd
      have ha0 : a ≠ 0 := left_ne_zero_of_mul hab0
      have hb0 : b ≠ 0 := right_ne_zero_of_mul hab0
      obtain ⟨d₁, d₂, hd₁, hd₂, rfl⟩ := Nat.dvd_mul.mp hdab
      exact Finset.mem_image.mpr ⟨(d₁, d₂), Finset.mem_product.mpr
        ⟨Nat.mem_divisors.mpr ⟨hd₁, ha0⟩, Nat.mem_divisors.mpr ⟨hd₂, hb0⟩⟩, rfl⟩
    calc ∑ d ∈ (a * b).divisors, tau k d
        ≤ ∑ d ∈ (a.divisors ×ˢ b.divisors).image (fun p => p.1 * p.2), tau k d :=
          Finset.sum_le_sum_of_subset hsub
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k (p.1 * p.2) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => Nat.zero_le _)
      _ ≤ ∑ p ∈ a.divisors ×ˢ b.divisors, tau k p.1 * tau k p.2 :=
          Finset.sum_le_sum (fun p _ => ih p.1 p.2)
      _ = (∑ x ∈ a.divisors, tau k x) * (∑ y ∈ b.divisors, tau k y) := by
          rw [Finset.sum_product, Finset.sum_mul]
          congr 1; ext x; rw [Finset.mul_sum]

private lemma tau_conv (A B n : ℕ) :
    ∑ d ∈ n.divisors, tau A d * tau B (n / d) = tau (A + B + 1) n := by
  induction B generalizing n with
  | zero =>
    simp only [Nat.add_zero, tau]
    refine Finset.sum_congr rfl (fun d hd => ?_)
    have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
    have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
      ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
       Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
    simp [hnd0]
  | succ B ih =>
    have hstep : A + (B + 1) + 1 = (A + B + 1) + 1 := by omega
    rw [hstep]
    change ∑ d ∈ n.divisors, tau A d * (∑ e ∈ (n / d).divisors, tau B e) =
      ∑ m ∈ n.divisors, tau (A + B + 1) m
    have h1 : ∑ m ∈ n.divisors, tau (A + B + 1) m =
        ∑ m ∈ n.divisors, ∑ d ∈ m.divisors, tau A d * tau B (m / d) :=
      Finset.sum_congr rfl (fun m _ => (ih m).symm)
    rw [h1]
    have h2 : ∑ d ∈ n.divisors, tau A d * (∑ e ∈ (n / d).divisors, tau B e) =
        ∑ d ∈ n.divisors, ∑ e ∈ (n / d).divisors, tau A d * tau B ((n / d) / e) := by
      refine Finset.sum_congr rfl (fun d hd => ?_)
      rw [Finset.mul_sum]
      have hn0 : n ≠ 0 := (Nat.mem_divisors.mp hd).2
      have hd_dvd : d ∣ n := (Nat.mem_divisors.mp hd).1
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hd_dvd (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hd_dvd⟩
      refine Finset.sum_bij (fun e _ => (n / d) / e) ?_ ?_ ?_ ?_
      · intro e he
        exact Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩
      · intro e₁ he₁ e₂ he₂ heq
        have h1d : e₁ ∣ n / d := (Nat.mem_divisors.mp he₁).1
        have h2d : e₂ ∣ n / d := (Nat.mem_divisors.mp he₂).1
        calc e₁ = (n / d) / ((n / d) / e₁) := (Nat.div_div_self h1d hnd0).symm
          _ = (n / d) / ((n / d) / e₂) := by rw [heq]
          _ = e₂ := Nat.div_div_self h2d hnd0
      · intro e he
        refine ⟨(n / d) / e, Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd (Nat.mem_divisors.mp he).1, hnd0⟩,
          Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0⟩
      · intro e he
        rw [Nat.div_div_self (Nat.mem_divisors.mp he).1 hnd0]
    rw [h2, Finset.sum_sigma', Finset.sum_sigma']
    refine Finset.sum_bij (fun p _ => ⟨n / p.2, p.1⟩) ?_ ?_ ?_ ?_
    · intro ⟨d, e⟩ hp
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp ⊢
      obtain ⟨⟨hdn, hn0⟩, ⟨hend, hnd0⟩⟩ := hp
      have he_dvd_n : e ∣ n := dvd_trans hend (Nat.div_dvd_of_dvd hdn)
      have hne0 : n / e ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos he_dvd_n (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) he_dvd_n⟩
      obtain ⟨k, hk⟩ := hend
      have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)
      have he_pos : 0 < e := Nat.pos_of_dvd_of_pos he_dvd_n (Nat.pos_of_ne_zero hn0)
      have hn_eq : n = e * (d * k) := by
        calc n = d * (n / d) := (Nat.mul_div_cancel' hdn).symm
          _ = d * (e * k) := by rw [hk]
          _ = e * (d * k) := by ring
      have hne_eq : n / e = d * k := by rw [hn_eq, Nat.mul_div_cancel_left _ he_pos]
      exact ⟨⟨Nat.div_dvd_of_dvd he_dvd_n, hn0⟩, ⟨hne_eq ▸ dvd_mul_right d k, hne0⟩⟩
    · intro ⟨d₁, e₁⟩ hp₁ ⟨d₂, e₂⟩ hp₂ heq
      simp only [Sigma.mk.inj_iff] at heq
      obtain ⟨hdiv, hd⟩ := heq
      have hd_eq : d₁ = d₂ := eq_of_heq hd
      subst hd_eq
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
      have he₁ : e₁ ∣ n := dvd_trans hp₁.2.1 (Nat.div_dvd_of_dvd hp₁.1.1)
      have he₂ : e₂ ∣ n := dvd_trans hp₂.2.1 (Nat.div_dvd_of_dvd hp₂.1.1)
      have he_eq : e₁ = e₂ := by
        calc e₁ = n / (n / e₁) := (Nat.div_div_self he₁ hp₁.1.2).symm
          _ = n / (n / e₂) := by rw [hdiv]
          _ = e₂ := Nat.div_div_self he₂ hp₂.1.2
      subst he_eq; rfl
    · intro ⟨m, d⟩ hmd
      simp only [Finset.mem_sigma, Nat.mem_divisors] at hmd
      obtain ⟨⟨hmn, hn0⟩, ⟨hdm, hm0⟩⟩ := hmd
      have hdn : d ∣ n := dvd_trans hdm hmn
      have hnd0 : n / d ≠ 0 := Nat.div_ne_zero_iff.mpr
        ⟨Nat.ne_of_gt (Nat.pos_of_dvd_of_pos hdn (Nat.pos_of_ne_zero hn0)),
         Nat.le_of_dvd (Nat.pos_of_ne_zero hn0) hdn⟩
      refine ⟨⟨d, n / m⟩, ?_, ?_⟩
      · simp only [Finset.mem_sigma, Nat.mem_divisors]
        refine ⟨⟨hdn, hn0⟩, ⟨?_, hnd0⟩⟩
        obtain ⟨k, hk⟩ := hdm
        obtain ⟨j, hj⟩ := hmn
        have hm_pos : 0 < m := Nat.pos_of_ne_zero hm0
        have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos ⟨k, hk⟩ hm_pos
        have hnm : n / m = j := by rw [hj, Nat.mul_div_cancel_left _ hm_pos]
        have hnd : n / d = k * j := by
          rw [hj, hk, show d * k * j = d * (k * j) by ring, Nat.mul_div_cancel_left _ hd_pos]
        rw [hnm, hnd]; exact dvd_mul_left j k
      · simp only [Sigma.mk.inj_iff]
        exact ⟨Nat.div_div_self hmn hn0, HEq.rfl⟩
    · intro ⟨d, e⟩ _
      rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm d e]

private lemma tau_mul_tau_le (a b n : ℕ) : tau a n * tau b n ≤ tau (a * (b + 1) + b) n := by
  induction a generalizing n with
  | zero =>
    by_cases hn : n = 0
    · simp [tau_zero_right, hn]
    · simp [tau, hn]
  | succ a ih =>
    change (∑ d ∈ n.divisors, tau a d) * tau b n ≤ tau ((a + 1) * (b + 1) + b) n
    rw [Finset.sum_mul]
    have hstep : (a + 1) * (b + 1) + b = (a * (b + 1) + b) + b + 1 := by ring
    rw [hstep, ← tau_conv]
    refine Finset.sum_le_sum (fun d hd => ?_)
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' (Nat.mem_divisors.mp hd).1
    calc tau a d * tau b n
        = tau a d * tau b (d * (n / d)) := by rw [hmul]
      _ ≤ tau a d * (tau b d * tau b (n / d)) := Nat.mul_le_mul_left _ (tau_mul_le b d (n / d))
      _ = (tau a d * tau b d) * tau b (n / d) := (Nat.mul_assoc _ _ _).symm
      _ ≤ tau (a * (b + 1) + b) d * tau b (n / d) := Nat.mul_le_mul_right _ (ih d)

private lemma sum_tau_le (k N : ℕ) (hN : 1 ≤ N) :
    (∑ n ∈ Finset.Icc 1 N, (tau k n : ℝ)) ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k := by
  induction k generalizing N with
  | zero =>
    have hsum : (∑ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ)) = (N : ℝ) := by
      have : ∀ n ∈ Finset.Icc 1 N, (tau 0 n : ℝ) = 1 := by
        intro n hn; have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1; simp [tau, hn0]
      rw [Finset.sum_congr rfl this, Finset.sum_const, Nat.card_Icc]
      simp [show N + 1 - 1 = N by omega]
    simp [hsum]
  | succ k ih =>
    have hlog_nn : 0 ≤ 1 + Real.log (N : ℝ) := by
      have h1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith [Real.log_nonneg h1]
    have hswap : (∑ n ∈ Finset.Icc 1 N, (tau (k + 1) n : ℝ)) =
        ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ) := by
      have hnat : ∑ n ∈ Finset.Icc 1 N, tau (k + 1) n =
          ∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), tau k d := by
        simp only [tau]
        rw [Finset.sum_sigma', Finset.sum_sigma']
        refine Finset.sum_bij (fun p _ => ⟨p.1 / p.2, p.2⟩) ?_ ?_ ?_ ?_
        · intro ⟨n, d⟩ hp
          simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
          obtain ⟨⟨hn1, hnN⟩, ⟨hdn, hn0⟩⟩ := hp
          have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hdn (by omega)
          have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hdn) hd_pos
          exact ⟨⟨hq_pos, le_trans (Nat.div_le_self n d) hnN⟩,
            ⟨hd_pos, (Nat.le_div_iff_mul_le hq_pos).mpr (by rw [Nat.mul_div_cancel' hdn]; exact hnN)⟩⟩
        · intro ⟨n₁, d₁⟩ hp₁ ⟨n₂, d₂⟩ hp₂ heq
          simp only [Sigma.mk.inj_iff] at heq
          obtain ⟨hq, hd⟩ := heq; have hd_eq : d₁ = d₂ := eq_of_heq hd; subst hd_eq
          simp only [Finset.mem_sigma, Nat.mem_divisors] at hp₁ hp₂
          have hn_eq : n₁ = n₂ := by
            calc n₁ = d₁ * (n₁ / d₁) := (Nat.mul_div_cancel' hp₁.2.1).symm
              _ = d₁ * (n₂ / d₁) := by rw [hq]
              _ = n₂ := Nat.mul_div_cancel' hp₂.2.1
          subst hn_eq; rfl
        · intro ⟨q, d⟩ hqd
          simp only [Finset.mem_sigma, Finset.mem_Icc] at hqd
          obtain ⟨⟨hq1, hqN⟩, ⟨hd1, hdq⟩⟩ := hqd
          have hdqN : d * q ≤ N := (Nat.le_div_iff_mul_le (by omega : 0 < q)).mp hdq
          refine ⟨⟨d * q, d⟩, ?_, ?_⟩
          · simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors]
            exact ⟨⟨Nat.mul_pos hd1 hq1, hdqN⟩, ⟨dvd_mul_right d q, by nlinarith⟩⟩
          · simp only [Sigma.mk.inj_iff]; exact ⟨Nat.mul_div_cancel_left q hd1, HEq.rfl⟩
        · intro _ _; rfl
      exact_mod_cast hnat
    rw [hswap]
    have hinner : ∀ q ∈ Finset.Icc 1 N,
        (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ)) ≤
          ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by
      intro q hq
      have hq1 : 1 ≤ q := (Finset.mem_Icc.mp hq).1
      by_cases hNq : 1 ≤ N / q
      · have h1 := ih (N / q) hNq
        have hNq_le : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) / (q : ℝ) := Nat.cast_div_le
        have hNq_leN : ((N / q : ℕ) : ℝ) ≤ (N : ℝ) := by exact_mod_cast Nat.div_le_self N q
        have hNq_pos : (0 : ℝ) < ((N / q : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N / q)
        have hlog_le : 1 + Real.log ((N / q : ℕ) : ℝ) ≤ 1 + Real.log (N : ℝ) := by
          linarith [Real.log_le_log hNq_pos hNq_leN]
        have hlog_nn' : 0 ≤ 1 + Real.log ((N / q : ℕ) : ℝ) := by
          have : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hNq
          linarith [Real.log_nonneg this]
        calc (∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
            ≤ ((N / q : ℕ) : ℝ) * (1 + Real.log ((N / q : ℕ) : ℝ)) ^ k := h1
          _ ≤ ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k := by gcongr
      · have hNq0 : N / q = 0 := Nat.lt_one_iff.mp (Nat.lt_of_not_ge hNq)
        rw [hNq0]; simp only [Finset.Icc_eq_empty_of_lt (by omega : 0 < 1), Finset.sum_empty]; positivity
    calc (∑ q ∈ Finset.Icc 1 N, ∑ d ∈ Finset.Icc 1 (N / q), (tau k d : ℝ))
        ≤ ∑ q ∈ Finset.Icc 1 N, ((N : ℝ) / (q : ℝ)) * (1 + Real.log (N : ℝ)) ^ k :=
          Finset.sum_le_sum hinner
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ∑ q ∈ Finset.Icc 1 N, (q : ℝ)⁻¹ := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun q _ => by ring)
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * ((harmonic N : ℚ) : ℝ) := by
          congr 1; rw [harmonic_eq_sum_Icc]; push_cast; rfl
      _ ≤ (N : ℝ) * (1 + Real.log (N : ℝ)) ^ k * (1 + Real.log (N : ℝ)) := by
          gcongr; exact harmonic_le_one_add_log N
      _ = (N : ℝ) * (1 + Real.log (N : ℝ)) ^ (k + 1) := by ring

private lemma card_filter_mul_left_le {α : Type*} [DecidableEq α]
    (B : Finset ℕ) (S : Finset α) (f : α → ℕ) (j : ℕ)
    (hB : ∀ b ∈ B, 1 ≤ b) (hf : ∀ a ∈ S, 1 ≤ f a)
    (hS : ∀ d, (S.filter (fun a => f a = d)).card ≤ tau j d) (k : ℕ) :
    ((B ×ˢ S).filter (fun p => p.1 * f p.2 = k)).card ≤ tau (j + 1) k := by
  by_cases hk : k = 0
  · subst hk
    have hempty : (B ×ˢ S).filter (fun p => p.1 * f p.2 = 0) = ∅ := by
      ext ⟨b, a⟩
      simp only [Finset.mem_filter, Finset.mem_product, Finset.notMem_empty, iff_false, not_and]
      rintro ⟨hb, ha⟩
      have := hB b hb
      have := hf a ha
      nlinarith
    rw [hempty, Finset.card_empty]; exact Nat.zero_le _
  · have hcard : ((B ×ˢ S).filter (fun p => p.1 * f p.2 = k)).card ≤
        (S.filter (fun a => f a ∣ k)).card := by
      refine Finset.card_le_card_of_injOn Prod.snd ?_ ?_
      · intro ⟨b, a⟩ hp
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp ⊢
        exact ⟨hp.1.2, ⟨b, by rw [mul_comm]; exact hp.2.symm⟩⟩
      · intro ⟨b₁, a₁⟩ hp₁ ⟨b₂, a₂⟩ hp₂ hsnd
        simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_product] at hp₁ hp₂
        dsimp only at hsnd; subst hsnd
        have hfa : 0 < f a₁ := hf a₁ hp₁.1.2
        have hb : b₁ = b₂ := Nat.eq_of_mul_eq_mul_right hfa (hp₁.2.trans hp₂.2.symm)
        subst hb; rfl
    calc ((B ×ˢ S).filter (fun p => p.1 * f p.2 = k)).card
        ≤ (S.filter (fun a => f a ∣ k)).card := hcard
      _ = ∑ d ∈ k.divisors, (S.filter (fun a => f a = d)).card := by
          rw [← Finset.card_biUnion]
          · congr 1; ext a
            simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
            constructor
            · rintro ⟨ha, hdvd⟩; exact ⟨f a, ⟨hdvd, hk⟩, ha, rfl⟩
            · rintro ⟨d, ⟨hdvd, _⟩, ha, rfl⟩; exact ⟨ha, hdvd⟩
          · intro d₁ _ d₂ _ hne
            rw [Function.onFun, Finset.disjoint_left]
            intro a h1 h2
            exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      _ ≤ ∑ d ∈ k.divisors, tau j d := Finset.sum_le_sum (fun d _ => hS d)
      _ = tau (j + 1) k := rfl

private lemma card_box_dvd_le (Ir Is It Im : Finset ℕ)
    (hrp : ∀ r ∈ Ir, 1 ≤ r) (hsp : ∀ s ∈ Is, 1 ≤ s)
    (htp : ∀ t ∈ It, 1 ≤ t) (hmp : ∀ m ∈ Im, 1 ≤ m)
    (m : ℕ) (hm : 1 ≤ m) :
    ((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter
      (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ m)).card ≤ tau 4 m := by
  have hm0 : m ≠ 0 := by omega
  have h0 : ∀ d, (Im.filter (fun x => x = d)).card ≤ tau 0 d := by
    intro d
    by_cases hd : d = 0
    · subst hd
      have hempty : Im.filter (fun x => x = 0) = ∅ := by
        ext x; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
        intro hx; have := hmp x hx; omega
      rw [hempty, Finset.card_empty]; exact Nat.zero_le _
    · calc (Im.filter (fun x => x = d)).card ≤ ({d} : Finset ℕ).card :=
            Finset.card_le_card (fun x hx => Finset.mem_singleton.mpr (Finset.mem_filter.mp hx).2)
        _ = 1 := Finset.card_singleton d
        _ = tau 0 d := by simp [tau, hd]
  have h1 : ∀ d, ((It ×ˢ Im).filter (fun p => p.1 * p.2 = d)).card ≤ tau 1 d :=
    card_filter_mul_left_le It Im id 0 htp hmp h0
  have h1p : ∀ p ∈ It ×ˢ Im, 1 ≤ p.1 * p.2 := fun p hp =>
    Nat.mul_pos (htp p.1 (Finset.mem_product.mp hp).1) (hmp p.2 (Finset.mem_product.mp hp).2)
  have h2 : ∀ d, ((Is ×ˢ (It ×ˢ Im)).filter (fun p => p.1 * (p.2.1 * p.2.2) = d)).card ≤ tau 2 d :=
    card_filter_mul_left_le Is (It ×ˢ Im) (fun p => p.1 * p.2) 1 hsp h1p h1
  have h2p : ∀ p ∈ Is ×ˢ (It ×ˢ Im), 1 ≤ p.1 * (p.2.1 * p.2.2) := fun p hp =>
    Nat.mul_pos (hsp p.1 (Finset.mem_product.mp hp).1) (h1p p.2 (Finset.mem_product.mp hp).2)
  have h3 : ∀ d, ((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter
      (fun u => u.1 * (u.2.1 * (u.2.2.1 * u.2.2.2)) = d)).card ≤ tau 3 d :=
    card_filter_mul_left_le Ir (Is ×ˢ (It ×ˢ Im)) (fun p => p.1 * (p.2.1 * p.2.2)) 2 hrp h2p h2
  have h3' : ∀ d, ((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter
      (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = d)).card ≤ tau 3 d := by
    intro d
    convert h3 d using 2
    ext u; simp only [Finset.mem_filter]; constructor <;> (rintro ⟨hu, heq⟩; exact ⟨hu, by linarith⟩)
  calc ((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter
        (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 ∣ m)).card
      = ∑ d ∈ m.divisors, ((Ir ×ˢ (Is ×ˢ (It ×ˢ Im))).filter
          (fun u => u.1 * u.2.1 * u.2.2.1 * u.2.2.2 = d)).card := by
        rw [← Finset.card_biUnion]
        · congr 1; ext u
          simp only [Finset.mem_filter, Finset.mem_biUnion, Nat.mem_divisors]
          constructor
          · rintro ⟨hu, hdvd⟩; exact ⟨u.1 * u.2.1 * u.2.2.1 * u.2.2.2, ⟨hdvd, hm0⟩, hu, rfl⟩
          · rintro ⟨d, ⟨hdvd, _⟩, hu, rfl⟩; exact ⟨hu, hdvd⟩
        · intro d₁ _ d₂ _ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro u hu1 hu2
          exact hne ((Finset.mem_filter.mp hu1).2.symm.trans (Finset.mem_filter.mp hu2).2)
    _ ≤ ∑ d ∈ m.divisors, tau 3 d := Finset.sum_le_sum (fun d _ => h3' d)
    _ = tau 4 m := rfl

private lemma cs_real {ι : Type*} (s : Finset ι) (f g : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ i ∈ s, 0 ≤ g i) :
    ∑ i ∈ s, f i * g i ≤ Real.sqrt (∑ i ∈ s, f i ^ 2) * Real.sqrt (∑ i ∈ s, g i ^ 2) := by
  have h1 : 0 ≤ ∑ i ∈ s, f i * g i := Finset.sum_nonneg (fun i hi => mul_nonneg (hf i hi) (hg i hi))
  have h2 : 0 ≤ ∑ i ∈ s, f i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (f i))
  have h3 : 0 ≤ ∑ i ∈ s, g i ^ 2 := Finset.sum_nonneg (fun i _ => sq_nonneg (g i))
  rw [← Real.sqrt_mul h2]
  exact Real.le_sqrt_of_sq_le (Finset.sum_mul_sq_le_sq_mul_sq s f g)

private lemma error_set_bound (Ir Is It Im : Finset ℕ)
    (htot : ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256)
    (hrp : ∀ r ∈ Ir, 1 ≤ r) (hsp : ∀ s ∈ Is, 1 ≤ s)
    (htp : ∀ t ∈ It, 1 ≤ t) (hmp : ∀ m ∈ Im, 1 ≤ m)
    (X : ℕ) (hX : 1 ≤ X) (S : Finset ℕ) (hS : S ⊆ Finset.Ioc 1 X)
    (w : ℕ → ℝ) (hw : ∀ n ∈ S, |w n| ≤ 12 * (tau 1 n : ℝ)) :
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    |∑ u ∈ box, ∑ n ∈ S, w n * Δ n u| ≤
      3072 * Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) +
      12 * Real.sqrt (Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) := by
  dsimp only
  set box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  have hS_icc : S ⊆ Finset.Icc 1 X := fun n hn => by
    have h := Finset.mem_Ioc.mp (hS hn); exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
  have htau1_sq : ∑ n ∈ S, (tau 1 n : ℝ) ^ 2 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := by
    calc ∑ n ∈ S, (tau 1 n : ℝ) ^ 2
        ≤ ∑ n ∈ S, (tau 3 n : ℝ) := Finset.sum_le_sum (fun n _ => by
          have h := tau_mul_tau_le 1 1 n
          have hr : ((tau 1 n * tau 1 n : ℕ) : ℝ) ≤ (tau 3 n : ℝ) := by exact_mod_cast h
          simpa [sq] using hr)
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (tau 3 n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_icc (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 := sum_tau_le 3 X hX
  have htau1_fourth : ∑ n ∈ S, ((tau 1 n : ℝ) ^ 2) ^ 2 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15 := by
    calc ∑ n ∈ S, ((tau 1 n : ℝ) ^ 2) ^ 2
        ≤ ∑ n ∈ S, (tau 15 n : ℝ) := Finset.sum_le_sum (fun n _ => by
          have h1 := tau_mul_tau_le 1 1 n
          have h2 := tau_mul_tau_le 3 3 n
          have h3 : (tau 1 n * tau 1 n) * (tau 1 n * tau 1 n) ≤ tau 15 n :=
            le_trans (Nat.mul_le_mul h1 h1) h2
          have hr : (((tau 1 n * tau 1 n) * (tau 1 n * tau 1 n) : ℕ) : ℝ) ≤ (tau 15 n : ℝ) := by
            exact_mod_cast h3
          simpa [sq] using hr)
      _ ≤ ∑ n ∈ Finset.Icc 1 X, (tau 15 n : ℝ) :=
          Finset.sum_le_sum_of_subset_of_nonneg hS_icc (fun _ _ _ => Nat.cast_nonneg _)
      _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15 := sum_tau_le 15 X hX
  have htau4_shift : ∑ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2 ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24 := by
    have hinj : Set.InjOn (fun n : ℕ => n - 1) (S : Set ℕ) := by
      intro a ha b hb hab
      dsimp only at hab
      have ha1 := (Finset.mem_Ioc.mp (hS ha)).1
      have hb1 := (Finset.mem_Ioc.mp (hS hb)).1
      omega
    have hsub_img : S.image (fun n => n - 1) ⊆ Finset.Icc 1 X := by
      intro m hm
      obtain ⟨n, hnS, rfl⟩ := Finset.mem_image.mp hm
      have hn := Finset.mem_Ioc.mp (hS hnS)
      exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩
    calc ∑ n ∈ S, (tau 4 (n - 1) : ℝ) ^ 2
        = ∑ m ∈ S.image (fun n => n - 1), (tau 4 m : ℝ) ^ 2 :=
          (Finset.sum_image (f := fun m : ℕ => (tau 4 m : ℝ) ^ 2)
            (fun a ha b hb hab => hinj ha hb hab)).symm
      _ ≤ ∑ m ∈ Finset.Icc 1 X, (tau 4 m : ℝ) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_img (fun _ _ _ => sq_nonneg _)
      _ ≤ ∑ m ∈ Finset.Icc 1 X, (tau 24 m : ℝ) := Finset.sum_le_sum (fun m _ => by
          have h := tau_mul_tau_le 4 4 m
          have hr : ((tau 4 m * tau 4 m : ℕ) : ℝ) ≤ (tau 24 m : ℝ) := by exact_mod_cast h
          simpa [sq] using hr)
      _ ≤ (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24 := sum_tau_le 24 X hX
  have hsplit : ∑ u ∈ box, ∑ n ∈ S, w n *
        ((if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
          (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)) =
      (∑ u ∈ box, ∑ n ∈ S, w n * (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0)) -
      (∑ u ∈ box, ∑ n ∈ S, w n *
        (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)) := by
    simp_rw [mul_sub, Finset.sum_sub_distrib]
  rw [hsplit]
  have htri := abs_sub
    (∑ u ∈ box, ∑ n ∈ S, w n * (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0))
    (∑ u ∈ box, ∑ n ∈ S, w n * (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0))
  have hpart2 : |∑ u ∈ box, ∑ n ∈ S, w n *
        (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)| ≤
      3072 * Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) := by
    have hcs1 : ∑ n ∈ S, (tau 1 n : ℝ) ≤
        Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) := by
      have h := cs_real S (fun _ => (1 : ℝ)) (fun n => (tau 1 n : ℝ))
        (fun _ _ => by norm_num) (fun _ _ => Nat.cast_nonneg _)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htau1_sq) (Real.sqrt_nonneg _))
    calc |∑ u ∈ box, ∑ n ∈ S, w n *
            (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)|
        ≤ ∑ u ∈ box, |∑ n ∈ S, w n *
            (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ u ∈ box, ∑ n ∈ S, |w n *
            (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)| :=
          Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _)
      _ ≤ ∑ u ∈ box, ∑ n ∈ S, (12 * (tau 1 n : ℝ)) * ((1 : ℝ) / (Nat.totient (q u) : ℝ)) := by
          refine Finset.sum_le_sum (fun u _ => Finset.sum_le_sum (fun n hn => ?_))
          rw [abs_mul]
          refine mul_le_mul (hw n hn) ?_ (abs_nonneg _) (by positivity)
          split_ifs
          · rw [abs_of_nonneg (by positivity)]
          · rw [abs_zero]; positivity
      _ = (∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ)) * (12 * ∑ n ∈ S, (tau 1 n : ℝ)) := by
          have h1 : ∀ u ∈ box, ∑ n ∈ S, (12 * (tau 1 n : ℝ)) * ((1 : ℝ) / (Nat.totient (q u) : ℝ)) =
              ((1 : ℝ) / (Nat.totient (q u) : ℝ)) * (12 * ∑ n ∈ S, (tau 1 n : ℝ)) := by
            intro u _
            rw [← Finset.sum_mul, ← Finset.mul_sum, mul_comm]
          rw [Finset.sum_congr rfl h1, ← Finset.sum_mul]
      _ ≤ 256 * (12 * (Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3))) := by
          have hnn : 0 ≤ ∑ n ∈ S, (tau 1 n : ℝ) := Finset.sum_nonneg (fun _ _ => Nat.cast_nonneg _)
          have hnn2 : 0 ≤ ∑ u ∈ box, (1 : ℝ) / (Nat.totient (q u) : ℝ) :=
            Finset.sum_nonneg (fun _ _ => by positivity)
          exact mul_le_mul htot (mul_le_mul_of_nonneg_left hcs1 (by norm_num)) (by positivity) (by norm_num)
      _ = 3072 * Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) := by ring
  have hpart1 : |∑ u ∈ box, ∑ n ∈ S, w n * (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0)| ≤
      12 * Real.sqrt (Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) := by
    have hcs_sq : ∑ n ∈ S, (tau 1 n : ℝ) ^ 2 ≤
        Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15) := by
      have h := cs_real S (fun _ => (1 : ℝ)) (fun n => (tau 1 n : ℝ) ^ 2)
        (fun _ _ => by norm_num) (fun _ _ => sq_nonneg _)
      simp only [one_mul, one_pow, Finset.sum_const, nsmul_eq_mul, mul_one] at h
      exact le_trans h (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt htau1_fourth) (Real.sqrt_nonneg _))
    have hcs_main : ∑ n ∈ S, (tau 1 n : ℝ) * (tau 4 (n - 1) : ℝ) ≤
        Real.sqrt (Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) := by
      have h := cs_real S (fun n => (tau 1 n : ℝ)) (fun n => (tau 4 (n - 1) : ℝ))
        (fun _ _ => Nat.cast_nonneg _) (fun _ _ => Nat.cast_nonneg _)
      exact le_trans h (mul_le_mul (Real.sqrt_le_sqrt hcs_sq) (Real.sqrt_le_sqrt htau4_shift)
        (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))
    calc |∑ u ∈ box, ∑ n ∈ S, w n * (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0)|
        ≤ ∑ u ∈ box, ∑ n ∈ S, |w n * (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0)| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ = ∑ n ∈ S, ∑ u ∈ box, |w n| * (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl (fun n _ => Finset.sum_congr rfl (fun u _ => ?_))
          rw [abs_mul]; congr 1; split_ifs <;> simp
      _ ≤ ∑ n ∈ S, (12 * (tau 1 n : ℝ)) * (tau 4 (n - 1) : ℝ) := by
          refine Finset.sum_le_sum (fun n hn => ?_)
          rw [← Finset.mul_sum, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one]
          have hn1 : 1 ≤ n := by have := (Finset.mem_Ioc.mp (hS hn)).1; omega
          have hn2 : 1 ≤ n - 1 := by have := (Finset.mem_Ioc.mp (hS hn)).1; omega
          have hfeq : box.filter (fun u => n ≡ 1 [MOD q u]) =
              box.filter (fun u => q u ∣ n - 1) := by
            ext u; simp only [Finset.mem_filter]
            refine and_congr_right (fun _ => ?_)
            rw [Nat.ModEq.comm, Nat.modEq_iff_dvd' hn1]
          rw [hfeq]
          have hcard : ((box.filter (fun u => q u ∣ n - 1)).card : ℝ) ≤ (tau 4 (n - 1) : ℝ) := by
            exact_mod_cast card_box_dvd_le Ir Is It Im hrp hsp htp hmp (n - 1) hn2
          exact mul_le_mul (hw n hn) hcard (Nat.cast_nonneg _) (by positivity)
      _ = 12 * ∑ n ∈ S, (tau 1 n : ℝ) * (tau 4 (n - 1) : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun n _ => by ring)
      _ ≤ 12 * (Real.sqrt (Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
            Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24)) :=
          mul_le_mul_of_nonneg_left hcs_main (by norm_num)
      _ = 12 * Real.sqrt (Real.sqrt (S.card : ℝ) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
            Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) := by ring
  linarith

/- Section 3: Geometric and dyadic interval partitions -/

private noncomputable def geomPt (a b : ℕ) (η : ℝ) (j : ℕ) : ℕ :=
  min b ⌊(a : ℝ) * (1 + η) ^ j⌋₊

private lemma geomPt_zero {a b : ℕ} {η : ℝ} (hab : a ≤ b) : geomPt a b η 0 = a := by
  simp [geomPt, hab]

private lemma geomPt_mono {a b : ℕ} {η : ℝ} (hη : 0 ≤ η) (j : ℕ) :
    geomPt a b η j ≤ geomPt a b η (j + 1) := by
  apply min_le_min_left
  apply Nat.floor_mono
  have h1 : (1 : ℝ) ≤ 1 + η := by linarith
  have hpow : (1 + η) ^ j ≤ (1 + η) ^ (j + 1) := by
    rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 1 + η) j]
  exact mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg a)

private lemma exp_half_le_one_add {η : ℝ} (hη0 : 0 ≤ η) (hη1 : η ≤ 1) :
    Real.exp (η / 2) ≤ 1 + η := by
  have h1 : 1 - η / 2 ≤ Real.exp (-(η / 2)) := by
    linarith [Real.add_one_le_exp (-(η / 2))]
  have h2 : (1 : ℝ) ≤ (1 - η / 2) * (1 + η) := by nlinarith
  have h3 : 0 < 1 + η := by linarith
  have h4 : 1 / (1 + η) ≤ Real.exp (-(η / 2)) := by
    rw [div_le_iff₀ h3]; nlinarith
  rw [Real.exp_neg, one_div] at h4
  have h5 := inv_anti₀ (by positivity : (0 : ℝ) < (1 + η)⁻¹) h4
  simpa using h5

private lemma geomPt_top {a b : ℕ} {η : ℝ} (ha : 1 ≤ a) (hb : 1 ≤ b)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (K : ℕ) (hK : 2 * Real.log (b : ℝ) / η ≤ (K : ℝ)) :
    geomPt a b η K = b := by
  apply min_eq_left
  apply Nat.le_floor
  have h1 : Real.exp (η / 2) ≤ 1 + η := exp_half_le_one_add hη0.le hη1
  have hpow : Real.exp ((K : ℝ) * (η / 2)) ≤ (1 + η) ^ K := by
    have heq : Real.exp ((K : ℝ) * (η / 2)) = (Real.exp (η / 2)) ^ K := by
      rw [← Real.exp_nat_mul]
    rw [heq]
    exact pow_le_pow_left₀ (Real.exp_pos _).le h1 K
  have hlog : Real.log (b : ℝ) ≤ (K : ℝ) * (η / 2) := by
    have hmul := (div_le_iff₀ hη0).mp hK
    linarith
  have hbpos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
  have hb_le : (b : ℝ) ≤ Real.exp ((K : ℝ) * (η / 2)) := by
    calc (b : ℝ) = Real.exp (Real.log (b : ℝ)) := (Real.exp_log hbpos).symm
      _ ≤ Real.exp ((K : ℝ) * (η / 2)) := Real.exp_le_exp.mpr hlog
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  calc (b : ℝ) ≤ (1 + η) ^ K := le_trans hb_le hpow
    _ ≤ (a : ℝ) * (1 + η) ^ K := le_mul_of_one_le_left (by positivity) ha1

private lemma geomPt_step_le {a b : ℕ} {η : ℝ} (hab : a ≤ b) (hη0 : 0 < η) (hη1 : η ≤ 1)
    (ha_big : 1 ≤ η * (a : ℝ)) (j : ℕ) (hlt : geomPt a b η j < geomPt a b η (j + 1)) :
    (geomPt a b η (j + 1) : ℝ) ≤ (1 + 3 * η) * (geomPt a b η j : ℝ) := by
  have hLb : geomPt a b η j < b := lt_of_lt_of_le hlt (min_le_left _ _)
  have hLeq : geomPt a b η j = ⌊(a : ℝ) * (1 + η) ^ j⌋₊ := min_eq_right (le_of_lt (lt_of_eq_of_lt rfl (by
    by_contra hge
    push_neg at hge
    have : geomPt a b η j = b := min_eq_left hge
    omega)))
  have haL : (a : ℝ) ≤ (geomPt a b η j : ℝ) := by
    exact_mod_cast le_trans (le_of_eq (geomPt_zero hab).symm)
      ((monotone_nat_of_le_succ (geomPt_mono hη0.le)) (Nat.zero_le j))
  have h1L : 1 ≤ η * (geomPt a b η j : ℝ) := le_trans ha_big (mul_le_mul_of_nonneg_left haL hη0.le)
  have hU_le : (geomPt a b η (j + 1) : ℝ) ≤ (a : ℝ) * (1 + η) ^ (j + 1) := by
    calc (geomPt a b η (j + 1) : ℝ)
        ≤ ((⌊(a : ℝ) * (1 + η) ^ (j + 1)⌋₊ : ℕ) : ℝ) := by exact_mod_cast min_le_right _ _
      _ ≤ (a : ℝ) * (1 + η) ^ (j + 1) := Nat.floor_le (by positivity)
  have hL_gt : (a : ℝ) * (1 + η) ^ j < (geomPt a b η j : ℝ) + 1 := by
    rw [hLeq]; exact Nat.lt_floor_add_one _
  calc (geomPt a b η (j + 1) : ℝ)
      ≤ (a : ℝ) * (1 + η) ^ (j + 1) := hU_le
    _ = (1 + η) * ((a : ℝ) * (1 + η) ^ j) := by rw [pow_succ]; ring
    _ ≤ (1 + η) * ((geomPt a b η j : ℝ) + 1) := mul_le_mul_of_nonneg_left hL_gt.le (by linarith)
    _ ≤ (1 + η) * ((geomPt a b η j : ℝ) + η * (geomPt a b η j : ℝ)) := by
        gcongr
    _ = (1 + η) ^ 2 * (geomPt a b η j : ℝ) := by ring
    _ ≤ (1 + 3 * η) * (geomPt a b η j : ℝ) := by
        have hsq : (1 + η) ^ 2 ≤ 1 + 3 * η := by nlinarith
        exact mul_le_mul_of_nonneg_right hsq (Nat.cast_nonneg _)

private lemma sum_inv_Ioc_geomPt_le {a b : ℕ} {η : ℝ} (ha : 1 ≤ a) (hab : a ≤ b)
    (hη0 : 0 < η) (hη1 : η ≤ 1) (ha_big : 1 ≤ η * (a : ℝ)) (j : ℕ) :
    ∑ m ∈ Finset.Ioc (geomPt a b η j) (geomPt a b η (j + 1)), (1 : ℝ) / (m : ℝ) ≤ 3 * η := by
  by_cases hlt : geomPt a b η j < geomPt a b η (j + 1)
  · have hLpos : 0 < geomPt a b η j := by
      have := le_trans (le_of_eq (geomPt_zero hab).symm)
        ((monotone_nat_of_le_succ (geomPt_mono hη0.le)) (Nat.zero_le j))
      omega
    have hLpos_r : (0 : ℝ) < (geomPt a b η j : ℝ) := by exact_mod_cast hLpos
    have hstep := geomPt_step_le hab hη0 hη1 ha_big j hlt
    calc ∑ m ∈ Finset.Ioc (geomPt a b η j) (geomPt a b η (j + 1)), (1 : ℝ) / (m : ℝ)
        ≤ ∑ _m ∈ Finset.Ioc (geomPt a b η j) (geomPt a b η (j + 1)),
            (1 : ℝ) / (geomPt a b η j : ℝ) := by
          refine Finset.sum_le_sum (fun m hm => ?_)
          have hmgt : (geomPt a b η j : ℝ) ≤ (m : ℝ) := by
            exact_mod_cast (Finset.mem_Ioc.mp hm).1.le
          exact one_div_le_one_div_of_le hLpos_r hmgt
      _ = (((geomPt a b η (j + 1) - geomPt a b η j : ℕ) : ℝ)) / (geomPt a b η j : ℝ) := by
          rw [Finset.sum_const, Nat.card_Ioc, nsmul_eq_mul, mul_one_div]
      _ = ((geomPt a b η (j + 1) : ℝ) - (geomPt a b η j : ℝ)) / (geomPt a b η j : ℝ) := by
          rw [Nat.cast_sub hlt.le]
      _ ≤ (3 * η * (geomPt a b η j : ℝ)) / (geomPt a b η j : ℝ) := by
          gcongr; linarith
      _ = 3 * η := by field_simp
  · have hempty : Finset.Ioc (geomPt a b η j) (geomPt a b η (j + 1)) = ∅ :=
      Finset.Ioc_eq_empty (by omega)
    rw [hempty, Finset.sum_empty]; positivity

private lemma biUnion_range_Ioc (f : ℕ → ℕ) (hf : ∀ i, f i ≤ f (i + 1)) (K : ℕ) :
    Finset.Ioc (f 0) (f K) = (Finset.range K).biUnion (fun i => Finset.Ioc (f i) (f (i + 1))) := by
  have hmono : Monotone f := monotone_nat_of_le_succ hf
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.range_add_one, Finset.biUnion_insert, ← ih]
    ext x; simp only [Finset.mem_Ioc, Finset.mem_union]
    have h0K : f 0 ≤ f K := hmono (Nat.zero_le K)
    have hKK : f K ≤ f (K + 1) := hf K
    omega

private lemma pairwiseDisjoint_range_Ioc (f : ℕ → ℕ) (hf : ∀ i, f i ≤ f (i + 1)) (K : ℕ) :
    ((Finset.range K : Finset ℕ) : Set ℕ).PairwiseDisjoint
      (fun i => Finset.Ioc (f i) (f (i + 1))) := by
  have hmono : Monotone f := monotone_nat_of_le_succ hf
  intro i _ j _ hij
  rw [Function.onFun, Finset.disjoint_left]
  intro x hxi hxj
  simp only [Finset.mem_Ioc] at hxi hxj
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · have : f (i + 1) ≤ f j := hmono hlt; omega
  · have : f (j + 1) ≤ f i := hmono hgt; omega

private def dyadPt (lo hi l : ℕ) : ℕ := min hi (lo * 2 ^ l)

private lemma dyadPt_zero {lo hi : ℕ} (h : lo ≤ hi) : dyadPt lo hi 0 = lo := by
  simp [dyadPt, h]

private lemma dyadPt_mono (lo hi l : ℕ) : dyadPt lo hi l ≤ dyadPt lo hi (l + 1) := by
  apply min_le_min_left
  rw [pow_succ]; nlinarith [Nat.one_le_two_pow (n := l)]

private lemma dyadPt_step_le (lo hi l : ℕ) : dyadPt lo hi (l + 1) ≤ 2 * dyadPt lo hi l := by
  dsimp [dyadPt]
  by_cases h : hi ≤ lo * 2 ^ l
  · rw [min_eq_left h, min_eq_left (le_trans h (by rw [pow_succ]; nlinarith))]; omega
  · rw [min_eq_right (le_of_not_ge h)]
    calc min hi (lo * 2 ^ (l + 1)) ≤ lo * 2 ^ (l + 1) := min_le_right _ _
      _ = 2 * (lo * 2 ^ l) := by rw [pow_succ]; ring

private lemma dyadPt_top {lo hi K : ℕ} (h : hi ≤ lo * 2 ^ K) : dyadPt lo hi K = hi :=
  min_eq_left h

/- Section 4: Mobius-inversion Siegel-Walfisz lift (`H1 -> SW(k)`) -/

private lemma mobius_coprime_primes (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime) (b : ℕ) :
    ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ b then (1 : ℝ) else 0) =
      if ∀ p ∈ P, ¬ p ∣ b then (1 : ℝ) else 0 := by
  have hlhs : ∑ T ∈ P.powerset, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ b then (1 : ℝ) else 0) =
      ∏ p ∈ P, (1 + (if p ∣ b then (-1 : ℝ) else 0)) := by
    rw [Finset.prod_one_add]
    refine Finset.sum_congr rfl (fun T hT => ?_)
    have hTP : T ⊆ P := Finset.mem_powerset.mp hT
    by_cases hall : ∀ p ∈ T, p ∣ b
    · have hdvd : (∏ p ∈ T, p) ∣ b :=
        Finset.prod_primes_dvd b (fun p hp => (hP p (hTP hp)).prime) hall
      rw [if_pos hdvd, mul_one]
      have hprod : ∏ p ∈ T, (if p ∣ b then (-1 : ℝ) else 0) = ∏ _p ∈ T, (-1 : ℝ) :=
        Finset.prod_congr rfl (fun p hp => if_pos (hall p hp))
      rw [hprod, Finset.prod_const]
    · push_neg at hall
      obtain ⟨p₀, hp₀T, hp₀nd⟩ := hall
      have hndvd : ¬ (∏ p ∈ T, p) ∣ b := fun hd => hp₀nd (dvd_trans (Finset.dvd_prod_of_mem _ hp₀T) hd)
      rw [if_neg hndvd, mul_zero]
      exact (Finset.prod_eq_zero hp₀T (if_neg hp₀nd)).symm
  rw [hlhs]
  by_cases hall : ∀ p ∈ P, ¬ p ∣ b
  · rw [if_pos hall]
    refine Finset.prod_eq_one (fun p hp => ?_)
    rw [if_neg (hall p hp), add_zero]
  · rw [if_neg hall]
    push_neg at hall
    obtain ⟨p₀, hp₀P, hp₀d⟩ := hall
    exact Finset.prod_eq_zero hp₀P (by rw [if_pos hp₀d]; ring)

private lemma powerset_card_le_divisors_card {k : ℕ} (hk : 1 ≤ k) {P : Finset ℕ}
    (hP : P ⊆ k.primeFactors) : P.powerset.card ≤ k.divisors.card := by
  have hk0 : k ≠ 0 := by omega
  refine Finset.card_le_card_of_injOn (fun T => ∏ p ∈ T, p) ?_ ?_
  · intro T hT
    have hTP : T ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hT)
    refine Finset.mem_coe.mpr (Nat.mem_divisors.mpr ⟨?_, hk0⟩)
    exact Finset.prod_primes_dvd k
      (fun p hp => (Nat.prime_of_mem_primeFactors (hP (hTP hp))).prime)
      (fun p hp => Nat.dvd_of_mem_primeFactors (hP (hTP hp)))
  · intro T₁ hT₁ T₂ hT₂ heq
    have h1 : T₁ ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₁)
    have h2 : T₂ ⊆ P := Finset.mem_powerset.mp (Finset.mem_coe.mp hT₂)
    ext p
    have hmem : ∀ (T : Finset ℕ), T ⊆ P → (p ∈ T ↔ p.Prime ∧ p ∣ ∏ q ∈ T, q) := by
      intro T hT
      constructor
      · intro hpT
        exact ⟨Nat.prime_of_mem_primeFactors (hP (hT hpT)), Finset.dvd_prod_of_mem _ hpT⟩
      · rintro ⟨hp, hdvd⟩
        obtain ⟨q, hqT, hpq⟩ := (hp.prime.dvd_finset_prod_iff (fun q => q)).mp hdvd
        have hqpr := Nat.prime_of_mem_primeFactors (hP (hT hqT))
        have hpeq : p = q := (hqpr.eq_one_or_self_of_dvd p hpq).resolve_left hp.ne_one
        rwa [hpeq]
    dsimp only at heq
    rw [hmem T₁ h1, hmem T₂ h2, heq]

private lemma exists_mul_modEq_one {e d : ℕ} (hd : 1 ≤ d) (hcop : Nat.Coprime e d) :
    ∃ e_inv : ℕ, e * e_inv ≡ 1 [MOD d] := by
  have hd_pos : (0 : ℤ) < (d : ℤ) := by exact_mod_cast hd
  have hbez : (1 : ℤ) = (e : ℤ) * Nat.gcdA e d + (d : ℤ) * Nat.gcdB e d := by
    have := Nat.gcd_eq_gcd_ab e d
    rw [hcop.gcd_eq_one] at this
    simpa using this
  set r : ℤ := Nat.gcdA e d % (d : ℤ)
  have hr_nn : 0 ≤ r := Int.emod_nonneg _ (ne_of_gt hd_pos)
  refine ⟨r.toNat, ?_⟩
  rw [← Int.natCast_modEq_iff]
  push_cast
  rw [Int.toNat_of_nonneg hr_nn, Int.modEq_iff_dvd]
  refine ⟨Nat.gcdB e d + (e : ℤ) * (Nat.gcdA e d / (d : ℤ)), ?_⟩
  have hdiv : r + (d : ℤ) * (Nat.gcdA e d / (d : ℤ)) = Nat.gcdA e d :=
    ((Int.ediv_emod_unique'' (ne_of_gt hd_pos)).mp ⟨rfl, rfl⟩).1
  have hmul : (e : ℤ) * (r + (d : ℤ) * (Nat.gcdA e d / (d : ℤ))) = (e : ℤ) * Nat.gcdA e d :=
    congrArg ((e : ℤ) * ·) hdiv
  linarith [hbez, hmul]

private lemma primeFactors_mul_gt_iff {e b U : ℕ} (he : 1 ≤ e) (hb : 1 ≤ b)
    (heU : ∀ p ∈ e.primeFactors, U < p) :
    (∀ p ∈ (e * b).primeFactors, U < p) ↔ (∀ p ∈ b.primeFactors, U < p) := by
  rw [Nat.primeFactors_mul (by omega) (by omega)]
  constructor
  · intro h p hp; exact h p (Finset.mem_union_right _ hp)
  · intro h p hp
    rcases Finset.mem_union.mp hp with hp1 | hp2
    · exact heU p hp1
    · exact h p hp2

private lemma sw_coprime_of_H1 {x : ℝ} {A' B N N' U d r k : ℕ}
    (hlog2 : 2 ≤ Real.log x)
    (hx10_ge4 : 4 ≤ x ^ ((1 : ℝ) / 10))
    (hsmall_err : 3 * x ^ ((1 : ℝ) / 10) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) / Real.log x ^ (A' + 1))
    (hH1 : ∀ (M₁ M₂ U' d' r' : ℕ),
      x ^ ((1 : ℝ) / 10) ≤ (M₁ : ℝ) → M₁ ≤ M₂ → M₂ ≤ 4 * M₁ → (M₂ : ℝ) ≤ 4 * x →
      (U' : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ) →
      1 ≤ d' → (d' : ℝ) ≤ Real.log x ^ B → Nat.Coprime r' d' →
      |(∑ b ∈ (Finset.Ioc M₁ M₂).filter (fun b => b ≡ r' [MOD d'] ∧ ∀ p ∈ b.primeFactors, U' < p),
          (1 : ℝ)) -
        ((1 : ℝ) / (Nat.totient d' : ℝ)) *
          (∑ b ∈ (Finset.Ioc M₁ M₂).filter (fun b => Nat.Coprime b d' ∧ ∀ p ∈ b.primeFactors, U' < p),
            (1 : ℝ))| ≤
        (M₂ : ℝ) / Real.log x ^ (A' + 1))
    (hN_lb : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (N : ℝ)) (hNN' : N ≤ N') (hN'2 : N' ≤ 2 * N)
    (hN'4x : (N' : ℝ) ≤ 4 * x) (hU : (U : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ))
    (hd1 : 1 ≤ d) (hdB : (d : ℝ) ≤ Real.log x ^ B) (hrd : Nat.Coprime r d) (hk1 : 1 ≤ k) :
    let β (b : ℕ) := if ∀ p ∈ b.primeFactors, U < p then (1 : ℝ) else 0
    |(∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
      (k.divisors.card : ℝ) * (N' : ℝ) / Real.log x ^ A' := by
  dsimp only
  let P_k := k.primeFactors.filter (fun p => U < p ∧ ¬ p ∣ d)
  have hP_sub : P_k ⊆ k.primeFactors := Finset.filter_subset _ _
  have hP_prime : ∀ p ∈ P_k, p.Prime := fun p hp => Nat.prime_of_mem_primeFactors (hP_sub hp)
  have hlog_pos : 0 < Real.log x := by linarith
  have hN_pos : 1 ≤ N := by
    have h1 : (12 : ℝ) ≤ 3 * x ^ ((1 : ℝ) / 10) := by linarith
    have h2 : (1 : ℝ) ≤ Real.log x ^ (A' + 1) := one_le_pow₀ (by linarith)
    have h3 : (12 : ℝ) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) / Real.log x ^ (A' + 1) := le_trans h1 hsmall_err
    have h4 : 12 * Real.log x ^ (A' + 1) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) :=
      (le_div_iff₀ (by positivity)).mp h3
    have h5 : (1 : ℝ) ≤ (N : ℝ) := by nlinarith
    exact_mod_cast h5
  have hcop_iff1 : ∀ b ∈ Finset.Ioc N N', (∀ p ∈ b.primeFactors, U < p) →
      (b ≡ r [MOD d] ∧ Nat.Coprime b k ↔ b ≡ r [MOD d] ∧ ∀ p ∈ P_k, ¬ p ∣ b) := by
    intro b hb hrough
    have hb0 : b ≠ 0 := by have := (Finset.mem_Ioc.mp hb).1; omega
    constructor
    · rintro ⟨hmod, hcop⟩
      refine ⟨hmod, fun p hp hpb => ?_⟩
      have hp_pr := hP_prime p hp
      have hpk := Nat.dvd_of_mem_primeFactors (hP_sub hp)
      have : p ∣ Nat.gcd b k := Nat.dvd_gcd hpb hpk
      rw [hcop.gcd_eq_one] at this
      exact hp_pr.ne_one (Nat.dvd_one.mp this)
    · rintro ⟨hmod, hno⟩
      refine ⟨hmod, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
      by_contra hne1
      have hpos : 0 < b.gcd k := Nat.gcd_pos_of_pos_right b (by omega)
      set p := (b.gcd k).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hne1
      have hpb : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left b k)
      have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right b k)
      have hpU : U < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpb, hb0⟩)
      have hpnd : ¬ p ∣ d := by
        intro hpd
        have hpr : p ∣ r := by
          have h1 : b ≡ r [MOD p] := hmod.of_dvd hpd
          exact Nat.dvd_iff_mod_eq_zero.mpr (by rw [← h1]; exact Nat.mod_eq_zero_of_dvd hpb)
        have : p ∣ Nat.gcd r d := Nat.dvd_gcd hpr hpd
        rw [hrd.gcd_eq_one] at this
        exact hp_pr.ne_one (Nat.dvd_one.mp this)
      exact hno p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpk, by omega⟩, hpU, hpnd⟩) hpb
  have hcop_iff2 : ∀ b ∈ Finset.Ioc N N', (∀ p ∈ b.primeFactors, U < p) →
      (Nat.Coprime b (d * k) ↔ Nat.Coprime b d ∧ ∀ p ∈ P_k, ¬ p ∣ b) := by
    intro b hb hrough
    have hb0 : b ≠ 0 := by have := (Finset.mem_Ioc.mp hb).1; omega
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rintro ⟨hcd, hck⟩
      refine ⟨hcd, fun p hp hpb => ?_⟩
      have hp_pr := hP_prime p hp
      have hpk := Nat.dvd_of_mem_primeFactors (hP_sub hp)
      have : p ∣ Nat.gcd b k := Nat.dvd_gcd hpb hpk
      rw [hck.gcd_eq_one] at this
      exact hp_pr.ne_one (Nat.dvd_one.mp this)
    · rintro ⟨hcd, hno⟩
      refine ⟨hcd, Nat.coprime_iff_gcd_eq_one.mpr ?_⟩
      by_contra hne1
      set p := (b.gcd k).minFac
      have hp_pr : p.Prime := Nat.minFac_prime hne1
      have hpb : p ∣ b := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left b k)
      have hpk : p ∣ k := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right b k)
      have hpU : U < p := hrough p (Nat.mem_primeFactors.mpr ⟨hp_pr, hpb, hb0⟩)
      have hpnd : ¬ p ∣ d := by
        intro hpd
        have : p ∣ Nat.gcd b d := Nat.dvd_gcd hpb hpd
        rw [hcd.gcd_eq_one] at this
        exact hp_pr.ne_one (Nat.dvd_one.mp this)
      exact hno p (Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp_pr, hpk, by omega⟩, hpU, hpnd⟩) hpb
  have hsum1_eq : ∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k),
        (if ∀ p ∈ b.primeFactors, U < p then (1 : ℝ) else 0) =
      ∑ T ∈ P_k.powerset, (-1 : ℝ) ^ T.card *
        ∑ b ∈ (Finset.Ioc N N').filter
          (fun b => (∏ p ∈ T, p) ∣ b ∧ b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ) := by
    have hs1 : ∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k),
          (if ∀ p ∈ b.primeFactors, U < p then (1 : ℝ) else 0) =
        ∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p),
          (if ∀ p ∈ P_k, ¬ p ∣ b then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      by_cases hr_b : ∀ p ∈ b.primeFactors, U < p
      · by_cases hm_b : b ≡ r [MOD d]
        · have hiff := hcop_iff1 b hb hr_b
          by_cases hc : Nat.Coprime b k
          · have hno := (hiff.mp ⟨hm_b, hc⟩).2
            rw [if_pos ⟨hm_b, hc⟩, if_pos hr_b, if_pos ⟨hm_b, hr_b⟩, if_pos hno]
          · have hnot : ¬ ∀ p ∈ P_k, ¬ p ∣ b := fun h => hc (hiff.mpr ⟨hm_b, h⟩).2
            rw [if_neg (fun h => hc h.2), if_pos ⟨hm_b, hr_b⟩, if_neg hnot]
        · rw [if_neg (fun h => hm_b h.1), if_neg (fun h => hm_b h.1)]
      · simp only [hr_b, if_false, ite_self, and_false]
    rw [hs1]
    have hs2 : ∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p),
          (if ∀ p ∈ P_k, ¬ p ∣ b then (1 : ℝ) else 0) =
        ∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p),
          ∑ T ∈ P_k.powerset, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ b then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun b _ => (mobius_coprime_primes P_k hP_prime b).symm)
    rw [hs2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h1 : b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p <;> by_cases h2 : (∏ p ∈ T, p) ∣ b <;>
      simp [h1, h2]
  have hsum2_eq : ∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)),
        (if ∀ p ∈ b.primeFactors, U < p then (1 : ℝ) else 0) =
      ∑ T ∈ P_k.powerset, (-1 : ℝ) ^ T.card *
        ∑ b ∈ (Finset.Ioc N N').filter
          (fun b => (∏ p ∈ T, p) ∣ b ∧ Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ) := by
    have hs1 : ∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)),
          (if ∀ p ∈ b.primeFactors, U < p then (1 : ℝ) else 0) =
        ∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p),
          (if ∀ p ∈ P_k, ¬ p ∣ b then (1 : ℝ) else 0) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      refine Finset.sum_congr rfl (fun b hb => ?_)
      by_cases hr_b : ∀ p ∈ b.primeFactors, U < p
      · have hiff := hcop_iff2 b hb hr_b
        by_cases hcd : Nat.Coprime b d
        · by_cases hck : Nat.Coprime b (d * k)
          · have hno := (hiff.mp hck).2
            rw [if_pos hck, if_pos hr_b, if_pos ⟨hcd, hr_b⟩, if_pos hno]
          · have hnot : ¬ ∀ p ∈ P_k, ¬ p ∣ b := fun h => hck (hiff.mpr ⟨hcd, h⟩)
            rw [if_neg hck, if_pos ⟨hcd, hr_b⟩, if_neg hnot]
        · have hnot : ¬ Nat.Coprime b (d * k) := fun h => hcd (hiff.mp h).1
          rw [if_neg hnot, if_neg (fun h => hcd h.1)]
      · simp only [hr_b, if_false, ite_self, and_false]
    rw [hs1]
    have hs2 : ∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p),
          (if ∀ p ∈ P_k, ¬ p ∣ b then (1 : ℝ) else 0) =
        ∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p),
          ∑ T ∈ P_k.powerset, (-1 : ℝ) ^ T.card * (if (∏ p ∈ T, p) ∣ b then (1 : ℝ) else 0) :=
      Finset.sum_congr rfl (fun b _ => (mobius_coprime_primes P_k hP_prime b).symm)
    rw [hs2, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun T _ => ?_)
    rw [← Finset.mul_sum]; congr 1
    rw [Finset.sum_filter, Finset.sum_filter]
    refine Finset.sum_congr rfl (fun b _ => ?_)
    by_cases h1 : Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p <;> by_cases h2 : (∏ p ∈ T, p) ∣ b <;>
      simp [h1, h2]
  rw [hsum1_eq, hsum2_eq, Finset.mul_sum, ← Finset.sum_sub_distrib]
  have hterm_bound : ∀ T ∈ P_k.powerset,
      |(-1 : ℝ) ^ T.card *
          (∑ b ∈ (Finset.Ioc N N').filter
            (fun b => (∏ p ∈ T, p) ∣ b ∧ b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * ((-1 : ℝ) ^ T.card *
          (∑ b ∈ (Finset.Ioc N N').filter
            (fun b => (∏ p ∈ T, p) ∣ b ∧ Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)))| ≤
      (N' : ℝ) / Real.log x ^ (A' + 1) := by
    intro T hT
    have hTP : T ⊆ P_k := Finset.mem_powerset.mp hT
    set e := ∏ p ∈ T, p
    have he_pos : 1 ≤ e := Finset.prod_pos (fun p hp => (hP_prime p (hTP hp)).pos)
    have he_cop : Nat.Coprime e d := by
      refine Nat.Coprime.prod_left (fun p hp => ?_)
      have hp_pr := hP_prime p (hTP hp)
      have hpnd := (Finset.mem_filter.mp (hTP hp)).2.2
      exact hp_pr.coprime_iff_not_dvd.mpr hpnd
    have heU : ∀ p ∈ e.primeFactors, U < p := by
      intro p hp
      have hp_pr := Nat.prime_of_mem_primeFactors hp
      obtain ⟨q, hqT, hpq⟩ := (hp_pr.prime.dvd_finset_prod_iff (fun q => q)).mp (Nat.dvd_of_mem_primeFactors hp)
      have hq_pr := hP_prime q (hTP hqT)
      have hpeq : p = q := (hq_pr.eq_one_or_self_of_dvd p hpq).resolve_left hp_pr.ne_one
      rw [hpeq]; exact (Finset.mem_filter.mp (hTP hqT)).2.1
    obtain ⟨e_inv, hinv⟩ := exists_mul_modEq_one hd1 he_cop
    have hcop_reinv : Nat.Coprime (r * e_inv) d := by
      refine Nat.Coprime.mul_left hrd ?_
      have heinv_cop : Nat.Coprime e_inv d := by
        rw [Nat.coprime_iff_gcd_eq_one]
        by_contra hne1
        set p := (e_inv.gcd d).minFac
        have hp_pr := Nat.minFac_prime hne1
        have hpe : p ∣ e_inv := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_left _ _)
        have hpd : p ∣ d := dvd_trans (Nat.minFac_dvd _) (Nat.gcd_dvd_right _ _)
        have h1 : e * e_inv ≡ 1 [MOD p] := hinv.of_dvd hpd
        have h0 : p ∣ e * e_inv := dvd_mul_of_dvd_right hpe e
        have : 0 ≡ 1 [MOD p] := by
          calc 0 ≡ e * e_inv [MOD p] := (Nat.modEq_zero_iff_dvd.mpr h0).symm
            _ ≡ 1 [MOD p] := h1
        have : p ∣ 1 := Nat.modEq_zero_iff_dvd.mp this.symm
        exact hp_pr.ne_one (Nat.dvd_one.mp this)
      exact heinv_cop
    have hmod_iff : ∀ b' : ℕ, e * b' ≡ r [MOD d] ↔ b' ≡ r * e_inv [MOD d] := by
      intro b'
      constructor
      · intro h
        calc b' = 1 * b' := (one_mul b').symm
          _ ≡ (e * e_inv) * b' [MOD d] := Nat.ModEq.mul_right b' hinv.symm
          _ = (e * b') * e_inv := by ring
          _ ≡ r * e_inv [MOD d] := Nat.ModEq.mul_right e_inv h
      · intro h
        calc e * b' ≡ e * (r * e_inv) [MOD d] := Nat.ModEq.mul_left e h
          _ = r * (e * e_inv) := by ring
          _ ≡ r * 1 [MOD d] := Nat.ModEq.mul_left r hinv
          _ = r := mul_one r
    have hbij1 : ∑ b ∈ (Finset.Ioc N N').filter
          (fun b => e ∣ b ∧ b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ) =
        ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
          (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) := by
      refine (Finset.sum_bij (fun b' _ => e * b') ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro b' hb'
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hb' ⊢
        obtain ⟨⟨h1, h2⟩, hmod, hrough⟩ := hb'
        have hb'1 : 1 ≤ b' := lt_of_le_of_lt (Nat.zero_le _) h1
        refine ⟨⟨(Nat.div_lt_iff_lt_mul he_pos).mp h1 |> fun h => by rwa [mul_comm] at h,
                 (Nat.le_div_iff_mul_le he_pos).mp h2 |> fun h => by rwa [mul_comm] at h⟩,
                dvd_mul_right e b', (hmod_iff b').mpr hmod,
                (primeFactors_mul_gt_iff he_pos hb'1 heU).mpr hrough⟩
      · intro b₁ _ b₂ _ heq; exact Nat.eq_of_mul_eq_mul_left he_pos heq
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hb
        obtain ⟨⟨h1, h2⟩, ⟨b', rfl⟩, hmod, hrough⟩ := hb
        have hb'1 : 1 ≤ b' := Nat.pos_of_mul_pos_left (by omega : 0 < e * b')
        refine ⟨b', ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨(Nat.div_lt_iff_lt_mul he_pos).mpr (by rwa [mul_comm]),
                (Nat.le_div_iff_mul_le he_pos).mpr (by rwa [mul_comm])⟩,
               (hmod_iff b').mp hmod, (primeFactors_mul_gt_iff he_pos hb'1 heU).mp hrough⟩
    have hbij2 : ∑ b ∈ (Finset.Ioc N N').filter
          (fun b => e ∣ b ∧ Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ) =
        ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
          (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) := by
      refine (Finset.sum_bij (fun b' _ => e * b') ?_ ?_ ?_ (fun _ _ => rfl)).symm
      · intro b' hb'
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hb' ⊢
        obtain ⟨⟨h1, h2⟩, hcop, hrough⟩ := hb'
        have hb'1 : 1 ≤ b' := lt_of_le_of_lt (Nat.zero_le _) h1
        refine ⟨⟨(Nat.div_lt_iff_lt_mul he_pos).mp h1 |> fun h => by rwa [mul_comm] at h,
                 (Nat.le_div_iff_mul_le he_pos).mp h2 |> fun h => by rwa [mul_comm] at h⟩,
                dvd_mul_right e b', Nat.Coprime.mul_left he_cop hcop,
                (primeFactors_mul_gt_iff he_pos hb'1 heU).mpr hrough⟩
      · intro b₁ _ b₂ _ heq; exact Nat.eq_of_mul_eq_mul_left he_pos heq
      · intro b hb
        simp only [Finset.mem_filter, Finset.mem_Ioc] at hb
        obtain ⟨⟨h1, h2⟩, ⟨b', rfl⟩, hcop, hrough⟩ := hb
        have hb'1 : 1 ≤ b' := Nat.pos_of_mul_pos_left (by omega : 0 < e * b')
        refine ⟨b', ?_, rfl⟩
        simp only [Finset.mem_filter, Finset.mem_Ioc]
        exact ⟨⟨(Nat.div_lt_iff_lt_mul he_pos).mpr (by rwa [mul_comm]),
                (Nat.le_div_iff_mul_le he_pos).mpr (by rwa [mul_comm])⟩,
               (Nat.coprime_mul_iff_left.mp hcop).2, (primeFactors_mul_gt_iff he_pos hb'1 heU).mp hrough⟩
    have hfactor : |(-1 : ℝ) ^ T.card *
          (∑ b ∈ (Finset.Ioc N N').filter
            (fun b => e ∣ b ∧ b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * ((-1 : ℝ) ^ T.card *
          (∑ b ∈ (Finset.Ioc N N').filter
            (fun b => e ∣ b ∧ Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)))| =
        |(∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ))| := by
      rw [hbij1, hbij2]
      have : (-1 : ℝ) ^ T.card *
          (∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * ((-1 : ℝ) ^ T.card *
          (∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ))) =
        (-1 : ℝ) ^ T.card *
          ((∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ))) := by ring
      rw [this, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    rw [hfactor]
    by_cases hlarge : x ^ ((1 : ℝ) / 10) ≤ ((N / e : ℕ) : ℝ)
    · have hNe_ge4 : 4 ≤ N / e := by
        have : (4 : ℝ) ≤ ((N / e : ℕ) : ℝ) := le_trans hx10_ge4 hlarge
        exact_mod_cast this
      have hdiv_le : N' / e ≤ 4 * (N / e) := by
        have h1 : N' ≤ 2 * (e * (N / e) + e) := by
          have := Nat.lt_mul_div_succ N he_pos
          nlinarith
        have h2 : N' / e ≤ (2 * (e * (N / e) + e)) / e := Nat.div_le_div_right h1
        have h3 : 2 * (e * (N / e) + e) = e * (2 * (N / e) + 2) := by ring
        rw [h3, Nat.mul_div_cancel_left _ he_pos] at h2
        omega
      have hdiv_4x : ((N' / e : ℕ) : ℝ) ≤ 4 * x :=
        le_trans (by exact_mod_cast Nat.div_le_self N' e) hN'4x
      have h1 := hH1 (N / e) (N' / e) U d (r * e_inv) hlarge (Nat.div_le_div_right hNN')
        hdiv_le hdiv_4x hU hd1 hdB hcop_reinv
      refine le_trans h1 ?_
      gcongr; exact_mod_cast Nat.div_le_self N' e
    · push_neg at hlarge
      have hcard_le : ((N' / e : ℕ) : ℝ) ≤ 3 * x ^ ((1 : ℝ) / 10) := by
        have h1 : N' / e ≤ 2 * (N / e) + 2 := by
          have ha : N' ≤ 2 * (e * (N / e) + e) := by
            have := Nat.lt_mul_div_succ N he_pos; nlinarith
          have hb : N' / e ≤ (2 * (e * (N / e) + e)) / e := Nat.div_le_div_right ha
          have hc : 2 * (e * (N / e) + e) = e * (2 * (N / e) + 2) := by ring
          rw [hc, Nat.mul_div_cancel_left _ he_pos] at hb; exact hb
        have h1r : ((N' / e : ℕ) : ℝ) ≤ 2 * ((N / e : ℕ) : ℝ) + 2 := by exact_mod_cast h1
        linarith
      have hs1_nn : 0 ≤ ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) :=
        Finset.sum_nonneg (fun _ _ => by norm_num)
      have hs1_le : ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) ≤
          ((N' / e : ℕ) : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
        exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
      have hs2_nn : 0 ≤ ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) := by
        have : 0 ≤ ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) :=
          Finset.sum_nonneg (fun _ _ => by norm_num)
        positivity
      have hs2_le : ((1 : ℝ) / (Nat.totient d : ℝ)) *
            ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) ≤
          ((N' / e : ℕ) : ℝ) := by
        have hphi1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hd1
        have hinv1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi1 (by positivity)
        have hsum_le : ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ) ≤
            ((N' / e : ℕ) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, mul_one]
          exact_mod_cast le_trans (Finset.card_filter_le _ _) (by rw [Nat.card_Ioc]; exact Nat.sub_le _ _)
        calc ((1 : ℝ) / (Nat.totient d : ℝ)) *
              ∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
                (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ)
            ≤ 1 * ((N' / e : ℕ) : ℝ) :=
              mul_le_mul hinv1 hsum_le (Finset.sum_nonneg (fun _ _ => by norm_num)) (by norm_num)
          _ = ((N' / e : ℕ) : ℝ) := one_mul _
      have habs : |(∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
            (fun b' => b' ≡ r * e_inv [MOD d] ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b' ∈ (Finset.Ioc (N / e) (N' / e)).filter
              (fun b' => Nat.Coprime b' d ∧ ∀ p ∈ b'.primeFactors, U < p), (1 : ℝ))| ≤
          ((N' / e : ℕ) : ℝ) := by
        rw [abs_le]; constructor <;> linarith
      have hN'lb : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (N' : ℝ) :=
        le_trans hN_lb (by exact_mod_cast hNN')
      calc _ ≤ ((N' / e : ℕ) : ℝ) := habs
        _ ≤ 3 * x ^ ((1 : ℝ) / 10) := hcard_le
        _ ≤ x ^ (3 / 7 - 1 / 500 : ℝ) / Real.log x ^ (A' + 1) := hsmall_err
        _ ≤ (N' : ℝ) / Real.log x ^ (A' + 1) := by gcongr
  calc |∑ T ∈ P_k.powerset,
        ((-1 : ℝ) ^ T.card *
            (∑ b ∈ (Finset.Ioc N N').filter
              (fun b => (∏ p ∈ T, p) ∣ b ∧ b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) * ((-1 : ℝ) ^ T.card *
            (∑ b ∈ (Finset.Ioc N N').filter
              (fun b => (∏ p ∈ T, p) ∣ b ∧ Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ))))|
      ≤ ∑ T ∈ P_k.powerset,
          |(-1 : ℝ) ^ T.card *
              (∑ b ∈ (Finset.Ioc N N').filter
                (fun b => (∏ p ∈ T, p) ∣ b ∧ b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) * ((-1 : ℝ) ^ T.card *
              (∑ b ∈ (Finset.Ioc N N').filter
                (fun b => (∏ p ∈ T, p) ∣ b ∧ Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _T ∈ P_k.powerset, (N' : ℝ) / Real.log x ^ (A' + 1) := Finset.sum_le_sum hterm_bound
    _ = (P_k.powerset.card : ℝ) * ((N' : ℝ) / Real.log x ^ (A' + 1)) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (k.divisors.card : ℝ) * ((N' : ℝ) / Real.log x ^ A') := by
        have hcard : (P_k.powerset.card : ℝ) ≤ (k.divisors.card : ℝ) := by
          exact_mod_cast powerset_card_le_divisors_card hk1 hP_sub
        have hpow_le : Real.log x ^ A' ≤ Real.log x ^ (A' + 1) := by
          rw [pow_succ]; nlinarith [pow_nonneg hlog_pos.le A']
        have hdiv : (N' : ℝ) / Real.log x ^ (A' + 1) ≤ (N' : ℝ) / Real.log x ^ A' :=
          div_le_div_of_nonneg_left (Nat.cast_nonneg N') (by positivity) hpow_le
        exact mul_le_mul hcard hdiv (by positivity) (Nat.cast_nonneg _)
    _ = (k.divisors.card : ℝ) * (N' : ℝ) / Real.log x ^ A' := by ring

/- Section 5: Unified stopped-Buchstab decoupling bound -/

private lemma card_primes_gt_dvd_le {z X : ℕ} (hz : 1 ≤ z) (hpow : X < z ^ 7)
    (n : ℕ) (hn1 : 1 ≤ n) (hnX : n ≤ X) :
    ((Finset.Ioc z X).filter (fun p => p.Prime ∧ p ∣ n)).card ≤ 6 := by
  set S := (Finset.Ioc z X).filter (fun p => p.Prime ∧ p ∣ n)
  have hprod_dvd : (∏ p ∈ S, p) ∣ n :=
    Finset.prod_primes_dvd n (fun p hp => (Finset.mem_filter.mp hp).2.1.prime)
      (fun p hp => (Finset.mem_filter.mp hp).2.2)
  have hprod_le : ∏ p ∈ S, p ≤ n := Nat.le_of_dvd hn1 hprod_dvd
  have hpow_le : z ^ S.card ≤ ∏ p ∈ S, p := by
    calc z ^ S.card = ∏ _p ∈ S, z := (Finset.prod_const z).symm
      _ ≤ ∏ p ∈ S, p := Finset.prod_le_prod' (fun p hp =>
          le_of_lt (Finset.mem_Ioc.mp (Finset.mem_filter.mp hp).1).1)
  by_contra hgt
  push_neg at hgt
  have h7 : z ^ 7 ≤ z ^ S.card := Nat.pow_le_pow_right hz hgt
  omega

private lemma stopped_diff_bound_aux
    (Ir Is It Im : Finset ℕ)
    (htot : ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256)
    (hrp : ∀ r ∈ Ir, 1 ≤ r) (hsp : ∀ s ∈ Is, 1 ≤ s)
    (htp : ∀ t ∈ It, 1 ≤ t) (hmp : ∀ m ∈ Im, 1 ≤ m)
    (x ε η : ℝ) (X z w z₀ X₀ K_J K_A : ℕ) (D₀ : Finset ℕ)
    (stp : ℕ → Finset ℕ) (L M : ℕ → ℕ)
    (hlog2 : 27 ≤ Real.log x)
    (hη_eq : η = 1 / Real.log x ^ 82)
    (hη_pos : 0 < η) (hη_le : η ≤ 1 / 3)
    (hX1 : 1 ≤ X)
    (hX0_le : (X₀ : ℝ) ≤ (X : ℝ) / Real.log x ^ 80)
    (hX_inv : 1 ≤ (X : ℝ) / Real.log x ^ 82)
    (hK_J_le : (K_J : ℝ) ≤ 3 * Real.log x ^ 83)
    (herr_small :
      3072 * Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) +
      12 * Real.sqrt (Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
          Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) ≤ (ε / 2) * x / Real.log x)
    (hD₀_card : ∀ n ∈ Finset.Icc 1 X, (D₀.filter (fun d₀ => d₀ ∣ n)).card ≤ 6)
    (hJ_part : Finset.Ioc z₀ z = (Finset.range K_J).biUnion (fun j => Finset.Ioc (L j) (L (j + 1))))
    (hA_part : Finset.Ioc w (w * z) = (Finset.range K_A).biUnion (fun i => Finset.Ioc (M i) (M (i + 1))))
    (hJ_disj : ((Finset.range K_J : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun j => Finset.Ioc (L j) (L (j + 1))))
    (hA_disj : ((Finset.range K_A : Finset ℕ) : Set ℕ).PairwiseDisjoint (fun i => Finset.Ioc (M i) (M (i + 1))))
    (hstp_bounds : ∀ d₀ ∈ D₀, ∀ d ∈ stp d₀, d.minFac ∈ Finset.Ioc z₀ z ∧ d₀ * d ∈ Finset.Ioc w (w * z))
    (hM_pos : ∀ i, 0 < M i)
    (hM_step : ∀ i, M i < M (i + 1) → (M (i + 1) : ℝ) ≤ (1 + 3 * η) * (M i : ℝ))
    (hL_inv : ∀ j, ∑ m ∈ Finset.Ioc (L j) (L (j + 1)), (1 : ℝ) / (m : ℝ) ≤ 3 * η) :
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    let W_exact : ℕ → ℝ := fun n =>
      ∑ d₀ ∈ D₀, ∑ d ∈ stp d₀, (-1 : ℝ) ^ d.primeFactors.card *
        (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0)
    let W_dec : ℕ → ℝ := fun n =>
      ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
        ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
                ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0)
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, (W_exact n - W_dec n) * Δ n u| ≤
      (ε / 2) * x / Real.log x := by
  dsimp only
  set box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
    (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
    (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
  let W_exact : ℕ → ℝ := fun n =>
    ∑ d₀ ∈ D₀, ∑ d ∈ stp d₀, (-1 : ℝ) ^ d.primeFactors.card *
      (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0)
  let W_dec : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
      ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
        (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
        (-1 : ℝ) ^ d.primeFactors.card *
          (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
              ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0)
  have hlog_pos : 0 < Real.log x := by linarith
  have hW_exact_eq : ∀ n, W_exact n =
      ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
        ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0) := by
    intro n
    dsimp only [W_exact]
    have hswap1 : ∀ d₀ ∈ D₀,
        ∑ d ∈ stp d₀, (-1 : ℝ) ^ d.primeFactors.card *
          (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0) =
        ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
          ∑ d ∈ (stp d₀).filter
            (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
            (-1 : ℝ) ^ d.primeFactors.card *
              (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0) := by
      intro d₀ hd₀
      have hpart : stp d₀ = (Finset.range K_J ×ˢ Finset.range K_A).biUnion (fun ji =>
          (stp d₀).filter (fun d => L ji.1 < d.minFac ∧ d.minFac ≤ L (ji.1 + 1) ∧
            M ji.2 < d₀ * d ∧ d₀ * d ≤ M (ji.2 + 1))) := by
        ext d; simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
        constructor
        · intro hd
          obtain ⟨hmf, hd0d⟩ := hstp_bounds d₀ hd₀ d hd
          rw [hJ_part, Finset.mem_biUnion] at hmf
          rw [hA_part, Finset.mem_biUnion] at hd0d
          obtain ⟨j, hj, hmfj⟩ := hmf
          obtain ⟨i, hi, hd0di⟩ := hd0d
          exact ⟨(j, i), ⟨hj, hi⟩, hd, (Finset.mem_Ioc.mp hmfj).1, (Finset.mem_Ioc.mp hmfj).2,
            (Finset.mem_Ioc.mp hd0di).1, (Finset.mem_Ioc.mp hd0di).2⟩
        · rintro ⟨_, _, hd, _⟩; exact hd
      have hdisj : ((Finset.range K_J ×ˢ Finset.range K_A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
          (fun ji => (stp d₀).filter (fun d => L ji.1 < d.minFac ∧ d.minFac ≤ L (ji.1 + 1) ∧
            M ji.2 < d₀ * d ∧ d₀ * d ≤ M (ji.2 + 1))) := by
        intro p₁ hp₁ p₂ hp₂ hne
        rw [Function.onFun, Finset.disjoint_left]
        intro d hd1 hd2
        have h1 := (Finset.mem_filter.mp hd1).2
        have h2 := (Finset.mem_filter.mp hd2).2
        have hp1' := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
        have hp2' := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
        by_cases hfst : p₁.1 = p₂.1
        · have hsnd : p₁.2 ≠ p₂.2 := fun h => hne (Prod.ext hfst h)
          exact Finset.disjoint_left.mp (hA_disj hp1'.2 hp2'.2 hsnd)
            (Finset.mem_Ioc.mpr ⟨h1.2.2.1, h1.2.2.2⟩) (Finset.mem_Ioc.mpr ⟨h2.2.2.1, h2.2.2.2⟩)
        · exact Finset.disjoint_left.mp (hJ_disj hp1'.1 hp2'.1 hfst)
            (Finset.mem_Ioc.mpr ⟨h1.1, h1.2.1⟩) (Finset.mem_Ioc.mpr ⟨h2.1, h2.2.1⟩)
      conv_lhs => rw [hpart]
      rw [Finset.sum_biUnion hdisj, Finset.sum_product]
    rw [Finset.sum_congr rfl hswap1, Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  have hW_bound : ∀ n ∈ Finset.Ioc 1 X, |W_exact n - W_dec n| ≤ 12 * (tau 1 n : ℝ) := by
    intro n hn
    have hn_icc : n ∈ Finset.Icc 1 X := by
      have h := Finset.mem_Ioc.mp hn; exact Finset.mem_Icc.mpr ⟨by omega, h.2⟩
    have hn0 : n ≠ 0 := by have := (Finset.mem_Ioc.mp hn).1; omega
    have hle_sum : ∀ (f : ℕ → ℕ → ℕ → ℕ → ℝ),
        (∀ j i d₀ d, |f j i d₀ d| ≤ if d₀ * d ∣ n then (1 : ℝ) else 0) →
        |∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
          ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
            (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
            f j i d₀ d| ≤ 6 * (tau 1 n : ℝ) := by
      intro f hf
      have h1 : |∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
            ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
              (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
              f j i d₀ d| ≤
          ∑ d₀ ∈ D₀, ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
            ∑ d ∈ (stp d₀).filter
              (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
              (if d₀ * d ∣ n then (1 : ℝ) else 0) := by
        calc _ ≤ ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A, ∑ d₀ ∈ D₀,
              ∑ d ∈ (stp d₀).filter
                (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
                |f j i d₀ d| :=
              le_trans (Finset.abs_sum_le_sum_abs _ _)
                (Finset.sum_le_sum (fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                  (Finset.sum_le_sum (fun _ _ => le_trans (Finset.abs_sum_le_sum_abs _ _)
                    (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))))))
          _ ≤ ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A, ∑ d₀ ∈ D₀,
              ∑ d ∈ (stp d₀).filter
                (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
                (if d₀ * d ∣ n then (1 : ℝ) else 0) :=
              Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun i _ =>
                Finset.sum_le_sum (fun d₀ _ => Finset.sum_le_sum (fun d _ => hf j i d₀ d))))
          _ = ∑ d₀ ∈ D₀, ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
              ∑ d ∈ (stp d₀).filter
                (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
                (if d₀ * d ∣ n then (1 : ℝ) else 0) := by
              calc ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A, ∑ d₀ ∈ D₀,
                    ∑ d ∈ (stp d₀).filter
                      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
                      (if d₀ * d ∣ n then (1 : ℝ) else 0)
                  = ∑ j ∈ Finset.range K_J, ∑ d₀ ∈ D₀, ∑ i ∈ Finset.range K_A,
                    ∑ d ∈ (stp d₀).filter
                      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
                      (if d₀ * d ∣ n then (1 : ℝ) else 0) :=
                    Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
                _ = ∑ d₀ ∈ D₀, ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
                    ∑ d ∈ (stp d₀).filter
                      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
                      (if d₀ * d ∣ n then (1 : ℝ) else 0) := Finset.sum_comm
      have hcollapse : ∀ d₀ ∈ D₀,
          ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
            ∑ d ∈ (stp d₀).filter
              (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
              (if d₀ * d ∣ n then (1 : ℝ) else 0) =
          ∑ d ∈ stp d₀, (if d₀ * d ∣ n then (1 : ℝ) else 0) := by
        intro d₀ hd₀
        have hpart : stp d₀ = (Finset.range K_J ×ˢ Finset.range K_A).biUnion (fun ji =>
            (stp d₀).filter (fun d => L ji.1 < d.minFac ∧ d.minFac ≤ L (ji.1 + 1) ∧
              M ji.2 < d₀ * d ∧ d₀ * d ≤ M (ji.2 + 1))) := by
          ext d; simp only [Finset.mem_biUnion, Finset.mem_product, Finset.mem_filter]
          constructor
          · intro hd
            obtain ⟨hmf, hd0d⟩ := hstp_bounds d₀ hd₀ d hd
            rw [hJ_part, Finset.mem_biUnion] at hmf
            rw [hA_part, Finset.mem_biUnion] at hd0d
            obtain ⟨j, hj, hmfj⟩ := hmf; obtain ⟨i, hi, hd0di⟩ := hd0d
            exact ⟨(j, i), ⟨hj, hi⟩, hd, (Finset.mem_Ioc.mp hmfj).1, (Finset.mem_Ioc.mp hmfj).2,
              (Finset.mem_Ioc.mp hd0di).1, (Finset.mem_Ioc.mp hd0di).2⟩
          · rintro ⟨_, _, hd, _⟩; exact hd
        have hdisj : ((Finset.range K_J ×ˢ Finset.range K_A : Finset (ℕ × ℕ)) : Set (ℕ × ℕ)).PairwiseDisjoint
            (fun ji => (stp d₀).filter (fun d => L ji.1 < d.minFac ∧ d.minFac ≤ L (ji.1 + 1) ∧
              M ji.2 < d₀ * d ∧ d₀ * d ≤ M (ji.2 + 1))) := by
          intro p₁ hp₁ p₂ hp₂ hne
          rw [Function.onFun, Finset.disjoint_left]
          intro d hd1 hd2
          have h1' := (Finset.mem_filter.mp hd1).2; have h2' := (Finset.mem_filter.mp hd2).2
          have hp1' := Finset.mem_product.mp (Finset.mem_coe.mp hp₁)
          have hp2' := Finset.mem_product.mp (Finset.mem_coe.mp hp₂)
          by_cases hfst : p₁.1 = p₂.1
          · exact Finset.disjoint_left.mp (hA_disj hp1'.2 hp2'.2 (fun h => hne (Prod.ext hfst h)))
              (Finset.mem_Ioc.mpr ⟨h1'.2.2.1, h1'.2.2.2⟩) (Finset.mem_Ioc.mpr ⟨h2'.2.2.1, h2'.2.2.2⟩)
          · exact Finset.disjoint_left.mp (hJ_disj hp1'.1 hp2'.1 hfst)
              (Finset.mem_Ioc.mpr ⟨h1'.1, h1'.2.1⟩) (Finset.mem_Ioc.mpr ⟨h2'.1, h2'.2.1⟩)
        conv_rhs => rw [hpart]
        rw [Finset.sum_biUnion hdisj, Finset.sum_product]
      calc _ ≤ ∑ d₀ ∈ D₀, ∑ d ∈ stp d₀, (if d₀ * d ∣ n then (1 : ℝ) else 0) :=
            le_trans h1 (le_of_eq (Finset.sum_congr rfl hcollapse))
        _ ≤ ∑ d₀ ∈ D₀.filter (fun d₀ => d₀ ∣ n), (tau 1 n : ℝ) := by
            rw [Finset.sum_filter]
            refine Finset.sum_le_sum (fun d₀ _ => ?_)
            by_cases hd0n : d₀ ∣ n
            · rw [if_pos hd0n, ← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul, mul_one,
                tau_one_eq_card_divisors]
              exact_mod_cast Finset.card_le_card (fun d hd =>
                Nat.mem_divisors.mpr ⟨dvd_trans (dvd_mul_left d d₀) (Finset.mem_filter.mp hd).2, hn0⟩)
            · rw [if_neg hd0n]
              have hzero : ∀ d ∈ stp d₀, (if d₀ * d ∣ n then (1 : ℝ) else 0) = 0 := by
                intro d _; rw [if_neg (fun h => hd0n (dvd_trans (dvd_mul_right d₀ d) h))]
              rw [Finset.sum_congr rfl hzero, Finset.sum_const_zero]
        _ = ((D₀.filter (fun d₀ => d₀ ∣ n)).card : ℝ) * (tau 1 n : ℝ) := by
            rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ 6 * (tau 1 n : ℝ) := mul_le_mul_of_nonneg_right
            (by exact_mod_cast hD₀_card n hn_icc) (Nat.cast_nonneg _)
    have hEx : |W_exact n| ≤ 6 * (tau 1 n : ℝ) := by
      rw [hW_exact_eq n]
      refine hle_sum _ (fun _ _ d₀ d => ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      by_cases h1' : d₀ * d ∣ n
      · rw [if_pos h1']; split_ifs <;> norm_num
      · rw [if_neg h1', if_neg (fun h => h1' h.1), abs_zero]
    have hDec : |W_dec n| ≤ 6 * (tau 1 n : ℝ) := by
      refine hle_sum _ (fun j i d₀ d => ?_)
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
      by_cases h1' : d₀ * d ∣ n
      · rw [if_pos h1']; split_ifs <;> norm_num
      · rw [if_neg h1', if_neg (fun h => h1' h.1), abs_zero]
    calc |W_exact n - W_dec n| ≤ |W_exact n| + |W_dec n| := abs_sub _ _
      _ ≤ 6 * (tau 1 n : ℝ) + 6 * (tau 1 n : ℝ) := add_le_add hEx hDec
      _ = 12 * (tau 1 n : ℝ) := by ring
  set S_low := Finset.Ioc 1 (2 * X₀)
  set S_high := Finset.Ioc ⌊(X : ℝ) / (1 + 3 * η)⌋₊ X
  set S_mf := (Finset.Ioc 1 X).filter (fun n =>
    ∃ j ∈ Finset.range K_J, ∃ p₁ ∈ Finset.Ioc (L j) (L (j + 1)),
      ∃ p₂ ∈ Finset.Ioc (L j) (L (j + 1)), p₁ * p₂ ∣ n)
  set S_err := (S_low ∪ S_high ∪ S_mf).filter (fun n => n ∈ Finset.Ioc 1 X)
  have hS_err_sub : S_err ⊆ Finset.Ioc 1 X := fun n hn => (Finset.mem_filter.mp hn).2
  have hW_eq_outside : ∀ n ∈ Finset.Ioc 1 X, n ∉ S_err → W_exact n = W_dec n := by
    intro n hn hn_not
    rw [hW_exact_eq n]
    refine Finset.sum_congr rfl (fun j hj => Finset.sum_congr rfl (fun i _ =>
      Finset.sum_congr rfl (fun d₀ _ => Finset.sum_congr rfl (fun d hd => ?_))))
    congr 1
    have hcond := (Finset.mem_filter.mp hd).2
    obtain ⟨hLj, hUj, hMi, hMip⟩ := hcond
    have hM_lt : M i < M (i + 1) := lt_of_lt_of_le hMi hMip
    have hMstep := hM_step i hM_lt
    have hM2 : M (i + 1) ≤ 2 * M i := by
      have : (M (i + 1) : ℝ) ≤ 2 * (M i : ℝ) := by
        calc (M (i + 1) : ℝ) ≤ (1 + 3 * η) * (M i : ℝ) := hMstep
          _ ≤ 2 * (M i : ℝ) := by nlinarith only [hη_le, Nat.cast_nonneg (α := ℝ) (M i)]
      exact_mod_cast this
    have hMi_pos : 0 < M i := hM_pos i
    have hMip_pos : 0 < M (i + 1) := by omega
    by_cases hdvd : d₀ * d ∣ n
    · set k := n / (d₀ * d)
      have hn_eq : d₀ * d * k = n := Nat.mul_div_cancel' hdvd
      have hnot_low : ¬ n ≤ 2 * X₀ := by
        intro hle
        apply hn_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_left _ ?_), hn⟩
        exact Finset.mem_Ioc.mpr ⟨(Finset.mem_Ioc.mp hn).1, hle⟩
      have hnot_high : ¬ ⌊(X : ℝ) / (1 + 3 * η)⌋₊ < n := by
        intro hgt
        apply hn_not
        refine Finset.mem_filter.mpr ⟨Finset.mem_union_left _ (Finset.mem_union_right _ ?_), hn⟩
        exact Finset.mem_Ioc.mpr ⟨hgt, (Finset.mem_Ioc.mp hn).2⟩
      have hk_gt : X₀ / M i < k := by
        by_contra hle; push_neg at hle
        have : n ≤ 2 * X₀ := by
          calc n = (d₀ * d) * k := hn_eq.symm
            _ ≤ M (i + 1) * (X₀ / M i) := Nat.mul_le_mul hMip hle
            _ ≤ (2 * M i) * (X₀ / M i) := Nat.mul_le_mul_right _ hM2
            _ = 2 * (M i * (X₀ / M i)) := by ring
            _ ≤ 2 * X₀ := Nat.mul_le_mul_left 2 (Nat.mul_div_le X₀ (M i))
        exact hnot_low this
      have hk_le : k ≤ X / M (i + 1) := by
        by_contra hgt; push_neg at hgt
        have hXlt : X < M (i + 1) * k := by
          have := (Nat.div_lt_iff_lt_mul hMip_pos).mp hgt; rwa [mul_comm] at this
        have hXlt_r : (X : ℝ) < (M (i + 1) : ℝ) * (k : ℝ) := by exact_mod_cast hXlt
        have hn_gt : (X : ℝ) / (1 + 3 * η) < (n : ℝ) := by
          rw [div_lt_iff₀ (by positivity)]
          have h1 : (M (i + 1) : ℝ) * (k : ℝ) ≤ (1 + 3 * η) * (M i : ℝ) * (k : ℝ) := by
            have := mul_le_mul_of_nonneg_right hMstep (Nat.cast_nonneg k); linarith
          have h2 : (M i : ℝ) * (k : ℝ) ≤ ((d₀ * d : ℕ) : ℝ) * (k : ℝ) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hMi.le) (Nat.cast_nonneg k)
          have h3 : ((d₀ * d : ℕ) : ℝ) * (k : ℝ) = (n : ℝ) := by exact_mod_cast hn_eq
          nlinarith only [hXlt_r, h1, h2, h3, hη_pos]
        exact hnot_high ((Nat.floor_lt (by positivity)).mpr hn_gt)
      have hrough_iff : (∀ p ∈ k.primeFactors, d.minFac ≤ p) ↔ (∀ p ∈ k.primeFactors, L (j + 1) < p) := by
        constructor
        · intro hall p hp
          by_contra hle; push_neg at hle
          have hp_in : p ∈ Finset.Ioc (L j) (L (j + 1)) :=
            Finset.mem_Ioc.mpr ⟨lt_of_lt_of_le hLj (hall p hp), hle⟩
          have hmf_in : d.minFac ∈ Finset.Ioc (L j) (L (j + 1)) :=
            Finset.mem_Ioc.mpr ⟨hLj, hUj⟩
          have hp1p2 : d.minFac * p ∣ n := by
            have h1 : d.minFac ∣ d := Nat.minFac_dvd d
            have h2 : p ∣ k := Nat.dvd_of_mem_primeFactors hp
            calc d.minFac * p ∣ d * k := Nat.mul_dvd_mul h1 h2
              _ ∣ d₀ * (d * k) := dvd_mul_left _ d₀
              _ = n := by rw [← mul_assoc, hn_eq]
          apply hn_not
          refine Finset.mem_filter.mpr ⟨Finset.mem_union_right _ ?_, hn⟩
          exact Finset.mem_filter.mpr ⟨hn, j, hj, d.minFac, hmf_in, p, hp_in, hp1p2⟩
        · intro hall p hp
          exact le_trans hUj (le_of_lt (hall p hp))
      simp only [hdvd, true_and, hk_gt, hk_le, hrough_iff]
    · simp [hdvd]
  have hS_err_card : (S_err.card : ℝ) ≤ 4 * (X : ℝ) / Real.log x ^ 80 := by
    have hlow_c : (S_low.card : ℝ) ≤ 2 * (X : ℝ) / Real.log x ^ 80 := by
      have h1 : S_low.card ≤ 2 * X₀ := by dsimp [S_low]; rw [Nat.card_Ioc]; omega
      calc (S_low.card : ℝ) ≤ 2 * (X₀ : ℝ) := by exact_mod_cast h1
        _ ≤ 2 * ((X : ℝ) / Real.log x ^ 80) := mul_le_mul_of_nonneg_left hX0_le (by norm_num)
        _ = 2 * (X : ℝ) / Real.log x ^ 80 := by ring
    have hhigh_c : (S_high.card : ℝ) ≤ (X : ℝ) / Real.log x ^ 80 := by
      have h1 : (S_high.card : ℝ) ≤ (X : ℝ) - ((⌊(X : ℝ) / (1 + 3 * η)⌋₊ : ℕ) : ℝ) := by
        dsimp [S_high]; rw [Nat.card_Ioc]
        by_cases hle : ⌊(X : ℝ) / (1 + 3 * η)⌋₊ ≤ X
        · rw [Nat.cast_sub hle]
        · have hsub0 : X - ⌊(X : ℝ) / (1 + 3 * η)⌋₊ = 0 := by omega
          have hfl : ((⌊(X : ℝ) / (1 + 3 * η)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) := by
            calc ((⌊(X : ℝ) / (1 + 3 * η)⌋₊ : ℕ) : ℝ) ≤ (X : ℝ) / (1 + 3 * η) := Nat.floor_le (by positivity)
              _ ≤ (X : ℝ) := div_le_self (Nat.cast_nonneg X) (by linarith only [hη_pos])
          rw [hsub0]; simp only [Nat.cast_zero]; linarith only [hfl]
      have h2 : (X : ℝ) / (1 + 3 * η) - 1 ≤ ((⌊(X : ℝ) / (1 + 3 * η)⌋₊ : ℕ) : ℝ) := by
        linarith only [Nat.lt_floor_add_one ((X : ℝ) / (1 + 3 * η))]
      have h3 : (X : ℝ) - (X : ℝ) / (1 + 3 * η) ≤ 3 * η * (X : ℝ) := by
        have hpos : 0 < 1 + 3 * η := by linarith only [hη_pos]
        have hmul : ((X : ℝ) - (X : ℝ) / (1 + 3 * η)) * (1 + 3 * η) = 3 * η * (X : ℝ) := by
          field_simp; ring
        have hnn : 0 ≤ (X : ℝ) - (X : ℝ) / (1 + 3 * η) := by
          have := div_le_self (Nat.cast_nonneg X) (show (1 : ℝ) ≤ 1 + 3 * η by linarith only [hη_pos])
          linarith only [this]
        have hge1 : (1 : ℝ) ≤ 1 + 3 * η := by linarith only [hη_pos]
        nlinarith only [hmul, hnn, hge1]
      have h4 : 3 * η * (X : ℝ) + 1 ≤ 4 * (X : ℝ) / Real.log x ^ 82 := by
        have heq : 3 * η * (X : ℝ) = 3 * ((X : ℝ) / Real.log x ^ 82) := by rw [hη_eq]; ring
        have heq2 : 4 * (X : ℝ) / Real.log x ^ 82 = 4 * ((X : ℝ) / Real.log x ^ 82) := by ring
        linarith only [heq, heq2, hX_inv]
      have h5 : 4 * (X : ℝ) / Real.log x ^ 82 ≤ (X : ℝ) / Real.log x ^ 80 := by
        have hsq : (4 : ℝ) ≤ Real.log x ^ 2 := by nlinarith only [hlog2]
        have hpow : Real.log x ^ 82 = Real.log x ^ 80 * Real.log x ^ 2 := by ring
        rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
        have hmul := mul_le_mul_of_nonneg_left hsq (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg hlog_pos.le 80))
        linarith only [hmul]
      linarith only [h1, h2, h3, h4, h5]
    have hmf_c : (S_mf.card : ℝ) ≤ (X : ℝ) / Real.log x ^ 80 := by
      have hsub_u : S_mf ⊆ (Finset.range K_J).biUnion (fun j =>
          (Finset.Ioc (L j) (L (j + 1)) ×ˢ Finset.Ioc (L j) (L (j + 1))).biUnion (fun pp =>
            (Finset.Ioc 1 X).filter (fun n => pp.1 * pp.2 ∣ n))) := by
        intro n hn
        obtain ⟨hnI, j, hj, p₁, hp₁, p₂, hp₂, hdvd⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_biUnion.mpr ⟨j, hj, Finset.mem_biUnion.mpr
          ⟨(p₁, p₂), Finset.mem_product.mpr ⟨hp₁, hp₂⟩, Finset.mem_filter.mpr ⟨hnI, hdvd⟩⟩⟩
      have hcard_mult : ∀ d : ℕ, 1 ≤ d →
          (((Finset.Ioc 1 X).filter (fun n => d ∣ n)).card : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
        intro d hd
        have hnat : ((Finset.Ioc 1 X).filter (fun n => d ∣ n)).card ≤ X / d := by
          have himg : (Finset.Ioc 1 X).filter (fun n => d ∣ n) ⊆
              (Finset.Icc 1 (X / d)).image (fun k => d * k) := by
            intro n hn
            obtain ⟨hnI, k, rfl⟩ := Finset.mem_filter.mp hn
            have hn1 := (Finset.mem_Ioc.mp hnI).1
            have hnX := (Finset.mem_Ioc.mp hnI).2
            exact Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr
              ⟨Nat.pos_of_mul_pos_left (by omega : 0 < d * k),
               (Nat.le_div_iff_mul_le hd).mpr (by rw [mul_comm]; exact hnX)⟩, rfl⟩
          calc ((Finset.Ioc 1 X).filter (fun n => d ∣ n)).card
              ≤ ((Finset.Icc 1 (X / d)).image (fun k => d * k)).card := Finset.card_le_card himg
            _ ≤ (Finset.Icc 1 (X / d)).card := Finset.card_image_le
            _ = X / d := by simp [Nat.card_Icc]
        exact le_trans (by exact_mod_cast hnat) Nat.cast_div_le
      have hnat_u : S_mf.card ≤ ∑ j ∈ Finset.range K_J,
          ∑ pp ∈ Finset.Ioc (L j) (L (j + 1)) ×ˢ Finset.Ioc (L j) (L (j + 1)),
            ((Finset.Ioc 1 X).filter (fun n => pp.1 * pp.2 ∣ n)).card :=
        le_trans (Finset.card_le_card hsub_u)
          (le_trans Finset.card_biUnion_le (Finset.sum_le_sum (fun _ _ => Finset.card_biUnion_le)))
      have hreal_u : (S_mf.card : ℝ) ≤ ∑ j ∈ Finset.range K_J,
          ∑ pp ∈ Finset.Ioc (L j) (L (j + 1)) ×ˢ Finset.Ioc (L j) (L (j + 1)),
            (((Finset.Ioc 1 X).filter (fun n => pp.1 * pp.2 ∣ n)).card : ℝ) := by
        exact_mod_cast hnat_u
      calc (S_mf.card : ℝ)
          ≤ ∑ j ∈ Finset.range K_J,
              ∑ pp ∈ Finset.Ioc (L j) (L (j + 1)) ×ˢ Finset.Ioc (L j) (L (j + 1)),
                (X : ℝ) / ((pp.1 * pp.2 : ℕ) : ℝ) := by
            refine le_trans hreal_u (Finset.sum_le_sum (fun j _ => Finset.sum_le_sum (fun pp hpp => ?_)))
            have h1 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hpp).1).1
            have h2 := (Finset.mem_Ioc.mp (Finset.mem_product.mp hpp).2).1
            exact hcard_mult (pp.1 * pp.2) (Nat.mul_pos (by omega) (by omega))
        _ = (X : ℝ) * ∑ j ∈ Finset.range K_J,
              (∑ m ∈ Finset.Ioc (L j) (L (j + 1)), (1 : ℝ) / (m : ℝ)) ^ 2 := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl (fun j _ => ?_)
            rw [sq, Finset.sum_mul_sum, ← Finset.sum_product', Finset.mul_sum]
            refine Finset.sum_congr rfl (fun pp _ => ?_)
            push_cast; ring
        _ ≤ (X : ℝ) * ∑ _j ∈ Finset.range K_J, (3 * η) ^ 2 := by
            refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum (fun j _ => ?_)) (Nat.cast_nonneg X)
            have hnn : 0 ≤ ∑ m ∈ Finset.Ioc (L j) (L (j + 1)), (1 : ℝ) / (m : ℝ) :=
              Finset.sum_nonneg (fun _ _ => by positivity)
            exact pow_le_pow_left₀ hnn (hL_inv j) 2
        _ = (X : ℝ) * ((K_J : ℝ) * (9 * η ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
        _ ≤ (X : ℝ) * ((3 * Real.log x ^ 83) * (9 * (1 / Real.log x ^ 82) ^ 2)) := by
            rw [hη_eq]; gcongr
        _ = 27 * (X : ℝ) / Real.log x ^ 81 := by
            have hne : Real.log x ≠ 0 := hlog_pos.ne'
            field_simp; ring
        _ ≤ (X : ℝ) / Real.log x ^ 80 := by
            have hpow : Real.log x ^ 81 = Real.log x ^ 80 * Real.log x := by ring
            rw [hpow, div_le_div_iff₀ (by positivity) (by positivity)]
            have hmul := mul_le_mul_of_nonneg_left hlog2 (mul_nonneg (Nat.cast_nonneg X) (pow_nonneg hlog_pos.le 80))
            linarith only [hmul]
    have hcard_nat : S_err.card ≤ S_low.card + S_high.card + S_mf.card := by
      calc S_err.card ≤ (S_low ∪ S_high ∪ S_mf).card := Finset.card_filter_le _ _
        _ ≤ (S_low ∪ S_high).card + S_mf.card := Finset.card_union_le _ _
        _ ≤ S_low.card + S_high.card + S_mf.card := Nat.add_le_add_right (Finset.card_union_le _ _) _
    have hcard_r : (S_err.card : ℝ) ≤ (S_low.card : ℝ) + (S_high.card : ℝ) + (S_mf.card : ℝ) := by
      exact_mod_cast hcard_nat
    have hsum4 : 2 * (X : ℝ) / Real.log x ^ 80 + (X : ℝ) / Real.log x ^ 80 + (X : ℝ) / Real.log x ^ 80 =
        4 * (X : ℝ) / Real.log x ^ 80 := by ring
    linarith only [hcard_r, hlow_c, hhigh_c, hmf_c, hsum4]
  have hrestrict : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, (W_exact n - W_dec n) * Δ n u =
      ∑ u ∈ box, ∑ n ∈ S_err, (W_exact n - W_dec n) * Δ n u := by
    refine Finset.sum_congr rfl (fun u _ => ?_)
    symm
    refine Finset.sum_subset hS_err_sub (fun n hn hn_not => ?_)
    rw [hW_eq_outside n hn hn_not, sub_self, zero_mul]
  rw [hrestrict]
  have h1 := error_set_bound Ir Is It Im htot hrp hsp htp hmp X hX1 S_err hS_err_sub
    (fun n => W_exact n - W_dec n) (fun n hn => hW_bound n (hS_err_sub hn))
  refine le_trans h1 (le_trans ?_ herr_small)
  gcongr

private lemma stopped_W_dec_eq_rect_aux
    (box : Finset (ℕ × ℕ × ℕ × ℕ)) (Δ : ℕ → ℕ × ℕ × ℕ × ℕ → ℝ)
    (X X₀ K_J K_A : ℕ) (D₀ : Finset ℕ) (stp : ℕ → Finset ℕ) (L M : ℕ → ℕ)
    (hM_ge1 : ∀ i, 1 ≤ M i) :
    let α : ℕ → ℕ → ℕ → ℝ := fun j i a =>
      ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
        (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a),
        (-1 : ℝ) ^ d.primeFactors.card
    let β : ℕ → ℕ → ℝ := fun j b => if ∀ p ∈ b.primeFactors, L (j + 1) < p then (1 : ℝ) else 0
    let W_dec : ℕ → ℝ := fun n =>
      ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
        ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
                ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0)
    ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_dec n * Δ n u =
      ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
        ∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
          ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ (a * b) u := by
  dsimp only
  let α : ℕ → ℕ → ℕ → ℝ := fun j i a =>
    ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a),
      (-1 : ℝ) ^ d.primeFactors.card
  let β : ℕ → ℕ → ℝ := fun j b => if ∀ p ∈ b.primeFactors, L (j + 1) < p then (1 : ℝ) else 0
  simp_rw [Finset.sum_mul]
  rw [Finset.sum_comm]
  have hswap_n : ∀ n ∈ Finset.Ioc 1 X,
      ∑ u ∈ box, ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
        (∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
                ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0) * Δ n u) =
      ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A, ∑ u ∈ box,
        ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
                ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0) * Δ n u := by
    intro n _
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl (fun j _ => Finset.sum_comm)
  rw [Finset.sum_congr rfl hswap_n, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun j _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun i _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun u _ => ?_)
  have hinner : ∀ d₀ ∈ D₀, ∀ d ∈ (stp d₀).filter
      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
      ∑ n ∈ Finset.Ioc 1 X,
        (-1 : ℝ) ^ d.primeFactors.card *
          (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
              ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0) * Δ n u =
      (-1 : ℝ) ^ d.primeFactors.card *
        ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ ((d₀ * d) * b) u := by
    intro d₀ _ d hd
    have hcond := (Finset.mem_filter.mp hd).2
    have hd0d_gt1 : 1 < d₀ * d := lt_of_le_of_lt (hM_ge1 i) hcond.2.2.1
    have hd0d_pos : 0 < d₀ * d := by omega
    have hd0d_le : d₀ * d ≤ M (i + 1) := hcond.2.2.2
    rw [Finset.mul_sum]
    simp_rw [mul_assoc]
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    congr 1
    have hlhs : ∑ n ∈ Finset.Ioc 1 X,
          (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
              ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0) * Δ n u =
        ∑ n ∈ (Finset.Ioc 1 X).filter
          (fun n => d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1)),
          β j (n / (d₀ * d)) * Δ n u := by
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      dsimp only [β]
      by_cases h1 : d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1)
      · by_cases h2 : ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p
        · rw [if_pos ⟨h1.1, h1.2.1, h1.2.2, h2⟩, if_pos h1, if_pos h2]
        · rw [if_neg (fun h => h2 h.2.2.2), if_pos h1, if_neg h2]
      · have hnot : ¬ (d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
            ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p) := fun h => h1 ⟨h.1, h.2.1, h.2.2.1⟩
        rw [if_neg hnot, if_neg h1, zero_mul]
    rw [hlhs]
    refine (Finset.sum_bij (fun b _ => (d₀ * d) * b) ?_ ?_ ?_ ?_).symm
    · intro b hb
      have hbI := Finset.mem_Ioc.mp hb
      have hb1 : 1 ≤ b := lt_of_le_of_lt (Nat.zero_le _) hbI.1
      have hmul_gt1 : 1 < (d₀ * d) * b := lt_of_lt_of_le hd0d_gt1 (Nat.le_mul_of_pos_right _ hb1)
      have hmul_leX : (d₀ * d) * b ≤ X :=
        calc (d₀ * d) * b ≤ M (i + 1) * (X / M (i + 1)) := Nat.mul_le_mul hd0d_le hbI.2
          _ ≤ X := Nat.mul_div_le X (M (i + 1))
      refine Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hmul_gt1, hmul_leX⟩,
        dvd_mul_right _ _, ?_, ?_⟩
      · rw [Nat.mul_div_cancel_left b hd0d_pos]; exact hbI.1
      · rw [Nat.mul_div_cancel_left b hd0d_pos]; exact hbI.2
    · intro b₁ _ b₂ _ heq; exact Nat.eq_of_mul_eq_mul_left hd0d_pos heq
    · intro n hn
      obtain ⟨_, hdvd, hgt, hle⟩ := Finset.mem_filter.mp hn
      exact ⟨n / (d₀ * d), Finset.mem_Ioc.mpr ⟨hgt, hle⟩, Nat.mul_div_cancel' hdvd⟩
    · intro b _; rw [Nat.mul_div_cancel_left b hd0d_pos]; simp only [mul_assoc]
  rw [Finset.sum_comm]
  have hstep1 : ∑ d₀ ∈ D₀, ∑ n ∈ Finset.Ioc 1 X,
        ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
                ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0) * Δ n u =
      ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
          (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
          (-1 : ℝ) ^ d.primeFactors.card *
            ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ ((d₀ * d) * b) u := by
    refine Finset.sum_congr rfl (fun d₀ hd₀ => ?_)
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl (fun d hd => hinner d₀ hd₀ d hd)
  rw [hstep1]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun d₀ _ => ?_)
  have hgroup : ∀ d ∈ (stp d₀).filter
      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
      (-1 : ℝ) ^ d.primeFactors.card *
        ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ ((d₀ * d) * b) u =
      ∑ a ∈ Finset.Ioc (M i) (M (i + 1)),
        (if d₀ * d = a then (-1 : ℝ) ^ d.primeFactors.card *
          ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ (a * b) u else 0) := by
    intro d hd
    have hcond := (Finset.mem_filter.mp hd).2
    have hmem : d₀ * d ∈ Finset.Ioc (M i) (M (i + 1)) := Finset.mem_Ioc.mpr ⟨hcond.2.2.1, hcond.2.2.2⟩
    rw [Finset.sum_ite_eq (Finset.Ioc (M i) (M (i + 1))) (d₀ * d), if_pos hmem]
  rw [Finset.sum_congr rfl hgroup, Finset.sum_comm]
  refine Finset.sum_congr rfl (fun a ha => ?_)
  rw [Finset.sum_filter, Finset.sum_filter]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  have haI := Finset.mem_Ioc.mp ha
  by_cases heq : d₀ * d = a
  · subst heq
    by_cases hL : L j < d.minFac ∧ d.minFac ≤ L (j + 1)
    · rw [if_pos ⟨hL.1, hL.2, haI.1, haI.2⟩, if_pos rfl, if_pos ⟨hL.1, hL.2, rfl⟩]
    · rw [if_neg (fun h => hL ⟨h.1, h.2.1⟩), if_neg (fun h => hL ⟨h.1, h.2.1⟩)]
  · rw [if_neg heq, ite_self, if_neg (fun h => heq h.2.2)]

private lemma stopped_decoupling_bound
    (Ir Is It Im : Finset ℕ)
    (htot : ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256)
    (hrp : ∀ r ∈ Ir, 1 ≤ r) (hsp : ∀ s ∈ Is, 1 ≤ s)
    (htp : ∀ t ∈ It, 1 ≤ t) (hmp : ∀ m ∈ Im, 1 ≤ m)
    (x ε : ℝ) (B A' : ℕ) (X z w z₀ : ℕ) (D₀ : Finset ℕ)
    (hε : 0 < ε) (hx_pos : 0 < x) (hlog2 : 27 ≤ Real.log x)
    (hX1 : 1 ≤ X) (hX2x : (X : ℝ) ≤ 2 * x) (hz01 : 1 ≤ z₀) (hz0z : z₀ ≤ z) (hw2 : 2 ≤ w)
    (hzw_le_X : w * z ≤ X) (hzU : (z : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ))
    (hw_lb : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (w : ℝ))
    (hz0_big : Real.log x ^ 82 ≤ (z₀ : ℝ))
    (hw_big : Real.log x ^ 82 ≤ (w : ℝ))
    (hBlo_lb : ∀ m ∈ Finset.Icc w (w * z),
      x ^ (3 / 7 - 1 / 500 : ℝ) ≤ ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ))
    (hBhi_le : ∀ m ∈ Finset.Icc w (w * z),
      X / m ≤ (⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m) * 2 ^ (⌊Real.log x⌋₊ + 1))
    (hK_prod : ((((⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) *
      (((⌊2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) *
      (((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ))) * (x / Real.log x ^ 170) ≤ (ε / 2) * x / Real.log x)
    (hK_J_le : (((⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) ≤ 3 * Real.log x ^ 83)
    (hX_inv : 1 ≤ (X : ℝ) / Real.log x ^ 82)
    (herr_small :
      3072 * Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) +
      12 * Real.sqrt (Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
          Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) ≤ (ε / 2) * x / Real.log x)
    (hx10_ge4 : 4 ≤ x ^ ((1 : ℝ) / 10))
    (hsmall_err : 3 * x ^ ((1 : ℝ) / 10) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) / Real.log x ^ (A' + 1))
    (hD₀_pos : ∀ d₀ ∈ D₀, 1 ≤ d₀)
    (hD₀_card : ∀ n ∈ Finset.Icc 1 X, (D₀.filter (fun d₀ => d₀ ∣ n)).card ≤ 6)
    (hH1 : ∀ (M₁ M₂ U' d' r' : ℕ),
      x ^ ((1 : ℝ) / 10) ≤ (M₁ : ℝ) → M₁ ≤ M₂ → M₂ ≤ 4 * M₁ → (M₂ : ℝ) ≤ 4 * x →
      (U' : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ) →
      1 ≤ d' → (d' : ℝ) ≤ Real.log x ^ B → Nat.Coprime r' d' →
      |(∑ b ∈ (Finset.Ioc M₁ M₂).filter (fun b => b ≡ r' [MOD d'] ∧ ∀ p ∈ b.primeFactors, U' < p),
          (1 : ℝ)) -
        ((1 : ℝ) / (Nat.totient d' : ℝ)) *
          (∑ b ∈ (Finset.Ioc M₁ M₂).filter (fun b => Nat.Coprime b d' ∧ ∀ p ∈ b.primeFactors, U' < p),
            (1 : ℝ))| ≤
        (M₂ : ℝ) / Real.log x ^ (A' + 1))
    (hH2 : ∀ (M M' N N' : ℕ) (α β : ℕ → ℝ),
      x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M : ℝ) → M ≤ M' → M' ≤ 2 * M →
      x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (N : ℝ) → N ≤ N' → N' ≤ 2 * N →
      ((M' * N' : ℕ) : ℝ) ≤ 2 * x →
      (∀ a ∈ Finset.Ioc M M', |α a| ≤ 6) →
      (∀ b ∈ Finset.Ioc N N', |β b| ≤ 1) →
      (∀ (d r k : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log x ^ B → Nat.Coprime r d →
        1 ≤ k → (k : ℝ) ≤ 2 * x →
        |(∑ b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β b) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b (d * k)), β b)| ≤
          (k.divisors.card : ℝ) * (N' : ℝ) / Real.log x ^ A') →
      |∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)), ∑ a ∈ Finset.Ioc M M', α a *
        ∑ b ∈ Finset.Ioc N N', β b *
          ((if a * b ≡ 1 [MOD (u.1 * u.2.1 * u.2.2.1 * u.2.2.2)] then (1 : ℝ) else 0) -
           (if Nat.Coprime (a * b) (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) then
             (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) else 0))| ≤
        x / Real.log x ^ 170) :
    let box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
    let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
    let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
      (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
      (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
    let stp (d₀ : ℕ) := (Finset.Icc 1 (w * z)).filter (fun d =>
      1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
        ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
    |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X,
      (∑ d₀ ∈ D₀, ∑ d ∈ stp d₀, (-1 : ℝ) ^ d.primeFactors.card *
        (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0)) *
        Δ n u| ≤
      ε * x / Real.log x := by
  dsimp only
  set box := Ir ×ˢ (Is ×ˢ (It ×ˢ Im))
  let q (u : ℕ × ℕ × ℕ × ℕ) := u.1 * u.2.1 * u.2.2.1 * u.2.2.2
  let Δ (n : ℕ) (u : ℕ × ℕ × ℕ × ℕ) :=
    (if n ≡ 1 [MOD q u] then (1 : ℝ) else 0) -
    (if Nat.Coprime n (q u) then (1 : ℝ) / (Nat.totient (q u) : ℝ) else 0)
  let stp (d₀ : ℕ) := (Finset.Icc 1 (w * z)).filter (fun d =>
    1 < d ∧ Squarefree d ∧ w < d₀ * d ∧ d₀ * (d / d.minFac) ≤ w ∧
      ∀ p ∈ d.primeFactors, z₀ < p ∧ p ≤ z)
  set η : ℝ := 1 / Real.log x ^ 82
  have hlog_pos : 0 < Real.log x := by linarith
  have hη_pos : 0 < η := by positivity
  have hη_le : η ≤ 1 / 3 := by
    dsimp [η]
    have hpow : (3 : ℝ) ≤ Real.log x ^ 82 := by
      have : (27 : ℝ) ≤ Real.log x ^ 1 := by simpa using hlog2
      have h1 : (1 : ℝ) ≤ Real.log x := by linarith
      calc (3 : ℝ) ≤ 27 := by norm_num
        _ ≤ Real.log x := hlog2
        _ = Real.log x ^ 1 := (pow_one _).symm
        _ ≤ Real.log x ^ 82 := pow_le_pow_right₀ h1 (by omega)
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hη_le1 : η ≤ 1 := by linarith
  have hz0_eta : 1 ≤ η * (z₀ : ℝ) := by
    dsimp [η]; rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hz0_big
  have hw_eta : 1 ≤ η * (w : ℝ) := by
    dsimp [η]; rw [one_div, inv_mul_eq_div, one_le_div (by positivity)]; exact hw_big
  set X₀ : ℕ := ⌊(X : ℝ) / Real.log x ^ 80⌋₊
  set K_J : ℕ := ⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ + 1
  set K_A : ℕ := ⌊2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82⌋₊ + 1
  set K_B : ℕ := ⌊Real.log x⌋₊ + 1
  let L : ℕ → ℕ := geomPt z₀ z η
  let M : ℕ → ℕ := geomPt w (w * z) η
  have hz1 : 1 ≤ z := le_trans hz01 hz0z
  have hw_le_wz : w ≤ w * z := Nat.le_mul_of_pos_right w hz1
  have hL_top : L K_J = z := by
    apply geomPt_top hz01 hz1 hη_pos hη_le1 K_J
    have : 2 * Real.log (z : ℝ) / η = 2 * Real.log (z : ℝ) * Real.log x ^ 82 := by
      dsimp [η]; field_simp
    rw [this]; dsimp only [K_J]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
  have hM_top : M K_A = w * z := by
    apply geomPt_top (by omega) (Nat.mul_pos (by omega) hz1) hη_pos hη_le1 K_A
    have : 2 * Real.log ((w * z : ℕ) : ℝ) / η = 2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82 := by
      dsimp [η]; field_simp
    rw [this]; dsimp only [K_A]; push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
  have hJ_part : Finset.Ioc z₀ z = (Finset.range K_J).biUnion (fun j => Finset.Ioc (L j) (L (j + 1))) := by
    have h := biUnion_range_Ioc L (geomPt_mono hη_pos.le) K_J
    have hL0 : L 0 = z₀ := geomPt_zero hz0z
    rw [hL0, hL_top] at h; exact h
  have hA_part : Finset.Ioc w (w * z) = (Finset.range K_A).biUnion (fun i => Finset.Ioc (M i) (M (i + 1))) := by
    have h := biUnion_range_Ioc M (geomPt_mono hη_pos.le) K_A
    have hM0 : M 0 = w := geomPt_zero hw_le_wz
    rw [hM0, hM_top] at h; exact h
  have hJ_disj := pairwiseDisjoint_range_Ioc L (geomPt_mono hη_pos.le) K_J
  have hA_disj := pairwiseDisjoint_range_Ioc M (geomPt_mono hη_pos.le) K_A
  let α : ℕ → ℕ → ℕ → ℝ := fun j i a =>
    ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
      (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a),
      (-1 : ℝ) ^ d.primeFactors.card
  let β : ℕ → ℕ → ℝ := fun j b => if ∀ p ∈ b.primeFactors, L (j + 1) < p then (1 : ℝ) else 0
  let W_exact : ℕ → ℝ := fun n =>
    ∑ d₀ ∈ D₀, ∑ d ∈ stp d₀, (-1 : ℝ) ^ d.primeFactors.card *
      (if d₀ * d ∣ n ∧ ∀ p ∈ (n / (d₀ * d)).primeFactors, d.minFac ≤ p then (1 : ℝ) else 0)
  let W_dec : ℕ → ℝ := fun n =>
    ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
      ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
        (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ M i < d₀ * d ∧ d₀ * d ≤ M (i + 1)),
        (-1 : ℝ) ^ d.primeFactors.card *
          (if d₀ * d ∣ n ∧ X₀ / M i < n / (d₀ * d) ∧ n / (d₀ * d) ≤ X / M (i + 1) ∧
              ∀ p ∈ (n / (d₀ * d)).primeFactors, L (j + 1) < p then (1 : ℝ) else 0)
  -- Helper: every d in stp d₀ has d.minFac in (z₀, z] and d₀ * d in (w, w * z]
  have hstp_bounds : ∀ d₀ ∈ D₀, ∀ d ∈ stp d₀,
      d.minFac ∈ Finset.Ioc z₀ z ∧ d₀ * d ∈ Finset.Ioc w (w * z) := by
    intro d₀ _ d hd
    have h := (Finset.mem_filter.mp hd).2
    obtain ⟨hd1, _, hgtw, hlew, hpf⟩ := h
    have hmf_mem : d.minFac ∈ d.primeFactors :=
      Nat.mem_primeFactors.mpr ⟨Nat.minFac_prime (by omega), Nat.minFac_dvd d, by omega⟩
    have hmf_b := hpf d.minFac hmf_mem
    have hd_eq : d = (d / d.minFac) * d.minFac := (Nat.div_mul_cancel (Nat.minFac_dvd d)).symm
    have hd0d_le : d₀ * d ≤ w * z := by
      calc d₀ * d = (d₀ * (d / d.minFac)) * d.minFac := by rw [mul_assoc, ← hd_eq]
        _ ≤ w * z := Nat.mul_le_mul hlew hmf_b.2
    exact ⟨Finset.mem_Ioc.mpr hmf_b, Finset.mem_Ioc.mpr ⟨hgtw, hd0d_le⟩⟩
  have hM_ge1 : ∀ i, 1 ≤ M i := fun i =>
    le_trans (by omega : 1 ≤ w)
      (le_trans (le_of_eq (geomPt_zero hw_le_wz).symm)
        ((monotone_nat_of_le_succ (geomPt_mono hη_pos.le)) (Nat.zero_le i)))
  -- Error bound via stopped_diff_bound_aux
  have hdiff_bound : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, (W_exact n - W_dec n) * Δ n u| ≤
      (ε / 2) * x / Real.log x :=
    stopped_diff_bound_aux Ir Is It Im htot hrp hsp htp hmp x ε η X z w z₀ X₀ K_J K_A D₀ stp L M
      hlog2 rfl hη_pos hη_le hX1 (Nat.floor_le (by positivity)) hX_inv hK_J_le herr_small hD₀_card
      hJ_part hA_part hJ_disj hA_disj hstp_bounds hM_ge1
      (fun i hlt => geomPt_step_le hw_le_wz hη_pos hη_le1 hw_eta i hlt)
      (fun j => sum_inv_Ioc_geomPt_le hz01 hz0z hη_pos hη_le1 hz0_eta j)
  -- Rewrite W_dec sum as rectangular bilinear sum over (j, i)
  have hW_dec_eq : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_dec n * Δ n u =
      ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
        ∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
          ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ (a * b) u :=
    stopped_W_dec_eq_rect_aux box Δ X X₀ K_J K_A D₀ stp L M hM_ge1
  -- Bound each (j, i) rectangular sum using dyadic b-splitting + H2 + sw_coprime_of_H1
  have hrect_bound : ∀ j ∈ Finset.range K_J, ∀ i ∈ Finset.range K_A,
      |∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
        ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ (a * b) u| ≤
      (K_B : ℝ) * (x / Real.log x ^ 170) := by
    intro j _ i _
    by_cases hMlt : M i < M (i + 1)
    · by_cases hBlo_le : X₀ / M i ≤ X / M (i + 1)
      · set Blo := X₀ / M i
        set Bhi := X / M (i + 1)
        let Npt : ℕ → ℕ := dyadPt Blo Bhi
        have hMi_in : M i ∈ Finset.Icc w (w * z) := Finset.mem_Icc.mpr
          ⟨le_trans (le_of_eq (geomPt_zero hw_le_wz).symm)
            ((monotone_nat_of_le_succ (geomPt_mono hη_pos.le)) (Nat.zero_le i)),
           min_le_left _ _⟩
        have hBhi_top : Npt K_B = Bhi := by
          apply dyadPt_top
          exact le_trans (Nat.div_le_div_left hMlt.le (by
            have := (Finset.mem_Icc.mp hMi_in).1; omega)) (hBhi_le (M i) hMi_in)
        have hB_part : Finset.Ioc Blo Bhi =
            (Finset.range K_B).biUnion (fun l => Finset.Ioc (Npt l) (Npt (l + 1))) := by
          have h := biUnion_range_Ioc Npt (dyadPt_mono Blo Bhi) K_B
          have hN0 : Npt 0 = Blo := dyadPt_zero hBlo_le
          rw [hN0, hBhi_top] at h; exact h
        have hB_disj := pairwiseDisjoint_range_Ioc Npt (dyadPt_mono Blo Bhi) K_B
        have hsplit_B : ∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
              ∑ b ∈ Finset.Ioc Blo Bhi, β j b * Δ (a * b) u =
            ∑ l ∈ Finset.range K_B, ∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
              ∑ b ∈ Finset.Ioc (Npt l) (Npt (l + 1)), β j b * Δ (a * b) u := by
          conv_lhs =>
            arg 2; ext u; arg 2; ext a; rw [hB_part, Finset.sum_biUnion hB_disj, Finset.mul_sum]
          simp_rw [Finset.sum_comm (s := Finset.Ioc (M i) (M (i + 1)))]
          rw [Finset.sum_comm]
        rw [hsplit_B]
        have hl_bound : ∀ l ∈ Finset.range K_B,
            |∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
              ∑ b ∈ Finset.Ioc (Npt l) (Npt (l + 1)), β j b * Δ (a * b) u| ≤
            x / Real.log x ^ 170 := by
          intro l _
          have hMstep := geomPt_step_le hw_le_wz hη_pos hη_le1 hw_eta i hMlt
          have hM2 : M (i + 1) ≤ 2 * M i := by
            have : (M (i + 1) : ℝ) ≤ 2 * (M i : ℝ) := by
              calc (M (i + 1) : ℝ) ≤ (1 + 3 * η) * (M i : ℝ) := hMstep
                _ ≤ 2 * (M i : ℝ) := by nlinarith only [hη_le, Nat.cast_nonneg (α := ℝ) (M i)]
            exact_mod_cast this
          have hM_lb : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (M i : ℝ) :=
            le_trans hw_lb (by exact_mod_cast (Finset.mem_Icc.mp hMi_in).1)
          have hN_lb : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (Npt l : ℝ) := by
            have h1 : Blo ≤ Npt l := le_trans (le_of_eq (dyadPt_zero hBlo_le).symm)
              ((monotone_nat_of_le_succ (dyadPt_mono Blo Bhi)) (Nat.zero_le l))
            exact le_trans (hBlo_lb (M i) hMi_in) (by exact_mod_cast h1)
          have hMN_le : ((M (i + 1) * Npt (l + 1) : ℕ) : ℝ) ≤ 2 * x := by
            have h1 : M (i + 1) * Npt (l + 1) ≤ X :=
              calc M (i + 1) * Npt (l + 1) ≤ M (i + 1) * Bhi :=
                    Nat.mul_le_mul_left _ (min_le_left _ _)
                _ ≤ X := Nat.mul_div_le X (M (i + 1))
            exact le_trans (by exact_mod_cast h1) hX2x
          have hα_bd : ∀ a ∈ Finset.Ioc (M i) (M (i + 1)), |α j i a| ≤ 6 := by
            intro a ha
            have ha_le : a ≤ X := le_trans (le_trans (Finset.mem_Ioc.mp ha).2 (min_le_left _ _)) hzw_le_X
            have ha_ge1 : 1 ≤ a := by
              have := (Finset.mem_Icc.mp hMi_in).1; have := (Finset.mem_Ioc.mp ha).1; omega
            dsimp only [α]
            calc |∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
                    (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a),
                    (-1 : ℝ) ^ d.primeFactors.card|
                ≤ ∑ d₀ ∈ D₀, ∑ d ∈ (stp d₀).filter
                    (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a), (1 : ℝ) := by
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d₀ _ => ?_))
                  refine le_trans (Finset.abs_sum_le_sum_abs _ _) (Finset.sum_le_sum (fun d _ => ?_))
                  rw [abs_pow, abs_neg, abs_one, one_pow]
              _ ≤ ∑ d₀ ∈ D₀.filter (fun d₀ => d₀ ∣ a), (1 : ℝ) := by
                  rw [Finset.sum_filter]
                  refine Finset.sum_le_sum (fun d₀ hd₀ => ?_)
                  by_cases hd0a : d₀ ∣ a
                  · rw [if_pos hd0a, Finset.sum_const, nsmul_eq_mul, mul_one]
                    have hsub1 : (stp d₀).filter
                        (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a) ⊆ {a / d₀} := by
                      intro d hd
                      have heq := (Finset.mem_filter.mp hd).2.2.2
                      exact Finset.mem_singleton.mpr (by rw [← heq, Nat.mul_div_cancel_left d (hD₀_pos d₀ hd₀)])
                    exact_mod_cast le_trans (Finset.card_le_card hsub1) (by simp)
                  · rw [if_neg hd0a]
                    have hempty : (stp d₀).filter
                        (fun d => L j < d.minFac ∧ d.minFac ≤ L (j + 1) ∧ d₀ * d = a) = ∅ := by
                      ext d; simp only [Finset.mem_filter, Finset.notMem_empty, iff_false, not_and]
                      intro _ _ _ heq; exact hd0a ⟨d, heq.symm⟩
                    rw [hempty, Finset.sum_empty]
              _ = ((D₀.filter (fun d₀ => d₀ ∣ a)).card : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul, mul_one]
              _ ≤ 6 := by exact_mod_cast hD₀_card a (Finset.mem_Icc.mpr ⟨ha_ge1, ha_le⟩)
          have hβ_bd : ∀ b ∈ Finset.Ioc (Npt l) (Npt (l + 1)), |β j b| ≤ 1 := by
            intro b _; dsimp only [β]; split_ifs <;> norm_num
          have hSW : ∀ (d r k : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log x ^ B → Nat.Coprime r d →
              1 ≤ k → (k : ℝ) ≤ 2 * x →
              |(∑ b ∈ (Finset.Ioc (Npt l) (Npt (l + 1))).filter
                  (fun b => b ≡ r [MOD d] ∧ Nat.Coprime b k), β j b) -
                ((1 : ℝ) / (Nat.totient d : ℝ)) *
                  (∑ b ∈ (Finset.Ioc (Npt l) (Npt (l + 1))).filter
                    (fun b => Nat.Coprime b (d * k)), β j b)| ≤
                (k.divisors.card : ℝ) * (Npt (l + 1) : ℝ) / Real.log x ^ A' := by
            intro d r k hd1 hdB hrd hk1 _
            have hN'4x : (Npt (l + 1) : ℝ) ≤ 4 * x := by
              have h1 : Npt (l + 1) ≤ X := le_trans (min_le_left _ _) (Nat.div_le_self X _)
              linarith [show (Npt (l + 1) : ℝ) ≤ (X : ℝ) from by exact_mod_cast h1]
            have hU_le : (L (j + 1) : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ) :=
              le_trans (by exact_mod_cast min_le_left z _) hzU
            exact sw_coprime_of_H1 (by linarith) hx10_ge4 hsmall_err hH1
              hN_lb (dyadPt_mono Blo Bhi l) (dyadPt_step_le Blo Bhi l) hN'4x hU_le hd1 hdB hrd hk1
          exact hH2 (M i) (M (i + 1)) (Npt l) (Npt (l + 1)) (α j i) (β j)
            hM_lb hMlt.le hM2 hN_lb (dyadPt_mono Blo Bhi l) (dyadPt_step_le Blo Bhi l)
            hMN_le hα_bd hβ_bd hSW
        calc |∑ l ∈ Finset.range K_B, ∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
                ∑ b ∈ Finset.Ioc (Npt l) (Npt (l + 1)), β j b * Δ (a * b) u|
            ≤ ∑ l ∈ Finset.range K_B, |∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
                ∑ b ∈ Finset.Ioc (Npt l) (Npt (l + 1)), β j b * Δ (a * b) u| :=
              Finset.abs_sum_le_sum_abs _ _
          _ ≤ ∑ _l ∈ Finset.range K_B, x / Real.log x ^ 170 := Finset.sum_le_sum hl_bound
          _ = (K_B : ℝ) * (x / Real.log x ^ 170) := by
              rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      · have hempty : Finset.Ioc (X₀ / M i) (X / M (i + 1)) = ∅ := Finset.Ioc_eq_empty (by omega)
        simp only [hempty, Finset.sum_empty, mul_zero, Finset.sum_const_zero, abs_zero]
        positivity
    · have hempty : Finset.Ioc (M i) (M (i + 1)) = ∅ := Finset.Ioc_eq_empty hMlt
      simp only [hempty, Finset.sum_empty, Finset.sum_const_zero, abs_zero]
      positivity
  -- Sum rectangular bounds over (j, i)
  have hdec_bound : |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_dec n * Δ n u| ≤ (ε / 2) * x / Real.log x := by
    rw [hW_dec_eq]
    calc |∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
            ∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
              ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ (a * b) u|
        ≤ ∑ j ∈ Finset.range K_J, ∑ i ∈ Finset.range K_A,
            |∑ u ∈ box, ∑ a ∈ Finset.Ioc (M i) (M (i + 1)), α j i a *
              ∑ b ∈ Finset.Ioc (X₀ / M i) (X / M (i + 1)), β j b * Δ (a * b) u| :=
          le_trans (Finset.abs_sum_le_sum_abs _ _)
            (Finset.sum_le_sum (fun _ _ => Finset.abs_sum_le_sum_abs _ _))
      _ ≤ ∑ _j ∈ Finset.range K_J, ∑ _i ∈ Finset.range K_A, (K_B : ℝ) * (x / Real.log x ^ 170) :=
          Finset.sum_le_sum (fun j hj => Finset.sum_le_sum (fun i hi => hrect_bound j hj i hi))
      _ = ((K_J : ℝ) * (K_A : ℝ) * (K_B : ℝ)) * (x / Real.log x ^ 170) := by
          simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (ε / 2) * x / Real.log x := hK_prod
  -- Final triangle inequality
  have hcomb : ∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_exact n * Δ n u =
      (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, (W_exact n - W_dec n) * Δ n u) +
      (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_dec n * Δ n u) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun u _ => ?_)
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun n _ => by ring)
  rw [hcomb]
  calc |(∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, (W_exact n - W_dec n) * Δ n u) +
        (∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_dec n * Δ n u)|
      ≤ |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, (W_exact n - W_dec n) * Δ n u| +
        |∑ u ∈ box, ∑ n ∈ Finset.Ioc 1 X, W_dec n * Δ n u| := abs_add_le _ _
    _ ≤ (ε / 2) * x / Real.log x + (ε / 2) * x / Real.log x := add_le_add hdiff_bound hdec_bound
    _ = ε * x / Real.log x := by ring

/- Section 6: Elementary asymptotic helpers for `∀ᶠ x in atTop` -/

private lemma log_le_rpow_div {t α : ℝ} (ht : 0 < t) (hα : 0 < α) :
    Real.log t ≤ t ^ α / α := by
  have h1 : Real.log (t ^ α) ≤ t ^ α - 1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos ht α)
  rw [Real.log_rpow ht] at h1
  rw [le_div_iff₀ hα]
  linarith

private lemma ev_log_pow_le_rpow (C : ℝ) (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∀ᶠ x : ℝ in atTop, C * Real.log x ^ k ≤ x ^ α := by
  have hC : ∃ M : ℝ, 0 < M ∧ C ≤ M := ⟨max C 1, by positivity, le_max_left _ _⟩
  obtain ⟨M, hMpos, hCM⟩ := hC
  by_cases hk : k = 0
  · subst hk
    filter_upwards [(tendsto_rpow_atTop hα).eventually_ge_atTop M] with x hx
    simp only [pow_zero, mul_one]; linarith
  · have hβ : 0 < α / (2 * (k : ℝ)) := by positivity
    set β := α / (2 * (k : ℝ))
    have hK : 0 < M * (1 / β) ^ k := by positivity
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      (tendsto_rpow_atTop (show 0 < α / 2 by positivity)).eventually_ge_atTop (M * (1 / β) ^ k)] with x hx1 hxpow
    have hx0 : 0 < x := by linarith
    have hlog_nn : 0 ≤ Real.log x := Real.log_nonneg hx1.le
    have hlog_le : Real.log x ≤ x ^ β / β := log_le_rpow_div hx0 hβ
    have hpow_le : Real.log x ^ k ≤ (1 / β) ^ k * x ^ (α / 2) := by
      calc Real.log x ^ k ≤ (x ^ β / β) ^ k := pow_le_pow_left₀ hlog_nn hlog_le k
        _ = (1 / β) ^ k * (x ^ β) ^ k := by rw [div_eq_mul_inv, mul_pow, one_div]; ring
        _ = (1 / β) ^ k * x ^ ((k : ℝ) * β) := by rw [← Real.rpow_natCast (x ^ β) k, ← Real.rpow_mul hx0.le, mul_comm β]
        _ = (1 / β) ^ k * x ^ (α / 2) := by
            congr 2; dsimp [β]; field_simp
    calc C * Real.log x ^ k ≤ M * Real.log x ^ k := mul_le_mul_of_nonneg_right hCM (pow_nonneg hlog_nn k)
      _ ≤ M * ((1 / β) ^ k * x ^ (α / 2)) := mul_le_mul_of_nonneg_left hpow_le hMpos.le
      _ = (M * (1 / β) ^ k) * x ^ (α / 2) := by ring
      _ ≤ x ^ (α / 2) * x ^ (α / 2) := mul_le_mul_of_nonneg_right hxpow (by positivity)
      _ = x ^ α := by rw [← Real.rpow_add hx0]; ring_nf

private lemma ev_z0_big_aux : ∀ᶠ x : ℝ in atTop,
    Real.log x ^ 82 + 1 ≤ x ^ ((1 : ℝ) / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ))) := by
  have ev_t : ∀ᶠ x : ℝ in atTop, (1000000 : ℝ) ^ 2 ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop ((1000000 : ℝ) ^ 2)
  filter_upwards [ev_t, eventually_gt_atTop (1 : ℝ)] with x hlog hx1
  have hx0 : 0 < x := by linarith
  set t := Real.log x
  have ht_pos : 0 < t := by nlinarith
  have ht_gt1 : 1 < t := by nlinarith
  have hlogt_pos : 0 < Real.log t := Real.log_pos ht_gt1
  have hlogt_ge1 : 1 ≤ Real.log t := by
    have : Real.exp 1 ≤ t := le_trans (le_trans (le_of_lt Real.exp_one_lt_d9) (by norm_num)) hlog
    have := Real.log_le_log (Real.exp_pos 1) this
    rwa [Real.log_exp] at this
  have hlogt_le : Real.log t ≤ 4 * t ^ ((1 : ℝ) / 4) := by
    have := log_le_rpow_div ht_pos (by norm_num : (0 : ℝ) < 1 / 4)
    linarith
  set R := ⌊10 * Real.log t⌋₊ + 1
  have hR_le : (R : ℝ) ≤ 11 * Real.log t := by
    have h1 : ((⌊10 * Real.log t⌋₊ : ℕ) : ℝ) ≤ 10 * Real.log t := Nat.floor_le (by positivity)
    have h2 : (R : ℝ) = ((⌊10 * Real.log t⌋₊ : ℕ) : ℝ) + 1 := by push_cast [R]; rfl
    linarith
  have hlog_lhs : Real.log (t ^ 82 + 1) ≤ 83 * Real.log t := by
    have hle : t ^ 82 + 1 ≤ t ^ 83 := by
      have : 1 ≤ t ^ 82 := one_le_pow₀ (by linarith)
      rw [pow_succ]; nlinarith
    calc Real.log (t ^ 82 + 1) ≤ Real.log (t ^ 83) := Real.log_le_log (by positivity) hle
      _ = 83 * Real.log t := by rw [Real.log_pow]; push_cast; ring
  have hprod_le : 83 * Real.log t * (50 * (R : ℝ)) ≤ t := by
    have h1 : 83 * Real.log t * (50 * (R : ℝ)) ≤ 45650 * Real.log t ^ 2 := by
      nlinarith [hR_le, hlogt_pos]
    have h2 : Real.log t ^ 2 ≤ 16 * t ^ ((1 : ℝ) / 2) := by
      calc Real.log t ^ 2 ≤ (4 * t ^ ((1 : ℝ) / 4)) ^ 2 :=
            pow_le_pow_left₀ hlogt_pos.le hlogt_le 2
        _ = 16 * (t ^ ((1 : ℝ) / 4)) ^ 2 := by ring
        _ = 16 * t ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast (t ^ ((1 : ℝ) / 4)) 2, ← Real.rpow_mul ht_pos.le]; norm_num
    have h3 : t ^ ((1 : ℝ) / 2) * (1000000 : ℝ) ≤ t := by
      have hsq : (1000000 : ℝ) ≤ t ^ ((1 : ℝ) / 2) := by
        calc (1000000 : ℝ) = ((1000000 : ℝ) ^ 2) ^ ((1 : ℝ) / 2) := by
              rw [← Real.rpow_natCast (1000000 : ℝ) 2, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ t ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by positivity) hlog (by norm_num)
      have hmul : t ^ ((1 : ℝ) / 2) * t ^ ((1 : ℝ) / 2) = t := by
        rw [← Real.rpow_add ht_pos]; norm_num
      nlinarith [Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 2)]
    linarith [show 45650 * (16 * t ^ ((1 : ℝ) / 2)) ≤ t ^ ((1 : ℝ) / 2) * 1000000 by
      nlinarith [Real.rpow_pos_of_pos ht_pos ((1 : ℝ) / 2)]]
  have hdiv_le : Real.log (t ^ 82 + 1) ≤ t * ((1 : ℝ) / (50 * (R : ℝ))) := by
    rw [mul_one_div, le_div_iff₀ (by positivity)]
    exact le_trans (mul_le_mul_of_nonneg_right hlog_lhs (by positivity)) hprod_le
  calc t ^ 82 + 1 = Real.exp (Real.log (t ^ 82 + 1)) := (Real.exp_log (by positivity)).symm
    _ ≤ Real.exp (t * ((1 : ℝ) / (50 * (R : ℝ)))) := Real.exp_le_exp.mpr hdiv_le
    _ = x ^ ((1 : ℝ) / (50 * (R : ℝ))) := by rw [Real.rpow_def_of_pos hx0]

private lemma ev_z0z_aux : ∀ᶠ x : ℝ in atTop,
    x ^ ((1 : ℝ) / (50 * ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ))) ≤
    x ^ (1 / 7 + 1 / 1000 : ℝ) := by
  filter_upwards [eventually_ge_atTop (Real.exp 2)] with x hx
  have hx1 : 1 ≤ x := le_trans (by linarith [Real.add_one_le_exp (2 : ℝ)]) hx
  apply Real.rpow_le_rpow_of_exponent_le hx1
  have hR1 : (1 : ℝ) ≤ ((⌊10 * Real.log (Real.log x)⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos _
  rw [div_le_iff₀ (by positivity)]; nlinarith

private lemma ev_w_lb_aux : ∀ᶠ x : ℝ in atTop,
    x ^ (3 / 7 - 1 / 500 : ℝ) + 1 ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 1000 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 7 - 1 / 500 by norm_num)).eventually_ge_atTop 1] with x hx1 h1 h2
  have hx0 : 0 < x := by linarith
  have heq : x ^ (3 / 7 - 1 / 1000 : ℝ) = x ^ (3 / 7 - 1 / 500 : ℝ) * x ^ (1 / 1000 : ℝ) := by
    rw [← Real.rpow_add hx0]; ring_nf
  rw [heq]; nlinarith

private lemma ev_zw_X_aux {c : ℝ} (hc0 : 0 < c) : ∀ᶠ x : ℝ in atTop,
    x ^ ((4 : ℝ) / 7) + 1 ≤ c * x := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 7 by norm_num)).eventually_ge_atTop (2 / c),
    (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 7 by norm_num)).eventually_ge_atTop 1] with x hx1 h1 h2
  have hx0 : 0 < x := by linarith
  have heq : x = x ^ ((4 : ℝ) / 7) * x ^ ((3 : ℝ) / 7) := by
    rw [← Real.rpow_add hx0]; norm_num
  have h2c : 2 ≤ c * x ^ ((3 : ℝ) / 7) := by
    have := mul_le_mul_of_nonneg_left h1 hc0.le
    have hmul : c * (2 / c) = 2 := by field_simp
    linarith
  have hcx : 2 * x ^ ((4 : ℝ) / 7) ≤ c * x := by
    conv_rhs => rw [heq]
    have := mul_le_mul_of_nonneg_right h2c (by positivity : 0 ≤ x ^ ((4 : ℝ) / 7))
    linarith
  linarith

private lemma ev_z7_aux : ∀ᶠ x : ℝ in atTop,
    2 * x < (x ^ (1 / 7 + 1 / 1000 : ℝ) - 1) ^ 7 := by
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7 + 1 / 1000 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 7 / 1000 by norm_num)).eventually_ge_atTop 512] with x hx1 h1 h2
  have hx0 : 0 < x := by linarith
  have hhalf : x ^ (1 / 7 + 1 / 1000 : ℝ) / 2 ≤ x ^ (1 / 7 + 1 / 1000 : ℝ) - 1 := by linarith
  have hpow : (x ^ (1 / 7 + 1 / 1000 : ℝ) / 2) ^ 7 = x ^ (1 + 7 / 1000 : ℝ) / 128 := by
    rw [div_pow, ← Real.rpow_natCast (x ^ (1 / 7 + 1 / 1000 : ℝ)) 7, ← Real.rpow_mul hx0.le]
    norm_num
  have hsplit : x ^ (1 + 7 / 1000 : ℝ) = x * x ^ (7 / 1000 : ℝ) := by
    rw [Real.rpow_add hx0, Real.rpow_one]
  have hle : (x ^ (1 / 7 + 1 / 1000 : ℝ) / 2) ^ 7 ≤ (x ^ (1 / 7 + 1 / 1000 : ℝ) - 1) ^ 7 :=
    pow_le_pow_left₀ (by positivity) hhalf 7
  rw [hpow, hsplit] at hle
  nlinarith

private lemma ev_Blo_aux {c : ℝ} (hc0 : 0 < c) : ∀ᶠ x : ℝ in atTop,
    (x ^ (3 / 7 - 1 / 500 : ℝ) + 2) * x ^ ((4 : ℝ) / 7) * Real.log x ^ 80 + Real.log x ^ 80 + 1 ≤ c * x := by
  filter_upwards [ev_log_pow_le_rpow (4 / c) 80 (show (0 : ℝ) < 1 / 500 by norm_num),
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 7 - 1 / 500 by norm_num)).eventually_ge_atTop 2,
    (tendsto_rpow_atTop (show (0 : ℝ) < 4 / 7 by norm_num)).eventually_ge_atTop 2,
    eventually_ge_atTop (Real.exp 1)] with x hlp h1 h2 hx
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hlog1 : 1 ≤ Real.log x := by
    have := Real.log_le_log (Real.exp_pos 1) hx; rwa [Real.log_exp] at this
  have hlog80_ge1 : 1 ≤ Real.log x ^ 80 := one_le_pow₀ hlog1
  have hcx : 4 * Real.log x ^ 80 ≤ c * x ^ (1 / 500 : ℝ) := by
    have := mul_le_mul_of_nonneg_left hlp hc0.le
    have hmul : c * (4 / c * Real.log x ^ 80) = 4 * Real.log x ^ 80 := by field_simp
    linarith
  have hpow_eq : x ^ (3 / 7 - 1 / 500 : ℝ) * x ^ ((4 : ℝ) / 7) * x ^ (1 / 500 : ℝ) = x := by
    rw [← Real.rpow_add hx0, ← Real.rpow_add hx0]; ring_nf; exact Real.rpow_one x
  set A := x ^ (3 / 7 - 1 / 500 : ℝ)
  set B := x ^ ((4 : ℝ) / 7)
  set L := Real.log x ^ 80
  have hAB : 4 ≤ A * B := by nlinarith only [h1, h2]
  have hB_le : (A + 2) * B * L + L + 1 ≤ 4 * A * B * L := by
    have h1' : (A + 2) * B ≤ 2 * A * B := by nlinarith only [h1, h2]
    have h2' : (A + 2) * B * L ≤ 2 * A * B * L := by nlinarith only [h1', hlog80_ge1]
    have h3' : L + 1 ≤ 2 * A * B * L := by nlinarith only [hAB, hlog80_ge1]
    linarith only [h2', h3']
  have hC : 4 * A * B * L ≤ c * (A * B * x ^ (1 / 500 : ℝ)) := by
    have := mul_le_mul_of_nonneg_left hcx (show 0 ≤ A * B by nlinarith only [h1, h2])
    linarith only [this]
  rw [hpow_eq] at hC
  linarith only [hB_le, hC]

private lemma ev_Bhi_pow_aux : ∀ᶠ x : ℝ in atTop,
    2 * Real.log x ^ 80 ≤ (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) := by
  filter_upwards [ev_log_pow_le_rpow 2 80 (show (0 : ℝ) < Real.log 2 by exact Real.log_pos (by norm_num)),
    eventually_gt_atTop (1 : ℝ)] with x hlp hx1
  have hx0 : 0 < x := by linarith
  have h2pow : x ^ Real.log 2 ≤ (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) := by
    have hfl : Real.log x ≤ ((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) := by
      push_cast; exact le_of_lt (Nat.lt_floor_add_one _)
    calc x ^ Real.log 2 = Real.exp (Real.log x * Real.log 2) := by rw [Real.rpow_def_of_pos hx0]
      _ ≤ Real.exp (((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ) * Real.log 2) :=
          Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hfl (Real.log_pos (by norm_num)).le)
      _ = (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) := by
          rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
  linarith

private lemma ev_small_err_aux (A' : ℕ) : ∀ᶠ x : ℝ in atTop,
    3 * x ^ ((1 : ℝ) / 10) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) / Real.log x ^ (A' + 1) := by
  filter_upwards [ev_log_pow_le_rpow 3 (A' + 1) (show (0 : ℝ) < 3 / 7 - 1 / 500 - 1 / 10 by norm_num),
    eventually_gt_atTop (Real.exp 1)] with x hlp hx
  have hx1 : 1 < x := lt_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) hx
  have hx0 : 0 < x := by linarith
  have hlog_pos : 0 < Real.log x := Real.log_pos hx1
  rw [le_div_iff₀ (by positivity)]
  calc 3 * x ^ ((1 : ℝ) / 10) * Real.log x ^ (A' + 1)
      = (3 * Real.log x ^ (A' + 1)) * x ^ ((1 : ℝ) / 10) := by ring
    _ ≤ x ^ (3 / 7 - 1 / 500 - 1 / 10 : ℝ) * x ^ ((1 : ℝ) / 10) :=
        mul_le_mul_of_nonneg_right hlp (by positivity)
    _ = x ^ (3 / 7 - 1 / 500 : ℝ) := by rw [← Real.rpow_add hx0]; ring_nf

private lemma ev_log2x_aux : ∀ᶠ x : ℝ in atTop, 1 + Real.log (2 * x) ≤ 2 * Real.log x := by
  filter_upwards [Real.tendsto_log_atTop.eventually_ge_atTop 2, eventually_gt_atTop (1 : ℝ)] with x hlog hx1
  have hx0 : 0 < x := by linarith
  rw [Real.log_mul (by norm_num) hx0.ne']
  have hlog2 : Real.log 2 < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
  linarith

private lemma ev_X_inv_aux {c : ℝ} (hc0 : 0 < c) : ∀ᶠ x : ℝ in atTop,
    2 * Real.log x ^ 82 + 1 ≤ c * x := by
  filter_upwards [ev_log_pow_le_rpow (4 / c) 82 (show (0 : ℝ) < 1 by norm_num),
    eventually_ge_atTop (2 / c)] with x hlp hx2c
  rw [Real.rpow_one] at hlp
  have h1 : 4 * Real.log x ^ 82 ≤ c * x := by
    have := mul_le_mul_of_nonneg_left hlp hc0.le
    have hmul : c * (4 / c * Real.log x ^ 82) = 4 * Real.log x ^ 82 := by field_simp
    linarith
  have h2 : 2 ≤ c * x := by
    have := mul_le_mul_of_nonneg_left hx2c hc0.le
    have hmul : c * (2 / c) = 2 := by field_simp
    linarith
  linarith

private lemma herr_small_aux {x ε : ℝ} {X : ℕ}
    (hε : 0 < ε) (hx0 : 0 < x) (hlog27 : 27 ≤ Real.log x) (hlog_100k : 100000 / ε ≤ Real.log x)
    (hX1 : 1 ≤ X) (hX2x : (X : ℝ) ≤ 2 * x) (hx_log2x : 1 + Real.log (2 * x) ≤ 2 * Real.log x) :
    3072 * Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) * Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) +
    12 * Real.sqrt (Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
      Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) ≤ (ε / 2) * x / Real.log x := by
  have hlog_pos : 0 < Real.log x := by linarith
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX1
  have hlogX_le : 1 + Real.log (X : ℝ) ≤ 2 * Real.log x :=
    le_trans (by linarith [Real.log_le_log hXpos hX2x]) hx_log2x
  have hlogX_nn : 0 ≤ 1 + Real.log (X : ℝ) := by
    have : (1 : ℝ) ≤ (X : ℝ) := by exact_mod_cast hX1
    linarith [Real.log_nonneg this]
  have hsq1 : Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) =
      2 * Real.sqrt (X : ℝ) / Real.log x ^ 40 := by
    rw [Real.sqrt_div (by positivity), Real.sqrt_mul (by norm_num),
      show Real.sqrt 4 = 2 by norm_num,
      show Real.log x ^ 80 = (Real.log x ^ 40) ^ 2 by ring,
      Real.sqrt_sq (by positivity)]
  have hmul_sq : Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ) = (X : ℝ) := Real.mul_self_sqrt hXpos.le
  have ht1 : 3072 * Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
      Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) ≤ 100 * x / Real.log x ^ 2 := by
    have hsq2 : Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3) ≤
        Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 2 := by
      have h1 : (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3 ≤ (X : ℝ) * ((2 * Real.log x) ^ 2) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hXpos.le
        calc (1 + Real.log (X : ℝ)) ^ 3 ≤ (2 * Real.log x) ^ 3 :=
              pow_le_pow_left₀ hlogX_nn hlogX_le 3
          _ ≤ (2 * Real.log x) ^ 4 := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log x) 3]
          _ = ((2 * Real.log x) ^ 2) ^ 2 := by ring
      calc Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3)
          ≤ Real.sqrt ((X : ℝ) * ((2 * Real.log x) ^ 2) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 2 := by
            rw [Real.sqrt_mul hXpos.le, Real.sqrt_sq (by positivity)]
    rw [hsq1]
    calc 3072 * (2 * Real.sqrt (X : ℝ) / Real.log x ^ 40) *
          Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 3)
        ≤ 3072 * (2 * Real.sqrt (X : ℝ) / Real.log x ^ 40) *
          (Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 2) :=
          mul_le_mul_of_nonneg_left hsq2 (by positivity)
      _ = 24576 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * Real.log x ^ 2 / Real.log x ^ 40 := by ring
      _ = 24576 * (X : ℝ) / Real.log x ^ 38 := by
          rw [hmul_sq, div_eq_div_iff (by positivity) (by positivity)]; ring
      _ ≤ 49152 * x / Real.log x ^ 38 :=
          div_le_div_of_nonneg_right (by linarith only [hX2x]) (by positivity)
      _ ≤ 100 * x / Real.log x ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have h36 : (492 : ℝ) ≤ Real.log x ^ 36 := by
            have h2 : (729 : ℝ) ≤ Real.log x ^ 2 := by nlinarith only [hlog27]
            have h2_36 : Real.log x ^ 2 ≤ Real.log x ^ 36 := pow_le_pow_right₀ (by linarith only [hlog27]) (by omega)
            linarith only [h2, h2_36]
          calc 49152 * x * Real.log x ^ 2 = 49152 * (x * Real.log x ^ 2) := by ring
            _ ≤ (100 * Real.log x ^ 36) * (x * Real.log x ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith only [h36]) (by positivity)
            _ = 100 * x * Real.log x ^ 38 := by ring
  have ht2 : 12 * Real.sqrt (Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
        Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
      Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) ≤ 5000 * x / Real.log x ^ 2 := by
    have hsq15 : Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15) ≤
        Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 8 := by
      have h1 : (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15 ≤ (X : ℝ) * ((2 * Real.log x) ^ 8) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hXpos.le
        calc (1 + Real.log (X : ℝ)) ^ 15 ≤ (2 * Real.log x) ^ 15 :=
              pow_le_pow_left₀ hlogX_nn hlogX_le 15
          _ ≤ (2 * Real.log x) ^ 16 := by rw [pow_succ]; nlinarith [pow_nonneg (by linarith : (0 : ℝ) ≤ 2 * Real.log x) 15]
          _ = ((2 * Real.log x) ^ 8) ^ 2 := by ring
      calc Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)
          ≤ Real.sqrt ((X : ℝ) * ((2 * Real.log x) ^ 8) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 8 := by
            rw [Real.sqrt_mul hXpos.le, Real.sqrt_sq (by positivity)]
    have hsq24 : Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24) ≤
        Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 12 := by
      have h1 : (X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24 ≤ (X : ℝ) * ((2 * Real.log x) ^ 12) ^ 2 := by
        refine mul_le_mul_of_nonneg_left ?_ hXpos.le
        calc (1 + Real.log (X : ℝ)) ^ 24 ≤ (2 * Real.log x) ^ 24 :=
              pow_le_pow_left₀ hlogX_nn hlogX_le 24
          _ = ((2 * Real.log x) ^ 12) ^ 2 := by ring
      calc Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24)
          ≤ Real.sqrt ((X : ℝ) * ((2 * Real.log x) ^ 12) ^ 2) := Real.sqrt_le_sqrt h1
        _ = Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 12 := by
            rw [Real.sqrt_mul hXpos.le, Real.sqrt_sq (by positivity)]
    have hinner : Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
          Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15) ≤
        (X : ℝ) * ((2 * (2 * Real.log x) ^ 4 / Real.log x ^ 20) ^ 2) := by
      rw [hsq1]
      calc (2 * Real.sqrt (X : ℝ) / Real.log x ^ 40) *
            Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)
          ≤ (2 * Real.sqrt (X : ℝ) / Real.log x ^ 40) *
            (Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 8) :=
            mul_le_mul_of_nonneg_left hsq15 (by positivity)
        _ = 2 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * (2 * Real.log x) ^ 8 / Real.log x ^ 40 := by ring
        _ ≤ 4 * (X : ℝ) * (2 * Real.log x) ^ 8 / Real.log x ^ 40 := by
            rw [hmul_sq]
            have hnn : 0 ≤ (X : ℝ) * (2 * Real.log x) ^ 8 / Real.log x ^ 40 := by positivity
            have ha : 2 * (X : ℝ) * (2 * Real.log x) ^ 8 / Real.log x ^ 40 =
                2 * ((X : ℝ) * (2 * Real.log x) ^ 8 / Real.log x ^ 40) := by ring
            have hb : 4 * (X : ℝ) * (2 * Real.log x) ^ 8 / Real.log x ^ 40 =
                4 * ((X : ℝ) * (2 * Real.log x) ^ 8 / Real.log x ^ 40) := by ring
            linarith only [hnn, ha, hb]
        _ = (X : ℝ) * ((2 * (2 * Real.log x) ^ 4 / Real.log x ^ 20) ^ 2) := by ring
    have hsq_in : Real.sqrt (Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
          Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) ≤
        Real.sqrt (X : ℝ) * (2 * (2 * Real.log x) ^ 4 / Real.log x ^ 20) := by
      calc _ ≤ Real.sqrt ((X : ℝ) * ((2 * (2 * Real.log x) ^ 4 / Real.log x ^ 20) ^ 2)) :=
            Real.sqrt_le_sqrt hinner
        _ = Real.sqrt (X : ℝ) * (2 * (2 * Real.log x) ^ 4 / Real.log x ^ 20) := by
            rw [Real.sqrt_mul hXpos.le, Real.sqrt_sq (by positivity)]
    calc 12 * Real.sqrt (Real.sqrt (4 * (X : ℝ) / Real.log x ^ 80) *
            Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 15)) *
          Real.sqrt ((X : ℝ) * (1 + Real.log (X : ℝ)) ^ 24)
        ≤ 12 * (Real.sqrt (X : ℝ) * (2 * (2 * Real.log x) ^ 4 / Real.log x ^ 20)) *
          (Real.sqrt (X : ℝ) * (2 * Real.log x) ^ 12) := by
          have := mul_le_mul hsq_in hsq24 (Real.sqrt_nonneg _) (by positivity)
          linarith only [this]
      _ = 24 * 2 ^ 16 * (Real.sqrt (X : ℝ) * Real.sqrt (X : ℝ)) * Real.log x ^ 16 / Real.log x ^ 20 := by ring
      _ = 1572864 * (X : ℝ) / Real.log x ^ 4 := by
          rw [hmul_sq, div_eq_div_iff (by positivity) (by positivity)]; ring
      _ ≤ 3145728 * x / Real.log x ^ 4 :=
          div_le_div_of_nonneg_right (by linarith only [hX2x]) (by positivity)
      _ ≤ 5000 * x / Real.log x ^ 2 := by
          rw [div_le_div_iff₀ (by positivity) (by positivity)]
          have hsq : (729 : ℝ) ≤ Real.log x ^ 2 := by nlinarith only [hlog27]
          calc 3145728 * x * Real.log x ^ 2 = 3145728 * (x * Real.log x ^ 2) := by ring
            _ ≤ (5000 * Real.log x ^ 2) * (x * Real.log x ^ 2) :=
                mul_le_mul_of_nonneg_right (by linarith only [hsq]) (by positivity)
            _ = 5000 * x * Real.log x ^ 4 := by ring
  have h100k : 100000 ≤ ε * Real.log x := by
    have := mul_le_mul_of_nonneg_left hlog_100k hε.le
    have hmul : ε * (100000 / ε) = 100000 := by field_simp
    linarith only [this, hmul]
  have hsum_le : 100 * x / Real.log x ^ 2 + 5000 * x / Real.log x ^ 2 ≤ (ε / 2) * x / Real.log x := by
    rw [← add_div, div_le_div_iff₀ (by positivity) hlog_pos]
    calc (100 * x + 5000 * x) * Real.log x = 5100 * (x * Real.log x) := by ring
      _ ≤ (ε / 2 * Real.log x) * (x * Real.log x) :=
          mul_le_mul_of_nonneg_right (by linarith only [h100k]) (by positivity)
      _ = ε / 2 * x * Real.log x ^ 2 := by ring
  linarith only [ht1, ht2, hsum_le]

end Helpers

theorem main : H1 → H2 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
  intro h1 h2 θ c r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ ε hθ1 hθ2 hc0 hc2
    hr1 hrr hr2 hs1 hss hs2 ht1 htt ht2 hm1 hmm hm2 hε
  obtain ⟨B, A', ev_h2⟩ := h2 θ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ 6 hθ1 hθ2
    hr1 hrr hr2 hs1 hss hs2 ht1 htt ht2 hm1 hmm hm2 (by norm_num) 170
  have ev_h1 := h1 (A' + 1) B
  set αr : ℝ := 1 / 32 - (17 / 32 - θ) / 2
  set αs : ℝ := 1 / 64 - 3 * (17 / 32 - θ) / 4
  set αm : ℝ := 1 - θ
  have hαr_pos : 0 < αr := by dsimp [αr]; linarith
  have hαs_pos : 0 < αs := by dsimp [αs]; linarith
  have hαm_pos : 0 < αm := by dsimp [αm]; linarith
  have ev_log_big : ∀ᶠ x : ℝ in atTop,
      max (max (27 : ℝ) (36 / ε)) (100000 / ε) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [ev_h1, ev_h2, ev_z0_big_aux, ev_z0z_aux, ev_w_lb_aux, ev_zw_X_aux hc0,
    ev_z7_aux, ev_Blo_aux hc0, ev_Bhi_pow_aux, ev_small_err_aux A', ev_log_big, ev_log2x_aux,
    ev_X_inv_aux hc0,
    ev_log_pow_le_rpow 2 82 (show (0 : ℝ) < 3 / 7 - 1 / 1000 by norm_num),
    (tendsto_rpow_atTop hαr_pos).eventually_ge_atTop 16,
    (tendsto_rpow_atTop hαs_pos).eventually_ge_atTop 16,
    (tendsto_rpow_atTop hαm_pos).eventually_ge_atTop 16,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 10 by norm_num)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < 3 / 7 - 1 / 1000 by norm_num)).eventually_ge_atTop 4,
    (tendsto_rpow_atTop (show (0 : ℝ) < 1 / 7 + 1 / 1000 by norm_num)).eventually_ge_atTop 4,
    eventually_ge_atTop (Real.exp 2)] with
    x hx_h1 hx_h2 hx_z0 hx_z0z hx_wlb hx_zwX hx_z7 hx_Blo hx_Bhi_pow
    hx_sm_err hx_log_big hx_log2x hx_X_inv hx_w_big hxr hxs hxm hx10_ge4 hx_w4 hx_z4 hx_e2
  dsimp only
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hx_e2
  have hx0 : 0 < x := by linarith only [hx1]
  have hlog27 : 27 ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_log_big
  have hlog_36 : 36 / ε ≤ Real.log x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_log_big
  have hlog_100k : 100000 / ε ≤ Real.log x := le_trans (le_max_right _ _) hx_log_big
  have hlog_pos : 0 < Real.log x := by linarith only [hlog27]
  set Ir := Finset.Ioc ⌊r₁ * x ^ αr⌋₊ ⌊r₂ * x ^ αr⌋₊
  set Is := Finset.Ioc ⌊s₁ * x ^ αs⌋₊ ⌊s₂ * x ^ αs⌋₊
  set It := Finset.Ioc ⌊t₁ * x ^ αs⌋₊ ⌊t₂ * x ^ αs⌋₊
  set Im := Finset.Ioc ⌊m₁ * x ^ αm⌋₊ ⌊m₂ * x ^ αm⌋₊
  have hrp : ∀ r ∈ Ir, 1 ≤ r := fun r hr => by
    have : (1 : ℝ) < (r : ℝ) := lt_of_le_of_lt (by nlinarith only [hr1, hxr]) ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hr).1)
    exact_mod_cast this.le
  have hsp : ∀ s ∈ Is, 1 ≤ s := fun s hs => by
    have : (1 : ℝ) < (s : ℝ) := lt_of_le_of_lt (by nlinarith only [hs1, hxs]) ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hs).1)
    exact_mod_cast this.le
  have htp : ∀ t ∈ It, 1 ≤ t := fun t ht => by
    have : (1 : ℝ) < (t : ℝ) := lt_of_le_of_lt (by nlinarith only [ht1, hxs]) ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp ht).1)
    exact_mod_cast this.le
  have hmp : ∀ m ∈ Im, 1 ≤ m := fun m hm => by
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by nlinarith only [hm1, hxm]) ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp hm).1)
    exact_mod_cast this.le
  have htot : ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 :=
    sum_box_inv_totient_le Ir Is It Im
      (sum_Ioc_inv_totient_le hr1 hr2 hxr) (sum_Ioc_inv_totient_le hs1 hs2 hxs)
      (sum_Ioc_inv_totient_le ht1 ht2 hxs) (sum_Ioc_inv_totient_le hm1 hm2 hxm)
      hrp hsp htp hmp
  set X := ⌊c * x⌋₊
  set z := ⌊x ^ (1 / 7 + 1 / 1000 : ℝ)⌋₊
  set w := ⌊x ^ (3 / 7 - 1 / 1000 : ℝ)⌋₊
  set R := ⌊10 * Real.log (Real.log x)⌋₊ + 1
  set z₀ := ⌊x ^ ((1 : ℝ) / (50 * (R : ℝ)))⌋₊
  have hX_ge_cx1 : c * x - 1 ≤ (X : ℝ) := by linarith only [Nat.lt_floor_add_one (c * x)]
  have hX2x : (X : ℝ) ≤ 2 * x := le_trans (Nat.floor_le (by positivity)) (by nlinarith only [hc2, hx0])
  have hX1 : 1 ≤ X := Nat.le_floor (by push_cast; nlinarith only [hx_X_inv, pow_nonneg hlog_pos.le 82])
  have hz0_big : Real.log x ^ 82 ≤ (z₀ : ℝ) := by
    have := Nat.lt_floor_add_one (x ^ ((1 : ℝ) / (50 * (R : ℝ))))
    linarith only [this, hx_z0]
  have hz01 : 1 ≤ z₀ := by
    have : (1 : ℝ) ≤ (z₀ : ℝ) := le_trans (one_le_pow₀ (by linarith only [hlog27])) hz0_big
    exact_mod_cast this
  have hz0z : z₀ ≤ z := Nat.floor_mono hx_z0z
  have hw2 : 2 ≤ w := Nat.le_floor (by linarith only [hx_w4])
  have hzU : (z : ℝ) ≤ 2 * x ^ (1 / 7 + 1 / 1000 : ℝ) :=
    le_trans (Nat.floor_le (by positivity)) (by linarith only [Real.rpow_pos_of_pos hx0 (1 / 7 + 1 / 1000 : ℝ)])
  have hw_fl : x ^ (3 / 7 - 1 / 1000 : ℝ) < (w : ℝ) + 1 := Nat.lt_floor_add_one _
  have hw_lb : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ (w : ℝ) := by
    linarith only [hw_fl, hx_wlb]
  have hw_big : Real.log x ^ 82 ≤ (w : ℝ) := by
    have h1 : 1 ≤ Real.log x ^ 82 := one_le_pow₀ (by linarith only [hlog27])
    linarith only [hw_fl, hx_w_big, h1]
  have hwz_le_r : ((w * z : ℕ) : ℝ) ≤ x ^ ((4 : ℝ) / 7) := by
    push_cast
    calc (w : ℝ) * (z : ℝ)
        ≤ x ^ (3 / 7 - 1 / 1000 : ℝ) * x ^ (1 / 7 + 1 / 1000 : ℝ) :=
          mul_le_mul (Nat.floor_le (by positivity)) (Nat.floor_le (by positivity))
            (Nat.cast_nonneg z) (by positivity)
      _ = x ^ ((4 : ℝ) / 7) := by rw [← Real.rpow_add hx0]; norm_num
  have hzw_le_X : w * z ≤ X := by
    have : ((w * z : ℕ) : ℝ) ≤ (X : ℝ) := by linarith only [hwz_le_r, hx_zwX, hX_ge_cx1]
    exact_mod_cast this
  have hBlo_lb : ∀ m ∈ Finset.Icc w (w * z),
      x ^ (3 / 7 - 1 / 500 : ℝ) ≤ ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) := by
    intro m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hm_le : (m : ℝ) ≤ x ^ ((4 : ℝ) / 7) := le_trans (by exact_mod_cast (Finset.mem_Icc.mp hm).2) hwz_le_r
    have hdiv_ge : (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) / (m : ℝ) - 1 ≤
        ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) := by
      have h1 : ⌊(X : ℝ) / Real.log x ^ 80⌋₊ < m * (⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m) + m := by
        simpa [Nat.mul_add_one] using Nat.lt_mul_div_succ ⌊(X : ℝ) / Real.log x ^ 80⌋₊ hm1
      have h1r : (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) <
          (m : ℝ) * ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [h1r]
    have hfl_ge : (X : ℝ) / Real.log x ^ 80 - 1 ≤ (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) := by
      linarith only [Nat.lt_floor_add_one ((X : ℝ) / Real.log x ^ 80)]
    have hgoal : (x ^ (3 / 7 - 1 / 500 : ℝ) + 1) * (m : ℝ) ≤ (X : ℝ) / Real.log x ^ 80 - 1 := by
      rw [le_sub_iff_add_le, le_div_iff₀ (by positivity)]
      have h1 : (x ^ (3 / 7 - 1 / 500 : ℝ) + 1) * (m : ℝ) ≤
          (x ^ (3 / 7 - 1 / 500 : ℝ) + 2) * x ^ ((4 : ℝ) / 7) := by
        have p1 : 0 ≤ x ^ (3 / 7 - 1 / 500 : ℝ) + 1 := by positivity
        have p2 : (0 : ℝ) ≤ x ^ ((4 : ℝ) / 7) := by positivity
        nlinarith only [hm_le, p1, p2]
      have h2 := mul_le_mul_of_nonneg_right h1 (pow_nonneg hlog_pos.le 80)
      linarith only [h2, hx_Blo, hX_ge_cx1]
    have hgoal2 : x ^ (3 / 7 - 1 / 500 : ℝ) + 1 ≤ (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) / (m : ℝ) := by
      rw [le_div_iff₀ hm_pos]; linarith only [hgoal, hfl_ge]
    linarith only [hdiv_ge, hgoal2]
  have hBhi_le : ∀ m ∈ Finset.Icc w (w * z),
      X / m ≤ (⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m) * 2 ^ (⌊Real.log x⌋₊ + 1) := by
    intro m hm
    have hlo_ge : x ^ (3 / 7 - 1 / 500 : ℝ) ≤ ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) :=
      hBlo_lb m hm
    have hm1 : 1 ≤ m := by have := (Finset.mem_Icc.mp hm).1; omega
    have hm_pos : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm1
    have hdiv_ge : (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) / (m : ℝ) - 1 ≤
        ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) := by
      have h1 : ⌊(X : ℝ) / Real.log x ^ 80⌋₊ < m * (⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m) + m := by
        simpa [Nat.mul_add_one] using Nat.lt_mul_div_succ ⌊(X : ℝ) / Real.log x ^ 80⌋₊ hm1
      have h1r : (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) <
          (m : ℝ) * ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) + (m : ℝ) := by exact_mod_cast h1
      rw [sub_le_iff_le_add, div_le_iff₀ hm_pos]; linarith only [h1r]
    have hX_le_r : ((X / m : ℕ) : ℝ) ≤
        ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) * ((2 ^ (⌊Real.log x⌋₊ + 1) : ℕ) : ℝ) := by
      have h1 : ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := Nat.cast_div_le
      have h2 : (X : ℝ) / (m : ℝ) = Real.log x ^ 80 * ((X : ℝ) / Real.log x ^ 80 / (m : ℝ)) := by
        field_simp
      have h3 : (X : ℝ) / Real.log x ^ 80 / (m : ℝ) ≤
          ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) + 2 := by
        have hfl : (X : ℝ) / Real.log x ^ 80 ≤ (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) + 1 :=
          le_of_lt (Nat.lt_floor_add_one _)
        have hdiv : (X : ℝ) / Real.log x ^ 80 / (m : ℝ) ≤
            (⌊(X : ℝ) / Real.log x ^ 80⌋₊ : ℝ) / (m : ℝ) + 1 / (m : ℝ) := by
          rw [← add_div]; exact div_le_div_of_nonneg_right hfl hm_pos.le
        have hm1_r : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm1
        have h1m : 1 / (m : ℝ) ≤ 1 := div_le_one_of_le₀ hm1_r hm_pos.le
        linarith only [hdiv, hdiv_ge, h1m]
      have hlo_ge2 : (2 : ℝ) ≤ ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) := by
        have h3' : (12 : ℝ) ≤ 3 * x ^ ((1 : ℝ) / 10) := by linarith only [hx10_ge4]
        have h4' : 12 * Real.log x ^ (A' + 1) ≤ x ^ (3 / 7 - 1 / 500 : ℝ) :=
          (le_div_iff₀ (by positivity)).mp (le_trans h3' hx_sm_err)
        have h5' : (1 : ℝ) ≤ Real.log x ^ (A' + 1) := one_le_pow₀ (by linarith only [hlog27])
        linarith only [hlo_ge, h4', h5']
      have h4 : (X : ℝ) / (m : ℝ) ≤
          2 * Real.log x ^ 80 * ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) := by
        rw [h2]; nlinarith only [h3, hlo_ge2, pow_nonneg hlog_pos.le 80]
      have h5 : (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) = ((2 ^ (⌊Real.log x⌋₊ + 1) : ℕ) : ℝ) := by push_cast; rfl
      rw [← h5]
      calc ((X / m : ℕ) : ℝ) ≤ (X : ℝ) / (m : ℝ) := h1
        _ ≤ 2 * Real.log x ^ 80 * ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) := h4
        _ ≤ (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) * ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) :=
            mul_le_mul_of_nonneg_right hx_Bhi_pow (Nat.cast_nonneg _)
        _ = ((⌊(X : ℝ) / Real.log x ^ 80⌋₊ / m : ℕ) : ℝ) * (2 : ℝ) ^ (⌊Real.log x⌋₊ + 1) := by ring
    exact_mod_cast hX_le_r
  have hlogz_le : Real.log (z : ℝ) ≤ Real.log x := by
    have hz_pos : (0 : ℝ) < (z : ℝ) := by exact_mod_cast (by omega : 0 < z)
    have hz_le_x : (z : ℝ) ≤ x := by
      calc (z : ℝ) ≤ x ^ (1 / 7 + 1 / 1000 : ℝ) := Nat.floor_le (by positivity)
        _ ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
        _ = x := Real.rpow_one x
    exact Real.log_le_log hz_pos hz_le_x
  have hlogwz_le : Real.log ((w * z : ℕ) : ℝ) ≤ Real.log x := by
    have hwz_pos : (0 : ℝ) < ((w * z : ℕ) : ℝ) := by exact_mod_cast Nat.mul_pos (by omega) (by omega)
    have hwz_le_x : ((w * z : ℕ) : ℝ) ≤ x :=
      le_trans hwz_le_r (by
        calc x ^ ((4 : ℝ) / 7) ≤ x ^ (1 : ℝ) := Real.rpow_le_rpow_of_exponent_le hx1.le (by norm_num)
          _ = x := Real.rpow_one x)
    exact Real.log_le_log hwz_pos hwz_le_x
  have hK_J_le : (((⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) ≤ 3 * Real.log x ^ 83 := by
    have h1 : (⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ : ℝ) ≤ 2 * Real.log (z : ℝ) * Real.log x ^ 82 :=
      Nat.floor_le (by positivity)
    have h2 : 2 * Real.log (z : ℝ) * Real.log x ^ 82 ≤ 2 * Real.log x ^ 83 := by
      have := mul_le_mul_of_nonneg_right hlogz_le (pow_nonneg hlog_pos.le 82)
      have hpow : 2 * Real.log x * Real.log x ^ 82 = 2 * Real.log x ^ 83 := by ring
      linarith only [this, hpow]
    have h3 : (1 : ℝ) ≤ Real.log x ^ 83 := one_le_pow₀ (by linarith only [hlog27])
    rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, h2, h3]
  have hK_A_le : (((⌊2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) ≤ 3 * Real.log x ^ 83 := by
    have h1 : (⌊2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82⌋₊ : ℝ) ≤
        2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82 := Nat.floor_le (by positivity)
    have h2 : 2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82 ≤ 2 * Real.log x ^ 83 := by
      have := mul_le_mul_of_nonneg_right hlogwz_le (pow_nonneg hlog_pos.le 82)
      have hpow : 2 * Real.log x * Real.log x ^ 82 = 2 * Real.log x ^ 83 := by ring
      linarith only [this, hpow]
    have h3 : (1 : ℝ) ≤ Real.log x ^ 83 := one_le_pow₀ (by linarith only [hlog27])
    rw [Nat.cast_add, Nat.cast_one]; linarith only [h1, h2, h3]
  have hK_B_le : (((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ)) ≤ 2 * Real.log x := by
    have h1 : (⌊Real.log x⌋₊ : ℝ) ≤ Real.log x := Nat.floor_le hlog_pos.le
    push_cast; linarith only [h1, hlog27]
  have hK_prod : ((((⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) *
      (((⌊2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) *
      (((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ))) * (x / Real.log x ^ 170) ≤ (ε / 2) * x / Real.log x := by
    have hprod : ((((⌊2 * Real.log (z : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) *
        (((⌊2 * Real.log ((w * z : ℕ) : ℝ) * Real.log x ^ 82⌋₊ + 1 : ℕ) : ℝ)) *
        (((⌊Real.log x⌋₊ + 1 : ℕ) : ℝ))) ≤ 18 * Real.log x ^ 167 := by
      calc _ ≤ (3 * Real.log x ^ 83) * (3 * Real.log x ^ 83) * (2 * Real.log x) := by gcongr
        _ = 18 * Real.log x ^ 167 := by ring
    have h36 : 36 ≤ ε * Real.log x := by
      have := mul_le_mul_of_nonneg_left hlog_36 hε.le
      have hmul : ε * (36 / ε) = 36 := by field_simp
      linarith only [this, hmul]
    calc _ ≤ (18 * Real.log x ^ 167) * (x / Real.log x ^ 170) :=
          mul_le_mul_of_nonneg_right hprod (by positivity)
      _ = 18 * x / Real.log x ^ 3 := by
          have hne : Real.log x ≠ 0 := hlog_pos.ne'
          field_simp
      _ ≤ (ε / 2) * x / Real.log x := by
          rw [div_le_div_iff₀ (by positivity) hlog_pos]
          have hsq : Real.log x ≤ Real.log x ^ 2 := by nlinarith only [hlog27]
          have h18 : 18 ≤ ε / 2 * Real.log x := by linarith only [h36]
          have h1 : 18 * (x * Real.log x) ≤ (ε / 2 * Real.log x) * (x * Real.log x) :=
            mul_le_mul_of_nonneg_right h18 (by positivity)
          have h2 : (ε / 2 * Real.log x) * (x * Real.log x) ≤
              (ε / 2 * Real.log x ^ 2) * (x * Real.log x) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left hsq (by positivity)) (by positivity)
          have heq1 : 18 * x * Real.log x = 18 * (x * Real.log x) := by ring
          have heq2 : (ε / 2 * Real.log x ^ 2) * (x * Real.log x) =
              ε / 2 * x * Real.log x ^ 3 := by ring
          linarith only [h1, h2, heq1, heq2]
  have hX_inv : 1 ≤ (X : ℝ) / Real.log x ^ 82 := by
    rw [one_le_div (by positivity)]
    have : 1 ≤ Real.log x ^ 82 := one_le_pow₀ (by linarith only [hlog27])
    linarith only [hx_X_inv, hX_ge_cx1, this]
  have herr_small := herr_small_aux hε hx0 hlog27 hlog_100k hX1 hX2x hx_log2x
  have hz7_nat : X < z ^ 7 := by
    have h1' : x ^ (1 / 7 + 1 / 1000 : ℝ) < (z : ℝ) + 1 := Nat.lt_floor_add_one _
    have h1 : x ^ (1 / 7 + 1 / 1000 : ℝ) - 1 ≤ (z : ℝ) := by linarith only [h1']
    have h2 : (x ^ (1 / 7 + 1 / 1000 : ℝ) - 1) ^ 7 ≤ (z : ℝ) ^ 7 :=
      pow_le_pow_left₀ (by linarith only [hx_z4]) h1 7
    have h3 : (X : ℝ) < ((z ^ 7 : ℕ) : ℝ) := by push_cast; linarith only [hX2x, hx_z7, h2]
    exact_mod_cast h3
  constructor
  · have hD0 := stopped_decoupling_bound Ir Is It Im htot hrp hsp htp hmp x ε B A' X z w z₀ {1}
      hε hx0 hlog27 hX1 hX2x hz01 hz0z hw2 hzw_le_X hzU hw_lb hz0_big hw_big
      hBlo_lb hBhi_le hK_prod hK_J_le hX_inv herr_small hx10_ge4 hx_sm_err
      (fun d₀ hd₀ => by rw [Finset.mem_singleton.mp hd₀])
      (fun n _ => le_trans (Finset.card_filter_le _ _) (by simp))
      hx_h1 hx_h2
    simpa only [Finset.sum_singleton, one_mul] using hD0
  · refine stopped_decoupling_bound Ir Is It Im htot hrp hsp htp hmp x ε B A' X z w z₀
      ((Finset.Ioc z w).filter Nat.Prime)
      hε hx0 hlog27 hX1 hX2x hz01 hz0z hw2 hzw_le_X hzU hw_lb hz0_big hw_big
      hBlo_lb hBhi_le hK_prod hK_J_le hX_inv herr_small hx10_ge4 hx_sm_err
      (fun p hp => (Finset.mem_filter.mp hp).2.one_lt.le)
      (fun n hn => by
        have hsub : ((Finset.Ioc z w).filter Nat.Prime).filter (fun d₀ => d₀ ∣ n) ⊆
            (Finset.Ioc z X).filter (fun p => p.Prime ∧ p ∣ n) := by
          intro p hp
          simp only [Finset.mem_filter, Finset.mem_Ioc] at hp ⊢
          exact ⟨⟨hp.1.1.1, le_trans hp.1.1.2 (le_trans (Nat.le_mul_of_pos_right w (by omega : 0 < z)) hzw_le_X)⟩, hp.1.2, hp.2⟩
        exact le_trans (Finset.card_le_card hsub)
          (card_primes_gt_dvd_le (by omega) hz7_nat n (Finset.mem_Icc.mp hn).1 (Finset.mem_Icc.mp hn).2))
      hx_h1 hx_h2

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R1_H1_R1_H1_R1_H1_R1_H2_R1_H3_R1
