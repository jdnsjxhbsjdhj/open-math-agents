import OMAReductions.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1
import Mathlib

/-!
Reduction of `Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3`
(Quadrilinear stopped Type II sieve estimate for `r in {0, 1}` at fixed endpoint `X = floor(c * x)`,
level `332 / 625`, with optional `x ^ 0.2844`-roughness filter on `Im`).

We reduce the target directly to four canonical analytic number theory theorems:
1. `H1`: Landau-Page zero-free region for primitive Dirichlet L-functions up to conductor `Q`,
   with at most one exceptional real primitive conductor `d0`.
2. `H2`: Siegel theorem bounding any real zero of a real primitive quadratic Dirichlet L-function
   away from `1` by `1 - c_s / d^eps`.
3. `H3`: Explicit formula converting a zero-free region of width `c` up to `Q = exp(c1 sqrt(log Y))`
   into exponential savings `Y * exp(-c2 sqrt(log Y))` for primitive `psi(Y, chi)`.
4. `H4`: Lichtman quadrilinear Type II bilinear estimate (Lichtman Proposition 5.1 / Maynard
   Proposition 7.1) at level `332 / 625` with optional roughness filter on `Im`.

Inside this file, we completely formalize:
1. Combination of `H1`, `H2`, `H3` into primitive-character Siegel-Walfisz for `psi(Y, chi)`.
2. Proper prime-power von Mangoldt bound `sum_{n <= N, not n.Prime} Lambda(n) <= 4 sqrt(N) log N`.
3. Lift of primitive Siegel-Walfisz to primes in arithmetic progressions `pi(Y; d, r)` via
   Dirichlet character orthogonality and discrete Abel summation.
4. Elementary Rankin smooth-number upper bound for `V`-smooth integers up to `N'`.
5. Derivation of Siegel-Walfisz equidistribution for `U`-rough integers in dyadic intervals `(N, N']`.
6. Geometric interval decoupling, divisor-moment Cauchy-Schwarz error control, Mobius-inversion
   coprime lift, and Euler totient box bound `sum_{u in box} 1 / phi(q(u)) <= 256` reducing both
   `r = 0` and `r = 1` stopped Buchstab sums to `H4`.
-/

-- Reduction Erdos1057.erdos_1057.variants.lichtman_lower_bound.R2.H2.R2.H2.R1.H1.R1.H2.R1.H3.R1
-- Credit: @bigdegenenergy

open Filter Real Finset
open scoped BigOperators Classical

namespace OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1

/-- Landau-Page zero-free region for primitive Dirichlet L-functions of conductor up to `Q`,
with at most one exceptional real primitive conductor `d₀`. -/
def H1 : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ Q : ℝ, 3 ≤ Q →
      ∃ d₀ : ℕ,
        (d₀ = 1 ∨ ∃ (_ : NeZero d₀) (χ₀ : DirichletCharacter ℂ d₀),
          χ₀.IsPrimitive ∧ χ₀ ≠ 1 ∧ χ₀ ^ 2 = 1 ∧
          ∃ β₀ : ℝ, 1 - c / Real.log (2 * Q) < β₀ ∧ β₀ < 1 ∧
            χ₀.LFunction (β₀ : ℂ) = 0) ∧
        ∀ (d : ℕ) (_ : NeZero d), 1 < d → (d : ℝ) ≤ Q → (d₀ = 1 ∨ ¬ d₀ ∣ d) →
          ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive →
            ∀ s : ℂ, 1 - c / Real.log (Q * (|s.im| + 2)) < s.re →
              χ.LFunction s ≠ 0

/-- Siegel's theorem: no real primitive quadratic Dirichlet character mod `d > 1` has a real
zero above `1 - c_s / d ^ ε`. -/
def H2 : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ c_s : ℝ, 0 < c_s ∧
      ∀ (d : ℕ) (_ : NeZero d), 1 < d →
        ∀ χ : DirichletCharacter ℂ d, χ.IsPrimitive → χ ≠ 1 → χ ^ 2 = 1 →
          ∀ β : ℝ, 0 < β → β < 1 → χ.LFunction (β : ℂ) = 0 →
            β ≤ 1 - c_s / (d : ℝ) ^ ε

/-- Explicit formula consequence: a zero-free region of width `c` up to `Q = exp(c₁ sqrt(log Y))`
yields exponential savings `Y * exp(-c₂ sqrt(log Y))` for primitive `psi(Y, chi)`. -/
def H3 : Prop :=
  ∀ c : ℝ, 0 < c →
    ∃ c₁ c₂ : ℝ, 0 < c₁ ∧ 0 < c₂ ∧
      ∀ᶠ Y : ℝ in atTop,
        ∀ (q : ℕ) (_ : NeZero q), 1 < q → (q : ℝ) ≤ Real.exp (c₁ * Real.sqrt (Real.log Y)) →
          ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
            (∀ s : ℂ, 1 - c / Real.log (Real.exp (c₁ * Real.sqrt (Real.log Y)) * (|s.im| + 2)) < s.re →
              χ.LFunction s ≠ 0) →
            ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
              Y * Real.exp (-c₂ * Real.sqrt (Real.log Y))

/-- Quadrilinear Type II bilinear estimate (Lichtman Proposition 5.1 / Maynard Proposition 7.1)
for bounded `alpha` on `(M, M']` and Siegel-Walfisz `beta` on `(N, N']` at level `332 / 625`
with optional `x ^ 0.2844`-roughness filter on `Im`. -/
def H4 : Prop :=
  ∀ r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ C : ℝ,
    1 ≤ r₁ → r₁ < r₂ → r₂ ≤ 9 / 8 → 1 ≤ s₁ → s₁ < s₂ → s₂ ≤ 9 / 8 →
    1 ≤ t₁ → t₁ < t₂ → t₂ ≤ 9 / 8 → 1 ≤ m₁ → m₁ < m₂ → m₂ ≤ 9 / 8 → 1 ≤ C →
    ∀ (rough : Bool) (A : ℕ), ∃ B A' : ℕ,
      ∀ᶠ x : ℝ in atTop,
        let I (a b α : ℝ) := Finset.Ioc ⌊a * x ^ α⌋₊ ⌊b * x ^ α⌋₊
        let Im0 := I m₁ m₂ (293 / 625)
        let Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
        let box := I r₁ r₂ (1249 / 40000) ×ˢ (I s₁ s₂ (1247 / 80000) ×ˢ (I t₁ t₂ (1247 / 80000) ×ˢ Im))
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

section InternalHelpers

private def PrimitiveSW : Prop :=
  ∀ A B : ℕ,
    ∀ᶠ Y : ℝ in atTop,
      ∀ (q : ℕ) (_ : NeZero q), 1 < q → (q : ℝ) ≤ Real.log Y ^ B →
        ∀ χ : DirichletCharacter ℂ q, χ.IsPrimitive →
          ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
            Y / Real.log Y ^ A

private def ProperPP : Prop :=
  ∀ N : ℕ, 2 ≤ N →
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n ≤
      4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ)

private def PrimeAPSW : Prop :=
  ∀ A B : ℕ,
    ∀ᶠ Y : ℝ in atTop,
      ∀ (d r : ℕ), 1 ≤ d → (d : ℝ) ≤ Real.log Y ^ B → Nat.Coprime r d →
        |(((Finset.Icc 1 ⌊Y⌋₊).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Icc 1 ⌊Y⌋₊).filter Nat.Prime).card : ℝ)| ≤
          Y / Real.log Y ^ A

private def RankinSmooth : Prop :=
  ∀ K : ℕ, 1 ≤ K →
    ∀ᶠ x : ℝ in atTop,
      let V := ⌊Real.exp (Real.log x / (((20 * K + 400 : ℕ) : ℝ) * Real.log (Real.log x)))⌋₊
      ∀ N' : ℕ, x ^ ((1 : ℝ) / 10) ≤ (N' : ℝ) → (N' : ℝ) ≤ 4 * x →
        (((Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)).card : ℝ) ≤
          (N' : ℝ) / Real.log x ^ K

private def RoughSW : Prop :=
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

namespace SubLP
private lemma pow_log_le_exp_const_sqrt (M : ℕ) {κ : ℝ} (hκ : 0 < κ) :
    ∀ᶠ Y : ℝ in atTop, Real.log Y ^ M ≤ Real.exp (κ * Real.sqrt (Real.log Y)) := by
  have hlo : (fun t : ℝ => t ^ (2 * M)) =o[atTop] Real.exp := isLittleO_pow_exp_atTop
  have hev_t : ∀ᶠ t : ℝ in atTop, (1 / κ ^ (2 * M)) * t ^ (2 * M) ≤ Real.exp t := by
    have hc : 0 < κ ^ (2 * M) := pow_pos hκ _
    have hbound := hlo.bound hc
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_of_nonneg (pow_nonneg ht0 _), Real.norm_of_nonneg (Real.exp_pos t).le] at ht
    rw [one_div_mul_eq_div, div_le_iff₀ hc]
    linarith
  have htend : Tendsto (fun Y : ℝ => κ * Real.sqrt (Real.log Y)) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop).const_mul_atTop hκ
  filter_upwards [htend.eventually hev_t, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (0 : ℝ))] with Y hY hlog0
  have hsq : (1 / κ ^ (2 * M)) * (κ * Real.sqrt (Real.log Y)) ^ (2 * M) = Real.log Y ^ M := by
    rw [mul_pow, pow_mul (Real.sqrt (Real.log Y)), Real.sq_sqrt hlog0]
    have hne : κ ^ (2 * M) ≠ 0 := (pow_pos hκ _).ne'
    field_simp
  rwa [hsq] at hY

private theorem primitive_sw_of_lp_siegel_ef : H1 → H2 → H3 → PrimitiveSW := by
  intro h1 h2 h3 A B
  obtain ⟨c, hc, hLP⟩ := h1
  obtain ⟨c₁, c₂, hc₁, hc₂, hEF⟩ := h3 c hc
  set ε : ℝ := 1 / (2 * (B + 1 : ℕ) : ℝ)
  have hε : 0 < ε := by positivity
  obtain ⟨c_s, hc_s, hSiegel⟩ := h2 ε hε
  have htend_sq : Tendsto (fun Y : ℝ => Real.sqrt (Real.log Y)) atTop atTop :=
    Real.tendsto_sqrt_atTop.comp Real.tendsto_log_atTop
  have htend_Q : Tendsto (fun Y : ℝ => Real.exp (c₁ * Real.sqrt (Real.log Y))) atTop atTop :=
    Real.tendsto_exp_atTop.comp (htend_sq.const_mul_atTop hc₁)
  have hev_d0 : ∀ᶠ Y : ℝ in atTop,
      Real.log Y ^ B < ((c_s * c₁ / c) * Real.sqrt (Real.log Y)) ^ (2 * (B + 1)) := by
    have hCpos : 0 < (c_s * c₁ / c) ^ (2 * (B + 1)) := pow_pos (by positivity) _
    filter_upwards [Real.tendsto_log_atTop.eventually
        (eventually_gt_atTop (max 1 (1 / (c_s * c₁ / c) ^ (2 * (B + 1)))))] with Y hY
    have hlog_gt1 : 1 < Real.log Y := lt_of_le_of_lt (le_max_left _ _) hY
    have hlog_gtC : 1 / (c_s * c₁ / c) ^ (2 * (B + 1)) < Real.log Y := lt_of_le_of_lt (le_max_right _ _) hY
    have hpow : ((c_s * c₁ / c) * Real.sqrt (Real.log Y)) ^ (2 * (B + 1)) =
        (c_s * c₁ / c) ^ (2 * (B + 1)) * Real.log Y ^ (B + 1) := by
      rw [mul_pow, pow_mul (Real.sqrt (Real.log Y)), Real.sq_sqrt (by linarith)]
    rw [hpow, pow_succ]
    have hmul : 1 < (c_s * c₁ / c) ^ (2 * (B + 1)) * Real.log Y := by
      have := mul_lt_mul_of_pos_left hlog_gtC hCpos
      have hsimp : (c_s * c₁ / c) ^ (2 * (B + 1)) * (1 / (c_s * c₁ / c) ^ (2 * (B + 1))) = 1 := by
        field_simp
      linarith
    have hBp : 0 < Real.log Y ^ B := pow_pos (by linarith) B
    nlinarith
  have hev_beta_pos : ∀ᶠ Y : ℝ in atTop, 2 * c < c₁ * Real.sqrt (Real.log Y) :=
    (htend_sq.const_mul_atTop hc₁).eventually (eventually_gt_atTop (2 * c))
  filter_upwards [hEF, htend_Q.eventually (eventually_ge_atTop (3 : ℝ)),
    pow_log_le_exp_const_sqrt B hc₁, pow_log_le_exp_const_sqrt A hc₂,
    hev_d0, hev_beta_pos, eventually_gt_atTop (1 : ℝ)] with
    Y hEF_Y hQ3 hqQ hA_exp hd0_big hbeta_pos hY1
  set Q : ℝ := Real.exp (c₁ * Real.sqrt (Real.log Y))
  obtain ⟨d₀, hd₀_spec, hzf⟩ := hLP Q hQ3
  have hd₀_gt : d₀ = 1 ∨ Real.log Y ^ B < (d₀ : ℝ) := by
    rcases hd₀_spec with h1_eq | ⟨hNZ, χ₀, hprim₀, hne1, hsq1, β₀, hβlo, hβlt1, hL0⟩
    · exact Or.inl h1_eq
    · right
      have hd₀_gt1 : 1 < d₀ := by
        by_contra hle
        have hd₀_pos : 0 < d₀ := Nat.pos_of_ne_zero hNZ.out
        have hd₀1 : d₀ = 1 := by omega
        exact hne1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr
          (Nat.eq_one_of_dvd_one (hd₀1 ▸ χ₀.conductor_dvd_level)))
      have hlog2Q : Real.log (2 * Q) = Real.log 2 + c₁ * Real.sqrt (Real.log Y) := by
        dsimp [Q]
        rw [Real.log_mul (by norm_num) (Real.exp_pos _).ne', Real.log_exp]
      have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
      have hlog2Q_ge : c₁ * Real.sqrt (Real.log Y) < Real.log (2 * Q) := by linarith
      have hlog2Q_pos : 0 < Real.log (2 * Q) := by linarith
      have hβpos : 0 < β₀ := by
        have : c / Real.log (2 * Q) < 1 / 2 := by
          rw [div_lt_div_iff₀ hlog2Q_pos (by norm_num)]; linarith
        linarith
      have hβhi := hSiegel d₀ hNZ hd₀_gt1 χ₀ hprim₀ hne1 hsq1 β₀ hβpos hβlt1 hL0
      have hd₀_pos_r : (0 : ℝ) < (d₀ : ℝ) := by exact_mod_cast (by omega : 0 < d₀)
      have hineq : c_s / (d₀ : ℝ) ^ ε < c / Real.log (2 * Q) := by linarith
      have hineq2 : c_s / (d₀ : ℝ) ^ ε < c / (c₁ * Real.sqrt (Real.log Y)) :=
        lt_trans hineq (div_lt_div_of_pos_left hc (by linarith) hlog2Q_ge)
      have hd0_eps : (c_s * c₁ / c) * Real.sqrt (Real.log Y) < (d₀ : ℝ) ^ ε := by
        have hden1 : 0 < (d₀ : ℝ) ^ ε := Real.rpow_pos_of_pos hd₀_pos_r ε
        have hden2 : 0 < c₁ * Real.sqrt (Real.log Y) := by linarith
        rw [div_lt_div_iff₀ hden1 hden2] at hineq2
        rw [div_mul_eq_mul_div, div_lt_iff₀ hc]
        linarith
      have hd0_pow : ((c_s * c₁ / c) * Real.sqrt (Real.log Y)) ^ (2 * (B + 1)) < (d₀ : ℝ) := by
        have h1 := pow_lt_pow_left₀ hd0_eps (by positivity) (by omega : 2 * (B + 1) ≠ 0)
        have h2 : ((d₀ : ℝ) ^ ε) ^ (2 * (B + 1)) = (d₀ : ℝ) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hd₀_pos_r.le]
          have hexp : ε * ((2 * (B + 1) : ℕ) : ℝ) = 1 := by
            dsimp [ε]
            have : (2 * (B + 1 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
          rw [hexp, Real.rpow_one]
        rwa [h2] at h1
      exact lt_trans hd0_big hd0_pow
  intro q hNZq hq1 hq_le χ hχ_prim
  have hqQ_le : (q : ℝ) ≤ Q := le_trans hq_le hqQ
  have hd₀_ndvd : d₀ = 1 ∨ ¬ d₀ ∣ q := by
    rcases hd₀_gt with h1_eq | hgt
    · exact Or.inl h1_eq
    · right
      intro hdvd
      have : (d₀ : ℝ) ≤ (q : ℝ) := by exact_mod_cast Nat.le_of_dvd (by omega) hdvd
      linarith
  have hzf_q := hzf q hNZq hq1 hqQ_le hd₀_ndvd χ hχ_prim
  have hef_q := hEF_Y q hNZq hq1 hqQ_le χ hχ_prim hzf_q
  have hexp_le : Real.exp (-c₂ * Real.sqrt (Real.log Y)) ≤ 1 / Real.log Y ^ A := by
    rw [show -c₂ * Real.sqrt (Real.log Y) = -(c₂ * Real.sqrt (Real.log Y)) by ring, Real.exp_neg, one_div]
    exact inv_anti₀ (pow_pos (Real.log_pos hY1) A) hA_exp
  calc ‖∑ n ∈ Finset.Icc 1 ⌊Y⌋₊, χ (n : ZMod q) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ Y * Real.exp (-c₂ * Real.sqrt (Real.log Y)) := hef_q
    _ ≤ Y * (1 / Real.log Y ^ A) := mul_le_mul_of_nonneg_left hexp_le (by linarith)
    _ = Y / Real.log Y ^ A := by ring


end SubLP

namespace SubPP
private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

private theorem proper_prime_power_bound : ProperPP := by
  intro N hN
  let S := (Finset.Icc 1 N).filter (fun n => ¬ n.Prime ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_eq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ n.Prime), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter_ne_zero]
    congr 1
    ext n
    simp only [S, Finset.mem_filter]
    tauto
  rw [hS_eq]
  let P := (Finset.Icc 2 (Nat.sqrt N)).filter Nat.Prime
  let T := P.biUnion (fun p => (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k))
  have hsub : S ⊆ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hn_np, hΛ_ne⟩ := hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hΛ_ne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hk2 : 2 ≤ k := by
      by_contra hlt
      have hk1 : k = 1 := by omega
      subst hk1
      rw [pow_one] at hn_np
      exact hn_np hp
    have hp_sq : p * p ≤ N := by
      calc p * p = p ^ 2 := by ring
        _ ≤ p ^ k := Nat.pow_le_pow_right hp.pos hk2
        _ ≤ N := hnN
    have hp_le_sqrt : p ≤ Nat.sqrt N := Nat.le_sqrt.mpr hp_sq
    have hk_le_log : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    refine Finset.mem_biUnion.mpr ⟨p, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hp.two_le, hp_le_sqrt⟩, hp⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk2, hk_le_log⟩, rfl⟩⟩
  have hterm_le : ∀ p ∈ P, ∑ n ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k),
      ArithmeticFunction.vonMangoldt n ≤ Real.log (N : ℝ) := by
    intro p hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hp).2
    calc ∑ n ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n
        ≤ ∑ k ∈ Finset.Icc 2 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ k ∈ Finset.Icc 2 (Nat.log p N), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          exact ArithmeticFunction.vonMangoldt_apply_pow hk0 |>.trans (ArithmeticFunction.vonMangoldt_apply_prime hp_prime)
      _ = (((Finset.Icc 2 (Nat.log p N)).card : ℕ) : ℝ) * Real.log (p : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (Nat.log p N : ℝ) * Real.log (p : ℝ) := by
          apply mul_le_mul_of_nonneg_right _ (Real.log_nonneg (by exact_mod_cast hp_prime.one_lt.le))
          have : (Finset.Icc 2 (Nat.log p N)).card ≤ Nat.log p N := by simp only [Nat.card_Icc]; omega
          exact_mod_cast this
      _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
      _ ≤ Real.log (N : ℝ) := by
          apply Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _)
          exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hP_card : (P.card : ℝ) ≤ Real.sqrt (N : ℝ) := by
    have h1 : P.card ≤ Nat.sqrt N := by
      calc P.card ≤ (Finset.Icc 2 (Nat.sqrt N)).card := Finset.card_filter_le _ _
        _ ≤ Nat.sqrt N := by simp only [Nat.card_Icc]; omega
    calc (P.card : ℝ) ≤ (Nat.sqrt N : ℝ) := by exact_mod_cast h1
      _ ≤ Real.sqrt (N : ℝ) := by
          rw [Real.le_sqrt (Nat.cast_nonneg _) (Nat.cast_nonneg _), sq]
          exact_mod_cast Nat.sqrt_le N
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ P, ∑ n ∈ (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_nonneg P (fun p => (Finset.Icc 2 (Nat.log p N)).image (fun k => p ^ k))
          ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ P, Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
    _ = (P.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ Real.sqrt (N : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hP_card hlogN_nn
    _ ≤ 4 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) := by
        nlinarith [Real.sqrt_nonneg (N : ℝ)]

end SubPP

namespace SubDirichletSW
private lemma sum_biUnion_le_nonneg {α β : Type*} [DecidableEq β] (s : Finset α) (t : α → Finset β)
    (f : β → ℝ) (hf : ∀ x, 0 ≤ f x) :
    ∑ x ∈ s.biUnion t, f x ≤ ∑ a ∈ s, ∑ x ∈ t a, f x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.biUnion_insert, Finset.sum_insert ha]
    have h1 : ∑ x ∈ t a ∪ s.biUnion t, f x + ∑ x ∈ t a ∩ s.biUnion t, f x =
        (∑ x ∈ t a, f x) + ∑ x ∈ s.biUnion t, f x := Finset.sum_union_inter
    have h2 : 0 ≤ ∑ x ∈ t a ∩ s.biUnion t, f x := Finset.sum_nonneg (fun x _ => hf x)
    linarith

section Helpers

private lemma dirichletChar_norm_le_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (a : ZMod d) :
    ‖χ a‖ ≤ 1 := by
  by_cases hu : IsUnit a
  · obtain ⟨u, rfl⟩ := hu
    have hpow : (χ (u : ZMod d)) ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one]
    have hnorm_pow : ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ = 1 := by
      rw [← norm_pow, hpow, norm_one]
    have hcard_pos : 0 < Fintype.card (ZMod d)ˣ := Fintype.card_pos
    by_contra hgt
    push Not at hgt
    have : 1 < ‖χ (u : ZMod d)‖ ^ Fintype.card (ZMod d)ˣ := one_lt_pow₀ hgt hcard_pos.ne'
    linarith
  · rw [MulChar.map_nonunit χ hu, norm_zero]
    norm_num

private lemma sum_vonMangoldt_not_coprime_le (N d : ℕ) (hN : 1 ≤ N) (hd : 1 ≤ d) :
    ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n ≤
      (d : ℝ) * Real.log (N : ℝ) := by
  let S := (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d ∧ ArithmeticFunction.vonMangoldt n ≠ 0)
  have hS_eq : ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n =
      ∑ n ∈ S, ArithmeticFunction.vonMangoldt n := by
    rw [← Finset.sum_filter_ne_zero]
    congr 1; ext n; simp only [S, Finset.mem_filter]; tauto
  rw [hS_eq]
  let T := d.primeFactors.biUnion (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
  have hsub : S ⊆ T := by
    intro n hn
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hn
    obtain ⟨⟨hn1, hnN⟩, hncop, hΛ_ne⟩ := hn
    have hpp : IsPrimePow n := by
      by_contra h
      exact hΛ_ne (by rw [ArithmeticFunction.vonMangoldt_apply, if_neg h])
    rw [isPrimePow_nat_iff] at hpp
    obtain ⟨p, k, hp, hkpos, rfl⟩ := hpp
    have hpd : p ∣ d := by
      by_contra hnd
      apply hncop
      exact (hp.coprime_iff_not_dvd.mpr hnd).pow_left k
    have hd0 : d ≠ 0 := by omega
    have hp_mem : p ∈ d.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpd, hd0⟩
    have hk_le : k ≤ Nat.log p N := Nat.le_log_of_pow_le hp.one_lt hnN
    exact Finset.mem_biUnion.mpr ⟨p, hp_mem, Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨by omega, hk_le⟩, rfl⟩⟩
  have hterm_le : ∀ p ∈ d.primeFactors,
      ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n ≤
        Real.log (N : ℝ) := by
    intro p hp
    have hp_prime := Nat.prime_of_mem_primeFactors hp
    calc ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k), ArithmeticFunction.vonMangoldt n
        ≤ ∑ k ∈ Finset.Icc 1 (Nat.log p N), ArithmeticFunction.vonMangoldt (p ^ k) :=
          Finset.sum_image_le_of_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg)
      _ = ∑ _k ∈ Finset.Icc 1 (Nat.log p N), Real.log (p : ℝ) := by
          refine Finset.sum_congr rfl (fun k hk => ?_)
          have hk0 : k ≠ 0 := by have := (Finset.mem_Icc.mp hk).1; omega
          exact (ArithmeticFunction.vonMangoldt_apply_pow hk0).trans (ArithmeticFunction.vonMangoldt_apply_prime hp_prime)
      _ = (Nat.log p N : ℝ) * Real.log (p : ℝ) := by simp
      _ = Real.log ((p : ℝ) ^ (Nat.log p N)) := (Real.log_pow (p : ℝ) (Nat.log p N)).symm
      _ ≤ Real.log (N : ℝ) := by
          apply Real.log_le_log (pow_pos (by exact_mod_cast hp_prime.pos) _)
          exact_mod_cast Nat.pow_log_le_self p (by omega : N ≠ 0)
  have hpf_card : (d.primeFactors.card : ℝ) ≤ (d : ℝ) := by
    have : d.primeFactors.card ≤ d := by
      have hsubd : d.primeFactors ⊆ Finset.Icc 1 d := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hne := (Nat.mem_primeFactors.mp hp).2.2
        exact Finset.mem_Icc.mpr ⟨hpr.one_lt.le, Nat.le_of_dvd (Nat.pos_of_ne_zero hne) (Nat.dvd_of_mem_primeFactors hp)⟩
      calc d.primeFactors.card ≤ (Finset.Icc 1 d).card := Finset.card_le_card hsubd
        _ = d := by simp
    exact_mod_cast this
  have hlogN_nn : 0 ≤ Real.log (N : ℝ) := Real.log_nonneg (by exact_mod_cast hN)
  calc ∑ n ∈ S, ArithmeticFunction.vonMangoldt n
      ≤ ∑ n ∈ T, ArithmeticFunction.vonMangoldt n :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ p ∈ d.primeFactors, ∑ n ∈ (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k),
          ArithmeticFunction.vonMangoldt n :=
        sum_biUnion_le_nonneg d.primeFactors
          (fun p => (Finset.Icc 1 (Nat.log p N)).image (fun k => p ^ k))
          ArithmeticFunction.vonMangoldt (fun _ => ArithmeticFunction.vonMangoldt_nonneg)
    _ ≤ ∑ _p ∈ d.primeFactors, Real.log (N : ℝ) := Finset.sum_le_sum hterm_le
    _ = (d.primeFactors.card : ℝ) * Real.log (N : ℝ) := by rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (d : ℝ) * Real.log (N : ℝ) := mul_le_mul_of_nonneg_right hpf_card hlogN_nn

private lemma imprimitive_psi_diff_le {d N : ℕ} (hd : 1 ≤ d) (hN : 1 ≤ N) [NeZero d]
    (χ : DirichletCharacter ℂ d) :
    ‖(∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
      (∑ n ∈ Finset.Icc 1 N, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ ≤
      (d : ℝ) * Real.log (N : ℝ) := by
  have : NeZero χ.conductor := ⟨by
    intro h0
    have hdvd := χ.conductor_dvd_level
    rw [h0, zero_dvd_iff] at hdvd
    omega⟩
  rw [← Finset.sum_sub_distrib]
  have hdiff_zero : ∀ n ∈ Finset.Icc 1 N, Nat.Coprime n d →
      χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
        χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ) = 0 := by
    intro n _ hcop
    have hchange : χ (n : ZMod d) = χ.primitiveCharacter (n : ZMod χ.conductor) := by
      have hcopZ : IsCoprime (n : ℤ) (d : ℤ) := Nat.isCoprime_iff_coprime.mpr hcop
      have h := DirichletCharacter.changeLevel_eq_cast_of_dvd' (χ := χ.primitiveCharacter)
        χ.conductor_dvd_level hcopZ
      rw [χ.changeLevel_primitiveCharacter] at h
      simpa only [Int.cast_natCast] using h
    rw [hchange, sub_self]
  calc ‖∑ n ∈ Finset.Icc 1 N, (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖
      ≤ ∑ n ∈ Finset.Icc 1 N, ‖χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
          χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        norm_sum_le _ _
    _ = ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d),
          ‖χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) -
            χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl (fun n hn => ?_)
        by_cases hcop : Nat.Coprime n d
        · rw [if_neg (not_not.mpr hcop), hdiff_zero n hn hcop, norm_zero]
        · rw [if_pos hcop]
    _ ≤ ∑ n ∈ (Finset.Icc 1 N).filter (fun n => ¬ Nat.Coprime n d), ArithmeticFunction.vonMangoldt n := by
        refine Finset.sum_le_sum (fun n hn => ?_)
        have hncop : ¬ Nat.Coprime n d := (Finset.mem_filter.mp hn).2
        have hnu : ¬ IsUnit (n : ZMod d) := fun hu => hncop ((ZMod.isUnit_iff_coprime n d).mp hu)
        rw [MulChar.map_nonunit χ hnu, zero_mul, zero_sub, norm_neg, norm_mul,
            Complex.norm_real, Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg]
        have h1 := dirichletChar_norm_le_one χ.primitiveCharacter (n : ZMod χ.conductor)
        nlinarith [ArithmeticFunction.vonMangoldt_nonneg (n := n)]
    _ ≤ (d : ℝ) * Real.log (N : ℝ) := sum_vonMangoldt_not_coprime_le N d hN hd

private lemma psi_ap_orthogonality_le {d r N : ℕ} (hd : 1 ≤ d) [NeZero d] (hrd : Nat.Coprime r d)
    {E : ℝ} (hE : 0 ≤ E)
    (hχ_bound : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
      ‖∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤ E) :
    |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n)| ≤ E := by
  have hur : IsUnit (r : ZMod d) := (ZMod.isUnit_iff_coprime r d).mpr hrd
  have hphi_pos : (0 : ℝ) < (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hphi_ne : (Nat.totient d : ℂ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr (by omega : 0 < d)).ne'
  have hpoint : ∀ n : ℕ,
      ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
        (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ) =
      ((1 : ℂ) / (Nat.totient d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
    intro n
    have horth := DirichletCharacter.sum_char_inv_mul_char_eq (R := ℂ) hur (n : ZMod d)
    have hsplit : ∑ χ : DirichletCharacter ℂ d, χ (r : ZMod d)⁻¹ * χ (n : ZMod d) =
        (1 : DirichletCharacter ℂ d) (r : ZMod d)⁻¹ * (1 : DirichletCharacter ℂ d) (n : ZMod d) +
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * χ (n : ZMod d) :=
      (Finset.add_sum_erase _ _ (Finset.mem_univ 1)).symm
    have h1r : (1 : DirichletCharacter ℂ d) (r : ZMod d)⁻¹ = 1 :=
      MulChar.one_apply ⟨⟨(r : ZMod d)⁻¹, (r : ZMod d),
        by rw [mul_comm]; exact ZMod.mul_inv_of_unit _ hur, ZMod.mul_inv_of_unit _ hur⟩, rfl⟩
    have h1n : (1 : DirichletCharacter ℂ d) (n : ZMod d) = if Nat.Coprime n d then 1 else 0 := by
      by_cases hcop : Nat.Coprime n d
      · rw [if_pos hcop, MulChar.one_apply ((ZMod.isUnit_iff_coprime n d).mpr hcop)]
      · rw [if_neg hcop, MulChar.map_nonunit 1 (fun hu => hcop ((ZMod.isUnit_iff_coprime n d).mp hu))]
    have hmod_iff : (r : ZMod d) = (n : ZMod d) ↔ n ≡ r [MOD d] := by
      rw [eq_comm, ZMod.natCast_eq_natCast_iff]
    rw [hsplit, h1r, one_mul, h1n] at horth
    have hsum_er : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (r : ZMod d)⁻¹ * χ (n : ZMod d) =
        (if n ≡ r [MOD d] then (Nat.totient d : ℂ) else 0) - (if Nat.Coprime n d then 1 else 0) := by
      have : (if (r : ZMod d) = (n : ZMod d) then (Nat.totient d : ℂ) else 0) =
          (if n ≡ r [MOD d] then (Nat.totient d : ℂ) else 0) := by
        simp only [hmod_iff]
      rw [this] at horth
      linear_combination horth
    have hfactor : ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
        χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) =
        (∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * χ (n : ZMod d)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun χ _ => by ring)
    rw [hfactor, hsum_er]
    split_ifs <;> field_simp <;> ring
  have hcast_eq :
      (((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) =
      ((1 : ℂ) / (Nat.totient d : ℂ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
    have hlhs :
        (((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ) =
        ∑ n ∈ Finset.Icc 1 N,
          ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
      rw [Finset.sum_filter, Finset.sum_filter]
      push_cast
      rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl (fun n _ => ?_)
      split_ifs <;> simp <;> ring
    rw [hlhs]
    calc ∑ n ∈ Finset.Icc 1 N,
          ((if n ≡ r [MOD d] then (1 : ℂ) else 0) -
            (if Nat.Coprime n d then (1 : ℂ) / (Nat.totient d : ℂ) else 0)) * (ArithmeticFunction.vonMangoldt n : ℂ)
        = ∑ n ∈ Finset.Icc 1 N, ((1 : ℂ) / (Nat.totient d : ℂ)) *
            ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
              χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) :=
          Finset.sum_congr rfl (fun n _ => hpoint n)
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ n ∈ Finset.Icc 1 N, ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          rw [← Finset.mul_sum]
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            ∑ n ∈ Finset.Icc 1 N, χ (r : ZMod d)⁻¹ * (χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) := by
          rw [Finset.sum_comm]
      _ = ((1 : ℂ) / (Nat.totient d : ℂ)) *
          ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
            χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ) := by
          congr 1
          refine Finset.sum_congr rfl (fun χ _ => (Finset.mul_sum _ _ _).symm)
  have hnorm_eq :
      |(∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n)| =
      ‖(((∑ n ∈ (Finset.Icc 1 N).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ n ∈ (Finset.Icc 1 N).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) : ℝ) : ℂ)‖ :=
    (Complex.norm_real _).symm
  rw [hnorm_eq, hcast_eq, norm_mul, norm_div, norm_one, Complex.norm_natCast]
  have hcard_le : (((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card : ℝ) ≤ (Nat.totient d : ℝ) := by
    have h1 : ((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card ≤
        Fintype.card (DirichletCharacter ℂ d) := Finset.card_erase_le
    have h2 : Fintype.card (DirichletCharacter ℂ d) = Nat.totient d := by
      rw [← Nat.card_eq_fintype_card]
      exact DirichletCharacter.card_eq_totient_of_hasEnoughRootsOfUnity ℂ d
    exact_mod_cast h1.trans_eq h2
  calc (1 / (Nat.totient d : ℝ)) *
        ‖∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
      ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1,
          ‖χ (r : ZMod d)⁻¹ * ∑ n ∈ Finset.Icc 1 N, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ :=
        mul_le_mul_of_nonneg_left (norm_sum_le _ _) (by positivity)
    _ ≤ (1 / (Nat.totient d : ℝ)) *
        ∑ _χ ∈ (Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1, E := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        refine Finset.sum_le_sum (fun χ hχ => ?_)
        rw [norm_mul]
        have h1 := dirichletChar_norm_le_one χ (r : ZMod d)⁻¹
        have h2 := hχ_bound χ (Finset.ne_of_mem_erase hχ)
        exact le_trans (mul_le_mul h1 h2 (norm_nonneg _) (by norm_num)) (by linarith)
    _ = (1 / (Nat.totient d : ℝ)) * ((((Finset.univ : Finset (DirichletCharacter ℂ d)).erase 1).card : ℝ) * E) := by
        rw [Finset.sum_const, nsmul_eq_mul]
    _ ≤ (1 / (Nat.totient d : ℝ)) * ((Nat.totient d : ℝ) * E) := by
        exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hcard_le hE) (by positivity)
    _ = E := by field_simp

private lemma abel_theta_to_pi {K₀ M d r : ℕ} {C : ℝ}
    (hd1 : 1 ≤ d) (hK₀ : 3 ≤ K₀) (hK₀M : K₀ ≤ M) (hC : 0 ≤ C)
    (hDθ : ∀ k ∈ Finset.Icc K₀ M,
      |(∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))| ≤ C * (k : ℝ)) :
    |(((Finset.Icc 1 M).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 M).filter Nat.Prime).card : ℝ)| ≤
      (K₀ : ℝ) + 4 * C * (M : ℝ) / Real.log (K₀ : ℝ) := by
  let Dθ (k : ℕ) : ℝ :=
    (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
    ((1 : ℝ) / (Nat.totient d : ℝ)) * (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))
  let Dπ (k : ℕ) : ℝ :=
    (((Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) -
    ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 k).filter Nat.Prime).card : ℝ)
  let g (k : ℕ) : ℝ := 1 / Real.log (k : ℝ)
  have hlogK₀_gt1 : 1 < Real.log (K₀ : ℝ) := by
    have h3 : (3 : ℝ) ≤ (K₀ : ℝ) := by exact_mod_cast hK₀
    have hlog3 : 1 < Real.log 3 := by
      rw [Real.lt_log_iff_exp_lt (by norm_num)]
      linarith [Real.exp_one_lt_d9]
    exact lt_of_lt_of_le hlog3 (Real.log_le_log (by norm_num) h3)
  have hlogK₀_pos : 0 < Real.log (K₀ : ℝ) := by linarith
  have hDπ_step : ∀ k : ℕ, 3 ≤ k → Dπ k - Dπ (k - 1) = (Dθ k - Dθ (k - 1)) * g k := by
    intro k hk
    have hlogk_pos : 0 < Real.log (k : ℝ) := by
      have h3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      have hlog3 : 1 < Real.log 3 := by
        rw [Real.lt_log_iff_exp_lt (by norm_num)]
        linarith [Real.exp_one_lt_d9]
      linarith [Real.log_le_log (by norm_num) h3]
    have hsplit_sum : ∀ (Q : ℕ → Prop) [DecidablePred Q] (w : ℕ → ℝ),
        (∑ p ∈ (Finset.Icc 1 k).filter Q, w p) - (∑ p ∈ (Finset.Icc 1 (k - 1)).filter Q, w p) =
          if Q k then w k else 0 := by
      intro Q _ w
      have hIcc : (Finset.Icc 1 k).filter Q =
          (if Q k then {k} else ∅) ∪ (Finset.Icc 1 (k - 1)).filter Q := by
        ext p
        simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
        split_ifs with hQk
        · simp only [Finset.mem_singleton]
          constructor
          · rintro ⟨⟨h1, h2⟩, hQp⟩
            by_cases hpk : p = k
            · exact Or.inl hpk
            · exact Or.inr ⟨⟨h1, by omega⟩, hQp⟩
          · rintro (rfl | ⟨⟨h1, h2⟩, hQp⟩)
            · exact ⟨⟨by omega, le_rfl⟩, hQk⟩
            · exact ⟨⟨h1, by omega⟩, hQp⟩
        · simp only [Finset.notMem_empty, false_or]
          constructor
          · rintro ⟨⟨h1, h2⟩, hQp⟩
            have hne : p ≠ k := fun h => hQk (h ▸ hQp)
            exact ⟨⟨h1, by omega⟩, hQp⟩
          · rintro ⟨⟨h1, h2⟩, hQp⟩
            exact ⟨⟨h1, by omega⟩, hQp⟩
      rw [hIcc]
      split_ifs with hQk
      · rw [Finset.sum_union]
        · simp
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_singleton] at hp1
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
          omega
      · simp
    have h1 := hsplit_sum (fun p => p.Prime ∧ p ≡ r [MOD d]) (fun _ => (1 : ℝ))
    have h2 := hsplit_sum Nat.Prime (fun _ => (1 : ℝ))
    have h3 := hsplit_sum (fun p => p.Prime ∧ p ≡ r [MOD d]) (fun p => Real.log (p : ℝ))
    have h4 := hsplit_sum Nat.Prime (fun p => Real.log (p : ℝ))
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one] at h1 h2
    have hDπ_eq : Dπ k - Dπ (k - 1) =
        (if k.Prime ∧ k ≡ r [MOD d] then (1 : ℝ) else 0) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * (if k.Prime then (1 : ℝ) else 0) := by
      dsimp only [Dπ]
      linear_combination h1 - ((1 : ℝ) / (Nat.totient d : ℝ)) * h2
    have hDθ_eq : Dθ k - Dθ (k - 1) =
        (if k.Prime ∧ k ≡ r [MOD d] then Real.log (k : ℝ) else 0) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) * (if k.Prime then Real.log (k : ℝ) else 0) := by
      dsimp only [Dθ]
      linear_combination h3 - ((1 : ℝ) / (Nat.totient d : ℝ)) * h4
    rw [hDπ_eq, hDθ_eq]
    dsimp only [g]
    split_ifs <;> field_simp <;> ring
  have habel : ∀ N : ℕ, K₀ ≤ N →
      Dπ N - Dπ K₀ =
        Dθ N * g N - Dθ K₀ * g K₀ + ∑ k ∈ Finset.Ico K₀ N, Dθ k * (g k - g (k + 1)) := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      simp
    | succ m hm ih =>
      have hstep := hDπ_step (m + 1) (by omega)
      have hsub : m + 1 - 1 = m := by omega
      rw [hsub] at hstep
      have hIco : Finset.Ico K₀ (m + 1) = insert m (Finset.Ico K₀ m) := by
        ext k; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hIco, Finset.sum_insert (by simp only [Finset.mem_Ico]; omega)]
      linarith
  have hDπ_K₀ : |Dπ K₀| ≤ (K₀ : ℝ) := by
    have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
      exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    have hinv_le1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 (by positivity)
    have h1 : (((Finset.Icc 1 K₀).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card : ℝ) ≤ (K₀ : ℝ) := by
      have : ((Finset.Icc 1 K₀).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card ≤ K₀ :=
        (Finset.card_filter_le _ _).trans (by simp)
      exact_mod_cast this
    have h2 : ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 K₀).filter Nat.Prime).card : ℝ) ≤ (K₀ : ℝ) := by
      have hcard : (((Finset.Icc 1 K₀).filter Nat.Prime).card : ℝ) ≤ (K₀ : ℝ) := by
        have : ((Finset.Icc 1 K₀).filter Nat.Prime).card ≤ K₀ :=
          (Finset.card_filter_le _ _).trans (by simp)
        exact_mod_cast this
      exact le_trans (mul_le_mul hinv_le1 hcard (Nat.cast_nonneg _) (by positivity)) (by linarith)
    dsimp only [Dπ]
    rw [abs_le]
    constructor <;> linarith [Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 K₀).filter (fun p => p.Prime ∧ p ≡ r [MOD d])).card,
      mul_nonneg (show (0 : ℝ) ≤ 1 / (Nat.totient d : ℝ) by positivity)
        (Nat.cast_nonneg (α := ℝ) ((Finset.Icc 1 K₀).filter Nat.Prime).card)]
  have hg_mono : ∀ k : ℕ, K₀ ≤ k → 0 ≤ g k - g (k + 1) ∧ (k : ℝ) * (g k - g (k + 1)) ≤ 1 / Real.log (K₀ : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hlogk_ge : Real.log (K₀ : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K₀)) (by exact_mod_cast hk)
    have hlogk_gt1 : 1 < Real.log (k : ℝ) := lt_of_lt_of_le hlogK₀_gt1 hlogk_ge
    have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
    have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log hk_pos (by exact_mod_cast Nat.le_succ k)
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk_pos hlogk_le
    have hdiff_nn : 0 ≤ g k - g (k + 1) := by
      dsimp [g]
      linarith [one_div_le_one_div_of_le hlogk_pos hlogk_le]
    refine ⟨hdiff_nn, ?_⟩
    have hlog_step : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
      have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [this]; field_simp; ring
      linarith
    have heq : (k : ℝ) * (g k - g (k + 1)) =
        ((k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) /
          (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
      dsimp [g]; field_simp
    rw [heq]
    have hnum_le1 : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hk_pos.le
      have hsimp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    have hden_ge : Real.log (K₀ : ℝ) ≤ Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by
      have : 1 ≤ Real.log ((k + 1 : ℕ) : ℝ) := by linarith
      nlinarith
    calc ((k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ))) /
          (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
        ≤ 1 / (Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
          div_le_div_of_nonneg_right hnum_le1 (by positivity)
      _ ≤ 1 / Real.log (K₀ : ℝ) := one_div_le_one_div_of_le hlogK₀_pos hden_ge
  have hbd_M : |Dθ M * g M| ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by
    have hM := hDθ M (Finset.mem_Icc.mpr ⟨hK₀M, le_rfl⟩)
    have hlogM_ge : Real.log (K₀ : ℝ) ≤ Real.log (M : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K₀)) (by exact_mod_cast hK₀M)
    have hgM_nn : 0 ≤ g M := by dsimp [g]; positivity
    rw [abs_mul, abs_of_nonneg hgM_nn]
    calc |Dθ M| * g M ≤ (C * (M : ℝ)) * (1 / Real.log (M : ℝ)) :=
          mul_le_mul_of_nonneg_right hM hgM_nn
      _ ≤ (C * (M : ℝ)) * (1 / Real.log (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_left (one_div_le_one_div_of_le hlogK₀_pos hlogM_ge) (by positivity)
      _ = C * (M : ℝ) / Real.log (K₀ : ℝ) := by ring
  have hbd_K₀ : |Dθ K₀ * g K₀| ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by
    have hK := hDθ K₀ (Finset.mem_Icc.mpr ⟨le_rfl, hK₀M⟩)
    have hgK_nn : 0 ≤ g K₀ := by dsimp [g]; positivity
    rw [abs_mul, abs_of_nonneg hgK_nn]
    calc |Dθ K₀| * g K₀ ≤ (C * (K₀ : ℝ)) * (1 / Real.log (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right hK hgK_nn
      _ ≤ (C * (M : ℝ)) * (1 / Real.log (K₀ : ℝ)) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by exact_mod_cast hK₀M) hC) hgK_nn
      _ = C * (M : ℝ) / Real.log (K₀ : ℝ) := by ring
  have hbd_sum : |∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1))| ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by
    calc |∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1))|
        ≤ ∑ k ∈ Finset.Ico K₀ M, |Dθ k * (g k - g (k + 1))| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _k ∈ Finset.Ico K₀ M, (C / Real.log (K₀ : ℝ)) := by
          refine Finset.sum_le_sum (fun k hk => ?_)
          have hkI := Finset.mem_Ico.mp hk
          have hgm := hg_mono k hkI.1
          rw [abs_mul, abs_of_nonneg hgm.1]
          have hDk := hDθ k (Finset.mem_Icc.mpr ⟨hkI.1, by omega⟩)
          calc |Dθ k| * (g k - g (k + 1))
              ≤ (C * (k : ℝ)) * (g k - g (k + 1)) := mul_le_mul_of_nonneg_right hDk hgm.1
            _ = C * ((k : ℝ) * (g k - g (k + 1))) := by ring
            _ ≤ C * (1 / Real.log (K₀ : ℝ)) := mul_le_mul_of_nonneg_left hgm.2 hC
            _ = C / Real.log (K₀ : ℝ) := by ring
      _ = (((Finset.Ico K₀ M).card : ℕ) : ℝ) * (C / Real.log (K₀ : ℝ)) := by
          rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ (M : ℝ) * (C / Real.log (K₀ : ℝ)) := by
          apply mul_le_mul_of_nonneg_right _ (by positivity)
          have : (Finset.Ico K₀ M).card ≤ M := by simp only [Nat.card_Ico]; omega
          exact_mod_cast this
      _ = C * (M : ℝ) / Real.log (K₀ : ℝ) := by ring
  have hM_eq : Dπ M = Dπ K₀ + (Dθ M * g M - Dθ K₀ * g K₀ + ∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1))) := by
    linarith [habel M hK₀M]
  change |Dπ M| ≤ (K₀ : ℝ) + 4 * C * (M : ℝ) / Real.log (K₀ : ℝ)
  rw [hM_eq]
  have htri1 := abs_add_le (Dπ K₀) (Dθ M * g M - Dθ K₀ * g K₀ + ∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1)))
  have htri2 := abs_add_le (Dθ M * g M - Dθ K₀ * g K₀) (∑ k ∈ Finset.Ico K₀ M, Dθ k * (g k - g (k + 1)))
  have htri3 := abs_sub (Dθ M * g M) (Dθ K₀ * g K₀)
  have hCnn : 0 ≤ C * (M : ℝ) / Real.log (K₀ : ℝ) := by positivity
  have h4eq : 4 * C * (M : ℝ) / Real.log (K₀ : ℝ) = 4 * (C * (M : ℝ) / Real.log (K₀ : ℝ)) := by ring
  linarith

end Helpers

private theorem prime_ap_sw_of_primitive : PrimitiveSW → ProperPP → PrimeAPSW := by
  intro h1 h2 A B
  set A₁ : ℕ := A + 4
  set B₁ : ℕ := B + 1
  obtain ⟨Y₁, hY₁⟩ := Filter.eventually_atTop.mp (h1 A₁ B₁)
  have hev_half : ∀ᶠ Y : ℝ in atTop,
      Y ^ ((1 : ℝ) / 2) ≤ Y / Real.log Y ^ (A + 2) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (2 * (A + 2 : ℝ)) by positivity)
    have hbound := hlo.bound (show (0 : ℝ) < 1 by norm_num)
    filter_upwards [hbound, eventually_gt_atTop (1 : ℝ)] with Y hY hY1
    have hlog_pos : 0 < Real.log Y := Real.log_pos hY1
    rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _), one_mul] at hY
    have hpow : Real.log Y ^ (A + 2) ≤ Y ^ ((1 : ℝ) / 2) := by
      calc Real.log Y ^ (A + 2) ≤ (Y ^ ((1 : ℝ) / (2 * (A + 2 : ℝ)))) ^ (A + 2) :=
            pow_le_pow_left₀ hlog_pos.le hY (A + 2)
        _ = Y ^ ((1 : ℝ) / 2) := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Y)]
            congr 1
            have hA2 : ((A + 2 : ℕ) : ℝ) ≠ 0 := by positivity
            push_cast; field_simp
    rw [le_div_iff₀ (pow_pos hlog_pos _)]
    calc Y ^ ((1 : ℝ) / 2) * Real.log Y ^ (A + 2)
        ≤ Y ^ ((1 : ℝ) / 2) * Y ^ ((1 : ℝ) / 2) :=
          mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg (by linarith) _)
      _ = Y := by rw [← Real.rpow_add (by linarith : 0 < Y)]; norm_num
  have hev_sqrt_small : ∀ᶠ Y : ℝ in atTop,
      ∀ N : ℕ, Y ^ ((1 : ℝ) / 2) - 1 ≤ (N : ℝ) →
        16 * Real.sqrt (N : ℝ) * Real.log (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ A₁ ∧
        2 * Real.log (N : ℝ) ^ B₁ * Real.log (N : ℝ) ≤ (N : ℝ) / Real.log (N : ℝ) ^ A₁ := by
    have hlo1 := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / (4 * (A₁ + B₁ + 2 : ℝ)) by positivity)
    have hbound1 := hlo1.bound (show (0 : ℝ) < 1 by norm_num)
    have hev_t : ∀ᶠ t : ℝ in atTop,
        16 * Real.sqrt t * Real.log t ≤ t / Real.log t ^ A₁ ∧
        2 * Real.log t ^ B₁ * Real.log t ≤ t / Real.log t ^ A₁ := by
      filter_upwards [hbound1, eventually_ge_atTop (16 ^ 4 : ℝ)] with t ht ht16
      have ht_pos : 0 < t := by linarith
      have ht1 : 1 < t := by linarith
      have hlog_pos : 0 < Real.log t := Real.log_pos ht1
      rw [Real.norm_of_nonneg hlog_pos.le, Real.norm_of_nonneg (Real.rpow_nonneg ht_pos.le _), one_mul] at ht
      have hpow_le : Real.log t ^ (A₁ + B₁ + 1) ≤ t ^ ((1 : ℝ) / 4) := by
        have h1 : Real.log t ^ (A₁ + B₁ + 1) ≤ (t ^ ((1 : ℝ) / (4 * (A₁ + B₁ + 2 : ℝ)))) ^ (A₁ + B₁ + 1) :=
          pow_le_pow_left₀ hlog_pos.le ht _
        have h2 : (t ^ ((1 : ℝ) / (4 * (A₁ + B₁ + 2 : ℝ)))) ^ (A₁ + B₁ + 1) ≤ t ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul ht_pos.le]
          apply Real.rpow_le_rpow_of_exponent_le ht1.le
          have hden : (0 : ℝ) < 4 * (A₁ + B₁ + 2 : ℝ) := by positivity
          rw [one_div_mul_eq_div, div_le_div_iff₀ hden (by norm_num)]
          push_cast; linarith
        exact le_trans h1 h2
      have h16_le : (16 : ℝ) ≤ t ^ ((1 : ℝ) / 4) := by
        calc (16 : ℝ) = ((16 ^ 4 : ℝ)) ^ ((1 : ℝ) / 4) := by
              rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
          _ ≤ t ^ ((1 : ℝ) / 4) := Real.rpow_le_rpow (by norm_num) ht16 (by norm_num)
      have hlog_ge1 : 1 ≤ Real.log t := by
        have : Real.exp 1 ≤ t := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) ht16
        have := Real.log_le_log (Real.exp_pos 1) this
        rwa [Real.log_exp] at this
      have hA1_le : Real.log t ^ (A₁ + 1) ≤ t ^ ((1 : ℝ) / 4) :=
        le_trans (pow_le_pow_right₀ hlog_ge1 (by omega)) hpow_le
      have hAB1_le : Real.log t ^ (A₁ + B₁ + 1) ≤ t ^ ((1 : ℝ) / 4) := hpow_le
      have hsqrt_eq : Real.sqrt t = t ^ ((1 : ℝ) / 2) := Real.sqrt_eq_rpow t
      have ht_split : t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) = t := by
        rw [← Real.rpow_add ht_pos, ← Real.rpow_add ht_pos]; norm_num
      constructor
      · rw [le_div_iff₀ (pow_pos hlog_pos _), hsqrt_eq]
        have heq : 16 * t ^ ((1 : ℝ) / 2) * Real.log t * Real.log t ^ A₁ =
            16 * Real.log t ^ (A₁ + 1) * t ^ ((1 : ℝ) / 2) := by
          rw [pow_succ]; ring
        rw [heq]
        calc 16 * Real.log t ^ (A₁ + 1) * t ^ ((1 : ℝ) / 2)
            ≤ t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) := by
              have hm1 := mul_le_mul h16_le hA1_le (pow_nonneg hlog_pos.le _) (Real.rpow_nonneg ht_pos.le _)
              exact mul_le_mul_of_nonneg_right hm1 (Real.rpow_nonneg ht_pos.le _)
          _ = t := ht_split
      · rw [le_div_iff₀ (pow_pos hlog_pos _)]
        have heq : 2 * Real.log t ^ B₁ * Real.log t * Real.log t ^ A₁ =
            2 * Real.log t ^ (A₁ + B₁ + 1) := by
          rw [pow_succ, pow_add]; ring
        rw [heq]
        have h2_le : (2 : ℝ) ≤ t ^ ((1 : ℝ) / 4) := le_trans (by norm_num) h16_le
        have ht12_ge1 : (1 : ℝ) ≤ t ^ ((1 : ℝ) / 2) := Real.one_le_rpow ht1.le (by norm_num)
        calc 2 * Real.log t ^ (A₁ + B₁ + 1)
            ≤ t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) :=
              mul_le_mul h2_le hAB1_le (pow_nonneg hlog_pos.le _) (Real.rpow_nonneg ht_pos.le _)
          _ ≤ t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 4) * t ^ ((1 : ℝ) / 2) :=
              le_mul_of_one_le_right (by positivity) ht12_ge1
          _ = t := ht_split
    obtain ⟨T₀, hT₀⟩ := Filter.eventually_atTop.mp hev_t
    have htend : Tendsto (fun Y : ℝ => Y ^ ((1 : ℝ) / 2) - 1) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    filter_upwards [htend.eventually (eventually_ge_atTop T₀)] with Y hY N hN
    exact hT₀ (N : ℝ) (le_trans hY hN)
  have hev_K0_big : ∀ᶠ Y : ℝ in atTop,
      max Y₁ 16 ≤ Y ^ ((1 : ℝ) / 2) - 1 ∧
      (1 / 4 : ℝ) * Real.log Y ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) ∧
      (4 : ℝ) ^ B ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) ∧
      4 ≤ Real.log Y ^ 2 ∧
      24 * (4 : ℝ) ^ (A₁ + 1) ≤ Real.log Y ^ 5 := by
    have htend_s : Tendsto (fun Y : ℝ => Y ^ ((1 : ℝ) / 2) - 1) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).atTop_add tendsto_const_nhds
    have htend_ls : Tendsto (fun Y : ℝ => Real.log (Y ^ ((1 : ℝ) / 2) - 1)) atTop atTop :=
      Real.tendsto_log_atTop.comp htend_s
    filter_upwards [htend_s.eventually (eventually_ge_atTop (max Y₁ 16)),
      htend_ls.eventually (eventually_ge_atTop ((4 : ℝ) ^ B)),
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max 4 (24 * (4 : ℝ) ^ (A₁ + 1)))),
      eventually_ge_atTop (16 : ℝ)] with Y hY_s hY_ls hY_log hY16
    have hY_pos : 0 < Y := by linarith
    have hsqrt_ge4 : 4 ≤ Y ^ ((1 : ℝ) / 2) := by
      calc (4 : ℝ) = (16 : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [show (16 : ℝ) = (4 : ℝ) ^ 2 by norm_num, ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
        _ ≤ Y ^ ((1 : ℝ) / 2) := Real.rpow_le_rpow (by norm_num) hY16 (by norm_num)
    have hhalf_s : (1 / 2 : ℝ) * Y ^ ((1 : ℝ) / 2) ≤ Y ^ ((1 : ℝ) / 2) - 1 := by linarith
    have hquarter_log : (1 / 4 : ℝ) * Real.log Y ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) := by
      have h1 : Real.log ((1 / 2 : ℝ) * Y ^ ((1 : ℝ) / 2)) ≤ Real.log (Y ^ ((1 : ℝ) / 2) - 1) :=
        Real.log_le_log (by positivity) hhalf_s
      rw [Real.log_mul (by norm_num) (Real.rpow_pos_of_pos hY_pos _).ne', Real.log_rpow hY_pos] at h1
      have hlog_half : -(1 : ℝ) ≤ Real.log (1 / 2 : ℝ) := by
        rw [one_div, Real.log_inv]
        have hlog2 : Real.log 2 < 1 := by
          rw [Real.log_lt_iff_lt_exp (by norm_num)]; linarith [Real.exp_one_gt_d9]
        linarith
      have hlogY_ge4 : 4 ≤ Real.log Y := le_trans (le_max_left _ _) hY_log
      linarith
    have hlogY_ge4 : 4 ≤ Real.log Y := le_trans (le_max_left _ _) hY_log
    have hlogY_ge12 : 24 * (4 : ℝ) ^ (A₁ + 1) ≤ Real.log Y := le_trans (le_max_right _ _) hY_log
    have hpow5 : Real.log Y ≤ Real.log Y ^ 5 := by
      have := pow_le_pow_right₀ (by linarith : (1 : ℝ) ≤ Real.log Y) (by norm_num : 1 ≤ 5)
      simpa using this
    refine ⟨hY_s, hquarter_log, hY_ls, by nlinarith, by linarith⟩
  filter_upwards [hev_half, hev_sqrt_small, hev_K0_big, eventually_ge_atTop (16 : ℝ)] with
    Y hhalf hsqrt hbig hY16
  have hY_pos : 0 < Y := by linarith
  have hlogY_pos : 0 < Real.log Y := Real.log_pos (by linarith)
  set K₀ : ℕ := ⌊Y / Real.log Y ^ (A + 2)⌋₊
  set M : ℕ := ⌊Y⌋₊
  have hK₀_ge_s : Y ^ ((1 : ℝ) / 2) - 1 ≤ (K₀ : ℝ) := by
    have := Nat.lt_floor_add_one (Y / Real.log Y ^ (A + 2))
    linarith
  have hK₀_ge3 : 3 ≤ K₀ := by
    have : (16 : ℝ) ≤ (K₀ : ℝ) := le_trans (le_trans (le_max_right Y₁ 16) hbig.1) hK₀_ge_s
    have : 16 ≤ K₀ := by exact_mod_cast this
    omega
  have hK₀_le_M : K₀ ≤ M := by
    apply Nat.floor_mono
    apply div_le_self hY_pos.le
    have hlogY_ge1 : 1 ≤ Real.log Y := by
      have : Real.exp 1 ≤ Y := le_trans (le_trans Real.exp_one_lt_d9.le (by norm_num)) hY16
      have := Real.log_le_log (Real.exp_pos 1) this
      rwa [Real.log_exp] at this
    exact one_le_pow₀ hlogY_ge1
  have hlogK₀_ge : (1 / 4 : ℝ) * Real.log Y ≤ Real.log (K₀ : ℝ) :=
    le_trans hbig.2.1 (Real.log_le_log (by linarith [le_max_right Y₁ 16, hbig.1]) hK₀_ge_s)
  have hlogK₀_pos : 0 < Real.log (K₀ : ℝ) := by linarith
  intro d r hd1 hd_le hrd
  have : NeZero d := ⟨by omega⟩
  -- Establish |D_theta(k)| <= (3 / (log K₀)^A₁) * k for all k in [K₀, M]
  have hDθ : ∀ k ∈ Finset.Icc K₀ M,
      |(∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
        ((1 : ℝ) / (Nat.totient d : ℝ)) *
          (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))| ≤
        (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) := by
    intro k hk
    have hkI := Finset.mem_Icc.mp hk
    have hk_ge_s : Y ^ ((1 : ℝ) / 2) - 1 ≤ (k : ℝ) := le_trans hK₀_ge_s (by exact_mod_cast hkI.1)
    have hk_ge_Y1 : Y₁ ≤ (k : ℝ) := le_trans (le_trans (le_max_left Y₁ 16) hbig.1) hk_ge_s
    have hk2 : 2 ≤ k := by omega
    have hlogk_ge_K₀ : Real.log (K₀ : ℝ) ≤ Real.log (k : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < K₀)) (by exact_mod_cast hkI.1)
    have hlogk_pos : 0 < Real.log (k : ℝ) := lt_of_lt_of_le hlogK₀_pos hlogk_ge_K₀
    have hd_le_k : (d : ℝ) ≤ Real.log (k : ℝ) ^ B₁ := by
      have h4_le : (4 : ℝ) ^ B ≤ Real.log (k : ℝ) :=
        le_trans hbig.2.2.1 (Real.log_le_log (by linarith [le_max_right Y₁ 16, hbig.1]) hk_ge_s)
      calc (d : ℝ) ≤ Real.log Y ^ B := hd_le
        _ ≤ (4 * Real.log (k : ℝ)) ^ B := pow_le_pow_left₀ hlogY_pos.le (by linarith) B
        _ = (4 : ℝ) ^ B * Real.log (k : ℝ) ^ B := mul_pow _ _ _
        _ ≤ Real.log (k : ℝ) * Real.log (k : ℝ) ^ B :=
            mul_le_mul_of_nonneg_right h4_le (pow_nonneg hlogk_pos.le _)
        _ = Real.log (k : ℝ) ^ B₁ := by dsimp [B₁]; rw [pow_succ]; ring
    have hχ_bound : ∀ χ : DirichletCharacter ℂ d, χ ≠ 1 →
        ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
          2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by
      intro χ hχ1
      have hq_dvd : χ.conductor ∣ d := χ.conductor_dvd_level
      have hq_pos : 0 < χ.conductor := Nat.pos_of_dvd_of_pos hq_dvd (by omega)
      have : NeZero χ.conductor := ⟨hq_pos.ne'⟩
      have hq_gt1 : 1 < χ.conductor := by
        by_contra hle
        have hq1 : χ.conductor = 1 := by omega
        exact hχ1 (DirichletCharacter.eq_one_iff_conductor_eq_one.mpr hq1)
      have hq_le : (χ.conductor : ℝ) ≤ Real.log (k : ℝ) ^ B₁ :=
        le_trans (by exact_mod_cast Nat.le_of_dvd (by omega) hq_dvd) hd_le_k
      have hprim_is : χ.primitiveCharacter.IsPrimitive := by
        rw [DirichletCharacter.isPrimitive_def,
            ← DirichletCharacter.conductor_changeLevel χ.primitiveCharacter χ.conductor_dvd_level,
            χ.changeLevel_primitiveCharacter]
      have hprim_bd := hY₁ (k : ℝ) hk_ge_Y1 χ.conductor inferInstance hq_gt1 hq_le
        χ.primitiveCharacter hprim_is
      rw [Nat.floor_natCast] at hprim_bd
      have himp_bd := imprimitive_psi_diff_le hd1 (by omega : 1 ≤ k) χ
      have hsmall := (hsqrt k hk_ge_s).2
      have hd_log_le : (d : ℝ) * Real.log (k : ℝ) ≤ (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by
        have h1 : (d : ℝ) * Real.log (k : ℝ) ≤ Real.log (k : ℝ) ^ B₁ * Real.log (k : ℝ) :=
          mul_le_mul_of_nonneg_right hd_le_k hlogk_pos.le
        have hnn : 0 ≤ Real.log (k : ℝ) ^ B₁ * Real.log (k : ℝ) :=
          mul_nonneg (pow_nonneg hlogk_pos.le _) hlogk_pos.le
        linarith
      have htri : ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ ≤
          ‖(∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
            (∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ +
          ‖∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ)‖ := by
        calc ‖∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)‖
            = ‖((∑ n ∈ Finset.Icc 1 k, χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) -
                (∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))) +
              (∑ n ∈ Finset.Icc 1 k, χ.primitiveCharacter (n : ZMod χ.conductor) * (ArithmeticFunction.vonMangoldt n : ℂ))‖ := by
                congr 1; ring
          _ ≤ _ := norm_add_le _ _
      have heq2 : (k : ℝ) / Real.log (k : ℝ) ^ A₁ + (k : ℝ) / Real.log (k : ℝ) ^ A₁ =
          2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by ring
      linarith
    have hpsi_ap := psi_ap_orthogonality_le (N := k) hd1 hrd (by positivity) hχ_bound
    -- Convert psi to theta on both terms via H2 and sum_vonMangoldt_not_coprime_le
    have hsplit_ψ_θ : ∀ (Q : ℕ → Prop) [DecidablePred Q],
        (∑ n ∈ (Finset.Icc 1 k).filter Q, ArithmeticFunction.vonMangoldt n) -
          (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p), Real.log (p : ℝ)) =
        ∑ n ∈ (Finset.Icc 1 k).filter (fun n => Q n ∧ ¬ n.Prime), ArithmeticFunction.vonMangoldt n := by
      intro Q _
      have hunion : (Finset.Icc 1 k).filter Q =
          (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p) ∪
          (Finset.Icc 1 k).filter (fun n => Q n ∧ ¬ n.Prime) := by
        ext n; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p))
          ((Finset.Icc 1 k).filter (fun n => Q n ∧ ¬ n.Prime)) := by
        rw [Finset.disjoint_left]; intro n h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.1
      have hpr_eq : ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p), ArithmeticFunction.vonMangoldt p =
          ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Q p), Real.log (p : ℝ) :=
        Finset.sum_congr rfl (fun p hp => ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1)
      rw [hunion, Finset.sum_union hdisj, hpr_eq]
      ring
    have hpp_bd := h2 k hk2
    have herr1 : |(∑ n ∈ (Finset.Icc 1 k).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ))| ≤
        4 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
      rw [hsplit_ψ_θ (fun n => n ≡ r [MOD d]),
          abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
      have hsub : (Finset.Icc 1 k).filter (fun n => n ≡ r [MOD d] ∧ ¬ n.Prime) ⊆
          (Finset.Icc 1 k).filter (fun n => ¬ n.Prime) := by
        intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) hpp_bd
    have herr2 : |(∑ n ∈ (Finset.Icc 1 k).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n) -
        (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d), Real.log (p : ℝ))| ≤
        4 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
      rw [hsplit_ψ_θ (fun n => Nat.Coprime n d),
          abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
      have hsub : (Finset.Icc 1 k).filter (fun n => Nat.Coprime n d ∧ ¬ n.Prime) ⊆
          (Finset.Icc 1 k).filter (fun n => ¬ n.Prime) := by
        intro n hn; simp only [Finset.mem_filter] at hn ⊢; exact ⟨hn.1, hn.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg)) hpp_bd
    have herr3 : |(∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)) -
        (∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d), Real.log (p : ℝ))| ≤
        (d : ℝ) * Real.log (k : ℝ) := by
      have hunion : (Finset.Icc 1 k).filter Nat.Prime =
          (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d) ∪
          (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d) := by
        ext p; simp only [Finset.mem_union, Finset.mem_filter]; tauto
      have hdisj : Disjoint ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d))
          ((Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d)) := by
        rw [Finset.disjoint_left]; intro p h1 h2; simp only [Finset.mem_filter] at h1 h2; exact h2.2.2 h1.2.2
      rw [hunion, Finset.sum_union hdisj, add_sub_cancel_left]
      have hconv : ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d), Real.log (p : ℝ) =
          ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d), ArithmeticFunction.vonMangoldt p :=
        Finset.sum_congr rfl (fun p hp => (ArithmeticFunction.vonMangoldt_apply_prime (Finset.mem_filter.mp hp).2.1).symm)
      rw [hconv, abs_of_nonneg (Finset.sum_nonneg (fun _ _ => ArithmeticFunction.vonMangoldt_nonneg))]
      have hsub : (Finset.Icc 1 k).filter (fun p => p.Prime ∧ ¬ Nat.Coprime p d) ⊆
          (Finset.Icc 1 k).filter (fun p => ¬ Nat.Coprime p d) := by
        intro p hp; simp only [Finset.mem_filter] at hp ⊢; exact ⟨hp.1, hp.2.2⟩
      exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg))
        (sum_vonMangoldt_not_coprime_le k d (by omega) hd1)
    have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
    have hinv_le1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 (by positivity)
    have hinv_nn : (0 : ℝ) ≤ (1 : ℝ) / (Nat.totient d : ℝ) := by positivity
    have hcomb :
        |(∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) * (∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ))| ≤
        2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + 8 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) + (d : ℝ) * Real.log (k : ℝ) := by
      set θ_r := ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ p ≡ r [MOD d]), Real.log (p : ℝ)
      set θ_all := ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)
      set θ_cop := ∑ p ∈ (Finset.Icc 1 k).filter (fun p => p.Prime ∧ Nat.Coprime p d), Real.log (p : ℝ)
      set ψ_r := ∑ n ∈ (Finset.Icc 1 k).filter (fun n => n ≡ r [MOD d]), ArithmeticFunction.vonMangoldt n
      set ψ_cop := ∑ n ∈ (Finset.Icc 1 k).filter (fun n => Nat.Coprime n d), ArithmeticFunction.vonMangoldt n
      set φ := (1 : ℝ) / (Nat.totient d : ℝ)
      have hid : θ_r - φ * θ_all = (ψ_r - φ * ψ_cop) - (ψ_r - θ_r) + φ * (ψ_cop - θ_cop) - φ * (θ_all - θ_cop) := by
        ring
      rw [hid]
      have ha1 := abs_sub ((ψ_r - φ * ψ_cop) - (ψ_r - θ_r) + φ * (ψ_cop - θ_cop)) (φ * (θ_all - θ_cop))
      have ha2 := abs_add_le ((ψ_r - φ * ψ_cop) - (ψ_r - θ_r)) (φ * (ψ_cop - θ_cop))
      have ha3 := abs_sub (ψ_r - φ * ψ_cop) (ψ_r - θ_r)
      have hm2 : |φ * (ψ_cop - θ_cop)| ≤ 4 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) := by
        rw [abs_mul, abs_of_nonneg hinv_nn]
        exact le_trans (mul_le_mul hinv_le1 herr2 (abs_nonneg _) (by positivity)) (by linarith)
      have hm3 : |φ * (θ_all - θ_cop)| ≤ (d : ℝ) * Real.log (k : ℝ) := by
        rw [abs_mul, abs_of_nonneg hinv_nn]
        exact le_trans (mul_le_mul hinv_le1 herr3 (abs_nonneg _) (by positivity)) (by linarith)
      linarith
    have hsm1 := (hsqrt k hk_ge_s).1
    have hsm2 := (hsqrt k hk_ge_s).2
    have hd_log_le : (d : ℝ) * Real.log (k : ℝ) ≤ (1 / 2 : ℝ) * ((k : ℝ) / Real.log (k : ℝ) ^ A₁) := by
      have h1 : (d : ℝ) * Real.log (k : ℝ) ≤ Real.log (k : ℝ) ^ B₁ * Real.log (k : ℝ) :=
        mul_le_mul_of_nonneg_right hd_le_k hlogk_pos.le
      linarith
    have h3k : 2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + 8 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) +
        (d : ℝ) * Real.log (k : ℝ) ≤ (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) := by
      have hsum3 : 2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + 8 * Real.sqrt (k : ℝ) * Real.log (k : ℝ) +
          (d : ℝ) * Real.log (k : ℝ) ≤ 3 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by
        have hring1 : 2 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ + (1 / 2 : ℝ) * ((k : ℝ) / Real.log (k : ℝ) ^ A₁) +
            (1 / 2 : ℝ) * ((k : ℝ) / Real.log (k : ℝ) ^ A₁) = 3 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ := by ring
        linarith
      have hmono : 3 * (k : ℝ) / Real.log (k : ℝ) ^ A₁ ≤ (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) := by
        rw [show (3 / Real.log (K₀ : ℝ) ^ A₁) * (k : ℝ) = 3 * (k : ℝ) / Real.log (K₀ : ℝ) ^ A₁ by ring]
        exact div_le_div_of_nonneg_left (by positivity) (pow_pos hlogK₀_pos _)
          (pow_le_pow_left₀ hlogK₀_pos.le hlogk_ge_K₀ A₁)
      exact le_trans hsum3 hmono
    exact le_trans hcomb h3k
  have hpi := abel_theta_to_pi hd1 hK₀_ge3 hK₀_le_M (by positivity) hDθ
  have hK₀_le_Y : (K₀ : ℝ) ≤ Y / (4 * Real.log Y ^ A) := by
    have hfl : (K₀ : ℝ) ≤ Y / Real.log Y ^ (A + 2) := Nat.floor_le (by positivity)
    have hpow : Real.log Y ^ (A + 2) = Real.log Y ^ A * Real.log Y ^ 2 := pow_add _ _ _
    rw [hpow] at hfl
    have h4 : 4 * Real.log Y ^ A ≤ Real.log Y ^ A * Real.log Y ^ 2 := by
      have := hbig.2.2.2.1
      nlinarith [pow_pos hlogY_pos A]
    exact le_trans hfl (div_le_div_of_nonneg_left hY_pos.le (by positivity) h4)
  have hM_le_Y : (M : ℝ) ≤ Y := Nat.floor_le hY_pos.le
  have h2nd_le : 4 * (3 / Real.log (K₀ : ℝ) ^ A₁) * (M : ℝ) / Real.log (K₀ : ℝ) ≤
      Y / (2 * Real.log Y ^ A) := by
    have hrew : 4 * (3 / Real.log (K₀ : ℝ) ^ A₁) * (M : ℝ) / Real.log (K₀ : ℝ) =
        12 * (M : ℝ) / Real.log (K₀ : ℝ) ^ (A₁ + 1) := by
      rw [pow_succ]; field_simp; ring
    rw [hrew]
    have hpow_K₀ : Real.log Y ^ (A₁ + 1) / (4 : ℝ) ^ (A₁ + 1) ≤ Real.log (K₀ : ℝ) ^ (A₁ + 1) := by
      have h1 : (Real.log Y / 4) ^ (A₁ + 1) ≤ Real.log (K₀ : ℝ) ^ (A₁ + 1) :=
        pow_le_pow_left₀ (by positivity) (by linarith) (A₁ + 1)
      rwa [div_pow] at h1
    have hstep1 : 12 * (M : ℝ) / Real.log (K₀ : ℝ) ^ (A₁ + 1) ≤
        12 * (4 : ℝ) ^ (A₁ + 1) * Y / Real.log Y ^ (A₁ + 1) := by
      calc 12 * (M : ℝ) / Real.log (K₀ : ℝ) ^ (A₁ + 1)
          ≤ 12 * Y / Real.log (K₀ : ℝ) ^ (A₁ + 1) :=
            div_le_div_of_nonneg_right (by linarith) (pow_nonneg hlogK₀_pos.le _)
        _ ≤ 12 * Y / (Real.log Y ^ (A₁ + 1) / (4 : ℝ) ^ (A₁ + 1)) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_K₀
        _ = 12 * (4 : ℝ) ^ (A₁ + 1) * Y / Real.log Y ^ (A₁ + 1) := by field_simp
    have hstep2 : 12 * (4 : ℝ) ^ (A₁ + 1) * Y / Real.log Y ^ (A₁ + 1) ≤ Y / (2 * Real.log Y ^ A) := by
      have hpowA5 : Real.log Y ^ (A₁ + 1) = Real.log Y ^ A * Real.log Y ^ 5 := by
        dsimp [A₁]; rw [← pow_add]
      rw [hpowA5, div_le_div_iff₀ (by positivity) (by positivity)]
      have h24 := hbig.2.2.2.2
      have hstep_y : 24 * (4 : ℝ) ^ (A₁ + 1) * (Y * Real.log Y ^ A) ≤
          Real.log Y ^ 5 * (Y * Real.log Y ^ A) :=
        mul_le_mul_of_nonneg_right h24 (mul_nonneg hY_pos.le (pow_nonneg hlogY_pos.le A))
      linarith only [hstep_y]
    exact le_trans hstep1 hstep2
  have hsum : Y / (4 * Real.log Y ^ A) + Y / (2 * Real.log Y ^ A) ≤ Y / Real.log Y ^ A := by
    have hnn : 0 ≤ Y / Real.log Y ^ A := by positivity
    have h1 : Y / (4 * Real.log Y ^ A) = (1 / 4 : ℝ) * (Y / Real.log Y ^ A) := by ring
    have h2 : Y / (2 * Real.log Y ^ A) = (1 / 2 : ℝ) * (Y / Real.log Y ^ A) := by ring
    rw [h1, h2]; linarith
  exact le_trans hpi (by linarith)

end SubDirichletSW

namespace SubRankin
section Helpers

private lemma log_three_gt_one : (1 : ℝ) < Real.log 3 := by
  rw [Real.lt_log_iff_exp_lt (by norm_num)]
  linarith [Real.exp_one_lt_d9]

private lemma log_four_lt : Real.log 4 < (7 / 5 : ℝ) := by
  have h4 : (4 : ℝ) < Real.exp (7 / 5 : ℝ) := by
    have he : (2.7182818283 : ℝ) < Real.exp 1 := Real.exp_one_gt_d9
    have hpow : (4 : ℝ) ^ 5 < (Real.exp 1) ^ 7 := by
      have h1 : (2.7182818283 : ℝ) ^ 7 < (Real.exp 1) ^ 7 :=
        pow_lt_pow_left₀ he (by norm_num) (by norm_num)
      norm_num at h1 ⊢
      linarith
    have hexp7 : (Real.exp (7 / 5 : ℝ)) ^ 5 = (Real.exp 1) ^ 7 := by
      rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
      congr 1; ring
    rw [← hexp7] at hpow
    by_contra hle
    push Not at hle
    have := pow_le_pow_left₀ (Real.exp_pos _).le hle 5
    linarith
  rwa [Real.log_lt_iff_lt_exp (by norm_num)]

private lemma chebyshev_theta_le (n : ℕ) :
    ∑ p ∈ (Finset.Icc 1 n).filter Nat.Prime, Real.log (p : ℝ) ≤ (n : ℝ) * Real.log 4 := by
  have hfilt : (Finset.Icc 1 n).filter Nat.Prime = (Finset.range (n + 1)).filter Nat.Prime := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_range]
    constructor
    · rintro ⟨⟨_, hpn⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hpn, hp⟩; exact ⟨⟨hp.one_lt.le, by omega⟩, hp⟩
  have hprod_pos : ∀ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ) ≠ 0 := by
    intro p hp
    exact_mod_cast (Finset.mem_filter.mp hp).2.ne_zero
  rw [← Real.log_prod hprod_pos]
  have hprim : (∏ p ∈ (Finset.Icc 1 n).filter Nat.Prime, (p : ℝ)) = ((primorial n : ℕ) : ℝ) := by
    rw [hfilt, primorial, Nat.cast_prod]
  rw [hprim]
  have hle : ((primorial n : ℕ) : ℝ) ≤ (4 : ℝ) ^ n := by
    exact_mod_cast primorial_le_four_pow n
  have hpos : (0 : ℝ) < ((primorial n : ℕ) : ℝ) := by
    exact_mod_cast primorial_pos n
  calc Real.log ((primorial n : ℕ) : ℝ)
      ≤ Real.log ((4 : ℝ) ^ n) := Real.log_le_log hpos hle
    _ = (n : ℝ) * Real.log 4 := Real.log_pow 4 n

private lemma abel_step_le (k : ℕ) (hk : 3 ≤ k) :
    let f (m : ℕ) : ℝ := (1 : ℝ) / ((m : ℝ) * Real.log (m : ℝ))
    0 ≤ f k - f (k + 1) ∧ (k : ℝ) * (f k - f (k + 1)) ≤ 2 * f k := by
  intro f
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
  have h3k : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk_gt1 : 1 < Real.log (k : ℝ) := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3k)
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith
  have hk_le_k1 : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.le_succ k)
  have hlogk_le : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) := Real.log_le_log hk_pos hk_le_k1
  have hlogk1_gt1 : 1 < Real.log ((k + 1 : ℕ) : ℝ) := lt_of_lt_of_le hlogk_gt1 hlogk_le
  have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) := by linarith
  have hmono : (k : ℝ) * Real.log (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) :=
    mul_le_mul hk_le_k1 hlogk_le hlogk_pos.le hk1_pos.le
  have hf_le : f (k + 1) ≤ f k := one_div_le_one_div_of_le (mul_pos hk_pos hlogk_pos) hmono
  refine ⟨by linarith, ?_⟩
  have hlog_diff : Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ 1 / (k : ℝ) := by
    rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
    have h1 := Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    have hcast : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = 1 / (k : ℝ) := by
      have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
      rw [this]; field_simp; ring
    linarith
  have hnum : ((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ) ≤
      2 * Real.log ((k + 1 : ℕ) : ℝ) := by
    have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
    have hmul : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_diff hk_pos.le
      have hsimp : (k : ℝ) * (1 / (k : ℝ)) = 1 := by field_simp
      linarith
    nlinarith
  have hdiff_eq : (k : ℝ) * (f k - f (k + 1)) =
      (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) := by
    dsimp [f]
    field_simp
  rw [hdiff_eq]
  have hden1 : 0 < ((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) := by positivity
  calc (((k + 1 : ℕ) : ℝ) * Real.log ((k + 1 : ℕ) : ℝ) - (k : ℝ) * Real.log (k : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ))
      ≤ (2 * Real.log ((k + 1 : ℕ) : ℝ)) /
        (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ) * Real.log ((k + 1 : ℕ) : ℝ)) :=
        div_le_div_of_nonneg_right hnum hden1.le
    _ = 2 / (((k + 1 : ℕ) : ℝ) * Real.log (k : ℝ)) := by
        field_simp
    _ ≤ 2 / ((k : ℝ) * Real.log (k : ℝ)) := by
        exact div_le_div_of_nonneg_left (by norm_num) (mul_pos hk_pos hlogk_pos)
          (mul_le_mul_of_nonneg_right hk_le_k1 hlogk_pos.le)
    _ = 2 * f k := by dsimp [f]; ring

private lemma inv_k_log_k_le_loglog_diff (k : ℕ) (hk : 4 ≤ k) :
    (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      Real.log (Real.log (k : ℝ)) - Real.log (Real.log ((k - 1 : ℕ) : ℝ)) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k - 1)
  have h3_le : (3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 ≤ k - 1)
  have hlogkm1_pos : 0 < Real.log ((k - 1 : ℕ) : ℝ) :=
    lt_trans (by norm_num) (lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) h3_le))
  have hlogk_pos : 0 < Real.log (k : ℝ) :=
    lt_of_lt_of_le hlogkm1_pos (Real.log_le_log hkm1_pos (by exact_mod_cast Nat.sub_le k 1))
  rw [← Real.log_div hlogk_pos.ne' hlogkm1_pos.ne']
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hlogk_pos hlogkm1_pos)
  have h2 := Real.one_sub_inv_le_log_of_pos (div_pos hk_pos hkm1_pos)
  have hcast : ((k - 1 : ℕ) : ℝ) + 1 = (k : ℝ) := by exact_mod_cast (by omega : k - 1 + 1 = k)
  have hlog_step : (1 : ℝ) / (k : ℝ) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
    rw [← Real.log_div hk_pos.ne' hkm1_pos.ne']
    have heq : 1 - ((k : ℝ) / ((k - 1 : ℕ) : ℝ))⁻¹ = (1 : ℝ) / (k : ℝ) := by
      rw [inv_div]; field_simp; linarith
    linarith
  have heq2 : 1 - (Real.log (k : ℝ) / Real.log ((k - 1 : ℕ) : ℝ))⁻¹ =
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [inv_div]; field_simp
  have hdiv : (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      (Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ)) / Real.log (k : ℝ) := by
    rw [show (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) = ((1 : ℝ) / (k : ℝ)) / Real.log (k : ℝ) by ring]
    exact div_le_div_of_nonneg_right hlog_step hlogk_pos.le
  linarith

private lemma sum_inv_k_log_k_le (M : ℕ) (hM : 3 ≤ M) :
    ∑ k ∈ Finset.Icc 3 M, (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ)) ≤
      1 + Real.log (Real.log (M : ℝ)) := by
  have h3_le : (1 : ℝ) / ((3 : ℝ) * Real.log 3) ≤ 1 := by
    have hlog3 := log_three_gt_one
    rw [div_le_one (by positivity)]
    linarith
  have hloglog3_nn : 0 ≤ Real.log (Real.log (3 : ℝ)) :=
    Real.log_nonneg log_three_gt_one.le
  induction M, hM using Nat.le_induction with
  | base =>
    simp only [Finset.Icc_self, Finset.sum_singleton, Nat.cast_ofNat]
    linarith
  | succ m hm ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1)]
    have hstep := inv_k_log_k_le_loglog_diff (m + 1) (by omega)
    have hsub : m + 1 - 1 = m := by omega
    rw [hsub] at hstep
    linarith

private lemma mertens_upper_bound (V : ℕ) (hV : 3 ≤ V) :
    ∑ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) ≤
      3 * Real.log (Real.log (V : ℝ)) + 6 := by
  let θ (k : ℕ) : ℝ := ∑ p ∈ (Finset.Icc 1 k).filter Nat.Prime, Real.log (p : ℝ)
  let f (k : ℕ) : ℝ := (1 : ℝ) / ((k : ℝ) * Real.log (k : ℝ))
  have hθ_step : ∀ k : ℕ, 3 ≤ k →
      (θ k - θ (k - 1)) * f k = if k.Prime then (1 : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    have hIcc : (Finset.Icc 1 k).filter Nat.Prime =
        (if k.Prime then {k} else ∅) ∪ (Finset.Icc 1 (k - 1)).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_Icc]
      split_ifs with hkp
      · simp only [Finset.mem_singleton]
        constructor
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          by_cases hpeq : p = k
          · exact Or.inl hpeq
          · exact Or.inr ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro (rfl | ⟨⟨hp1, hpk⟩, hpp⟩)
          · exact ⟨⟨by omega, le_rfl⟩, hkp⟩
          · exact ⟨⟨hp1, by omega⟩, hpp⟩
      · simp only [Finset.notMem_empty, false_or]
        constructor
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          have hne : p ≠ k := fun h => hkp (h ▸ hpp)
          exact ⟨⟨hp1, by omega⟩, hpp⟩
        · rintro ⟨⟨hp1, hpk⟩, hpp⟩
          exact ⟨⟨hp1, by omega⟩, hpp⟩
    have hdiff : θ k - θ (k - 1) = if k.Prime then Real.log (k : ℝ) else 0 := by
      dsimp only [θ]
      rw [hIcc]
      split_ifs with hkp
      · rw [Finset.sum_union]
        · simp
        · rw [Finset.disjoint_left]
          intro p hp1 hp2
          simp only [Finset.mem_singleton] at hp1
          simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
          omega
      · simp
    rw [hdiff]
    split_ifs with hkp
    · dsimp [f]
      have hlogk : Real.log (k : ℝ) ≠ 0 := by
        have := lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hk : (3 : ℝ) ≤ k))
        linarith
      field_simp
    · ring
  have hsum_eq : ∑ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      (1 / 2 : ℝ) + ∑ k ∈ Finset.Icc 3 V, (θ k - θ (k - 1)) * f k := by
    have hfilt_split : (Finset.Icc 1 V).filter Nat.Prime =
        {2} ∪ (Finset.Icc 3 V).filter Nat.Prime := by
      ext p
      simp only [Finset.mem_union, Finset.mem_singleton, Finset.mem_filter, Finset.mem_Icc]
      constructor
      · rintro ⟨⟨hp1, hpV⟩, hpp⟩
        by_cases hp2 : p = 2
        · exact Or.inl hp2
        · have := hpp.two_le
          exact Or.inr ⟨⟨by omega, hpV⟩, hpp⟩
      · rintro (rfl | ⟨⟨hp3, hpV⟩, hpp⟩)
        · exact ⟨⟨by omega, by omega⟩, Nat.prime_two⟩
        · exact ⟨⟨by omega, hpV⟩, hpp⟩
    rw [hfilt_split, Finset.sum_union]
    · simp only [Finset.sum_singleton, Nat.cast_ofNat]
      congr 1
      rw [Finset.sum_filter]
      exact (Finset.sum_congr rfl (fun k hk => hθ_step k (Finset.mem_Icc.mp hk).1)).symm
    · rw [Finset.disjoint_left]
      intro p hp1 hp2
      simp only [Finset.mem_singleton] at hp1
      simp only [Finset.mem_filter, Finset.mem_Icc] at hp2
      omega
  have habel : ∀ M : ℕ, 3 ≤ M →
      ∑ k ∈ Finset.Icc 3 M, (θ k - θ (k - 1)) * f k =
        θ M * f M - θ 2 * f 3 + ∑ k ∈ Finset.Icc 3 (M - 1), θ k * (f k - f (k + 1)) := by
    intro M hM
    induction M, hM using Nat.le_induction with
    | base =>
      have : Finset.Icc 3 (3 - 1) = ∅ := by decide
      rw [this, Finset.sum_empty]
      simp
      ring
    | succ m hm ih =>
      rw [Finset.sum_Icc_succ_top (by omega : 3 ≤ m + 1), ih]
      have hsub1 : m + 1 - 1 = m := by omega
      rw [hsub1]
      have hIcc_m : Finset.Icc 3 m = insert m (Finset.Icc 3 (m - 1)) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc_m, Finset.sum_insert (by simp only [Finset.mem_Icc]; omega)]
      ring
  rw [hsum_eq, habel V hV]
  have hθ2_nn : 0 ≤ θ 2 * f 3 := by
    dsimp [θ, f]
    have hlog3 : 0 < Real.log 3 := lt_trans (by norm_num) log_three_gt_one
    refine mul_nonneg (Finset.sum_nonneg (fun p hp => Real.log_nonneg ?_)) (by positivity)
    exact_mod_cast (Finset.mem_filter.mp hp).2.one_lt.le
  have hV_term : θ V * f V ≤ Real.log 4 := by
    have hV_pos : (0 : ℝ) < (V : ℝ) := by exact_mod_cast (by omega : 0 < V)
    have hlogV_gt1 : 1 < Real.log (V : ℝ) :=
      lt_of_lt_of_le log_three_gt_one (Real.log_le_log (by norm_num) (by exact_mod_cast hV : (3 : ℝ) ≤ V))
    have hfV_nn : 0 ≤ f V := by dsimp [f]; positivity
    calc θ V * f V ≤ ((V : ℝ) * Real.log 4) * f V :=
          mul_le_mul_of_nonneg_right (chebyshev_theta_le V) hfV_nn
      _ = Real.log 4 / Real.log (V : ℝ) := by dsimp [f]; field_simp
      _ ≤ Real.log 4 / 1 := div_le_div_of_nonneg_left (Real.log_nonneg (by norm_num)) (by norm_num) hlogV_gt1.le
      _ = Real.log 4 := by ring
  have hsum_term : ∑ k ∈ Finset.Icc 3 (V - 1), θ k * (f k - f (k + 1)) ≤
      2 * Real.log 4 * (1 + Real.log (Real.log (V : ℝ))) := by
    calc ∑ k ∈ Finset.Icc 3 (V - 1), θ k * (f k - f (k + 1))
        ≤ ∑ k ∈ Finset.Icc 3 (V - 1), ((k : ℝ) * Real.log 4) * (f k - f (k + 1)) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            exact mul_le_mul_of_nonneg_right (chebyshev_theta_le k) (abel_step_le k (Finset.mem_Icc.mp hk).1).1
      _ ≤ ∑ k ∈ Finset.Icc 3 (V - 1), Real.log 4 * (2 * f k) := by
            refine Finset.sum_le_sum (fun k hk => ?_)
            have hstep := (abel_step_le k (Finset.mem_Icc.mp hk).1).2
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            have h1 : ((k : ℝ) * Real.log 4) * (f k - f (k + 1)) = Real.log 4 * ((k : ℝ) * (f k - f (k + 1))) := by ring
            rw [h1]
            exact mul_le_mul_of_nonneg_left hstep hlog4_nn
      _ ≤ ∑ k ∈ Finset.Icc 3 V, Real.log 4 * (2 * f k) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le V 1)) ?_
            intro k hk _
            have hlogk_pos : 0 < Real.log (k : ℝ) :=
              lt_trans (by norm_num) (lt_of_lt_of_le log_three_gt_one
                (Real.log_le_log (by norm_num) (by exact_mod_cast (Finset.mem_Icc.mp hk).1 : (3 : ℝ) ≤ k)))
            have hlog4_nn : 0 ≤ Real.log 4 := Real.log_nonneg (by norm_num)
            dsimp [f]; positivity
      _ = 2 * Real.log 4 * ∑ k ∈ Finset.Icc 3 V, f k := by
            rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun k _ => by ring)
      _ ≤ 2 * Real.log 4 * (1 + Real.log (Real.log (V : ℝ))) :=
            mul_le_mul_of_nonneg_left (sum_inv_k_log_k_le V hV) (by positivity [Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 4)])
  have hlog4 := log_four_lt
  have hllV_nn : 0 ≤ Real.log (Real.log (V : ℝ)) :=
    Real.log_nonneg (le_trans log_three_gt_one.le (Real.log_le_log (by norm_num) (by exact_mod_cast hV : (3 : ℝ) ≤ V)))
  nlinarith

private lemma euler_prod_rankin_le (N' V : ℕ) (σ : ℝ) (hσ : 0 < σ) :
    let P := (Finset.Icc 1 V).filter Nat.Prime
    ∑ b ∈ (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V), (b : ℝ) ^ (-σ) ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
  intro P
  let S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
  let F : Finset ({p // p ∈ P} → ℕ) := Fintype.piFinset (fun _ : {p // p ∈ P} => Finset.range (N' + 1))
  have hprod_sum : ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) =
      ∏ p : {p // p ∈ P}, ∑ e ∈ Finset.range (N' + 1), ((p.1 : ℝ) ^ (-σ)) ^ e :=
    (Finset.prod_univ_sum (t := fun _ : {p // p ∈ P} => Finset.range (N' + 1))
      (f := fun (p : {p // p ∈ P}) (e : ℕ) => ((p.1 : ℝ) ^ (-σ)) ^ e)).symm
  have hsub_sum : ∑ b ∈ S, (b : ℝ) ^ (-σ) ≤
      ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) := by
    let g : ℕ → ({p // p ∈ P} → ℕ) := fun b p => b.factorization p.1
    have hmaps : ∀ b ∈ S, g b ∈ F := by
      intro b hb
      simp only [F, Fintype.mem_piFinset, Finset.mem_range]
      intro p
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hp2 : 2 ≤ p.1 := (Finset.mem_filter.mp p.2).2.two_le
      have hpow_dvd : p.1 ^ (b.factorization p.1) ∣ b := Nat.ordProj_dvd b p.1
      have hpow_le : p.1 ^ (b.factorization p.1) ≤ b := Nat.le_of_dvd (by omega) hpow_dvd
      have hlt : b.factorization p.1 < 2 ^ (b.factorization p.1) := Nat.lt_two_pow_self
      have h2le : 2 ^ (b.factorization p.1) ≤ p.1 ^ (b.factorization p.1) := Nat.pow_le_pow_left hp2 _
      dsimp only [g]
      omega
    have hinj : Set.InjOn g (S : Set ℕ) := by
      intro b₁ hb₁ b₂ hb₂ heq
      simp only [Finset.mem_coe, S, Finset.mem_filter, Finset.mem_Icc] at hb₁ hb₂
      have hb₁0 : b₁ ≠ 0 := by omega
      have hb₂0 : b₂ ≠ 0 := by omega
      apply Nat.factorization_inj hb₁0 hb₂0
      ext p
      by_cases hpP : p ∈ P
      · exact congrFun heq ⟨p, hpP⟩
      · have hp1 : p ∉ b₁.primeFactors := by
          intro h
          apply hpP
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb₁.2 p h⟩, hpr⟩
        have hp2 : p ∉ b₂.primeFactors := by
          intro h
          apply hpP
          have hpr := Nat.prime_of_mem_primeFactors h
          exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb₂.2 p h⟩, hpr⟩
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp1),
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp2)]
    have hterm : ∀ b ∈ S, (b : ℝ) ^ (-σ) = ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) := by
      intro b hb
      simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
      have hb0 : b ≠ 0 := by omega
      have hpf_sub : b.primeFactors ⊆ P := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hpr.one_lt.le, hb.2 p hp⟩, hpr⟩
      have hb_prod : b = ∏ p ∈ P, p ^ (b.factorization p) := by
        conv_lhs => rw [← Nat.prod_factorization_pow_eq_self hb0]
        rw [Finsupp.prod, Nat.support_factorization]
        exact Finset.prod_subset hpf_sub (fun p _ hpnot => by
          rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpnot), pow_zero])
      have hb_cast : (b : ℝ) = ∏ p ∈ P, ((p : ℝ) ^ (b.factorization p)) := by
        conv_lhs => rw [hb_prod]
        push_cast; rfl
      rw [hb_cast, ← Real.finsetProd_rpow P _ (fun p _ => by positivity)]
      rw [← Finset.prod_attach P]
      refine Finset.prod_congr rfl (fun p _ => ?_)
      dsimp only [g]
      have hp_nn : (0 : ℝ) ≤ (p.1 : ℝ) := Nat.cast_nonneg _
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_nn, mul_comm, Real.rpow_mul hp_nn, Real.rpow_natCast]
    have hsubF : S.image g ⊆ F := by
      intro f hf
      obtain ⟨b, hb, rfl⟩ := Finset.mem_image.mp hf
      exact hmaps b hb
    have himg_eq : ∑ f ∈ S.image g, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) =
        ∑ b ∈ S, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) :=
      Finset.sum_image (f := fun f : {p // p ∈ P} → ℕ => ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p))
        (fun a ha b hb h => hinj ha hb h)
    calc ∑ b ∈ S, (b : ℝ) ^ (-σ)
        = ∑ b ∈ S, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (g b p) :=
          Finset.sum_congr rfl hterm
      _ = ∑ f ∈ S.image g, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) := himg_eq.symm
      _ ≤ ∑ f ∈ F, ∏ p : {p // p ∈ P}, ((p.1 : ℝ) ^ (-σ)) ^ (f p) :=
          Finset.sum_le_sum_of_subset_of_nonneg hsubF
            (fun _ _ _ => Finset.prod_nonneg (fun _ _ => by positivity))
  have hgeom : ∏ p : {p // p ∈ P}, ∑ e ∈ Finset.range (N' + 1), ((p.1 : ℝ) ^ (-σ)) ^ e ≤
      ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    rw [← Finset.prod_attach P]
    refine Finset.prod_le_prod (fun p _ => Finset.sum_nonneg (fun _ _ => by positivity)) (fun p _ => ?_)
    set r : ℝ := (p.1 : ℝ) ^ (-σ)
    have hp2 : (2 : ℝ) ≤ (p.1 : ℝ) := by exact_mod_cast (Finset.mem_filter.mp p.2).2.two_le
    have hp1 : (1 : ℝ) < (p.1 : ℝ) := by linarith
    have hr_nn : 0 ≤ r := Real.rpow_nonneg (by linarith) _
    have hr_lt1 : r < 1 := by
      dsimp [r]
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow hp1 hσ)
    have h1mr : 0 < 1 - r := by linarith
    rw [geom_sum_eq hr_lt1.ne]
    rw [show (r ^ (N' + 1) - 1) / (r - 1) = (1 - r ^ (N' + 1)) / (1 - r) by
      have : r - 1 = -(1 - r) := by ring
      rw [this, div_neg]; ring]
    rw [inv_eq_one_div]
    exact div_le_div_of_nonneg_right (by linarith [pow_nonneg hr_nn (N' + 1)]) h1mr.le
  linarith

private lemma prod_inv_one_sub_rankin_le (V : ℕ) (hV : 16 ≤ V) :
    let P := (Finset.Icc 1 V).filter Nat.Prime
    let σ := 1 - 1 / (2 * Real.log (V : ℝ))
    ∏ p ∈ P, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
  intro P σ
  have hV_real : (16 : ℝ) ≤ (V : ℝ) := by exact_mod_cast hV
  have hlog16 : 2 < Real.log (V : ℝ) := by
    have h16 : Real.exp 2 < (16 : ℝ) := by
      have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
      have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1]
    exact lt_of_lt_of_le (Real.lt_log_iff_exp_lt (by norm_num) |>.mpr h16)
      (Real.log_le_log (by norm_num) hV_real)
  have hlogV_pos : 0 < Real.log (V : ℝ) := by linarith
  set α : ℝ := 1 / (2 * Real.log (V : ℝ))
  have hα_pos : 0 < α := by positivity
  have hα_le : α ≤ 1 / 4 := by
    dsimp [α]; rw [div_le_div_iff₀ (by positivity) (by norm_num)]; linarith
  have hσ_ge : (3 / 4 : ℝ) ≤ σ := by dsimp [σ, α] at *; linarith
  have h2mem : 2 ∈ P := Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨by omega, by omega⟩, Nat.prime_two⟩
  rw [← Finset.mul_prod_erase P _ h2mem]
  have h2_bound : (1 - (2 : ℝ) ^ (-σ))⁻¹ ≤ 3 := by
    have h2_le : (2 : ℝ) ^ (-σ) ≤ 2 / 3 := by
      have h1 : (2 : ℝ) ^ (-σ) ≤ (2 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h2 : (2 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 2 / 3 := by
        have hpow : ((2 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (2 / 3 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
        linarith
      linarith
    have hpos : 0 < 1 - (2 : ℝ) ^ (-σ) := by linarith
    rw [inv_le_comm₀ hpos (by norm_num)]
    linarith
  have hge3_bound : ∀ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (4 / (p : ℝ)) := by
    intro p hp
    have hpP : p ∈ P := Finset.mem_of_mem_erase hp
    have hpne2 : p ≠ 2 := Finset.ne_of_mem_erase hp
    have hp_prime : p.Prime := (Finset.mem_filter.mp hpP).2
    have hp3 : 3 ≤ p := by have := hp_prime.two_le; omega
    have hp3r : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp3
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hp_le_V : (p : ℝ) ≤ (V : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp (Finset.mem_filter.mp hpP).1).2
    have ht_le_half : (p : ℝ) ^ (-σ) ≤ 1 / 2 := by
      have h1 : (p : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-σ) := by
        rw [Real.rpow_neg hp_pos.le, Real.rpow_neg (by norm_num)]
        exact inv_anti₀ (Real.rpow_pos_of_pos (by norm_num) σ)
          (Real.rpow_le_rpow (by norm_num) hp3r (by linarith))
      have h2 : (3 : ℝ) ^ (-σ) ≤ (3 : ℝ) ^ (-(3 / 4 : ℝ)) :=
        Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
      have h3 : (3 : ℝ) ^ (-(3 / 4 : ℝ)) ≤ 1 / 2 := by
        have hpow : ((3 : ℝ) ^ (-(3 / 4 : ℝ))) ^ 4 ≤ (1 / 2 : ℝ) ^ 4 := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
          norm_num
        by_contra hgt
        push Not at hgt
        have := pow_lt_pow_left₀ hgt (by norm_num) (by norm_num : 4 ≠ 0)
        linarith
      linarith
    have ht_nn : 0 ≤ (p : ℝ) ^ (-σ) := Real.rpow_nonneg hp_pos.le _
    have hinv_le : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ Real.exp (2 * (p : ℝ) ^ (-σ)) := by
      have h1 : (1 - (p : ℝ) ^ (-σ))⁻¹ ≤ 1 + 2 * (p : ℝ) ^ (-σ) := by
        rw [inv_le_iff_one_le_mul₀' (by linarith)]
        nlinarith
      linarith [Real.add_one_le_exp (2 * (p : ℝ) ^ (-σ))]
    have hp_sigma : (p : ℝ) ^ (-σ) ≤ 2 / (p : ℝ) := by
      have heq : (p : ℝ) ^ (-σ) = (p : ℝ) ^ (-1 : ℝ) * (p : ℝ) ^ α := by
        rw [← Real.rpow_add hp_pos]
        congr 1; dsimp [σ, α]; ring
      rw [heq, Real.rpow_neg_one]
      have hV_alpha : (V : ℝ) ^ α = Real.exp (1 / 2 : ℝ) := by
        rw [Real.rpow_def_of_pos (by linarith : (0 : ℝ) < V)]
        congr 1; dsimp [α]; field_simp
      have hp_alpha : (p : ℝ) ^ α ≤ 2 := by
        calc (p : ℝ) ^ α ≤ (V : ℝ) ^ α := Real.rpow_le_rpow hp_pos.le hp_le_V hα_pos.le
          _ = Real.exp (1 / 2 : ℝ) := hV_alpha
          _ ≤ 2 := by
              have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
                rw [← Real.exp_nat_mul]; norm_num
              have he : Real.exp 1 < 4 := lt_trans Real.exp_one_lt_d9 (by norm_num)
              nlinarith [Real.exp_pos (1 / 2 : ℝ)]
      rw [div_eq_inv_mul]
      exact mul_le_mul_of_nonneg_left hp_alpha (by positivity)
    have h4p : 2 * (p : ℝ) ^ (-σ) ≤ 4 / (p : ℝ) := by
      have heq : 2 * (2 / (p : ℝ)) = 4 / (p : ℝ) := by ring
      linarith only [hp_sigma, heq]
    exact le_trans hinv_le (Real.exp_le_exp.mpr h4p)
  have hprod_ge3 : ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ ≤
      Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
    calc ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹
        ≤ ∏ p ∈ P.erase 2, Real.exp (4 / (p : ℝ)) :=
          Finset.prod_le_prod (fun p hp => by
            have hpP := Finset.mem_of_mem_erase hp
            have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
            have hlt : (p : ℝ) ^ (-σ) < 1 := by
              rw [Real.rpow_neg (by linarith)]
              exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
            exact inv_nonneg.mpr (by linarith)) hge3_bound
      _ = Real.exp (∑ p ∈ P.erase 2, 4 / (p : ℝ)) := (Real.exp_sum _ _).symm
      _ ≤ Real.exp (4 * ∑ p ∈ P, (1 : ℝ) / (p : ℝ)) := by
          apply Real.exp_le_exp.mpr
          rw [Finset.mul_sum]
          have hsub : P.erase 2 ⊆ P := Finset.erase_subset 2 P
          calc ∑ p ∈ P.erase 2, 4 / (p : ℝ)
              = ∑ p ∈ P.erase 2, 4 * ((1 : ℝ) / (p : ℝ)) :=
                Finset.sum_congr rfl (fun p _ => by ring)
            _ ≤ ∑ p ∈ P, 4 * ((1 : ℝ) / (p : ℝ)) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ Real.exp (4 * (3 * Real.log (Real.log (V : ℝ)) + 6)) := by
          apply Real.exp_le_exp.mpr
          exact mul_le_mul_of_nonneg_left (mertens_upper_bound V (by omega)) (by norm_num)
      _ = Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by
          rw [show 4 * (3 * Real.log (Real.log (V : ℝ)) + 6) = 24 + 12 * Real.log (Real.log (V : ℝ)) by ring,
              Real.exp_add, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogV_pos]
          congr 2; ring
  have hprod_nn : 0 ≤ ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹ := by
    refine Finset.prod_nonneg (fun p hp => ?_)
    have hpP := Finset.mem_of_mem_erase hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Finset.mem_filter.mp hpP).2.two_le
    have hlt : (p : ℝ) ^ (-σ) < 1 := by
      rw [Real.rpow_neg (by linarith)]
      exact inv_lt_one_of_one_lt₀ (Real.one_lt_rpow (by linarith) (by linarith))
    exact inv_nonneg.mpr (by linarith)
  calc (1 - (2 : ℝ) ^ (-σ))⁻¹ * ∏ p ∈ P.erase 2, (1 - (p : ℝ) ^ (-σ))⁻¹
      ≤ 3 * (Real.exp 24 * (Real.log (V : ℝ)) ^ 12) :=
        mul_le_mul h2_bound hprod_ge3 hprod_nn (by norm_num)
    _ = 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := by ring

end Helpers

private theorem rankin_smooth_bound : RankinSmooth := by
  intro K hK
  set C_K : ℕ := 20 * K + 400
  have hCK_pos : (0 : ℝ) < (C_K : ℝ) := by exact_mod_cast (by omega : 0 < C_K)
  have hev_V16 : ∀ᶠ x : ℝ in atTop,
      (16 : ℝ) ≤ (⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊ : ℝ) := by
    have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
    have hev_u : ∀ᶠ u : ℝ in atTop, (C_K : ℝ) * Real.log u ≤ u ^ ((1 : ℝ) / 2) := by
      have hbound := hlo.bound (show (0 : ℝ) < 1 / (C_K : ℝ) by positivity)
      filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with u hu hu1
      rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
          Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
      have hmul := mul_le_mul_of_nonneg_left hu hCK_pos.le
      have hsimp : (C_K : ℝ) * (1 / (C_K : ℝ) * u ^ ((1 : ℝ) / 2)) = u ^ ((1 : ℝ) / 2) := by field_simp
      linarith
    have htend_sq : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
    filter_upwards [Real.tendsto_log_atTop.eventually hev_u,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
      htend_sq.eventually (eventually_ge_atTop (Real.log 17))] with x hu hloge hsq
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hloge
    have hll_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hloge
      rw [Real.log_exp] at this; linarith
    have hdiv : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) := by
      rw [le_div_iff₀ (by positivity)]
      have hsq_eq : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) = Real.log x := by
        rw [← Real.rpow_add hlog_pos]; norm_num
      have := mul_le_mul_of_nonneg_left hu (Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 2))
      linarith only [this, hsq_eq]
    have hexp17 : (17 : ℝ) ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := by
      calc (17 : ℝ) = Real.exp (Real.log 17) := (Real.exp_log (by norm_num)).symm
        _ ≤ Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) := Real.exp_le_exp.mpr hsq
        _ ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := Real.exp_le_exp.mpr hdiv
    have hfl := Nat.lt_floor_add_one (Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))))
    linarith
  have hev_log_big : ∀ᶠ x : ℝ in atTop,
      3 * Real.exp 24 ≤ Real.log x ^ 8 ∧ Real.exp 1 ≤ Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (max (3 * Real.exp 24) (Real.exp 1)))] with x hx
    have h1 : 3 * Real.exp 24 ≤ Real.log x := le_trans (le_max_left _ _) hx
    have h2 : Real.exp 1 ≤ Real.log x := le_trans (le_max_right _ _) hx
    have hge1 : 1 ≤ Real.log x := le_trans (by linarith [Real.add_one_le_exp (1 : ℝ)]) h2
    have hpow : Real.log x ≤ Real.log x ^ 8 := by
      have := pow_le_pow_right₀ hge1 (by norm_num : 1 ≤ 8)
      simpa using this
    exact ⟨le_trans h1 hpow, h2⟩
  filter_upwards [hev_V16, hev_log_big, eventually_gt_atTop (1 : ℝ)] with x hV16r hlogbig hx1
  dsimp only
  set V : ℕ := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
  have hV16 : 16 ≤ V := by exact_mod_cast hV16r
  have hV_pos : (0 : ℝ) < (V : ℝ) := by linarith
  have hlogx_ge_e : Real.exp 1 ≤ Real.log x := hlogbig.2
  have hlogx_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hlogx_ge_e
  have hllx_ge1 : 1 ≤ Real.log (Real.log x) := by
    have := Real.log_le_log (Real.exp_pos 1) hlogx_ge_e
    rwa [Real.log_exp] at this
  have hlogV_pos : 0 < Real.log (V : ℝ) := Real.log_pos (by linarith)
  have hlogV_le : Real.log (V : ℝ) ≤ Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) := by
    have hfl : (V : ℝ) ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) :=
      Nat.floor_le (Real.exp_pos _).le
    have := Real.log_le_log hV_pos hfl
    rwa [Real.log_exp] at this
  have hlogV_le_logx : Real.log (V : ℝ) ≤ Real.log x := by
    have hden : 1 ≤ (C_K : ℝ) * Real.log (Real.log x) := by
      have : (1 : ℝ) ≤ (C_K : ℝ) := by exact_mod_cast (by omega : 1 ≤ C_K)
      nlinarith
    exact le_trans hlogV_le (div_le_self hlogx_pos.le hden)
  intro N' hN'_lo hN'_hi
  have hN'_pos : (0 : ℝ) < (N' : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos (by linarith) _) hN'_lo
  set α : ℝ := 1 / (2 * Real.log (V : ℝ))
  set σ : ℝ := 1 - α
  have hσ_pos : 0 < σ := by
    have hlog16 : 2 < Real.log (V : ℝ) := by
      have h16 : Real.exp 2 < (16 : ℝ) := by
        have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
        have hsq : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        nlinarith [Real.exp_pos 1]
      exact lt_of_lt_of_le (Real.lt_log_iff_exp_lt (by norm_num) |>.mpr h16)
        (Real.log_le_log (by norm_num) hV16r)
    dsimp [σ, α]
    have : 1 / (2 * Real.log (V : ℝ)) < 1 / 4 := by
      rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
    linarith
  let S := (Finset.Icc 1 N').filter (fun b => ∀ p ∈ b.primeFactors, p ≤ V)
  have hcard_rankin : (S.card : ℝ) ≤ (N' : ℝ) ^ σ * ∑ b ∈ S, (b : ℝ) ^ (-σ) := by
    rw [Finset.mul_sum]
    have h1 : (S.card : ℝ) = ∑ _b ∈ S, (1 : ℝ) := by simp
    rw [h1]
    refine Finset.sum_le_sum (fun b hb => ?_)
    have hb1 : 1 ≤ b := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).1
    have hbN' : b ≤ N' := (Finset.mem_Icc.mp (Finset.mem_filter.mp hb).1).2
    have hb_pos : (0 : ℝ) < (b : ℝ) := by exact_mod_cast (by omega : 0 < b)
    have hle : (b : ℝ) ^ σ ≤ (N' : ℝ) ^ σ := Real.rpow_le_rpow hb_pos.le (by exact_mod_cast hbN') hσ_pos.le
    rw [Real.rpow_neg hb_pos.le, ← div_eq_mul_inv]
    exact (one_le_div (Real.rpow_pos_of_pos hb_pos σ)).mpr hle
  have hN'_sigma : (N' : ℝ) ^ σ ≤ (N' : ℝ) / Real.log x ^ (K + 20) := by
    have hlogN' : (1 / 10 : ℝ) * Real.log x ≤ Real.log (N' : ℝ) := by
      have := Real.log_le_log (Real.rpow_pos_of_pos (by linarith) _) hN'_lo
      rw [Real.log_rpow (by linarith)] at this
      linarith
    have hexp_ge : ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) ≤ α * Real.log (N' : ℝ) := by
      dsimp [α]
      rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
      have hmul : ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) * (2 * Real.log (V : ℝ)) ≤
          ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) * (2 * (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hlogV_le (by norm_num)) (by positivity)
      have hsimp : ((K + 20 : ℕ) : ℝ) * Real.log (Real.log x) *
          (2 * (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))) = (1 / 10 : ℝ) * Real.log x := by
        have hCK_cast : (C_K : ℝ) = 20 * ((K + 20 : ℕ) : ℝ) := by
          dsimp [C_K]; push_cast; ring
        have hll_ne : Real.log (Real.log x) ≠ 0 := by linarith
        have hK20_ne : ((K + 20 : ℕ) : ℝ) ≠ 0 := by positivity
        rw [hCK_cast]
        field_simp
        ring
      linarith
    have hpow_le : (N' : ℝ) ^ (-α) ≤ 1 / Real.log x ^ (K + 20) := by
      rw [Real.rpow_def_of_pos hN'_pos, one_div]
      have hpow_eq : (Real.log x ^ (K + 20))⁻¹ = Real.exp (-(((K + 20 : ℕ) : ℝ) * Real.log (Real.log x))) := by
        rw [Real.exp_neg, ← Real.rpow_natCast, Real.rpow_def_of_pos hlogx_pos]
        congr 2; ring
      rw [hpow_eq]
      exact Real.exp_le_exp.mpr (by linarith)
    have hsplit : (N' : ℝ) ^ σ = (N' : ℝ) * (N' : ℝ) ^ (-α) := by
      have : (N' : ℝ) ^ (1 : ℝ) * (N' : ℝ) ^ (-α) = (N' : ℝ) ^ (1 + -α) := (Real.rpow_add hN'_pos _ _).symm
      rw [Real.rpow_one] at this
      rw [this]
      exact congrArg ((N' : ℝ) ^ ·) (sub_eq_add_neg 1 α)
    rw [hsplit]
    calc (N' : ℝ) * (N' : ℝ) ^ (-α)
        ≤ (N' : ℝ) * (1 / Real.log x ^ (K + 20)) := mul_le_mul_of_nonneg_left hpow_le hN'_pos.le
      _ = (N' : ℝ) / Real.log x ^ (K + 20) := by ring
  have heuler := euler_prod_rankin_le N' V σ hσ_pos
  have hprod := prod_inv_one_sub_rankin_le V hV16
  have hsum_bound : ∑ b ∈ S, (b : ℝ) ^ (-σ) ≤ 3 * Real.exp 24 * (Real.log x) ^ 12 := by
    calc ∑ b ∈ S, (b : ℝ) ^ (-σ)
        ≤ ∏ p ∈ (Finset.Icc 1 V).filter Nat.Prime, (1 - (p : ℝ) ^ (-σ))⁻¹ := heuler
      _ ≤ 3 * Real.exp 24 * (Real.log (V : ℝ)) ^ 12 := hprod
      _ ≤ 3 * Real.exp 24 * (Real.log x) ^ 12 :=
          mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hlogV_pos.le hlogV_le_logx 12) (by positivity)
  calc (S.card : ℝ)
      ≤ (N' : ℝ) ^ σ * ∑ b ∈ S, (b : ℝ) ^ (-σ) := hcard_rankin
    _ ≤ ((N' : ℝ) / Real.log x ^ (K + 20)) * (3 * Real.exp 24 * (Real.log x) ^ 12) :=
        mul_le_mul hN'_sigma hsum_bound (Finset.sum_nonneg (fun _ _ => by positivity)) (by positivity)
    _ = ((3 * Real.exp 24) / Real.log x ^ 8) * ((N' : ℝ) / Real.log x ^ K) := by
        have h20 : Real.log x ^ (K + 20) = Real.log x ^ K * Real.log x ^ 12 * Real.log x ^ 8 := by
          rw [← pow_add, ← pow_add]
        rw [h20]
        have hne1 : Real.log x ^ K ≠ 0 := (pow_pos hlogx_pos K).ne'
        have hne2 : Real.log x ^ 12 ≠ 0 := (pow_pos hlogx_pos 12).ne'
        have hne3 : Real.log x ^ 8 ≠ 0 := (pow_pos hlogx_pos 8).ne'
        field_simp
    _ ≤ 1 * ((N' : ℝ) / Real.log x ^ K) := by
        apply mul_le_mul_of_nonneg_right _ (by positivity)
        exact (div_le_one (pow_pos hlogx_pos 8)).mpr hlogbig.1
    _ = (N' : ℝ) / Real.log x ^ K := one_mul _


end SubRankin

namespace SubRoughSW
section Helpers

private lemma abs_sub_le_of_nonneg_le {a b c : ℝ} (ha0 : 0 ≤ a) (hb0 : 0 ≤ b)
    (ha : a ≤ c) (hb : b ≤ c) : |a - b| ≤ c := by
  rw [abs_le]
  constructor <;> linarith

private lemma sum_inv_telescoping (V N' : ℕ) (hV : 1 ≤ V) :
    ∑ p ∈ Finset.Ioc V N', (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤ (1 : ℝ) / (V : ℝ) := by
  by_cases hVN : V ≤ N'
  · have hle : ∑ p ∈ Finset.Ioc V N', (1 : ℝ) / ((p : ℝ) * (p : ℝ)) ≤
        ∑ p ∈ Finset.Ioc V N', ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) := by
      refine Finset.sum_le_sum (fun p hp => ?_)
      have hpV : V < p := (Finset.mem_Ioc.mp hp).1
      have hp0 : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (by omega : 0 < p)
      have hpm1_pos : (0 : ℝ) < ((p - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < p - 1)
      have hcast : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by exact_mod_cast (by omega : p - 1 + 1 = p)
      have hdiff : (1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ) =
          (1 : ℝ) / (((p - 1 : ℕ) : ℝ) * (p : ℝ)) := by
        field_simp
        linarith
      rw [hdiff]
      have hmul_le : ((p - 1 : ℕ) : ℝ) * (p : ℝ) ≤ (p : ℝ) * (p : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ hp0.le
        exact_mod_cast (Nat.sub_le p 1)
      exact one_div_le_one_div_of_le (mul_pos hpm1_pos hp0) hmul_le
    have htel : ∑ p ∈ Finset.Ioc V N', ((1 : ℝ) / ((p - 1 : ℕ) : ℝ) - (1 : ℝ) / (p : ℝ)) =
        (1 : ℝ) / (V : ℝ) - (1 : ℝ) / (N' : ℝ) := by
      clear hle
      induction N', hVN using Nat.le_induction with
      | base => simp
      | succ k hk ih =>
        rw [Finset.sum_Ioc_succ_top hk, ih]
        have : k + 1 - 1 = k := by omega
        rw [this]
        ring
    have hN'nn : (0 : ℝ) ≤ (1 : ℝ) / (N' : ℝ) := by positivity
    linarith
  · have hemp : Finset.Ioc V N' = ∅ := Finset.Ioc_eq_empty (by omega)
    rw [hemp, Finset.sum_empty]
    positivity

private lemma card_sq_large_prime_le (N' V : ℕ) (hV : 1 ≤ V) :
    (((Finset.Icc 1 N').filter (fun b => ∃ p ∈ b.primeFactors, V < p ∧ p * p ∣ b)).card : ℝ) ≤
      (N' : ℝ) / (V : ℝ) := by
  let S := (Finset.Icc 1 N').filter (fun b => ∃ p ∈ b.primeFactors, V < p ∧ p * p ∣ b)
  let T := (Finset.Ioc V N').biUnion (fun p => (Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k))
  have hsub : S ⊆ T := by
    intro b hb
    simp only [S, Finset.mem_filter, Finset.mem_Icc] at hb
    obtain ⟨⟨hb1, hbN⟩, p, hp_pf, hpV, k, hbk⟩ := hb
    have hp_le : p ≤ N' := le_trans (Nat.le_of_dvd (by omega) (Nat.dvd_of_mem_primeFactors hp_pf)) hbN
    have hpp_pos : 0 < p * p := by nlinarith
    have hk_pos : 1 ≤ k := by
      by_contra hk0
      have : k = 0 := by omega
      subst this
      omega
    have hk_le : k ≤ N' / (p * p) := (Nat.le_div_iff_mul_le hpp_pos).mpr (by rw [mul_comm]; omega)
    exact Finset.mem_biUnion.mpr ⟨p, Finset.mem_Ioc.mpr ⟨hpV, hp_le⟩,
      Finset.mem_image.mpr ⟨k, Finset.mem_Icc.mpr ⟨hk_pos, hk_le⟩, hbk.symm⟩⟩
  have hcard : (S.card : ℝ) ≤ ∑ p ∈ Finset.Ioc V N', ((N' / (p * p) : ℕ) : ℝ) := by
    have h1 : S.card ≤ T.card := Finset.card_le_card hsub
    have h2 : T.card ≤ ∑ p ∈ Finset.Ioc V N', ((Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k)).card :=
      Finset.card_biUnion_le
    have h3 : ∑ p ∈ Finset.Ioc V N', ((Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k)).card ≤
        ∑ p ∈ Finset.Ioc V N', N' / (p * p) := by
      refine Finset.sum_le_sum (fun p _ => ?_)
      calc ((Finset.Icc 1 (N' / (p * p))).image (fun k => p * p * k)).card
          ≤ (Finset.Icc 1 (N' / (p * p))).card := Finset.card_image_le
        _ = N' / (p * p) := by simp
    exact_mod_cast le_trans h1 (le_trans h2 h3)
  calc (S.card : ℝ)
      ≤ ∑ p ∈ Finset.Ioc V N', ((N' / (p * p) : ℕ) : ℝ) := hcard
    _ ≤ ∑ p ∈ Finset.Ioc V N', (N' : ℝ) / ((p : ℝ) * (p : ℝ)) := by
        refine Finset.sum_le_sum (fun p _ => ?_)
        simpa [Nat.cast_mul] using (Nat.cast_div_le (m := N') (n := p * p) (α := ℝ))
    _ = (N' : ℝ) * ∑ p ∈ Finset.Ioc V N', (1 : ℝ) / ((p : ℝ) * (p : ℝ)) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun p _ => by ring)
    _ ≤ (N' : ℝ) * ((1 : ℝ) / (V : ℝ)) :=
        mul_le_mul_of_nonneg_left (sum_inv_telescoping V N' hV) (Nat.cast_nonneg N')
    _ = (N' : ℝ) / (V : ℝ) := by ring

private lemma harmonic_sum_le (K : ℕ) (hK : 1 ≤ K) :
    ∑ m ∈ Finset.Icc 1 K, (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (K : ℝ) := by
  induction K, hK using Nat.le_induction with
  | base => simp
  | succ k hk ih =>
    rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ k + 1)]
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    have hstep : (1 : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) := by
      rw [← Real.log_div hk1_pos.ne' hk_pos.ne']
      have h1 := Real.one_sub_inv_le_log_of_pos (div_pos hk1_pos hk_pos)
      have heq : 1 - (((k + 1 : ℕ) : ℝ) / (k : ℝ))⁻¹ = (1 : ℝ) / ((k + 1 : ℕ) : ℝ) := by
        rw [inv_div]
        have : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
        rw [this]
        field_simp
        ring
      linarith
    linarith

private lemma exists_coprime_inv_mod {m d r : ℕ} (hd : 1 ≤ d) (hmd : Nat.Coprime m d)
    (hrd : Nat.Coprime r d) :
    ∃ r' : ℕ, Nat.Coprime r' d ∧ ∀ p : ℕ, (m * p ≡ r [MOD d] ↔ p ≡ r' [MOD d]) := by
  have : NeZero d := ⟨by omega⟩
  let u : (ZMod d)ˣ := ZMod.unitOfCoprime m hmd
  let r' : ℕ := ((u⁻¹ : (ZMod d)ˣ) * (r : ZMod d)).val
  have hm_cast : (m : ZMod d) = (u : ZMod d) := (ZMod.coe_unitOfCoprime m hmd).symm
  have hr'_cast : (r' : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * (r : ZMod d) := ZMod.natCast_zmod_val _
  have hmr' : m * r' ≡ r [MOD d] := by
    rw [← ZMod.natCast_eq_natCast_iff]
    push_cast
    rw [hm_cast, hr'_cast, ← mul_assoc, Units.mul_inv, one_mul]
  have hr'd : Nat.Coprime r' d := by
    have hcop_mr' : Nat.Coprime (m * r') d := by
      have : (m * r').gcd d = r.gcd d := Nat.ModEq.gcd_eq hmr'
      exact this.trans hrd
    exact (Nat.coprime_mul_iff_left.mp hcop_mr').2
  refine ⟨r', hr'd, fun p => ?_⟩
  rw [← ZMod.natCast_eq_natCast_iff, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [hm_cast, hr'_cast]
  constructor
  · intro h
    calc (p : ZMod d) = (u⁻¹ : (ZMod d)ˣ) * ((u : ZMod d) * (p : ZMod d)) := by
          rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = (u⁻¹ : (ZMod d)ˣ) * (r : ZMod d) := by rw [h]
  · intro h
    calc (u : ZMod d) * (p : ZMod d) = (u : ZMod d) * ((u⁻¹ : (ZMod d)ˣ) * (r : ZMod d)) := by rw [h]
      _ = (r : ZMod d) := by rw [← mul_assoc, Units.mul_inv, one_mul]

private lemma primeFactors_sup_lt_iff {m p : ℕ} (hp : 0 < p) :
    m.primeFactors.sup id < p ↔ ∀ q ∈ m.primeFactors, q < p := by
  constructor
  · intro h q hq
    exact lt_of_le_of_lt (Finset.le_sup (f := id) hq) h
  · intro h
    exact (Finset.sup_lt_iff hp).mpr (fun q hq => h q hq)

private lemma mem_primeFactors_sup_of_nonempty {b : ℕ} (hb : b.primeFactors.Nonempty) :
    b.primeFactors.sup id ∈ b.primeFactors := by
  obtain ⟨q, hq, hmax⟩ := Finset.exists_max_image b.primeFactors id hb
  have heq : b.primeFactors.sup id = q := by
    apply le_antisymm
    · exact Finset.sup_le (fun x hx => hmax x hx)
    · exact Finset.le_sup (f := id) hq
  rw [heq]
  exact hq

private lemma class3_bijection_card {N N' U V d : ℕ} (hV : 1 ≤ V)
    (P : ℕ → Prop) [DecidablePred P]
    (hP_mul : ∀ m p, p.Prime → V < p → (P (m * p) ↔ Nat.Coprime m d ∧ P (m * p))) :
    let P3 (b : ℕ) := (∃ p ∈ b.primeFactors, V < p) ∧ ¬ ((b.primeFactors.sup id) * (b.primeFactors.sup id) ∣ b)
    (((Finset.Ioc N N').filter (fun b => P b ∧ (∀ q ∈ b.primeFactors, U < q) ∧ P3 b)).card : ℝ) =
      ∑ m ∈ (Finset.Icc 1 (N' / V)).filter (fun m => Nat.Coprime m d ∧ ∀ q ∈ m.primeFactors, U < q),
        let L2 := N' / m
        let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
        (((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ P (m * p))).card : ℝ) := by
  intro P3
  let LHS := (Finset.Ioc N N').filter (fun b => P b ∧ (∀ q ∈ b.primeFactors, U < q) ∧ P3 b)
  let Mset := (Finset.Icc 1 (N' / V)).filter (fun m => Nat.Coprime m d ∧ ∀ q ∈ m.primeFactors, U < q)
  let Pset (m : ℕ) :=
    let L2 := N' / m
    let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
    (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ P (m * p))
  suffices hnat : LHS.card = ∑ m ∈ Mset, (Pset m).card by
    have hcast : (LHS.card : ℝ) = ∑ m ∈ Mset, ((Pset m).card : ℝ) := by
      rw [hnat, Nat.cast_sum]
    exact hcast
  rw [← Finset.card_sigma]
  refine Finset.card_bij (fun b _ => ⟨b / b.primeFactors.sup id, b.primeFactors.sup id⟩) ?_ ?_ ?_
  · intro b hb
    simp only [LHS, P3, Finset.mem_filter, Finset.mem_Ioc] at hb
    obtain ⟨⟨hbN, hbN'⟩, hPb, hUb, ⟨p₀, hp₀_pf, hp₀V⟩, hnsq⟩ := hb
    set p := b.primeFactors.sup id
    have hne : b.primeFactors.Nonempty := ⟨p₀, hp₀_pf⟩
    have hp_mem : p ∈ b.primeFactors := mem_primeFactors_sup_of_nonempty hne
    have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors hp_mem
    have hp_dvd : p ∣ b := Nat.dvd_of_mem_primeFactors hp_mem
    have hb_pos : 0 < b := Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp hp_mem).2.2
    have hpV : V < p := lt_of_lt_of_le hp₀V (Finset.le_sup (f := id) hp₀_pf)
    have hpU : U < p := hUb p hp_mem
    set m := b / p
    have hmp : m * p = b := Nat.div_mul_cancel hp_dvd
    have hm_pos : 1 ≤ m := by
      have : 0 < m := Nat.div_pos (Nat.le_of_dvd hb_pos hp_dvd) hp_prime.pos
      omega
    have hm_le : m ≤ N' / V := by
      apply (Nat.le_div_iff_mul_le (by omega : 0 < V)).mpr
      calc m * V ≤ m * p := Nat.mul_le_mul_left m hpV.le
        _ = b := hmp
        _ ≤ N' := hbN'
    have hndvd_m : ¬ p ∣ m := by
      intro hpm
      apply hnsq
      obtain ⟨k, hk⟩ := hpm
      exact ⟨k, by rw [← hmp, hk]; ring⟩
    have hm_pf_sub : m.primeFactors ⊆ b.primeFactors := by
      intro q hq
      have hq_pr := Nat.prime_of_mem_primeFactors hq
      have hq_dvd := Nat.dvd_of_mem_primeFactors hq
      exact Nat.mem_primeFactors.mpr ⟨hq_pr, dvd_trans hq_dvd (Nat.div_dvd_of_dvd hp_dvd), hb_pos.ne'⟩
    have hmU : ∀ q ∈ m.primeFactors, U < q := fun q hq => hUb q (hm_pf_sub hq)
    have hmsup_lt : m.primeFactors.sup id < p := by
      rw [primeFactors_sup_lt_iff hp_prime.pos]
      intro q hq
      have hq_le : q ≤ p := Finset.le_sup (f := id) (hm_pf_sub hq)
      have hq_ne : q ≠ p := by
        intro hqp
        subst hqp
        exact hndvd_m (Nat.dvd_of_mem_primeFactors hq)
      omega
    have hcop_m : Nat.Coprime m d := ((hP_mul m p hp_prime hpV).mp (by rwa [hmp])).1
    have hp_le_L2 : p ≤ N' / m := (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr (by rw [mul_comm, hmp]; exact hbN')
    have hp_gt_Nm : N / m < p := (Nat.div_lt_iff_lt_mul (by omega : 0 < m)).mpr (by rw [mul_comm, hmp]; exact hbN)
    have hp_gt_L1 : min (N' / m) (max U (max V (max (m.primeFactors.sup id) (N / m)))) < p := by
      refine lt_of_le_of_lt (min_le_right _ _) ?_
      simp only [max_lt_iff]
      exact ⟨hpU, hpV, hmsup_lt, hp_gt_Nm⟩
    refine Finset.mem_sigma.mpr ⟨?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hm_pos, hm_le⟩, hcop_m, hmU⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_Ioc.mpr ⟨hp_gt_L1, hp_le_L2⟩, hp_prime, by rwa [hmp]⟩
  · intro b₁ hb₁ b₂ hb₂ heq
    simp only [LHS, P3, Finset.mem_filter] at hb₁ hb₂
    have hp₁ : b₁.primeFactors.sup id ∣ b₁ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_sup_of_nonempty ⟨hb₁.2.2.2.1.choose, hb₁.2.2.2.1.choose_spec.1⟩)
    have hp₂ : b₂.primeFactors.sup id ∣ b₂ :=
      Nat.dvd_of_mem_primeFactors (mem_primeFactors_sup_of_nonempty ⟨hb₂.2.2.2.1.choose, hb₂.2.2.2.1.choose_spec.1⟩)
    have h1 : b₁ / b₁.primeFactors.sup id = b₂ / b₂.primeFactors.sup id := congrArg Sigma.fst heq
    have h2 : b₁.primeFactors.sup id = b₂.primeFactors.sup id := by
      simpa using congrArg Sigma.snd heq
    calc b₁ = (b₁ / b₁.primeFactors.sup id) * b₁.primeFactors.sup id := (Nat.div_mul_cancel hp₁).symm
      _ = (b₂ / b₂.primeFactors.sup id) * b₂.primeFactors.sup id := by rw [h1, h2]
      _ = b₂ := Nat.div_mul_cancel hp₂
  · intro x hx
    rcases x with ⟨m, p⟩
    rw [Finset.mem_sigma] at hx
    obtain ⟨hm_mem, hp_mem⟩ := hx
    simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm_mem
    obtain ⟨⟨hm1, hmle⟩, hcop_m, hmU⟩ := hm_mem
    simp only [Pset, Finset.mem_filter, Finset.mem_Ioc] at hp_mem
    obtain ⟨⟨hpL1, hpL2⟩, hp_prime, hPmp⟩ := hp_mem
    have hmax_lt : max U (max V (max (m.primeFactors.sup id) (N / m))) < p := by
      by_cases hcmp : N' / m ≤ max U (max V (max (m.primeFactors.sup id) (N / m)))
      · rw [min_eq_left hcmp] at hpL1
        omega
      · rw [min_eq_right (le_of_not_ge hcmp)] at hpL1
        exact hpL1
    simp only [max_lt_iff] at hmax_lt
    obtain ⟨hpU, hpV, hmsup_lt, hp_gt_Nm⟩ := hmax_lt
    have hm_pos : 0 < m := by omega
    have hmp_gt_N : N < m * p := by
      have := (Nat.div_lt_iff_lt_mul hm_pos).mp hp_gt_Nm
      rwa [mul_comm]
    have hmp_le_N' : m * p ≤ N' := by
      have := (Nat.le_div_iff_mul_le hm_pos).mp hpL2
      rwa [mul_comm]
    have hpf_eq : (m * p).primeFactors = m.primeFactors ∪ {p} := by
      rw [Nat.primeFactors_mul hm_pos.ne' hp_prime.ne_zero, hp_prime.primeFactors]
    have hsup_eq : (m * p).primeFactors.sup id = p := by
      rw [hpf_eq, Finset.sup_union, Finset.sup_singleton]
      exact max_eq_right (le_of_lt hmsup_lt)
    have hmp_U : ∀ q ∈ (m * p).primeFactors, U < q := by
      intro q hq
      rw [hpf_eq, Finset.mem_union, Finset.mem_singleton] at hq
      rcases hq with hqm | rfl
      · exact hmU q hqm
      · exact hpU
    have hndvd_m : ¬ p ∣ m := by
      intro hpm
      have hpm_pf : p ∈ m.primeFactors := Nat.mem_primeFactors.mpr ⟨hp_prime, hpm, hm_pos.ne'⟩
      have := (primeFactors_sup_lt_iff hp_prime.pos).mp hmsup_lt p hpm_pf
      omega
    have hnsq : ¬ (p * p ∣ m * p) := by
      intro h
      obtain ⟨k, hk⟩ := h
      apply hndvd_m
      exact ⟨k, Nat.eq_of_mul_eq_mul_right hp_prime.pos (by linarith)⟩
    refine ⟨m * p, ?_, ?_⟩
    · simp only [LHS, P3, Finset.mem_filter, Finset.mem_Ioc]
      refine ⟨⟨hmp_gt_N, hmp_le_N'⟩, hPmp, hmp_U, ?_, ?_⟩
      · exact ⟨p, by rw [hpf_eq]; simp, hpV⟩
      · rwa [hsup_eq]
    · simp only [hsup_eq, Nat.mul_div_cancel _ hp_prime.pos]

private lemma class3_m_diff_le {L1 L2 d r_m : ℕ} {err : ℝ}
    (h1L1 : 1 ≤ L1) (hL1L2 : L1 ≤ L2)
    (hb1 : |(((Finset.Icc 1 L1).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L1).filter Nat.Prime).card : ℝ)| ≤ err)
    (hb2 : |(((Finset.Icc 1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L2).filter Nat.Prime).card : ℝ)| ≤ err) :
    |(((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Ioc L1 L2).filter Nat.Prime).card : ℝ)| ≤ 2 * err := by
  have hsplit : ∀ (Q : ℕ → Prop) [DecidablePred Q],
      (((Finset.Ioc L1 L2).filter Q).card : ℝ) =
        (((Finset.Icc 1 L2).filter Q).card : ℝ) - (((Finset.Icc 1 L1).filter Q).card : ℝ) := by
    intro Q _
    have hunion : (Finset.Icc 1 L2).filter Q = (Finset.Icc 1 L1).filter Q ∪ (Finset.Ioc L1 L2).filter Q := by
      ext n
      simp only [Finset.mem_filter, Finset.mem_union, Finset.mem_Icc, Finset.mem_Ioc]
      constructor
      · rintro ⟨⟨h1, h2⟩, hQ⟩
        by_cases hle : n ≤ L1
        · exact Or.inl ⟨⟨h1, hle⟩, hQ⟩
        · exact Or.inr ⟨⟨by omega, h2⟩, hQ⟩
      · rintro (⟨⟨h1, h2⟩, hQ⟩ | ⟨⟨h1, h2⟩, hQ⟩)
        · exact ⟨⟨h1, by omega⟩, hQ⟩
        · exact ⟨⟨by omega, h2⟩, hQ⟩
    have hdisj : Disjoint ((Finset.Icc 1 L1).filter Q) ((Finset.Ioc L1 L2).filter Q) := by
      rw [Finset.disjoint_left]
      intro n h1 h2
      simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc] at h1 h2
      omega
    have hcard : ((Finset.Icc 1 L2).filter Q).card =
        ((Finset.Icc 1 L1).filter Q).card + ((Finset.Ioc L1 L2).filter Q).card := by
      rw [hunion, Finset.card_union_of_disjoint hdisj]
    have hcast : (((Finset.Icc 1 L2).filter Q).card : ℝ) =
        (((Finset.Icc 1 L1).filter Q).card : ℝ) + (((Finset.Ioc L1 L2).filter Q).card : ℝ) := by
      exact_mod_cast hcard
    linarith
  rw [hsplit (fun p => p.Prime ∧ p ≡ r_m [MOD d]), hsplit Nat.Prime]
  set A2 := (((Finset.Icc 1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ)
  set A1 := (((Finset.Icc 1 L1).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ)
  set B2 := (((Finset.Icc 1 L2).filter Nat.Prime).card : ℝ)
  set B1 := (((Finset.Icc 1 L1).filter Nat.Prime).card : ℝ)
  set φ := (1 : ℝ) / (Nat.totient d : ℝ)
  have heq : (A2 - A1) - φ * (B2 - B1) = (A2 - φ * B2) - (A1 - φ * B1) := by ring
  rw [heq]
  calc |(A2 - φ * B2) - (A1 - φ * B1)|
      ≤ |A2 - φ * B2| + |A1 - φ * B1| := abs_sub _ _
    _ ≤ err + err := add_le_add hb2 hb1
    _ = 2 * err := by ring

private lemma rpow_half_le_exp_bound (C_K : ℕ) (hCK : 1 ≤ C_K) :
    ∀ᶠ x : ℝ in atTop,
      2 * (C_K : ℝ) * Real.log (Real.log x) ≤ (Real.log x) ^ ((1 : ℝ) / 2) := by
  have hlo := isLittleO_log_rpow_atTop (show (0 : ℝ) < (1 : ℝ) / 2 by norm_num)
  have hev_u : ∀ᶠ u : ℝ in atTop, 2 * (C_K : ℝ) * Real.log u ≤ u ^ ((1 : ℝ) / 2) := by
    have hbound := hlo.bound (show (0 : ℝ) < 1 / (2 * (C_K : ℝ)) by positivity)
    filter_upwards [hbound, eventually_ge_atTop (1 : ℝ)] with u hu hu1
    rw [Real.norm_of_nonneg (Real.log_nonneg hu1),
        Real.norm_of_nonneg (Real.rpow_nonneg (by linarith) _)] at hu
    have hCK_pos : (0 : ℝ) < 2 * (C_K : ℝ) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hu hCK_pos.le
    have hsimp : 2 * (C_K : ℝ) * (1 / (2 * (C_K : ℝ)) * u ^ ((1 : ℝ) / 2)) = u ^ ((1 : ℝ) / 2) := by
      field_simp
    linarith
  exact Real.tendsto_log_atTop.eventually hev_u

private lemma pow_le_exp_rpow_half (M : ℕ) (c : ℝ) :
    ∀ᶠ x : ℝ in atTop, c * (Real.log x) ^ M ≤ Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) := by
  have hlo : (fun t : ℝ => t ^ (2 * M)) =o[atTop] Real.exp := isLittleO_pow_exp_atTop
  have hev_t : ∀ᶠ t : ℝ in atTop, max c 1 * t ^ (2 * M) ≤ Real.exp t := by
    have hcpos : 0 < max c 1 := lt_of_lt_of_le (by norm_num) (le_max_right c 1)
    have hbound := hlo.bound (show (0 : ℝ) < 1 / max c 1 by positivity)
    filter_upwards [hbound, eventually_ge_atTop (0 : ℝ)] with t ht ht0
    rw [Real.norm_of_nonneg (pow_nonneg ht0 _), Real.norm_of_nonneg (Real.exp_pos t).le] at ht
    have hmul := mul_le_mul_of_nonneg_left ht hcpos.le
    have hsimp : max c 1 * (1 / max c 1 * Real.exp t) = Real.exp t := by field_simp
    linarith
  have htend : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
    (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
  filter_upwards [htend.eventually hev_t, Real.tendsto_log_atTop.eventually (eventually_ge_atTop (1 : ℝ))] with x hx hlog1
  have hsq : ((Real.log x) ^ ((1 : ℝ) / 2)) ^ (2 * M) = (Real.log x) ^ M := by
    rw [pow_mul]
    have h2 : ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log x := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith : 0 ≤ Real.log x)]
      norm_num
    rw [h2]
  rw [hsq] at hx
  have hc_le : c * (Real.log x) ^ M ≤ max c 1 * (Real.log x) ^ M :=
    mul_le_mul_of_nonneg_right (le_max_left c 1) (pow_nonneg (by linarith) _)
  exact le_trans hc_le hx

end Helpers

private theorem rough_sw_of_rankin_prime : RankinSmooth → PrimeAPSW → RoughSW := by
  intro h1 h2 A B
  set K : ℕ := A + 2
  set C_K : ℕ := 20 * K + 400
  set A' : ℕ := 2 * (A + 4)
  set B' : ℕ := 2 * B
  have hK1 : 1 ≤ K := by omega
  have hCK1 : 1 ≤ C_K := by omega
  obtain ⟨Y₀, hY₀⟩ := Filter.eventually_atTop.mp (h2 A' B')
  have hev_V_log : ∀ᶠ x : ℝ in atTop,
      let V := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
      Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) ≤ (V : ℝ) := by
    have htend : Tendsto (fun x : ℝ => (Real.log x) ^ ((1 : ℝ) / 2)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop
    filter_upwards [rpow_half_le_exp_bound C_K hCK1,
      Real.tendsto_log_atTop.eventually (eventually_ge_atTop (Real.exp 1)),
      htend.eventually (eventually_ge_atTop (1 : ℝ))] with x hbound hloge ht1
    dsimp only
    have hlog_pos : 0 < Real.log x := lt_of_lt_of_le (Real.exp_pos 1) hloge
    have hll_pos : 0 < Real.log (Real.log x) := by
      have := Real.log_le_log (Real.exp_pos 1) hloge
      rw [Real.log_exp] at this
      linarith
    have hden_pos : 0 < (C_K : ℝ) * Real.log (Real.log x) := by positivity
    have hdiv_ge : 2 * (Real.log x) ^ ((1 : ℝ) / 2) ≤
        Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) := by
      rw [le_div_iff₀ hden_pos]
      have hsq : (Real.log x) ^ ((1 : ℝ) / 2) * (Real.log x) ^ ((1 : ℝ) / 2) = Real.log x := by
        rw [← Real.rpow_add hlog_pos]
        norm_num
      have hmul := mul_le_mul_of_nonneg_left hbound (Real.rpow_nonneg hlog_pos.le ((1 : ℝ) / 2))
      linarith only [hmul, hsq]
    have hexp_ge : Real.exp (2 * (Real.log x) ^ ((1 : ℝ) / 2)) ≤
        Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := Real.exp_le_exp.mpr hdiv_ge
    set E := Real.exp ((Real.log x) ^ ((1 : ℝ) / 2))
    have hE2 : 2 ≤ E := by
      have : Real.exp 1 ≤ E := Real.exp_le_exp.mpr ht1
      linarith [Real.add_one_le_exp (1 : ℝ)]
    have hE2_le : E + 1 ≤ Real.exp (2 * (Real.log x) ^ ((1 : ℝ) / 2)) := by
      have hsq : Real.exp (2 * (Real.log x) ^ ((1 : ℝ) / 2)) = E * E := by
        dsimp [E]; rw [← Real.exp_add]; ring_nf
      rw [hsq]
      nlinarith
    have hfl := Nat.lt_floor_add_one (Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))))
    linarith
  have hev_V_le_x10 : ∀ᶠ x : ℝ in atTop,
      let V := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
      (V : ℝ) ≤ x ^ ((1 : ℝ) / 10) := by
    have hev_ll : ∀ᶠ x : ℝ in atTop, (10 : ℝ) ≤ (C_K : ℝ) * Real.log (Real.log x) := by
      have htend : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
        Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
      filter_upwards [htend.eventually (eventually_ge_atTop (10 : ℝ))] with x hx
      have hCK1r : (1 : ℝ) ≤ (C_K : ℝ) := by exact_mod_cast hCK1
      nlinarith
    filter_upwards [hev_ll, eventually_gt_atTop (1 : ℝ)] with x hx hx1
    dsimp only
    have hlog_pos : 0 < Real.log x := Real.log_pos hx1
    have hdiv_le : Real.log x / ((C_K : ℝ) * Real.log (Real.log x)) ≤ Real.log x / 10 :=
      div_le_div_of_nonneg_left hlog_pos.le (by norm_num) hx
    calc (⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊ : ℝ)
        ≤ Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x))) := Nat.floor_le (Real.exp_pos _).le
      _ ≤ Real.exp (Real.log x / 10) := Real.exp_le_exp.mpr hdiv_le
      _ = x ^ ((1 : ℝ) / 10) := by
          rw [Real.rpow_def_of_pos (by linarith : 0 < x)]
          ring_nf
  have hev_V_Y0 : ∀ᶠ x : ℝ in atTop,
      max Y₀ 16 ≤ Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) := by
    have htend : Tendsto (fun x : ℝ => Real.exp ((Real.log x) ^ ((1 : ℝ) / 2))) atTop atTop :=
      Real.tendsto_exp_atTop.comp ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2)).comp Real.tendsto_log_atTop)
    exact htend.eventually (eventually_ge_atTop (max Y₀ 16))
  have hev_log_big : ∀ᶠ x : ℝ in atTop,
      16 * (1 + Real.log (4 * x)) ≤ (Real.log x) ^ 4 ∧ 8 ≤ (Real.log x) ^ 2 ∧ 2 ≤ Real.log x := by
    filter_upwards [Real.tendsto_log_atTop.eventually (eventually_ge_atTop (16 : ℝ)),
      eventually_gt_atTop (1 : ℝ)] with x hlog hx1
    have hlog4 : Real.log 4 ≤ 2 := by
      have : Real.log 4 = 2 * Real.log 2 := by
        have : (4 : ℝ) = 2 ^ 2 := by norm_num
        rw [this, Real.log_pow]; ring
      rw [this]
      have hlog2 : Real.log 2 < 1 := by
        rw [Real.log_lt_iff_lt_exp (by norm_num)]
        linarith [Real.exp_one_gt_d9]
      linarith
    have hlog4x : Real.log (4 * x) = Real.log 4 + Real.log x :=
      Real.log_mul (by norm_num) (by linarith)
    refine ⟨?_, ?_, by linarith⟩
    · rw [hlog4x]
      nlinarith [sq_nonneg (Real.log x - 16), sq_nonneg (Real.log x)]
    · nlinarith
  filter_upwards [h1 K hK1, hev_V_log, hev_V_le_x10, hev_V_Y0, hev_log_big,
    pow_le_exp_rpow_half B 2, pow_le_exp_rpow_half A 8,
    eventually_ge_atTop (1 : ℝ)] with x hx1 hVlog hVx10 hVY0 hlogbig hpowB hpowA hx_ge1
  set V : ℕ := ⌊Real.exp (Real.log x / ((C_K : ℝ) * Real.log (Real.log x)))⌋₊
  have hV_real : Real.exp ((Real.log x) ^ ((1 : ℝ) / 2)) ≤ (V : ℝ) := hVlog
  have hV16 : (16 : ℝ) ≤ (V : ℝ) := le_trans (le_trans (le_max_right Y₀ 16) hVY0) hV_real
  have hV1 : 1 ≤ V := by
    have : (1 : ℝ) ≤ (V : ℝ) := by linarith
    exact_mod_cast this
  have hV_Y0 : Y₀ ≤ (V : ℝ) := le_trans (le_trans (le_max_left Y₀ 16) hVY0) hV_real
  have hlogx_ge2 : 2 ≤ Real.log x := hlogbig.2.2
  have hlogx_pos : 0 < Real.log x := by linarith
  have hlogV_ge : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (V : ℝ) := by
    have := Real.log_le_log (Real.exp_pos _) hV_real
    rwa [Real.log_exp] at this
  have hlogV_pos : 0 < Real.log (V : ℝ) := lt_of_lt_of_le (Real.rpow_pos_of_pos hlogx_pos _) hlogV_ge
  intro N N' U d r hN_lo hNN' _hN'4N hN'_hi _hU_hi hd1 hd_le hrd
  have hV_le_N' : (V : ℝ) ≤ (N' : ℝ) :=
    le_trans hVx10 (le_trans hN_lo (by exact_mod_cast hNN'))
  have hd_lt_V : d < V := by
    have hd_lt_r : (d : ℝ) < (V : ℝ) := by
      have hpos : 0 < (Real.log x) ^ B := pow_pos hlogx_pos B
      linarith
    exact_mod_cast hd_lt_r
  let P1 (b : ℕ) : Prop := ∀ p ∈ b.primeFactors, p ≤ V
  let P2 (b : ℕ) : Prop := (∃ p ∈ b.primeFactors, V < p) ∧ ((b.primeFactors.sup id) * (b.primeFactors.sup id) ∣ b)
  let P3 (b : ℕ) : Prop := (∃ p ∈ b.primeFactors, V < p) ∧ ¬ ((b.primeFactors.sup id) * (b.primeFactors.sup id) ∣ b)
  let diff_on (Q : ℕ → Prop) [DecidablePred Q] : ℝ :=
    (∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ (∀ p ∈ b.primeFactors, U < p) ∧ Q b), (1 : ℝ)) -
    ((1 : ℝ) / (Nat.totient d : ℝ)) *
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ Q b), (1 : ℝ))
  have hsplit_sum : ∀ (R : ℕ → Prop) [DecidablePred R],
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) =
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b), (1 : ℝ)) +
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b), (1 : ℝ)) +
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P3 b), (1 : ℝ)) := by
    intro R _
    simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
    have hdisj12 : Disjoint
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b))
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b)) := by
      rw [Finset.disjoint_left]
      intro b h1b h2b
      simp only [Finset.mem_filter, P1, P2] at h1b h2b
      obtain ⟨p, hp, hpV⟩ := h2b.2.2.2.1
      have := h1b.2.2.2 p hp
      omega
    have hdisj12_3 : Disjoint
        (((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b)) ∪
         ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b)))
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P3 b)) := by
      rw [Finset.disjoint_left]
      intro b h12 h3b
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P3] at h12 h3b
      rcases h12 with h1b | h2b
      · obtain ⟨p, hp, hpV⟩ := h3b.2.2.2.1
        have := h1b.2.2.2 p hp
        omega
      · exact h3b.2.2.2.2 h2b.2.2.2.2
    have hunion : (Finset.Ioc N N').filter (fun b => R b ∧ ∀ p ∈ b.primeFactors, U < p) =
        (((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b)) ∪
         ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b))) ∪
        ((Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P3 b)) := by
      ext b
      simp only [Finset.mem_union, Finset.mem_filter, P1, P2, P3]
      constructor
      · rintro ⟨hbI, hRb, hUb⟩
        by_cases h1b : ∀ p ∈ b.primeFactors, p ≤ V
        · exact Or.inl (Or.inl ⟨hbI, hRb, hUb, h1b⟩)
        · have hex : ∃ p ∈ b.primeFactors, V < p := by
            by_contra hno
            apply h1b
            intro p hp
            by_contra hgt
            exact hno ⟨p, hp, by omega⟩
          by_cases hsq : b.primeFactors.sup id * b.primeFactors.sup id ∣ b
          · exact Or.inl (Or.inr ⟨hbI, hRb, hUb, hex, hsq⟩)
          · exact Or.inr ⟨hbI, hRb, hUb, hex, hsq⟩
      · rintro ((⟨hbI, hRb, hUb, _⟩ | ⟨hbI, hRb, hUb, _⟩) | ⟨hbI, hRb, hUb, _⟩) <;> exact ⟨hbI, hRb, hUb⟩
    rw [hunion, Finset.card_union_of_disjoint hdisj12_3, Finset.card_union_of_disjoint hdisj12]
    push_cast
    ring
  have htotal_eq :
      (∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) -
      ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ ∀ p ∈ b.primeFactors, U < p), (1 : ℝ)) =
      diff_on P1 + diff_on P2 + diff_on P3 := by
    rw [hsplit_sum (fun b => b ≡ r [MOD d]), hsplit_sum (fun b => Nat.Coprime b d)]
    dsimp only [diff_on]
    ring
  have hphi_ge1 : (1 : ℝ) ≤ (Nat.totient d : ℝ) := by
    exact_mod_cast Nat.totient_pos.mpr (by omega : 0 < d)
  have hinv_phi_le1 : (1 : ℝ) / (Nat.totient d : ℝ) ≤ 1 := div_le_one_of_le₀ hphi_ge1 (by positivity)
  have hdiff1 : |diff_on P1| ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
    have hsub : ∀ (R : ℕ → Prop) [DecidablePred R],
        (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b) ⊆
        (Finset.Icc 1 N').filter P1 := by
      intro R _ b hb
      simp only [Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hb ⊢
      exact ⟨⟨by omega, hb.1.2⟩, hb.2.2.2⟩
    have hcard_le : (((Finset.Icc 1 N').filter P1).card : ℝ) ≤ (N' : ℝ) / Real.log x ^ K :=
      hx1 N' (le_trans hN_lo (by exact_mod_cast hNN')) hN'_hi
    have h1a : ∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b), (1 : ℝ) ≤
        (N' : ℝ) / Real.log x ^ K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact le_trans (by exact_mod_cast Finset.card_le_card (hsub _)) hcard_le
    have h1b : ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b), (1 : ℝ)) ≤
        (N' : ℝ) / Real.log x ^ K := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P1 b)).card : ℝ)
          ≤ 1 * (((Finset.Icc 1 N').filter P1).card : ℝ) :=
            mul_le_mul hinv_phi_le1 (by exact_mod_cast Finset.card_le_card (hsub _)) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (N' : ℝ) / Real.log x ^ K := by linarith
    have hK_le : (N' : ℝ) / Real.log x ^ K ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
      have hpowK : Real.log x ^ K = Real.log x ^ A * Real.log x ^ 2 := by
        dsimp [K]; rw [pow_add]
      rw [hpowK]
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N') (by positivity)
      have : 4 ≤ Real.log x ^ 2 := by linarith [hlogbig.2.1]
      nlinarith [pow_pos hlogx_pos A]
    exact le_trans (abs_sub_le_of_nonneg_le (Finset.sum_nonneg (fun _ _ => by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) h1a h1b) hK_le
  have hdiff2 : |diff_on P2| ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
    let S2 := (Finset.Icc 1 N').filter (fun b => ∃ p ∈ b.primeFactors, V < p ∧ p * p ∣ b)
    have hsub : ∀ (R : ℕ → Prop) [DecidablePred R],
        (Finset.Ioc N N').filter (fun b => R b ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b) ⊆ S2 := by
      intro R _ b hb
      simp only [S2, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc, P2] at hb ⊢
      obtain ⟨⟨hbN, hbN'⟩, _, _, ⟨p₀, hp₀_pf, hp₀V⟩, hsq⟩ := hb
      refine ⟨⟨by omega, hbN'⟩, b.primeFactors.sup id, mem_primeFactors_sup_of_nonempty ⟨p₀, hp₀_pf⟩,
        lt_of_lt_of_le hp₀V (Finset.le_sup (f := id) hp₀_pf), hsq⟩
    have hcard_le : (S2.card : ℝ) ≤ (N' : ℝ) / (V : ℝ) := card_sq_large_prime_le N' V hV1
    have h2a : ∑ _b ∈ (Finset.Ioc N N').filter (fun b => b ≡ r [MOD d] ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b), (1 : ℝ) ≤
        (N' : ℝ) / (V : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      exact le_trans (by exact_mod_cast Finset.card_le_card (hsub _)) hcard_le
    have h2b : ((1 : ℝ) / (Nat.totient d : ℝ)) *
        (∑ _b ∈ (Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b), (1 : ℝ)) ≤
        (N' : ℝ) / (V : ℝ) := by
      rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      calc ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Ioc N N').filter (fun b => Nat.Coprime b d ∧ (∀ p ∈ b.primeFactors, U < p) ∧ P2 b)).card : ℝ)
          ≤ 1 * (S2.card : ℝ) :=
            mul_le_mul hinv_phi_le1 (by exact_mod_cast Finset.card_le_card (hsub _)) (Nat.cast_nonneg _) (by positivity)
        _ ≤ (N' : ℝ) / (V : ℝ) := by linarith
    have hV_le : (N' : ℝ) / (V : ℝ) ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
      apply div_le_div_of_nonneg_left (Nat.cast_nonneg N') (by positivity)
      have : 4 * Real.log x ^ A ≤ 8 * Real.log x ^ A := by linarith [pow_pos hlogx_pos A]
      linarith [hpowA, hV_real]
    exact le_trans (abs_sub_le_of_nonneg_le (Finset.sum_nonneg (fun _ _ => by positivity))
      (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => by positivity))) h2a h2b) hV_le
  have hdiff3 : |diff_on P3| ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
    let Mset := (Finset.Icc 1 (N' / V)).filter (fun m => Nat.Coprime m d ∧ ∀ q ∈ m.primeFactors, U < q)
    have hP_mod : ∀ m p, p.Prime → V < p → (m * p ≡ r [MOD d] ↔ Nat.Coprime m d ∧ m * p ≡ r [MOD d]) := by
      intro m p _ _
      constructor
      · intro hmod
        have hcop_mp : Nat.Coprime (m * p) d := by
          have : (m * p).gcd d = r.gcd d := Nat.ModEq.gcd_eq hmod
          exact this.trans hrd
        exact ⟨(Nat.coprime_mul_iff_left.mp hcop_mp).1, hmod⟩
      · exact And.right
    have hP_cop : ∀ m p, p.Prime → V < p → (Nat.Coprime (m * p) d ↔ Nat.Coprime m d ∧ Nat.Coprime (m * p) d) := by
      intro m p _ _
      constructor
      · intro hcop; exact ⟨(Nat.coprime_mul_iff_left.mp hcop).1, hcop⟩
      · exact And.right
    have hbij1 := class3_bijection_card (N := N) (N' := N') (U := U) (V := V) (d := d) hV1
      (fun b => b ≡ r [MOD d]) hP_mod
    have hbij2 := class3_bijection_card (N := N) (N' := N') (U := U) (V := V) (d := d) hV1
      (fun b => Nat.Coprime b d) hP_cop
    have hdiff3_eq : diff_on P3 =
        ∑ m ∈ Mset,
          let L2 := N' / m
          let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
          ((((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ m * p ≡ r [MOD d])).card : ℝ) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) *
              (((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ Nat.Coprime (m * p) d)).card : ℝ)) := by
      dsimp only [diff_on]
      simp only [Finset.sum_const, nsmul_eq_mul, mul_one]
      rw [hbij1, hbij2, Finset.mul_sum, ← Finset.sum_sub_distrib]
    rw [hdiff3_eq]
    have hterm_bound : ∀ m ∈ Mset,
        let L2 := N' / m
        let L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
        |(((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ m * p ≡ r [MOD d])).card : ℝ) -
          ((1 : ℝ) / (Nat.totient d : ℝ)) *
            (((Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ Nat.Coprime (m * p) d)).card : ℝ)| ≤
          2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4) := by
      intro m hm
      dsimp only
      simp only [Mset, Finset.mem_filter, Finset.mem_Icc] at hm
      obtain ⟨⟨hm1, hmle⟩, hcop_m, _⟩ := hm
      set L2 := N' / m
      set L1 := min L2 (max U (max V (max (m.primeFactors.sup id) (N / m))))
      have hV_le_L2 : V ≤ L2 := by
        apply (Nat.le_div_iff_mul_le (by omega : 0 < m)).mpr
        calc V * m = m * V := Nat.mul_comm V m
          _ ≤ (N' / V) * V := Nat.mul_le_mul_right V hmle
          _ ≤ N' := Nat.div_mul_le_self N' V
      have hV_le_L1 : V ≤ L1 := le_min hV_le_L2 (le_trans (le_max_left _ _) (le_max_right _ _))
      have hL1_le_L2 : L1 ≤ L2 := min_le_left _ _
      obtain ⟨r_m, hr_m_cop, hr_m_iff⟩ := exists_coprime_inv_mod hd1 hcop_m hrd
      have hfilt1 : (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ m * p ≡ r [MOD d]) =
          (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d]) := by
        refine Finset.filter_congr (fun p _ => ?_)
        exact and_congr_right (fun _ => hr_m_iff p)
      have hfilt2 : (Finset.Ioc L1 L2).filter (fun p => p.Prime ∧ Nat.Coprime (m * p) d) =
          (Finset.Ioc L1 L2).filter Nat.Prime := by
        refine Finset.filter_congr (fun p hp => ?_)
        have hpV : V < p := lt_of_le_of_lt hV_le_L1 (Finset.mem_Ioc.mp hp).1
        constructor
        · exact And.left
        · intro hp_prime
          refine ⟨hp_prime, Nat.coprime_mul_iff_left.mpr ⟨hcop_m, ?_⟩⟩
          rw [hp_prime.coprime_iff_not_dvd]
          intro hpd
          have : p ≤ d := Nat.le_of_dvd (by omega) hpd
          omega
      rw [hfilt1, hfilt2]
      have hSW_at : ∀ L : ℕ, V ≤ L → L ≤ L2 →
          |(((Finset.Icc 1 L).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
            ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L).filter Nat.Prime).card : ℝ)| ≤
            ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4) := by
        intro L hVL hLL2
        have hLY0 : Y₀ ≤ (L : ℝ) := le_trans hV_Y0 (by exact_mod_cast hVL)
        have hlogL_ge : (Real.log x) ^ ((1 : ℝ) / 2) ≤ Real.log (L : ℝ) :=
          le_trans hlogV_ge (Real.log_le_log (by exact_mod_cast (by omega : 0 < V)) (by exact_mod_cast hVL))
        have hlog_sq : Real.log x ≤ (Real.log (L : ℝ)) ^ 2 := by
          have h1 : ((Real.log x) ^ ((1 : ℝ) / 2)) ^ 2 = Real.log x := by
            rw [← Real.rpow_natCast, ← Real.rpow_mul hlogx_pos.le]; norm_num
          rw [← h1]
          exact pow_le_pow_left₀ (Real.rpow_nonneg hlogx_pos.le _) hlogL_ge 2
        have hd_le_L : (d : ℝ) ≤ (Real.log (L : ℝ)) ^ B' := by
          calc (d : ℝ) ≤ (Real.log x) ^ B := hd_le
            _ ≤ ((Real.log (L : ℝ)) ^ 2) ^ B := pow_le_pow_left₀ hlogx_pos.le hlog_sq B
            _ = (Real.log (L : ℝ)) ^ B' := by dsimp [B']; rw [← pow_mul]
        have hsw := hY₀ (L : ℝ) hLY0 d r_m hd1 hd_le_L hr_m_cop
        rw [Nat.floor_natCast] at hsw
        have hpow_le : (Real.log x) ^ (A + 4) ≤ (Real.log (L : ℝ)) ^ A' := by
          calc (Real.log x) ^ (A + 4) ≤ ((Real.log (L : ℝ)) ^ 2) ^ (A + 4) :=
                pow_le_pow_left₀ hlogx_pos.le hlog_sq (A + 4)
            _ = (Real.log (L : ℝ)) ^ A' := by dsimp [A']; rw [← pow_mul]
        have hL_le : (L : ℝ) ≤ (N' : ℝ) / (m : ℝ) :=
          le_trans (by exact_mod_cast hLL2) (Nat.cast_div_le (m := N') (n := m) (α := ℝ))
        calc |(((Finset.Icc 1 L).filter (fun p => p.Prime ∧ p ≡ r_m [MOD d])).card : ℝ) -
              ((1 : ℝ) / (Nat.totient d : ℝ)) * (((Finset.Icc 1 L).filter Nat.Prime).card : ℝ)|
            ≤ (L : ℝ) / (Real.log (L : ℝ)) ^ A' := hsw
          _ ≤ ((N' : ℝ) / (m : ℝ)) / (Real.log x) ^ (A + 4) := by
              exact div_le_div₀ (by positivity) hL_le (pow_pos hlogx_pos _) hpow_le
      have hres := class3_m_diff_le (le_trans hV1 hV_le_L1) hL1_le_L2
        (hSW_at L1 hV_le_L1 hL1_le_L2) (hSW_at L2 hV_le_L2 le_rfl)
      have heq : 2 * ((N' : ℝ) / (m : ℝ) / Real.log x ^ (A + 4)) =
          2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4) := by ring
      linarith only [hres, heq]
    have hMset_sub : Mset ⊆ Finset.Icc 1 (N' / V) := Finset.filter_subset _ _
    have hharm : ∑ m ∈ Finset.Icc 1 (N' / V), (1 : ℝ) / (m : ℝ) ≤ 1 + Real.log (4 * x) := by
      have hNV1 : 1 ≤ N' / V := by
        have hVN' : V ≤ N' := by exact_mod_cast hV_le_N'
        exact Nat.div_pos hVN' (by omega)
      calc ∑ m ∈ Finset.Icc 1 (N' / V), (1 : ℝ) / (m : ℝ)
          ≤ 1 + Real.log ((N' / V : ℕ) : ℝ) := harmonic_sum_le (N' / V) hNV1
        _ ≤ 1 + Real.log (4 * x) := by
            have hle1 : ((N' / V : ℕ) : ℝ) ≤ (N' : ℝ) := by exact_mod_cast Nat.div_le_self N' V
            have hpos1 : (0 : ℝ) < ((N' / V : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < N' / V)
            linarith [Real.log_le_log hpos1 (le_trans hle1 hN'_hi)]
    calc |∑ m ∈ Mset, _|
        ≤ ∑ m ∈ Mset, |_| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ m ∈ Mset, (2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4)) :=
          Finset.sum_le_sum (fun m hm => hterm_bound m hm)
      _ ≤ ∑ m ∈ Finset.Icc 1 (N' / V), (2 * ((N' : ℝ) / (m : ℝ)) / Real.log x ^ (A + 4)) :=
          Finset.sum_le_sum_of_subset_of_nonneg hMset_sub (fun _ _ _ => by positivity)
      _ = (2 * (N' : ℝ) / Real.log x ^ (A + 4)) * ∑ m ∈ Finset.Icc 1 (N' / V), (1 : ℝ) / (m : ℝ) := by
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl (fun m _ => by ring)
      _ ≤ (2 * (N' : ℝ) / Real.log x ^ (A + 4)) * (1 + Real.log (4 * x)) :=
          mul_le_mul_of_nonneg_left hharm (by positivity)
      _ ≤ (N' : ℝ) / (4 * Real.log x ^ A) := by
          have hpow : Real.log x ^ (A + 4) = Real.log x ^ A * Real.log x ^ 4 := pow_add _ _ _
          rw [hpow]
          have h4pos : 0 < 4 * Real.log x ^ A := by positivity
          have hA4pos : 0 < Real.log x ^ A * Real.log x ^ 4 := by positivity
          rw [mul_comm, ← mul_div_assoc, div_le_div_iff₀ hA4pos h4pos]
          have h16 : 8 * (1 + Real.log (4 * x)) ≤ Real.log x ^ 4 := by
            have h1 := hlogbig.1
            have h2 : 0 ≤ 1 + Real.log (4 * x) := by
              have : 1 ≤ 4 * x := by linarith
              linarith [Real.log_nonneg this]
            linarith only [h1, h2]
          have hN'nn : 0 ≤ (N' : ℝ) := Nat.cast_nonneg N'
          have hAp : 0 ≤ Real.log x ^ A := (pow_pos hlogx_pos A).le
          have hstep1 : 8 * (1 + Real.log (4 * x)) * ((N' : ℝ) * Real.log x ^ A) ≤
              Real.log x ^ 4 * ((N' : ℝ) * Real.log x ^ A) :=
            mul_le_mul_of_nonneg_right h16 (mul_nonneg hN'nn hAp)
          linarith only [hstep1]
  rw [htotal_eq]
  have htri : |diff_on P1 + diff_on P2 + diff_on P3| ≤ |diff_on P1| + |diff_on P2| + |diff_on P3| := by
    linarith only [abs_add_le (diff_on P1 + diff_on P2) (diff_on P3), abs_add_le (diff_on P1) (diff_on P2)]
  have hsum_le : (N' : ℝ) / (4 * Real.log x ^ A) + (N' : ℝ) / (4 * Real.log x ^ A) +
      (N' : ℝ) / (4 * Real.log x ^ A) ≤ (N' : ℝ) / Real.log x ^ A := by
    have hnn : 0 ≤ (N' : ℝ) / Real.log x ^ A := by positivity
    have heq : (N' : ℝ) / (4 * Real.log x ^ A) = (1 / 4 : ℝ) * ((N' : ℝ) / Real.log x ^ A) := by ring
    rw [heq]
    linarith
  linarith

end SubRoughSW

namespace SubTypeII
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

private theorem stopped_typeII_of_rough_sw_bilinear : RoughSW → H4 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1.H3 := by
  intro h1 h4 c r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ hc0 hc2
    hr1 hrr hr2 hs1 hss hs2 ht1 htt ht2 hm1 hmm hm2 rough ε hε
  obtain ⟨B, A', ev_h4⟩ := h4 r₁ r₂ s₁ s₂ t₁ t₂ m₁ m₂ 6
    hr1 hrr hr2 hs1 hss hs2 ht1 htt ht2 hm1 hmm hm2 (by norm_num) rough 170
  have ev_h1 := h1 (A' + 1) B
  have hαr_pos : (0 : ℝ) < 1249 / 40000 := by norm_num
  have hαs_pos : (0 : ℝ) < 1247 / 80000 := by norm_num
  have hαm_pos : (0 : ℝ) < 293 / 625 := by norm_num
  have ev_log_big : ∀ᶠ x : ℝ in atTop,
      max (max (27 : ℝ) (36 / ε)) (100000 / ε) ≤ Real.log x :=
    Real.tendsto_log_atTop.eventually_ge_atTop _
  filter_upwards [ev_h1, ev_h4, ev_z0_big_aux, ev_z0z_aux, ev_w_lb_aux, ev_zw_X_aux hc0,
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
    x hx_h1 hx_h4 hx_z0 hx_z0z hx_wlb hx_zwX hx_z7 hx_Blo hx_Bhi_pow
    hx_sm_err hx_log_big hx_log2x hx_X_inv hx_w_big hxr hxs hxm hx10_ge4 hx_w4 hx_z4 hx_e2
  dsimp only
  have hx1 : 1 < x := lt_of_lt_of_le (by linarith [Real.add_one_le_exp (2 : ℝ)]) hx_e2
  have hx0 : 0 < x := by linarith only [hx1]
  have hlog27 : 27 ≤ Real.log x := le_trans (le_trans (le_max_left _ _) (le_max_left _ _)) hx_log_big
  have hlog_36 : 36 / ε ≤ Real.log x := le_trans (le_trans (le_max_right _ _) (le_max_left _ _)) hx_log_big
  have hlog_100k : 100000 / ε ≤ Real.log x := le_trans (le_max_right _ _) hx_log_big
  have hlog_pos : 0 < Real.log x := by linarith only [hlog27]
  set Ir := Finset.Ioc ⌊r₁ * x ^ (1249 / 40000 : ℝ)⌋₊ ⌊r₂ * x ^ (1249 / 40000 : ℝ)⌋₊
  set Is := Finset.Ioc ⌊s₁ * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊s₂ * x ^ (1247 / 80000 : ℝ)⌋₊
  set It := Finset.Ioc ⌊t₁ * x ^ (1247 / 80000 : ℝ)⌋₊ ⌊t₂ * x ^ (1247 / 80000 : ℝ)⌋₊
  set Im0 := Finset.Ioc ⌊m₁ * x ^ (293 / 625 : ℝ)⌋₊ ⌊m₂ * x ^ (293 / 625 : ℝ)⌋₊
  set Im := if rough then Im0.filter (fun m => ∃ q ∈ m.primeFactors, ⌊x ^ (0.2844 : ℝ)⌋₊ < q) else Im0
  have hIm_sub : Im ⊆ Im0 := by
    dsimp [Im]
    split_ifs
    · exact Finset.filter_subset _ _
    · exact Finset.Subset.rfl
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
    have : (1 : ℝ) < (m : ℝ) := lt_of_le_of_lt (by nlinarith only [hm1, hxm]) ((Nat.floor_lt (by positivity)).mp (Finset.mem_Ioc.mp (hIm_sub hm)).1)
    exact_mod_cast this.le
  have hIm_tot : ∑ m ∈ Im, (1 : ℝ) / (Nat.totient m : ℝ) ≤ 4 :=
    le_trans (Finset.sum_le_sum_of_subset_of_nonneg hIm_sub (fun _ _ _ => by positivity))
      (sum_Ioc_inv_totient_le hm1 hm2 hxm)
  have htot : ∑ u ∈ Ir ×ˢ (Is ×ˢ (It ×ˢ Im)),
      (1 : ℝ) / (Nat.totient (u.1 * u.2.1 * u.2.2.1 * u.2.2.2) : ℝ) ≤ 256 :=
    sum_box_inv_totient_le Ir Is It Im
      (sum_Ioc_inv_totient_le hr1 hr2 hxr) (sum_Ioc_inv_totient_le hs1 hs2 hxs)
      (sum_Ioc_inv_totient_le ht1 ht2 hxs) hIm_tot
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
      hx_h1 hx_h4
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
      hx_h1 hx_h4

end SubTypeII

end InternalHelpers

theorem main : H1 → H2 → H3 → H4 →
    OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1.H3 :=
  fun h1 h2 h3 h4 =>
    SubTypeII.stopped_typeII_of_rough_sw_bilinear
      (SubRoughSW.rough_sw_of_rankin_prime
        SubRankin.rankin_smooth_bound
        (SubDirichletSW.prime_ap_sw_of_primitive
          (SubLP.primitive_sw_of_lp_siegel_ef h1 h2 h3)
          SubPP.proper_prime_power_bound))
      h4

end OMA.R_Erdos1057_erdos_1057_variants_lichtman_lower_bound_R2_H2_R2_H2_R1_H1_R1_H2_R1_H3_R1
