import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.ModularForms.Discriminant
import Mathlib.NumberTheory.LegendreSymbol.QuadraticChar.Basic
import Mathlib.NumberTheory.Divisors

-- Credit: @bigdegenenergy

/-!
Deuring-Hurwitz and weight-12 cusp-form reduction of the Birch / Eichler-Selberg trace formula
for `RamanujanTau.τ`.

For every prime `p >= 5`, let `t(a, b) = ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)`
and let `P10(n, u) = u^10 - 9 n u^8 + 28 n^2 u^6 - 35 n^3 u^4 + 15 n^4 u^2 - n^5`.
Let `hurwitz12 D` denote `12 * H(D)`, where `H(D)` is the Hurwitz class number (with
`hurwitz12 0 = -1`, and for `D >= 1`, the weighted count of reduced positive-definite binary
quadratic forms `(a, b, c)` of discriminant `-D` with weights `4`, `6`, `12`).

We split the smooth Weierstrass trace formula into three independent hypotheses:
* `H1`: Hasse's bound `t(a, b) ^ 2 < 4 * p` for every smooth affine Weierstrass curve over
  `ZMod p` (`p >= 5`).
* `H2`: Deuring's trace-fiber count `24 * #{(a, b) smooth : t(a, b) = t} = (p - 1) * hurwitz12 (4p - t^2)`
  for every `t` with `t ^ 2 < 4 * p`.
* `H3`: Modularity of the weight-12 Hurwitz-Chebyshev cusp form on `SL(2, ℤ)` whose `n`-th
  Fourier coefficient (`n >= 1`) is
  `-(∑_{t^2 <= 4n} hurwitz12 (4n - t^2) * P10 n t) - 12 * ∑_{d | n} min(d, n/d)^11`.

Inside `main`, we identify `RamanujanTau.τ n` with `(qExpansion 1 ModularForm.discriminant).coeff n`,
apply `CuspForm.exists_smul_discriminant_of_weight_eq_twelve` and evaluate the `n = 1` coefficient
(`24`) to prove that any cusp form witnessing `H3` equals `24 • CuspForm.discriminant`, specialize
to prime `p >= 5`, and combine with `H1` and `H2` by fiberwise summation over `t(a, b)`.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1

open PowerSeries PowerSeries.WithPiTopology
open scoped MatrixGroups

/-- Hasse's bound for smooth affine Weierstrass curves over `ZMod p` (`p >= 5`). -/
def H1 : Prop :=
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ a b : ZMod p,
    (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) ≠ 0 →
    (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + a * x + b)) ^ 2 < 4 * (p : ℤ)

/-- Deuring's trace-fiber count for smooth affine Weierstrass curves over `ZMod p` (`p >= 5`),
expressed via `12 * H(4p - t^2)` in `ℤ`. -/
def H2 : Prop :=
  let hurwitz12 : ℕ → ℤ := fun D =>
    if D = 0 then -1
    else
      ∑ a ∈ Finset.Icc 1 D,
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          let num : ℤ := (D : ℤ) + b ^ 2
          let den : ℤ := 4 * (a : ℤ)
          let c : ℤ := num / den
          if num % den = 0 ∧ (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
            if (a : ℤ) = b ∧ (a : ℤ) = c then 4
            else if (a : ℤ) = c ∧ b = 0 then 6
            else 12
          else 0
  ∀ (p : ℕ) [Fact p.Prime], 5 ≤ p → ∀ t : ℤ, t ^ 2 < 4 * (p : ℤ) →
    24 * ((Finset.univ.filter (fun ab : ZMod p × ZMod p =>
      (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) ≠ 0 ∧
      (∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + ab.1 * x + ab.2)) = t)).card : ℤ) =
    ((p : ℤ) - 1) * hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat

/-- Existence of a weight-12 level-one cusp form whose Fourier coefficients (`n >= 1`) are the
scaled Hurwitz-Chebyshev Eichler-Selberg trace coefficients. -/
def H3 : Prop :=
  let hurwitz12 : ℕ → ℤ := fun D =>
    if D = 0 then -1
    else
      ∑ a ∈ Finset.Icc 1 D,
        ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
          let num : ℤ := (D : ℤ) + b ^ 2
          let den : ℤ := 4 * (a : ℤ)
          let c : ℤ := num / den
          if num % den = 0 ∧ (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
            if (a : ℤ) = b ∧ (a : ℤ) = c then 4
            else if (a : ℤ) = c ∧ b = 0 then 6
            else 12
          else 0
  let P10 : ℕ → ℤ → ℤ := fun n u =>
    u ^ 10 - 9 * (n : ℤ) * u ^ 8 + 28 * (n : ℤ) ^ 2 * u ^ 6 -
    35 * (n : ℤ) ^ 3 * u ^ 4 + 15 * (n : ℤ) ^ 4 * u ^ 2 - (n : ℤ) ^ 5
  ∃ f : CuspForm 𝒮ℒ 12,
    ∀ n : ℕ, 1 ≤ n →
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        ((-(∑ t ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
          if t ^ 2 ≤ 4 * (n : ℤ) then
            hurwitz12 (4 * (n : ℤ) - t ^ 2).toNat * P10 n t
          else 0) -
          12 * ∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℤ) ^ 11 : ℤ) : ℂ)

section

private def hurwitz12 (D : ℕ) : ℤ :=
  if D = 0 then -1
  else
    ∑ a ∈ Finset.Icc 1 D,
      ∑ b ∈ Finset.Icc (-(a : ℤ)) (a : ℤ),
        let num : ℤ := (D : ℤ) + b ^ 2
        let den : ℤ := 4 * (a : ℤ)
        let c : ℤ := num / den
        if num % den = 0 ∧ (a : ℤ) ≤ c ∧ ((|b| = (a : ℤ) ∨ (a : ℤ) = c) → 0 ≤ b) then
          if (a : ℤ) = b ∧ (a : ℤ) = c then 4
          else if (a : ℤ) = c ∧ b = 0 then 6
          else 12
        else 0

private def P10 (n : ℕ) (u : ℤ) : ℤ :=
  u ^ 10 - 9 * (n : ℤ) * u ^ 8 + 28 * (n : ℤ) ^ 2 * u ^ 6 -
  35 * (n : ℤ) ^ 3 * u ^ 4 + 15 * (n : ℤ) ^ 4 * u ^ 2 - (n : ℤ) ^ 5

private def hurwitzChebCoeff (n : ℕ) : ℤ :=
  -(∑ t ∈ Finset.Icc (-(2 * (n : ℤ))) (2 * (n : ℤ)),
    if t ^ 2 ≤ 4 * (n : ℤ) then
      hurwitz12 (4 * (n : ℤ) - t ^ 2).toNat * P10 n t
    else 0) -
  12 * ∑ d ∈ n.divisors, ((min d (n / d) : ℕ) : ℤ) ^ 11

private lemma hurwitzChebCoeff_one : hurwitzChebCoeff 1 = 24 := by
  decide +kernel

/- Section 1: Identification of `RamanujanTau.τ n` with the q-expansion of `ModularForm.discriminant`. -/

private lemma dvd_prod_sub_one {ι : Type*} {R : Type*} [CommRing R] (a : R) (s : Finset ι)
    (f : ι → R) (h : ∀ i ∈ s, a ∣ f i - 1) : a ∣ (∏ i ∈ s, f i) - 1 := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons i s hi ih =>
    rw [Finset.prod_cons]
    have h1 := h i (Finset.mem_cons_self i s)
    have h2 := ih (fun j hj => h j (Finset.mem_cons_of_mem hj))
    have : f i * ∏ j ∈ s, f j - 1 = f i * ((∏ j ∈ s, f j) - 1) + (f i - 1) := by ring
    rw [this]
    exact dvd_add (dvd_mul_of_dvd_right h2 _) h1

private noncomputable def fp (N : ℕ) : PowerSeries ℤ :=
  ∏ i ∈ Finset.range N, (1 - X ^ (i + 1)) ^ 24

private lemma coeff_tprod_eq (N j : ℕ) (hj : j ≤ N) :
    coeff j (∏' (n : ℕ+), ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) = coeff j (fp N) := by
  have hP := RamanujanTau.multipliable.hasProd
  have ht : Filter.Tendsto
      (fun s : Finset ℕ+ => coeff j (∏ n ∈ s, ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24))
      Filter.atTop
      (nhds (coeff j (∏' (n : ℕ+), ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24))) :=
    ((continuous_coeff ℤ j).tendsto _).comp hP
  rw [nhds_discrete, Filter.tendsto_pure, Filter.eventually_atTop] at ht
  obtain ⟨s0, hs0⟩ := ht
  let T : Finset ℕ+ := (Finset.range N).map ⟨Nat.succPNat, fun a b h => by simpa using h⟩
  have hT : ∏ n ∈ T, ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24 = fp N := by
    simp only [T, fp, Finset.prod_map]
    rfl
  have hsub : T ⊆ s0 ∪ T := Finset.subset_union_right
  rw [← hs0 (s0 ∪ T) Finset.subset_union_left, ← Finset.prod_sdiff hsub, hT]
  have hd : X ^ (N + 1) ∣
      (∏ n ∈ (s0 ∪ T) \ T, ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24) - 1 := by
    apply dvd_prod_sub_one
    intro n hn
    have hnT : n ∉ T := (Finset.mem_sdiff.mp hn).2
    have hnN : N + 1 ≤ (n : ℕ) := by
      by_contra hc
      apply hnT
      simp only [T, Finset.mem_map, Finset.mem_range]
      have hpos := n.pos
      have hlt : (n : ℕ) - 1 < N := by omega
      refine ⟨(n : ℕ) - 1, hlt, ?_⟩
      apply PNat.eq
      show (n : ℕ) - 1 + 1 = n
      omega
    have h1 : ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) - 1 ∣
        ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) ^ 24 - 1 ^ 24 := sub_dvd_pow_sub_pow _ _ _
    rw [one_pow] at h1
    refine dvd_trans ?_ h1
    rw [show ((1 : PowerSeries ℤ) - X ^ (n : ℕ)) - 1 = -X ^ (n : ℕ) by ring, dvd_neg]
    exact pow_dvd_pow _ hnN
  obtain ⟨r, hr⟩ := hd
  rw [sub_eq_iff_eq_add] at hr
  rw [hr, add_mul, one_mul, map_add, mul_assoc, coeff_X_pow_mul', if_neg (by omega), zero_add]

private lemma tau_eq (k N : ℕ) (h : k ≤ N) : RamanujanTau.τ k = coeff k (X * fp N) := by
  cases k with
  | zero => simp [RamanujanTau.τ, RamanujanTau.Δ]
  | succ j =>
    simp only [RamanujanTau.τ, RamanujanTau.Δ, coeff_succ_X_mul]
    exact coeff_tprod_eq N j (by omega)

private noncomputable def pN (N : ℕ) : Polynomial ℂ :=
  Polynomial.X * (∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1))) ^ 24

private lemma pN_coeff (k N : ℕ) (h : k ≤ N) : (pN N).coeff k = (RamanujanTau.τ k : ℂ) := by
  let p : Polynomial ℤ := Polynomial.X * ∏ i ∈ Finset.range N, (1 - Polynomial.X ^ (i + 1)) ^ 24
  have h1 : (p : PowerSeries ℤ) = X * fp N := by
    simp only [p, fp, Polynomial.coe_mul, Polynomial.coe_X]
    congr 1
    exact (map_prod (Polynomial.coeToPowerSeries.ringHom (R := ℤ))
      (fun i => (1 - Polynomial.X ^ (i + 1)) ^ 24) (Finset.range N)).trans (by simp)
  have h2 : pN N = p.map (Int.castRingHom ℂ) := by
    simp [p, pN, Polynomial.map_prod, Finset.prod_pow]
  rw [tau_eq k N h, ← h1, Polynomial.coeff_coe, h2, Polynomial.coeff_map]
  simp

private lemma iter_eval (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) = fun x => (Polynomial.derivative^[k] p).eval x := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iteratedDeriv_succ, ih]
    ext x
    rw [Polynomial.deriv, Function.iterate_succ_apply']

private lemma iter_eval_zero (p : Polynomial ℂ) (k : ℕ) :
    iteratedDeriv k (fun x => p.eval x) 0 = (k.factorial : ℂ) * p.coeff k := by
  rw [iter_eval]
  show Polynomial.eval 0 _ = _
  rw [← Polynomial.coeff_zero_eq_eval_zero, Polynomial.coeff_iterate_derivative]
  simp [Nat.descFactorial_self, nsmul_eq_mul]

private lemma const_tluo {f : ℂ → ℂ} {s : Set ℂ} :
    TendstoLocallyUniformlyOn (fun (_ : ℕ) => f) f Filter.atTop s := by
  intro u hu x _
  exact ⟨Set.univ, Filter.univ_mem, Filter.Eventually.of_forall fun _ y _ => refl_mem_uniformity hu⟩

private noncomputable def Gprod (q : ℂ) : ℂ := ∏' i, (1 - q ^ (i + 1))

private noncomputable def Fprod (q : ℂ) : ℂ := q * Gprod q ^ 24

private lemma pN_eval (N : ℕ) (q : ℂ) :
    (pN N).eval q = q * (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ 24 := by
  simp [pN, Polynomial.eval_prod]

private lemma tluo_Fprod : TendstoLocallyUniformlyOn (fun N q => (pN N).eval q) Fprod Filter.atTop
    (Metric.ball (0 : ℂ) 1) := by
  have hG : ContinuousOn Gprod (Metric.ball (0 : ℂ) 1) :=
    ModularForm.differentiableOn_tprod_one_sub_pow.continuousOn
  have hP : TendstoLocallyUniformlyOn (fun N q => ∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) Gprod
      Filter.atTop (Metric.ball (0 : ℂ) 1) :=
    ModularForm.multipliableLocallyUniformlyOn_one_sub_pow.hasProdLocallyUniformlyOn.tendstoLocallyUniformlyOn_finsetRange
  have hpow : ∀ m : ℕ, TendstoLocallyUniformlyOn
      (fun N q => (∏ i ∈ Finset.range N, (1 - q ^ (i + 1))) ^ m) (fun q => Gprod q ^ m)
      Filter.atTop (Metric.ball (0 : ℂ) 1) := by
    intro m
    induction m with
    | zero => simpa using (const_tluo (f := fun _ => (1 : ℂ)))
    | succ m ih =>
      have := ih.mul₀ hP (hG.pow m) hG
      convert this using 1
      · ext N q
        simp [pow_succ]
      · ext q
        simp [pow_succ]
  have := (const_tluo (f := fun q : ℂ => q)).mul₀ (hpow 24) continuousOn_id (hG.pow 24)
  convert this using 1
  · ext N q
    simp [pN_eval]
  · ext q
    simp [Fprod]

private lemma tluo_iter (k : ℕ) : TendstoLocallyUniformlyOn
    (fun N => iteratedDeriv k (fun q => (pN N).eval q)) (iteratedDeriv k Fprod) Filter.atTop
    (Metric.ball (0 : ℂ) 1) := by
  induction k with
  | zero => simpa using tluo_Fprod
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv (Filter.Eventually.of_forall fun N => by
      rw [iter_eval]; exact (Polynomial.differentiable _).differentiableOn) Metric.isOpen_ball

private lemma iter_Fprod_zero (k : ℕ) :
    iteratedDeriv k Fprod 0 = (k.factorial : ℂ) * (RamanujanTau.τ k : ℂ) := by
  have h := (tluo_iter k).tendsto_at (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))
  have h2 : ∀ᶠ N in Filter.atTop, iteratedDeriv k (fun q => (pN N).eval q) 0 =
      (k.factorial : ℂ) * (RamanujanTau.τ k : ℂ) := by
    filter_upwards [Filter.eventually_ge_atTop k] with N hN
    rw [iter_eval_zero, pN_coeff k N hN]
  exact tendsto_nhds_unique h (tendsto_const_nhds.congr' (h2.mono fun N h => h.symm))

private lemma cusp_eq_Fprod :
    UpperHalfPlane.cuspFunction 1 ModularForm.discriminant =ᶠ[nhds 0] Fprod := by
  filter_upwards [Metric.isOpen_ball.mem_nhds (Metric.mem_ball_self (one_pos : (0 : ℝ) < 1))]
    with q hq
  rw [ModularForm.discriminant_cuspFunction_eqOn hq]
  simp only [Fprod, Gprod]
  rw [(ModularForm.multipliable_one_sub_pow (by simpa using hq)).tprod_pow]

private lemma iter_eventually {f g : ℂ → ℂ} (h : f =ᶠ[nhds 0] g) (k : ℕ) :
    iteratedDeriv k f =ᶠ[nhds 0] iteratedDeriv k g := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    simp only [iteratedDeriv_succ]
    exact ih.deriv

private lemma tau_eq_discriminant_qExpansion_coeff (n : ℕ) :
    (RamanujanTau.τ n : ℂ) = (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n := by
  rw [UpperHalfPlane.qExpansion_coeff, (iter_eventually cusp_eq_Fprod n).eq_of_nhds,
    iter_Fprod_zero, ← mul_assoc,
    inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero n)), one_mul]

/- Section 2: Prime specialization of the Hurwitz-Chebyshev cusp form. -/

private lemma prime_sq_ne_four_mul {p : ℕ} (hp : p.Prime) (t : ℤ) :
    t ^ 2 ≠ 4 * (p : ℤ) := by
  intro h
  have h2dvd_sq : (2 : ℤ) ∣ t ^ 2 := ⟨2 * (p : ℤ), by linarith⟩
  have h2dvd : (2 : ℤ) ∣ t := Int.prime_two.dvd_or_dvd (by simpa [sq] using h2dvd_sq) |>.elim id id
  obtain ⟨k, rfl⟩ := h2dvd
  have hk : k ^ 2 = (p : ℤ) := by linarith
  have hnat : k.natAbs * k.natAbs = p := by
    have h1 : ((k.natAbs * k.natAbs : ℕ) : ℤ) = (p : ℤ) := by
      rw [Nat.cast_mul, ← sq, Int.natAbs_sq, hk]
    exact Int.ofNat.inj h1
  have hdvd : k.natAbs ∣ p := ⟨k.natAbs, hnat.symm⟩
  rcases hp.eq_one_or_self_of_dvd k.natAbs hdvd with h1 | hp_eq
  · rw [h1, one_mul] at hnat
    exact hp.ne_one hnat.symm
  · rw [hp_eq] at hnat
    have hgt : 1 < p := hp.one_lt
    nlinarith

private lemma prime_divisors_min_sum {p : ℕ} (hp : p.Prime) :
    ∑ d ∈ p.divisors, ((min d (p / d) : ℕ) : ℤ) ^ 11 = 2 := by
  rw [hp.divisors, Finset.sum_pair hp.ne_one.symm, Nat.div_one, Nat.div_self hp.pos,
    min_eq_left hp.one_le, min_eq_right hp.one_le]
  norm_num

private lemma eichler_selberg_of_H3 (h3 : H3) {p : ℕ} (hp : p.Prime) :
    24 * (RamanujanTau.τ p + 1) =
      -(∑ t ∈ Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ)),
        if t ^ 2 < 4 * (p : ℤ) then
          hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat * P10 p t
        else 0) := by
  obtain ⟨f, hf⟩ := h3
  obtain ⟨c, hc⟩ := CuspForm.exists_smul_discriminant_of_weight_eq_twelve f
  have hq_smul : ∀ n : ℕ,
      (UpperHalfPlane.qExpansion 1 f).coeff n =
        c * (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n := by
    intro n
    have hcoe : (f : UpperHalfPlane → ℂ) = (c • CuspForm.discriminant : CuspForm 𝒮ℒ 12) := by
      rw [hc]
    have hq := ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL c
      CuspForm.discriminant
    have hfun : ((c • CuspForm.discriminant : CuspForm 𝒮ℒ 12) : UpperHalfPlane → ℂ) =
        c • (CuspForm.discriminant : UpperHalfPlane → ℂ) := rfl
    have hdisc : (CuspForm.discriminant : UpperHalfPlane → ℂ) =
        (ModularForm.discriminant : UpperHalfPlane → ℂ) := rfl
    rw [hcoe, hfun]
    have hq' := congrArg (PowerSeries.coeff n) hq
    simpa [PowerSeries.coeff_smul, smul_eq_mul, hdisc] using hq'
  have hc24 : c = 24 := by
    have h1 := hf 1 (le_refl 1)
    change (UpperHalfPlane.qExpansion 1 f).coeff 1 = (hurwitzChebCoeff 1 : ℂ) at h1
    rw [hq_smul 1, ModularForm.discriminant_qExpansion_coeff_one, mul_one,
      hurwitzChebCoeff_one] at h1
    simpa using h1
  have hpc : (hurwitzChebCoeff p : ℂ) = (24 * RamanujanTau.τ p : ℤ) := by
    have hp1 := hf p hp.one_le
    change (UpperHalfPlane.qExpansion 1 f).coeff p = (hurwitzChebCoeff p : ℂ) at hp1
    rw [hq_smul p, hc24, ← tau_eq_discriminant_qExpansion_coeff p] at hp1
    push_cast
    exact hp1.symm
  have hpz : hurwitzChebCoeff p = 24 * RamanujanTau.τ p := Int.cast_injective hpc
  have hsum_eq :
      (∑ t ∈ Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ)),
        if t ^ 2 ≤ 4 * (p : ℤ) then
          hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat * P10 p t
        else 0) =
      ∑ t ∈ Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ)),
        if t ^ 2 < 4 * (p : ℤ) then
          hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat * P10 p t
        else 0 := by
    refine Finset.sum_congr rfl fun t _ => ?_
    have hne := prime_sq_ne_four_mul hp t
    have hiff : t ^ 2 ≤ 4 * (p : ℤ) ↔ t ^ 2 < 4 * (p : ℤ) := by
      constructor
      · intro hle
        exact lt_of_le_of_ne hle hne
      · exact le_of_lt
    simp [hiff]
  unfold hurwitzChebCoeff at hpz
  rw [hsum_eq, prime_divisors_min_sum hp] at hpz
  linarith

end

theorem main :
    H1 → H2 → H3 →
      OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 p hp_fact hp5
  have hp : p.Prime := hp_fact.out
  let tf : ZMod p × ZMod p → ℤ := fun ab =>
    ∑ x : ZMod p, quadraticChar (ZMod p) (x ^ 3 + ab.1 * x + ab.2)
  let S : Finset (ZMod p × ZMod p) :=
    Finset.univ.filter (fun ab : ZMod p × ZMod p => (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) ≠ 0)
  let T : Finset ℤ :=
    (Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ))).filter (fun t => t ^ 2 < 4 * (p : ℤ))
  have hmaps : ∀ ab ∈ S, tf ab ∈ T := by
    intro ab hab
    have hne : (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) ≠ 0 := (Finset.mem_filter.mp hab).2
    have hlt : (tf ab) ^ 2 < 4 * (p : ℤ) := h1 p hp5 ab.1 ab.2 hne
    have hp_ge : (5 : ℤ) ≤ (p : ℤ) := by exact_mod_cast hp5
    have hbd1 : -(2 * (p : ℤ)) ≤ tf ab := by nlinarith
    have hbd2 : tf ab ≤ 2 * (p : ℤ) := by nlinarith
    exact Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨hbd1, hbd2⟩, hlt⟩
  have hsmooth_eq :
      (∑ a : ZMod p, ∑ b : ZMod p,
        if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then 0 else P10 p (tf (a, b))) =
      ∑ ab ∈ S, P10 p (tf ab) := by
    rw [← Fintype.sum_prod_type', Finset.sum_filter]
    refine Finset.sum_congr rfl fun ab _ => ?_
    by_cases h0 : (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) = 0
    · simp [h0]
    · simp [h0]
  have hfiber :
      ∑ ab ∈ S, P10 p (tf ab) =
        ∑ t ∈ T, ((S.filter (fun ab => tf ab = t)).card : ℤ) * P10 p t := by
    rw [← Finset.sum_fiberwise_of_maps_to hmaps (fun ab => P10 p (tf ab))]
    refine Finset.sum_congr rfl fun t _ => ?_
    calc ∑ ab ∈ S.filter (fun ab => tf ab = t), P10 p (tf ab)
        = ∑ _ab ∈ S.filter (fun ab => tf ab = t), P10 p t :=
          Finset.sum_congr rfl fun ab hab => by rw [(Finset.mem_filter.mp hab).2]
      _ = ((S.filter (fun ab => tf ab = t)).card : ℤ) * P10 p t := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have h24_sum :
      24 * ∑ ab ∈ S, P10 p (tf ab) =
        ((p : ℤ) - 1) *
          ∑ t ∈ Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ)),
            if t ^ 2 < 4 * (p : ℤ) then
              hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat * P10 p t
            else 0 := by
    rw [hfiber, Finset.mul_sum, ← Finset.sum_filter, Finset.mul_sum]
    refine Finset.sum_congr rfl fun t ht => ?_
    have ht_lt : t ^ 2 < 4 * (p : ℤ) := (Finset.mem_filter.mp ht).2
    have hfilt :
        S.filter (fun ab => tf ab = t) =
          Finset.univ.filter (fun ab : ZMod p × ZMod p =>
            (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) ≠ 0 ∧ tf ab = t) := by
      dsimp [S]
      rw [Finset.filter_filter]
    have hdeur := h2 p hp5 t ht_lt
    change 24 * ((Finset.univ.filter (fun ab : ZMod p × ZMod p =>
      (4 * ab.1 ^ 3 + 27 * ab.2 ^ 2 : ZMod p) ≠ 0 ∧ tf ab = t)).card : ℤ) =
      ((p : ℤ) - 1) * hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat at hdeur
    rw [hfilt, ← mul_assoc, hdeur, mul_assoc]
  have hes := eichler_selberg_of_H3 h3 hp
  change ((p : ℤ) - 1) * (RamanujanTau.τ p + 1) =
    -(∑ a : ZMod p, ∑ b : ZMod p,
      if (4 * a ^ 3 + 27 * b ^ 2 : ZMod p) = 0 then 0 else P10 p (tf (a, b)))
  rw [hsmooth_eq]
  have h24 : 24 * (((p : ℤ) - 1) * (RamanujanTau.τ p + 1)) =
      24 * (-(∑ ab ∈ S, P10 p (tf ab))) := by
    calc 24 * (((p : ℤ) - 1) * (RamanujanTau.τ p + 1))
        = ((p : ℤ) - 1) * (24 * (RamanujanTau.τ p + 1)) := by ring
      _ = ((p : ℤ) - 1) *
            (-(∑ t ∈ Finset.Icc (-(2 * (p : ℤ))) (2 * (p : ℤ)),
              if t ^ 2 < 4 * (p : ℤ) then
                hurwitz12 (4 * (p : ℤ) - t ^ 2).toNat * P10 p t
              else 0)) := by rw [hes]
      _ = -(24 * ∑ ab ∈ S, P10 p (tf ab)) := by rw [h24_sum]; ring
      _ = 24 * (-(∑ ab ∈ S, P10 p (tf ab))) := by ring
  linarith

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1_H3_R1
