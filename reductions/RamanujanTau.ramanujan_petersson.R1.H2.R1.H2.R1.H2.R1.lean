import OMAReductions.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1
import Mathlib.NumberTheory.ModularForms.LevelOne.DimensionFormula
import Mathlib.NumberTheory.LSeries.Positivity
import Mathlib.Analysis.Complex.TaylorSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Data.Nat.Factorization.Basic

-- Credit: @bigdegenenergy

/-!
Symmetric-power Rankin-Selberg reduction of the prime-power growth bound for Delta.

We reduce `OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1.H2` to three hypotheses
about the symmetric-power Rankin-Selberg L-series `L(s, Sym^r Delta x Sym^r Delta)`:

* `H1`: non-negativity of all symmetric-power Rankin-Selberg Dirichlet coefficients.
* `H2`: right half-plane absolute convergence for every `r`.
* `H3`: holomorphic continuation to `Re(s) > 11 * r + 1` for every `r >= 1`
  (Newton-Thorne symmetric power functoriality combined with Jacquet-Shalika).

Inside `main`, we prove Landau's theorem for Dirichlet series with non-negative coefficients,
deduce the Ramanujan-Petersson bound `c(p).re ^ 2 <= 4 * p ^ 11` for every prime `p` via
Langlands's symmetric-power argument, prove the Hecke prime-power recurrence for
`ModularForm.discriminant`, and conclude the prime-power growth bound.
-/

namespace OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1

open Function Complex ModularForm SlashInvariantForm MatrixGroups Filter
open UpperHalfPlane hiding I
open scoped Real Topology ModularForm Manifold ComplexOrder ComplexConjugate

/-- The `n`-th q-expansion coefficient of the modular discriminant. -/
private noncomputable def discCoeff (n : ℕ) : ℂ :=
  (UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff n

/-- First Satake root of `X ^ 2 - (discCoeff p).re * X + p ^ 11`. -/
private noncomputable def satakeAlpha (p : ℕ) : ℂ :=
  let t : ℝ := (discCoeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then
    (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else
    ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩

/-- Second Satake root of `X ^ 2 - (discCoeff p).re * X + p ^ 11`. -/
private noncomputable def satakeBeta (p : ℕ) : ℂ :=
  let t : ℝ := (discCoeff p).re
  let P : ℝ := (p : ℝ) ^ 11
  if 4 * P ≤ t ^ 2 then
    (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
  else
    ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩

/-- Geometric formal power series `1 / (1 - z X) = sum_{k >= 0} z^k X^k`. -/
private noncomputable def geomSeries (z : ℂ) : PowerSeries ℂ :=
  PowerSeries.mk fun k => z ^ k

/-- Local Rankin-Selberg Euler factor at `p` for `Sym^r Delta x Sym^r Delta`. -/
private noncomputable def symPowRSLocalSeries (r p : ℕ) : PowerSeries ℂ :=
  ∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
    geomSeries (satakeAlpha p ^ i * satakeBeta p ^ (r - i) *
      satakeAlpha p ^ j * satakeBeta p ^ (r - j))

/-- Multiplicative Dirichlet coefficients of `L(s, Sym^r Delta x Sym^r Delta)`. -/
private noncomputable def symPowRSCoeff (r n : ℕ) : ℂ :=
  if n = 0 then 0
  else ∏ p ∈ n.primeFactors, (symPowRSLocalSeries r p).coeff (n.factorization p)

/-- Non-negativity of all symmetric-power Rankin-Selberg Dirichlet coefficients. -/
def H1 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun r n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (r - i) * α p ^ j * β p ^ (r - j)) ^ k).coeff (n.factorization p)
  ∀ r n : ℕ, (0 : ℂ) ≤ b r n

/-- Right half-plane absolute convergence of every symmetric-power Rankin-Selberg L-series. -/
def H2 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun r n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (r - i) * α p ^ j * β p ^ (r - j)) ^ k).coeff (n.factorization p)
  ∀ r : ℕ, ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → LSeriesSummable (b r) s

/-- Holomorphic continuation of every symmetric-power Rankin-Selberg L-series to
`Re(s) > 11 * r + 1`. -/
def H3 : Prop :=
  let α : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t + Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, Real.sqrt (4 * P - t ^ 2) / 2⟩
  let β : ℕ → ℂ := fun p =>
    let t : ℝ := ((UpperHalfPlane.qExpansion 1 ModularForm.discriminant).coeff p).re
    let P : ℝ := (p : ℝ) ^ 11
    if 4 * P ≤ t ^ 2 then (((t - Real.sqrt (t ^ 2 - 4 * P)) / 2 : ℝ) : ℂ)
    else ⟨t / 2, -Real.sqrt (4 * P - t ^ 2) / 2⟩
  let b : ℕ → ℕ → ℂ := fun r n =>
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors,
      (∏ i ∈ Finset.range (r + 1), ∏ j ∈ Finset.range (r + 1),
        PowerSeries.mk fun k =>
          (α p ^ i * β p ^ (r - i) * α p ^ j * β p ^ (r - j)) ^ k).coeff (n.factorization p)
  ∀ r : ℕ, 1 ≤ r →
    ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {s : ℂ | (11 * (r : ℝ) + 1 : ℝ) < s.re} ∧
      ∃ σ₀ : ℝ, {s : ℂ | σ₀ < s.re}.EqOn F (LSeries (b r))

/- Section 1: Reality of q-expansion coefficients of `ModularForm.discriminant`. -/

private lemma iteratedDeriv_reflection (f : ℂ → ℂ) (n : ℕ) :
    iteratedDeriv n (conj ∘ f ∘ conj) = conj ∘ iteratedDeriv n f ∘ conj := by
  induction n with
  | zero => simp
  | succ n ih => rw [iteratedDeriv_succ, ih, deriv_conj_conj, ← iteratedDeriv_succ]

lemma discCoeff_im_zero (n : ℕ) : (discCoeff n).im = 0 := by
  let F : ℂ → ℂ := fun q => q * ∏' i : ℕ, (1 - q ^ (i + 1)) ^ 24
  have reflection : conj ∘ F ∘ conj = F := by
    funext z
    change conj (conj z * ∏' i : ℕ, (1 - conj z ^ (i + 1)) ^ 24) = _
    rw [map_mul, Complex.conj_conj]
    have h := Complex.conjCLE.toHomeomorph.isClosedEmbedding.map_tprod
      (L := .unconditional _) (g := (starRingEnd ℂ)) (fun i : ℕ => (1 - conj z ^ (i + 1)) ^ 24)
    simp [F, h]
  have hlocal : cuspFunction 1 ModularForm.discriminant =ᶠ[𝓝 0] F := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) zero_lt_one] with z hz
    exact ModularForm.discriminant_cuspFunction_eqOn hz
  have h := congrFun (iteratedDeriv_reflection F n) 0
  rw [reflection] at h
  have hreal : conj (iteratedDeriv n F 0) = iteratedDeriv n F 0 := by
    simpa using h.symm
  apply Complex.conj_eq_iff_im.mp
  dsimp [discCoeff]
  rw [qExpansion_coeff, hlocal.iteratedDeriv_eq n]
  simp [hreal]

/- Section 2: Landau's theorem for Dirichlet series with non-negative coefficients. -/

private lemma logMul_iter_apply (a : ℕ → ℂ) (k n : ℕ) :
    (LSeries.logMul^[k] a) n = (Complex.log (n : ℂ)) ^ k * a n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', LSeries.logMul, ih]
    ring

private lemma landau_summable {a : ℕ → ℂ} {σ₁ : ℝ}
    (ha : ∀ n, (0 : ℂ) ≤ a n)
    (hconv : ∃ σ₀ : ℝ, ∀ s : ℂ, σ₀ < s.re → LSeriesSummable a s)
    (hholo : ∃ F : ℂ → ℂ,
      DifferentiableOn ℂ F {s : ℂ | σ₁ < s.re} ∧
      ∃ σ₂ : ℝ, {s : ℂ | σ₂ < s.re}.EqOn F (LSeries a))
    {x : ℝ} (hx : σ₁ < x) :
    LSeriesSummable a (x : ℂ) := by
  obtain ⟨σ₀, hσ₀⟩ := hconv
  obtain ⟨F, hF_diff, σ₂, hF_eq⟩ := hholo
  set x₀ : ℝ := max (max σ₀ σ₂) x + 1
  have hσ₀_lt : σ₀ < x₀ := by
    dsimp [x₀]
    linarith [le_max_left (max σ₀ σ₂) x, le_max_left σ₀ σ₂]
  have hσ₂_lt : σ₂ < x₀ := by
    dsimp [x₀]
    linarith [le_max_left (max σ₀ σ₂) x, le_max_right σ₀ σ₂]
  have hx_lt : x < x₀ := by
    dsimp [x₀]
    linarith [le_max_right (max σ₀ σ₂) x]
  have habsc_le : LSeries.abscissaOfAbsConv a ≤ (σ₀ : EReal) :=
    LSeries.abscissaOfAbsConv_le_of_forall_lt_LSeriesSummable fun y hy =>
      hσ₀ (y : ℂ) (by simpa using hy)
  have habsc_lt : LSeries.abscissaOfAbsConv a < (x₀ : EReal) :=
    habsc_le.trans_lt (EReal.coe_lt_coe_iff.mpr hσ₀_lt)
  set R : ℝ := x₀ - σ₁
  have hR_pos : 0 < R := by dsimp [R]; linarith
  have hball_sub : Metric.ball (x₀ : ℂ) R ⊆ {s : ℂ | σ₁ < s.re} := by
    intro s hs
    rw [Metric.mem_ball, Complex.dist_eq] at hs
    have hre : |(s - (x₀ : ℂ)).re| ≤ ‖s - (x₀ : ℂ)‖ := Complex.abs_re_le_norm _
    rw [Complex.sub_re, Complex.ofReal_re] at hre
    have h1 : -(s.re - x₀) ≤ |s.re - x₀| := neg_le_abs _
    dsimp [R] at hs
    change σ₁ < s.re
    linarith
  have hF_ball : DifferentiableOn ℂ F (Metric.ball (x₀ : ℂ) R) := hF_diff.mono hball_sub
  have hx_ball : (x : ℂ) ∈ Metric.ball (x₀ : ℂ) R := by
    rw [Metric.mem_ball, Complex.dist_eq, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs, abs_of_neg (by linarith)]
    dsimp [R]
    linarith
  have htaylor := Complex.hasSum_taylorSeries_on_ball hF_ball hx_ball
  set d : ℝ := x₀ - x
  have hd_pos : 0 < d := by dsimp [d]; linarith
  set b : ℕ → ℝ := fun n => (a n).re
  have hb_nonneg : ∀ n, 0 ≤ b n := fun n => (Complex.le_def.mp (ha n)).1
  have ha_im : ∀ n, (a n).im = 0 := fun n => (Complex.le_def.mp (ha n)).2.symm
  have ha_eq : ∀ n, a n = (b n : ℂ) := fun n => by
    apply Complex.ext
    · simp [b]
    · simp [ha_im n]
  set g : ℕ → ℕ → ℝ := fun k n =>
    if n = 0 then 0
    else ((k.factorial : ℝ)⁻¹ * d ^ k) * ((Real.log (n : ℝ)) ^ k * b n * (n : ℝ) ^ (-x₀))
  have hg_nonneg : ∀ k n, 0 ≤ g k n := by
    intro k n
    dsimp [g]
    split_ifs with hn
    · exact le_rfl
    · have hlog : 0 ≤ Real.log (n : ℝ) := Real.log_natCast_nonneg n
      have hpow : 0 ≤ (n : ℝ) ^ (-x₀) := Real.rpow_nonneg (Nat.cast_nonneg n) _
      have hb : 0 ≤ b n := hb_nonneg n
      positivity
  have hterm_re : ∀ k n,
      (((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) * LSeries.term (LSeries.logMul^[k] a) (x₀ : ℂ) n) =
        (g k n : ℂ) := by
    intro k n
    dsimp [g]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, LSeries.term_of_ne_zero hn, logMul_iter_apply, ha_eq n]
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
      have hlog : Complex.log (n : ℂ) = (Real.log (n : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n)]
      have hcpow : ((n : ℂ) ^ (x₀ : ℂ))⁻¹ = (((n : ℝ) ^ (-x₀) : ℝ) : ℂ) := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n) x₀,
          ← Complex.ofReal_inv, ← Real.rpow_neg (Nat.cast_nonneg n) x₀]
      rw [hlog, div_eq_mul_inv, hcpow]
      push_cast
      ring
  have hinner_hasSum : ∀ k : ℕ,
      HasSum (fun n => g k n)
        (((k.factorial : ℂ)⁻¹ • ((x : ℂ) - (x₀ : ℂ)) ^ k • iteratedDeriv k F (x₀ : ℂ)).re) := by
    intro k
    have hopen : IsOpen {s : ℂ | σ₂ < s.re} := isOpen_lt continuous_const Complex.continuous_re
    have hx₀_mem : (x₀ : ℂ) ∈ {s : ℂ | σ₂ < s.re} := by simpa using hσ₂_lt
    have hderiv_eq : iteratedDeriv k F (x₀ : ℂ) = iteratedDeriv k (LSeries a) (x₀ : ℂ) :=
      hF_eq.iteratedDeriv_of_isOpen hopen k hx₀_mem
    have hderiv_L : iteratedDeriv k (LSeries a) (x₀ : ℂ) =
        (-1) ^ k * LSeries (LSeries.logMul^[k] a) (x₀ : ℂ) :=
      LSeries_iteratedDeriv k (by simpa using habsc_lt)
    have hsumL : LSeriesSummable (LSeries.logMul^[k] a) (x₀ : ℂ) := by
      apply LSeriesSummable_of_abscissaOfAbsConv_lt_re
      rw [LSeries.absicssaOfAbsConv_logPowMul]
      simpa using habsc_lt
    have hhasL : HasSum (LSeries.term (LSeries.logMul^[k] a) (x₀ : ℂ))
        (LSeries (LSeries.logMul^[k] a) (x₀ : ℂ)) := hsumL.hasSum
    have hmul : HasSum
        (fun n => ((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) * LSeries.term (LSeries.logMul^[k] a) (x₀ : ℂ) n)
        (((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) * LSeries (LSeries.logMul^[k] a) (x₀ : ℂ)) :=
      hhasL.mul_left _
    have hre := Complex.reCLM.hasSum hmul
    have hfun : (fun n => Complex.reCLM
        (((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) * LSeries.term (LSeries.logMul^[k] a) (x₀ : ℂ) n)) =
        fun n => g k n := by
      funext n
      change ((((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) *
        LSeries.term (LSeries.logMul^[k] a) (x₀ : ℂ) n)).re = g k n
      rw [hterm_re k n, Complex.ofReal_re]
    rw [hfun] at hre
    have hrhs : (((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) * LSeries (LSeries.logMul^[k] a) (x₀ : ℂ)) =
        (k.factorial : ℂ)⁻¹ • ((x : ℂ) - (x₀ : ℂ)) ^ k • iteratedDeriv k F (x₀ : ℂ) := by
      rw [hderiv_eq, hderiv_L, smul_eq_mul, smul_eq_mul]
      have hsign : ((x : ℂ) - (x₀ : ℂ)) ^ k * (-1 : ℂ) ^ k = (d : ℂ) ^ k := by
        rw [← mul_pow]
        congr 1
        dsimp [d]
        push_cast
        ring
      calc ((k.factorial : ℝ)⁻¹ * d ^ k : ℂ) * LSeries (LSeries.logMul^[k] a) (x₀ : ℂ)
          = (k.factorial : ℂ)⁻¹ * ((d : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) (x₀ : ℂ)) := by
              push_cast; ring
        _ = (k.factorial : ℂ)⁻¹ * (((x : ℂ) - (x₀ : ℂ)) ^ k * (-1 : ℂ) ^ k *
              LSeries (LSeries.logMul^[k] a) (x₀ : ℂ)) := by rw [hsign]
        _ = (k.factorial : ℂ)⁻¹ * (((x : ℂ) - (x₀ : ℂ)) ^ k *
              ((-1 : ℂ) ^ k * LSeries (LSeries.logMul^[k] a) (x₀ : ℂ))) := by ring
    rw [← hrhs]
    exact hre
  have houter_hasSum : HasSum (fun k => ∑' n, g k n) (F (x : ℂ)).re := by
    have hre := Complex.reCLM.hasSum htaylor
    refine hre.congr_fun fun k => ?_
    exact (hinner_hasSum k).tsum_eq
  have hENN_rhs : ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal (g k n) = ENNReal.ofReal (F (x : ℂ)).re := by
    have h1 : ∀ k, ∑' n : ℕ, ENNReal.ofReal (g k n) = ENNReal.ofReal (∑' n : ℕ, g k n) := fun k =>
      (ENNReal.ofReal_tsum_of_nonneg (hg_nonneg k) (hinner_hasSum k).summable).symm
    simp_rw [h1]
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun k => tsum_nonneg (hg_nonneg k)) houter_hasSum.summable,
      houter_hasSum.tsum_eq]
  have hENN_lhs : ∀ n : ℕ,
      ∑' k : ℕ, ENNReal.ofReal (g k n) =
        ENNReal.ofReal (if n = 0 then 0 else b n * (n : ℝ) ^ (-x)) := by
    intro n
    by_cases hn : n = 0
    · simp [g, hn]
    · have hexp := NormedSpace.expSeries_div_hasSum_exp (𝔸 := ℝ) (d * Real.log (n : ℝ))
      rw [← Real.exp_eq_exp_ℝ] at hexp
      have hmul := hexp.mul_left (b n * (n : ℝ) ^ (-x₀))
      have hfun : (fun k : ℕ => b n * (n : ℝ) ^ (-x₀) * ((d * Real.log (n : ℝ)) ^ k / (k.factorial : ℝ))) =
          fun k => g k n := by
        funext k
        dsimp [g]
        rw [if_neg hn, mul_pow, div_eq_mul_inv]
        ring
      rw [hfun] at hmul
      have hval : b n * (n : ℝ) ^ (-x₀) * Real.exp (d * Real.log (n : ℝ)) = b n * (n : ℝ) ^ (-x) := by
        have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
        have hexp_pow : Real.exp (d * Real.log (n : ℝ)) = (n : ℝ) ^ d := by
          rw [Real.rpow_def_of_pos hn_pos, mul_comm]
        rw [hexp_pow, mul_assoc, ← Real.rpow_add hn_pos]
        congr 2
        dsimp [d]
        ring
      rw [if_neg hn, ← hval, ← hmul.tsum_eq,
        ENNReal.ofReal_tsum_of_nonneg (fun k => hg_nonneg k n) hmul.summable]
  have hne_top :
      ∑' n : ℕ, ENNReal.ofReal (if n = 0 then 0 else b n * (n : ℝ) ^ (-x)) ≠ ⊤ := by
    have hcomm : ∑' n : ℕ, ∑' k : ℕ, ENNReal.ofReal (g k n) =
        ∑' k : ℕ, ∑' n : ℕ, ENNReal.ofReal (g k n) := ENNReal.tsum_comm
    simp_rw [hENN_lhs] at hcomm
    rw [hcomm, hENN_rhs]
    exact ENNReal.ofReal_ne_top
  set h : ℕ → ℝ := fun n => if n = 0 then 0 else b n * (n : ℝ) ^ (-x)
  have hh_nonneg : ∀ n, 0 ≤ h n := by
    intro n
    dsimp [h]
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (hb_nonneg n) (Real.rpow_nonneg (Nat.cast_nonneg n) _)
  have hh_summable : Summable h := by
    let h' : ℕ → NNReal := fun n => ⟨h n, hh_nonneg n⟩
    have hcoe : (fun n => ENNReal.ofReal (h n)) = fun n => (h' n : ENNReal) := by
      funext n
      exact ENNReal.ofReal_eq_coe_nnreal (hh_nonneg n)
    rw [hcoe] at hne_top
    have hs' : Summable h' := ENNReal.tsum_coe_ne_top_iff_summable.mp hne_top
    exact NNReal.summable_coe.mpr hs'
  have hterm_eq : LSeries.term a (x : ℂ) = fun n => (h n : ℂ) := by
    funext n
    dsimp [h]
    by_cases hn : n = 0
    · simp [hn]
    · rw [if_neg hn, LSeries.term_of_ne_zero hn, ha_eq n, div_eq_mul_inv]
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_cpow (Nat.cast_nonneg n) x,
        ← Complex.ofReal_inv, ← Real.rpow_neg (Nat.cast_nonneg n) x]
      push_cast
      rfl
  change Summable (LSeries.term a (x : ℂ))
  rw [hterm_eq]
  exact Complex.ofRealCLM.summable hh_summable

/- Section 3: Lower bound on local Rankin-Selberg coefficients when Satake roots are real. -/

private lemma powerSeries_coeff_mul_ge_left {A B : PowerSeries ℂ}
    (hA : ∀ k, (0 : ℂ) ≤ A.coeff k)
    (hB : ∀ k, (0 : ℂ) ≤ B.coeff k)
    (hB0 : B.coeff 0 = 1) (k : ℕ) :
    A.coeff k ≤ (A * B).coeff k := by
  rw [PowerSeries.coeff_mul]
  have hmem : (k, 0) ∈ Finset.HasAntidiagonal.antidiagonal k := by
    rw [Finset.HasAntidiagonal.mem_antidiagonal]
    omega
  have hterm : A.coeff k * B.coeff 0 ≤
      ∑ p ∈ Finset.HasAntidiagonal.antidiagonal k, A.coeff p.1 * B.coeff p.2 := by
    rw [Complex.le_def]
    have hre : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
        0 ≤ (A.coeff p.1 * B.coeff p.2).re ∧ (A.coeff p.1 * B.coeff p.2).im = 0 := by
      intro p _
      have ha := Complex.le_def.mp (hA p.1)
      have hb := Complex.le_def.mp (hB p.2)
      constructor
      · simp [Complex.mul_re, ← ha.2, ← hb.2]; exact mul_nonneg ha.1 hb.1
      · simp [Complex.mul_im, ← ha.2, ← hb.2]
    constructor
    · rw [Complex.re_sum]
      exact Finset.single_le_sum (f := fun p : ℕ × ℕ => (A.coeff p.1 * B.coeff p.2).re)
        (fun p hp => (hre p hp).1) hmem
    · rw [Complex.im_sum, Finset.sum_eq_zero (fun p hp => (hre p hp).2), (hre (k, 0) hmem).2]
  simpa [hB0] using hterm

private lemma powerSeries_coeff_mul_nonneg {A B : PowerSeries ℂ}
    (hA : ∀ k, (0 : ℂ) ≤ A.coeff k)
    (hB : ∀ k, (0 : ℂ) ≤ B.coeff k) (k : ℕ) :
    (0 : ℂ) ≤ (A * B).coeff k := by
  rw [PowerSeries.coeff_mul, Complex.le_def]
  have hre : ∀ p ∈ Finset.HasAntidiagonal.antidiagonal k,
      0 ≤ (A.coeff p.1 * B.coeff p.2).re ∧ (A.coeff p.1 * B.coeff p.2).im = 0 := by
    intro p _
    have ha := Complex.le_def.mp (hA p.1)
    have hb := Complex.le_def.mp (hB p.2)
    constructor
    · simp [Complex.mul_re, ← ha.2, ← hb.2]; exact mul_nonneg ha.1 hb.1
    · simp [Complex.mul_im, ← ha.2, ← hb.2]
  constructor
  · rw [Complex.re_sum]
    exact Finset.sum_nonneg fun p hp => (hre p hp).1
  · rw [Complex.im_sum, Finset.sum_eq_zero (fun p hp => (hre p hp).2)]
    simp

private lemma powerSeries_prod_nonneg {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, ∀ k, (0 : ℂ) ≤ (f i).coeff k) (k : ℕ) :
    (0 : ℂ) ≤ (∏ i ∈ s, f i).coeff k := by
  classical
  induction s using Finset.induction generalizing k with
  | empty =>
    rw [Finset.prod_empty]
    by_cases hk : k = 0
    · subst hk; simp
    · simp [PowerSeries.coeff_one, hk]
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    exact powerSeries_coeff_mul_nonneg (hf a (Finset.mem_insert_self a s))
      (fun m => ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) m) k

private lemma powerSeries_prod_coeff_zero {ι : Type*} (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf0 : ∀ i ∈ s, (f i).coeff 0 = 1) :
    (∏ i ∈ s, f i).coeff 0 = 1 := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, PowerSeries.coeff_zero_eq_constantCoeff, map_mul,
      ← PowerSeries.coeff_zero_eq_constantCoeff,
      hf0 a (Finset.mem_insert_self a s), ih (fun i hi => hf0 i (Finset.mem_insert_of_mem hi)),
      one_mul]

private lemma powerSeries_prod_ge_single {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → PowerSeries ℂ)
    (hf : ∀ i ∈ s, ∀ k, (0 : ℂ) ≤ (f i).coeff k)
    (hf0 : ∀ i ∈ s, (f i).coeff 0 = 1)
    {a : ι} (ha : a ∈ s) (k : ℕ) :
    (f a).coeff k ≤ (∏ i ∈ s, f i).coeff k := by
  rw [← Finset.mul_prod_erase s f ha]
  exact powerSeries_coeff_mul_ge_left (hf a ha)
    (fun m => powerSeries_prod_nonneg (s.erase a) f (fun i hi => hf i (Finset.mem_of_mem_erase hi)) m)
    (powerSeries_prod_coeff_zero (s.erase a) f (fun i hi => hf0 i (Finset.mem_of_mem_erase hi))) k

private lemma geomSeries_nonneg {z : ℂ} (hz : (0 : ℂ) ≤ z) (k : ℕ) :
    (0 : ℂ) ≤ (geomSeries z).coeff k := by
  dsimp [geomSeries]
  rw [PowerSeries.coeff_mk]
  have ⟨hre, him⟩ := Complex.le_def.mp hz
  have hzeq : z = (z.re : ℂ) := Complex.ext rfl (by simp [← him])
  rw [hzeq, ← Complex.ofReal_pow, Complex.le_def, Complex.zero_re, Complex.zero_im,
    Complex.ofReal_re, Complex.ofReal_im]
  exact ⟨pow_nonneg hre k, rfl⟩

private lemma geomSeries_coeff_zero (z : ℂ) : (geomSeries z).coeff 0 = 1 := by
  simp [geomSeries]

private lemma symPowRSLocalSeries_ge_real_root {p : ℕ} (hp : p.Prime)
    (hlt : 4 * (p : ℝ) ^ 11 < (discCoeff p).re ^ 2) :
    ∃ μ : ℝ, (p : ℝ) ^ 11 < μ ^ 2 ∧
      ∀ r k : ℕ, (((μ ^ (2 * r)) ^ k : ℝ) : ℂ) ≤ (symPowRSLocalSeries r p).coeff k := by
  set t : ℝ := (discCoeff p).re
  set P : ℝ := (p : ℝ) ^ 11
  have hP_pos : 0 < P := pow_pos (Nat.cast_pos.mpr hp.pos) 11
  have hle : 4 * P ≤ t ^ 2 := hlt.le
  set d : ℝ := Real.sqrt (t ^ 2 - 4 * P)
  have hd_pos : 0 < d := Real.sqrt_pos.mpr (by linarith)
  have hd_sq : d ^ 2 = t ^ 2 - 4 * P := Real.sq_sqrt (by linarith)
  set a : ℝ := (t + d) / 2
  set b : ℝ := (t - d) / 2
  have hα : satakeAlpha p = (a : ℂ) := by
    dsimp [satakeAlpha, a, d, t, P]
    rw [if_pos hle]
  have hβ : satakeBeta p = (b : ℂ) := by
    dsimp [satakeBeta, b, d, t, P]
    rw [if_pos hle]
  have hab : a * b = P := by
    dsimp [a, b]
    nlinarith [hd_sq]
  set μ : ℝ := max |a| |b|
  have hμ_sq : P < μ ^ 2 := by
    have hne : a ≠ b := by dsimp [a, b]; linarith
    have habs_ne : |a| ≠ |b| := by
      intro heq
      have hsq : a ^ 2 = b ^ 2 := by
        rw [← sq_abs, ← sq_abs b, heq]
      have : (a - b) * (a + b) = 0 := by linarith
      rcases mul_eq_zero.mp this with h1 | h2
      · exact hne (by linarith)
      · have : a * b = -(a ^ 2) := by nlinarith
        nlinarith [sq_nonneg a]
    have habs_mul : |a| * |b| = P := by
      rw [← abs_mul, hab, abs_of_pos hP_pos]
    rcases lt_or_gt_of_ne habs_ne with hlt' | hgt'
    · have hμb : μ = |b| := max_eq_right hlt'.le
      rw [hμb]
      nlinarith [abs_nonneg a, abs_nonneg b]
    · have hμa : μ = |a| := max_eq_left hgt'.le
      rw [hμa]
      nlinarith [abs_nonneg a, abs_nonneg b]
  refine ⟨μ, hμ_sq, fun r k => ?_⟩
  have hsame_sign : ∀ i j : ℕ, i ≤ r → j ≤ r →
      (0 : ℝ) ≤ a ^ i * b ^ (r - i) * a ^ j * b ^ (r - j) := by
    intro i j hi hj
    rcases le_or_gt 0 a with ha0 | ha0
    · have hb0 : 0 ≤ b := by nlinarith [hab, hP_pos]
      positivity
    · have hb0 : b < 0 := by nlinarith [hab, hP_pos]
      have ha' : 0 ≤ -a := by linarith
      have hb' : 0 ≤ -b := by linarith
      have heq : a ^ i * b ^ (r - i) * a ^ j * b ^ (r - j) =
          (-a) ^ i * (-b) ^ (r - i) * (-a) ^ j * (-b) ^ (r - j) := by
        have h1 : (-a) ^ i * (-b) ^ (r - i) = (-1 : ℝ) ^ r * (a ^ i * b ^ (r - i)) := by
          rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow]
          have : i + (r - i) = r := by omega
          calc (-1 : ℝ) ^ i * a ^ i * ((-1 : ℝ) ^ (r - i) * b ^ (r - i))
              = ((-1 : ℝ) ^ i * (-1 : ℝ) ^ (r - i)) * (a ^ i * b ^ (r - i)) := by ring
            _ = (-1 : ℝ) ^ (i + (r - i)) * (a ^ i * b ^ (r - i)) := by rw [← pow_add]
            _ = (-1 : ℝ) ^ r * (a ^ i * b ^ (r - i)) := by rw [this]
        have h2 : (-a) ^ j * (-b) ^ (r - j) = (-1 : ℝ) ^ r * (a ^ j * b ^ (r - j)) := by
          rw [neg_eq_neg_one_mul a, neg_eq_neg_one_mul b, mul_pow, mul_pow]
          have : j + (r - j) = r := by omega
          calc (-1 : ℝ) ^ j * a ^ j * ((-1 : ℝ) ^ (r - j) * b ^ (r - j))
              = ((-1 : ℝ) ^ j * (-1 : ℝ) ^ (r - j)) * (a ^ j * b ^ (r - j)) := by ring
            _ = (-1 : ℝ) ^ (j + (r - j)) * (a ^ j * b ^ (r - j)) := by rw [← pow_add]
            _ = (-1 : ℝ) ^ r * (a ^ j * b ^ (r - j)) := by rw [this]
        have hsq : (-1 : ℝ) ^ r * (-1 : ℝ) ^ r = 1 := by
          rw [← mul_pow]; norm_num
        calc a ^ i * b ^ (r - i) * a ^ j * b ^ (r - j)
            = 1 * ((a ^ i * b ^ (r - i)) * (a ^ j * b ^ (r - j))) := by ring
          _ = ((-1 : ℝ) ^ r * (-1 : ℝ) ^ r) * ((a ^ i * b ^ (r - i)) * (a ^ j * b ^ (r - j))) := by
              rw [hsq]
          _ = ((-1 : ℝ) ^ r * (a ^ i * b ^ (r - i))) * ((-1 : ℝ) ^ r * (a ^ j * b ^ (r - j))) := by
              ring
          _ = ((-a) ^ i * (-b) ^ (r - i)) * ((-a) ^ j * (-b) ^ (r - j)) := by rw [h1, h2]
          _ = (-a) ^ i * (-b) ^ (r - i) * (-a) ^ j * (-b) ^ (r - j) := by ring
      rw [heq]
      positivity
  set s := Finset.range (r + 1) ×ˢ Finset.range (r + 1)
  set F : ℕ × ℕ → PowerSeries ℂ := fun ij =>
    geomSeries (satakeAlpha p ^ ij.1 * satakeBeta p ^ (r - ij.1) *
      satakeAlpha p ^ ij.2 * satakeBeta p ^ (r - ij.2))
  have hprod_eq : symPowRSLocalSeries r p = ∏ ij ∈ s, F ij := by
    dsimp [symPowRSLocalSeries, s, F]
    rw [Finset.prod_product]
  have hF_nonneg : ∀ ij ∈ s, ∀ m, (0 : ℂ) ≤ (F ij).coeff m := by
    intro ij hij m
    dsimp [F]
    apply geomSeries_nonneg
    rw [hα, hβ]
    have hi : ij.1 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hij).1)
    have hj : ij.2 ≤ r := Nat.lt_succ_iff.mp (Finset.mem_range.mp (Finset.mem_product.mp hij).2)
    have h0 := hsame_sign ij.1 ij.2 hi hj
    rw [Complex.le_def]
    refine ⟨?_, ?_⟩
    · norm_cast
    · norm_cast
  have hF0 : ∀ ij ∈ s, (F ij).coeff 0 = 1 := fun ij _ => geomSeries_coeff_zero _
  rw [hprod_eq]
  rcases le_total |b| |a| with hba | hab'
  · have hμa : μ = |a| := max_eq_left hba
    have hmem : (r, r) ∈ s := by simp [s]
    have hge := powerSeries_prod_ge_single s F hF_nonneg hF0 hmem k
    have hval : (F (r, r)).coeff k = (((μ ^ (2 * r)) ^ k : ℝ) : ℂ) := by
      dsimp [F, geomSeries]
      rw [PowerSeries.coeff_mk, hα, hβ, Nat.sub_self, pow_zero, mul_one, mul_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow, hμa]
      congr 1
      have ha2 : a ^ r * a ^ r = |a| ^ (2 * r) := by
        rw [← pow_add, show r + r = 2 * r by omega, pow_mul, pow_mul, sq_abs]
      rw [ha2]
    rwa [hval] at hge
  · have hμb : μ = |b| := max_eq_right hab'
    have hmem : (0, 0) ∈ s := by simp [s]
    have hge := powerSeries_prod_ge_single s F hF_nonneg hF0 hmem k
    have hval : (F (0, 0)).coeff k = (((μ ^ (2 * r)) ^ k : ℝ) : ℂ) := by
      dsimp [F, geomSeries]
      rw [PowerSeries.coeff_mk, hα, hβ, pow_zero, one_mul, mul_one,
        ← Complex.ofReal_pow, ← Complex.ofReal_mul, ← Complex.ofReal_pow, hμb]
      congr 1
      have hb2 : b ^ r * b ^ r = |b| ^ (2 * r) := by
        rw [← pow_add, show r + r = 2 * r by omega, pow_mul, pow_mul, sq_abs]
      rw [hb2]
    rwa [hval] at hge

private lemma langlands_prime_bound (h1 : H1) (h2 : H2) (h3 : H3) :
    ∀ p : ℕ, Prime p → (discCoeff p).re ^ 2 ≤ 4 * (p : ℝ) ^ 11 := by
  intro p hp
  have hp_nat : p.Prime := Nat.prime_iff.mpr hp
  by_contra hlt
  push Not at hlt
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_nat.pos
  have hP_pos : (0 : ℝ) < (p : ℝ) ^ 11 := pow_pos hp_pos 11
  obtain ⟨μ, hμ_sq, hμ_ge⟩ := symPowRSLocalSeries_ge_real_root hp_nat hlt
  set q : ℝ := μ ^ 2 / (p : ℝ) ^ 11
  have hq_gt : 1 < q := (one_lt_div hP_pos).mpr hμ_sq
  have hqr_le : ∀ r : ℕ, 1 ≤ r → q ^ r ≤ (p : ℝ) ^ 2 := by
    intro r hr
    have hsum : LSeriesSummable (symPowRSCoeff r) ((11 * (r : ℝ) + 2 : ℝ) : ℂ) :=
      landau_summable (h1 r) (h2 r) (h3 r hr) (by linarith : (11 * (r : ℝ) + 1 : ℝ) < 11 * (r : ℝ) + 2)
    have htend : Tendsto (LSeries.term (symPowRSCoeff r) ((11 * (r : ℝ) + 2 : ℝ) : ℂ)) atTop (𝓝 0) :=
      hsum.tendsto_cofinite_zero.comp Nat.cofinite_eq_atTop.symm.le
    have hpow_atTop : Tendsto (fun k : ℕ => p ^ k) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b =>
        ⟨b, fun k hk => le_trans hk (Nat.lt_pow_self hp_nat.one_lt).le⟩
    have htend_pk : Tendsto
        (fun k : ℕ => ‖LSeries.term (symPowRSCoeff r) ((11 * (r : ℝ) + 2 : ℝ) : ℂ) (p ^ k)‖)
        atTop (𝓝 0) := by
      simpa using (htend.comp hpow_atTop).norm
    by_contra hgt
    push Not at hgt
    have hbase_gt : 1 < (μ ^ (2 * r)) / ((p : ℝ) ^ (11 * r + 2)) := by
      have hden : 0 < (p : ℝ) ^ (11 * r + 2) := pow_pos hp_pos _
      rw [one_lt_div hden]
      have h1' : (p : ℝ) ^ 2 * ((p : ℝ) ^ 11) ^ r < (μ ^ 2) ^ r := by
        have hpow_pos : 0 < ((p : ℝ) ^ 11) ^ r := pow_pos hP_pos r
        exact (lt_div_iff₀ hpow_pos).mp (by simpa [q, div_pow] using hgt)
      have h2' : (μ ^ 2) ^ r = μ ^ (2 * r) := by rw [← pow_mul]
      have h3' : (p : ℝ) ^ 2 * ((p : ℝ) ^ 11) ^ r = (p : ℝ) ^ (11 * r + 2) := by
        rw [← pow_mul, ← pow_add]; ring
      linarith
    have hge1 : ∀ k : ℕ, 1 ≤ ‖LSeries.term (symPowRSCoeff r) ((11 * (r : ℝ) + 2 : ℝ) : ℂ) (p ^ k)‖ := by
      intro k
      have hge := hμ_ge r k
      have hpk_ne : p ^ k ≠ 0 := pow_ne_zero k hp_nat.ne_zero
      have hcoeff_pk : symPowRSCoeff r (p ^ k) = (symPowRSLocalSeries r p).coeff k := by
        dsimp [symPowRSCoeff]
        rw [if_neg hpk_ne]
        by_cases hk : k = 0
        · subst hk
          simp [symPowRSLocalSeries, geomSeries]
        · rw [Nat.primeFactors_pow p hk, hp_nat.primeFactors, Finset.prod_singleton,
            Nat.factorization_pow, Finsupp.smul_apply, hp_nat.factorization_self, smul_eq_mul,
            mul_one]
      rw [LSeries.term_of_ne_zero hpk_ne, hcoeff_pk]
      have hre_ge : (μ ^ (2 * r)) ^ k ≤ ((symPowRSLocalSeries r p).coeff k).re := by
        have hle' := (Complex.le_def.mp hge).1
        rwa [Complex.ofReal_re] at hle'
      have hnorm_ge : (μ ^ (2 * r)) ^ k ≤ ‖(symPowRSLocalSeries r p).coeff k‖ := by
        exact hre_ge.trans (le_trans (le_abs_self _) (Complex.abs_re_le_norm _))
      have hden_norm : ‖((p ^ k : ℕ) : ℂ) ^ ((11 * (r : ℝ) + 2 : ℝ) : ℂ)‖ =
          ((p : ℝ) ^ (11 * r + 2)) ^ k := by
        rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos
          (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hpk_ne))]
        simp only [Complex.ofReal_re, Nat.cast_pow]
        rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp_pos.le, mul_comm (k : ℝ),
          Real.rpow_mul hp_pos.le, Real.rpow_natCast]
        congr 1
        norm_cast
      rw [norm_div, hden_norm]
      have hden_pos : 0 < ((p : ℝ) ^ (11 * r + 2)) ^ k := pow_pos (pow_pos hp_pos _) k
      have h1_le : 1 ≤ ((μ ^ (2 * r)) / ((p : ℝ) ^ (11 * r + 2))) ^ k :=
        one_le_pow₀ hbase_gt.le
      rw [div_pow] at h1_le
      exact h1_le.trans (div_le_div_of_nonneg_right hnorm_ge hden_pos.le)
    have hlim : (1 : ℝ) ≤ 0 := ge_of_tendsto htend_pk (Eventually.of_forall hge1)
    linarith
  obtain ⟨r, hr⟩ := exists_nat_gt ((p : ℝ) ^ 2 / (q - 1))
  have hr1 : 1 ≤ r + 1 := Nat.succ_le_succ (Nat.zero_le r)
  have hbern : 1 + ((r + 1 : ℕ) : ℝ) * (q - 1) ≤ q ^ (r + 1) := by
    have := one_add_mul_le_pow (by linarith : (-2 : ℝ) ≤ q - 1) (r + 1)
    simpa [add_sub_cancel] using this
  have hle_p2 := hqr_le (r + 1) hr1
  have hr_gt : (p : ℝ) ^ 2 < (r : ℝ) * (q - 1) := (div_lt_iff₀ (by linarith : 0 < q - 1)).mp hr
  have hq1_pos : 0 < q - 1 := by linarith
  push_cast at hbern
  nlinarith

/- Section 4: Hecke prime-power recurrence for `ModularForm.discriminant`. -/

private noncomputable def gInf (p : ℕ) (hp : (p : ℝ) ≠ 0) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![(p : ℝ), 0; 0, 1] (by simp [hp])

private noncomputable def gFin (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : GL (Fin 2) ℝ :=
  Matrix.GeneralLinearGroup.mkOfDetNeZero !![1, (j : ℝ); 0, (p : ℝ)] (by simp [hp])

private lemma gInf_det (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp).det.val = (p : ℝ) := by
  simp [gInf]

private lemma gFin_det (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j).det.val = (p : ℝ) := by
  simp [gFin]

private lemma gInf_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) : (gInf p hp) 1 0 = 0 := by
  simp [gInf]

private lemma gFin_one_zero (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) : (gFin p hp j) 1 0 = 0 := by
  simp [gFin]

private lemma delta_slash_SL (γ : SL(2, ℤ)) :
    (ModularForm.discriminant ∣[(12 : ℤ)] (γ : GL (Fin 2) ℝ)) = ModularForm.discriminant :=
  CuspForm.discriminant.slash_action_eq' (γ : GL (Fin 2) ℝ) ⟨γ, rfl⟩

private noncomputable def TpDeltaFun (p : ℕ) (hp : (p : ℝ) ≠ 0) : ℍ → ℂ :=
  (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) +
    ∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)

private lemma sl_mat_val (γ : SL(2, ℤ)) :
    ((γ : GL (Fin 2) ℝ) : Matrix (Fin 2) (Fin 2) ℝ) =
      (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℝ) := rfl

private def Tpow (p : ℕ) : SL(2, ℤ) := ⟨!![1, (p : ℤ); 0, 1], by simp⟩

private lemma gInf_mul_T (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gInf p hp * (ModularGroup.T : GL (Fin 2) ℝ) =
      (Tpow p : GL (Fin 2) ℝ) * gInf p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gInf, Tpow, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gFin_mul_T_succ (p : ℕ) (hp : (p : ℝ) ≠ 0) (j : ℕ) :
    gFin p hp j * (ModularGroup.T : GL (Fin 2) ℝ) = gFin p hp (j + 1) := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j'
  fin_cases i <;> fin_cases j' <;>
    simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  ring

private lemma gFin_mul_T_wrap (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
    gFin p hp (p - 1) * (ModularGroup.T : GL (Fin 2) ℝ) =
      (ModularGroup.T : GL (Fin 2) ℝ) * gFin p hp 0 := by
  have hp1 : ((p - 1 : ℕ) : ℝ) + 1 = (p : ℝ) := by
    rw [Nat.cast_sub hp_pos, Nat.cast_one]
    ring
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [gFin, ModularGroup.T, Matrix.mul_apply, Fin.sum_univ_two]
  linarith

private lemma TpDeltaFun_T_invariant (p : ℕ) (hp_pos : 0 < p) (hp : (p : ℝ) ≠ 0) :
    (TpDeltaFun p hp ∣[(12 : ℤ)] ModularGroup.T) = TpDeltaFun p hp := by
  rw [SL_slash, TpDeltaFun, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [← SlashAction.slash_mul, gInf_mul_T p hp, SlashAction.slash_mul, delta_slash_SL]
  · have hterm : ∀ j ∈ Finset.range p,
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j) ∣[(12 : ℤ)]
          (ModularGroup.T : GL (Fin 2) ℝ) =
        ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp ((j + 1) % p) := by
      intro j hj
      rw [Finset.mem_range] at hj
      rw [← SlashAction.slash_mul]
      by_cases hlt : j + 1 < p
      · rw [Nat.mod_eq_of_lt hlt, gFin_mul_T_succ]
      · have hjeq : j = p - 1 := by omega
        have hmod : (j + 1) % p = 0 := by
          rw [hjeq, Nat.sub_add_cancel hp_pos, Nat.mod_self]
        rw [hmod, hjeq, gFin_mul_T_wrap p hp_pos hp, SlashAction.slash_mul, delta_slash_SL]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => (j + 1) % p) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j _
      exact Finset.mem_range.mpr (Nat.mod_lt _ hp_pos)
    · intro a ha b hb hab
      rw [Finset.mem_range] at ha hb
      by_cases ha' : a + 1 < p <;> by_cases hb' : b + 1 < p
      · rw [Nat.mod_eq_of_lt ha', Nat.mod_eq_of_lt hb'] at hab
        omega
      · have hbe : b + 1 = p := by omega
        rw [Nat.mod_eq_of_lt ha', hbe, Nat.mod_self] at hab
        omega
      · have hae : a + 1 = p := by omega
        rw [hae, Nat.mod_self, Nat.mod_eq_of_lt hb'] at hab
        omega
      · omega
    · intro y hy
      rw [Finset.mem_range] at hy
      by_cases hy0 : y = 0
      · refine ⟨p - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel hp_pos, Nat.mod_self, hy0]
      · refine ⟨y - 1, Finset.mem_range.mpr (by omega), ?_⟩
        rw [Nat.sub_add_cancel (by omega), Nat.mod_eq_of_lt hy]

private lemma gInf_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gInf p hp * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * gFin p hp 0 := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

private lemma gFin_zero_mul_S (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    gFin p hp 0 * (ModularGroup.S : GL (Fin 2) ℝ) =
      (ModularGroup.S : GL (Fin 2) ℝ) * gInf p hp := by
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext i j
  fin_cases i <;> fin_cases j <;> simp [gInf, gFin, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]

private def invNeg (p j : ℕ) : ℕ := ((-(j : ZMod p))⁻¹).val

private lemma invNeg_mem_Ico {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    invNeg p j ∈ Finset.Ico 1 p := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj ⊢
  have hne : (j : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hinv_ne : (-(j : ZMod p))⁻¹ ≠ 0 := inv_ne_zero (neg_ne_zero.mpr hne)
  have hval_ne : invNeg p j ≠ 0 := by
    intro h0
    apply hinv_ne
    rw [← ZMod.natCast_zmod_val (-(j : ZMod p))⁻¹]
    change ((invNeg p j : ℕ) : ZMod p) = 0
    rw [h0, Nat.cast_zero]
  exact ⟨by omega, ZMod.val_lt _⟩

private lemma invNeg_invNeg {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    invNeg p (invNeg p j) = j := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj
  dsimp [invNeg]
  rw [ZMod.natCast_zmod_val, inv_neg, inv_inv, neg_neg, ZMod.val_natCast, Nat.mod_eq_of_lt hj.2]

private lemma dvd_mul_invNeg_add_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    p ∣ j * invNeg p j + 1 := by
  have : Fact p.Prime := ⟨hp⟩
  rw [Finset.mem_Ico] at hj
  have hne : (j : ZMod p) ≠ 0 := by
    intro h
    have hdvd : p ∣ j := (ZMod.natCast_eq_zero_iff j p).mp h
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  dsimp [invNeg]
  rw [ZMod.natCast_zmod_val, inv_neg, mul_neg, mul_inv_cancel₀ hne]
  ring

private lemma gFin_mul_S_nonzero {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0)
    {j : ℕ} (hj : j ∈ Finset.Ico 1 p) :
    ∃ γ : SL(2, ℤ),
      gFin p hpR j * (ModularGroup.S : GL (Fin 2) ℝ) =
        (γ : GL (Fin 2) ℝ) * gFin p hpR (invNeg p j) := by
  obtain ⟨q, hq⟩ := dvd_mul_invNeg_add_one hp hj
  have hdet : (j : ℤ) * (-(invNeg p j : ℤ)) - (-(q : ℤ)) * (p : ℤ) = 1 := by
    have hqZ : (j : ℤ) * (invNeg p j : ℤ) + 1 = (p : ℤ) * (q : ℤ) := by exact_mod_cast hq
    linarith
  let γ : SL(2, ℤ) := ⟨!![(j : ℤ), -(q : ℤ); (p : ℤ), -(invNeg p j : ℤ)], by
    simpa [Matrix.det_fin_two] using hdet⟩
  refine ⟨γ, ?_⟩
  have hqR : (j : ℝ) * (invNeg p j : ℝ) + -(q : ℝ) * (p : ℝ) = -1 := by
    have hqR' : (j : ℝ) * (invNeg p j : ℝ) + 1 = (p : ℝ) * (q : ℝ) := by exact_mod_cast hq
    linarith
  apply Units.ext
  simp only [Units.val_mul, sl_mat_val]
  ext a b
  fin_cases a <;> fin_cases b <;>
    simp [gFin, γ, ModularGroup.S, Matrix.mul_apply, Fin.sum_univ_two]
  · linarith
  · ring

private lemma range_eq_insert_Ico {p : ℕ} (hp_pos : 0 < p) :
    Finset.range p = insert 0 (Finset.Ico 1 p) := by
  ext x
  simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
  omega

private lemma TpDeltaFun_S_invariant {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
    (TpDeltaFun p hpR ∣[(12 : ℤ)] ModularGroup.S) = TpDeltaFun p hpR := by
  have hp_pos : 0 < p := hp.pos
  have hsplit : TpDeltaFun p hpR =
      ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) +
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR 0)) +
      ∑ j ∈ Finset.Ico 1 p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) := by
    dsimp [TpDeltaFun]
    rw [range_eq_insert_Ico hp_pos, Finset.sum_insert (by simp), add_assoc]
  rw [hsplit, SL_slash, SlashAction.add_slash, SlashAction.add_slash, SlashAction.sum_slash]
  congr 1
  · rw [← SlashAction.slash_mul, ← SlashAction.slash_mul,
      gInf_mul_S p hpR, gFin_zero_mul_S p hpR,
      SlashAction.slash_mul, SlashAction.slash_mul, delta_slash_SL, add_comm]
  · have hterm : ∀ j ∈ Finset.Ico 1 p,
        (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) ∣[(12 : ℤ)]
          (ModularGroup.S : GL (Fin 2) ℝ) =
        ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR (invNeg p j) := by
      intro j hj
      obtain ⟨γ, hγ⟩ := gFin_mul_S_nonzero hp hpR hj
      rw [← SlashAction.slash_mul, hγ, SlashAction.slash_mul, delta_slash_SL]
    rw [Finset.sum_congr rfl hterm]
    refine Finset.sum_bij (fun j _ => invNeg p j) ?_ ?_ ?_ (fun _ _ => rfl)
    · intro j hj
      exact invNeg_mem_Ico hp hj
    · intro a ha b hb hab
      have := congrArg (invNeg p) hab
      rwa [invNeg_invNeg hp ha, invNeg_invNeg hp hb] at this
    · intro y hy
      exact ⟨invNeg p y, invNeg_mem_Ico hp hy, invNeg_invNeg hp hy⟩

private lemma TpDeltaFun_holo (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (TpDeltaFun p hp) := by
  dsimp [TpDeltaFun]
  have h1 : MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
    CuspForm.discriminant.holo'.slash 12 (gInf p hp)
  have h2 : ∀ s : Finset ℕ,
      MDifferentiable 𝓘(ℂ) 𝓘(ℂ)
        (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      change MDifferentiable 𝓘(ℂ) 𝓘(ℂ) (fun _ : ℍ => (0 : ℂ))
      exact mdifferentiable_const
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact (CuspForm.discriminant.holo'.slash 12 (gFin p hp a)).add ih
  exact h1.add (h2 (Finset.range p))

private lemma TpDeltaFun_isZeroAtImInfty (p : ℕ) (hp : (p : ℝ) ≠ 0) :
    IsZeroAtImInfty (TpDeltaFun p hp) := by
  dsimp [TpDeltaFun]
  have h1 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hp) :=
    ModularForm.discriminant_isZeroAtImInfty.slash 12 (gInf_one_zero p hp)
  have h2 : ∀ s : Finset ℕ,
      IsZeroAtImInfty (∑ j ∈ s, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp j)) := by
    intro s
    induction s using Finset.induction with
    | empty =>
      rw [Finset.sum_empty]
      exact tendsto_const_nhds
    | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      have ha0 : IsZeroAtImInfty (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hp a) :=
        ModularForm.discriminant_isZeroAtImInfty.slash 12 (gFin_one_zero p hp a)
      simpa [IsZeroAtImInfty, ZeroAtFilter] using ha0.add ih
  simpa [IsZeroAtImInfty, ZeroAtFilter] using h1.add (h2 (Finset.range p))

private noncomputable def TpDelta {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) : CuspForm 𝒮ℒ 12 where
  toFun := TpDeltaFun p hpR
  slash_action_eq' A hA := by
    obtain ⟨A, rfl⟩ := hA
    exact slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
      (TpDeltaFun_T_invariant p hp.pos hpR) A
  holo' := TpDeltaFun_holo p hpR
  zero_at_cusps' hc := by
    rw [Subgroup.IsArithmetic.isCusp_iff_isCusp_SL2Z] at hc
    rw [OnePoint.isZeroAt_iff_forall_SL2Z hc]
    intro γ _
    rw [slash_action_generators_SL2Z (TpDeltaFun_S_invariant hp hpR)
      (TpDeltaFun_T_invariant p hp.pos hpR)]
    exact TpDeltaFun_isZeroAtImInfty p hpR

private lemma TpDelta_eq_smul {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) :
    ∃ c : ℂ, TpDelta hp hpR = c • CuspForm.discriminant := by
  obtain ⟨c, hc⟩ := ModularFormClass.levelOne_weight_zero_const
    (CuspForm.discriminantEquiv (TpDelta hp hpR))
  refine ⟨c, ?_⟩
  ext z
  have hz : (CuspForm.discriminantEquiv (TpDelta hp hpR)) z = c := congrFun hc z
  rw [CuspForm.discriminantEquiv_apply, div_eq_iff (ModularForm.discriminant_ne_zero z)] at hz
  simpa [mul_comm] using hz

private lemma gInf_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ =
      (p : ℂ) ^ 11 * ModularForm.discriminant (gInf p hpR • τ) := by
  have hdet : 0 < (gInf p hpR).det.val := by
    rw [gInf_det]; exact Nat.cast_pos.mpr hp_pos
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    gInf_det, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
  have hdenom : UpperHalfPlane.denom (gInf p hpR) τ = 1 := by
    simp [UpperHalfPlane.denom, gInf]
  rw [hdenom]
  norm_num
  ring

private lemma gFin_slash_apply {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
    (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ =
      (p : ℂ)⁻¹ * ModularForm.discriminant (gFin p hpR j • τ) := by
  have hdet : 0 < (gFin p hpR j).det.val := by
    rw [gFin_det]; exact Nat.cast_pos.mpr hp_pos
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  rw [ModularForm.slash_apply, UpperHalfPlane.σ, if_pos hdet, ContinuousAlgEquiv.refl_apply,
    gFin_det, abs_of_pos (Nat.cast_pos.mpr hp_pos)]
  have hdenom : UpperHalfPlane.denom (gFin p hpR j) τ = (p : ℂ) := by
    simp [UpperHalfPlane.denom, gFin]
  rw [hdenom]
  have h11 : ((p : ℝ) : ℂ) ^ ((12 : ℤ) - 1) = (p : ℂ) ^ (11 : ℕ) := by norm_num
  have h12 : (p : ℂ) ^ (-(12 : ℤ)) = ((p : ℂ) ^ (12 : ℕ))⁻¹ := by norm_num
  rw [h11, h12]
  field_simp [hpC]

private lemma qParam_gInf {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) = Periodic.qParam 1 τ ^ p := by
  have hdet : 0 < (gInf p hpR).det.val := by
    rw [gInf_det]; exact Nat.cast_pos.mpr hp_pos
  have hcoe : (↑(gInf p hpR • τ) : ℂ) = (p : ℂ) * (τ : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gInf]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul]
  congr 1
  simp
  ring

private lemma qParam_gFin {p : ℕ} (hp_pos : 0 < p) (hpR : (p : ℝ) ≠ 0) (j : ℕ) (τ : ℍ) :
    Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) =
      Complex.exp (2 * π * I / (p : ℂ)) ^ j * Periodic.qParam (p : ℝ) τ := by
  have hdet : 0 < (gFin p hpR j).det.val := by
    rw [gFin_det]; exact Nat.cast_pos.mpr hp_pos
  have hcoe : (↑(gFin p hpR j • τ) : ℂ) = ((τ : ℂ) + (j : ℂ)) / (p : ℂ) := by
    rw [UpperHalfPlane.coe_smul_of_det_pos hdet]
    simp [UpperHalfPlane.num, UpperHalfPlane.denom, gFin]
  rw [Periodic.qParam, Periodic.qParam, hcoe, ← Complex.exp_nat_mul, ← Complex.exp_add]
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  ring

private lemma qParam_pow_p {p : ℕ} (hp_pos : 0 < p) (τ : ℍ) :
    Periodic.qParam (p : ℝ) τ ^ p = Periodic.qParam 1 τ := by
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  rw [Periodic.qParam, Periodic.qParam, ← Complex.exp_nat_mul]
  congr 1
  simp only [Complex.ofReal_one, div_one, Complex.ofReal_natCast]
  field_simp [hpC]

private lemma root_of_unity_sum {p : ℕ} (hp_pos : 0 < p) (n : ℕ) :
    (p : ℂ)⁻¹ * ∑ j ∈ Finset.range p, (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j =
      if p ∣ n then 1 else 0 := by
  set ζ : ℂ := Complex.exp (2 * π * I / (p : ℂ))
  have hpC : (p : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hp_pos)
  have hζp : (ζ ^ n) ^ p = 1 := by
    dsimp [ζ]
    rw [← pow_mul, ← Complex.exp_nat_mul]
    have hexp : ((n * p : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (n : ℂ) * (2 * ↑π * I) := by
      push_cast
      field_simp [hpC]
    rw [hexp, Complex.exp_eq_one_iff]
    exact ⟨(n : ℤ), by push_cast; rfl⟩
  by_cases hdvd : p ∣ n
  · rw [if_pos hdvd]
    obtain ⟨k, rfl⟩ := hdvd
    have hζn : ζ ^ (p * k) = 1 := by
      dsimp [ζ]
      rw [← Complex.exp_nat_mul]
      have hexp : ((p * k : ℕ) : ℂ) * (2 * ↑π * I / (p : ℂ)) = (k : ℂ) * (2 * ↑π * I) := by
        push_cast
        field_simp [hpC]
      rw [hexp, Complex.exp_eq_one_iff]
      exact ⟨(k : ℤ), by push_cast; rfl⟩
    simp [hζn, hpC]
  · rw [if_neg hdvd]
    have hne : ζ ^ n ≠ 1 := by
      intro h1
      dsimp [ζ] at h1
      rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff] at h1
      obtain ⟨k, hk⟩ := h1
      have h2pi : (2 : ℂ) * ↑π * I ≠ 0 := by
        simp [Real.pi_ne_zero, Complex.I_ne_zero]
      have hrat : (n : ℂ) / (p : ℂ) = (k : ℂ) := by
        apply mul_right_cancel₀ h2pi
        calc (n : ℂ) / (p : ℂ) * (2 * ↑π * I)
            = (n : ℂ) * (2 * ↑π * I / (p : ℂ)) := by ring
          _ = (k : ℂ) * (2 * ↑π * I) := hk
      have hmulC : (n : ℂ) = (k : ℂ) * (p : ℂ) := (div_eq_iff hpC).mp hrat
      have hmulZ : (n : ℤ) = k * (p : ℤ) := by
        have : ((n : ℤ) : ℂ) = ((k * (p : ℤ) : ℤ) : ℂ) := by push_cast; exact hmulC
        exact Int.cast_injective this
      have hdvdZ : (p : ℤ) ∣ (n : ℤ) := ⟨k, by linarith⟩
      exact hdvd (Int.ofNat_dvd.mp hdvdZ)
    rw [geom_sum_eq hne, hζp, sub_self, zero_div, mul_zero]

private lemma TpDelta_hasSum {p : ℕ} (hp : p.Prime) (hpR : (p : ℝ) ≠ 0) (τ : ℍ) :
    HasSum
      (fun k : ℕ =>
        ((if p ∣ k then (p : ℂ) ^ 11 * (qExpansion 1 ModularForm.discriminant).coeff (k / p)
          else 0) + (qExpansion 1 ModularForm.discriminant).coeff (p * k)) •
          Periodic.qParam 1 τ ^ k)
      (TpDelta hp hpR τ) := by
  set a : ℕ → ℂ := fun n => (qExpansion 1 ModularForm.discriminant).coeff n
  have hΔ : ∀ z : ℍ, HasSum (fun n : ℕ => a n * Periodic.qParam 1 z ^ n)
      (ModularForm.discriminant z) :=
    fun z => ModularForm.hasSum_qExpansion one_pos one_mem_strictPeriods_SL (f := CuspForm.discriminant) z
  have h1 : HasSum
      (fun k : ℕ =>
        (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k)
      ((ModularForm.discriminant ∣[(12 : ℤ)] gInf p hpR) τ) := by
    have hinf := (hΔ (gInf p hpR • τ)).mul_left ((p : ℂ) ^ 11)
    rw [← gInf_slash_apply hp.pos hpR τ] at hinf
    have hinj : Function.Injective (fun n : ℕ => p * n) :=
      mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff]
    · have hcomp : ((fun k : ℕ =>
          (if p ∣ k then (p : ℂ) ^ 11 * a (k / p) else 0) * Periodic.qParam 1 τ ^ k) ∘
          (fun n : ℕ => p * n)) =
          (fun n : ℕ => (p : ℂ) ^ 11 * (a n * Periodic.qParam 1 (↑(gInf p hpR • τ) : ℂ) ^ n)) := by
        funext n
        simp only [Function.comp_apply, if_pos (dvd_mul_right p n), Nat.mul_div_right n hp.pos,
          qParam_gInf hp.pos hpR τ, pow_mul]
        ring
      rw [hcomp]
      exact hinf
    · intro x hx
      have hndvd : ¬ p ∣ x := by
        intro ⟨k, hk⟩
        exact hx ⟨k, hk.symm⟩
      simp [hndvd]
  have h2 : HasSum
      (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k)
      (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
    have hfin : ∀ j ∈ Finset.range p,
        HasSum
          (fun n : ℕ =>
            ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
              (a n * Periodic.qParam (p : ℝ) τ ^ n))
          ((ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      intro j _
      have hj := (hΔ (gFin p hpR j • τ)).mul_left ((p : ℂ)⁻¹)
      rw [← gFin_slash_apply hp.pos hpR j τ] at hj
      have heq :
          (fun n : ℕ =>
            ((p : ℂ)⁻¹ * (Complex.exp (2 * π * I / (p : ℂ)) ^ n) ^ j) *
              (a n * Periodic.qParam (p : ℝ) τ ^ n)) =
          (fun n : ℕ => (p : ℂ)⁻¹ * (a n * Periodic.qParam 1 (↑(gFin p hpR j • τ) : ℂ) ^ n)) := by
        funext n
        rw [qParam_gFin hp.pos hpR j τ, mul_pow, ← pow_mul, ← pow_mul, mul_comm n j]
        ring
      rw [heq]
      exact hj
    have hsum := hasSum_sum hfin
    have hsum' : HasSum
        (fun n : ℕ => (if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0))
        (∑ j ∈ Finset.range p, (ModularForm.discriminant ∣[(12 : ℤ)] gFin p hpR j) τ) := by
      convert hsum using 1
      ext n
      rw [← Finset.sum_mul, ← Finset.mul_sum, root_of_unity_sum hp.pos n]
      split_ifs <;> simp
    have hinj : Function.Injective (fun k : ℕ => p * k) :=
      mul_right_injective₀ hp.ne_zero
    rw [← hinj.hasSum_iff] at hsum'
    · have hcomp : ((fun n : ℕ => if p ∣ n then a n * Periodic.qParam (p : ℝ) τ ^ n else 0) ∘
          (fun k : ℕ => p * k)) =
          (fun k : ℕ => a (p * k) * Periodic.qParam 1 τ ^ k) := by
        funext k
        simp only [Function.comp_apply, if_pos (dvd_mul_right p k), pow_mul, qParam_pow_p hp.pos τ]
      rw [← hcomp]
      exact hsum'
    · intro x hx
      have hndvd : ¬ p ∣ x := by
        intro ⟨k, hk⟩
        exact hx ⟨k, hk.symm⟩
      simp [hndvd]
  have hadd := h1.add h2
  convert hadd using 1
  · funext k
    dsimp [a]
    simp only [add_mul]
  · change (TpDeltaFun p hpR) τ = _
    simp [TpDeltaFun]

private lemma hecke_recurrence {p : ℕ} (hp : p.Prime) (m : ℕ) :
    discCoeff (p ^ (m + 2)) =
      discCoeff p * discCoeff (p ^ (m + 1)) - (p : ℂ) ^ 11 * discCoeff (p ^ m) := by
  have hpR : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  obtain ⟨c, hc⟩ := TpDelta_eq_smul hp hpR
  have hcoeff : ∀ k : ℕ,
      (if p ∣ k then (p : ℂ) ^ 11 * discCoeff (k / p) else 0) + discCoeff (p * k) =
      c * discCoeff k := by
    intro k
    have h1 := ModularFormClass.qExpansion_coeff_unique one_pos one_mem_strictPeriods_SL
      (f := TpDelta hp hpR) (TpDelta_hasSum hp hpR) k
    rw [hc, FunLike.coe_smul, ModularForm.qExpansion_smul one_pos one_mem_strictPeriods_SL] at h1
    simpa [discCoeff, PowerSeries.coeff_smul, smul_eq_mul, CuspForm.coe_discriminant] using h1
  have hc_eq : c = discCoeff p := by
    have h1 := hcoeff 1
    have hndvd : ¬ p ∣ 1 := fun h => hp.not_dvd_one h
    rw [if_neg hndvd, zero_add, mul_one] at h1
    have h1' : discCoeff 1 = 1 := ModularForm.discriminant_qExpansion_coeff_one
    rw [h1', mul_one] at h1
    exact h1.symm
  have hpow := hcoeff (p ^ (m + 1))
  have hdvd : p ∣ p ^ (m + 1) := dvd_pow_self p (Nat.succ_ne_zero m)
  have hdiv : p ^ (m + 1) / p = p ^ m := by
    rw [pow_succ, Nat.mul_div_cancel _ hp.pos]
  have hmul : p * p ^ (m + 1) = p ^ (m + 2) := by
    rw [← pow_succ']
  rw [if_pos hdvd, hdiv, hmul, hc_eq] at hpow
  linear_combination hpow

/- Section 5: Deduce prime-power growth from the prime bound and Hecke recurrence. -/

private lemma hecke_sum_formula {a : ℕ → ℂ} {p : ℕ} {α β : ℂ}
    (h0 : a 1 = 1) (h1 : a p = α + β)
    (hrec : ∀ m : ℕ, a (p ^ (m + 2)) = (α + β) * a (p ^ (m + 1)) - (α * β) * a (p ^ m)) :
    ∀ m : ℕ, a (p ^ m) = ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
  have hpair : ∀ m : ℕ,
      a (p ^ m) = ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) ∧
      a (p ^ (m + 1)) = ∑ j ∈ Finset.range (m + 2), α ^ j * β ^ (m + 1 - j) := by
    intro m
    induction m with
    | zero =>
      constructor
      · simp [h0]
      · simp [Finset.sum_range_succ, h1, add_comm]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [hrec k, ih.2, ih.1]
      have hsplit1 : ∑ j ∈ Finset.range (k + 3), α ^ j * β ^ (k + 2 - j) =
          β ^ (k + 2) + ∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 1 - j) := by
        rw [Finset.sum_range_succ']
        simp only [pow_zero, one_mul, Nat.sub_zero, Nat.succ_sub_succ_eq_sub]
        ring
      have hsplit2 : ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) =
          α ^ (k + 1) + ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k + 1 - j) := by
        rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, add_comm]
      have hα_mul : α * ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) =
          ∑ j ∈ Finset.range (k + 2), α ^ (j + 1) * β ^ (k + 1 - j) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => by ring
      have hβ_mul : β * ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k + 1 - j) =
          β ^ (k + 2) + α * β * ∑ j ∈ Finset.range k, α ^ j * β ^ (k - j) := by
        rw [Finset.mul_sum, Finset.sum_range_succ', Finset.mul_sum]
        simp only [pow_zero, one_mul, Nat.sub_zero]
        have htail : ∑ x ∈ Finset.range k, β * (α ^ (x + 1) * β ^ (k + 1 - (x + 1))) =
            ∑ x ∈ Finset.range k, α * β * (α ^ x * β ^ (k - x)) := by
          refine Finset.sum_congr rfl fun x _ => ?_
          rw [Nat.succ_sub_succ_eq_sub]
          ring
        rw [htail]
        ring
      have hlast : β * ∑ j ∈ Finset.range (k + 2), α ^ j * β ^ (k + 1 - j) -
          α * β * ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) = β ^ (k + 2) := by
        rw [hsplit2, mul_add, hβ_mul]
        have hstep : ∑ j ∈ Finset.range (k + 1), α ^ j * β ^ (k - j) =
            (∑ j ∈ Finset.range k, α ^ j * β ^ (k - j)) + α ^ k := by
          rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one]
        rw [hstep]
        ring
      rw [hsplit1, add_mul, hα_mul]
      linear_combination hlast
  exact fun m => (hpair m).1

private lemma poly_le_exp_bound (ε : ℝ) (hε : 0 < ε) :
    ∃ C : ℝ, ∀ m : ℕ, ((m + 1 : ℕ) : ℝ) ^ 2 ≤ C * (1 + ε) ^ m := by
  refine ⟨max 4 (4 / ε ^ 2 + 4 / ε + 1), fun m => ?_⟩
  rcases m with _ | _ | k
  · simp
  · have h1 : (4 : ℝ) ≤ max 4 (4 / ε ^ 2 + 4 / ε + 1) := le_max_left _ _
    have h2 : (1 : ℝ) ≤ 1 + ε := by linarith
    have h3 : ((1 + 1 : ℕ) : ℝ) ^ 2 = 4 := by norm_num
    rw [h3, pow_one]
    nlinarith
  · have hbinom : (1 : ℝ) + ((k + 2 : ℕ) : ℝ) * ε +
        (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * ε ^ 2 ≤ (1 + ε) ^ (k + 2) := by
      have hsum : (1 + ε) ^ (k + 2) =
          ∑ i ∈ Finset.range (k + 3), ε ^ i * (1 : ℝ) ^ (k + 2 - i) * ((k + 2).choose i : ℝ) := by
        rw [add_comm, add_pow]
      rw [hsum]
      have hsub : ({0, 1, 2} : Finset ℕ) ⊆ Finset.range (k + 3) := by
        intro i hi
        simp only [Finset.mem_insert, Finset.mem_singleton] at hi
        rw [Finset.mem_range]
        omega
      have hge :
          ∑ i ∈ ({0, 1, 2} : Finset ℕ),
            ε ^ i * (1 : ℝ) ^ (k + 2 - i) * ((k + 2).choose i : ℝ) ≤
          ∑ i ∈ Finset.range (k + 3),
            ε ^ i * (1 : ℝ) ^ (k + 2 - i) * ((k + 2).choose i : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg hsub fun i _ _ =>
          mul_nonneg (mul_nonneg (pow_nonneg hε.le _) (pow_nonneg zero_le_one _))
            (Nat.cast_nonneg _)
      have h3 : ∑ i ∈ ({0, 1, 2} : Finset ℕ),
          ε ^ i * (1 : ℝ) ^ (k + 2 - i) * ((k + 2).choose i : ℝ) =
          1 + ((k + 2 : ℕ) : ℝ) * ε +
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * ε ^ 2 := by
        simp only [Finset.sum_insert (by decide : (0 : ℕ) ∉ ({1, 2} : Finset ℕ)),
          Finset.sum_insert (by decide : (1 : ℕ) ∉ ({2} : Finset ℕ)), Finset.sum_singleton]
        have hc0 : ((k + 2).choose 0 : ℝ) = 1 := by simp
        have hc1 : ((k + 2).choose 1 : ℝ) = ((k + 2 : ℕ) : ℝ) := by simp
        have hc2 : ((k + 2).choose 2 : ℝ) = ((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2 := by
          rw [Nat.choose_two_right]
          have hdvd : 2 ∣ (k + 2) * (k + 2 - 1) := Nat.even_mul_pred_self (k + 2) |>.two_dvd
          rw [Nat.cast_div hdvd (by norm_num)]
          push_cast
          ring
        rw [hc0, hc1, hc2]
        ring
      linarith
    have hC : 4 / ε ^ 2 + 4 / ε + 1 ≤ max 4 (4 / ε ^ 2 + 4 / ε + 1) := le_max_right _ _
    have hε2 : 0 < ε ^ 2 := sq_pos_of_pos hε
    have hstep1 : (((k + 2 + 1 : ℕ) : ℝ) ^ 2) ≤
        (4 / ε ^ 2 + 4 / ε + 1) * (1 + ((k + 2 : ℕ) : ℝ) * ε +
          (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * ε ^ 2) := by
      have hk : (0 : ℝ) ≤ (k : ℝ) := Nat.cast_nonneg k
      have hterm1 : (4 / ε ^ 2) * (((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * ε ^ 2) =
          2 * ((k : ℝ) + 2) * ((k : ℝ) + 1) := by
        field_simp [hε.ne']
        ring
      have hterm2 : (4 / ε) * (((k : ℝ) + 2) * ε) = 4 * ((k : ℝ) + 2) := by
        field_simp [hε.ne']
      have hpos_rest : 0 ≤ (4 / ε ^ 2) * (1 + ((k : ℝ) + 2) * ε) +
          (4 / ε) * (1 + ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * ε ^ 2) +
          1 * (1 + ((k : ℝ) + 2) * ε + ((k : ℝ) + 2) * ((k : ℝ) + 1) / 2 * ε ^ 2) := by
        positivity
      push_cast
      nlinarith [hterm1, hterm2, hpos_rest]
    have hpow_pos : 0 ≤ (1 + ε) ^ (k + 2) := pow_nonneg (by linarith) _
    have hmid : 0 ≤ 4 / ε ^ 2 + 4 / ε + 1 := by positivity
    calc (((k + 2 + 1 : ℕ) : ℝ) ^ 2)
        ≤ (4 / ε ^ 2 + 4 / ε + 1) * (1 + ((k + 2 : ℕ) : ℝ) * ε +
            (((k + 2 : ℕ) : ℝ) * ((k + 1 : ℕ) : ℝ) / 2) * ε ^ 2) := hstep1
      _ ≤ (4 / ε ^ 2 + 4 / ε + 1) * (1 + ε) ^ (k + 2) :=
          mul_le_mul_of_nonneg_left hbinom hmid
      _ ≤ max 4 (4 / ε ^ 2 + 4 / ε + 1) * (1 + ε) ^ (k + 2) :=
          mul_le_mul_of_nonneg_right hC hpow_pos

theorem main : H1 → H2 → H3 → OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 h3 p hp ε hε
  have hp_nat : p.Prime := Nat.prime_iff.mpr hp
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_nat.pos
  have hbound : (discCoeff p).re ^ 2 ≤ 4 * (p : ℝ) ^ 11 := langlands_prime_bound h1 h2 h3 p hp
  set r : ℝ := (p : ℝ) ^ ((11 : ℝ) / 2)
  have hr_nonneg : 0 ≤ r := Real.rpow_nonneg hp_pos.le _
  have hr_sq : r ^ 2 = (p : ℝ) ^ 11 := by
    dsimp [r]
    rw [← Real.rpow_mul_natCast hp_pos.le]
    norm_num
  set x : ℝ := (discCoeff p).re / 2
  set y : ℝ := Real.sqrt (r ^ 2 - x ^ 2)
  set α : ℂ := ⟨x, y⟩
  set β : ℂ := ⟨x, -y⟩
  have hxy : x ^ 2 + y ^ 2 = r ^ 2 := by
    have hnn : 0 ≤ r ^ 2 - x ^ 2 := by dsimp [x]; linarith [hr_sq]
    dsimp [y]
    rw [Real.sq_sqrt hnn]
    ring
  have hα_norm : ‖α‖ = r := by
    have hsq : ‖α‖ ^ 2 = x * x + y * y := Complex.sq_norm α
    nlinarith [norm_nonneg α]
  have hβ_norm : ‖β‖ = r := by
    have hsq : ‖β‖ ^ 2 = x * x + (-y) * (-y) := Complex.sq_norm β
    nlinarith [norm_nonneg β]
  have hsum : discCoeff p = α + β := by
    apply Complex.ext
    · change (discCoeff p).re = x + x
      dsimp [x]; ring
    · change (discCoeff p).im = y + -y
      rw [discCoeff_im_zero p]; ring
  have hprod : α * β = (p : ℂ) ^ 11 := by
    apply Complex.ext
    · change x * x - y * (-y) = ((p : ℂ) ^ 11).re
      have hre : ((p : ℂ) ^ 11).re = (p : ℝ) ^ 11 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_re]
      rw [hre, ← hr_sq]
      linarith
    · change x * (-y) + y * x = ((p : ℂ) ^ 11).im
      have him : ((p : ℂ) ^ 11).im = 0 := by
        rw [← Complex.ofReal_natCast, ← Complex.ofReal_pow, Complex.ofReal_im]
      rw [him]; ring
  have hformula : ∀ m : ℕ, discCoeff (p ^ m) = ∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j) := by
    apply hecke_sum_formula ModularForm.discriminant_qExpansion_coeff_one hsum
    intro m
    rw [← hsum, hprod]
    exact hecke_recurrence hp_nat m
  obtain ⟨C, hC⟩ := poly_le_exp_bound ε hε
  refine ⟨C, fun m => ?_⟩
  have hnorm_le : ‖discCoeff (p ^ m)‖ ≤ ((m + 1 : ℕ) : ℝ) * r ^ m := by
    rw [hformula m]
    calc ‖∑ j ∈ Finset.range (m + 1), α ^ j * β ^ (m - j)‖
        ≤ ∑ j ∈ Finset.range (m + 1), ‖α ^ j * β ^ (m - j)‖ := norm_sum_le _ _
      _ = ∑ j ∈ Finset.range (m + 1), r ^ m := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have hj_le : j ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hj)
          rw [norm_mul, norm_pow, norm_pow, hα_norm, hβ_norm, ← pow_add,
            Nat.add_sub_of_le hj_le]
      _ = ((m + 1 : ℕ) : ℝ) * r ^ m := by simp
  have hsq_le : ‖discCoeff (p ^ m)‖ ^ 2 ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ((p : ℝ) ^ 11) ^ m := by
    have h1' : ‖discCoeff (p ^ m)‖ ^ 2 ≤ (((m + 1 : ℕ) : ℝ) * r ^ m) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) hnorm_le 2
    have h2' : (((m + 1 : ℕ) : ℝ) * r ^ m) ^ 2 = ((m + 1 : ℕ) : ℝ) ^ 2 * ((p : ℝ) ^ 11) ^ m := by
      rw [mul_pow, ← pow_mul, mul_comm m 2, pow_mul, hr_sq]
    linarith
  have hP_nonneg : 0 ≤ ((p : ℝ) ^ 11) ^ m := pow_nonneg (pow_nonneg hp_pos.le 11) m
  calc ‖(qExpansion 1 ModularForm.discriminant).coeff (p ^ m)‖ ^ 2
      = ‖discCoeff (p ^ m)‖ ^ 2 := rfl
    _ ≤ ((m + 1 : ℕ) : ℝ) ^ 2 * ((p : ℝ) ^ 11) ^ m := hsq_le
    _ ≤ (C * (1 + ε) ^ m) * ((p : ℝ) ^ 11) ^ m := mul_le_mul_of_nonneg_right (hC m) hP_nonneg
    _ = C * ((1 + ε) * (p : ℝ) ^ 11) ^ m := by rw [mul_pow, mul_assoc]

end OMA.R_RamanujanTau_ramanujan_petersson_R1_H2_R1_H2_R1_H2_R1
