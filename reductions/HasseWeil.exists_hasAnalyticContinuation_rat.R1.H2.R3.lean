import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1
import Mathlib.NumberTheory.LSeries.AbstractFuncEq
import Mathlib.NumberTheory.LSeries.MellinEqDirichlet
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Gamma.Deligne

-- Credit: @bigdegenenergy

/-!
Reduces the entire analytic continuation of `E.LSeries` on `Re s > 2` for rational elliptic curves
via Hecke's Mellin-transform functional equation (`WeakFEPair` / `IsStrongFEPair` and
`hasSum_mellin`) to three independent pillars:

1. `H1`: Uniform linear coefficient bound `|E.LFunction n| ≤ n` for all elliptic curves over `ℚ`.
2. `H2`: Invariance of `E.LFunction` under admissible `VariableChange ℚ`.
3. `H3`: Fricke involution functional equation `F(1/t) = w t² F(t)` (`w ∈ {1, -1}`) along the
   positive imaginary axis for the theta series `F(t) = ∑' n, a_n(E) exp(-2π n t / √N)` of every
   integral short Weierstrass elliptic curve `y² = x³ + A x + B`.
-/

open scoped Topology
open Filter MeasureTheory Set

namespace OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3

private lemma exists_short_integral_model (W : WeierstrassCurve ℚ) [W.IsElliptic] :
    ∃ (C : WeierstrassCurve.VariableChange ℚ) (A B : ℤ),
      4 * A ^ 3 + 27 * B ^ 2 ≠ 0 ∧
      C • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
  let r₁ : ℚ := -W.b₂ / 12
  let s₁ : ℚ := -W.a₁ / 2
  let t₁ : ℚ := -(W.a₃ + r₁ * W.a₁) / 2
  let C₁ : WeierstrassCurve.VariableChange ℚ := ⟨1, r₁, s₁, t₁⟩
  let W₁ : WeierstrassCurve ℚ := C₁ • W
  have ha1 : W₁.a₁ = 0 := by
    change (C₁ • W).a₁ = 0
    simp only [WeierstrassCurve.variableChange_a₁, C₁, s₁, inv_one, Units.val_one]
    ring
  have ha2 : W₁.a₂ = 0 := by
    change (C₁ • W).a₂ = 0
    simp only [WeierstrassCurve.variableChange_a₂, C₁, r₁, s₁, WeierstrassCurve.b₂,
      inv_one, Units.val_one]
    ring
  have ha3 : W₁.a₃ = 0 := by
    change (C₁ • W).a₃ = 0
    simp only [WeierstrassCurve.variableChange_a₃, C₁, r₁, t₁, inv_one, Units.val_one]
    ring
  let d : ℕ := W₁.a₄.den * W₁.a₆.den
  have hd_pos : 0 < d := Nat.mul_pos W₁.a₄.pos W₁.a₆.pos
  have hd_ne : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hd_pos.ne'
  let u : ℚˣ := (Units.mk0 (d : ℚ) hd_ne)⁻¹
  let C₂ : WeierstrassCurve.VariableChange ℚ := ⟨u, 0, 0, 0⟩
  have hu_inv : ((C₂.u⁻¹ : ℚˣ) : ℚ) = (d : ℚ) := by
    simp [C₂, u]
  let A : ℤ := (d : ℤ) ^ 3 * (W₁.a₄.num * (W₁.a₆.den : ℤ))
  let B : ℤ := (d : ℤ) ^ 5 * (W₁.a₆.num * (W₁.a₄.den : ℤ))
  have hA : (d : ℚ) ^ 4 * W₁.a₄ = (A : ℚ) := by
    have h4 : (W₁.a₄.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₄.pos.ne'
    have hrat : W₁.a₄ = (W₁.a₄.num : ℚ) / (W₁.a₄.den : ℚ) := (Rat.num_div_den W₁.a₄).symm
    rw [hrat]
    simp only [A, d]
    push_cast
    field_simp [h4]
  have hB : (d : ℚ) ^ 6 * W₁.a₆ = (B : ℚ) := by
    have h6 : (W₁.a₆.den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr W₁.a₆.pos.ne'
    have hrat : W₁.a₆ = (W₁.a₆.num : ℚ) / (W₁.a₆.den : ℚ) := (Rat.num_div_den W₁.a₆).symm
    rw [hrat]
    simp only [B, d]
    push_cast
    field_simp [h6]
  have heq : (C₂ * C₁) • W = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ := by
    rw [mul_smul]
    change C₂ • W₁ = ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ext
    · simp [WeierstrassCurve.variableChange_a₁, C₂, ha1]
    · simp [WeierstrassCurve.variableChange_a₂, C₂, ha1, ha2]
    · simp [WeierstrassCurve.variableChange_a₃, C₂, ha1, ha3]
    · simp only [WeierstrassCurve.variableChange_a₄, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hA
    · simp only [WeierstrassCurve.variableChange_a₆, hu_inv, C₂, ha1, ha2, ha3]
      simpa using hB
  have hΔ : ((C₂ * C₁) • W).Δ ≠ 0 := ((C₂ * C₁) • W).isUnit_Δ.ne_zero
  have hΔ_eq : ((⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩ : WeierstrassCurve ℚ)).Δ =
      -16 * (4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2) := by
    simp [WeierstrassCurve.Δ, WeierstrassCurve.b₂, WeierstrassCurve.b₄,
      WeierstrassCurve.b₆, WeierstrassCurve.b₈]
    ring
  rw [heq, hΔ_eq] at hΔ
  have hAB : 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 := by
    intro hzero
    apply hΔ
    have hq : 4 * (A : ℚ) ^ 3 + 27 * (B : ℚ) ^ 2 = 0 := by exact_mod_cast hzero
    rw [hq, mul_zero]
  exact ⟨C₂ * C₁, A, B, hAB, heq⟩

private lemma summable_nat_mul_exp_neg {α : ℝ} (hα : 0 < α) :
    Summable (fun n : ℕ => (n : ℝ) * Real.exp (-α * (n : ℝ))) := by
  have hlt : Real.exp (-(α / 2)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
  have hgeom : Summable (fun n : ℕ => (2 / α) * (Real.exp (-(α / 2))) ^ n) :=
    (summable_geometric_of_lt_one (Real.exp_nonneg _) hlt).mul_left (2 / α)
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hgeom
  have hlin : (α / 2) * (n : ℝ) ≤ Real.exp ((α / 2) * (n : ℝ)) := by
    linarith [Real.add_one_le_exp ((α / 2) * (n : ℝ))]
  have hnle : (n : ℝ) ≤ (2 / α) * Real.exp ((α / 2) * (n : ℝ)) := by
    calc (n : ℝ) = (2 / α) * ((α / 2) * (n : ℝ)) := by field_simp
      _ ≤ (2 / α) * Real.exp ((α / 2) * (n : ℝ)) :=
        mul_le_mul_of_nonneg_left hlin (by positivity)
  calc (n : ℝ) * Real.exp (-α * (n : ℝ))
      ≤ ((2 / α) * Real.exp ((α / 2) * (n : ℝ))) * Real.exp (-α * (n : ℝ)) :=
        mul_le_mul_of_nonneg_right hnle (Real.exp_nonneg _)
    _ = (2 / α) * (Real.exp ((α / 2) * (n : ℝ)) * Real.exp (-α * (n : ℝ))) := by ring
    _ = (2 / α) * Real.exp (-(α / 2) * (n : ℝ)) := by
        rw [← Real.exp_add]; congr 2; ring
    _ = (2 / α) * (Real.exp (-(α / 2))) ^ n := by
        rw [← Real.exp_nat_mul]; congr 2; ring

private lemma norm_bound_cast {z : ℤ} {n : ℕ} (h : |z| ≤ (n : ℤ)) :
    ‖(z : ℂ)‖ ≤ (n : ℝ) := by
  rw [Complex.norm_intCast]
  have h' : (|z| : ℝ) ≤ ((n : ℤ) : ℝ) := by exact_mod_cast h
  simpa using h'

private lemma continuousOn_theta (a : ℕ → ℂ) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ))
    {c : ℝ} (hc : 0 < c) :
    ContinuousOn (fun t : ℝ => ∑' n : ℕ, a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t)))
      (Ioi 0) := by
  intro t₀ ht₀
  have ht₀_pos : 0 < t₀ := ht₀
  let ε : ℝ := t₀ / 2
  have hε : 0 < ε := by positivity
  have hcont : ContinuousOn
      (fun t : ℝ => ∑' n : ℕ, a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t))) (Ici ε) := by
    refine continuousOn_tsum (u := fun n : ℕ => (n : ℝ) * Real.exp (-(c * ε) * (n : ℝ)))
      (fun n => ?_) (summable_nat_mul_exp_neg (mul_pos hc hε)) (fun n t ht => ?_)
    · fun_prop
    · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have hexp : Real.exp (-c * (n : ℝ) * t) ≤ Real.exp (-(c * ε) * (n : ℝ)) := by
        apply Real.exp_le_exp.mpr
        have hte : ε ≤ t := ht
        have hcn : 0 ≤ c * (n : ℝ) := mul_nonneg hc.le (Nat.cast_nonneg n)
        nlinarith
      exact mul_le_mul (ha n) hexp (Real.exp_nonneg _) (Nat.cast_nonneg n)
  exact (hcont.continuousAt (Ici_mem_nhds (by dsimp [ε]; linarith))).continuousWithinAt

private lemma isBigO_theta_atTop (a : ℕ → ℂ) (ha0 : a 0 = 0) (ha : ∀ n, ‖a n‖ ≤ (n : ℝ))
    {c : ℝ} (hc : 0 < c) (r : ℝ) :
    (fun t : ℝ => ∑' n : ℕ, a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t)))
      =O[atTop] (fun t : ℝ => t ^ r) := by
  let M : ℝ := ∑' n : ℕ, (n : ℝ) * Real.exp (-(c / 2) * (n : ℝ))
  have hsumM : Summable (fun n : ℕ => (n : ℝ) * Real.exp (-(c / 2) * (n : ℝ))) :=
    summable_nat_mul_exp_neg (half_pos hc)
  have hOexp : (fun t : ℝ => ∑' n : ℕ, a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t)))
      =O[atTop] (fun t : ℝ => Real.exp (-(c / 2) * t)) := by
    refine Asymptotics.IsBigO.of_bound M ?_
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
    have hterm : ∀ n : ℕ,
        ‖a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t))‖ ≤
          ((n : ℝ) * Real.exp (-(c / 2) * (n : ℝ))) * Real.exp (-(c / 2) * t) := by
      intro n
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp [ha0]
      · rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
        have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
        have hexp : Real.exp (-c * (n : ℝ) * t) ≤
            Real.exp (-(c / 2) * (n : ℝ)) * Real.exp (-(c / 2) * t) := by
          rw [← Real.exp_add]
          apply Real.exp_le_exp.mpr
          have hnt : (n : ℝ) + t ≤ 2 * ((n : ℝ) * t) := by nlinarith
          have hhalf : 0 ≤ c / 2 := by linarith
          nlinarith
        calc ‖a n‖ * Real.exp (-c * (n : ℝ) * t)
            ≤ (n : ℝ) * (Real.exp (-(c / 2) * (n : ℝ)) * Real.exp (-(c / 2) * t)) :=
              mul_le_mul (ha n) hexp (Real.exp_nonneg _) (Nat.cast_nonneg n)
          _ = ((n : ℝ) * Real.exp (-(c / 2) * (n : ℝ))) * Real.exp (-(c / 2) * t) := by ring
    have hsum_norm : Summable (fun n : ℕ =>
        ‖a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t))‖) :=
      Summable.of_nonneg_of_le (fun _ => norm_nonneg _) hterm
        (hsumM.mul_right (Real.exp (-(c / 2) * t)))
    calc ‖∑' n : ℕ, a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t))‖
        ≤ ∑' n : ℕ, ‖a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t))‖ :=
          norm_tsum_le_tsum_norm hsum_norm
      _ ≤ ∑' n : ℕ, ((n : ℝ) * Real.exp (-(c / 2) * (n : ℝ))) * Real.exp (-(c / 2) * t) :=
          hsum_norm.tsum_le_tsum hterm (hsumM.mul_right _)
      _ = M * Real.exp (-(c / 2) * t) := tsum_mul_right
      _ = M * ‖Real.exp (-(c / 2) * t)‖ := by
          rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
  have hdec : (fun t : ℝ => Real.exp (-(c / 2) * t)) =O[atTop] (fun t : ℝ => t ^ r) := by
    simpa [neg_mul] using (isLittleO_exp_neg_mul_rpow_atTop (half_pos hc) r).isBigO
  exact hOexp.trans hdec

private lemma summable_div_rpow_of_linear_bound (a : ℕ → ℂ) (ha0 : a 0 = 0)
    (ha : ∀ n, ‖a n‖ ≤ (n : ℝ)) {c σ : ℝ} (hc : 0 < c) (hσ : 2 < σ) :
    Summable (fun n : ℕ => ‖a n‖ / (c * (n : ℝ)) ^ σ) := by
  have hbase : Summable (fun n : ℕ => c ^ (-σ) * ((n : ℝ) ^ (σ - 1))⁻¹) :=
    (Real.summable_nat_rpow_inv.mpr (by linarith : 1 < σ - 1)).mul_left (c ^ (-σ))
  refine Summable.of_nonneg_of_le (fun n => by positivity) (fun n => ?_) hbase
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [ha0]
    positivity
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr hn
    rw [Real.mul_rpow hc.le hn_pos.le]
    calc ‖a n‖ / (c ^ σ * (n : ℝ) ^ σ)
        ≤ (n : ℝ) / (c ^ σ * (n : ℝ) ^ σ) :=
          div_le_div_of_nonneg_right (ha n) (by positivity)
      _ = c ^ (-σ) * ((n : ℝ) ^ (σ - 1))⁻¹ := by
          rw [Real.rpow_neg hc.le, Real.rpow_sub hn_pos, Real.rpow_one]
          have hcσ : c ^ σ ≠ 0 := (Real.rpow_pos_of_pos hc σ).ne'
          have hnσ : (n : ℝ) ^ σ ≠ 0 := (Real.rpow_pos_of_pos hn_pos σ).ne'
          have hne : (n : ℝ) ≠ 0 := hn_pos.ne'
          field_simp [hcσ, hnσ, hne]

/-- Uniform linear bound on the Dirichlet coefficients of rational elliptic curves. -/
def H1 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (n : ℕ),
    |E.LFunction n| ≤ (n : ℤ)

/-- Invariance of `WeierstrassCurve.LFunction` over `ℚ` under admissible `VariableChange ℚ`. -/
def H2 : Prop :=
  ∀ (E : WeierstrassCurve ℚ) [E.IsElliptic] (C : WeierstrassCurve.VariableChange ℚ),
    (C • E).LFunction = E.LFunction

/-- Fricke involution functional equation along the positive imaginary axis for the theta series
of every integral short Weierstrass elliptic curve `y² = x³ + A x + B`. -/
def H3 : Prop :=
  ∀ (A B : ℤ), 4 * A ^ 3 + 27 * B ^ 2 ≠ 0 →
    let E : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
    ∃ (N : ℕ) (w : ℤ), 0 < N ∧ (w = 1 ∨ w = -1) ∧
      ∀ t : ℝ, 0 < t →
        (∑' n : ℕ, (E.LFunction n : ℂ) *
          Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t⁻¹ / Real.sqrt (N : ℝ)))) =
        ((w : ℂ) * ((t : ℂ) ^ 2)) *
          (∑' n : ℕ, (E.LFunction n : ℂ) *
            Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t / Real.sqrt (N : ℝ))))

theorem main : H1 → H2 → H3 → OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1.H2 := by
  intro hbound hinv hfeq E hE
  obtain ⟨C, A, B, hAB, hmodel⟩ := exists_short_integral_model E
  let E' : WeierstrassCurve ℚ := ⟨0, 0, 0, (A : ℚ), (B : ℚ)⟩
  have hL_eq : E'.LFunction = E.LFunction := by
    have h1 : (C • E).LFunction = E.LFunction := hinv E C
    rwa [hmodel] at h1
  obtain ⟨N, w, hN, hw, hFE'⟩ := hfeq A B hAB
  let c : ℝ := 2 * Real.pi / Real.sqrt (N : ℝ)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN
  have hsqrtN_pos : 0 < Real.sqrt (N : ℝ) := Real.sqrt_pos.mpr hN_pos
  have hc_pos : 0 < c := div_pos (by positivity) hsqrtN_pos
  let a : ℕ → ℂ := fun n => (E.LFunction n : ℂ)
  have ha0 : a 0 = 0 := by simp [a]
  have ha_bound : ∀ n : ℕ, ‖a n‖ ≤ (n : ℝ) := fun n => norm_bound_cast (hbound E n)
  let F : ℝ → ℂ := fun t => ∑' n : ℕ, a n * Complex.ofReal (Real.exp (-c * (n : ℝ) * t))
  have hF_feq : ∀ t ∈ Ioi (0 : ℝ), F (1 / t) = ((w : ℂ) * ↑(t ^ (2 : ℝ))) • F t := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hraw := hFE' t ht_pos
    have hE'_eq : ∀ n : ℕ, (E'.LFunction n : ℂ) = a n := fun n => by
      simp only [a, hL_eq]
    have hrew1 : F (1 / t) = ∑' n : ℕ, (E'.LFunction n : ℂ) *
        Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t⁻¹ / Real.sqrt (N : ℝ))) := by
      refine tsum_congr fun n => ?_
      rw [hE'_eq n]
      congr 3
      dsimp [c]
      ring
    have hrew2 : F t = ∑' n : ℕ, (E'.LFunction n : ℂ) *
        Complex.ofReal (Real.exp (-2 * Real.pi * (n : ℝ) * t / Real.sqrt (N : ℝ))) := by
      refine tsum_congr fun n => ?_
      rw [hE'_eq n]
      congr 3
      dsimp [c]
      ring
    rw [hrew1, hrew2, hraw, smul_eq_mul]
    congr 1
    rw [Real.rpow_two, Complex.ofReal_pow]
  have hF_int : LocallyIntegrableOn F (Ioi 0) :=
    (continuousOn_theta a ha_bound hc_pos).locallyIntegrableOn measurableSet_Ioi
  have hF_top : ∀ r : ℝ, (fun t => F t - 0) =O[atTop] (fun t => t ^ r) := by
    intro r
    simpa only [sub_zero] using isBigO_theta_atTop a ha0 ha_bound hc_pos r
  have hw0 : (w : ℂ) ≠ 0 := by
    rcases hw with rfl | rfl <;> norm_num
  let P : WeakFEPair ℂ :=
    { f := F
      g := F
      k := 2
      ε := (w : ℂ)
      f₀ := 0
      g₀ := 0
      hf_int := hF_int
      hg_int := hF_int
      hk := by norm_num
      hε := hw0
      h_feq := hF_feq
      hf_top := hF_top
      hg_top := hF_top }
  have hP : IsStrongFEPair P := ⟨rfl, rfl⟩
  have hcC0 : (c : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hc_pos.ne'
  let L : ℂ → ℂ := fun s => P.Λ s * (c : ℂ) ^ s * (Complex.Gamma s)⁻¹
  have hL_diff : Differentiable ℂ L := by
    intro s
    exact ((hP.differentiable_Λ s).mul
      (differentiableAt_id.const_cpow (Or.inl hcC0))).mul
      (Complex.differentiable_one_div_Gamma s)
  refine ⟨L, fun z => hL_diff.analyticAt z, fun s hs => ?_⟩
  have hs0 : 0 < s.re := by linarith
  have hF_sum : ∀ t ∈ Ioi (0 : ℝ),
      HasSum (fun n : ℕ => a n * Complex.ofReal (Real.exp (-(c * (n : ℝ)) * t))) (F t) := by
    intro t ht
    have ht_pos : 0 < t := ht
    have hsumm : Summable (fun n : ℕ => a n * Complex.ofReal (Real.exp (-(c * (n : ℝ)) * t))) := by
      refine Summable.of_norm_bounded (g := fun n : ℕ => (n : ℝ) * Real.exp (-(c * t) * (n : ℝ)))
        (summable_nat_mul_exp_neg (mul_pos hc_pos ht_pos)) (fun n => ?_)
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
      have heq : -(c * (n : ℝ)) * t = -(c * t) * (n : ℝ) := by ring
      rw [heq]
      exact mul_le_mul_of_nonneg_right (ha_bound n) (Real.exp_nonneg _)
    convert hsumm.hasSum using 1
    dsimp [F]
    refine tsum_congr fun n => ?_
    congr 3
    ring
  have hm := hasSum_mellin (a := a) (p := fun n : ℕ => c * (n : ℝ)) (F := F) (s := s)
    (fun n => by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · exact Or.inl ha0
      · exact Or.inr (mul_pos hc_pos (Nat.cast_pos.mpr hn)))
    hs0 hF_sum (summable_div_rpow_of_linear_bound a ha0 ha_bound hc_pos hs)
  have hΛ_eq : P.Λ s = mellin F s := congrFun hP.Λ_eq s
  have hmul := hm.mul_right ((c : ℂ) ^ s * (Complex.Gamma s)⁻¹)
  have hG0 : Complex.Gamma s ≠ 0 := Complex.Gamma_ne_zero_of_re_pos hs0
  have hcs0 : (c : ℂ) ^ s ≠ 0 := (Complex.cpow_ne_zero_iff.mpr (Or.inl hcC0))
  have hterm_eq : (fun n : ℕ =>
      (Complex.Gamma s * a n / ((c * (n : ℝ) : ℝ) : ℂ) ^ s) *
        ((c : ℂ) ^ s * (Complex.Gamma s)⁻¹)) =
      LSeries.term ((↑) ∘ E.LFunction) s := by
    funext n
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [a]
    · rw [LSeries.term_of_ne_zero hn.ne']
      simp only [Function.comp_apply, a]
      rw [Complex.ofReal_mul,
        Complex.mul_cpow_ofReal_nonneg hc_pos.le (Nat.cast_nonneg n),
        Complex.ofReal_natCast]
      field_simp [hG0, hcs0]
  rw [hterm_eq, ← hΛ_eq] at hmul
  have htsum : (∑' n : ℕ, LSeries.term ((↑) ∘ E.LFunction) s n) =
      P.Λ s * ((c : ℂ) ^ s * (Complex.Gamma s)⁻¹) := hmul.tsum_eq
  dsimp only [L]
  rw [WeierstrassCurve.LSeries, _root_.LSeries, htsum]
  ring

end OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3
