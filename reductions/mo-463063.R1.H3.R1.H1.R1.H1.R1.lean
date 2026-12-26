import OMAReductions.R_mo_463063_R1_H3_R1_H1_R1
import Mathlib

/-!
# Neumann-mode reduction for the one-particle decay in mo-463063

Credit: @bigdegenenergy

The target asks for a measurable flow map and for late-time decay of every clipped
sign test of the first coordinate of the tagged particle. We split it into
- `H1`: existence, measurability and uniqueness of the nonsingular flow at time `T`,
  almost surely for the initial law (no statement about late times);
- `H2`: late-time decay of the single modes `sin ((2 k + 1) pi x / 2)`. These are the
  odd Neumann eigenfunctions of the interval `[-1, 1]`.

The reduction proves that the odd modes span all odd polynomials in `sin (pi x / 2)`,
and uses the Weierstrass theorem to approximate each clipped test on `[-1, 1]`.
`H2` keeps the open part: decay at all late times, uniformly in the particle count.
On paper it is equivalent to the decay statement in the target, because clipped tests
also span the odd modes. So this step removes the flow and the test family only.
-/

-- Credit: @bigdegenenergy

namespace OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1

open OMA.S_mo_463063
open Set MeasureTheory
open scoped ENNReal

/-- Almost sure existence and uniqueness of a measurable nonsingular flow at each time. -/
def H1 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∃ N : ℕ, ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
      cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → 0 < T →
      ∃ Φ : Config (n + 2) × Config (n + 2) → Config (n + 2),
        Measurable Φ ∧
        ∀ᵐ z ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1),
          ∀ y, Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε T z.1 z.2 y ↔ y = Φ z

/-- Late-time decay of each odd Neumann mode of one tagged particle. -/
def H2 : Prop :=
  ∀ (r cMin cMax : ℝ), 0 < r → 0 < cMin → cMin ≤ cMax →
    ∀ (k : ℕ) (η : ℝ), 0 < η → ∃ N : ℕ, ∃ T₀ > (0 : ℝ),
      ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → T₀ ≤ T →
        ∀ Φ : Config (n + 2) × Config (n + 2) → Config (n + 2), Measurable Φ →
          (∀ᵐ z ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1),
            ∀ y, Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε T z.1 z.2 y ↔ y = Φ z) →
          |∫ z, Real.sin ((2 * (k : ℝ) + 1) * (Real.pi / 2 * Φ z (0, 0)))
            ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1)| ≤ η

section Approximation

private noncomputable def clip (a x : ℝ) : ℝ := max (-1) (min 1 (x / a))

private lemma clip_continuous (a : ℝ) : Continuous (clip a) :=
  continuous_const.max (continuous_const.min (continuous_id.div_const a))

private lemma clip_odd (a x : ℝ) : clip a (-x) = -clip a x := by
  unfold clip
  rw [neg_div]
  generalize x / a = u
  simp only [max_def, min_def]
  split_ifs <;> linarith

private noncomputable def mode (k : ℕ) : ℝ → ℝ := fun θ => Real.sin ((2 * (k : ℝ) + 1) * θ)

private def modes : Submodule ℝ (ℝ → ℝ) := Submodule.span ℝ (Set.range mode)

private lemma sin_sq_mul_mode {g : ℝ → ℝ} (hg : g ∈ modes) :
    (fun θ => Real.sin θ ^ 2 * g θ) ∈ modes := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    have key : ∀ j : ℕ, mode j ∈ modes := fun j => Submodule.subset_span ⟨j, rfl⟩
    rcases k with _ | k
    · have h : (fun θ => Real.sin θ ^ 2 * mode 0 θ) =
          (3 / 4 : ℝ) • mode 0 + (-(1 / 4) : ℝ) • mode 1 := by
        funext θ
        simp only [mode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        have h3 := Real.sin_three_mul θ
        norm_num
        rw [h3]; ring
      rw [h]
      exact modes.add_mem (modes.smul_mem _ (key 0)) (modes.smul_mem _ (key 1))
    · have h : (fun θ => Real.sin θ ^ 2 * mode (k + 1) θ) =
          (1 / 2 : ℝ) • mode (k + 1) + ((-(1 / 4) : ℝ) • mode (k + 2) +
            (-(1 / 4) : ℝ) • mode k) := by
        funext θ
        simp only [mode, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        push_cast
        have e1 : (2 * ((k : ℝ) + 2) + 1) * θ = (2 * ((k : ℝ) + 1) + 1) * θ + 2 * θ := by ring
        have e2 : (2 * (k : ℝ) + 1) * θ = (2 * ((k : ℝ) + 1) + 1) * θ - 2 * θ := by ring
        rw [e1, e2, Real.sin_add, Real.sin_sub, Real.cos_two_mul, Real.cos_sq']
        ring
      rw [h]
      exact modes.add_mem (modes.smul_mem _ (key _))
        (modes.add_mem (modes.smul_mem _ (key _)) (modes.smul_mem _ (key _)))
  | zero =>
    have h : (fun θ => Real.sin θ ^ 2 * (0 : ℝ → ℝ) θ) = 0 := by
      funext θ; simp
    rw [h]; exact modes.zero_mem
  | add x y _ _ hx hy =>
    have h : (fun θ => Real.sin θ ^ 2 * (x + y) θ) =
        (fun θ => Real.sin θ ^ 2 * x θ) + fun θ => Real.sin θ ^ 2 * y θ := by
      funext θ; simp [mul_add]
    rw [h]; exact modes.add_mem hx hy
  | smul c x _ hx =>
    have h : (fun θ => Real.sin θ ^ 2 * (c • x) θ) = c • fun θ => Real.sin θ ^ 2 * x θ := by
      funext θ; simp only [Pi.smul_apply, smul_eq_mul]; ring
    rw [h]; exact modes.smul_mem c hx

private lemma sin_odd_pow_mem (m : ℕ) : (fun θ => Real.sin θ ^ (2 * m + 1)) ∈ modes := by
  induction m with
  | zero =>
    have h : (fun θ => Real.sin θ ^ (2 * 0 + 1)) = mode 0 := by
      funext θ; simp [mode]
    rw [h]; exact Submodule.subset_span ⟨0, rfl⟩
  | succ m ih =>
    have h : (fun θ => Real.sin θ ^ (2 * (m + 1) + 1)) =
        fun θ => Real.sin θ ^ 2 * Real.sin θ ^ (2 * m + 1) := by
      funext θ; ring
    rw [h]; exact sin_sq_mul_mode ih

private lemma odd_part_mem (p : Polynomial ℝ) :
    (fun θ => (p.eval (Real.sin θ) - p.eval (-Real.sin θ)) / 2) ∈ modes := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    have h : (fun θ => ((p + q).eval (Real.sin θ) - (p + q).eval (-Real.sin θ)) / 2) =
        (fun θ => (p.eval (Real.sin θ) - p.eval (-Real.sin θ)) / 2) +
          fun θ => (q.eval (Real.sin θ) - q.eval (-Real.sin θ)) / 2 := by
      funext θ; simp only [Polynomial.eval_add, Pi.add_apply]; ring
    rw [h]; exact modes.add_mem hp hq
  | monomial n a =>
    rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
    · have h : (fun θ => ((Polynomial.monomial (2 * m) a).eval (Real.sin θ) -
          (Polynomial.monomial (2 * m) a).eval (-Real.sin θ)) / 2) = 0 := by
        funext θ
        simp [Polynomial.eval_monomial, (even_two_mul m).neg_pow]
      rw [h]; exact modes.zero_mem
    · have h : (fun θ => ((Polynomial.monomial (2 * m + 1) a).eval (Real.sin θ) -
          (Polynomial.monomial (2 * m + 1) a).eval (-Real.sin θ)) / 2) =
          a • fun θ => Real.sin θ ^ (2 * m + 1) := by
        funext θ
        simp only [Polynomial.eval_monomial, (odd_two_mul_add_one m).neg_pow, Pi.smul_apply,
          smul_eq_mul]
        ring
      rw [h]; exact modes.smul_mem a (sin_odd_pow_mem m)

/-- Each clipped sign is a uniform limit on `[-1, 1]` of combinations of odd modes. -/
private lemma clip_approx (a : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ g ∈ modes, ∀ x ∈ Icc (-1 : ℝ) 1, |clip a x - g (Real.pi / 2 * x)| ≤ δ := by
  let h : ℝ → ℝ := fun s => clip a (2 / Real.pi * Real.arcsin s)
  have hh : Continuous h :=
    (clip_continuous a).comp (continuous_const.mul Real.continuous_arcsin)
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn (-1) 1 h hh.continuousOn δ hδ
  refine ⟨_, odd_part_mem p, fun x hx => ?_⟩
  have hpi := Real.pi_pos
  set s := Real.sin (Real.pi / 2 * x) with hs
  have hs1 : s ∈ Icc (-1 : ℝ) 1 := ⟨Real.neg_one_le_sin _, Real.sin_le_one _⟩
  have hs2 : -s ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hs1.2], by linarith [hs1.1]⟩
  have harc : Real.arcsin s = Real.pi / 2 * x :=
    Real.arcsin_sin (by nlinarith [hx.1]) (by nlinarith [hx.2])
  have e1 : h s = clip a x := by
    change clip a (2 / Real.pi * Real.arcsin s) = _
    rw [harc]; congr 1; field_simp
  have e2 : h (-s) = -clip a x := by
    change clip a (2 / Real.pi * Real.arcsin (-s)) = _
    rw [Real.arcsin_neg, harc, ← clip_odd]; congr 1; field_simp
  have b1 := abs_lt.mp (hp s hs1)
  have b2 := abs_lt.mp (hp (-s) hs2)
  rw [e1] at b1
  rw [e2] at b2
  change |clip a x - (p.eval s - p.eval (-s)) / 2| ≤ δ
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

end Approximation

section Bounds

private lemma normalized_mass {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    (μ univ)⁻¹ * μ univ ≤ 1 := by
  rcases eq_or_ne (μ univ) 0 with h0 | h0
  · simp [h0]
  rcases eq_or_ne (μ univ) ⊤ with ht | ht
  · simp [ht]
  rw [ENNReal.inv_mul_cancel h0 ht]

private lemma initial_mass_le_one (m : ℕ) (R : Fin 2 → ℝ) (ε : ℝ) :
    initialLaw m R ε 1 univ ≤ 1 := by
  unfold initialLaw
  rw [← Set.univ_prod_univ]
  refine (Measure.prod_prod_le _ _).trans ?_
  exact (mul_le_mul' (normalized_mass _) (normalized_mass _)).trans_eq (one_mul _)

private lemma reaches_box {m : ℕ} {R : Fin 2 → ℝ} {ε T : ℝ} {x v y : Config m}
    (h : Reaches R ε T x v y) (i : Fin m) (d : Fin 2) : |y (i, d)| ≤ R d - ε := by
  obtain ⟨k, t, q, w, hmono, -, -, -, hqy, -, hseg, -⟩ := h
  obtain ⟨hstep, hadm⟩ := hseg (Fin.last k)
  have hle : t (Fin.last k).castSucc ≤ t (Fin.last k).succ :=
    (hmono (Fin.castSucc_lt_succ)).le
  have ha := hadm (t (Fin.last k).succ) ⟨hle, le_rfl⟩
  rw [← hstep, Fin.succ_last, hqy] at ha
  exact ha.1 i d

/-- The property that is passed from single modes to their linear span. -/
private def Decays (r cMin cMax : ℝ) (g : ℝ → ℝ) : Prop :=
  Continuous g ∧ (∃ C, ∀ θ, |g θ| ≤ C) ∧
    ∀ η : ℝ, 0 < η → ∃ N : ℕ, ∃ T₀ > (0 : ℝ),
      ∀ (n : ℕ) (ε T : ℝ), N ≤ n →
        cMin ≤ ((n + 2 : ℕ) : ℝ) * ε → ((n + 2 : ℕ) : ℝ) * ε ≤ cMax → T₀ ≤ T →
        ∀ Φ : Config (n + 2) × Config (n + 2) → Config (n + 2), Measurable Φ →
          (∀ᵐ z ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1),
            ∀ y, Reaches (fun d : Fin 2 => if d = 0 then 1 else r) ε T z.1 z.2 y ↔ y = Φ z) →
          |∫ z, g (Real.pi / 2 * Φ z (0, 0))
            ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1)| ≤ η

private lemma integrable_test {m : ℕ} (μ : Measure (Config (m + 2) × Config (m + 2)))
    [IsFiniteMeasure μ] {g : ℝ → ℝ} (hg : Continuous g) {C : ℝ} (hC : ∀ θ, |g θ| ≤ C)
    {Φ : Config (m + 2) × Config (m + 2) → Config (m + 2)} (hΦ : Measurable Φ) :
    Integrable (fun z => g (Real.pi / 2 * Φ z (0, 0))) μ := by
  have hm : Measurable fun z => Φ z (0, 0) :=
    (EuclideanSpace.proj ((0 : Fin (m + 2)), (0 : Fin 2))).continuous.measurable.comp hΦ
  exact (integrable_const C).mono' (hg.measurable.comp (hm.const_mul _)).aestronglyMeasurable
    (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hC _)

private lemma decays_of_mem (h2 : H2) {r cMin cMax : ℝ} (hr : 0 < r) (hc : 0 < cMin)
    (hcc : cMin ≤ cMax) {g : ℝ → ℝ} (hg : g ∈ modes) : Decays r cMin cMax g := by
  induction hg using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨k, rfl⟩ := hx
    refine ⟨Real.continuous_sin.comp (continuous_const.mul continuous_id),
      ⟨1, fun θ => Real.abs_sin_le_one _⟩, fun η hη => ?_⟩
    exact h2 r cMin cMax hr hc hcc k η hη
  | zero =>
    refine ⟨continuous_const, ⟨0, fun θ => by simp⟩, fun η hη => ⟨0, 1, one_pos, ?_⟩⟩
    intro n ε T _ _ _ _ Φ _ _
    simpa using hη.le
  | add x y _ _ hx hy =>
    obtain ⟨cx, ⟨Cx, bx⟩, dx⟩ := hx
    obtain ⟨cy, ⟨Cy, bY⟩, dy⟩ := hy
    refine ⟨cx.add cy, ⟨Cx + Cy, fun θ => (abs_add_le _ _).trans (add_le_add (bx θ) (bY θ))⟩,
      fun η hη => ?_⟩
    obtain ⟨N₁, T₁, hT₁, h₁⟩ := dx (η / 2) (half_pos hη)
    obtain ⟨N₂, T₂, hT₂, h₂⟩ := dy (η / 2) (half_pos hη)
    refine ⟨max N₁ N₂, max T₁ T₂, lt_max_of_lt_left hT₁, ?_⟩
    intro n ε T hn hlo hhi hT Φ hΦ hR
    have i1 := h₁ n ε T (le_of_max_le_left hn) hlo hhi (le_of_max_le_left hT) Φ hΦ hR
    have i2 := h₂ n ε T (le_of_max_le_right hn) hlo hhi (le_of_max_le_right hT) Φ hΦ hR
    set μ := initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1
    have : IsFiniteMeasure μ := ⟨(initial_mass_le_one _ _ _).trans_lt ENNReal.one_lt_top⟩
    have e : ∫ z, (x + y) (Real.pi / 2 * Φ z (0, 0)) ∂μ =
        ∫ z, x (Real.pi / 2 * Φ z (0, 0)) ∂μ + ∫ z, y (Real.pi / 2 * Φ z (0, 0)) ∂μ :=
      integral_add (integrable_test μ cx bx hΦ) (integrable_test μ cy bY hΦ)
    rw [e]
    exact (abs_add_le _ _).trans (by linarith)
  | smul c x _ hx =>
    obtain ⟨cx, ⟨Cx, bx⟩, dx⟩ := hx
    refine ⟨cx.const_smul c, ⟨|c| * Cx, fun θ => ?_⟩, fun η hη => ?_⟩
    · simp only [Pi.smul_apply, smul_eq_mul, abs_mul]
      exact mul_le_mul_of_nonneg_left (bx θ) (abs_nonneg c)
    have hc1 : 0 < |c| + 1 := by positivity
    obtain ⟨N₁, T₁, hT₁, h₁⟩ := dx (η / (|c| + 1)) (div_pos hη hc1)
    refine ⟨N₁, T₁, hT₁, ?_⟩
    intro n ε T hn hlo hhi hT Φ hΦ hR
    have i1 := h₁ n ε T hn hlo hhi hT Φ hΦ hR
    simp only [Pi.smul_apply, smul_eq_mul]
    rw [integral_const_mul, abs_mul]
    refine (mul_le_mul_of_nonneg_left i1 (abs_nonneg c)).trans ?_
    rw [← mul_div_assoc, div_le_iff₀ hc1]
    nlinarith [abs_nonneg c]

end Bounds

theorem main : H1 → H2 → OMA.R_mo_463063_R1_H3_R1_H1_R1.H1 := by
  intro h1 h2 r cMin cMax hr hc hcc a η _ha hη
  obtain ⟨N₁, h₁⟩ := h1 r cMin cMax hr hc hcc
  obtain ⟨g, hg, hga⟩ := clip_approx a (half_pos hη)
  obtain ⟨cg, ⟨C, bg⟩, dg⟩ := decays_of_mem h2 hr hc hcc hg
  obtain ⟨N₂, T₀, hT₀, h₂⟩ := dg (η / 2) (half_pos hη)
  refine ⟨max N₁ N₂, T₀, hT₀, ?_⟩
  intro n ε T hn hlo hhi hT
  obtain ⟨Φ, hΦ, hR⟩ := h₁ n ε T (le_of_max_le_left hn) hlo hhi (hT₀.trans_le hT)
  have hint := h₂ n ε T (le_of_max_le_right hn) hlo hhi hT Φ hΦ hR
  have hε : 0 < ε := by
    have hp : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    exact (mul_pos_iff_of_pos_left hp).mp (hc.trans_le hlo)
  refine ⟨Φ, hΦ, hR, ?_⟩
  change |∫ z, clip a (Φ z (0, 0))
    ∂(initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1)| ≤ η
  set μ := initialLaw (n + 2) (fun d : Fin 2 => if d = 0 then 1 else r) ε 1 with hμ
  have hmass : μ univ ≤ 1 := initial_mass_le_one _ _ _
  have : IsFiniteMeasure μ := ⟨hmass.trans_lt ENNReal.one_lt_top⟩
  have hreal : μ.real univ ≤ 1 := by
    simpa [measureReal_def] using ENNReal.toReal_mono ENNReal.one_ne_top hmass
  have hm : Measurable fun z => Φ z (0, 0) :=
    (EuclideanSpace.proj ((0 : Fin (n + 2)), (0 : Fin 2))).continuous.measurable.comp hΦ
  have ig := integrable_test μ cg bg hΦ
  have ic : Integrable (fun z => clip a (Φ z (0, 0))) μ := by
    refine (integrable_const (1 : ℝ)).mono'
      ((clip_continuous a).measurable.comp hm).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs, abs_le]
    exact ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have hdiff : |∫ z, (clip a (Φ z (0, 0)) - g (Real.pi / 2 * Φ z (0, 0))) ∂μ| ≤ η / 2 := by
    have hb : ∀ᵐ z ∂μ, ‖clip a (Φ z (0, 0)) - g (Real.pi / 2 * Φ z (0, 0))‖ ≤ η / 2 := by
      filter_upwards [hR] with z hz
      have hy := reaches_box ((hz _).mpr rfl) 0 0
      simp only [if_true] at hy
      have hy' := abs_le.mp hy
      exact hga _ ⟨by linarith [hy'.1], by linarith [hy'.2]⟩
    have h := norm_integral_le_of_norm_le_const hb
    rw [Real.norm_eq_abs] at h
    exact h.trans (by nlinarith [measureReal_nonneg (μ := μ) (s := univ)])
  rw [integral_sub ic ig] at hdiff
  have h3 := abs_le.mp hdiff
  have h4 := abs_le.mp hint
  rw [abs_le]
  constructor <;> linarith [h3.1, h3.2, h4.1, h4.2]

end OMA.R_mo_463063_R1_H3_R1_H1_R1_H1_R1
