import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1
import Mathlib

/-!
Split the same-cusp Taylor estimate into regular, threshold, and exceptional contributions.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace H1.ShortC2
end H1.ShortC2
namespace H1Head.BFI
end H1Head.BFI
namespace H1Head.Spectrum
end H1Head.Spectrum
namespace H1Spectrum
end H1Spectrum
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCompletion -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
variable {q : ℕ} [NeZero q]
private def reciprocalPhase (q : ℕ) [NeZero q] (d : ℤ) (u : ZMod q) : ℂ :=
  if IsUnit u then ZMod.stdAddChar ((d : ZMod q) * u⁻¹) else 0
private def completeKloosterman (q : ℕ) [NeZero q] (m : ZMod q) (d : ℤ) : ℂ :=
  ∑ u : ZMod q, ZMod.stdAddChar (m * u) * reciprocalPhase q d u
private theorem completeKloosterman_eq (m : ZMod q) (d : ℤ) :
    completeKloosterman q m d =
      ∑ u : ZMod q, if IsUnit u then
        ZMod.stdAddChar (m * u + (d : ZMod q) * u⁻¹) else 0 := by
  classical
  simp only [completeKloosterman, reciprocalPhase, AddChar.map_add_eq_mul]
  apply sum_congr rfl
  intro u _
  split_ifs <;> simp
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryKloostermanDescent -/
section
noncomputable section
open Finset
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
private theorem completeKloosterman_eq_sum_units (q : ℕ) [NeZero q] (a : ZMod q) (d : ℤ) :
    completeKloosterman q a d =
      ∑ u : (ZMod q)ˣ, ZMod.stdAddChar (a * (u : ZMod q) +
        (d : ZMod q) * (↑u⁻¹ : ZMod q)) := by
  classical
  rw [completeKloosterman_eq]
  symm
  apply Fintype.sum_of_injective Units.val Units.val_injective
  · intro u hu
    have hn : ¬ IsUnit u := by
      rintro ⟨v, rfl⟩
      exact hu ⟨v, rfl⟩
    simp [hn]
  · intro u
    simp [u.isUnit, ZMod.inv_coe_unit]
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
end
/- H1ABackGramJacobian -/
section
noncomputable section
namespace H1Head.BFI
private theorem gramMobius_coordinates {a b c d x y : ℝ}
    (hc : 0 < c) (hy : 0 < y) (hdet : a * d - b * c = 1) :
    let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
    let w : ℂ := ((a : ℂ) * z + (b : ℂ)) / ((c : ℂ) * z + (d : ℂ))
    let ξ := c * x + d
    let D := ξ ^ 2 + (c * y) ^ 2
    x = (ξ - d) / c ∧ w.re = a / c - ξ / (c * D) ∧ w.im = y / D := by
  dsimp only
  let ξ := c * x + d
  let D := ξ ^ 2 + (c * y) ^ 2
  have hD : 0 < D := by
    dsimp [D]
    positivity
  let z : ℂ := (x : ℂ) + (y : ℂ) * Complex.I
  have hzr : z.re = x := by simp [z, Complex.mul_re]
  have hzi : z.im = y := by simp [z, Complex.mul_im]
  let v : ℂ := (a : ℂ) * z + (b : ℂ)
  let t : ℂ := (c : ℂ) * z + (d : ℂ)
  have hvr : v.re = a * x + b := by simp [v, Complex.mul_re, hzr]
  have hvi : v.im = a * y := by simp [v, Complex.mul_im, hzi]
  have htr : t.re = ξ := by simp [t, ξ, Complex.mul_re, hzr]
  have hti : t.im = c * y := by simp [t, Complex.mul_im, hzi]
  have hn : Complex.normSq t = D := by
    rw [Complex.normSq_apply, htr, hti]
    simp only [D, pow_two]
  change x = (ξ - d) / c ∧ (v / t).re = a / c - ξ / (c * D) ∧
    (v / t).im = y / D
  refine ⟨?_, ?_, ?_⟩
  · apply (eq_div_iff hc.ne').2
    dsimp [ξ]
    ring
  · rw [Complex.div_re, hvr, hvi, htr, hti, hn, ← add_div]
    have h : ((a * x + b) * ξ + (a * y) * (c * y)) * c = a * D - ξ := by
      dsimp [ξ, D]
      linear_combination -(c * x + d) * hdet
    calc
      _ = (((a * x + b) * ξ + a * y * (c * y)) * c) / (c * D) := by
        field_simp [hc.ne', hD.ne']
        <;> ring
      _ = _ := by
        rw [h]
        field_simp [hc.ne', hD.ne']
        <;> ring
  · rw [Complex.div_im, hvi, htr, hvr, hti, hn, ← sub_div]
    congr 1
    dsimp [ξ]
    linear_combination y * hdet
private def gramSecondHeight (A B ξ : ℝ) : ℝ :=
  A / (ξ ^ 2 + B ^ 2)
end H1Head.BFI
end
end
/- H1ABackGramCosine -/
section
noncomputable section
open MeasureTheory
namespace H1Head.BFI
private def gramUnfoldedPhase (n m c ε₁ ε₂ u ξ : ℝ) : ℝ :=
  ξ / c * (ε₁ * n + ε₂ * m / (ξ ^ 2 + (c * u / n) ^ 2))
private def gramFourierCharacter (θ : ℝ) : ℂ :=
  Complex.exp ((2 * Real.pi * θ : ℝ) * Complex.I)
private def gramUnfoldedIntegrand (n m c ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (u ξ : ℝ) : ℂ :=
  (n / (u ^ 2 * Real.sqrt (n * m)) : ℝ) •
    (W u (gramSecondHeight (m * u / n) (c * u / n) ξ) *
      gramFourierCharacter (gramUnfoldedPhase n m c ε₁ ε₂ u ξ))
private theorem gramUnfoldedIntegrand_integrable {n m c u δ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (hδ : 0 < δ)
    (ε₁ ε₂ : ℝ) (W : ℝ → ℝ → ℂ) (hW : Continuous (W u))
    (hWlow : ∀ v < δ, W u v = 0) :
    Integrable (gramUnfoldedIntegrand n m c ε₁ ε₂ W u) := by
  let A := m * u / n
  let B := c * u / n
  let D (ξ : ℝ) := ξ ^ 2 + B ^ 2
  let f := gramUnfoldedIntegrand n m c ε₁ ε₂ W u
  let R := Real.sqrt (A / δ)
  have hB : 0 < B := by dsimp [B]; positivity
  have hD0 (ξ : ℝ) : 0 < D ξ := by dsimp [D]; positivity
  have hD : Continuous D := (continuous_id.pow 2).add continuous_const
  have hquot (k : ℝ) : Continuous (fun ξ => k / D ξ) :=
    continuous_const.div hD (fun ξ => (hD0 ξ).ne')
  have hphase : Continuous (gramUnfoldedPhase n m c ε₁ ε₂ u) :=
    (continuous_id.div_const c).mul (continuous_const.add (hquot (ε₂ * m)))
  have hchar : Continuous gramFourierCharacter := by
    unfold gramFourierCharacter
    exact Complex.continuous_exp.comp
      ((Complex.continuous_ofReal.comp (continuous_const.mul continuous_id)).mul continuous_const)
  have hcont : Continuous f :=
    ((hW.comp (hquot A)).mul (hchar.comp hphase)).const_smul (n / (u ^ 2 * Real.sqrt (n * m)))
  refine hcont.integrable_of_hasCompactSupport ?_
  have hsub : Function.support f ⊆ Set.Icc (-R) R := by
    intro ξ hξ
    change f ξ ≠ 0 at hξ
    have hv : δ ≤ A / D ξ := by
      by_contra! hh
      have hheight : gramSecondHeight (m * u / n) (c * u / n) ξ = A / D ξ := rfl
      exact hξ (by simp [f, gramUnfoldedIntegrand, hheight, hWlow _ hh])
    have hsq : ξ ^ 2 ≤ A / δ := by
      apply (le_div_iff₀ hδ).2
      calc
        _ ≤ D ξ * δ := mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg B)) hδ.le
        _ = δ * D ξ := mul_comm _ _
        _ ≤ A := (le_div_iff₀ (hD0 ξ)).1 hv
    have h := Real.sqrt_le_sqrt hsq
    rw [Real.sqrt_sq_eq_abs] at h
    exact abs_le.mp h
  change IsCompact (closure (Function.support f))
  exact isCompact_Icc.of_isClosed_subset isClosed_closure (closure_minimal hsub isClosed_Icc)
end H1Head.BFI
end
end
/- H1CShortC2PoincareRows -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Set MeasureTheory
open scoped MatrixGroups
namespace H1.ShortC2
private def positiveCuspRow (p : Fin 2 → ℤ) : Prop :=
  0 < p 0 ∨ p 0 = 0 ∧ p 1 = 1
private theorem same_bottom_row_iff {A B : SL(2, ℤ)} :
    A 1 = B 1 ↔ ∃ k : ℤ, A = T ^ k * B := by
  constructor
  · intro h
    let g : SL(2, ℤ) := A * B⁻¹
    have hrow : g 1 = ((1 : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) 1 := by
      calc
        g 1 = (B * B⁻¹ : SL(2, ℤ)) 1 := by
          funext j
          simp only [g, coe_mul, Matrix.mul_apply, h]
        _ = _ := by rw [mul_inv_cancel]
    have hc : g 1 0 = 0 := by have hh := congrFun hrow 0; simpa using hh
    have hd : g 1 1 = 1 := by have hh := congrFun hrow 1; simpa using hh
    have ha : g 0 0 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc, hd] at hh
      simpa only [mul_one, mul_zero, sub_zero] using hh
    have hg : g = T ^ (g 0 1) := by
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [ha, hc, hd, coe_T_zpow,
          show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
    refine ⟨g 0 1, ?_⟩
    rw [← hg]
    simp [g, mul_assoc]
  · rintro ⟨k, rfl⟩
    funext j
    fin_cases j <;>
      simp [coe_mul, coe_T_zpow, Matrix.mul_fin_two,
        show (1 : Fin (0 + 2)) = (1 : Fin 2) from rfl]
private theorem gamma0_bottom_row_realized {q : ℕ} {p : Fin 2 → ℤ}
    (hp : IsCoprime (p 0) (p 1)) (hq : (q : ℤ) ∣ p 0) :
    ∃ g : SL(2, ℤ), g ∈ CongruenceSubgroup.Gamma0 q ∧ g 1 = p := by
  obtain ⟨g, -, hg⟩ := ModularGroup.bottom_row_surj hp
  refine ⟨g, ?_, hg⟩
  rw [CongruenceSubgroup.Gamma0_mem, ZMod.intCast_zmod_eq_zero_iff_dvd]
  simpa only [hg] using hq
private theorem gamma0_has_positive_row {q : ℕ} (g : SL(2, ℤ))
    (hg : g ∈ CongruenceSubgroup.Gamma0 q) :
    ∃ g' : SL(2, ℤ), g' ∈ CongruenceSubgroup.Gamma0 q ∧
      positiveCuspRow (g' 1) ∧ ∀ z : ℍ, g' • z = g • z := by
  have hgneg : -g ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem] at hg ⊢
    simpa using congrArg Neg.neg hg
  rcases lt_trichotomy 0 (g 1 0) with hc | hc | hc
  · exact ⟨g, hg, Or.inl hc, fun _ => rfl⟩
  · have hd : g 0 0 * g 1 1 = 1 := by
      have hh := g.det_coe
      rw [Matrix.det_fin_two, hc.symm] at hh
      simpa only [mul_zero, sub_zero] using hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨_, hd⟩ | ⟨_, hd⟩
    · exact ⟨g, hg, Or.inr ⟨hc.symm, hd⟩, fun _ => rfl⟩
    · exact ⟨-g, hgneg, Or.inr (by simp [hc.symm, hd]), ModularGroup.SL_neg_smul g⟩
  · exact ⟨-g, hgneg, Or.inl (by simpa using neg_pos.mpr hc), ModularGroup.SL_neg_smul g⟩
private def translationStrip : Set ℍ := {z | 0 ≤ z.re ∧ z.re < 1}
private theorem measurable_translationStrip : MeasurableSet translationStrip := by
  exact (measurableSet_le measurable_const continuous_re.measurable).inter
    (measurableSet_lt continuous_re.measurable measurable_const)
private theorem existsUnique_zpow_translate_mem_strip (z : ℍ) :
    ∃! k : ℤ, T ^ k • z ∈ translationStrip := by
  let k : ℤ := -⌊z.re⌋
  have hk : T ^ k • z ∈ translationStrip := by
    change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1
    rw [ModularGroup.re_T_zpow_smul]
    have h₁ := Int.floor_le z.re
    have h₂ := Int.lt_floor_add_one z.re
    dsimp [k]
    push_cast
    constructor <;> linarith
  refine ⟨k, hk, fun n hn => ?_⟩
  change 0 ≤ (T ^ k • z).re ∧ (T ^ k • z).re < 1 at hk
  change 0 ≤ (T ^ n • z).re ∧ (T ^ n • z).re < 1 at hn
  rw [ModularGroup.re_T_zpow_smul] at hk hn
  have h₁ : ((n:ℝ)-(k:ℝ)) < 1 := by linarith [hk.1, hn.2]
  have h₂ : ((k:ℝ)-(n:ℝ)) < 1 := by linarith [hn.1, hk.2]
  have h₁' : n-k < (1:ℤ) := by exact_mod_cast h₁
  have h₂' : k-n < (1:ℤ) := by exact_mod_cast h₂
  omega
private theorem bottom_row_height_bounds (g : SL(2, ℤ)) (z : ℍ) {lo hi : ℝ} (hlo : 0 < lo)
    (hzlo : lo ≤ z.im) (hzhi : z.im ≤ hi) (hglo : lo ≤ (g • z).im) :
    |(g 1 0 : ℝ)| ≤ Real.sqrt (hi/lo)/lo ∧
      |(g 1 0 : ℝ)*z.re+(g 1 1 : ℝ)| ≤ Real.sqrt (hi/lo) := by
  have hD : Complex.normSq (denom g z) ≤ hi/lo := by
    apply (le_div_iff₀ hlo).2
    calc
      _ ≤ Complex.normSq (denom g z) * (g • z).im :=
        mul_le_mul_of_nonneg_left hglo (Complex.normSq_nonneg _)
      _ = z.im := by
        rw [ModularGroup.im_smul_eq_div_normSq, mul_comm,
          div_mul_cancel₀ _ (normSq_denom_pos g z.im_ne_zero).ne']
      _ ≤ _ := hzhi
  have he : Complex.normSq (denom g z) =
      ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))^2 + ((g 1 0 : ℝ)*z.im)^2 := by
    rw [ModularGroup.denom_apply, Complex.normSq_apply]
    simp [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im]
    <;> ring
  rw [he] at hD
  have hc : |(g 1 0 : ℝ)*z.im| ≤ Real.sqrt (hi/lo) := by
    rw [← Real.sqrt_sq_eq_abs]
    exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.re+(g 1 1 : ℝ))])
  rw [abs_mul, abs_of_pos z.im_pos] at hc
  refine ⟨(le_div_iff₀ hlo).2
    ((mul_le_mul_of_nonneg_left hzlo (abs_nonneg _)).trans hc), ?_⟩
  rw [← Real.sqrt_sq_eq_abs]
  exact Real.sqrt_le_sqrt (by linarith [sq_nonneg ((g 1 0 : ℝ)*z.im)])
end H1.ShortC2
end
/- H1CShortC2PoincareGroup -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MeasureTheory MeasureTheory.Measure Set
open scoped MatrixGroups Pointwise
namespace H1.ShortC2
private noncomputable def modularAct : SL(2, ℤ) →* Equiv.Perm ℍ :=
  MulAction.toPermHom (SL(2, ℤ)) ℍ
private noncomputable abbrev EffectiveModularGroup := modularAct.range
private noncomputable def effectiveModularHom : SL(2, ℤ) →* EffectiveModularGroup :=
  modularAct.rangeRestrict
private theorem effectiveModularHom_surjective : Surjective effectiveModularHom :=
  modularAct.rangeRestrict_surjective
private instance : Countable EffectiveModularGroup := by
  have : Countable (SL(2, ℤ)) := by
    apply Function.Injective.countable (f := fun A : SL(2, ℤ) => fun i j : Fin 2 => A i j)
    exact fun _ _ e => Subtype.ext e
  exact effectiveModularHom_surjective.countable
private theorem effectiveModular_smul (A : SL(2, ℤ)) (z : ℍ) :
    effectiveModularHom A • z = A • z := rfl
private instance : MeasurableConstSMul EffectiveModularGroup ℍ where
  measurable_const_smul g := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change Measurable fun z : ℍ => (A : GL (Fin 2) ℝ) • z
    exact measurable_const_smul _
private instance : SMulInvariantMeasure EffectiveModularGroup ℍ (volume : Measure ℍ) where
  measure_preimage_smul g s hs := by
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    rw [← hA]
    change volume ((fun z : ℍ => (A : GL (Fin 2) ℝ) • z) ⁻¹' s) = volume s
    exact (measurePreserving_smul (A : GL (Fin 2) ℝ) volume).measure_preimage
      hs.nullMeasurableSet
private theorem complex_volume_re_eq_zero (r : ℝ) :
    (volume : Measure ℂ) {z | z.re = r} = 0 := by
  have he : {z : ℂ | z.re = r} =
      Complex.measurableEquivRealProd ⁻¹' ({r} ×ˢ (univ : Set ℝ)) := by
    ext z
    simp [Complex.measurableEquivRealProd_apply]
  rw [he, Complex.volume_preserving_equiv_real_prod.measure_preimage
    ((measurableSet_singleton r).prod MeasurableSet.univ).nullMeasurableSet]
  change ((volume : Measure ℝ).prod volume) ({r} ×ˢ (univ : Set ℝ)) = 0
  simp
private theorem upperHalfPlane_volume_image_null {s : Set ℍ} {t : Set ℂ}
    (hst : UpperHalfPlane.coe '' s ⊆ t) (ht : (volume : Measure ℂ) t = 0) :
    (volume : Measure ℍ) s = 0 := by
  have hn := measure_mono_null hst ht
  rw [UpperHalfPlane.volume_eq_lintegral, Measure.restrict_eq_zero.2 hn,
    lintegral_zero_measure]
private theorem modular_domain_boundary_null : (volume : Measure ℍ) (fd \ fdo) = 0 := by
  let boundary : Set ℂ :=
    (Metric.sphere 0 1 ∪ {z | z.re = 1 / 2}) ∪ {z | z.re = -(1 / 2)}
  have hb : (volume : Measure ℂ) boundary = 0 := by
    have hb₁ : (volume : Measure ℂ) (Metric.sphere 0 1) = 0 :=
      addHaar_sphere (volume : Measure ℂ) _ _
    exact measure_union_null (measure_union_null hb₁ (complex_volume_re_eq_zero _))
      (complex_volume_re_eq_zero _)
  apply upperHalfPlane_volume_image_null _ hb
  rintro _ ⟨z, hz, rfl⟩
  have hD : 1 ≤ Complex.normSq (z : ℂ) ∧ |z.re| ≤ (1:ℝ)/2 := hz.1
  have ho : ¬ (1 < Complex.normSq (z : ℂ) ∧ |z.re| < (1:ℝ)/2) := hz.2
  by_cases hn : 1 < Complex.normSq (z : ℂ)
  · have h : |z.re| = (1:ℝ)/2 :=
      le_antisymm hD.2 (not_lt.mp fun h => ho ⟨hn,h⟩)
    by_cases hzpos : 0 ≤ z.re
    · exact Or.inl (Or.inr (by simpa [abs_of_nonneg hzpos] using h))
    · exact Or.inr (by
        rw [abs_of_neg (lt_of_not_ge hzpos)] at h
        change z.re = -(1/2)
        linarith)
  · refine Or.inl (Or.inl ?_)
    have he : Complex.normSq (z : ℂ) = 1 := le_antisymm (not_lt.mp hn) hD.1
    rw [Metric.mem_sphere, dist_zero_right]
    rw [Complex.normSq_eq_norm_sq] at he
    nlinarith [norm_nonneg (z : ℂ)]
private theorem effectiveModularFundamentalDomain :
    IsFundamentalDomain EffectiveModularGroup fdo (volume : Measure ℍ) := by
  refine IsFundamentalDomain.mk'' ModularGroup.isOpen_fdo.measurableSet.nullMeasurableSet
    ?_ ?_ (fun g => (measurePreserving_smul g volume).quasiMeasurePreserving)
  · have hnull : (volume : Measure ℍ) (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) = 0 := by
      apply measure_iUnion_null_iff.mpr
      intro g
      rw [measure_smul, modular_domain_boundary_null]
    have hae : ∀ᵐ z ∂(volume : Measure ℍ), z ∉ (⋃ g : EffectiveModularGroup, g • (fd \ fdo)) :=
      ae_iff.mpr (by simpa only [not_not, Set.ofPred_mem_eq] using hnull)
    exact hae.mono fun z hz => by
      obtain ⟨A, hA⟩ := exists_smul_mem_fd z
      let g := effectiveModularHom A
      refine ⟨g, ?_⟩
      by_contra hn
      have hB : g • z ∈ fd \ fdo := ⟨hA, hn⟩
      exact hz (Set.mem_iUnion.2 ⟨g⁻¹, g • z, hB, inv_smul_smul _ _⟩)
  · intro g hg
    apply Disjoint.aedisjoint
    rw [Set.disjoint_left]
    rintro _ ⟨z,hz,rfl⟩ hg_z
    obtain ⟨A, hA⟩ := effectiveModularHom_surjective g
    have hAz : A • z ∈ fdo := by
      change g • z ∈ fdo at hg_z
      rw [← hA, effectiveModular_smul] at hg_z
      exact hg_z
    have he := eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hAz
    apply hg
    apply Subtype.ext
    apply Equiv.ext
    intro w
    change g • w = w
    rw [← hA, effectiveModular_smul]
    rcases he with h | h <;> simp [h]
private noncomputable def effectiveGamma0 (q : ℕ) : Subgroup EffectiveModularGroup :=
  (CongruenceSubgroup.Gamma0 q).map effectiveModularHom
private noncomputable def integerTranslation : Multiplicative ℤ →* SL(2, ℤ) where
  toFun k := T ^ k.toAdd
  map_one' := by simp
  map_mul' k j := by
    change T ^ (k.toAdd+j.toAdd) = T ^ k.toAdd * T ^ j.toAdd
    exact zpow_add _ _ _
private theorem integerTranslation_mem_gamma0 (q : ℕ) (k : Multiplicative ℤ) :
    integerTranslation k ∈ CongruenceSubgroup.Gamma0 q := by
  rw [CongruenceSubgroup.Gamma0_mem]
  simp [integerTranslation, coe_T_zpow]
private noncomputable def effectiveTranslation (q : ℕ) :
    Multiplicative ℤ →* effectiveGamma0 q :=
  (effectiveModularHom.comp integerTranslation).codRestrict (effectiveGamma0 q)
    (fun k => ⟨integerTranslation k, integerTranslation_mem_gamma0 q k, rfl⟩)
private noncomputable def translationSubgroup (q : ℕ) : Subgroup (effectiveGamma0 q) :=
  (effectiveTranslation q).range
private theorem translationStrip_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (translationSubgroup q) translationStrip (volume : Measure ℍ) := by
  apply IsFundamentalDomain.mk' measurable_translationStrip.nullMeasurableSet
  intro z
  obtain ⟨k, hk, huniq⟩ := existsUnique_zpow_translate_mem_strip z
  let g := (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
  refine ⟨g, ?_, ?_⟩
  · change T ^ k • z ∈ translationStrip
    exact hk
  · intro h hh
    obtain ⟨j, rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
    change T ^ j.toAdd • z ∈ translationStrip at hh
    have hj : j.toAdd = k := huniq _ hh
    change (effectiveTranslation q).rangeRestrict j =
      (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd k)
    exact congrArg (fun n : ℤ => (effectiveTranslation q).rangeRestrict
      (Multiplicative.ofAdd n)) hj
end H1.ShortC2
end
/- H1CShortC2PoincareCosets -/
section
open Function
namespace H1.ShortC2
variable {G : Type*} [Group G]
private noncomputable def poincareCosetRep (H : Subgroup G) (i : G ⧸ H) : G := i.out⁻¹
private theorem poincareCosetRep_index (H : Subgroup G) (h : H) (i : G ⧸ H) :
    QuotientGroup.mk (((h : G)*poincareCosetRep H i)⁻¹) = i := by
  rw [poincareCosetRep, mul_inv_rev, inv_inv,
    QuotientGroup.mk_mul_of_mem _ (H.inv_mem h.property), QuotientGroup.out_eq']
private theorem poincareCosetRep_bijective (H : Subgroup G) :
    Bijective (fun p : H × (G ⧸ H) => (p.1 : G)*poincareCosetRep H p.2) := by
  constructor
  · rintro ⟨h,i⟩ ⟨k,j⟩ he
    have hidx : i = j := (poincareCosetRep_index H h i).symm.trans
      ((congrArg (fun g : G => (QuotientGroup.mk g⁻¹ : G ⧸ H)) he).trans
        (poincareCosetRep_index H k j))
    subst j
    exact Prod.ext (Subtype.ext (mul_right_cancel he)) rfl
  · intro g
    obtain ⟨h, hh⟩ := QuotientGroup.mk_out_eq_mul H g⁻¹
    refine ⟨⟨h, QuotientGroup.mk g⁻¹⟩, ?_⟩
    simp [poincareCosetRep, hh, mul_inv_rev, ← mul_assoc]
end H1.ShortC2
end
/- H1CShortC2PoincareUnfold -/
section
open Function Set MeasureTheory
open scoped Pointwise ENNReal
namespace H1.ShortC2
section
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private def translatedDomain (r : ι → G) (D : Set X) : Set X := ⋃ i, r i • D
private theorem translatedDomain_isFundamentalDomain (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2) :
    IsFundamentalDomain H (translatedDomain r D) μ where
  nullMeasurableSet := .iUnion (fun i => hD.nullMeasurableSet_smul (r i))
  ae_covers := hD.ae_covers.mono fun x ⟨g, hg⟩ => by
    obtain ⟨⟨h,i⟩, he⟩ := hr.surjective g⁻¹
    refine ⟨h⁻¹, Set.mem_iUnion.2 ⟨i, ?_⟩⟩
    have hh : (h⁻¹ : H) • x = r i • (g • x) := calc
      _ = (h⁻¹ : H) • (g⁻¹ • (g • x)) := by rw [inv_smul_smul]
      _ = _ := by
        change ((h : G)⁻¹) • (g⁻¹ • (g • x)) = _
        rw [← he]
        simp [mul_smul]
    rw [hh]
    exact ⟨g • x, hg, rfl⟩
  aedisjoint := by
    intro h k hne
    change AEDisjoint μ ((h : G) • ⋃ i, r i • D) ((k : G) • ⋃ i, r i • D)
    simp only [smul_set_iUnion, smul_smul, AEDisjoint.iUnion_left_iff,
      AEDisjoint.iUnion_right_iff]
    intro i j
    apply hD.aedisjoint
    intro hEq
    have hpair : (h, j) = (k, i) := hr.injective hEq
    exact hne (congrArg Prod.fst hpair)
end
section
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private theorem translatedDomain_pairwise (H : Subgroup G) (r : ι → G)
    {D : Set X} (hD : IsFundamentalDomain G D μ)
    (hr : Injective fun p : H × ι => (p.1 : G)*r p.2) :
    Pairwise (AEDisjoint μ on fun i => r i • D) := by
  intro i j hij
  apply hD.aedisjoint
  intro hEq
  have hp : ((1 : H),i) = ((1 : H),j) := hr (by simpa using hEq)
  exact hij (congrArg Prod.snd hp)
end
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private theorem poincare_lintegral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (F : X → ℝ≥0∞) (hF : ∀ (h : H) x, F (h • x) = F x) :
    (∫⁻ x in S, F x ∂μ) = ∑' i, ∫⁻ x in D, F (r i • x) ∂μ := by
  calc
    _ = ∫⁻ x in translatedDomain r D, F x ∂μ :=
      hS.setLIntegral_eq (translatedDomain_isFundamentalDomain H r hD hr) F hF
    _ = ∑' i, ∫⁻ x in r i • D, F x ∂μ :=
      lintegral_iUnion₀ (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) F
    _ = _ := tsum_congr fun i =>
      ((measurePreserving_smul (r i) μ).setLIntegral_comp_emb
        (measurableEmbedding_const_smul _) _ _).symm
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
private theorem poincare_integral_unfold (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    {F : X → E} (hF : ∀ (h : H) x, F (h • x) = F x)
    (hInt : IntegrableOn F S μ) :
    (∫ x in S, F x ∂μ) = ∑' i, ∫ x in D, F (r i • x) ∂μ := by
  have hd := translatedDomain_isFundamentalDomain H r hD hr
  have hInt' : IntegrableOn F (translatedDomain r D) μ :=
    (hS.integrableOn_iff hd hF).1 hInt
  calc
    _ = ∫ x in translatedDomain r D, F x ∂μ := hS.setIntegral_eq hd hF
    _ = ∑' i, ∫ x in r i • D, F x ∂μ :=
      integral_iUnion_ae (fun i => hD.nullMeasurableSet_smul (r i))
        (translatedDomain_pairwise H r hD hr.injective) hInt'
    _ = _ := tsum_congr fun i =>
      (measurePreserving_smul (r i) μ).setIntegral_image_emb
        (measurableEmbedding_const_smul _) _ _
end H1.ShortC2
end
/- H1CShortC2PoincareNorm -/
section
open Function MeasureTheory Set
open scoped ENNReal
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private noncomputable def poincareSeries (r : ι → G) (ψ : X → ℂ) (z : X) : ℂ :=
  ∑' i, ψ (r i • z)
private noncomputable def poincareDensity (z : ℂ) : ℝ≥0∞ := ENNReal.ofReal (‖z‖^2)
private theorem measurable_poincareDensity : Measurable poincareDensity := by
  unfold poincareDensity
  fun_prop
private theorem norm_sum_sq_le {s : Finset ι} (f : ι → ℂ) :
    ‖∑ i ∈ s, f i‖^2 ≤ (s.card : ℝ) * ∑ i ∈ s, ‖f i‖^2 := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq s (fun i => ‖f i‖) (fun _ => (1:ℝ))
  calc
    _ ≤ (∑ i ∈ s, ‖f i‖)^2 :=
      pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2
    _ ≤ _ := by simpa [mul_comm] using hh
private theorem poincareDensity_le_of_finite_overlap (r : ι → G) (ψ : X → ℂ)
    (z : X) {M : ℕ} (s : Finset ι) (hs : s.card ≤ M)
    (hz : ∀ i ∉ s, ψ (r i • z) = 0) :
    poincareDensity (poincareSeries r ψ z) ≤
      (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) := by
  have hf : ∀ i ∉ s, poincareDensity (ψ (r i • z)) = 0 := by
    intro i hi
    simp [hz i hi, poincareDensity]
  rw [poincareSeries, tsum_eq_sum hz, tsum_eq_sum hf]
  unfold poincareDensity
  rw [← ENNReal.ofReal_sum_of_nonneg (fun i _ => sq_nonneg _),
    ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  apply ENNReal.ofReal_le_ofReal
  exact (norm_sum_sq_le (s := s) (fun i => ψ (r i • z))).trans
    (mul_le_mul_of_nonneg_right (by exact_mod_cast hs) (by positivity))
private theorem poincare_norm_bound (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ : X → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z)
    (M : ℕ)
    (hOverlap : ∀ z, ∃ s : Finset ι, s.card ≤ M ∧ ∀ i ∉ s, ψ (r i • z) = 0) :
    (∫⁻ z in D, poincareDensity (poincareSeries r ψ z) ∂μ) ≤
      (M : ℝ≥0∞) * ∫⁻ x in S, poincareDensity (ψ x) ∂μ := by
  have hm (i : ι) : AEMeasurable (fun z => poincareDensity (ψ (r i • z))) (μ.restrict D) :=
    (measurable_poincareDensity.comp (hψ.comp (measurable_const_smul _))).aemeasurable
  calc
    _ ≤ ∫⁻ z in D, (M : ℝ≥0∞) * ∑' i, poincareDensity (ψ (r i • z)) ∂μ := by
      apply lintegral_mono
      intro z
      obtain ⟨s, hs, hz⟩ := hOverlap z
      exact poincareDensity_le_of_finite_overlap r ψ z s hs hz
    _ = (M : ℝ≥0∞) * ∑' i, ∫⁻ z in D, poincareDensity (ψ (r i • z)) ∂μ := by
      rw [lintegral_const_mul' _ _ (by simp), lintegral_tsum hm]
    _ = _ := by
      rw [poincare_lintegral_unfold H r hD hS hr (fun z => poincareDensity (ψ z))
        (fun h z => by rw [hInv h z])]
end H1.ShortC2
end
/- H1CShortC2PoincareInner -/
section
open Function MeasureTheory Set
open scoped ENNReal ComplexConjugate
namespace H1.ShortC2
variable {G X ι : Type*} [Group G] [MulAction G X] [MeasurableSpace X]
  [MeasurableConstSMul G X] [Countable G] [Countable ι]
  {μ : Measure X} [SMulInvariantMeasure G X μ]
private theorem poincare_one_sided_inner (H : Subgroup G) (r : ι → G)
    {D S : Set X} (hD : IsFundamentalDomain G D μ)
    (hS : IsFundamentalDomain H S μ)
    (hr : Bijective fun p : H × ι => (p.1 : G)*r p.2)
    (ψ Φ : X → ℂ) (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hInvψ : ∀ (h : H) z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ (g : G) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) S μ) :
    (∫ z in D, poincareSeries r ψ z * conj (Φ z) ∂μ) =
      ∫ x in S, ψ x * conj (Φ x) ∂μ := by
  let F (z : X) := ψ z * conj (Φ z)
  let f (i : ι) (z : X) := ψ (r i • z) * conj (Φ z)
  have hF (h : H) (z : X) : F (h • z) = F z := by
    change ψ (h • z) * conj (Φ ((h : G) • z)) = _
    rw [hInvψ, hInvΦ]
  have hf (i : ι) (z : X) : f i z = F (r i • z) := by
    simp only [f, F, hInvΦ]
  have hm (i : ι) : AEStronglyMeasurable (f i) (μ.restrict D) := by
    dsimp [f]
    exact ((hψ.comp (measurable_const_smul _)).mul
      (Complex.continuous_conj.measurable.comp hΦ)).aestronglyMeasurable
  have hsum : (∑' i, ∫⁻ z in D, ‖f i z‖ₑ ∂μ) ≠ ∞ := by
    simp_rw [hf]
    rw [← poincare_lintegral_unfold H r hD hS hr (fun z => ‖F z‖ₑ)
      (fun h z => by rw [hF h z])]
    exact ne_of_lt hInt.hasFiniteIntegral
  calc
    _ = ∫ z in D, ∑' i, f i z ∂μ := by
      refine integral_congr_ae (Filter.Eventually.of_forall fun z => ?_)
      simp only [poincareSeries, f, tsum_mul_right]
    _ = ∑' i, ∫ z in D, f i z ∂μ := integral_tsum hm hsum
    _ = _ := by
      simp_rw [hf]
      exact (poincare_integral_unfold H r hD hS hr hF hInt).symm
end H1.ShortC2
end
/- H1CShortC2PoincareGlobal -/
section
open Function MeasureTheory UpperHalfPlane ModularGroup
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
variable {G X : Type*} [Group G] [Countable G] [MulAction G X]
private instance (H : Subgroup G) : Countable (G ⧸ H) :=
  QuotientGroup.mk_surjective.countable
private theorem poincareSeries_coset_invariant (H : Subgroup G) (ψ : X → ℂ)
    (hInv : ∀ (h : H) z, ψ (h • z) = ψ z) (g : G) (z : X) :
    poincareSeries (poincareCosetRep H) ψ (g • z) =
      poincareSeries (poincareCosetRep H) ψ z := by
  let e : Equiv.Perm (G ⧸ H) := MulAction.toPerm (g⁻¹ : G)
  have he (i : G ⧸ H) :
      ψ (poincareCosetRep H i • (g • z)) = ψ (poincareCosetRep H (e i) • z) := by
    obtain ⟨⟨h,j⟩, hfac⟩ :=
      (poincareCosetRep_bijective H).surjective (poincareCosetRep H i * g)
    change (h : G) * poincareCosetRep H j = poincareCosetRep H i * g at hfac
    have hj : j = e i := calc
      j = QuotientGroup.mk (((h : G)*poincareCosetRep H j)⁻¹) :=
        (poincareCosetRep_index H h j).symm
      _ = QuotientGroup.mk (g⁻¹ * i.out) := by
        rw [hfac, mul_inv_rev, poincareCosetRep, inv_inv]
      _ = e i := MulAction.Quotient.mk_smul_out H g⁻¹ i
    calc
      _ = ψ ((poincareCosetRep H i * g) • z) := by rw [mul_smul]
      _ = ψ ((h : G) • (poincareCosetRep H j • z)) := by
        rw [← hfac, mul_smul]
      _ = _ := by
        change ψ (h • (poincareCosetRep H j • z)) = _
        rw [hInv, hj]
  unfold poincareSeries
  exact (tsum_congr he).trans (e.tsum_eq (fun i : G ⧸ H => ψ (poincareCosetRep H i • z)))
private noncomputable def gamma0PoincareDomain (q : ℕ) : Set ℍ :=
  translatedDomain (poincareCosetRep (effectiveGamma0 q)) fdo
private theorem gamma0PoincareDomain_isFundamentalDomain (q : ℕ) :
    IsFundamentalDomain (effectiveGamma0 q) (gamma0PoincareDomain q) volume :=
  translatedDomain_isFundamentalDomain (effectiveGamma0 q) _
    effectiveModularFundamentalDomain (poincareCosetRep_bijective _)
private noncomputable def gamma0PoincareSeries (q : ℕ) (ψ : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareSeries (poincareCosetRep (translationSubgroup q)) ψ z
private theorem gamma0PoincareSeries_invariant (q : ℕ) (ψ : ℍ → ℂ)
    (hψ : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (g : effectiveGamma0 q) (z : ℍ) :
    gamma0PoincareSeries q ψ (g • z) = gamma0PoincareSeries q ψ z :=
  poincareSeries_coset_invariant (translationSubgroup q) ψ hψ g z
private theorem gamma0Poincare_one_sided_inner (q : ℕ) (ψ Φ : ℍ → ℂ)
    (hψ : Measurable ψ) (hΦ : Measurable Φ)
    (hψInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hΦInv : ∀ (g : effectiveGamma0 q) z, Φ (g • z) = Φ z)
    (hInt : IntegrableOn (fun z => ψ z * conj (Φ z)) translationStrip volume) :
    (∫ z in gamma0PoincareDomain q, gamma0PoincareSeries q ψ z * conj (Φ z)) =
      ∫ z in translationStrip, ψ z * conj (Φ z) :=
  poincare_one_sided_inner (translationSubgroup q) _
    (gamma0PoincareDomain_isFundamentalDomain q) (translationStrip_isFundamentalDomain q)
    (poincareCosetRep_bijective _) ψ Φ hψ hΦ hψInv hΦInv hInt
end H1.ShortC2
end
/- H1CShortC2PoincareBox -/
section
namespace H1.ShortC2
private def poincareBottomBox (q : ℕ) (B lo x : ℝ) :=
  {p : ℤ × ℤ // 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
    (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*x+(p.2 : ℝ)| ≤ B}
private theorem poincareBottomBox_embedding {q : ℕ} (hq : 0 < q) {B lo : ℝ} (hlo : 0 < lo)
    (x : ℝ) :
    Nonempty (poincareBottomBox q B lo x ↪
      (Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1))) := by
  classical
  let k (p : poincareBottomBox q B lo x) : ℤ := p.val.1 / (q : ℤ)
  have hk (p : poincareBottomBox q B lo x) : k p * (q : ℤ) = p.val.1 :=
    Int.ediv_mul_cancel p.property.2.1
  have hk0 (p : poincareBottomBox q B lo x) : 0 ≤ k p :=
    Int.ediv_nonneg p.property.1 (by positivity)
  have hkR (p : poincareBottomBox q B lo x) :
      ((k p).toNat : ℝ) * q = (p.val.1 : ℝ) := by
    exact_mod_cast (by rw [Int.toNat_of_nonneg (hk0 p)]; exact hk p :
      ((k p).toNat : ℤ) * (q : ℤ) = p.val.1)
  have hkBound (p : poincareBottomBox q B lo x) :
      (k p).toNat ≤ ⌊B/(lo*q)⌋₊ := by
    apply Nat.le_floor
    apply (le_div_iff₀ (by positivity : 0 < lo*(q : ℝ))).2
    calc
      ((k p).toNat : ℝ) * (lo*(q:ℝ)) = (((k p).toNat : ℝ) * q) * lo := by ring
      _ = (p.val.1 : ℝ)*lo := by rw [hkR]
      _ ≤ B := (le_div_iff₀ hlo).1 p.property.2.2.1
  let leftEnd (c : ℤ) : ℝ := -(c : ℝ)*x-B
  let off (p : poincareBottomBox q B lo x) : ℤ := p.val.2-⌈leftEnd p.val.1⌉
  have hoff0 (p : poincareBottomBox q B lo x) : 0 ≤ off p := by
    have h := (abs_le.mp p.property.2.2.2).1
    have hLeft : leftEnd p.val.1 ≤ (p.val.2 : ℝ) := by
      dsimp only [leftEnd]
      linarith
    exact sub_nonneg.mpr (Int.ceil_le.mpr hLeft)
  have hoffBound (p : poincareBottomBox q B lo x) : (off p).toNat ≤ ⌈2*B⌉₊ := by
    have hcast : ((off p).toNat : ℝ) = (off p : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (hoff0 p)
    have hA := (abs_le.mp p.property.2.2.2).2
    have hB := Int.le_ceil (leftEnd p.val.1)
    have hle : (off p : ℝ) ≤ 2*B := by
      dsimp only [off]
      push_cast
      dsimp only [leftEnd] at hB
      linarith
    have hh : ((off p).toNat : ℝ) ≤ (⌈2*B⌉₊ : ℝ) := by
      rw [hcast]
      exact hle.trans (Nat.le_ceil (2*B))
    exact_mod_cast hh
  let code : poincareBottomBox q B lo x →
      Fin (⌊B/(lo*q)⌋₊+1) × Fin (⌈2*B⌉₊+1) :=
    fun p => (⟨(k p).toNat, Nat.lt_succ_of_le (hkBound p)⟩,
      ⟨(off p).toNat, Nat.lt_succ_of_le (hoffBound p)⟩)
  refine ⟨⟨code, ?_⟩⟩
  intro a b hab
  have hkNat : (k a).toNat = (k b).toNat :=
    congrArg (fun c => c.1.val) hab
  have hoffNat : (off a).toNat = (off b).toNat :=
    congrArg (fun c => c.2.val) hab
  have hki : k a = k b := by
    simpa only [Int.toNat_of_nonneg (hk0 a), Int.toNat_of_nonneg (hk0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hkNat
  have hci : a.val.1 = b.val.1 := (hk a).symm.trans
    ((congrArg (fun n : ℤ => n*(q:ℤ)) hki).trans (hk b))
  have hdi : off a = off b := by
    simpa only [Int.toNat_of_nonneg (hoff0 a), Int.toNat_of_nonneg (hoff0 b)] using
      congrArg (fun n : ℕ => (n : ℤ)) hoffNat
  apply Subtype.ext
  refine Prod.ext hci ?_
  dsimp only [off] at hdi
  rw [hci] at hdi
  omega
end H1.ShortC2
end
/- H1CShortC2PoincareLayer -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups ENNReal
namespace H1.ShortC2
private theorem effectiveGamma0_positiveLift {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ positiveCuspRow (A 1) ∧
      effectiveModularHom A = (g : EffectiveModularGroup) := by
  obtain ⟨A, hA, hAg⟩ := g.property
  obtain ⟨B, hB, hrow, hBA⟩ := gamma0_has_positive_row A hA
  refine ⟨B, hB, hrow, ?_⟩
  apply Subtype.ext
  apply Equiv.ext
  intro z
  change (effectiveModularHom B) • z = (g : EffectiveModularGroup) • z
  rw [← hAg, effectiveModular_smul, effectiveModular_smul]
  exact hBA z
private abbrev Gamma0CuspIndex (q : ℕ) := (effectiveGamma0 q) ⧸ (translationSubgroup q)
private noncomputable def gamma0HeightOverlap (q : ℕ) (lo hi : ℝ) : ℕ :=
  (⌊Real.sqrt (hi/lo)/(lo*q)⌋₊+1)*(⌈2*Real.sqrt (hi/lo)⌉₊+1)
private theorem gamma0Poincare_finite_overlap {q : ℕ} (hq : 0 < q)
    {lo hi : ℝ} (hlo : 0 < lo) (ψ : ℍ → ℂ)
    (hψ : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), s.card ≤ gamma0HeightOverlap q lo hi ∧
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ψ (r i • z) ≠ 0}
  by_cases hne : Nonempty Visible
  · let a : Visible := Classical.choice hne
    let z₀ : ℍ := r a.val • z
    have hz₀ : lo ≤ z₀.im ∧ z₀.im ≤ hi := hψ _ a.property
    let g (i : Visible) := r i.val * (r a.val)⁻¹
    have hlift (i : Visible) := effectiveGamma0_positiveLift (g i)
    choose A hA hpos hact using hlift
    have hzA (i : Visible) : A i • z₀ = r i.val • z := by
      rw [← effectiveModular_smul, hact]
      change g i • z₀ = _
      simp [g, z₀, mul_smul]
    let B := Real.sqrt (hi/lo)
    have hrow (i : Visible) : (A i 1 0, A i 1 1) ∈
        {p : ℤ × ℤ | 0 ≤ p.1 ∧ (q : ℤ) ∣ p.1 ∧
          (p.1 : ℝ) ≤ B/lo ∧ |(p.1 : ℝ)*z₀.re+(p.2 : ℝ)| ≤ B} := by
      have h₀ : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
      have hdiv : (q : ℤ) ∣ A i 1 0 :=
        (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.mp (hA i))
      have hgeo := bottom_row_height_bounds (A i) z₀ hlo hz₀.1 hz₀.2
        (by rw [hzA i]; exact (hψ _ i.property).1)
      rw [abs_of_nonneg (by exact_mod_cast h₀ : 0 ≤ (A i 1 0 : ℝ))] at hgeo
      exact ⟨h₀,hdiv,hgeo.1,hgeo.2⟩
    let row (i : Visible) : poincareBottomBox q B lo z₀.re :=
      ⟨(A i 1 0, A i 1 1), hrow i⟩
    have hInj : Function.Injective row := by
      intro i j he
      have hcols : A i 1 = A j 1 := by
        funext k
        fin_cases k
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.1) he
        · exact congrArg (fun p : poincareBottomBox q B lo z₀.re => p.val.2) he
      obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hcols
      let h : translationSubgroup q :=
        (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
      have heq : g i = (h : effectiveGamma0 q) * g j := by
        apply Subtype.ext
        change (g i : EffectiveModularGroup) =
          effectiveModularHom (T^m) * (g j : EffectiveModularGroup)
        rw [← hact i, ← hact j, hm, map_mul]
      have hrep : r i.val = (h : effectiveGamma0 q) * r j.val := by
        exact mul_right_cancel (show r i.val * (r a.val)⁻¹ =
          ((h : effectiveGamma0 q) * r j.val) * (r a.val)⁻¹ by
          simpa only [g, mul_assoc] using heq)
      apply Subtype.ext
      have hidx := poincareCosetRep_index (translationSubgroup q) h j.val
      change QuotientGroup.mk (((h : effectiveGamma0 q)*r j.val)⁻¹) = j.val at hidx
      rw [← hrep] at hidx
      have his : QuotientGroup.mk (r i.val)⁻¹ = i.val := by
        simpa [r] using poincareCosetRep_index (translationSubgroup q) 1 i.val
      exact his.symm.trans hidx
    let box := Classical.choice (poincareBottomBox_embedding hq (B := B) hlo z₀.re)
    let e (i : Visible) := box (row i)
    have he : Function.Injective e := box.injective.comp hInj
    letI : Finite Visible := Finite.of_injective e he
    letI inst : Fintype Visible := Fintype.ofFinite Visible
    let s : Finset (Gamma0CuspIndex q) :=
      (@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩
    have hs : s.card ≤ gamma0HeightOverlap q lo hi := by
      change ((@Finset.univ Visible inst).map (⟨Subtype.val,Subtype.val_injective⟩ :
        Visible ↪ Gamma0CuspIndex q)).card ≤ _
      rw [Finset.card_map, Finset.card_univ]
      simpa [gamma0HeightOverlap, B] using Fintype.card_le_of_injective e he
    refine ⟨s, hs, fun i hi => ?_⟩
    by_contra hψi
    apply hi
    exact Finset.mem_map.2 ⟨(⟨i,hψi⟩ : Visible), Finset.mem_univ _, rfl⟩
  · refine ⟨∅, Nat.zero_le _, fun i _ => ?_⟩
    by_contra hψi
    exact hne ⟨⟨i,hψi⟩⟩
private theorem gamma0Poincare_layer_norm {q : ℕ} (hq : 0 < q) {lo hi : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : Measurable ψ)
    (hInv : ∀ (k : translationSubgroup q) z, ψ (k • z) = ψ z)
    (hLayer : ∀ w, ψ w ≠ 0 → lo ≤ w.im ∧ w.im ≤ hi) :
    (∫⁻ z in gamma0PoincareDomain q, poincareDensity (gamma0PoincareSeries q ψ z)) ≤
      (gamma0HeightOverlap q lo hi : ℝ≥0∞) * ∫⁻ z in translationStrip, poincareDensity (ψ z) :=
  poincare_norm_bound (translationSubgroup q) _ (gamma0PoincareDomain_isFundamentalDomain q)
    (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) ψ hψ hInv _
    (gamma0Poincare_finite_overlap hq hlo ψ hLayer)
end H1.ShortC2
end
/- H1CShortC2PoincareRowParam -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups
namespace H1.ShortC2
private theorem effectiveModularHom_eq_of_sign {A B : SL(2, ℤ)}
    (h : effectiveModularHom A = effectiveModularHom B) : A = B ∨ A = -B := by
  let z : ℍ := ⟨⟨0,2⟩, by norm_num⟩
  have hz : z ∈ fdo := by
    change 1 < Complex.normSq (⟨0,2⟩ : ℂ) ∧ |(0:ℝ)| < (1:ℝ)/2
    norm_num [Complex.normSq_apply]
  have hAB : effectiveModularHom (A * B⁻¹) = 1 := by
    rw [map_mul,map_inv,h,mul_inv_cancel]
  have hfix : (A*B⁻¹) • z = z := by rw [← effectiveModular_smul,hAB,one_smul]
  have hfix' : (A*B⁻¹) • z ∈ fdo := by simpa only [hfix] using hz
  rcases eq_one_or_neg_one_of_mem_fdo_mem_fdo hz hfix' with he | he
  · exact Or.inl (mul_inv_eq_one.mp he)
  · refine Or.inr ?_
    calc
      A = (A*B⁻¹)*B := by simp
      _ = -B := by rw [he]; simp
private def Gamma0PositiveRow (q : ℕ) := {p : Fin 2 → ℤ //
  positiveCuspRow p ∧ IsCoprime (p 0) (p 1) ∧ (q : ℤ) ∣ p 0}
private theorem positiveRow_not_neg {A B : SL(2, ℤ)}
    (hA : positiveCuspRow (A 1)) (hB : positiveCuspRow (B 1)) : A ≠ -B := by
  intro h
  have h₀ : A 1 0 = -(B 1 0) := by simp [h]
  have h₁ : A 1 1 = -(B 1 1) := by simp [h]
  rcases hA with ha | ⟨ha,h'a⟩ <;> rcases hB with hb | ⟨hb,h'b⟩ <;> omega
private noncomputable def gamma0MatrixImage {q : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) : effectiveGamma0 q :=
  ⟨effectiveModularHom A, ⟨A,hA,rfl⟩⟩
private noncomputable def gamma0MatrixCuspIndex {q : ℕ} (A : SL(2, ℤ))
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) : Gamma0CuspIndex q :=
  QuotientGroup.mk (gamma0MatrixImage A hA)⁻¹
private theorem gamma0MatrixCuspIndex_eq_iff {q : ℕ} {A B : SL(2, ℤ)}
    {hA : A ∈ CongruenceSubgroup.Gamma0 q} {hB : B ∈ CongruenceSubgroup.Gamma0 q}
    (ha : positiveCuspRow (A 1)) (hb : positiveCuspRow (B 1)) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔ A 1 = B 1 := by
  have hQ : gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      gamma0MatrixImage A hA * (gamma0MatrixImage B hB)⁻¹ ∈ translationSubgroup q := by
    unfold gamma0MatrixCuspIndex
    rw [QuotientGroup.eq, inv_inv]
  rw [hQ]
  constructor
  · rintro ⟨k,hk⟩
    have hM : effectiveModularHom (T ^ k.toAdd) =
        effectiveModularHom A * (effectiveModularHom B)⁻¹ :=
      congrArg (fun g : effectiveGamma0 q => (g : EffectiveModularGroup)) hk
    have hAct : effectiveModularHom A = effectiveModularHom (T^k.toAdd*B) := by
      rw [map_mul,hM]
      simp [mul_assoc]
    have hRow : (T^k.toAdd*B : SL(2, ℤ)) 1 = B 1 := same_bottom_row_iff.2 ⟨k.toAdd,rfl⟩
    rcases effectiveModularHom_eq_of_sign hAct with he | he
    · simpa only [he] using hRow
    · have hh : positiveCuspRow ((T^k.toAdd*B : SL(2, ℤ)) 1) := hRow.symm ▸ hb
      exact (positiveRow_not_neg ha hh he).elim
  · intro he
    obtain ⟨k,hk⟩ := same_bottom_row_iff.1 he
    refine ⟨Multiplicative.ofAdd k, ?_⟩
    apply Subtype.ext
    change effectiveModularHom (T^k) = effectiveModularHom A * (effectiveModularHom B)⁻¹
    rw [hk,map_mul]
    simp [mul_assoc]
private theorem gamma0PositiveRow_realized {q : ℕ} (p : Gamma0PositiveRow q) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 q ∧ A 1 = p.val :=
  gamma0_bottom_row_realized p.property.2.1 p.property.2.2
private theorem gamma0MatrixCuspIndex_evaluate {q : ℕ} {A : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) {ψ : ℍ → ℂ}
    (hInv : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z) (z : ℍ) :
    ψ (poincareCosetRep (translationSubgroup q) (gamma0MatrixCuspIndex A hA) • z) = ψ (A • z) := by
  let H := translationSubgroup q
  let g := gamma0MatrixImage A hA
  obtain ⟨⟨h,j⟩,he⟩ := (poincareCosetRep_bijective H).surjective g
  change (h : effectiveGamma0 q) * poincareCosetRep H j = g at he
  have hj : gamma0MatrixCuspIndex A hA = j := by
    have hj' := poincareCosetRep_index H h j
    change QuotientGroup.mk (((h : effectiveGamma0 q)*poincareCosetRep H j)⁻¹) = j at hj'
    rw [he] at hj'
    exact hj'
  have hgz : g • z = A • z := rfl
  rw [hj,← hgz,← he,mul_smul]
  exact (hInv h (poincareCosetRep H j • z)).symm
private noncomputable def gamma0MatrixOfPositiveRow {q : ℕ} (p : Gamma0PositiveRow q) : SL(2, ℤ) :=
  (gamma0PositiveRow_realized p).choose
private theorem gamma0MatrixOfPositiveRow_mem {q : ℕ} (p : Gamma0PositiveRow q) :
    gamma0MatrixOfPositiveRow p ∈ CongruenceSubgroup.Gamma0 q :=
  (gamma0PositiveRow_realized p).choose_spec.1
private theorem gamma0MatrixOfPositiveRow_row {q : ℕ} (p : Gamma0PositiveRow q) :
    gamma0MatrixOfPositiveRow p 1 = p.val := (gamma0PositiveRow_realized p).choose_spec.2
end H1.ShortC2
end
/- H1TwoCuspRows -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
private def cuspChangeIntegral {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) : SL(2, ℤ) :=
  ⟨!![1,-sb; (s:ℤ),(r:ℤ)*rb], by rw [Matrix.det_fin_two_of]; linarith⟩
private theorem cuspChangeIntegral_inv {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    (((cuspChangeIntegral h)⁻¹ : SL(2, ℤ)) : Matrix (Fin 2) (Fin 2) ℤ) =
      !![(r:ℤ)*rb,sb; -(s:ℤ),1] := by
  rw [Matrix.SpecialLinearGroup.coe_inv]
  change Matrix.adjugate (!![1,-sb; (s:ℤ),(r:ℤ)*rb]) = _
  rw [Matrix.adjugate_fin_two_of, neg_neg]
private theorem cuspChangeIntegral_mul_entries {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (A : SL(2, ℤ)) :
    (A*cuspChangeIntegral h : SL(2, ℤ)) 0 0 = A 0 0+(s:ℤ)*A 0 1 ∧
    (A*cuspChangeIntegral h : SL(2, ℤ)) 1 0 = A 1 0+(s:ℤ)*A 1 1 ∧
    (A*cuspChangeIntegral h : SL(2, ℤ)) 1 1 = -sb*A 1 0+(r:ℤ)*rb*A 1 1 := by
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.mul_apply,Fin.sum_univ_two]
  change A 0 0 * 1 + A 0 1 * s = _ ∧ A 1 0 * 1 + A 1 1 * s = _ ∧
    A 1 0 * (-sb) + A 1 1 * ((r:ℤ)*rb) = _
  refine ⟨?_,?_,?_⟩ <;> ring
private theorem cuspChangeIntegral_mul_divisibilities {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {A : SL(2, ℤ)} (hA : A ∈ CongruenceSubgroup.Gamma0 (r*s)) :
    (A*cuspChangeIntegral h : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 s ∧
      (r:ℤ) ∣ (A*cuspChangeIntegral h : SL(2, ℤ)) 1 1 := by
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hA)
  rw [Int.natCast_mul] at hk
  obtain ⟨_,hC,hD⟩ := cuspChangeIntegral_mul_entries h A
  constructor
  · rw [CongruenceSubgroup.Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,hC,hk]
    exact ⟨(r:ℤ)*k+A 1 1,by ring⟩
  · rw [hD,hk]
    exact ⟨-sb*(s:ℤ)*k+rb*A 1 1,by ring⟩
private theorem cuspChangeIntegral_inv_mul_mem {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {M : SL(2, ℤ)}
    (hM : M ∈ CongruenceSubgroup.Gamma0 s) (hD : (r:ℤ) ∣ M 1 1) :
    (M*(cuspChangeIntegral h)⁻¹ : SL(2, ℤ)) ∈ CongruenceSubgroup.Gamma0 (r*s) := by
  obtain ⟨c,hc⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1 (CongruenceSubgroup.Gamma0_mem.1 hM)
  obtain ⟨e,he⟩ := hD
  rw [CongruenceSubgroup.Gamma0_mem,ZMod.intCast_zmod_eq_zero_iff_dvd,Int.natCast_mul]
  rw [Matrix.SpecialLinearGroup.coe_mul,cuspChangeIntegral_inv,Matrix.mul_apply,Fin.sum_univ_two]
  simp only [Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  rw [hc,he]
  exact ⟨c*rb-e,by ring⟩
private theorem gamma0MatrixCuspIndex_eq_translation {q : ℕ} {A B : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hB : B ∈ CongruenceSubgroup.Gamma0 q) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      ∃ j : ℤ, effectiveModularHom (T^j) = effectiveModularHom (A*B⁻¹) := by
  unfold gamma0MatrixCuspIndex
  rw [QuotientGroup.eq,inv_inv]
  constructor
  · rintro ⟨j,hj⟩
    have hj' : effectiveModularHom (T ^ j.toAdd) =
        effectiveModularHom A * (effectiveModularHom B)⁻¹ :=
      congrArg (fun g : effectiveGamma0 q => (g : EffectiveModularGroup)) hj
    exact ⟨j.toAdd, by rwa [map_mul,map_inv]⟩
  · rintro ⟨j,hj⟩
    refine ⟨Multiplicative.ofAdd j, Subtype.ext ?_⟩
    change effectiveModularHom (T ^ j) = effectiveModularHom A * (effectiveModularHom B)⁻¹
    rwa [← map_inv, ← map_mul]
private theorem gamma0MatrixCuspIndex_mul_right_iff {q q' : ℕ} {A B U : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hB : B ∈ CongruenceSubgroup.Gamma0 q)
    (hAU : A*U ∈ CongruenceSubgroup.Gamma0 q') (hBU : B*U ∈ CongruenceSubgroup.Gamma0 q') :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB ↔
      gamma0MatrixCuspIndex (A*U) hAU = gamma0MatrixCuspIndex (B*U) hBU := by
  rw [gamma0MatrixCuspIndex_eq_translation,gamma0MatrixCuspIndex_eq_translation]
  rw [show (A*U)*(B*U)⁻¹ = A*B⁻¹ by simp [mul_assoc]]
private theorem gamma0MatrixCuspIndex_eq_of_action {q : ℕ} {A B : SL(2, ℤ)}
    (hA : A ∈ CongruenceSubgroup.Gamma0 q) (hB : B ∈ CongruenceSubgroup.Gamma0 q)
    (h : ∀ z : ℍ, A • z = B • z) :
    gamma0MatrixCuspIndex A hA = gamma0MatrixCuspIndex B hB := by
  unfold gamma0MatrixCuspIndex
  congr 2
  exact Subtype.ext (Subtype.ext (Equiv.ext h))
private abbrev TwoCuspPositiveRow (r s : ℕ) :=
  {p : Gamma0PositiveRow s // (r:ℤ) ∣ p.val 1}
private def twoCuspMatrixOfRow {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) : SL(2, ℤ) :=
  gamma0MatrixOfPositiveRow p.val * (cuspChangeIntegral h)⁻¹
private theorem twoCuspMatrixOfRow_mem {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) :
    twoCuspMatrixOfRow h p ∈ CongruenceSubgroup.Gamma0 (r*s) := by
  apply cuspChangeIntegral_inv_mul_mem h (gamma0MatrixOfPositiveRow_mem p.val)
  rw [gamma0MatrixOfPositiveRow_row]
  exact p.property
private theorem twoCuspMatrixOfRow_mul {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) :
    twoCuspMatrixOfRow h p * cuspChangeIntegral h = gamma0MatrixOfPositiveRow p.val := by
  simp [twoCuspMatrixOfRow,mul_assoc]
private theorem exists_positive_sign (A : SL(2, ℤ)) :
    ∃ B : SL(2, ℤ), positiveCuspRow (B 1) ∧ (B = A ∨ B = -A) := by
  rcases lt_trichotomy 0 (A 1 0) with hc | hc | hc
  · exact ⟨A,Or.inl hc,Or.inl rfl⟩
  · have hd : A 0 0 * A 1 1 = 1 := by
      have hh := A.det_coe
      rw [Matrix.det_fin_two, hc.symm] at hh
      simpa only [mul_zero,sub_zero] using hh
    rcases Int.eq_one_or_neg_one_of_mul_eq_one' hd with ⟨_,hd⟩ | ⟨_,hd⟩
    · exact ⟨A,Or.inr ⟨hc.symm,hd⟩,Or.inl rfl⟩
    · exact ⟨-A,Or.inr (by simp [hc.symm,hd]),Or.inr rfl⟩
  · exact ⟨-A,Or.inl (by simpa using neg_pos.mpr hc),Or.inr rfl⟩
private theorem twoCuspRow_index_bijective {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    Bijective (fun p : TwoCuspPositiveRow r s =>
      gamma0MatrixCuspIndex (twoCuspMatrixOfRow h p) (twoCuspMatrixOfRow_mem h p)) := by
  constructor
  · intro p p' he
    have hi := (gamma0MatrixCuspIndex_mul_right_iff (U := cuspChangeIntegral h)
      (twoCuspMatrixOfRow_mem h p) (twoCuspMatrixOfRow_mem h p')
      (by rw [twoCuspMatrixOfRow_mul]; exact gamma0MatrixOfPositiveRow_mem _)
      (by rw [twoCuspMatrixOfRow_mul]; exact gamma0MatrixOfPositiveRow_mem _)).1 he
    simp only [twoCuspMatrixOfRow_mul] at hi
    have hp := gamma0MatrixOfPositiveRow_row p.val
    have hp' := gamma0MatrixOfPositiveRow_row p'.val
    have hrow := (gamma0MatrixCuspIndex_eq_iff (hp.symm ▸ p.val.property.1)
      (hp'.symm ▸ p'.val.property.1)).1 hi
    exact Subtype.ext (Subtype.ext (hp.symm.trans (hrow.trans hp')))
  · intro i
    let g := poincareCosetRep (translationSubgroup (r*s)) i
    obtain ⟨A,hA,_,hact⟩ := effectiveGamma0_positiveLift g
    let M := A*cuspChangeIntegral h
    obtain ⟨hM,hD⟩ := cuspChangeIntegral_mul_divisibilities h hA
    obtain ⟨B,hBpos,hB⟩ := exists_positive_sign M
    have hBs : B ∈ CongruenceSubgroup.Gamma0 s := by
      rcases hB with rfl | rfl
      · exact hM
      · rw [CongruenceSubgroup.Gamma0_mem] at hM ⊢
        change ((M 1 0 : ℤ) : ZMod s) = 0 at hM
        simp only [coe_neg,Matrix.neg_apply,Int.cast_neg,hM,neg_zero]
    have hBr : (r:ℤ) ∣ B 1 1 := by
      rcases hB with rfl | rfl
      · exact hD
      · simpa only [coe_neg,Matrix.neg_apply] using dvd_neg.mpr hD
    have hBcop : IsCoprime (B 1 0) (B 1 1) := by
      refine ⟨-(B 0 1),B 0 0,?_⟩
      have hdet := B.det_coe
      rw [Matrix.det_fin_two] at hdet
      linear_combination hdet
    let p : TwoCuspPositiveRow r s :=
      ⟨⟨B 1,hBpos,hBcop,(ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
        (CongruenceSubgroup.Gamma0_mem.1 hBs)⟩,hBr⟩
    have hp := gamma0MatrixOfPositiveRow_row p.val
    have hj := (gamma0MatrixCuspIndex_eq_iff (hA := gamma0MatrixOfPositiveRow_mem p.val)
      (hB := hBs) (hp.symm ▸ hBpos) hBpos).2 hp
    have hBM : gamma0MatrixCuspIndex B hBs = gamma0MatrixCuspIndex M hM := by
      apply gamma0MatrixCuspIndex_eq_of_action
      rcases hB with rfl | rfl
      · exact fun _ => rfl
      · exact ModularGroup.SL_neg_smul M
    have he := (gamma0MatrixCuspIndex_mul_right_iff (U := cuspChangeIntegral h)
      (twoCuspMatrixOfRow_mem h p) hA
      (by rw [twoCuspMatrixOfRow_mul]; exact gamma0MatrixOfPositiveRow_mem _)
      hM).2 (by simpa only [twoCuspMatrixOfRow_mul] using hj.trans hBM)
    refine ⟨p,he.trans ?_⟩
    have hg : gamma0MatrixImage A hA = g := Subtype.ext hact
    rw [gamma0MatrixCuspIndex,hg]
    simpa [g] using poincareCosetRep_index (translationSubgroup (r*s)) 1 i
private def twoCuspRowEquiv {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    TwoCuspPositiveRow r s ≃ Gamma0CuspIndex (r*s) :=
  Equiv.ofBijective _ (twoCuspRow_index_bijective h)
private theorem twoCuspRowEquiv_apply {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspPositiveRow r s) {M : SL(2, ℤ)} (hM : M ∈ CongruenceSubgroup.Gamma0 s)
    (hD : (r:ℤ) ∣ M 1 1) (hrow : M 1 = p.val.val) :
    twoCuspRowEquiv h p = gamma0MatrixCuspIndex (M*(cuspChangeIntegral h)⁻¹)
      (cuspChangeIntegral_inv_mul_mem h hM hD) := by
  have hp := gamma0MatrixOfPositiveRow_row p.val
  have h₁ : twoCuspMatrixOfRow h p * cuspChangeIntegral h ∈ CongruenceSubgroup.Gamma0 s := by
    rw [twoCuspMatrixOfRow_mul]
    exact gamma0MatrixOfPositiveRow_mem _
  have h₂ : M * (cuspChangeIntegral h)⁻¹ * cuspChangeIntegral h ∈ CongruenceSubgroup.Gamma0 s := by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using hM
  change gamma0MatrixCuspIndex (twoCuspMatrixOfRow h p) (twoCuspMatrixOfRow_mem h p) = _
  apply (gamma0MatrixCuspIndex_mul_right_iff (twoCuspMatrixOfRow_mem h p)
    (cuspChangeIntegral_inv_mul_mem h hM hD) h₁ h₂).2
  simp only [twoCuspMatrixOfRow_mul,mul_assoc,inv_mul_cancel,mul_one]
  exact (gamma0MatrixCuspIndex_eq_iff (hp.symm ▸ p.val.property.1)
    (hrow.symm ▸ p.val.property.1)).2 (hp.trans hrow.symm)
private theorem gamma0PoincareSeries_sum_twoCuspRows {r s : ℕ} {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {ψ : ℍ → ℂ}
    (hInv : ∀ k : translationSubgroup (r*s), ∀ z, ψ (k • z) = ψ z) (z : ℍ) :
    gamma0PoincareSeries (r*s) ψ z = ∑' p : TwoCuspPositiveRow r s, ψ (twoCuspMatrixOfRow h p • z) := by
  unfold gamma0PoincareSeries poincareSeries
  rw [← (twoCuspRowEquiv h).tsum_eq]
  apply tsum_congr
  intro p
  exact gamma0MatrixCuspIndex_evaluate (twoCuspMatrixOfRow_mem h p) hInv z
end
end H1.ShortC2
end
/- H1CShortC2PoincareParseval -/
section
open Complex MeasureTheory
open scoped ComplexConjugate
namespace H1.ShortC2
private noncomputable def poincarePhase (n : ℤ) (x : ℝ) : ℂ :=
  Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(x : ℂ))
private theorem continuous_poincarePhase (n : ℤ) : Continuous (poincarePhase n) := by
  unfold poincarePhase
  fun_prop
private theorem poincarePhase_add_integer (n k : ℤ) (x : ℝ) :
    poincarePhase n (x+k) = poincarePhase n x := by
  unfold poincarePhase
  rw [Complex.ofReal_add, Complex.ofReal_intCast, mul_add, Complex.exp_add]
  have he : Complex.exp (((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I))*(k : ℂ)) = 1 := by
    convert Complex.exp_int_mul_two_pi_mul_I (n*k) using 2
    push_cast
    ring
  rw [he, mul_one]
private theorem integral_poincarePhase (n : ℤ) :
    (∫ x in (0:ℝ)..1, poincarePhase n x) = if n = 0 then (1:ℂ) else 0 := by
  by_cases hn : n = 0
  · simp [hn, poincarePhase]
  · have hc : (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I) ≠ 0 :=
      mul_ne_zero (Int.cast_ne_zero.mpr hn)
        (mul_ne_zero (mul_ne_zero (by norm_num) (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero)
    unfold poincarePhase
    rw [integral_exp_mul_complex hc]
    have hphase : Complex.exp ((n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)) = 1 := by
      simpa only [← mul_assoc] using Complex.exp_int_mul_two_pi_mul_I n
    simp [hn, hphase]
end H1.ShortC2
end
/- H1CShortC2PoincareRowResidue -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup
open scoped MatrixGroups
namespace H1.ShortC2
private theorem same_cusp_right_translation_entries (A : SL(2, ℤ)) (k : ℤ) :
    (A*T^k : SL(2, ℤ)) 0 0 = A 0 0 ∧ (A*T^k : SL(2, ℤ)) 1 0 = A 1 0 ∧
      (A*T^k : SL(2, ℤ)) 1 1 = A 1 1 + A 1 0*k := by
  simp [coe_mul, coe_T_zpow, Matrix.mul_apply, Fin.sum_univ_two, add_comm]
end H1.ShortC2
end
/- H1CShortC2PoincareLattice -/
section
open MeasureTheory Set Function
namespace H1.ShortC2
private theorem latticeBand_mem_iff {c b x : ℝ} (hc : 0 < c) (k : ℤ) :
    x ∈ Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c) ↔ ⌊(x-b)/c⌋ = k := by
  rw [Int.floor_eq_iff]
  simp only [mem_Ico, le_div_iff₀ hc, div_lt_iff₀ hc]
  constructor <;> rintro ⟨h₁,h₂⟩ <;> constructor <;> linarith
private theorem integral_displacement_band {c : ℝ} (hc : 0 < c) (b : ℝ) (k : ℤ) (F : ℝ → ℂ) :
    (∫ ξ in Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c), F ξ) =
      c • ∫ x in Ico (0:ℝ) 1, F (c*x+b+(k:ℝ)*c) := by
  let g (x : ℝ) := c*x+b+(k:ℝ)*c
  have himage : g '' Ico 0 1 = Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c) := by
    ext ξ
    constructor
    · rintro ⟨x,hx,rfl⟩
      have ha := mul_nonneg hc.le hx.1
      have hb := mul_lt_mul_of_pos_left hx.2 hc
      exact ⟨by dsimp [g]; linarith, by dsimp [g]; linarith⟩
    · intro hξ
      let x := (ξ-(b+(k:ℝ)*c))/c
      have hx : x ∈ Ico (0:ℝ) 1 := by
        refine ⟨div_nonneg (sub_nonneg.2 hξ.1) hc.le, (div_lt_iff₀ hc).2 ?_⟩
        linarith [hξ.2]
      refine ⟨x,hx,?_⟩
      dsimp [g,x]
      field_simp
      ring
  have hd (x : ℝ) (_ : x ∈ Ico (0:ℝ) 1) : HasDerivWithinAt g c (Ico 0 1) x := by
    exact (show HasDerivAt g c x by
      simpa [g] using (((hasDerivAt_id x).const_mul c).add_const b).add_const ((k:ℝ)*c))
      |>.hasDerivWithinAt
  have hInj : InjOn g (Ico 0 1) := by
    intro x _ y _ hxy
    apply mul_left_cancel₀ hc.ne'
    dsimp [g] at hxy
    linarith
  rw [← himage, integral_image_eq_integral_abs_deriv_smul measurableSet_Ico hd hInj,
    abs_of_pos hc, MeasureTheory.integral_smul]
private theorem tsum_integral_displacement_band {c : ℝ} (hc : 0 < c) (b : ℝ)
    {F : ℝ → ℂ} (hF : Integrable F) :
    (∑' k : ℤ, ∫ x in Ico (0:ℝ) 1, F (c*x+b+(k:ℝ)*c)) =
      c⁻¹ • ∫ ξ : ℝ, F ξ := by
  let B (k : ℤ) := Ico (b+(k:ℝ)*c) (b+((k:ℝ)+1)*c)
  have hUni : ⋃ k, B k = univ := by
    ext ξ
    simp only [mem_iUnion, mem_univ, iff_true]
    exact ⟨⌊(ξ-b)/c⌋, (latticeBand_mem_iff hc _).2 rfl⟩
  have hPair : Pairwise (Disjoint on B) := by
    intro i j hij
    rw [Function.onFun, Set.disjoint_left]
    intro x hi hj
    exact hij (((latticeBand_mem_iff hc i).1 hi).symm.trans ((latticeBand_mem_iff hc j).1 hj))
  have hInt : IntegrableOn F (⋃ k, B k) volume := hF.integrableOn
  have h := integral_iUnion (fun i => (measurableSet_Ico : MeasurableSet (B i))) hPair hInt
  rw [hUni, setIntegral_univ] at h
  calc
    _ = ∑' k : ℤ, c⁻¹ • (∫ ξ in B k, F ξ) := by
      apply tsum_congr
      intro k
      rw [integral_displacement_band hc b k F, smul_smul, inv_mul_cancel₀ hc.ne', one_smul]
    _ = _ := by rw [tsum_const_smul'', ← h]
end H1.ShortC2
end
/- H1TwoCuspOrbits -/
section
open Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups
namespace H1.ShortC2
noncomputable section
private abbrev TwoCuspModulus (r s : ℕ) := {c : ℕ // 0 < c ∧ s ∣ c ∧ r.Coprime c}
private instance {r s : ℕ} (c : TwoCuspModulus r s) : NeZero c.val := ⟨c.property.1.ne'⟩
private def twoCuspLevelUnit {r s : ℕ} (c : TwoCuspModulus r s) : (ZMod c.val)ˣ :=
  ZMod.unitOfCoprime r c.property.2.2
private theorem twoCuspResidue_exists {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) :
    ∃ A : SL(2, ℤ), A ∈ CongruenceSubgroup.Gamma0 s ∧
      A 1 0 = (c.val:ℤ) ∧ A 1 1 = (r:ℤ)*((v : ZMod c.val).val:ℤ) := by
  let d := (v : ZMod c.val).val
  let p : Fin 2 → ℤ := ![(c.val:ℤ), (r:ℤ)*(d:ℤ)]
  have hcop : c.val.Coprime (r*d) := c.property.2.2.symm.mul_right
    (ZMod.val_coe_unit_coprime v).symm
  have hBez := Nat.gcd_eq_gcd_ab c.val (r*d)
  rw [hcop.gcd_eq_one] at hBez
  push_cast at hBez
  have hp : IsCoprime (p 0) (p 1) := by
    refine ⟨c.val.gcdA (r*d), c.val.gcdB (r*d), ?_⟩
    change c.val.gcdA (r*d)*(c.val:ℤ)+c.val.gcdB (r*d)*((r:ℤ)*d) = 1
    linear_combination -hBez
  have hs : (s:ℤ) ∣ p 0 := by
    change (s:ℤ) ∣ (c.val:ℤ)
    exact_mod_cast c.property.2.1
  obtain ⟨A,hA,hrow⟩ := gamma0_bottom_row_realized hp hs
  exact ⟨A,hA,congrFun hrow 0,congrFun hrow 1⟩
private def twoCuspResidueMatrix {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) : SL(2, ℤ) :=
  (twoCuspResidue_exists c v).choose
private theorem twoCuspResidueMatrix_spec {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) :
    twoCuspResidueMatrix c v ∈ CongruenceSubgroup.Gamma0 s ∧
      twoCuspResidueMatrix c v 1 0 = (c.val:ℤ) ∧
      twoCuspResidueMatrix c v 1 1 = (r:ℤ)*((v : ZMod c.val).val:ℤ) :=
  (twoCuspResidue_exists c v).choose_spec
private abbrev TwoCuspOrbit (r s : ℕ) := Σ c : TwoCuspModulus r s, (ZMod c.val)ˣ × ℤ
private def twoCuspOrbitIntegral {r s : ℕ} (p : TwoCuspOrbit r s) : SL(2, ℤ) :=
  twoCuspResidueMatrix p.1 p.2.1 * T^((r:ℤ)*p.2.2)
private theorem twoCuspOrbitIntegral_entries {r s : ℕ} (p : TwoCuspOrbit r s) :
    twoCuspOrbitIntegral p 0 0 = twoCuspResidueMatrix p.1 p.2.1 0 0 ∧
      twoCuspOrbitIntegral p 1 0 = (p.1.val:ℤ) ∧
      twoCuspOrbitIntegral p 1 1 = (r:ℤ)*(((p.2.1 : ZMod p.1.val).val:ℤ)+(p.1.val:ℤ)*p.2.2) := by
  obtain ⟨ha,hc,hd⟩ := same_cusp_right_translation_entries
    (twoCuspResidueMatrix p.1 p.2.1) ((r:ℤ)*p.2.2)
  obtain ⟨_,hc',hd'⟩ := twoCuspResidueMatrix_spec p.1 p.2.1
  refine ⟨ha,hc.trans hc',?_⟩
  rw [twoCuspOrbitIntegral,hd,hc',hd']
  ring
private abbrev TwoCuspIndex (r s : ℕ) := PLift (r = 1) ⊕ TwoCuspOrbit r s
private def twoCuspIndexIntegral {r s : ℕ} (p : TwoCuspIndex r s) : SL(2, ℤ) :=
  p.elim (fun _ => 1) twoCuspOrbitIntegral
private theorem twoCuspIndexIntegral_mem {r s : ℕ} (p : TwoCuspIndex r s) :
    twoCuspIndexIntegral p ∈ CongruenceSubgroup.Gamma0 s := by
  cases p with
  | inl _ => exact Subgroup.one_mem _
  | inr p =>
    change twoCuspOrbitIntegral p ∈ CongruenceSubgroup.Gamma0 s
    rw [CongruenceSubgroup.Gamma0_mem,(twoCuspOrbitIntegral_entries p).2.1,
      ZMod.intCast_zmod_eq_zero_iff_dvd]
    exact_mod_cast p.1.property.2.1
private theorem twoCuspIndexIntegral_dvd {r s : ℕ} (p : TwoCuspIndex r s) :
    (r:ℤ) ∣ twoCuspIndexIntegral p 1 1 := by
  cases p with
  | inl h => simp [h.down]
  | inr p =>
    change (r:ℤ) ∣ twoCuspOrbitIntegral p 1 1
    rw [(twoCuspOrbitIntegral_entries p).2.2]
    exact dvd_mul_right _ _
private theorem twoCuspIndexIntegral_positive {r s : ℕ} (p : TwoCuspIndex r s) :
    positiveCuspRow (twoCuspIndexIntegral p 1) := by
  cases p with
  | inl _ => exact Or.inr ⟨by simp [twoCuspIndexIntegral],by simp [twoCuspIndexIntegral]⟩
  | inr p =>
    left
    change 0 < twoCuspOrbitIntegral p 1 0
    rw [(twoCuspOrbitIntegral_entries p).2.1]
    exact_mod_cast p.1.property.1
private def twoCuspOrbitRow {r s : ℕ} (p : TwoCuspIndex r s) : TwoCuspPositiveRow r s :=
  ⟨⟨twoCuspIndexIntegral p 1,twoCuspIndexIntegral_positive p,by
    refine ⟨-(twoCuspIndexIntegral p 0 1), twoCuspIndexIntegral p 0 0, ?_⟩
    have h := (twoCuspIndexIntegral p).det_coe
    rw [Matrix.det_fin_two] at h
    linear_combination h,
    (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).1
      (CongruenceSubgroup.Gamma0_mem.1 (twoCuspIndexIntegral_mem p))⟩,
    twoCuspIndexIntegral_dvd p⟩
private theorem twoCuspOrbit_row_injective {r s : ℕ} (hr : 0 < r) :
    Injective (fun p : TwoCuspOrbit r s => twoCuspOrbitIntegral p 1) := by
  rintro ⟨c,v,k⟩ ⟨c',v',k'⟩ he
  have hc := congrFun he 0
  simp only [(twoCuspOrbitIntegral_entries ⟨c,v,k⟩).2.1,
    (twoCuspOrbitIntegral_entries ⟨c',v',k'⟩).2.1] at hc
  have hcc : c = c' := Subtype.ext (by exact_mod_cast hc)
  subst c'
  have hd := congrFun he 1
  simp only [(twoCuspOrbitIntegral_entries ⟨c,v,k⟩).2.2,
    (twoCuspOrbitIntegral_entries ⟨c,v',k'⟩).2.2] at hd
  have hd := mul_left_cancel₀ (by exact_mod_cast hr.ne' : (r:ℤ) ≠ 0) hd
  have hz := congrArg (fun t : ℤ => (t : ZMod c.val)) hd
  have hv : v = v' := Units.ext (by
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, zero_mul,
      add_zero, ZMod.natCast_zmod_val] using hz)
  subst v'
  have hk : k = k' := mul_left_cancel₀ (by exact_mod_cast c.property.1.ne' : (c.val:ℤ) ≠ 0)
    (add_left_cancel hd)
  subst k'
  rfl
private theorem twoCuspOrbitRow_bijective {r s : ℕ} (hr : 0 < r) :
    Bijective (@twoCuspOrbitRow r s) := by
  constructor
  · intro p p' he
    have hrow := congrArg (fun p : TwoCuspPositiveRow r s => p.val.val) he
    rcases p with p | p <;> rcases p' with p' | p'
    · rw [show p = p' from Subsingleton.elim _ _]
    · have hc := congrFun hrow 0
      change (1 : SL(2, ℤ)) 1 0 = twoCuspOrbitIntegral p' 1 0 at hc
      rw [(twoCuspOrbitIntegral_entries p').2.1] at hc
      have hpos : 0 < (p'.1.val:ℤ) := by exact_mod_cast p'.1.property.1
      simp at hc
      omega
    · have hc := congrFun hrow 0
      change twoCuspOrbitIntegral p 1 0 = (1 : SL(2, ℤ)) 1 0 at hc
      rw [(twoCuspOrbitIntegral_entries p).2.1] at hc
      have hpos : 0 < (p.1.val:ℤ) := by exact_mod_cast p.1.property.1
      simp at hc
      omega
    · exact congrArg Sum.inr (twoCuspOrbit_row_injective hr hrow)
  · rintro ⟨⟨p,hpos,hcop,hs⟩,hD⟩
    rcases hpos with hc | ⟨hc,hd⟩
    · let c : ℕ := (p 0).toNat
      have hc' : (c : ℤ) = p 0 := Int.toNat_of_nonneg hc.le
      have hc₀ : 0 < c := by exact_mod_cast (hc' ▸ hc : 0 < (c:ℤ))
      have hsc : s ∣ c := by rw [← hc'] at hs; exact_mod_cast hs
      let _ : NeZero c := ⟨hc₀.ne'⟩
      obtain ⟨d,hd⟩ := hD
      obtain ⟨a,b,hab⟩ := hcop
      have hz := congrArg (fun t : ℤ => (t : ZMod c)) hab
      change p 1 = (r:ℤ)*d at hd
      rw [← hc',hd] at hz
      have hprod : (r:ZMod c)*(d:ZMod c)*(b:ZMod c) = 1 := by
        simpa only [Int.cast_add,Int.cast_mul,Int.cast_natCast,Int.cast_one,ZMod.natCast_self,
          mul_zero,zero_add,mul_comm (b:ZMod c)] using hz
      have hR : (r:ZMod c)*((d:ZMod c)*(b:ZMod c)) = 1 := by simpa only [mul_assoc] using hprod
      have hrc : r.Coprime c := (ZMod.isUnit_iff_coprime r c).1
        (Units.mkOfMulEqOne (r:ZMod c) _ hR).isUnit
      let C : TwoCuspModulus r s := ⟨c,hc₀,hsc,hrc⟩
      have hV : (d:ZMod c)*((r:ZMod c)*(b:ZMod c)) = 1 := by
        rw [← mul_assoc, mul_comm (d:ZMod c)]
        exact hprod
      let V : (ZMod C.val)ˣ := Units.mkOfMulEqOne (d:ZMod c) _ hV
      refine ⟨Sum.inr ⟨C,V,d/(c:ℤ)⟩, Subtype.ext (Subtype.ext ?_)⟩
      funext j
      fin_cases j
      · exact (twoCuspOrbitIntegral_entries ⟨C,V,d/(c:ℤ)⟩).2.1.trans hc'
      · change twoCuspOrbitIntegral ⟨C,V,d/(c:ℤ)⟩ 1 1 = p 1
        rw [(twoCuspOrbitIntegral_entries ⟨C,V,d/(c:ℤ)⟩).2.2,hd]
        congr 1
        change (((d : ZMod c).val : ℕ) : ℤ) + (c:ℤ)*(d/(c:ℤ)) = d
        rw [ZMod.val_intCast]
        exact Int.emod_add_mul_ediv _ _
    · have hr1 : r = 1 := by
        change (r:ℤ) ∣ p 1 at hD
        rw [hd] at hD
        exact_mod_cast (Int.eq_one_of_dvd_one (by exact_mod_cast hr.le) hD)
      refine ⟨Sum.inl ⟨hr1⟩, Subtype.ext (Subtype.ext ?_)⟩
      funext j
      fin_cases j <;> simp [twoCuspOrbitRow,twoCuspIndexIntegral,hc,hd]
private def twoCuspRepresentative {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspIndex r s) : SL(2, ℤ) :=
  twoCuspIndexIntegral p * (cuspChangeIntegral h)⁻¹
private theorem twoCuspRepresentative_mem {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspIndex r s) : twoCuspRepresentative h p ∈ CongruenceSubgroup.Gamma0 (r*s) :=
  cuspChangeIntegral_inv_mul_mem h (twoCuspIndexIntegral_mem p) (twoCuspIndexIntegral_dvd p)
private theorem twoCuspRepresentative_mul {r s : ℕ} {rb sb : ℤ} (h : (r:ℤ)*rb+(s:ℤ)*sb = 1)
    (p : TwoCuspIndex r s) : twoCuspRepresentative h p * cuspChangeIntegral h = twoCuspIndexIntegral p := by
  simp [twoCuspRepresentative,mul_assoc]
private theorem gamma0PoincareSeries_twoCusp_orbits {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {ψ : ℍ → ℂ}
    (hInv : ∀ k : translationSubgroup (r*s), ∀ z, ψ (k • z) = ψ z) (z : ℍ) :
    gamma0PoincareSeries (r*s) ψ z = ∑' p : TwoCuspIndex r s, ψ (twoCuspRepresentative h p • z) := by
  rw [gamma0PoincareSeries_sum_twoCuspRows h hInv]
  let e : TwoCuspIndex r s ≃ TwoCuspPositiveRow r s :=
    Equiv.ofBijective _ (twoCuspOrbitRow_bijective hr)
  rw [← e.tsum_eq]
  apply tsum_congr
  intro p
  have hrow : (twoCuspIndexIntegral p) 1 = (e p).val.val := rfl
  have he := twoCuspRowEquiv_apply h (e p) (twoCuspIndexIntegral_mem p)
    (twoCuspIndexIntegral_dvd p) hrow
  change gamma0MatrixCuspIndex (twoCuspMatrixOfRow h (e p)) (twoCuspMatrixOfRow_mem h (e p)) =
    gamma0MatrixCuspIndex (twoCuspRepresentative h p) (twoCuspRepresentative_mem h p) at he
  rw [← gamma0MatrixCuspIndex_evaluate (twoCuspMatrixOfRow_mem h (e p)) hInv z,
    he, gamma0MatrixCuspIndex_evaluate (twoCuspRepresentative_mem h p) hInv z]
private theorem twoCuspResidue_top {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) :
    (twoCuspResidueMatrix c v 0 0 : ZMod c.val) = (↑((twoCuspLevelUnit c * v)⁻¹) : ZMod c.val) := by
  let A := twoCuspResidueMatrix c v
  have hdet := A.det_coe
  rw [Matrix.det_fin_two] at hdet
  change A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 at hdet
  obtain ⟨_,hc,hd⟩ := twoCuspResidueMatrix_spec c v
  change A 1 0 = _ at hc
  change A 1 1 = _ at hd
  rw [hc,hd] at hdet
  have h := congrArg (fun x : ℤ => (x:ZMod c.val)) hdet
  have hv : (A 0 0 : ZMod c.val) * ((twoCuspLevelUnit c * v : (ZMod c.val)ˣ) : ZMod c.val) = 1 := by
    simpa only [Units.val_mul,twoCuspLevelUnit,ZMod.coe_unitOfCoprime,Int.cast_sub,Int.cast_mul,
      Int.cast_natCast,Int.cast_one,ZMod.natCast_self,ZMod.natCast_zmod_val,mul_zero,sub_zero] using h
  calc
    _ = (A 0 0 : ZMod c.val) * (((twoCuspLevelUnit c * v : (ZMod c.val)ˣ) : ZMod c.val) *
        (↑((twoCuspLevelUnit c * v)⁻¹) : ZMod c.val)) := by
      rw [← Units.val_mul,mul_inv_cancel,Units.val_one,mul_one]
    _ = _ := by rw [← mul_assoc,hv,one_mul]
private theorem twoCusp_residue_sum {r s : ℕ} (c : TwoCuspModulus r s) (j n : ℤ) :
    (∑ v : (ZMod c.val)ˣ, ZMod.stdAddChar ((n:ZMod c.val)*(v:ZMod c.val)) *
      ZMod.stdAddChar ((j:ZMod c.val)*(twoCuspResidueMatrix c v 0 0 : ZMod c.val))) =
    completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n := by
  rw [completeKloosterman_eq_sum_units]
  let e : (ZMod c.val)ˣ ≃ (ZMod c.val)ˣ :=
    ⟨Inv.inv,Inv.inv,inv_inv,inv_inv⟩
  apply Fintype.sum_equiv e
  intro v
  change ZMod.stdAddChar ((n:ZMod c.val)*(v:ZMod c.val)) *
    ZMod.stdAddChar ((j:ZMod c.val)*(twoCuspResidueMatrix c v 0 0 : ZMod c.val)) =
      ZMod.stdAddChar ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)*(↑v⁻¹ : ZMod c.val) +
        (n:ZMod c.val)*(↑(v⁻¹)⁻¹ : ZMod c.val))
  rw [twoCuspResidue_top,_root_.mul_inv_rev,Units.val_mul,inv_inv,AddChar.map_add_eq_mul,
    mul_assoc (j:ZMod c.val),mul_comm (↑v⁻¹ : ZMod c.val),mul_comm]
end
end H1.ShortC2
end
/- H1ASpectrumCuspRows -/
section
open Matrix
open scoped Matrix
open CongruenceSubgroup
namespace H1Head.Spectrum
private theorem gamma0_cusp_rows {r s : ℕ} {g : Matrix.SpecialLinearGroup (Fin 2) ℤ}
    (hg : g ∈ Gamma0 (r*s)) :
    ∃ k : ℤ,
      g 1 0 = (r : ℤ)*s*k ∧
      (g 0 0 + (s : ℤ)*g 0 1)*g 1 1 -
        (s : ℤ)*((r : ℤ)*k+g 1 1)*g 0 1 = 1 ∧
      g 1 1 ≡ (r : ℤ)*k+g 1 1 [ZMOD (r : ℤ)] := by
  have hz := Gamma0_mem.mp hg
  obtain ⟨k,hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd (g 1 0) (r*s)).mp hz
  have hk' : g 1 0 = (r : ℤ)*s*k := by simpa only [Int.natCast_mul] using hk
  have hdet : g 0 0*g 1 1 - g 0 1*g 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe g
  refine ⟨k,hk',?_,Int.modEq_iff_dvd.mpr ⟨k,by ring⟩⟩
  rw [hk'] at hdet
  linear_combination hdet
end H1Head.Spectrum
end
/- H1ASpectrumCuspNormalizer -/
section
open Matrix CongruenceSubgroup
open scoped Matrix
namespace H1Head.Spectrum
private def cuspAtkinIntegral (r s : ℕ) (a b c d : ℤ) : Matrix (Fin 2) (Fin 2) ℤ :=
  !![(r : ℤ)*a,b; (r : ℤ)*s*c,(r : ℤ)*d]
private theorem cuspAtkinIntegral_det {r s : ℕ} {a b c d : ℤ}
    (h : (r : ℤ)*a*d-(s : ℤ)*b*c=1) : (cuspAtkinIntegral r s a b c d).det = r := by
  rw [cuspAtkinIntegral,det_fin_two_of]
  linear_combination (r : ℤ)*h
private theorem cuspAtkinIntegral_intertwines {r s : ℕ} {a b c d : ℤ} (hr : 0 < r)
    (h : (r : ℤ)*a*d-(s : ℤ)*b*c=1)
    {g : Matrix.SpecialLinearGroup (Fin 2) ℤ} (hg : g ∈ Gamma0 (r*s)) :
    ∃ g' : Matrix.SpecialLinearGroup (Fin 2) ℤ, g' ∈ Gamma0 (r*s) ∧
      cuspAtkinIntegral r s a b c d * (g : Matrix (Fin 2) (Fin 2) ℤ) =
        (g' : Matrix (Fin 2) (Fin 2) ℤ) * cuspAtkinIntegral r s a b c d := by
  let M := cuspAtkinIntegral r s a b c d
  let N := cuspAtkinIntegral r s d (-b) (-c) a
  let A := g 0 0
  let B := g 0 1
  let D := g 1 1
  have hr₀ : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  obtain ⟨C,hC,_⟩ := gamma0_cusp_rows hg
  have hrow : (g : Matrix (Fin 2) (Fin 2) ℤ) = !![A,B; (r : ℤ)*s*C,D] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,B,D,hC]
  let P := d*((r : ℤ)*a*A+b*(r : ℤ)*s*C)-s*c*((r : ℤ)*a*B+b*D)
  let Q := a*((r : ℤ)*a*B+b*D)-b*(a*A+b*s*C)
  let U := d*(c*A+(r : ℤ)*d*C)-c*(s*c*B+d*D)
  let V := a*((r : ℤ)*s*c*B+(r : ℤ)*d*D)-b*s*(c*A+(r : ℤ)*d*C)
  let G : Matrix (Fin 2) (Fin 2) ℤ := !![P,Q; (r : ℤ)*s*U,V]
  have hNM : N*M = (r : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [N,M,cuspAtkinIntegral,Matrix.mul_apply,Fin.sum_univ_two] <;>
      first | linear_combination (r : ℤ)*h | ring
  have hprod : M*(g : Matrix (Fin 2) (Fin 2) ℤ)*N = (r : ℤ) • G := by
    rw [hrow]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [M,N,G,P,Q,U,V,cuspAtkinIntegral,Matrix.mul_apply,Fin.sum_univ_two] <;> ring
  have hinter : M*(g : Matrix (Fin 2) (Fin 2) ℤ) = G*M := by
    have hh : (r : ℤ) • (M*(g : Matrix (Fin 2) (Fin 2) ℤ)) = (r : ℤ) • (G*M) := calc
      _ = (M*(g : Matrix (Fin 2) (Fin 2) ℤ))*((r : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ)) := by
        rw [Matrix.mul_smul,mul_one]
      _ = (M*(g : Matrix (Fin 2) (Fin 2) ℤ))*(N*M) := by rw [hNM]
      _ = _ := by rw [← mul_assoc,hprod,Matrix.smul_mul]
    ext i j
    have hh' := congrArg (fun H : Matrix (Fin 2) (Fin 2) ℤ => H i j) hh
    change (r : ℤ)*(M*(g : Matrix (Fin 2) (Fin 2) ℤ)) i j =
      (r : ℤ)*(G*M) i j at hh'
    exact mul_left_cancel₀ hr₀ hh'
  have hM : M.det = r := cuspAtkinIntegral_det h
  have hG : G.det = 1 := by
    have hh := congrArg Matrix.det hinter
    rw [Matrix.det_mul,Matrix.det_mul,hM,Matrix.SpecialLinearGroup.det_coe,mul_one] at hh
    exact mul_right_cancel₀ hr₀ (by simpa only [one_mul] using hh.symm)
  let g' : Matrix.SpecialLinearGroup (Fin 2) ℤ := ⟨G,hG⟩
  refine ⟨g',Gamma0_mem.mpr ?_,hinter⟩
  change (((r : ℤ)*s*U : ℤ) : ZMod (r*s)) = 0
  apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ (r*s)).2
  exact ⟨U,by push_cast; ring⟩
end H1Head.Spectrum
end
/- H1ABackCuspAction -/
section
noncomputable section
open Matrix Matrix.SpecialLinearGroup CongruenceSubgroup UpperHalfPlane MeasureTheory
open scoped Matrix MatrixGroups Pointwise
namespace H1Head.Spectrum
private def cuspAtkinSL {r s : ℕ} (hr : 0 < r) {a b c d : ℤ}
    (h : (r : ℤ) * a * d - (s : ℤ) * b * c = 1) : SL(2, ℝ) :=
  ⟨(Real.sqrt (r : ℝ))⁻¹ •
      ((Int.castRingHom ℝ).mapMatrix (cuspAtkinIntegral r s a b c d)), by
    have hrR : (0 : ℝ) < r := by exact_mod_cast hr
    rw [Matrix.det_smul, Fintype.card_fin, ← (Int.castRingHom ℝ).map_det,
      cuspAtkinIntegral_det h, inv_pow, Real.sq_sqrt hrR.le]
    change (r : ℝ)⁻¹ * (r : ℝ) = 1
    exact inv_mul_cancel₀ hrR.ne'⟩
private def cuspLift (g : SL(2, ℤ)) : SL(2, ℝ) :=
  (g : SL(2, ℝ))
private theorem cuspLift_smul (g : SL(2, ℤ)) (z : ℍ) :
    cuspLift g • z = g • z := by
  have hentry (i j : Fin 2) : cuspLift g i j = algebraMap ℤ ℝ (g i j) := by
    change ((g : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) i j = _
    rw [Matrix.SpecialLinearGroup.coe_matrix_coe]
    rfl
  rw [UpperHalfPlane.ext_iff, coe_specialLinearGroup_apply, coe_specialLinearGroup_apply]
  simp only [hentry, Algebra.algebraMap_self, RingHom.id_apply]
private theorem cuspAtkinSL_smul_intertwines {r s : ℕ} (hr : 0 < r) {a b c d : ℤ}
    (h : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    {g : SL(2, ℤ)} (hg : g ∈ Gamma0 (r * s)) :
    ∃ g' : SL(2, ℤ), g' ∈ Gamma0 (r * s) ∧
      ∀ z : ℍ, cuspAtkinSL hr h • (g • z) = g' • (cuspAtkinSL hr h • z) := by
  obtain ⟨g', hg', hInt⟩ := cuspAtkinIntegral_intertwines hr h hg
  let φ := (Int.castRingHom ℝ).mapMatrix (m := Fin 2)
  have hReal := congrArg φ hInt
  rw [map_mul, map_mul] at hReal
  have hSL : cuspAtkinSL hr h * cuspLift g = cuspLift g' * cuspAtkinSL hr h := by
    apply Subtype.ext
    change ((Real.sqrt (r : ℝ))⁻¹ • φ (cuspAtkinIntegral r s a b c d)) * φ g.val =
      φ g'.val * ((Real.sqrt (r : ℝ))⁻¹ • φ (cuspAtkinIntegral r s a b c d))
    rw [Matrix.smul_mul, Matrix.mul_smul, hReal]
  refine ⟨g', hg', fun z => ?_⟩
  calc
    _ = (cuspAtkinSL hr h * cuspLift g) • z := by rw [mul_smul, cuspLift_smul]
    _ = (cuspLift g' * cuspAtkinSL hr h) • z := by rw [hSL]
    _ = _ := by rw [mul_smul, cuspLift_smul]
private theorem cuspRealSL_continuous (A : SL(2, ℝ)) : Continuous (fun z : ℍ => A • z) :=
  continuous_const_smul (A : GL (Fin 2) ℝ)
private theorem cuspRealSL_gram_coordinates (A : SL(2, ℝ)) (z : ℍ) (hc : 0 < A 1 0) :
    let ξ := A 1 0 * z.re + A 1 1
    let D := ξ ^ 2 + (A 1 0 * z.im) ^ 2
    z.re = (ξ - A 1 1) / A 1 0 ∧
      (A • z).re = A 0 0 / A 1 0 - ξ / (A 1 0 * D) ∧
      (A • z).im = z.im / D := by
  have hdet : A 0 0 * A 1 1 - A 0 1 * A 1 0 = 1 := by
    simpa only [Matrix.det_fin_two] using Matrix.SpecialLinearGroup.det_coe A
  have hcoords := H1Head.BFI.gramMobius_coordinates (x := z.re) (y := z.im) hc z.im_pos hdet
  have hz : (z.re : ℂ) + (z.im : ℂ) * Complex.I = (z : ℂ) := by
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im]
  have hw : (↑(A • z) : ℂ) =
      ((↑(A 0 0) : ℂ) * (z : ℂ) + (↑(A 0 1) : ℂ)) /
        ((↑(A 1 0) : ℂ) * (z : ℂ) + (↑(A 1 1) : ℂ)) :=
    UpperHalfPlane.coe_specialLinearGroup_apply A z
  dsimp only at hcoords ⊢
  rw [hz, ← hw] at hcoords
  exact hcoords
private theorem cuspC2_bezout {r s : ℕ} {rbar sbar : ℤ}
    (h : (r : ℤ) * rbar + (s : ℤ) * sbar = 1) :
    (r : ℤ) * 1 * rbar - (s : ℤ) * (-sbar) * 1 = 1 := by
  simpa only [mul_one, mul_neg, sub_neg_eq_add] using h
private def cuspC2Atkin {r s : ℕ} (hr : 0 < r) {rbar sbar : ℤ}
    (h : (r : ℤ) * rbar + (s : ℤ) * sbar = 1) : SL(2, ℝ) :=
  cuspAtkinSL hr (cuspC2_bezout h)
private theorem cuspC2Atkin_coe {r s : ℕ} (hr : 0 < r) {rbar sbar : ℤ}
    (h : (r : ℤ) * rbar + (s : ℤ) * sbar = 1) :
    ((cuspC2Atkin hr h : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) =
      !![Real.sqrt (r : ℝ), -(sbar : ℝ) / Real.sqrt (r : ℝ);
        (s : ℝ) * Real.sqrt (r : ℝ), (rbar : ℝ) * Real.sqrt (r : ℝ)] := by
  have hrR : (0 : ℝ) < r := by exact_mod_cast hr
  have hroot := (Real.sqrt_pos.2 hrR).ne'
  have hsq := Real.sq_sqrt hrR.le
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspC2Atkin, cuspAtkinSL, cuspAtkinIntegral, RingHom.mapMatrix_apply]
  all_goals
    generalize Real.sqrt (r : ℝ) = T at hroot hsq ⊢
    try rw [← hsq]
    field_simp [hroot]
end H1Head.Spectrum
end
end
/- H1TwoCuspHorizontal -/
section
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane MeasureTheory Set
open H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private def cuspDilationSL (r : ℕ) (hr : 0 < r) : SL(2, ℝ) :=
  ⟨!![Real.sqrt (r:ℝ),0;0,(Real.sqrt (r:ℝ))⁻¹], by
    rw [Matrix.det_fin_two_of,mul_zero,sub_zero]
    exact mul_inv_cancel₀ (Real.sqrt_pos.2 (by exact_mod_cast hr)).ne'⟩
private theorem cuspC2Atkin_factor {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) :
    cuspC2Atkin hr h = (cuspChangeIntegral h : SL(2, ℝ))*cuspDilationSL r hr := by
  apply Subtype.ext
  rw [cuspC2Atkin_coe,Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_matrix_coe]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  have hsq := Real.sq_sqrt hr'.le
  have hroot := (Real.sqrt_pos.2 hr').ne'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [cuspChangeIntegral,cuspDilationSL,Matrix.mul_apply,Fin.sum_univ_two,div_eq_mul_inv]
  generalize Real.sqrt (r:ℝ) = t at hsq hroot ⊢
  rw [← hsq,pow_two]
  field_simp [hroot]
private def twoCuspRealRepresentative {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : TwoCuspIndex r s) : SL(2, ℝ) :=
  (twoCuspRepresentative h p : SL(2, ℝ)) * cuspC2Atkin hr h
private theorem twoCuspRealRepresentative_eq {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : TwoCuspIndex r s) :
    twoCuspRealRepresentative hr h p = (twoCuspIndexIntegral p : SL(2, ℝ)) * cuspDilationSL r hr := by
  rw [twoCuspRealRepresentative,cuspC2Atkin_factor hr h,← mul_assoc]
  congr 1
  change (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (twoCuspRepresentative h p) *
    (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)) (cuspChangeIntegral h) = _
  rw [← map_mul,twoCuspRepresentative_mul]
private theorem twoCuspRealRepresentative_smul {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : TwoCuspIndex r s) (z : ℍ) :
    twoCuspRealRepresentative hr h p • z = twoCuspRepresentative h p • (cuspC2Atkin hr h • z) := by
  rw [twoCuspRealRepresentative,mul_smul]
  rfl
private theorem twoCuspRealRepresentative_diagonal {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (p : PLift (r = 1)) :
    twoCuspRealRepresentative hr h (Sum.inl p) = 1 := by
  rw [twoCuspRealRepresentative_eq]
  obtain ⟨rfl⟩ := p
  have hu : cuspDilationSL 1 hr = 1 := by
    apply Subtype.ext
    simp [cuspDilationSL,Matrix.one_fin_two]
  change ((1 : SL(2, ℤ)) : SL(2, ℝ)) * cuspDilationSL 1 hr = 1
  rw [hu,mul_one]
  exact (Matrix.SpecialLinearGroup.map (Int.castRingHom ℝ)).map_one
private def twoCuspWidth {r s : ℕ} (c : TwoCuspModulus r s) : ℝ := (c.val:ℝ)*Real.sqrt (r:ℝ)
private theorem twoCuspWidth_one_le {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    1 ≤ twoCuspWidth c := by
  have hc : 1 ≤ (c.val:ℝ) := by exact_mod_cast c.property.1
  have hr : 1 ≤ (r:ℝ) := by exact_mod_cast hr
  have hs : 1 ≤ Real.sqrt (r:ℝ) := Real.sqrt_one ▸ Real.sqrt_le_sqrt hr
  exact one_le_mul_of_one_le_of_one_le hc hs
private theorem twoCuspWidth_pos {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) :
    0 < twoCuspWidth c := zero_lt_one.trans_le (twoCuspWidth_one_le hr c)
private theorem twoCuspRealRepresentative_entries {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (k : ℤ) :
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    A 0 0 = (twoCuspResidueMatrix c v 0 0:ℝ)*Real.sqrt (r:ℝ) ∧
    A 1 0 = twoCuspWidth c ∧
    A 1 1 = ((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*twoCuspWidth c := by
  dsimp only
  rw [twoCuspRealRepresentative_eq]
  let M := twoCuspOrbitIntegral (⟨c,v,k⟩ : TwoCuspOrbit r s)
  let D := cuspDilationSL r hr
  change (((M : SL(2, ℝ))*D : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 0 0 = _ ∧
    (((M : SL(2, ℝ))*D : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 0 = _ ∧
    (((M : SL(2, ℝ))*D : SL(2, ℝ)) : Matrix (Fin 2) (Fin 2) ℝ) 1 1 = _
  simp only [Matrix.SpecialLinearGroup.coe_mul,Matrix.SpecialLinearGroup.coe_matrix_coe,
    Matrix.mul_apply,Fin.sum_univ_two]
  change (M 0 0:ℝ)*Real.sqrt (r:ℝ)+(M 0 1:ℝ)*0 = _ ∧
    (M 1 0:ℝ)*Real.sqrt (r:ℝ)+(M 1 1:ℝ)*0 = _ ∧
    (M 1 0:ℝ)*0+(M 1 1:ℝ)*(Real.sqrt (r:ℝ))⁻¹ = _
  obtain ⟨ha,hc,hd⟩ := twoCuspOrbitIntegral_entries (⟨c,v,k⟩ : TwoCuspOrbit r s)
  change M 0 0 = _ at ha
  change M 1 0 = _ at hc
  change M 1 1 = _ at hd
  refine ⟨by simp only [ha,mul_zero,add_zero], by simp only [hc,mul_zero,add_zero,
    Int.cast_natCast,twoCuspWidth],?_⟩
  simp only [hd,mul_zero,zero_add,Int.cast_mul,Int.cast_add,Int.cast_natCast,twoCuspWidth]
  have hr' : 0 < (r:ℝ) := by exact_mod_cast hr
  let t := Real.sqrt (r:ℝ)
  have hz : t ≠ 0 := (Real.sqrt_pos.2 hr').ne'
  have ht : (r:ℝ)*t⁻¹ = t := by
    calc
      _ = (t*t)*t⁻¹ := by rw [Real.mul_self_sqrt hr'.le]
      _ = _ := by rw [mul_assoc,mul_inv_cancel₀ hz,mul_one]
  change (r:ℝ)*(((v:ZMod c.val).val:ℝ)+(c.val:ℝ)*(k:ℝ))*t⁻¹ =
    ((v:ZMod c.val).val:ℝ)*t+(k:ℝ)*((c.val:ℝ)*t)
  rw [mul_comm (r:ℝ),mul_assoc,ht]
  ring
private def twoCuspOrbitPhase {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (j n : ℤ) : ℂ :=
  poincarePhase n (((v:ZMod c.val).val:ℝ)/(c.val:ℝ)) *
    poincarePhase j ((twoCuspResidueMatrix c v 0 0:ℝ)/(c.val:ℝ))
private theorem poincarePhase_fraction {c : ℕ} [NeZero c] (n a : ℤ) :
    poincarePhase n ((a:ℝ)/(c:ℝ)) = ZMod.stdAddChar ((n:ZMod c)*(a:ZMod c)) := by
  rw [poincarePhase,← Int.cast_mul,ZMod.stdAddChar_coe]
  congr 1
  push_cast
  ring
private theorem twoCuspOrbitPhase_sum {r s : ℕ} (c : TwoCuspModulus r s) (j n : ℤ) :
    (∑ v, twoCuspOrbitPhase c v j n) =
      completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n := by
  rw [← twoCusp_residue_sum c j n]
  apply Finset.sum_congr rfl
  intro v _
  unfold twoCuspOrbitPhase
  rw [← Int.cast_natCast, poincarePhase_fraction, poincarePhase_fraction,
    Int.cast_natCast,ZMod.natCast_zmod_val]
private theorem twoCuspRealRepresentative_phase {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (k j n : ℤ) :
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    poincarePhase n (A 1 1/twoCuspWidth c) * poincarePhase j (A 0 0/twoCuspWidth c) =
      twoCuspOrbitPhase c v j n := by
  dsimp only
  obtain ⟨ha,hc,hd⟩ := twoCuspRealRepresentative_entries hr h c v k
  rw [ha,hd]
  have hs : 0 < Real.sqrt (r:ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hr)
  have hc : 0 < (c.val:ℝ) := by exact_mod_cast c.property.1
  have hA (a : ℝ) : (a*Real.sqrt (r:ℝ))/twoCuspWidth c = a/c.val := by
    unfold twoCuspWidth
    field_simp
  rw [add_div,hA,hA,mul_div_cancel_right₀ _ (twoCuspWidth_pos hr c).ne',poincarePhase_add_integer]
  rfl
private theorem twoCusp_horizontal_integral {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s) (j n : ℤ)
    {F : ℝ → ℂ} (hF : Integrable F) :
    (∑ v : (ZMod c.val)ˣ, ∑' k : ℤ, twoCuspOrbitPhase c v j n *
      ∫ x in Ico (0:ℝ) 1,
        F (twoCuspWidth c*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*twoCuspWidth c)) =
      (twoCuspWidth c)⁻¹ •
        (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ ξ : ℝ, F ξ) := by
  simp_rw [tsum_mul_left,tsum_integral_displacement_band (twoCuspWidth_pos hr c) _ hF]
  rw [← Finset.sum_mul,twoCuspOrbitPhase_sum]
  simp only [Complex.real_smul]
  ring
end
end H1.ShortC2
end
/- H1ABackCuspDomain -/
section
noncomputable section
open Function Matrix CongruenceSubgroup UpperHalfPlane MeasureTheory
open scoped MatrixGroups Pointwise
namespace H1Head.Spectrum
private theorem cuspAction_intertwines_faithful {q : ℕ} {G : Type*}
    [Group G] [MulAction G ℍ] (π : Gamma0 q →* G) (hπ : Surjective π)
    (hπact : ∀ (g : Gamma0 q) (z : ℍ), π g • z = (g : SL(2, ℤ)) • z)
    (F : ℍ → ℍ)
    (hF : ∀ g : SL(2, ℤ), g ∈ Gamma0 q → ∃ k : SL(2, ℤ), k ∈ Gamma0 q ∧
      ∀ z : ℍ, F (g • z) = k • F z) :
    ∀ g : G, ∃ k : G, ∀ z : ℍ, F (g • z) = k • F z := by
  intro g
  obtain ⟨g₀, rfl⟩ := hπ g
  obtain ⟨k, hk, hrel⟩ := hF (g₀ : SL(2, ℤ)) g₀.property
  refine ⟨π ⟨k, hk⟩, fun z => ?_⟩
  rw [hπact, hπact]
  exact hrel z
private theorem cuspAtkin_pullback_invariant {r s : ℕ} (hr : 0 < r) {a b c d : ℤ}
    (h : (r : ℤ) * a * d - (s : ℤ) * b * c = 1)
    {G E : Type*} [Group G] [MulAction G ℍ]
    (π : Gamma0 (r * s) →* G) (hπ : Surjective π)
    (hπact : ∀ (g : Gamma0 (r * s)) (z : ℍ), π g • z = (g : SL(2, ℤ)) • z)
    (f : ℍ → E) (hf : ∀ (g : G) (z : ℍ), f (g • z) = f z)
    (g : G) (z : ℍ) :
    f (cuspAtkinSL hr h • (g • z)) = f (cuspAtkinSL hr h • z) := by
  obtain ⟨k, hk⟩ := cuspAction_intertwines_faithful π hπ hπact
    (fun z : ℍ => cuspAtkinSL hr h • z)
    (fun _ hg => cuspAtkinSL_smul_intertwines hr h hg) g
  rw [hk, hf]
end H1Head.Spectrum
end
end
/- H1ABackCuspPoincareDomain -/
section
noncomputable section
open Matrix CongruenceSubgroup UpperHalfPlane ModularGroup MeasureTheory
open scoped Matrix MatrixGroups Pointwise
namespace H1Head.Spectrum
private def cuspEffectiveGamma0Lift (q : ℕ) : Gamma0 q →* H1.ShortC2.effectiveGamma0 q :=
  (H1.ShortC2.effectiveModularHom.comp (Gamma0 q).subtype).codRestrict
    (H1.ShortC2.effectiveGamma0 q) (fun g => ⟨g, g.property, rfl⟩)
private theorem cuspEffectiveGamma0Lift_surjective (q : ℕ) :
    Function.Surjective (cuspEffectiveGamma0Lift q) := by
  intro g
  obtain ⟨h, hh, hEq⟩ := g.property
  exact ⟨⟨h, hh⟩, Subtype.ext hEq⟩
private theorem cuspEffectiveGamma0Lift_smul (q : ℕ) (g : Gamma0 q) (z : ℍ) :
    cuspEffectiveGamma0Lift q g • z = (g : SL(2, ℤ)) • z := rfl
end H1Head.Spectrum
end
end
/- H1CShortC2PoincareRadial -/
section
namespace H1.ShortC2
private noncomputable def poincareAngular (n : ℤ) : ℂ :=
  (n : ℂ)*(2*(Real.pi : ℂ)*Complex.I)
private noncomputable def poincareRadialMode (n : ℤ) (φ : ℝ → ℂ) (p : ℝ × ℝ) : ℂ :=
  φ ((n.natAbs : ℝ)*p.2) * poincarePhase n p.1 / (Real.sqrt (n.natAbs : ℝ) : ℂ)
private theorem continuous_poincareRadialMode (n : ℤ) {φ : ℝ → ℂ} (hφ : Continuous φ) :
    Continuous (poincareRadialMode n φ) := by
  unfold poincareRadialMode
  exact ((hφ.comp (continuous_const.mul continuous_snd)).mul
    ((continuous_poincarePhase n).comp continuous_fst)).div_const _
end H1.ShortC2
end
/- H1CShortC2PoincareStrip -/
section
open Set MeasureTheory UpperHalfPlane
open scoped ENNReal NNReal
namespace H1.ShortC2
private theorem translationStrip_image_prod :
    Complex.measurableEquivRealProd '' (UpperHalfPlane.coe '' translationStrip) =
      Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ) := by
  ext p
  constructor
  · rintro ⟨_,⟨z,hz,rfl⟩,rfl⟩
    exact ⟨hz,z.im_pos⟩
  · intro hp
    let z : ℍ := ⟨⟨p.1,p.2⟩,hp.2⟩
    exact ⟨z,⟨z,hp.1,rfl⟩,rfl⟩
private theorem measurePreserving_upperHalfPlane_coe :
    MeasurePreserving UpperHalfPlane.coe (volume.comap UpperHalfPlane.coe)
      (volume.restrict (range UpperHalfPlane.coe)) := by
  exact ⟨measurable_coe, by rw [measurableEmbedding_coe.map_comap]⟩
private theorem integral_translationStrip_cancel_density (F : ℝ × ℝ → ℂ) :
    (∫ z in translationStrip, ((z.im ^ 2 : ℝ) : ℂ) * F (z.re,z.im)) =
      ∫ p in Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ), F p ∂((volume : Measure ℝ).prod volume) := by
  have hD : Measurable (fun z : ℍ => (1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) := by
    refine (measurable_const.div ?_).pow_const _
    exact (continuous_im.subtype_mk _).measurable
  calc
    _ = ∫ z in translationStrip, F (z.re,z.im) ∂(volume.comap UpperHalfPlane.coe) := by
      rw [UpperHalfPlane.volume_def,
        setIntegral_withDensity_eq_setIntegral_smul hD _ measurable_translationStrip]
      apply setIntegral_congr_fun measurable_translationStrip
      intro z _
      have hY : ((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ) : ℂ) *
          ((z.im^2 : ℝ) : ℂ) = 1 := by
        rw [← Complex.ofReal_mul, ← Complex.ofReal_one]
        congr 1
        simp only [NNReal.coe_pow, NNReal.coe_div, NNReal.coe_one, NNReal.coe_mk]
        field_simp [z.im_ne_zero]
      change (((↑((1 / NNReal.mk z.im z.im_pos.le : ℝ≥0)^2) : ℝ)) •
        (((z.im^2 : ℝ) : ℂ)*F (z.re,z.im))) = _
      rw [Complex.real_smul, ← mul_assoc, hY, one_mul]
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip,
        F (Complex.measurableEquivRealProd w) ∂(volume.restrict (range UpperHalfPlane.coe)) :=
      (measurePreserving_upperHalfPlane_coe.setIntegral_image_emb measurableEmbedding_coe
        (fun w => F (Complex.measurableEquivRealProd w)) translationStrip).symm
    _ = ∫ w in UpperHalfPlane.coe '' translationStrip, F (Complex.measurableEquivRealProd w) := by
      rw [Measure.restrict_restrict']
      · rw [inter_eq_self_of_subset_left (image_subset_range _ _)]
      · exact measurableEmbedding_coe.measurableSet_range
    _ = _ := by
      rw [← translationStrip_image_prod, ← Measure.volume_eq_prod]
      exact (Complex.volume_preserving_equiv_real_prod.setIntegral_image_emb
        Complex.measurableEquivRealProd.measurableEmbedding F _).symm
end H1.ShortC2
end
/- H1CShortC2PoincareEnergy -/
section
open Matrix UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
private noncomputable def poincareEnergy (z : ℍ) (A B : ℂ →L[ℝ] ℂ) : ℂ :=
  ((z.im ^ 2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I))
private theorem realLinear_apply_complex (A : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w = (w.re : ℂ) * A 1 + (w.im : ℂ) * A Complex.I := by
  calc
    A w = A (w.re • (1 : ℂ) + w.im • Complex.I) := by
      apply congrArg A
      apply Complex.ext <;> simp [Complex.real_smul]
    _ = _ := by rw [map_add, map_smul, map_smul, Complex.real_smul, Complex.real_smul]
private theorem complexDirectional_rotation (A B : ℂ →L[ℝ] ℂ) (w : ℂ) :
    A w * conj (B w) + A (w*Complex.I) * conj (B (w*Complex.I)) =
      ((‖w‖^2 : ℝ) : ℂ) * (A 1 * conj (B 1) + A Complex.I * conj (B Complex.I)) := by
  rw [realLinear_apply_complex A w, realLinear_apply_complex B w,
    realLinear_apply_complex A (w*Complex.I), realLinear_apply_complex B (w*Complex.I),
    ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
    zero_sub, zero_add, add_zero, Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_neg,
    map_add, map_mul, map_neg, Complex.conj_ofReal]
  ring
private theorem positive_moebiusDerivative_apply {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) (w : ℂ) :
    UpperHalfPlane.smulFDeriv g z w = (g.det.val / UpperHalfPlane.denom g z ^ 2)*w := by
  have h : 0 < g.val.det := hg
  simp [UpperHalfPlane.smulFDeriv, UpperHalfPlane.σ, h, mul_comm]
private theorem positive_moebiusDerivative_height {g : GL (Fin 2) ℝ}
    (hg : 0 < g.det.val) (z : ℍ) :
    z.im * ‖(g.det.val : ℂ) / UpperHalfPlane.denom g z ^ 2‖ = (g • z).im := by
  rw [norm_div, norm_pow, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hg,
    UpperHalfPlane.im_smul_eq_div_normSq, abs_of_pos hg, Complex.normSq_eq_norm_sq]
  ring
private theorem poincareEnergy_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) (A B : ℂ →L[ℝ] ℂ) :
    poincareEnergy z (A ∘L UpperHalfPlane.smulFDeriv g z)
      (B ∘L UpperHalfPlane.smulFDeriv g z) = poincareEnergy (g • z) A B := by
  unfold poincareEnergy
  simp only [ContinuousLinearMap.comp_apply, positive_moebiusDerivative_apply hg,
    mul_one, complexDirectional_rotation]
  rw [← mul_assoc, ← Complex.ofReal_mul, ← mul_pow, positive_moebiusDerivative_height hg z]
private theorem poincareEnergy_comp_moebius {g : GL (Fin 2) ℝ} (hg : 0 < g.det.val)
    (z : ℍ) {F G : ℂ → ℂ}
    (hF : DifferentiableAt ℝ F (g • z : ℍ)) (hG : DifferentiableAt ℝ G (g • z : ℍ)) :
    poincareEnergy z
      (fderiv ℝ (fun w : ℂ => F (g • UpperHalfPlane.ofComplex w : ℍ)) z)
      (fderiv ℝ (fun w : ℂ => G (g • UpperHalfPlane.ofComplex w : ℍ)) z) =
        poincareEnergy (g • z) (fderiv ℝ F (g • z : ℍ)) (fderiv ℝ G (g • z : ℍ)) := by
  let W (w : ℂ) := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
  have hD : HasFDerivAt W (UpperHalfPlane.smulFDeriv g z) (z : ℂ) :=
    (UpperHalfPlane.hasStrictFDerivAt_smul g z).hasFDerivAt
  have hFw : HasFDerivAt F (fderiv ℝ F (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hF.hasFDerivAt
  have hGw : HasFDerivAt G (fderiv ℝ G (g • z : ℍ)) (W (z : ℂ)) := by
    simpa [W] using hG.hasFDerivAt
  change poincareEnergy z (fderiv ℝ (F ∘ W) (z : ℂ)) (fderiv ℝ (G ∘ W) (z : ℂ)) = _
  rw [(hFw.comp (z : ℂ) hD).fderiv, (hGw.comp (z : ℂ) hD).fderiv]
  exact poincareEnergy_moebius hg z _ _
end H1.ShortC2
end
/- H1CShortC2PoincareLocal -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped MatrixGroups Topology
namespace H1.ShortC2
private theorem gamma0CuspIndex_eq_of_bottom_row {q : ℕ} {i j : Gamma0CuspIndex q}
    {A B : SL(2, ℤ)}
    (hA : effectiveModularHom A =
      ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup))
    (hB : effectiveModularHom B =
      ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup))
    (hrow : A 1 = B 1) : i = j := by
  obtain ⟨m, hm⟩ := same_bottom_row_iff.1 hrow
  let h : translationSubgroup q :=
    (effectiveTranslation q).rangeRestrict (Multiplicative.ofAdd m)
  have he : poincareCosetRep (translationSubgroup q) i =
      (h : effectiveGamma0 q)*poincareCosetRep (translationSubgroup q) j := by
    apply Subtype.ext
    change ((poincareCosetRep (translationSubgroup q) i : effectiveGamma0 q) : EffectiveModularGroup) =
      effectiveModularHom (T^m) *
        ((poincareCosetRep (translationSubgroup q) j : effectiveGamma0 q) : EffectiveModularGroup)
    rw [← hA, ← hB, hm, map_mul]
  have hi : QuotientGroup.mk (poincareCosetRep (translationSubgroup q) i)⁻¹ = i := by
    simpa using poincareCosetRep_index (translationSubgroup q) 1 i
  have hj := poincareCosetRep_index (translationSubgroup q) h j
  rw [← he] at hj
  exact hi.symm.trans hj
private theorem gamma0Poincare_uniform_local_overlap (q : ℕ) {lo L U R : ℝ}
    (hlo : 0 < lo) (hL : 0 < L) (ψ : ℍ → ℂ)
    (hSupport : ∀ z, ψ z ≠ 0 → lo ≤ z.im) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ z : ℍ,
      (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) →
      ∀ i ∉ s, ψ (poincareCosetRep (translationSubgroup q) i • z) = 0 := by
  classical
  let r := poincareCosetRep (translationSubgroup q)
  let Visible := {i : Gamma0CuspIndex q // ∃ z : ℍ,
    (L ≤ z.im ∧ z.im ≤ U ∧ |z.re| ≤ R) ∧ ψ (r i • z) ≠ 0}
  have hlift (i : Visible) := effectiveGamma0_positiveLift (r i.val)
  choose A hA hpos hact using hlift
  let l := min L lo
  have hl : 0 < l := lt_min hL hlo
  let B := Real.sqrt (U/l)
  let C := B/l
  let D := B+C*R
  let box : Set (ℤ × ℤ) := Icc 0 ⌈C⌉ ×ˢ Icc (-⌈D⌉) ⌈D⌉
  have hFin : box.Finite := (Set.finite_Icc _ _).prod (Set.finite_Icc _ _)
  have hmem (i : Visible) : (A i 1 0, A i 1 1) ∈ box := by
    obtain ⟨z, hz, hψ⟩ := i.property
    have hsmul : A i • z = r i.val • z := by
      rw [← effectiveModular_smul, hact] <;> rfl
    have hg := bottom_row_height_bounds (A i) z hl ((min_le_left _ _).trans hz.1) hz.2.1
      (by rw [hsmul]; exact (min_le_right _ _).trans (hSupport _ hψ))
    have hc0 : 0 ≤ A i 1 0 := (hpos i).elim (fun h => h.le) (fun h => h.1.ge)
    have hd : |(A i 1 1 : ℝ)| ≤ D := by
      have hR := (abs_nonneg z.re).trans hz.2.2
      calc
        _ = |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ) - (A i 1 0 : ℝ)*z.re| := by ring_nf
        _ ≤ |(A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)| + |(A i 1 0 : ℝ)*z.re| := by
          simpa using abs_sub_le ((A i 1 0 : ℝ)*z.re+(A i 1 1 : ℝ)) 0
            ((A i 1 0 : ℝ)*z.re)
        _ ≤ B+C*R := by
          rw [abs_mul]
          exact add_le_add hg.2 (mul_le_mul hg.1 hz.2.2 (abs_nonneg _) (by positivity))
    have hc : (A i 1 0 : ℝ) ≤ (⌈C⌉ : ℝ) :=
      (le_abs_self _).trans (hg.1.trans (Int.le_ceil _))
    have hD : -(⌈D⌉ : ℝ) ≤ (A i 1 1 : ℝ) ∧ (A i 1 1 : ℝ) ≤ (⌈D⌉ : ℝ) :=
      abs_le.mp (hd.trans (Int.le_ceil _))
    exact ⟨⟨hc0, by exact_mod_cast hc⟩, ⟨by exact_mod_cast hD.1, by exact_mod_cast hD.2⟩⟩
  let row (i : Visible) : box := ⟨(A i 1 0, A i 1 1), hmem i⟩
  have hInj : Injective row := by
    intro i j e
    apply Subtype.ext
    apply gamma0CuspIndex_eq_of_bottom_row (hact i) (hact j)
    funext k
    fin_cases k
    · exact congrArg (fun p : box => p.val.1) e
    · exact congrArg (fun p : box => p.val.2) e
  letI : Finite box := hFin
  letI : Finite Visible := Finite.of_injective row hInj
  letI inst : Fintype Visible := Fintype.ofFinite Visible
  refine ⟨(@Finset.univ Visible inst).map ⟨Subtype.val, Subtype.val_injective⟩, fun z hz i hi => ?_⟩
  by_contra hψ
  exact hi (Finset.mem_map.2 ⟨(⟨i,z,hz,hψ⟩ : Visible), Finset.mem_univ _, rfl⟩)
private theorem gamma0Poincare_eventually_zero_outside (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z, ∀ i ∉ s,
      ψ (poincareCosetRep (translationSubgroup q) i • w) = 0 := by
  obtain ⟨s,hs⟩ := gamma0Poincare_uniform_local_overlap q hlo
    (div_pos z.im_pos (by norm_num : (0:ℝ)<2)) (U := z.im+1) (R := |z.re|+1) ψ hψ
  let O : Set ℍ := {w | z.im/2 < w.im ∧ w.im < z.im+1 ∧ |w.re| < |z.re|+1}
  have hO : IsOpen O := (isOpen_lt continuous_const continuous_im).inter
    ((isOpen_lt continuous_im continuous_const).inter (isOpen_lt continuous_re.abs continuous_const))
  have hz : z ∈ O := ⟨by linarith [z.im_pos], by linarith, by linarith⟩
  have hN : ∀ᶠ w in 𝓝 z, w ∈ O := hO.mem_nhds hz
  refine ⟨s, hN.mono fun w hw => ?_⟩
  change w ∈ O at hw
  exact hs w ⟨hw.1.le, hw.2.1.le, hw.2.2.le⟩
private theorem gamma0PoincareSeries_eventually_eq_finset_sum (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    (ψ : ℍ → ℂ) (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im) (z : ℍ) :
    ∃ s : Finset (Gamma0CuspIndex q), ∀ᶠ w in 𝓝 z,
      gamma0PoincareSeries q ψ w = ∑ i ∈ s, ψ (poincareCosetRep (translationSubgroup q) i • w) := by
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  exact ⟨s, hs.mono fun w hw => tsum_eq_sum hw⟩
end H1.ShortC2
end
/- H1CShortC2PoincareEnergyUnfold -/
section
open Filter Function MeasureTheory Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
private noncomputable def poincareDifferential (F : ℍ → ℂ) (z : ℍ) : ℂ →L[ℝ] ℂ :=
  fderiv ℝ (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)
private noncomputable def poincareEnergyDensity (F G : ℍ → ℂ) (z : ℍ) : ℂ :=
  poincareEnergy z (poincareDifferential F z) (poincareDifferential G z)
private theorem effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q) :
    ∃ A : GL (Fin 2) ℝ, 0 < A.det.val ∧ ∀ z : ℍ, A • z = g • z := by
  obtain ⟨A,_,_,hA⟩ := effectiveGamma0_positiveLift g
  refine ⟨(A : GL (Fin 2) ℝ), ?_, fun z => ?_⟩
  · have hd : (A : GL (Fin 2) ℝ).det = 1 := SpecialLinearGroup.det_mapGL A
    rw [hd]
    norm_num
  · change A • z = g • z
    rw [← effectiveModular_smul, hA]
    rfl
private theorem differentiableAt_effectiveGamma0_pullback {q : ℕ} (g : effectiveGamma0 q)
    (ψ : ℍ → ℂ) (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ)) :
    DifferentiableAt ℝ (fun w : ℂ => ψ (g • UpperHalfPlane.ofComplex w)) (z : ℂ) := by
  obtain ⟨A,_,hA⟩ := effectiveGamma0_pullback g
  have hs := (UpperHalfPlane.hasStrictFDerivAt_smul A z).hasFDerivAt.differentiableAt
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex)
      ((A • UpperHalfPlane.ofComplex (z : ℂ) : ℍ) : ℂ) := by simpa [hA] using hψ
  simpa only [Function.comp_def, UpperHalfPlane.ofComplex_apply, hA] using
    hψ'.comp (z : ℂ) hs
private theorem poincareEnergyDensity_pullback_invariant {q : ℕ} (g : effectiveGamma0 q)
    {ψ Φ : ℍ → ℂ} (z : ℍ)
    (hψ : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hΦ : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((g • z : ℍ) : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ w, Φ (h • w) = Φ w) :
    poincareEnergyDensity (fun w => ψ (g • w)) Φ z = poincareEnergyDensity ψ Φ (g • z) := by
  obtain ⟨A,hA,hact⟩ := effectiveGamma0_pullback g
  have hψ' : DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hψ
  have hΦ' : DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) ((A • z : ℍ) : ℂ) := by
    simpa only [hact] using hΦ
  simpa only [poincareEnergyDensity, poincareDifferential, Function.comp_def,
    UpperHalfPlane.ofComplex_apply, hact, hInvΦ] using
    poincareEnergy_comp_moebius hA z hψ' hΦ'
private theorem poincareEnergy_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℂ →L[ℝ] ℂ) (G : ℂ →L[ℝ] ℂ) (z : ℍ) :
    poincareEnergy z (∑ i ∈ s, F i) G = ∑ i ∈ s, poincareEnergy z (F i) G := by
  simp only [poincareEnergy, _root_.sum_apply, Finset.sum_mul,
    ← Finset.sum_add_distrib, Finset.mul_sum]
private theorem gamma0PoincareEnergy_density_eq_series {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z) (z : ℍ) :
    poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z =
      gamma0PoincareSeries q (poincareEnergyDensity ψ Φ) z := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0Poincare_eventually_zero_outside q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have hLoc : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), ∀ i ∉ s, f i w = 0 := by
    have ht := hC.tendsto
    rw [UpperHalfPlane.ofComplex_apply] at ht
    exact ht.eventually hs
  have hD (i : Gamma0CuspIndex q) : DifferentiableAt ℝ (f i) (z : ℂ) :=
    differentiableAt_effectiveGamma0_pullback (r i) ψ z (hDiffψ (r i • z))
  have hfderiv : poincareDifferential (gamma0PoincareSeries q ψ) z =
      ∑ i ∈ s, fderiv ℝ (f i) (z : ℂ) := by
    have hsum := HasFDerivAt.fun_sum (u := s) (fun i _ => (hD i).hasFDerivAt)
    unfold poincareDifferential
    refine (hsum.congr_of_eventuallyEq (hLoc.mono fun w hw => ?_)).fderiv
    exact tsum_eq_sum hw
  have hterm (i : Gamma0CuspIndex q) :
      poincareEnergy z (fderiv ℝ (f i) (z : ℂ)) (poincareDifferential Φ z) =
        poincareEnergyDensity ψ Φ (r i • z) :=
    poincareEnergyDensity_pullback_invariant (r i) z
      (hDiffψ (r i • z)) (hDiffΦ (r i • z)) hInvΦ
  have hzero (i : Gamma0CuspIndex q) (hi : i ∉ s) :
      poincareEnergyDensity ψ Φ (r i • z) = 0 := by
    have hconst := hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)
    have hdi := (hconst.congr_of_eventuallyEq (hLoc.mono fun w hw => hw i hi)).fderiv
    rw [← hterm i, hdi]
    simp [poincareEnergy]
  unfold poincareEnergyDensity
  change poincareEnergy z (poincareDifferential (gamma0PoincareSeries q ψ) z)
    (poincareDifferential Φ z) = _
  rw [hfderiv, poincareEnergy_finset_sum]
  change _ = ∑' i, poincareEnergyDensity ψ Φ (r i • z)
  rw [tsum_eq_sum hzero]
  exact Finset.sum_congr rfl fun i _ => hterm i
private theorem gamma0PoincareEnergy_integrableOn {q : ℕ} {lo : ℝ} (hlo : 0 < lo)
    {ψ Φ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hDiffψ : ∀ z : ℍ, DifferentiableAt ℝ (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hDiffΦ : ∀ z : ℍ, DifferentiableAt ℝ (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInvψ : ∀ h : translationSubgroup q, ∀ z, ψ (h • z) = ψ z)
    (hInvΦ : ∀ h : effectiveGamma0 q, ∀ z, Φ (h • z) = Φ z)
    (hMeas : Measurable (poincareEnergyDensity ψ Φ))
    (hMeasGlobal : Measurable (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ))
    (hInt : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume) :
    IntegrableOn (poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ) (gamma0PoincareDomain q) volume := by
  let r := poincareCosetRep (translationSubgroup q)
  let E := poincareEnergyDensity ψ Φ
  have hInv (h : translationSubgroup q) (z : ℍ) : ‖E (h • z)‖ₑ = ‖E z‖ₑ := by
    change ‖poincareEnergyDensity ψ Φ ((h : effectiveGamma0 q) • z)‖ₑ =
      ‖poincareEnergyDensity ψ Φ z‖ₑ
    rw [← poincareEnergyDensity_pullback_invariant (h : effectiveGamma0 q) z
      (hDiffψ _) (hDiffΦ _) hInvΦ]
    rw [show (fun w : ℍ => ψ ((h : effectiveGamma0 q) • w)) = ψ from funext (hInvψ h)]
  have hm (i : Gamma0CuspIndex q) : AEMeasurable (fun z => ‖E (r i • z)‖ₑ)
      (volume.restrict (gamma0PoincareDomain q)) :=
    ((hMeas.comp (measurable_const_smul _)).enorm).aemeasurable
  refine ⟨hMeasGlobal.aestronglyMeasurable, ?_⟩
  change (∫⁻ z in gamma0PoincareDomain q, ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ) < ⊤
  calc
    _ ≤ ∫⁻ z in gamma0PoincareDomain q, ∑' i, ‖E (r i • z)‖ₑ := by
      apply lintegral_mono
      intro z
      change ‖poincareEnergyDensity (gamma0PoincareSeries q ψ) Φ z‖ₑ ≤ ∑' i, ‖E (r i • z)‖ₑ
      rw [gamma0PoincareEnergy_density_eq_series hlo hψ hDiffψ hDiffΦ hInvΦ]
      exact enorm_tsum_le_tsum_enorm
    _ = ∑' i, ∫⁻ z in gamma0PoincareDomain q, ‖E (r i • z)‖ₑ := lintegral_tsum hm
    _ = ∫⁻ z in translationStrip, ‖E z‖ₑ :=
      (poincare_lintegral_unfold (translationSubgroup q) r (gamma0PoincareDomain_isFundamentalDomain q)
        (translationStrip_isFundamentalDomain q) (poincareCosetRep_bijective _) (fun z => ‖E z‖ₑ) hInv).symm
    _ < ⊤ := hInt.hasFiniteIntegral
end H1.ShortC2
end
/- H1CShortC2PoincareRadialWeak -/
section
open Filter Function Matrix ModularGroup MeasureTheory Set UpperHalfPlane
open scoped Topology ComplexConjugate MatrixGroups
namespace H1.ShortC2
private noncomputable def poincareRadialHalfPlane (n : ℤ) (φ : ℝ → ℂ) (z : ℍ) : ℂ :=
  poincareRadialMode n φ (z.re,z.im)
private theorem radialHalfPlane_translation (q : ℕ) (n : ℤ) (φ : ℝ → ℂ)
    (h : translationSubgroup q) (z : ℍ) :
    poincareRadialHalfPlane n φ (h • z) = poincareRadialHalfPlane n φ z := by
  obtain ⟨k,rfl⟩ := (effectiveTranslation q).rangeRestrict_surjective h
  change poincareRadialHalfPlane n φ (T ^ k.toAdd • z) = _
  simp only [poincareRadialHalfPlane,poincareRadialMode,ModularGroup.re_T_zpow_smul,
    ModularGroup.im_T_zpow_smul,poincarePhase_add_integer]
end H1.ShortC2
end
/- H1CShortC2PoincareSmooth -/
section
open Filter Function Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open scoped Topology MatrixGroups
namespace H1.ShortC2
private theorem gamma0PoincareSeries_contDiffAt (q : ℕ) {lo : ℝ} (hlo : 0 < lo)
    {ψ : ℍ → ℂ} (hψ : ∀ z, ψ z ≠ 0 → lo ≤ z.im)
    (hSmooth : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (z : ℍ) :
    ContDiffAt ℝ 1 ((gamma0PoincareSeries q ψ) ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let r := poincareCosetRep (translationSubgroup q)
  let f (i : Gamma0CuspIndex q) (w : ℂ) := ψ (r i • UpperHalfPlane.ofComplex w)
  obtain ⟨s,hs⟩ := gamma0PoincareSeries_eventually_eq_finset_sum q hlo ψ hψ z
  have hC : ContinuousAt (fun w : ℂ => UpperHalfPlane.ofComplex w) (z : ℂ) :=
    UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z,Set.mem_univ z,rfl⟩)
  have ht := hC.tendsto
  rw [UpperHalfPlane.ofComplex_apply] at ht
  have hS (i : Gamma0CuspIndex q) : ContDiffAt ℝ 1 (f i) (z : ℂ) := by
    obtain ⟨M,_,_,hAct⟩ := effectiveGamma0_positiveLift (r i)
    let g : GL (Fin 2) ℝ := (M : GL (Fin 2) ℝ)
    have hd : g.det = 1 := SpecialLinearGroup.det_mapGL M
    have hg : 0 < g.det.val := by rw [hd]; norm_num
    have hG (w : ℍ) : g • w = r i • w := by
      change M • w = r i • w
      rw [← effectiveModular_smul, hAct] <;> rfl
    let W (w : ℂ) : ℂ := ((g • UpperHalfPlane.ofComplex w : ℍ) : ℂ)
    have hW : ContDiffAt ℂ 1 W (z : ℂ) :=
      (UpperHalfPlane.analyticAt_smul hg z).contDiffAt
    have hW' : ContDiffAt ℝ 1 W (z : ℂ) := hW.restrict_scalars ℝ
    have hψ' : ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (W (z : ℂ)) := by
      simpa only [W, UpperHalfPlane.ofComplex_apply, hG] using hSmooth (r i • z)
    simpa only [f, W, Function.comp_def, UpperHalfPlane.ofComplex_apply, hG] using
      hψ'.comp (z : ℂ) hW'
  apply (ContDiffAt.sum (s := s) (fun i _ => hS i)).congr_of_eventuallyEq
  exact ht.eventually hs
end H1.ShortC2
end
/- H1S1PoincareWeak -/
section
open Filter Function Matrix MeasureTheory ModularGroup Set UpperHalfPlane
open scoped ComplexConjugate MatrixGroups Topology
namespace H1.ShortC2
private noncomputable def rectPoint (p : ℝ × ℝ) : ℍ :=
  UpperHalfPlane.ofComplex ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I)
private theorem rectPoint_coords (p : ℝ × ℝ) (hp : 0 < p.2) :
    (rectPoint p).re = p.1 ∧ (rectPoint p).im = p.2 := by
  have h : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by simpa using hp
  simp [rectPoint, UpperHalfPlane.ofComplex_apply_of_im_pos h]
private theorem rectPoint_re_im (z : ℍ) : rectPoint (z.re, z.im) = z := by
  obtain ⟨hr, hi⟩ := rectPoint_coords (z.re,z.im) z.im_pos
  apply UpperHalfPlane.coe_injective
  exact Complex.ext hr hi
private theorem continuousOn_rectPoint {a b : ℝ} (ha : 0 < a) :
    ContinuousOn rectPoint (Icc (0:ℝ) 1 ×ˢ Icc a b) := by
  apply UpperHalfPlane.ofComplex.continuousOn.comp
  · exact (Complex.continuous_ofReal.comp continuous_fst |>.add
      ((Complex.continuous_ofReal.comp continuous_snd).mul continuous_const)).continuousOn
  · intro p hp
    have hp' : 0 < ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I).im := by
      simpa using ha.trans_le hp.2.1
    exact ⟨⟨_,hp'⟩, mem_univ _, rfl⟩
private theorem integrableOn_translationStrip_of_compact_height {E : Type*} [NormedAddCommGroup E] {F : ℍ → E}
    (hF : Continuous F) {a b : ℝ} (ha : 0 < a)
    (hZero : ∀ z : ℍ, z.im ∉ Icc a b → F z = 0) :
    IntegrableOn F translationStrip volume := by
  let rect := Icc (0:ℝ) 1 ×ˢ Icc a b
  have hcompact : IsCompact (rectPoint '' rect) :=
    (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (continuousOn_rectPoint ha)
  have hfirst : IntegrableOn F (translationStrip ∩ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (hF.continuousOn.integrableOn_compact hcompact).mono_set ?_
    intro z hz
    exact ⟨(z.re,z.im), ⟨⟨hz.1.1,hz.1.2.le⟩,hz.2⟩, rectPoint_re_im z⟩
  have hrest : IntegrableOn F (translationStrip \ {z : ℍ | z.im ∈ Icc a b}) volume := by
    refine (show IntegrableOn (0 : ℍ → E) _ volume from integrable_zero _ _ _).congr_fun ?_
      (measurable_translationStrip.diff (continuous_im.measurable measurableSet_Icc))
    intro z hz
    exact (hZero z hz.2).symm
  exact (hfirst.union hrest).mono_set fun z hz =>
    if h : z.im ∈ Icc a b then Or.inl ⟨hz,h⟩ else Or.inr ⟨hz,h⟩
private theorem continuous_of_upperHalfPlane_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous F := by
  have heq : (fun z : ℍ => (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) = F := by
    funext z
    simp
  rw [← heq]
  exact continuous_iff_continuousAt.mpr fun z =>
    (hF z).continuousAt.comp UpperHalfPlane.continuous_coe.continuousAt
private theorem continuous_poincareDifferential_of_chart {F : ℍ → ℂ}
    (hF : ∀ z : ℍ, ContDiffAt ℝ 1 (F ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareDifferential F) := by
  refine continuous_iff_continuousAt.mpr fun z => ?_
  exact ((hF z).continuousAt_fderiv (by norm_num)).comp UpperHalfPlane.continuous_coe.continuousAt
end H1.ShortC2
end
/- H1S1SameCuspFiniteGram -/
section
open Filter Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open scoped ComplexConjugate MatrixGroups
namespace H1.ShortC2
noncomputable section
private def sameCuspTranslates (R : ℝ) : Finset ℤ :=
  Finset.Icc (-⌈R+2⌉) ⌈R+2⌉
end
end H1.ShortC2
end
/- H1TwoCuspFiniteGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private def twoCuspModuli (r s C : ℕ) : Finset (TwoCuspModulus r s) := by
  classical
  let t := (Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)
  let e (c : t) : TwoCuspModulus r s :=
    ⟨c.val, (Finset.mem_Icc.mp (Finset.mem_filter.mp c.property).1).1,
      (Finset.mem_filter.mp c.property).2⟩
  exact t.attach.map ⟨e, fun _ _ h => Subtype.ext (congrArg (fun c : TwoCuspModulus r s => c.val) h)⟩
@[simp]
private theorem mem_twoCuspModuli {r s C : ℕ} (c : TwoCuspModulus r s) :
    c ∈ twoCuspModuli r s C ↔ c.val ≤ C := by
  classical
  unfold twoCuspModuli
  rw [Finset.mem_map]
  constructor
  · rintro ⟨c',_,he⟩
    have hc := (Finset.mem_Icc.mp (Finset.mem_filter.mp c'.property).1).2
    exact (congrArg Subtype.val he) ▸ hc
  · intro hc
    let c' : ((Finset.Icc 1 C).filter (fun c => s ∣ c ∧ r.Coprime c)) :=
      ⟨c.val,Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr ⟨c.property.1,hc⟩,c.property.2⟩⟩
    exact ⟨c',Finset.mem_attach _ _,Subtype.ext rfl⟩
private theorem mem_twoCuspTranslates {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s)
    (v : (ZMod c.val)ˣ) {k : ℤ} {x R : ℝ} (hx : x ∈ Icc (0:ℝ) 1)
    (hR : |twoCuspWidth c*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*twoCuspWidth c| ≤ R) :
    k ∈ sameCuspTranslates R := by
  let C := twoCuspWidth c
  let a := C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)
  have hC := twoCuspWidth_pos hr c
  have hd : ((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ) ≤ C := by
    apply mul_le_mul_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact_mod_cast (ZMod.val_lt (v:ZMod c.val)).le
  have ha₀ : 0 ≤ a := add_nonneg (mul_nonneg hC.le hx.1) (by positivity)
  have ha : a ≤ 2*C := by
    dsimp only [a]
    linarith [mul_le_mul_of_nonneg_left hx.2 hC.le]
  have hR₀ := (abs_nonneg _).trans hR
  have hk : |(k:ℝ)| ≤ R+2 := by
    apply (mul_le_mul_iff_right₀ hC).mp
    calc
      _ = |(a+(k:ℝ)*C)-a| := by
        rw [add_sub_cancel_left,abs_mul,abs_of_pos hC,mul_comm]
      _ ≤ |a+(k:ℝ)*C|+|a| := abs_sub _ _
      _ ≤ R+2*C := add_le_add hR (by rwa [abs_of_nonneg ha₀])
      _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_left (twoCuspWidth_one_le hr c) hR₀]
  have hk' : |(k:ℝ)| ≤ (⌈R+2⌉:ℤ) := hk.trans (Int.le_ceil _)
  rw [← Int.cast_abs] at hk'
  exact Finset.mem_Icc.mpr (abs_le.mp (by exact_mod_cast hk' : |k| ≤ ⌈R+2⌉))
private theorem twoCusp_height_bounds (A : SL(2, ℝ)) (z : ℍ) (hc : 0 < A 1 0)
    {lo hi : ℝ} (hlo : 0 < lo) (hy : z.im ∈ Icc lo hi) (hA : lo ≤ (A • z).im) :
    A 1 0 ≤ Real.sqrt (hi/lo)/lo ∧
      |A 1 0*z.re+A 1 1| ≤ Real.sqrt (hi/lo) := by
  let C := A 1 0
  let ξ := C*z.re+A 1 1
  let D := ξ^2+(C*z.im)^2
  have hspec : (A • z).im = z.im/D := (cuspRealSL_gram_coordinates A z hc).2.2
  have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hc z.im_pos))
  have hd : D ≤ hi/lo := by
    apply (le_div_iff₀ hlo).2
    rw [hspec] at hA
    exact (by simpa only [mul_comm] using (le_div_iff₀ hD).1 hA : D*lo ≤ z.im).trans hy.2
  have hξ := Real.sqrt_le_sqrt ((le_add_of_nonneg_right (sq_nonneg (C*z.im))).trans hd)
  have hCy := Real.sqrt_le_sqrt ((le_add_of_nonneg_left (sq_nonneg ξ)).trans hd)
  rw [Real.sqrt_sq_eq_abs] at hξ
  rw [Real.sqrt_sq (mul_pos hc z.im_pos).le] at hCy
  exact ⟨(le_div_iff₀ hlo).2 ((mul_le_mul_of_nonneg_left hy.1 hc.le).trans hCy),hξ⟩
private theorem gamma0PoincareSeries_forward_invariant {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {Φ : ℍ → ℂ}
    (hΦ : ∀ k : translationSubgroup (r*s), ∀ z, Φ (k • z) = Φ z) :
    ∀ (g : effectiveGamma0 (r*s)) z,
      gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • (g • z)) =
        gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z) := by
  have hdet : (r:ℤ)*1*rb-(s:ℤ)*(-sb)*1 = 1 := by
    simpa only [mul_one,mul_neg,sub_neg_eq_add] using h
  exact cuspAtkin_pullback_invariant hr hdet (cuspEffectiveGamma0Lift (r*s))
    (cuspEffectiveGamma0Lift_surjective _) (cuspEffectiveGamma0Lift_smul _) _
    (gamma0PoincareSeries_invariant _ Φ hΦ)
private theorem twoCusp_finite_gram {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {ψ Φ : ℍ → ℂ} {lo hi : ℝ} (hlo : 0 < lo)
    (hψ : Continuous ψ) (hΦ : Continuous Φ)
    (hInvψ : ∀ g : translationSubgroup (r*s), ∀ z, ψ (g • z) = ψ z)
    (hInvΦ : ∀ g : translationSubgroup (r*s), ∀ z, Φ (g • z) = Φ z)
    (hsψ : ∀ z, ψ z ≠ 0 → z.im ∈ Icc lo hi)
    (hsΦ : ∀ z, Φ z ≠ 0 → z.im ∈ Icc lo hi) :
    let R := Real.sqrt (hi/lo)
    let C := ⌊R/lo⌋₊
    (∫ z in gamma0PoincareDomain (r*s), gamma0PoincareSeries (r*s) ψ z *
      conj (gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z))) =
      (if r = 1 then ∫ z in translationStrip, ψ z * conj (Φ z) else 0) +
      ∑ c ∈ twoCuspModuli r s C, ∑ v : (ZMod c.val)ˣ, ∑ k ∈ sameCuspTranslates R,
        ∫ z in translationStrip, ψ z * conj (Φ (twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩) • z)) := by
  classical
  dsimp only
  let R := Real.sqrt (hi/lo)
  let C := ⌊R/lo⌋₊
  let t := sameCuspTranslates R
  let box : Finset (TwoCuspOrbit r s) := (twoCuspModuli r s C).sigma (fun _ => Finset.univ.product t)
  let A (p : TwoCuspOrbit r s) := twoCuspRealRepresentative hr h (Sum.inr p)
  let F (p : TwoCuspOrbit r s) (z : ℍ) := ψ z * conj (Φ (A p • z))
  let G (z : ℍ) := if r = 1 then ψ z * conj (Φ z) else 0
  let J (z : ℍ) := gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z)
  have hzero (p : TwoCuspOrbit r s) (hbox : p ∉ box) {z : ℍ} (hz : z ∈ translationStrip) :
      F p z = 0 := by
    by_contra hn
    obtain ⟨_,hc,hd⟩ := twoCuspRealRepresentative_entries hr h p.1 p.2.1 p.2.2
    change A p 1 0 = _ at hc
    change A p 1 1 = _ at hd
    have hc₀ : 0 < A p 1 0 := hc.symm ▸ twoCuspWidth_pos hr p.1
    obtain ⟨hmod,hdisp⟩ := twoCusp_height_bounds (A p) z hc₀ hlo
      (hsψ z (fun hz => hn (by simp [F,hz])))
      (hsΦ _ (fun hz => hn (by simp [F,hz]))).1
    rw [hc,hd,← add_assoc] at hdisp
    rw [hc] at hmod
    have hr₁ : 1 ≤ Real.sqrt (r:ℝ) := by
      simpa only [Real.sqrt_one] using Real.sqrt_le_sqrt (by exact_mod_cast hr : (1:ℝ) ≤ (r:ℝ))
    have hcw : (p.1.val:ℝ) ≤ twoCuspWidth p.1 := by
      simpa only [mul_one,twoCuspWidth] using mul_le_mul_of_nonneg_left hr₁ (Nat.cast_nonneg p.1.val)
    have hC : p.1.val ≤ C := Nat.le_floor (hcw.trans hmod)
    have hk := mem_twoCuspTranslates hr p.1 p.2.1 ⟨hz.1,hz.2.le⟩ hdisp
    exact hbox (Finset.mem_sigma.mpr ⟨(mem_twoCuspModuli _).2 hC,
      Finset.mem_product.mpr ⟨Finset.mem_univ _,hk⟩⟩)
  let _ : Fintype (PLift (r = 1)) := Fintype.ofFinite _
  have hdiag (z : ℍ) :
      (∑ p : PLift (r = 1), ψ z * conj (Φ (twoCuspRealRepresentative hr h (Sum.inl p) • z))) = G z := by
    by_cases h₁ : r = 1
    · let p : PLift (r = 1) := ⟨h₁⟩
      have hsingle : (Finset.univ : Finset (PLift (r = 1))) = {p} := by
        ext q
        simp [Subsingleton.elim q p]
      rw [hsingle,Finset.sum_singleton,twoCuspRealRepresentative_diagonal,one_smul]
      simp [G,h₁]
    · have _ : IsEmpty (PLift (r = 1)) := ⟨fun p => h₁ p.down⟩
      simp [G,h₁]
  have hexpand (z : ℍ) (hz : z ∈ translationStrip) : ψ z * conj (J z) = G z + ∑ p ∈ box, F p z := by
    by_cases hψz : ψ z = 0
    · simp [G,F,hψz]
    have hvanish (p : TwoCuspIndex r s)
        (hp : p ∉ (Finset.univ : Finset (PLift (r = 1))).disjSum box) :
        Φ (twoCuspRealRepresentative hr h p • z) = 0 := by
      rcases p with p | p
      · exact (hp (by simp)).elim
      · have he := hzero p (by simpa using hp) hz
        apply (starRingEnd ℂ).injective
        rw [map_zero]
        exact (mul_eq_zero.mp he).resolve_left hψz
    have hJ : J z = ∑' p : TwoCuspIndex r s, Φ (twoCuspRealRepresentative hr h p • z) := by
      simp only [J,twoCuspRealRepresentative_smul]
      exact gamma0PoincareSeries_twoCusp_orbits hr h hInvΦ _
    rw [hJ,tsum_eq_sum hvanish,Finset.sum_disjSum,map_add,mul_add]
    simp only [map_sum,Finset.mul_sum,hdiag,A,F]
  have hψout (z : ℍ) (hz : z.im ∉ Icc lo hi) : ψ z = 0 := not_ne_iff.mp (mt (hsψ z) hz)
  have hFi (p : TwoCuspOrbit r s) : IntegrableOn (F p) translationStrip :=
    integrableOn_translationStrip_of_compact_height
      (hψ.mul (Complex.continuous_conj.comp (hΦ.comp (cuspRealSL_continuous (A p)))))
      hlo (b := hi) (fun z hz => by simp [F,hψout z hz])
  have hGi : IntegrableOn G translationStrip := by
    by_cases h₁ : r = 1
    · simpa only [G,h₁,if_true] using
        integrableOn_translationStrip_of_compact_height (F := fun z => ψ z * conj (Φ z))
          (hψ.mul (Complex.continuous_conj.comp hΦ))
          hlo (b := hi) (fun z hz => by simp [hψout z hz])
    · simp [G,h₁]
  have hInt : IntegrableOn (fun z => ψ z * conj (J z)) translationStrip := by
    exact (hGi.add (integrable_finsetSum box (fun p _ => hFi p))).congr_fun
      (fun z hz => (hexpand z hz).symm) measurable_translationStrip
  have hJm : Measurable J := by
    unfold J gamma0PoincareSeries poincareSeries
    exact Measurable.tsum fun _ => (hΦ.measurable.comp (measurable_const_smul _)).comp
      (cuspRealSL_continuous _).measurable
  rw [gamma0Poincare_one_sided_inner _ ψ J hψ.measurable hJm hInvψ
    (gamma0PoincareSeries_forward_invariant hr h hInvΦ) hInt]
  calc
    _ = ∫ z in translationStrip, G z + ∑ p ∈ box, F p z :=
      setIntegral_congr_fun measurable_translationStrip hexpand
    _ = (∫ z in translationStrip, G z) + ∑ p ∈ box, ∫ z in translationStrip, F p z := by
      rw [integral_add hGi (integrable_finsetSum box (fun p _ => hFi p)),
        integral_finsetSum _ (fun p _ => hFi p)]
    _ = _ := by
      have hG : (∫ z in translationStrip, G z) = if r = 1 then
          ∫ z in translationStrip, ψ z * conj (Φ z) else 0 := by
        by_cases h₁ : r = 1 <;> simp [G,h₁]
      simp only [hG,box,Finset.sum_sigma,F,A,C,R,t]
      congr 1
      refine Finset.sum_congr rfl (fun c _ => ?_)
      exact Finset.sum_product Finset.univ _ (fun p =>
        ∫ z in translationStrip, ψ z * conj (Φ (twoCuspRealRepresentative hr h (Sum.inr ⟨c,p⟩) • z)))
end
end H1.ShortC2
end
/- H1TwoCuspRadialGram -/
section
open MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.BFI H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private def twoCuspRadialIntegrand (j n : ℤ) (C : ℝ) (f g : ℝ → ℂ) (u ξ : ℝ) : ℂ :=
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  gramUnfoldedIntegrand N M C (-(n:ℝ)/N) (-(j:ℝ)/M) (fun u v => f u * conj (g v)) u ξ
private theorem phase_twoCusp_arg (j n : ℤ) (x x' C a d ξ D : ℝ)
    (hx : x = (ξ-d)/C) (hx' : x' = a/C-ξ/(C*D)) :
    poincarePhase (-n) x * conj (poincarePhase (-j) x') =
      (poincarePhase n (d/C)*poincarePhase j (a/C)) *
        gramFourierCharacter (ξ/C*(-(n:ℝ)-(j:ℝ)/D)) := by
  rw [hx,hx',poincarePhase,poincarePhase,poincarePhase,poincarePhase,gramFourierCharacter,
    ← Complex.exp_conj,← Complex.exp_add,← Complex.exp_add,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  push_cast
  ring
private theorem twoCusp_radial_pair {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ)
    (k : ℤ) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) (f g : ℝ → ℂ) (z : ℍ) :
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    let C := twoCuspWidth c
    let ξ := C*z.re+A 1 1
    let N := (n.natAbs:ℝ)
    poincareRadialHalfPlane (-n) f z * conj (poincareRadialHalfPlane (-j) g (A • z)) =
      ((z.im^2*N:ℝ):ℂ) *
        (twoCuspOrbitPhase c v j n * twoCuspRadialIntegrand j n C f g (N*z.im) ξ) := by
  dsimp only
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
  let C := twoCuspWidth c
  let y := z.im
  let ξ := C*z.re+A 1 1
  let D := ξ^2+(C*y)^2
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hc : A 1 0 = C := (twoCuspRealRepresentative_entries hr h c v k).2.1
  have hc' : 0 < A 1 0 := hc.symm ▸ twoCuspWidth_pos hr c
  have hcoord := cuspRealSL_gram_coordinates A z hc'
  dsimp only at hcoord
  rw [hc] at hcoord
  have hphase := phase_twoCusp_arg j n z.re (A • z).re C (A 0 0) (A 1 1) ξ D hcoord.1 hcoord.2.1
  rw [twoCuspRealRepresentative_phase hr h c v k j n] at hphase
  have hh : (A • z).im = y / D := hcoord.2.2
  have hB : C*(N*y)/N = C*y := by field_simp [hN.ne']
  have hA : M*(N*y)/N = M*y := by field_simp [hN.ne']
  have hJ : (-(j:ℝ)/M)*M = -(j:ℝ) := div_mul_cancel₀ _ hM.ne'
  have hK : (-(n:ℝ)/N)*N = -(n:ℝ) := div_mul_cancel₀ _ hN.ne'
  have hrM : ((Real.sqrt N:ℝ):ℂ)*((Real.sqrt M:ℝ):ℂ) = (Real.sqrt (N*M):ℂ) := by
    rw [← Complex.ofReal_mul, Real.sqrt_mul hN.le]
  have hmass : (y^2*N)*(N/((N*y)^2*Real.sqrt (N*M))) = (Real.sqrt (N*M))⁻¹ := by
    field_simp [hN.ne',show y ≠ 0 from z.im_ne_zero,(Real.sqrt_pos.2 (mul_pos hN hM)).ne']
  simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,map_div₀,map_mul,Complex.conj_ofReal]
  change (f (N*y)*poincarePhase (-n) z.re/(Real.sqrt N:ℂ)) *
    (conj (g (M*(A • z).im))*conj (poincarePhase (-j) (A • z).re)/(Real.sqrt M:ℂ)) =
    ((y^2*N:ℝ):ℂ)*(twoCuspOrbitPhase c v j n*twoCuspRadialIntegrand j n C f g (N*y) ξ)
  rw [div_mul_div_comm,hrM,hh]
  unfold twoCuspRadialIntegrand gramUnfoldedIntegrand gramSecondHeight gramUnfoldedPhase
  change f (N*y)*poincarePhase (-n) z.re *
      (conj (g (M*(y/D)))*conj (poincarePhase (-j) (A • z).re)) / (Real.sqrt (N*M):ℂ) =
    ((y^2*N:ℝ):ℂ)*(twoCuspOrbitPhase c v j n*((N/((N*y)^2*Real.sqrt (N*M)):ℝ) •
      (f (N*y)*conj (g ((M*(N*y)/N)/(ξ^2+(C*(N*y)/N)^2))) *
        gramFourierCharacter (ξ/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/(ξ^2+(C*(N*y)/N)^2))))))
  rw [hB,hA,hK,hJ,← mul_div_assoc,neg_div,← sub_eq_add_neg]
  change f (N*y)*poincarePhase (-n) z.re *
    (conj (g ((M*y)/D))*conj (poincarePhase (-j) (A • z).re)) / (Real.sqrt (N*M):ℂ) = _
  have hden : ((y^2*N:ℝ):ℂ) * ((N/((N*y)^2*Real.sqrt (N*M)):ℝ):ℂ) =
      (Real.sqrt (N*M):ℂ)⁻¹ := by
    rw [← Complex.ofReal_mul,hmass,Complex.ofReal_inv]
  rw [show f (N*y)*poincarePhase (-n) z.re *
    (conj (g ((M*y)/D))*conj (poincarePhase (-j) (A • z).re)) =
    (f (N*y)*conj (g ((M*y)/D)))*(poincarePhase (-n) z.re*conj (poincarePhase (-j) (A • z).re)) by ring,
    hphase,Complex.real_smul,div_eq_mul_inv,← hden]
  ring
end
end H1.ShortC2
end
/- H1ABackGramSingle -/
section
noncomputable section
open MeasureTheory
open scoped ENNReal
namespace H1Head.BFI
private def gramSingleHeight (n c u ξ : ℝ) : ℝ :=
  u / (ξ ^ 2 + (c * u / n) ^ 2)
private theorem gramSingleHeight_mul_le {n c Y a u ξ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u)
    (hv : a ≤ Y * gramSingleHeight n c u ξ) :
    a * (ξ ^ 2 + (c * u / n) ^ 2) ≤ Y * u := by
  let D := ξ ^ 2 + (c * u / n) ^ 2
  have hcu : 0 < c * u / n := div_pos (mul_pos hc hu) hn
  have hD : 0 < D := by
    dsimp [D]
    positivity
  apply (le_div_iff₀ hD).1
  rw [mul_div_assoc]
  exact hv
private theorem gramSingleHeight_radius {n c Y a b u ξ : ℝ}
    (hn : 0 < n) (hc : 0 < c) (hu : 0 < u) (ha : 0 < a)
    (hub : Y * u ≤ b) (hv : a ≤ Y * gramSingleHeight n c u ξ) :
    ξ ∈ Set.Icc (-Real.sqrt (b / a)) (Real.sqrt (b / a)) := by
  have hsq : ξ ^ 2 ≤ b / a := by
    apply (le_div_iff₀ ha).2
    calc
      ξ ^ 2 * a ≤ (ξ ^ 2 + (c * u / n) ^ 2) * a :=
        mul_le_mul_of_nonneg_right (le_add_of_nonneg_right (sq_nonneg _)) ha.le
      _ = a * (ξ ^ 2 + (c * u / n) ^ 2) := mul_comm _ _
      _ ≤ Y * u := gramSingleHeight_mul_le hn hc hu hv
      _ ≤ b := hub
  have h := Real.sqrt_le_sqrt hsq
  rw [Real.sqrt_sq_eq_abs] at h
  exact abs_le.mp h
end H1Head.BFI
end
end
/- H1TwoCuspKloostermanGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.BFI H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private theorem integral_translationStrip_compact_height_coords (F : ℝ × ℝ → ℂ) {lo hi : ℝ}
    (hF : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc lo hi))
    (hs : ∀ p, p.2 ∉ Icc lo hi → F p = 0) :
    (∫ z in translationStrip, ((z.im^2:ℝ):ℂ)*F (z.re,z.im)) =
      (∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1, F (x,y)) ∧
    IntegrableOn (fun y => ∫ x in Ico (0:ℝ) 1, F (x,y)) (Ioi (0:ℝ)) := by
  let μ : Measure (ℝ × ℝ) := (volume : Measure ℝ).prod volume
  let S := Ico (0:ℝ) 1 ×ˢ Ioi (0:ℝ)
  let T := Ico (0:ℝ) 1 ×ˢ Icc lo hi
  have hT : MeasurableSet T := measurableSet_Ico.prod measurableSet_Icc
  have hi : IntegrableOn F T μ := (hF.integrableOn_compact
    (isCompact_Icc.prod isCompact_Icc)).mono_set (prod_mono Ico_subset_Icc_self Subset.rfl)
  have hrest : IntegrableOn F (S \ T) μ := by
    refine (show IntegrableOn (0 : ℝ × ℝ → ℂ) (S \ T) μ from integrable_zero _ _ _).congr_fun
      ?_ ((measurableSet_Ico.prod measurableSet_Ioi).diff hT)
    intro p hp
    exact (hs p (fun hy => hp.2 ⟨hp.1.1,hy⟩)).symm
  have hS : IntegrableOn F S μ := (hi.union hrest).mono_set (fun p hp =>
    if h : p ∈ T then Or.inl h else Or.inr ⟨hp,h⟩)
  have hr : μ.restrict S = (volume.restrict (Ico (0:ℝ) 1)).prod (volume.restrict (Ioi 0)) :=
    (Measure.prod_restrict _ _).symm
  rw [IntegrableOn,hr] at hS
  refine ⟨?_,hS.swap.integral_prod_left⟩
  rw [integral_translationStrip_cancel_density F]
  change (∫ p in S, F p ∂μ) = _
  rw [hr]
  exact integral_prod_symm F hS
private def twoCuspHorizontalTerm {r s : ℕ} (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ)
    (k j n : ℤ) (f g : ℝ → ℂ) (y : ℝ) : ℂ :=
  let C := twoCuspWidth c
  twoCuspOrbitPhase c v j n * ∫ x in Ico (0:ℝ) 1,
    twoCuspRadialIntegrand j n C f g ((n.natAbs:ℝ)*y)
      (C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C)
private theorem twoCusp_orbit_integral {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s) (v : (ZMod c.val)ˣ) (k : ℤ)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {lo hi : ℝ} (hlo : 0 < lo) (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0) :
    let U (y : ℝ) := (n.natAbs:ℝ) • twoCuspHorizontalTerm c v k j n f g y
    let A := twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩)
    (∫ z in translationStrip, poincareRadialHalfPlane (-n) f z *
      conj (poincareRadialHalfPlane (-j) g (A • z))) = (∫ y in Ioi (0:ℝ), U y) ∧
      IntegrableOn U (Ioi (0:ℝ)) := by
  dsimp only
  let C := twoCuspWidth c
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let d := ((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C
  let K := twoCuspRadialIntegrand j n C f g
  let F (p : ℝ × ℝ) := N • (twoCuspOrbitPhase c v j n * K (N*p.2) (C*p.1+d))
  have hC : 0 < C := twoCuspWidth_pos hr c
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hcont : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc lo hi) := by
    intro p hp
    have hpy : 0 < p.2 := hlo.trans_le hp.2.1
    let X (x : ℝ × ℝ) := C*x.1+d
    let U (x : ℝ × ℝ) := N*x.2
    let D (x : ℝ × ℝ) := (X x)^2+(C*(U x)/N)^2
    have hX : Continuous X := (continuous_const.mul continuous_fst).add continuous_const
    have hU : Continuous U := continuous_const.mul continuous_snd
    have hD : Continuous D := (hX.pow 2).add (((hU.const_mul C).div_const N).pow 2)
    have hU₀ : 0 < U p := mul_pos hN hpy
    have hden : 0 < D p :=
      add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (by positivity))
    apply ContinuousAt.continuousWithinAt
    change ContinuousAt (fun p : ℝ × ℝ => N • (twoCuspOrbitPhase c v j n *
      ((N / ((U p)^2*Real.sqrt (N*M))) • (f (U p) *
        conj (g ((M*(U p)/N)/D p)) * gramFourierCharacter (X p/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/D p)))))) p
    unfold gramFourierCharacter
    fun_prop (disch := positivity)
  have hzero (p : ℝ × ℝ) (hp : p.2 ∉ Icc lo hi) : F p = 0 := by
    have hf₀ : f (N*p.2) = 0 := hfs _ hp
    simp only [F,K,twoCuspRadialIntegrand,gramUnfoldedIntegrand,hf₀,zero_mul,mul_zero,smul_zero]
  obtain ⟨hInt,hFub⟩ := integral_translationStrip_compact_height_coords F hcont hzero
  have hEq (y : ℝ) : (∫ x in Ico (0:ℝ) 1, F (x,y)) = N • twoCuspHorizontalTerm c v k j n f g y := by
    simp only [F,integral_smul,integral_const_mul,twoCuspHorizontalTerm]
    congr 2
    exact setIntegral_congr_fun measurableSet_Ico fun x _ => by simp only [K,C,N,d,add_assoc]
  refine ⟨?_,by simpa only [hEq] using hFub⟩
  calc
    _ = ∫ z in translationStrip, ((z.im^2:ℝ):ℂ)*F (z.re,z.im) := by
      apply setIntegral_congr_fun measurable_translationStrip
      intro z _
      have hpair := twoCusp_radial_pair hr h c v k hj hn f g z
      dsimp only at hpair
      rw [(twoCuspRealRepresentative_entries hr h c v k).2.2] at hpair
      change poincareRadialHalfPlane (-n) f z *
        conj (poincareRadialHalfPlane (-j) g (twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩) • z)) =
        ((z.im^2:ℝ):ℂ)*F (z.re,z.im)
      rw [hpair]
      change ((z.im^2*N:ℝ):ℂ)*(twoCuspOrbitPhase c v j n*K (N*z.im) (C*z.re+d)) =
        ((z.im^2:ℝ):ℂ)*F (z.re,z.im)
      simp only [F,Complex.real_smul,Complex.ofReal_mul,mul_assoc]
    _ = (∫ y in Ioi (0:ℝ), ∫ x in Ico (0:ℝ) 1, F (x,y)) := hInt
    _ = _ := by simp only [hEq,N]
private theorem twoCusp_horizontal_zero {r s : ℕ} (hr : 0 < r) (c : TwoCuspModulus r s)
    (v : (ZMod c.val)ˣ) (k : ℤ) {j n : ℤ} (hn : n ≠ 0) {f g : ℝ → ℂ}
    {lo hi y : ℝ} (hlo : 0 < lo) (hy : 0 < y) (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0)
    (hk : k ∉ sameCuspTranslates (Real.sqrt (hi/lo))) : twoCuspHorizontalTerm c v k j n f g y = 0 := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let C := twoCuspWidth c
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hC : 0 < C := twoCuspWidth_pos hr c
  have hs (x : ℝ) (hx : x ∈ Ico (0:ℝ) 1) :
      twoCuspRadialIntegrand j n C f g (N*y)
        (C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C) = 0 := by
    by_contra hne
    let ξ := C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C
    let D := ξ^2+(C*y)^2
    have hB : C*(N*y)/N = C*y := by field_simp [hN.ne']
    have hA : M*(N*y)/N = M*y := by field_simp [hN.ne']
    have hz : y ∈ Icc lo hi := by
      by_contra hnot
      have hf₀ : f (N*y) = 0 := hfs _ hnot
      exact hne (by simp only [twoCuspRadialIntegrand,gramUnfoldedIntegrand,hf₀,zero_mul,smul_zero])
    have hz' : y/D ∈ Icc lo hi := by
      by_contra hnot
      apply hne
      change twoCuspRadialIntegrand j n C f g (N*y) ξ = 0
      have hg₀ : g (gramSecondHeight (M*(N*y)/N) (C*(N*y)/N) ξ) = 0 := by
        rw [hA,hB,gramSecondHeight]
        exact (congrArg g (mul_div_assoc M y D)).trans (hgs _ hnot)
      have hg₀' : g (gramSecondHeight ((j.natAbs:ℝ)*(N*y)/(n.natAbs:ℝ))
          (C*(N*y)/(n.natAbs:ℝ)) ξ) = 0 := hg₀
      simp only [twoCuspRadialIntegrand,gramUnfoldedIntegrand,hg₀',map_zero,mul_zero,zero_mul,smul_zero]
    have hrad := gramSingleHeight_radius (Y := 1) (ξ := ξ) one_pos hC hy hlo (by simpa using hz.2)
      (by simpa only [one_mul,gramSingleHeight,div_one,D] using hz'.1)
    exact hk (mem_twoCuspTranslates hr c v ⟨hx.1,hx.2.le⟩ (abs_le.mpr hrad))
  change twoCuspOrbitPhase c v j n * (∫ x in Ico (0:ℝ) 1,
    twoCuspRadialIntegrand j n C f g (N*y)
      (C*x+((v:ZMod c.val).val:ℝ)*Real.sqrt (r:ℝ)+(k:ℝ)*C)) = 0
  rw [setIntegral_congr_fun measurableSet_Ico hs]
  simp
private theorem twoCusp_gram_one_modulus {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) (c : TwoCuspModulus r s)
    {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0) {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g)
    {lo hi : ℝ} (hlo : 0 < lo) (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0) :
    (∑ v : (ZMod c.val)ˣ, ∑ k ∈ sameCuspTranslates (Real.sqrt (hi/lo)),
      ∫ z in translationStrip, poincareRadialHalfPlane (-n) f z *
        conj (poincareRadialHalfPlane (-j) g (twoCuspRealRepresentative hr h (Sum.inr ⟨c,v,k⟩) • z))) =
        (twoCuspWidth c)⁻¹ •
          (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ u in Ioi (0:ℝ), ∫ ξ : ℝ, twoCuspRadialIntegrand j n (twoCuspWidth c) f g u ξ) := by
  classical
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  let C := twoCuspWidth c
  let t := sameCuspTranslates (Real.sqrt (hi/lo))
  let U (v : (ZMod c.val)ˣ) (k : ℤ) (y : ℝ) := N • twoCuspHorizontalTerm c v k j n f g y
  let K := fun u => ∫ ξ : ℝ, twoCuspRadialIntegrand j n C f g u ξ
  let S := completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  have hInt (v : (ZMod c.val)ˣ) (k : ℤ) : IntegrableOn (U v k) (Ioi (0:ℝ)) :=
    (twoCusp_orbit_integral hr h c v k hj hn hf hg hlo hfs).2
  simp_rw [(twoCusp_orbit_integral hr h c _ _ hj hn hf hg hlo hfs).1]
  change (∑ v : (ZMod c.val)ˣ, ∑ k ∈ t, ∫ y in Ioi (0:ℝ), U v k y) = C⁻¹ • (S*∫ u in Ioi 0, K u)
  simp_rw [← integral_finsetSum t (fun k _ => hInt _ k)]
  rw [← integral_finsetSum _ (fun v _ => integrable_finsetSum t (fun k _ => hInt v k))]
  have hp (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) :
      (∑ v : (ZMod c.val)ˣ, ∑ k ∈ t, U v k y) = N • (C⁻¹ • (S*K (N*y))) := by
    simp only [U,← Finset.smul_sum]
    congr 1
    have hH : Integrable (twoCuspRadialIntegrand j n C f g (N*y)) := by
      exact gramUnfoldedIntegrand_integrable hN (twoCuspWidth_pos hr c) (mul_pos hN hy) (mul_pos hM hlo)
        (-(n:ℝ)/N) (-(j:ℝ)/M) (fun u v => f u * conj (g v))
        (continuous_const.mul (Complex.continuous_conj.comp hg)) (fun v hv => by
          have hz : v/M ∉ Icc lo hi := fun h => (not_le_of_gt ((div_lt_iff₀ hM).2
            (by simpa only [mul_comm lo M] using hv))) h.1
          have hg₀ : g (M*(v/M)) = 0 := hgs _ hz
          rw [mul_comm M,div_mul_cancel₀ _ hM.ne'] at hg₀
          simp only [hg₀,map_zero,mul_zero])
    calc
      _ = ∑ v : (ZMod c.val)ˣ, ∑' k, twoCuspHorizontalTerm c v k j n f g y :=
        Finset.sum_congr rfl (fun v _ => (tsum_eq_sum (fun k hk =>
          twoCusp_horizontal_zero hr c v k hn hlo hy hfs hgs hk)).symm)
      _ = _ := twoCusp_horizontal_integral hr c j n hH
  rw [setIntegral_congr_fun measurableSet_Ioi hp]
  simp only [integral_smul,integral_const_mul,smul_comm N (C⁻¹)]
  have hs (z : ℂ) : N • (S*z) = S*(N • z) := by simp only [Complex.real_smul]; ring
  rw [hs,integral_comp_mul_left_Ioi' K 0 hN,mul_zero]
private theorem twoCusp_kloosterman_gram {r s : ℕ} (hr : 0 < r) {rb sb : ℤ}
    (h : (r:ℤ)*rb+(s:ℤ)*sb = 1) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {lo hi : ℝ} (hlo : 0 < lo)
    (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0) :
    let ψ := poincareRadialHalfPlane (-n) f
    let Φ := poincareRadialHalfPlane (-j) g
    (∫ z in gamma0PoincareDomain (r*s), gamma0PoincareSeries (r*s) ψ z *
      conj (gamma0PoincareSeries (r*s) Φ (cuspC2Atkin hr h • z))) =
      (if r = 1 then ∫ z in translationStrip, ψ z * conj (Φ z) else 0) +
      ∑ c ∈ twoCuspModuli r s ⌊Real.sqrt (hi/lo)/lo⌋₊,
        (twoCuspWidth c)⁻¹ •
          (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ u in Ioi (0:ℝ), ∫ ξ : ℝ, twoCuspRadialIntegrand j n (twoCuspWidth c) f g u ξ) := by
  dsimp only
  have hfc : Continuous (poincareRadialHalfPlane (-n) f) :=
    (continuous_poincareRadialMode (-n) hf).comp (continuous_re.prodMk continuous_im)
  have hgc : Continuous (poincareRadialHalfPlane (-j) g) :=
    (continuous_poincareRadialMode (-j) hg).comp (continuous_re.prodMk continuous_im)
  have hsl (z : ℍ) (h : poincareRadialHalfPlane (-n) f z ≠ 0) : z.im ∈ Icc lo hi := by
    by_contra hz
    exact h (by simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,hfs _ hz,zero_mul,zero_div])
  have hsr (z : ℍ) (h : poincareRadialHalfPlane (-j) g z ≠ 0) : z.im ∈ Icc lo hi := by
    by_contra hz
    exact h (by simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,hgs _ hz,zero_mul,zero_div])
  rw [twoCusp_finite_gram hr h hlo hfc hgc (radialHalfPlane_translation _ _ _)
    (radialHalfPlane_translation _ _ _) hsl hsr]
  congr 1
  exact Finset.sum_congr rfl (fun c _ => twoCusp_gram_one_modulus hr h c hj hn hf hg hlo hfs hgs)
end
end H1.ShortC2
end
/- H1TwoCuspRadialDiagonal -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
private theorem poincarePhase_signed_pair (j n : ℤ) (x : ℝ) :
    poincarePhase (-n) x * conj (poincarePhase (-j) x) = poincarePhase (j-n) x := by
  unfold poincarePhase
  rw [← Complex.exp_conj,← Complex.exp_add]
  congr 1
  simp only [map_mul,map_ofNat,Complex.conj_ofReal,Complex.conj_I,map_intCast]
  push_cast
  ring
private theorem integral_poincarePhase_Ico (n : ℤ) :
    (∫ x in Ico (0:ℝ) 1, poincarePhase n x) = if n = 0 then (1:ℂ) else 0 := by
  rw [Measure.restrict_congr_set (μ := volume) Ico_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le zero_le_one,integral_poincarePhase]
private theorem twoCusp_radial_diagonal {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {lo hi : ℝ} (hlo : 0 < lo)
    (hs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0) :
    (∫ z in translationStrip, poincareRadialHalfPlane (-n) f z *
      conj (poincareRadialHalfPlane (-j) g z)) =
    if j = n then ∫ u in Ioi (0:ℝ), f u*conj (g u)/((u^2:ℝ):ℂ) else 0 := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  have hN : 0 < N := Nat.cast_pos.mpr (Int.natAbs_pos.2 hn)
  have hM : 0 < M := Nat.cast_pos.mpr (Int.natAbs_pos.2 hj)
  let F (p : ℝ × ℝ) :=
    (f (N*p.2)*conj (g (M*p.2))/((Real.sqrt N:ℂ)*(Real.sqrt M:ℂ)*((p.2^2:ℝ):ℂ))) *
      poincarePhase (j-n) p.1
  have hFc : ContinuousOn F (Icc (0:ℝ) 1 ×ˢ Icc lo hi) := by
    intro p hp
    have hpy : 0 < p.2 := hlo.trans_le hp.2.1
    apply ContinuousAt.continuousWithinAt
    have hphase := continuous_poincarePhase (j-n)
    have h₁ : Continuous (fun x : ℝ × ℝ => f (N*x.2)*conj (g (M*x.2))) :=
      (hf.comp (continuous_const.mul continuous_snd)).mul
        (Complex.continuous_conj.comp (hg.comp (continuous_const.mul continuous_snd)))
    have h₂ : Continuous (fun x : ℝ × ℝ =>
        (Real.sqrt N:ℂ)*(Real.sqrt M:ℂ)*((x.2^2:ℝ):ℂ)) := by fun_prop
    have hnz : (Real.sqrt N:ℂ)*(Real.sqrt M:ℂ)*((p.2^2:ℝ):ℂ) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hN).ne')
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hM).ne'))
        (Complex.ofReal_ne_zero.mpr (pow_ne_zero _ hpy.ne'))
    exact (h₁.continuousAt.div h₂.continuousAt hnz).mul (hphase.comp continuous_fst).continuousAt
  have hFz (p : ℝ × ℝ) (hp : p.2 ∉ Icc lo hi) : F p = 0 := by
    have h : f (N*p.2) = 0 := hs _ hp
    simp only [F,h,zero_mul,zero_div]
  have hpair (z : ℍ) : poincareRadialHalfPlane (-n) f z *
      conj (poincareRadialHalfPlane (-j) g z) = ((z.im^2:ℝ):ℂ)*F (z.re,z.im) := by
    simp only [poincareRadialHalfPlane,poincareRadialMode,Int.natAbs_neg,map_div₀,map_mul,Complex.conj_ofReal]
    change (f (N*z.im)*poincarePhase (-n) z.re/(Real.sqrt N:ℂ)) *
      ((conj (g (M*z.im))*conj (poincarePhase (-j) z.re))/(Real.sqrt M:ℂ)) = _
    rw [div_mul_div_comm,show f (N*z.im)*poincarePhase (-n) z.re *
        (conj (g (M*z.im))*conj (poincarePhase (-j) z.re)) =
      (f (N*z.im)*conj (g (M*z.im)))*(poincarePhase (-n) z.re*conj (poincarePhase (-j) z.re)) by ring,
      poincarePhase_signed_pair]
    simp only [F]
    have hz : ((z.im^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ z.im_ne_zero)
    have hN' : (Real.sqrt N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hN).ne'
    have hM' : (Real.sqrt M:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.2 hM).ne'
    field_simp [hz,hN',hM']
  simp_rw [hpair]
  rw [(integral_translationStrip_compact_height_coords F hFc hFz).1]
  simp_rw [F,integral_const_mul,integral_poincarePhase_Ico]
  by_cases hEq : j = n
  · subst j
    simp only [sub_self,if_true,mul_one]
    let J (u : ℝ) := f u*conj (g u)/((u^2:ℝ):ℂ)
    have hscale (y : ℝ) (hy : y ∈ Ioi (0:ℝ)) : f (N*y)*conj (g (N*y))/
        ((Real.sqrt N:ℂ)*(Real.sqrt N:ℂ)*((y^2:ℝ):ℂ)) = N • J (N*y) := by
      rw [← Complex.ofReal_mul,Real.mul_self_sqrt hN.le]
      unfold J
      rw [Complex.real_smul,mul_pow,Complex.ofReal_mul]
      have hN' : (N:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hN.ne'
      have hy' : ((y^2:ℝ):ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (pow_ne_zero _ (mem_Ioi.1 hy).ne')
      field_simp [hN',hy',Complex.ofReal_pow]
      simp only [Complex.ofReal_pow]
    change (∫ y in Ioi (0:ℝ), f (N*y)*conj (g (N*y))/
      ((Real.sqrt N:ℂ)*(Real.sqrt N:ℂ)*((y^2:ℝ):ℂ))) = ∫ u in Ioi (0:ℝ), J u
    rw [setIntegral_congr_fun measurableSet_Ioi hscale,integral_smul,integral_comp_mul_left_Ioi' J 0 hN,mul_zero]
  · simp only [hEq,sub_ne_zero.mpr hEq,if_false,mul_zero,integral_zero]
end
end H1.ShortC2
end
/- H1S1SameCuspFrequencyGram -/
section
open Function MeasureTheory Set Matrix Matrix.SpecialLinearGroup UpperHalfPlane
open H1Head.Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped MatrixGroups ComplexConjugate
namespace H1.ShortC2
noncomputable section
private theorem cuspC2Atkin_at_infty {q : ℕ} (z : ℍ)
    (h : (1:ℤ)*(1:ℤ)+(q:ℤ)*(0:ℤ) = 1) :
    ∃ g : effectiveGamma0 q, cuspC2Atkin (r := 1) (s := q) (by decide) h • z = g • z := by
  let A := cuspChangeIntegral (r := 1) (s := q) h
  have hA : A ∈ CongruenceSubgroup.Gamma0 q := by
    rw [CongruenceSubgroup.Gamma0_mem]
    change ((q:ℤ):ZMod q) = 0
    simp
  let g := cuspEffectiveGamma0Lift q ⟨A,hA⟩
  refine ⟨g,?_⟩
  have hEq : cuspC2Atkin (r := 1) (s := q) (by decide) h = (A : SL(2, ℝ)) := by
    apply Subtype.ext
    rw [cuspC2Atkin_coe]
    change !![Real.sqrt ((1:ℕ):ℝ), -(0:ℤ)/Real.sqrt ((1:ℕ):ℝ);
      (q:ℝ)*Real.sqrt ((1:ℕ):ℝ), (1:ℤ)*Real.sqrt ((1:ℕ):ℝ)] =
      (A : Matrix (Fin 2) (Fin 2) ℤ).map (Int.cast : ℤ → ℝ)
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A,cuspChangeIntegral]
  rw [hEq,cuspEffectiveGamma0Lift_smul]
  rfl
private def signedPeriodization (q : ℕ) (n : ℤ) (f : ℝ → ℂ) : ℍ → ℂ :=
  gamma0PoincareSeries q (poincareRadialHalfPlane (-n) f)
private def signedSameCuspOrbitalTerm (j n : ℤ) (f g : ℝ → ℂ) (c : ℕ) : ℂ := by
  by_cases hc : c = 0
  · exact 0
  letI : NeZero c := ⟨hc⟩
  exact
  (c:ℝ)⁻¹ • (completeKloosterman c j n *
    ∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n c f g u ξ)
private def signedSameCuspRadialDiagonal (j n : ℤ) (f g : ℝ → ℂ) : ℂ :=
  if j = n then ∫ u in Ioi (0:ℝ), f u*conj (g u)/((u^2:ℝ):ℂ) else 0
private theorem twoCuspModuli_map_val_one (q K : ℕ) :
    (twoCuspModuli 1 q K).map ⟨Subtype.val,Subtype.val_injective⟩ =
      (Finset.Icc 1 K).filter (fun c => q ∣ c) := by
  classical
  ext c
  rw [Finset.mem_map,Finset.mem_filter,Finset.mem_Icc]
  constructor
  · rintro ⟨d,hd,rfl⟩
    exact ⟨⟨d.property.1,(mem_twoCuspModuli d).1 hd⟩,d.property.2.1⟩
  · intro hd
    exact ⟨⟨c,hd.1.1,hd.2,Nat.coprime_one_left _⟩,(mem_twoCuspModuli _).2 hd.1.2,rfl⟩
private theorem twoCuspOrbitalTerm_one {q : ℕ} (c : TwoCuspModulus 1 q) (j n : ℤ)
    (f g : ℝ → ℂ) :
    (twoCuspWidth c)⁻¹ •
      (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
        ∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n (twoCuspWidth c) f g u ξ) =
      signedSameCuspOrbitalTerm j n f g c.val := by
  have hWidth : twoCuspWidth c = (c.val:ℝ) := by simp [twoCuspWidth]
  have hU : twoCuspLevelUnit c = 1 := by
    apply Units.ext
    simp [twoCuspLevelUnit]
  unfold signedSameCuspOrbitalTerm
  simp only [hWidth,hU,inv_one,Units.val_one,mul_one,dif_neg c.property.1.ne']
private theorem sameCusp_signed_frequency_gram (q : ℕ) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    {f g : ℝ → ℂ} (hf : Continuous f) (hg : Continuous g) {lo hi : ℝ} (hlo : 0 < lo)
    (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0) :
    (∫ z in gamma0PoincareDomain q, signedPeriodization q n f z * conj (signedPeriodization q j g z)) =
      signedSameCuspRadialDiagonal j n f g +
        ∑ c ∈ (Finset.Icc 1 ⌊Real.sqrt (hi/lo)/lo⌋₊).filter (fun c => q ∣ c),
          signedSameCuspOrbitalTerm j n f g c := by
  let h : (1:ℤ)*1+(q:ℤ)*0 = 1 := by simp
  have hGram := twoCusp_kloosterman_gram (r := 1) (s := q) (by decide) h hj hn hf hg hlo hfs hgs
  simp only [one_mul] at hGram
  have hAct (z : ℍ) :
      signedPeriodization q j g (cuspC2Atkin (r := 1) (s := q) (by decide) h • z) =
        signedPeriodization q j g z := by
    obtain ⟨k,hk⟩ := cuspC2Atkin_at_infty z h
    rw [hk]
    exact gamma0PoincareSeries_invariant q _ (radialHalfPlane_translation _ _ _) k z
  change (∫ z in gamma0PoincareDomain q, signedPeriodization q n f z *
    conj (signedPeriodization q j g (cuspC2Atkin (r := 1) (s := q) (by decide) h • z))) = _ at hGram
  simp_rw [hAct] at hGram
  rw [hGram,twoCusp_radial_diagonal hj hn hf hg hlo hfs]
  congr 1
  rw [← twoCuspModuli_map_val_one q, Finset.sum_map]
  exact Finset.sum_congr rfl (fun c _ => twoCuspOrbitalTerm_one c j n f g)
end
end H1.ShortC2
end
/- H1CSpectralResolvent -/
section
open scoped InnerProductSpace
namespace H1Spectrum
variable {V H : Type*}
  [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
private noncomputable def energyResolvent (J : V →L[ℂ] H) : H →L[ℂ] H :=
  J ∘L J.adjoint
private theorem energyResolvent_injective (J : V →L[ℂ] H) (hJ : DenseRange J) :
    Function.Injective (energyResolvent J) := by
  change Function.Injective ((J : V → H) ∘ (J.adjoint : H → V))
  apply (J.self_comp_adjoint_injective_iff).2
  intro x y hxy
  apply (ext_iff_inner_right ℂ).2
  intro v
  have hclosed : IsClosed { v : H | ⟪x, v⟫_ℂ = ⟪y, v⟫_ℂ } :=
    isClosed_eq (continuous_const.inner continuous_id) (continuous_const.inner continuous_id)
  apply closure_minimal _ hclosed (hJ v)
  rintro _ ⟨w, rfl⟩
  change ⟪x, J w⟫_ℂ = ⟪y, J w⟫_ℂ
  rw [← J.adjoint_inner_left, ← J.adjoint_inner_left, hxy]
private theorem energyResolvent_positive_contraction (J : V →L[ℂ] H) (hJ : ‖J‖ ≤ 1) :
    (energyResolvent J).IsPositive ∧ ‖energyResolvent J‖ ≤ 1 := by
  refine ⟨?_, ?_⟩
  · simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
      J.adjoint.isPositive_adjoint_comp_self
  · have hnorm :
        ‖energyResolvent J‖ = ‖J.adjoint‖ * ‖J.adjoint‖ := by
      simpa only [energyResolvent, ContinuousLinearMap.adjoint_adjoint] using
        J.adjoint.norm_adjoint_comp_self
    rw [hnorm, LinearIsometryEquiv.norm_map]
    simpa using mul_le_mul hJ hJ (norm_nonneg J) (zero_le_one' ℝ)
end H1Spectrum
end
/- H1CSpectralEnergyGraph -/
section
open scoped InnerProductSpace
open Set Topology
namespace H1Spectrum
variable {E H : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [NormedAddCommGroup H] [InnerProductSpace ℂ H]
private noncomputable def energyGraphProjection (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    D.topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure :=
  (P.comp D.topologicalClosure.subtypeL).codRestrict
    (D.map P.toLinearMap).topologicalClosure fun x =>
      Submodule.topologicalClosure_map P D ⟨x, x.property, rfl⟩
private theorem energyGraphProjection_denseRange (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    DenseRange (energyGraphProjection P D) := by
  intro y
  rw [Topology.IsInducing.subtypeVal.closure_eq_preimage_closure_image]
  change (y : H) ∈ closure (Subtype.val '' range (energyGraphProjection P D))
  have hsubset : (↑(D.map P.toLinearMap) : Set H) ⊆
      Subtype.val '' range (energyGraphProjection P D) := by
    intro x hx
    obtain ⟨u, hu, rfl⟩ := Submodule.mem_map.mp hx
    let u' : D.topologicalClosure := ⟨u, D.le_topologicalClosure hu⟩
    exact ⟨energyGraphProjection P D u', ⟨u', rfl⟩, rfl⟩
  exact (closure_mono hsubset) y.property
private theorem norm_energyGraphProjection_le (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    ‖energyGraphProjection P D‖ ≤ ‖P‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro x
  exact P.le_opNorm (x : E)
private theorem completeSubmoduleClosure {X : Type*}
    [NormedAddCommGroup X] [NormedSpace ℂ X] [CompleteSpace X] (D : Submodule ℂ X) :
    CompleteSpace D.topologicalClosure :=
  completeSpace_coe_iff_isComplete.mpr D.isClosed_topologicalClosure.isComplete
variable [CompleteSpace E] [CompleteSpace H]
private noncomputable def energyGraphResolvent (P : E →L[ℂ] H) (D : Submodule ℂ E) :
    (D.map P.toLinearMap).topologicalClosure →L[ℂ] (D.map P.toLinearMap).topologicalClosure := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact energyResolvent (energyGraphProjection P D)
private theorem energyGraphResolvent_properties (P : E →L[ℂ] H) (D : Submodule ℂ E)
    (hP : ‖P‖ ≤ 1) :
    Function.Injective (energyGraphResolvent P D) ∧
    (energyGraphResolvent P D).IsPositive ∧ ‖energyGraphResolvent P D‖ ≤ 1 := by
  letI := completeSubmoduleClosure D
  letI := completeSubmoduleClosure (D.map P.toLinearMap)
  exact ⟨energyResolvent_injective _ (energyGraphProjection_denseRange P D),
    energyResolvent_positive_contraction _ ((norm_energyGraphProjection_le P D).trans hP)⟩
end H1Spectrum
end
/- H1S1PoincareEnergySpace -/
section
open Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
private abbrev PoincareL2 (q : ℕ) := Lp ℂ 2 (volume.restrict (gamma0PoincareDomain q))
private abbrev PoincareGraph (q : ℕ) :=
  WithLp 2 (PoincareL2 q × WithLp 2 (PoincareL2 q × PoincareL2 q))
private def scaledDerivative (Φ : ℍ → ℂ) (v : ℂ) (z : ℍ) : ℂ :=
  (z.im : ℂ) * poincareDifferential Φ z v
private structure PoincareEnergyTest (q : ℕ) where
  toFun : ℍ → ℂ
  smooth : ∀ z : ℍ, ContDiffAt ℝ 1 (toFun ∘ UpperHalfPlane.ofComplex) (z : ℂ)
  invariant : ∀ (g : effectiveGamma0 q) z, toFun (g • z) = toFun z
  value_mem : MemLp toFun 2 (volume.restrict (gamma0PoincareDomain q))
  x_mem : MemLp (scaledDerivative toFun 1) 2 (volume.restrict (gamma0PoincareDomain q))
  y_mem : MemLp (scaledDerivative toFun Complex.I) 2 (volume.restrict (gamma0PoincareDomain q))
private def PoincareEnergyTest.vector {q : ℕ} (f : PoincareEnergyTest q) : PoincareGraph q :=
  WithLp.toLp 2 (f.value_mem.toLp f.toFun,
    WithLp.toLp 2 (f.x_mem.toLp (scaledDerivative f.toFun 1),
      f.y_mem.toLp (scaledDerivative f.toFun Complex.I)))
private def poincareValueProjection (q : ℕ) : PoincareGraph q →L[ℂ] PoincareL2 q :=
  WithLp.fstL 2 ℂ _ _
private def poincareGraphCore (q : ℕ) : Submodule ℂ (PoincareGraph q) :=
  Submodule.span ℂ (range (PoincareEnergyTest.vector (q := q)))
private abbrev PoincareSpectralSpace (q : ℕ) :=
  ((poincareGraphCore q).map (poincareValueProjection q).toLinearMap).topologicalClosure
private def poincareResolvent (q : ℕ) : PoincareSpectralSpace q →L[ℂ] PoincareSpectralSpace q :=
  H1Spectrum.energyGraphResolvent (poincareValueProjection q) (poincareGraphCore q)
private theorem poincareResolvent_properties (q : ℕ) :
    Injective (poincareResolvent q) ∧ (poincareResolvent q).IsPositive ∧ ‖poincareResolvent q‖ ≤ 1 :=
  H1Spectrum.energyGraphResolvent_properties _ _
    (ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun u => by
      change ‖WithLp.fst u‖ ≤ 1 * ‖u‖
      simpa only [one_mul] using WithLp.norm_fst_le (PoincareL2 q) u)
private def PoincareEnergyTest.coreVector {q : ℕ} (f : PoincareEnergyTest q) :
    (poincareGraphCore q).topologicalClosure :=
  ⟨f.vector, (poincareGraphCore q).le_topologicalClosure (Submodule.subset_span (mem_range_self f))⟩
private def PoincareEnergyTest.spectralVector {q : ℕ} (f : PoincareEnergyTest q) : PoincareSpectralSpace q :=
  H1Spectrum.energyGraphProjection _ _ f.coreVector
end
end H1.ShortC2
end
/- H1S1PoincareEnergySeed -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ComplexConjugate ENNReal Topology
namespace H1.ShortC2
noncomputable section
private theorem continuous_scaledDerivative {Φ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) (v : ℂ) :
    Continuous (scaledDerivative Φ v) :=
  (Complex.continuous_ofReal.comp continuous_im).mul
    ((continuous_poincareDifferential_of_chart hΦ).clm_apply continuous_const)
private theorem energyDensity_eq_scaledDerivative (Φ Ψ : ℍ → ℂ) (z : ℍ) :
    poincareEnergyDensity Φ Ψ z =
      scaledDerivative Φ 1 z * conj (scaledDerivative Ψ 1 z) +
        scaledDerivative Φ Complex.I z * conj (scaledDerivative Ψ Complex.I z) := by
  simp only [poincareEnergyDensity, poincareEnergy, scaledDerivative, map_mul,
    Complex.conj_ofReal, Complex.ofReal_pow]
  ring
private theorem continuous_energyDensity {Φ Ψ : ℍ → ℂ}
    (hΦ : ∀ z : ℍ, ContDiffAt ℝ 1 (Φ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hΨ : ∀ z : ℍ, ContDiffAt ℝ 1 (Ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ)) :
    Continuous (poincareEnergyDensity Φ Ψ) := by
  rw [show poincareEnergyDensity Φ Ψ = _ from funext (energyDensity_eq_scaledDerivative Φ Ψ)]
  exact ((continuous_scaledDerivative hΦ 1).mul
    (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ 1))).add
      ((continuous_scaledDerivative hΦ Complex.I).mul
        (Complex.continuous_conj.comp (continuous_scaledDerivative hΨ Complex.I)))
private theorem differential_zero_of_height_support {ψ : ℍ → ℂ} {a b : ℝ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b) (z : ℍ) (hz : z.im ∉ Icc a b) :
    poincareDifferential ψ z = 0 := by
  unfold poincareDifferential
  have hN : ∀ᶠ w : ℂ in 𝓝 (z : ℂ), (UpperHalfPlane.ofComplex w).im ∉ Icc a b := by
    have hc : ContinuousAt (fun w : ℂ => (UpperHalfPlane.ofComplex w).im) (z : ℂ) :=
      continuous_im.continuousAt.comp (UpperHalfPlane.ofComplex.continuousAt (by exact ⟨z, mem_univ z, rfl⟩))
    have hzt : (UpperHalfPlane.ofComplex (z : ℂ)).im ∈ (Icc a b)ᶜ := by
      change (UpperHalfPlane.ofComplex (z : ℂ)).im ∉ Icc a b
      rwa [UpperHalfPlane.ofComplex_apply]
    have hn := hc (isClosed_Icc.isOpen_compl.mem_nhds hzt)
    filter_upwards [hn] with w hw
    exact hw
  have he : (fun _ : ℂ => (0:ℂ)) =ᶠ[𝓝 (z : ℂ)] ψ ∘ UpperHalfPlane.ofComplex :=
    hN.mono fun w hw => (not_ne_iff.mp (mt (hs (UpperHalfPlane.ofComplex w)) hw)).symm
  exact ((hasFDerivAt_const (𝕜 := ℝ) (0:ℂ) (z : ℂ)).congr_of_eventuallyEq he.symm).fderiv
private def energyTestOfSeed {q : ℕ} (hq : 0 < q) {a b : ℝ} (ha : 0 < a) {ψ : ℍ → ℂ}
    (hs : ∀ z, ψ z ≠ 0 → z.im ∈ Icc a b)
    (hψ : ∀ z : ℍ, ContDiffAt ℝ 1 (ψ ∘ UpperHalfPlane.ofComplex) (z : ℂ))
    (hInv : ∀ (g : translationSubgroup q) z, ψ (g • z) = ψ z) : PoincareEnergyTest q := by
  let Φ := gamma0PoincareSeries q ψ
  have hLower (z : ℍ) (hz : ψ z ≠ 0) : a ≤ z.im := (hs z hz).1
  have hΦ := gamma0PoincareSeries_contDiffAt q ha hLower hψ
  have hInvΦ := gamma0PoincareSeries_invariant q ψ hInv
  have hCψ := continuous_of_upperHalfPlane_chart hψ
  have hCΦ : Continuous Φ := continuous_of_upperHalfPlane_chart hΦ
  have hVal : MemLp Φ 2 (volume.restrict (gamma0PoincareDomain q)) := by
    apply (memLp_two_iff_integrable_sq_norm hCΦ.aestronglyMeasurable).2
    refine ⟨(hCΦ.norm.pow 2).aestronglyMeasurable, ?_⟩
    have hStrip : IntegrableOn (fun z => ‖ψ z‖^2) translationStrip volume :=
      integrableOn_translationStrip_of_compact_height
        (hCψ.norm.pow 2) ha fun z hz => by
          have : ψ z = 0 := not_ne_iff.mp (mt (hs z) hz)
          simp [this]
    have hStrip' : (∫⁻ z in translationStrip, poincareDensity (ψ z)) < ⊤ := by
      simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)]
        using hStrip.hasFiniteIntegral
    have hNorm := gamma0Poincare_layer_norm hq ha ψ hCψ.measurable hInv hs
    have hSphere : (∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z)) < ⊤ :=
      hNorm.trans_lt (ENNReal.mul_lt_top (ENNReal.natCast_lt_top _) hStrip')
    simpa only [HasFiniteIntegral, poincareDensity, Real.enorm_eq_ofReal (sq_nonneg _)] using hSphere
  have hE := continuous_energyDensity hψ hΦ
  have hEΦ := continuous_energyDensity hΦ hΦ
  have hStripE : IntegrableOn (poincareEnergyDensity ψ Φ) translationStrip volume := by
    refine integrableOn_translationStrip_of_compact_height hE (b := b) ha fun z hz => ?_
    rw [poincareEnergyDensity, differential_zero_of_height_support hs z hz]
    simp [poincareEnergy]
  have hInt : IntegrableOn (poincareEnergyDensity Φ Φ) (gamma0PoincareDomain q) volume :=
    gamma0PoincareEnergy_integrableOn ha hLower
      (fun z => (hψ z).differentiableAt (by norm_num))
      (fun z => (hΦ z).differentiableAt (by norm_num)) hInv hInvΦ hE.measurable hEΦ.measurable hStripE
  have hReal : IntegrableOn (fun z => ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2)
      (gamma0PoincareDomain q) volume := by
    have hEq (z : ℍ) : (poincareEnergyDensity Φ Φ z).re =
        ‖scaledDerivative Φ 1 z‖^2 + ‖scaledDerivative Φ Complex.I z‖^2 := by
      rw [energyDensity_eq_scaledDerivative]
      simp only [Complex.mul_conj, Complex.add_re, Complex.ofReal_re, Complex.normSq_eq_norm_sq]
    exact hInt.re.congr (Eventually.of_forall hEq)
  refine ⟨Φ, hΦ, hInvΦ, hVal, ?_, ?_⟩
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ 1).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ 1).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ Complex.I z‖])
  · apply (memLp_two_iff_integrable_sq_norm (continuous_scaledDerivative hΦ Complex.I).aestronglyMeasurable).2
    exact hReal.mono' ((continuous_scaledDerivative hΦ Complex.I).norm.pow 2).aestronglyMeasurable
      (Eventually.of_forall fun z => by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        linarith only [sq_nonneg ‖scaledDerivative Φ 1 z‖])
private theorem contDiff_ofReal_one : ContDiff ℝ 1 (fun t : ℝ => (t:ℂ)) := by
  let A := ContinuousLinearMap.toSpanSingleton ℝ (1:ℂ)
  have hA : (A : ℝ → ℂ) = (fun t : ℝ => (t:ℂ)) := by
    funext t
    simp [A, Complex.real_smul]
  rw [← hA]
  exact A.contDiff
private theorem contDiffAt_radialHalfPlane (n : ℤ) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (z : ℍ) :
    ContDiffAt ℝ 1 (poincareRadialHalfPlane n φ ∘ UpperHalfPlane.ofComplex) (z : ℂ) := by
  let F (w : ℂ) := poincareRadialMode n φ (w.re,w.im)
  have hre : ContDiff ℝ 1 (fun w : ℂ => w.re) := Complex.reCLM.contDiff
  have him : ContDiff ℝ 1 (fun w : ℂ => w.im) := Complex.imCLM.contDiff
  have hPhase : ContDiff ℝ 1 (fun w : ℂ => poincarePhase n w.re) := by
    change ContDiff ℝ 1 (fun w : ℂ => Complex.exp (poincareAngular n*(w.re : ℂ)))
    have harg : ContDiff ℝ 1 (fun w : ℂ => poincareAngular n*(w.re : ℂ)) :=
      contDiff_const.mul (contDiff_ofReal_one.comp hre)
    have hExp : ContDiff ℂ 1 Complex.exp := Complex.contDiff_exp
    exact (hExp.restrict_scalars ℝ).comp harg
  have hRad : ContDiff ℝ 1 (fun w : ℂ => φ ((n.natAbs : ℝ)*w.im)) :=
    hφ.comp (contDiff_const.mul him)
  have hF : ContDiff ℝ 1 F := by
    simpa only [F, poincareRadialMode, div_eq_mul_inv, Pi.mul_apply] using
      (hRad.mul hPhase).mul contDiff_const
  apply hF.contDiffAt.congr_of_eventuallyEq
  filter_upwards [UpperHalfPlane.eventuallyEq_coe_comp_ofComplex z.im_pos] with w hw
  change poincareRadialMode n φ (((UpperHalfPlane.ofComplex w : ℍ) : ℂ).re,
    ((UpperHalfPlane.ofComplex w : ℍ) : ℂ).im) = F w
  rw [show ((UpperHalfPlane.ofComplex w : ℍ) : ℂ) = w from hw]
private def radialEnergyTest {q : ℕ} (hq : 0 < q) (n : ℤ) {a b : ℝ} (ha : 0 < a)
    {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ y ∉ Icc a b, φ ((n.natAbs : ℝ)*y) = 0) :
    PoincareEnergyTest q :=
  energyTestOfSeed hq (b := b) ha (fun z hz => by
    by_contra hz'
    exact hz (by simp only [poincareRadialHalfPlane, poincareRadialMode, hs z.im hz', zero_mul, zero_div]))
    (contDiffAt_radialHalfPlane n hφ) (radialHalfPlane_translation q n φ)
end
end H1.ShortC2
end
/- H1CShortC2PoincareSeed -/
section
open MeasureTheory Set UpperHalfPlane
open scoped ENNReal
namespace H1.ShortC2
private noncomputable def poincareAmplitude (c : ℤ → ℂ) (φ : ℝ → ℂ) (n : ℤ) (y : ℝ) : ℂ :=
  c n * φ ((n.natAbs : ℝ)*y) / (Real.sqrt (n.natAbs : ℝ) : ℂ)
private noncomputable def poincareRadialSeed (s : Finset ℤ) (c : ℤ → ℂ) (φ : ℝ → ℂ)
    (p : ℝ × ℝ) : ℂ :=
  ∑ n ∈ s, poincareAmplitude c φ n p.2 * poincarePhase n p.1
end H1.ShortC2
end
/- H1S1RadialVector -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal InnerProductSpace
namespace H1.ShortC2
noncomputable section
private def compactRadialVector {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    PoincareSpectralSpace q := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  refine (radialEnergyTest hq n (div_pos ha hN) (b := b/(n.natAbs:ℝ)) hφ ?_).spectralVector
  intro y hy
  apply hs
  intro hu
  exact hy ⟨(div_le_iff₀ hN).2 (by simpa only [mul_comm] using hu.1),
    (le_div_iff₀ hN).2 (by simpa only [mul_comm] using hu.2)⟩
private theorem PoincareEnergyTest.coe_spectralVector_ae {q : ℕ} (f : PoincareEnergyTest q) :
    (⇑f.spectralVector.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] f.toFun :=
  f.value_mem.coeFn_toLp
private theorem coe_compactRadialVector_ae {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) {a b : ℝ}
    (ha : 0 < a) {φ : ℝ → ℂ} (hφ : ContDiff ℝ 1 φ) (hs : ∀ u ∉ Icc a b, φ u = 0) :
    (⇑(compactRadialVector hq hn ha hφ hs : PoincareSpectralSpace q).val : ℍ → ℂ) =ᵐ[
      volume.restrict (gamma0PoincareDomain q)] gamma0PoincareSeries q (poincareRadialHalfPlane n φ) := by
  unfold compactRadialVector
  apply PoincareEnergyTest.coe_spectralVector_ae
private theorem ofReal_norm_eq_enorm_aux {E : Type*} [NormedAddCommGroup E] (v : E) :
    ENNReal.ofReal ‖v‖ = ‖v‖ₑ := by
  change ENNReal.ofReal ((‖v‖₊ : NNReal) : ℝ) = (‖v‖₊ : ℝ≥0∞)
  exact ENNReal.ofReal_coe_nnreal
private theorem spectralVector_enorm_sq_eq_lintegral {q : ℕ} (v : PoincareSpectralSpace q) {Φ : ℍ → ℂ}
    (hΦ : (⇑v.val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] Φ) :
    (‖v‖ₑ)^2 = ∫⁻ z in gamma0PoincareDomain q, poincareDensity (Φ z) := by
  change (‖v.val‖ₑ)^2 = _
  rw [Lp.enorm_def, eLpNorm_eq_lintegral_rpow_enorm_toReal (by norm_num) (by norm_num)]
  rw [show (2:ℝ≥0∞).toReal = 2 by norm_num, one_div, ← ENNReal.rpow_natCast, ← ENNReal.rpow_mul,
    show (2:ℝ)⁻¹*(↑(2:ℕ):ℝ) = 1 by norm_num, ENNReal.rpow_one]
  apply lintegral_congr_ae
  filter_upwards [hΦ] with z hz
  rw [hz, poincareDensity, show (2:ℝ) = (2:ℕ) by norm_num, ENNReal.rpow_natCast,
    ← ofReal_norm_eq_enorm_aux, ← ENNReal.ofReal_pow (norm_nonneg _)]
end
end H1.ShortC2
end
/- H1S1RealRadialTest -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
private structure RealRadialTest (a : ℝ) where
  toFun : ℝ → ℝ
  smooth : ContDiff ℝ 1 toFun
  zero_below : ∀ u < a, toFun u = 0
  zero_above : ∃ b, ∀ u > b, toFun u = 0
private def RealRadialTest.vector {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) : PoincareSpectralSpace q :=
  compactRadialVector hq hn (b := Classical.choose φ.zero_above) ha
    (Complex.ofRealCLM.contDiff.comp φ.smooth) (fun u hu => by
      rcases lt_or_ge u a with h | h
      · simp [φ.zero_below u h]
      · have h' : Classical.choose φ.zero_above < u := lt_of_not_ge fun hh => hu ⟨h, hh⟩
        simp [Classical.choose_spec φ.zero_above u h'])
private theorem RealRadialTest.vector_ae {a : ℝ} (φ : RealRadialTest a) (ha : 0 < a)
    {q : ℕ} (hq : 0 < q) {n : ℤ} (hn : n ≠ 0) :
    (⇑(φ.vector ha hq hn).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (poincareRadialHalfPlane n fun u => (φ.toFun u : ℂ)) :=
  coe_compactRadialVector_ae _ _ _ _ _
private theorem radial_sum_summable {q : ℕ} {n : ℤ} (hn : n ≠ 0) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (z : ℍ) :
    Summable (fun i => poincareRadialHalfPlane n (fun u => (φ.toFun u : ℂ))
      (poincareCosetRep (translationSubgroup q) i • z)) := by
  have hN : 0 < (n.natAbs : ℝ) := by exact_mod_cast Int.natAbs_pos.2 hn
  have hlo (w : ℍ) (hw : poincareRadialHalfPlane n (fun u => (φ.toFun u : ℂ)) w ≠ 0) :
      a/(n.natAbs : ℝ) ≤ w.im := by
    apply (div_le_iff₀ hN).2
    rw [mul_comm]
    by_contra! h
    exact hw (by simp only [poincareRadialHalfPlane, poincareRadialMode,
      φ.zero_below _ h, Complex.ofReal_zero, zero_mul, zero_div])
  obtain ⟨s, hz⟩ := gamma0Poincare_eventually_zero_outside q (div_pos ha hN) _ hlo z
  exact summable_of_ne_finset_zero (s := s) fun i hi => (hz.self_of_nhds i hi)
end
end H1.ShortC2
end
/- H1S1RadialDilation -/
section
open Filter MeasureTheory Set UpperHalfPlane
namespace H1.ShortC2
noncomputable section
private def RealRadialTest.dilate {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) :
    RealRadialTest (a/Y) := by
  refine ⟨fun u => φ.toFun (Y*u)/Real.sqrt Y, ?_, ?_, ?_⟩
  · exact (φ.smooth.comp (contDiff_const.mul contDiff_id)).div_const _
  · intro u hu
    have hl : Y*u < a := by rw [mul_comm]; exact (lt_div_iff₀ hY).1 hu
    simp [φ.zero_below _ hl]
  · obtain ⟨b,hb⟩ := φ.zero_above
    refine ⟨b/Y,fun u hu => ?_⟩
    have h := (div_lt_iff₀ hY).1 hu
    simp [hb _ (by simpa only [mul_comm] using h)]
private theorem RealRadialTest.dilate_apply {a : ℝ} (φ : RealRadialTest a) {Y : ℝ} (hY : 0 < Y) (u : ℝ) :
    (φ.dilate hY).toFun u = φ.toFun (Y*u)/Real.sqrt Y := rfl
end
end H1.ShortC2
end
/- H1S1AbelFamilyDerivative -/
section
open Function Set
namespace H1.ShortC2
noncomputable section
variable {H : Type} [NormedAddCommGroup H] [NormedSpace ℝ H] [ProperSpace H]
private theorem contDiffOn_abelSource_deriv {k : ℕ} {U : Set H} (hU : IsOpen U) {F : H → ℝ → ℝ}
    (hF : ContDiffOn ℝ (k+1:ℕ) (uncurry F) (U ×ˢ univ)) :
    ContDiffOn ℝ (k:ℕ) (fun z : H × ℝ => deriv (F z.1) z.2) (U ×ˢ univ) := by
  let S := U ×ˢ (univ : Set ℝ)
  have hS : IsOpen S := hU.prod isOpen_univ
  let e := ContinuousLinearMap.apply ℝ ℝ ((0:H), (1:ℝ))
  have h := e.contDiff.comp_contDiffOn (hF.fderiv_of_isOpen hS (by rw [Nat.cast_add,Nat.cast_one]))
  refine h.congr ?_
  intro z hz
  let i := ContinuousLinearMap.inr ℝ H ℝ
  have hi : HasDerivAt (fun t : ℝ => (z.1,t)) ((0:H),(1:ℝ)) z.2 := by
    have h := ((i.hasFDerivAt (x := z.2)).add_const (z.1,0)).hasDerivAt
    simpa only [i,ContinuousLinearMap.inr_apply,Prod.mk_add_mk,zero_add,add_zero] using h
  have hDiff : DifferentiableAt ℝ (uncurry F) z :=
    (hF.differentiableOn (by positivity) z hz).differentiableAt (hS.mem_nhds hz)
  have hDer := hDiff.hasFDerivAt.comp_hasDerivAt z.2 hi
  exact hDer.deriv
end
end H1.ShortC2
end
/- H1S1LogRadialTests -/
section
open Filter Function MeasureTheory Real Set
open H1.ShortC2 H1Head.Spectrum
open scoped ContDiff
open scoped ENNReal
namespace H1Spectrum
noncomputable section
private def unitLogWindow (x : ℝ) : ℝ := smoothTransition x * smoothTransition (1-x)
private theorem unitLogWindow_smooth : ContDiff ℝ ∞ unitLogWindow :=
  smoothTransition.contDiff.mul
    (smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))
private def unitLogWindowMass : ℝ := ∫ x in (0:ℝ)..1, unitLogWindow x
private theorem unitLogWindowMass_pos : 0 < unitLogWindowMass :=
  intervalIntegral.intervalIntegral_pos_of_pos_on (unitLogWindow_smooth.continuous.intervalIntegrable _ _)
    (fun _ hx => mul_pos (smoothTransition.pos_of_pos hx.1) (smoothTransition.pos_of_pos (sub_pos.mpr hx.2)))
    zero_lt_one
private def normalizedLogWindow (L δ x : ℝ) : ℝ := unitLogWindow ((x-L)/δ)/(unitLogWindowMass*δ)
private theorem normalizedLogWindow_smooth (L δ : ℝ) : ContDiff ℝ ∞ (normalizedLogWindow L δ) :=
  (unitLogWindow_smooth.comp ((contDiff_id.sub contDiff_const).div_const _)).div_const _
private theorem normalizedLogWindow_support {L δ : ℝ} (hδ : 0 < δ) :
    support (normalizedLogWindow L δ) ⊆ Ioo L (L+δ) := by
  intro x hx
  apply mem_Ioo.mpr
  change normalizedLogWindow L δ x ≠ 0 at hx
  constructor
  · by_contra! he
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr he) hδ.le)])
  · by_contra! he
    have ht : 1 ≤ (x-L)/δ := (le_div_iff₀ hδ).2 (by linarith)
    exact hx (by simp [normalizedLogWindow,unitLogWindow,
      smoothTransition.zero_of_nonpos (sub_nonpos.mpr ht)])
private theorem normalizedLogWindow_nonneg {L δ : ℝ} (hδ : 0 < δ) (x : ℝ) :
    0 ≤ normalizedLogWindow L δ x :=
  div_nonneg (mul_nonneg (smoothTransition.nonneg _) (smoothTransition.nonneg _))
    (mul_nonneg unitLogWindowMass_pos.le hδ.le)
private theorem normalizedLogWindow_mass {L δ : ℝ} (hδ : 0 < δ) :
    (∫ x in L..(L+δ), normalizedLogWindow L δ x) = 1 := by
  simp only [normalizedLogWindow,sub_div,intervalIntegral.integral_div]
  rw [intervalIntegral.integral_comp_div_sub _ hδ.ne',sub_self,
    show (L+δ)/δ-L/δ = 1 by field_simp [hδ.ne']; ring]
  change (δ*unitLogWindowMass)/(unitLogWindowMass*δ) = 1
  field_simp [hδ.ne',unitLogWindowMass_pos.ne']
end
end H1Spectrum
end
/- H1S1SwapCutoffs -/
section
open Function MeasureTheory Real Set H1Spectrum
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
private def swapAbelRatio (w : ℝ) : ℝ := w*normalizedLogWindow 2 1 w
private theorem swapAbelRatio_window_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : normalizedLogWindow 2 1 w = 0 := by
  apply notMem_support.mp
  intro hn
  have h := normalizedLogWindow_support (L := 2) zero_lt_one hn
  exact hw ⟨h.1.le,by simpa only [show (2:ℝ)+1 = 3 by norm_num] using h.2.le⟩
private theorem swapAbelRatio_smooth : ContDiff ℝ ∞ swapAbelRatio := contDiff_id.mul (normalizedLogWindow_smooth 2 1)
private theorem swapAbelRatio_nonneg (w : ℝ) : 0 ≤ swapAbelRatio w := by
  by_cases h : w ∈ Icc (2:ℝ) 3
  · exact mul_nonneg ((by norm_num : (0:ℝ) ≤ 2).trans h.1) (normalizedLogWindow_nonneg zero_lt_one w)
  · simp only [swapAbelRatio,swapAbelRatio_window_zero h,mul_zero,le_rfl]
private theorem swapAbelRatio_zero {w : ℝ} (hw : w ∉ Icc (2:ℝ) 3) : swapAbelRatio w = 0 := by
  simp only [swapAbelRatio,swapAbelRatio_window_zero hw,mul_zero]
private theorem swapAbelRatio_mass : (∫ w in Ioi (0:ℝ), swapAbelRatio w/w) = 1 := by
  calc
    _ = ∫ w in Ioi (0:ℝ), normalizedLogWindow 2 1 w := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro w hw
      dsimp only [swapAbelRatio]
      field_simp [(show 0 < w from hw).ne']
    _ = ∫ w in Icc (2:ℝ) 3, normalizedLogWindow 2 1 w :=
      setIntegral_eq_of_subset_of_forall_sdiff_eq_zero measurableSet_Ioi
        (fun _ hw => (by norm_num : (0:ℝ) < 2).trans_le hw.1)
        (fun _ hw => swapAbelRatio_window_zero hw.2)
    _ = _ := by
      rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le (by norm_num : (2:ℝ) ≤ 3)]
      simpa only [show (2:ℝ)+1 = 3 by norm_num] using normalizedLogWindow_mass (L := 2) zero_lt_one
end
end H1.ShortC2
end
/- H1S1SwappedSliceSupport -/
section
open Function Real Set
open scoped ContDiff
namespace H1.ShortC2
noncomputable section
private def swappedSliceCutoff (u : ℝ) : ℝ := smoothTransition (2048*u-1)*smoothTransition (2-u/24)
private theorem swappedSliceCutoff_smooth : ContDiff ℝ ∞ swappedSliceCutoff := by
  unfold swappedSliceCutoff
  exact (smoothTransition.contDiff.comp (by fun_prop)).mul (smoothTransition.contDiff.comp (by fun_prop))
private theorem swappedSliceCutoff_zero {u : ℝ} (h : u ∉ Icc (1/2048:ℝ) 48) : swappedSliceCutoff u = 0 := by
  rcases le_or_gt (1/2048:ℝ) u with hu | hu
  · have hu' : 48 < u := lt_of_not_ge (fun h' => h ⟨hu,h'⟩)
    simp only [swappedSliceCutoff,smoothTransition.zero_of_nonpos (by linarith only [hu'] : 2-u/24 ≤ 0),mul_zero]
  · simp only [swappedSliceCutoff,smoothTransition.zero_of_nonpos (by linarith only [hu] : 2048*u-1 ≤ 0),zero_mul]
private def swappedSliceReference : RealRadialTest (1/4096:ℝ) :=
  ⟨swapAbelRatio,swapAbelRatio_smooth.of_le (by simp),fun u hu => swapAbelRatio_zero (fun h => by linarith only [hu,h.1]),
    ⟨3,fun u hu => swapAbelRatio_zero (fun h => hu.not_ge h.2)⟩⟩
private theorem swappedSliceReference_properties :
    (∀ u ∉ Icc (1/4096:ℝ) 64, swappedSliceReference.toFun u = 0) ∧
    (∀ u, 0 ≤ swappedSliceReference.toFun u) ∧
    (∃ u ∈ Icc (1/4096:ℝ) 64, 0 < swappedSliceReference.toFun u) := by
  have hz (u : ℝ) (hu : u ∉ Icc (1/4096:ℝ) 64) : swappedSliceReference.toFun u = 0 :=
    swapAbelRatio_zero (fun h => hu (Icc_subset_Icc (by norm_num) (by norm_num) h))
  refine ⟨hz,swapAbelRatio_nonneg,?_⟩
  by_contra! h
  have he (u : ℝ) : swapAbelRatio u = 0 := by
    by_cases hu : u ∈ Icc (1/4096:ℝ) 64
    · exact le_antisymm (h u hu) (swapAbelRatio_nonneg u)
    · exact hz u hu
  have hbad := swapAbelRatio_mass
  simp only [he,zero_div,MeasureTheory.integral_zero,zero_ne_one] at hbad
end
end H1.ShortC2
end
/- H1S1ExceptionalCuspBound -/
section
open Filter Function MeasureTheory Set UpperHalfPlane
open scoped ENNReal NNReal
open H1.ShortC2
namespace H1Spectrum
noncomputable section
private def finiteRadialVector {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) : PoincareSpectralSpace q :=
  ∑ i ∈ s.attach, c i.val • φ.vector ha hq (hs i.val i.property)
private theorem finiteRadialVector_ae {a : ℝ} {q : ℕ} (ha : 0 < a) (hq : 0 < q) (s : Finset ℤ)
    (hs : ∀ n ∈ s, n ≠ 0) (c : ℤ → ℂ) (φ : RealRadialTest a) :
    (⇑(finiteRadialVector ha hq s hs c φ).val : ℍ → ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)]
      gamma0PoincareSeries q (fun z => poincareRadialSeed s c (fun u => (φ.toFun u:ℂ)) (z.re,z.im)) := by
  let v (i : s) := φ.vector ha hq (hs i.val i.property)
  let f (i : s) := c i.val • (v i).val
  have hval : (finiteRadialVector ha hq s hs c φ).val = ∑ i ∈ s.attach, f i := by
    exact map_sum (Submodule.subtype _) (fun i : s => c i.val • v i) s.attach
  rw [hval]
  refine (Lp.coeFn_fun_finsetSum s.attach f).trans ?_
  have hev : ∀ᵐ z ∂volume.restrict (gamma0PoincareDomain q), ∀ i ∈ s.attach,
      f i z = c i.val * gamma0PoincareSeries q
        (poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ))) z := by
    rw [Filter.eventually_all_finset]
    intro i _
    filter_upwards [Lp.coeFn_smul (c i.val) (v i).val, φ.vector_ae ha hq (hs i.val i.property)] with z hu hz
    have hz' : (v i).val z = gamma0PoincareSeries q
        (poincareRadialHalfPlane i.val (fun u => (φ.toFun u : ℂ))) z := hz
    change f i z = _
    have h := hu
    change f i z = (c i.val) • (v i).val z at h
    rw [h,hz',smul_eq_mul]
  filter_upwards [hev] with z hz
  push_cast
  have hSeed (w : ℍ) : poincareRadialSeed s c (fun u => (φ.toFun u:ℂ)) (w.re,w.im) =
      ∑ i ∈ s.attach, c i.val • poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ)) w := by
    unfold poincareRadialSeed
    rw [← Finset.sum_attach]
    apply Finset.sum_congr rfl
    intro i _
    simp only [poincareAmplitude, poincareRadialHalfPlane, poincareRadialMode, smul_eq_mul, div_eq_mul_inv]
    ring
  simp_rw [hSeed]
  let g (i : s) (j : Gamma0CuspIndex q) :=
    poincareRadialHalfPlane i.val (fun u => (φ.toFun u:ℂ))
      (poincareCosetRep (translationSubgroup q) j • z)
  have hg (i : s) : Summable (g i) := radial_sum_summable (hs i.val i.property) ha φ z
  change (∑ i ∈ s.attach, f i z) = ∑' j, ∑ i ∈ s.attach, c i.val • g i j
  rw [Summable.tsum_finsetSum (fun i _ => (hg i).const_smul (c i.val))]
  apply Finset.sum_congr rfl
  intro i hi
  rw [(hg i).tsum_const_smul (c i.val), smul_eq_mul]
  exact hz i hi
end
end H1Spectrum
end
/- H1S1IntervalGramVector -/
section
open Finset MeasureTheory
open H1Spectrum
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
private theorem inner_radial_vectors_eq_gram {q : ℕ} (hq : 0 < q)
    {a : ℝ} (ha : 0 < a) {j n : ℤ} (hj : j ≠ 0) (hn : n ≠ 0)
    (φ ψ : RealRadialTest a) :
    ⟪ψ.vector ha hq (neg_ne_zero.mpr hj),φ.vector ha hq (neg_ne_zero.mpr hn)⟫_ℂ =
      ∫ z in gamma0PoincareDomain q,
        signedPeriodization q n (fun u => (φ.toFun u:ℂ)) z *
          conj (signedPeriodization q j (fun u => (ψ.toFun u:ℂ)) z) := by
  change ⟪(ψ.vector ha hq (neg_ne_zero.mpr hj)).val,(φ.vector ha hq (neg_ne_zero.mpr hn)).val⟫_ℂ = _
  rw [MeasureTheory.L2.inner_def]
  apply integral_congr_ae
  filter_upwards [φ.vector_ae ha hq (neg_ne_zero.mpr hn),ψ.vector_ae ha hq (neg_ne_zero.mpr hj)]
    with z hz₀ hz₁
  rw [hz₀,hz₁]
  rfl
private def negativeIntervalFrequencies (A : ℤ) (I : ℕ) : Finset ℤ :=
  (range I).map ⟨fun i : ℕ => -(A+(i:ℤ)), by
    intro i j h
    have h' : -(A+(i:ℤ)) = -(A+(j:ℤ)) := h
    omega⟩
private theorem negativeIntervalFrequencies_ne_zero {A : ℤ} {I : ℕ}
    (hA : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) :
    ∀ n ∈ negativeIntervalFrequencies A I, n ≠ 0 := by
  intro n hn
  obtain ⟨i,hi,rfl⟩ := mem_map.1 hn
  exact neg_ne_zero.mpr (hA i hi)
end
end H1.ShortC2
end
/- H1S1ExceptionalIntervalAverage -/
section
open Finset MeasureTheory Real Filter
open scoped Topology
open H1Spectrum
open scoped ComplexConjugate
namespace H1.ShortC2
noncomputable section
private theorem radialDilation_diagonal_eq (v : ℝ → ℝ) {Y : ℝ} (hY : 0 < Y) :
    let f (u : ℝ) := ((v (Y*u)/sqrt Y:ℝ):ℂ)
    (∫ u in Set.Ioi (0:ℝ), f u*conj (f u)/((u^2:ℝ):ℂ)) =
      ∫ u in Set.Ioi (0:ℝ), ((v u^2/u^2:ℝ):ℂ) := by
  let F (t : ℝ) := ((v t^2/t^2:ℝ):ℂ)
  let f (u : ℝ) := ((v (Y*u)/sqrt Y:ℝ):ℂ)
  change (∫ u in Set.Ioi (0:ℝ), f u*conj (f u)/((u^2:ℝ):ℂ)) = _
  have he (u : ℝ) (hu : u ∈ Set.Ioi (0:ℝ)) : f u*conj (f u)/((u^2:ℝ):ℂ) = Y • F (Y*u) := by
    change f u*conj ((v (Y*u)/sqrt Y:ℝ):ℂ)/((u^2:ℝ):ℂ) = _
    rw [Complex.conj_ofReal]
    simp only [f,F,Complex.real_smul,← Complex.ofReal_mul,← Complex.ofReal_div]
    congr 1
    have hs : sqrt Y ≠ 0 := (sqrt_pos.2 hY).ne'
    have hU : u ≠ 0 := (show 0 < u from hu).ne'
    rw [← pow_two,div_pow,sq_sqrt hY.le]
    field_simp [hs,hY.ne',hU]
  rw [setIntegral_congr_fun measurableSet_Ioi he,integral_smul,
    integral_comp_mul_left_Ioi' F 0 hY,mul_zero]
private def intervalGramModulusLimit (a b P Y : ℝ) : ℕ :=
  ⌊(2*sqrt (2*b/a)/a)*(P*Y)⌋₊
end
end H1.ShortC2
end
/- H1S1ExceptionalIntervalWeights -/
section
open Finset Real
open H1Spectrum
namespace H1.ShortC2
noncomputable section
private def intervalPoincareMode {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (A : ℤ) (i : ℕ) : PoincareSpectralSpace q :=
  if h : A+(i:ℤ) = 0 then 0 else φ.vector ha hq (neg_ne_zero.mpr h)
private theorem intervalPoincare_weighted_vector_eq {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (A : ℤ) (I : ℕ) (hA : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) (w : ℕ → ℂ) :
    (∑ i ∈ range I,w i • intervalPoincareMode hq ha φ A i) =
      finiteRadialVector ha hq (negativeIntervalFrequencies A I) (negativeIntervalFrequencies_ne_zero hA)
        (fun n => w (Int.toNat (-n-A))) φ := by
  let V (n : ℤ) : PoincareSpectralSpace q := if h : n = 0 then 0 else φ.vector ha hq h
  let W (n : ℤ) := w (Int.toNat (-n-A)) • V n
  have h₀ : finiteRadialVector ha hq (negativeIntervalFrequencies A I) (negativeIntervalFrequencies_ne_zero hA)
      (fun n => w (Int.toNat (-n-A))) φ = ∑ n ∈ (negativeIntervalFrequencies A I).attach, W n.val := by
    unfold finiteRadialVector
    apply sum_congr rfl
    intro n _
    dsimp only [W,V]
    rw [dif_neg (negativeIntervalFrequencies_ne_zero hA n.val n.property)]
  rw [h₀,sum_attach (negativeIntervalFrequencies A I) W,negativeIntervalFrequencies,sum_map]
  apply sum_congr rfl
  intro i hi
  change w i • intervalPoincareMode hq ha φ A i = W (-(A+(i:ℤ)))
  simp only [W,V,intervalPoincareMode,dif_neg (hA i hi),dif_neg (neg_ne_zero.mpr (hA i hi)),neg_neg]
  rw [show A+(i:ℤ)-A = (i:ℤ) by ring,Int.toNat_natCast]
end
end H1.ShortC2
end
/- H1S1SwappedIntervalGram -/
section
open Finset MeasureTheory Real Set
open H1Head.BFI H1Spectrum
open scoped ComplexConjugate InnerProductSpace
namespace H1.ShortC2
noncomputable section
private theorem signedSameCuspOrbitalTerm_zero_of_large {lo hi : ℝ} (hlo : 0 < lo)
    {j n : ℤ} (hn : n ≠ 0) {f g : ℝ → ℂ}
    (hfs : ∀ y ∉ Icc lo hi, f ((n.natAbs:ℝ)*y) = 0)
    (hgs : ∀ y ∉ Icc lo hi, g ((j.natAbs:ℝ)*y) = 0)
    {c : ℕ} (hc : 0 < c) (hK : ⌊sqrt (hi/lo)/lo⌋₊ < c) :
    signedSameCuspOrbitalTerm j n f g c = 0 := by
  let N := (n.natAbs:ℝ)
  let M := (j.natAbs:ℝ)
  have hN : 0 < N := Nat.cast_pos.2 (Int.natAbs_pos.2 hn)
  have hc₀ : 0 < (c:ℝ) := Nat.cast_pos.2 hc
  have hzero (u ξ : ℝ) (hu : 0 < u) : twoCuspRadialIntegrand j n c f g u ξ = 0 := by
    by_contra hne
    let y := u/N
    let D := ξ^2+((c:ℝ)*y)^2
    have hy : 0 < y := div_pos hu hN
    have hD : 0 < D := add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (mul_pos hc₀ hy))
    have hfy : y ∈ Icc lo hi := by
      by_contra hn
      have hz : f u = 0 := by
        have he : N*(u/N) = u := by field_simp [hN.ne']
        exact (congrArg f he.symm).trans (hfs y hn)
      exact hne (by simp only [twoCuspRadialIntegrand,gramUnfoldedIntegrand,hz,zero_mul,smul_zero])
    have hgy : y/D ∈ Icc lo hi := by
      by_contra hn
      have he : gramSecondHeight (M*u/N) ((c:ℝ)*u/N) ξ = M*(y/D) := by
        rw [gramSecondHeight,mul_div_assoc M,mul_div_assoc (c:ℝ),← mul_div_assoc M (u/N) D]
      have hz := (congrArg g he).trans (hgs (y/D) hn)
      exact hne (by
        unfold twoCuspRadialIntegrand gramUnfoldedIntegrand
        dsimp only
        rw [show g (gramSecondHeight ((j.natAbs:ℝ)*u/(n.natAbs:ℝ)) ((c:ℝ)*u/(n.natAbs:ℝ)) ξ) = 0 from hz]
        simp)
    have hDle : D ≤ hi/lo := by
      apply (le_div_iff₀ hlo).2
      rw [mul_comm]
      exact ((le_div_iff₀ hD).1 hgy.1).trans hfy.2
    have hsq : ((c:ℝ)*lo)^2 ≤ hi/lo := calc
      _ ≤ ((c:ℝ)*y)^2 := pow_le_pow_left₀ (mul_nonneg hc₀.le hlo.le)
        (mul_le_mul_of_nonneg_left hfy.1 hc₀.le) 2
      _ ≤ D := le_add_of_nonneg_left (sq_nonneg _)
      _ ≤ _ := hDle
    have hc' : (c:ℝ) ≤ sqrt (hi/lo)/lo := (le_div_iff₀ hlo).2 (by
      have h := sqrt_le_sqrt hsq
      rwa [sqrt_sq (mul_nonneg hc₀.le hlo.le)] at h)
    exact hK.not_ge (Nat.le_floor hc')
  unfold signedSameCuspOrbitalTerm
  rw [dif_neg hc.ne']
  have hInt : (∫ u in Ioi (0:ℝ), ∫ ξ, twoCuspRadialIntegrand j n c f g u ξ) = 0 := by
    rw [setIntegral_congr_fun measurableSet_Ioi (g := fun _ => 0) (fun u hu => by
      simp only [hzero u _ hu,integral_zero]),integral_zero]
  simp only [hInt,mul_zero,smul_zero]
private theorem dilated_test_on_strip {a b P Y N : ℝ}
    (ha : 0 < a) (hab : a ≤ b) (hP : 0 < P) (hY : 0 < Y) (hN : N ∈ Icc P (2*P))
    (φ : RealRadialTest a) (hφ : ∀ u ∉ Icc a b, φ.toFun u = 0)
    (y : ℝ) (hy : y ∉ Icc (a/(2*P*Y)) (b/(P*Y))) : (φ.dilate hY).toFun (N*y) = 0 := by
  have hN₀ := hP.trans_le hN.1
  have hLow : a/(2*P*Y) ≤ a/(Y*N) := by
    apply div_le_div_of_nonneg_left ha.le (mul_pos hY hN₀)
    rw [mul_comm Y N,mul_assoc 2 P Y]
    linarith only [mul_le_mul_of_nonneg_right hN.2 hY.le]
  have hHigh : b/(Y*N) ≤ b/(P*Y) := by
    apply div_le_div_of_nonneg_left (ha.le.trans hab) (mul_pos hP hY)
    rw [mul_comm P Y]
    exact mul_le_mul_of_nonneg_left hN.1 hY.le
  have hz : Y*(N*y) ∉ Icc a b := by
    rintro ⟨hl,hh⟩
    rw [← mul_assoc] at hl hh
    exact hy ⟨hLow.trans ((div_le_iff₀ (mul_pos hY hN₀)).2 (by rwa [mul_comm])),
      ((le_div_iff₀ (mul_pos hY hN₀)).2 (by rwa [mul_comm])).trans hHigh⟩
  rw [RealRadialTest.dilate_apply,hφ _ hz,zero_div]
private theorem sameCusp_interval_pair_eq_diagonal_add_orbital {q : ℕ} (hq : 0 < q)
    {a b P Y : ℝ} (ha : 0 < a) (hab : a ≤ b) (hP : 0 < P) (hY : 0 < Y)
    (A B : ℤ) (I J : ℕ) (hn : ∀ i ∈ range I, A+(i:ℤ) ≠ 0) (hm : ∀ j ∈ range J, B+(j:ℤ) ≠ 0)
    (hI : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Icc P (2*P))
    (hJ : ∀ j ∈ range J, ((B+(j:ℤ)).natAbs:ℝ) ∈ Icc P (2*P))
    (φ ψ : RealRadialTest a) (hφs : ∀ u ∉ Icc a b, φ.toFun u = 0) (hψs : ∀ u ∉ Icc a b, ψ.toFun u = 0)
    {K : ℕ} (hK : intervalGramModulusLimit a b P Y ≤ K) :
    let u := finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hn) (fun _ => 1) (ψ.dilate hY)
    let v := finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies B J)
      (negativeIntervalFrequencies_ne_zero hm) (fun _ => 1) (φ.dilate hY)
    let f (x : ℝ) := ((φ.dilate hY).toFun x:ℂ)
    let g (x : ℝ) := ((ψ.dilate hY).toFun x:ℂ)
    ⟪u,v⟫_ℂ = (∑ i ∈ range I, ∑ j ∈ range J, signedSameCuspRadialDiagonal (A+i) (B+j) f g) +
      ∑ i ∈ range I, ∑ j ∈ range J, ∑ c ∈ (Finset.Icc 1 K).filter (fun c => q ∣ c),
        signedSameCuspOrbitalTerm (A+i) (B+j) f g c := by
  dsimp only
  let lo := a/(2*P*Y)
  let hi := b/(P*Y)
  let f (x : ℝ) := ((φ.dilate hY).toFun x:ℂ)
  let g (x : ℝ) := ((ψ.dilate hY).toFun x:ℂ)
  have hlo : 0 < lo := by dsimp only [lo]; positivity
  have hK₀ : ⌊sqrt (hi/lo)/lo⌋₊ = intervalGramModulusLimit a b P Y := by
    have he : hi/lo = 2*b/a := by dsimp only [hi,lo]; field_simp
    rw [intervalGramModulusLimit,he]
    congr 1
    dsimp only [lo]
    field_simp
  have hf : Continuous f := Complex.continuous_ofReal.comp (φ.dilate hY).smooth.continuous
  have hg : Continuous g := Complex.continuous_ofReal.comp (ψ.dilate hY).smooth.continuous
  have hfS (j : ℕ) (hj : j ∈ range J) (y : ℝ) (hy : y ∉ Icc lo hi) :
      f (((B+(j:ℤ)).natAbs:ℝ)*y) = 0 := by
    simp only [f,dilated_test_on_strip ha hab hP hY (hJ j hj) φ hφs y hy,Complex.ofReal_zero]
  have hgS (i : ℕ) (hi' : i ∈ range I) (y : ℝ) (hy : y ∉ Icc lo hi) :
      g (((A+(i:ℤ)).natAbs:ℝ)*y) = 0 := by
    simp only [g,dilated_test_on_strip ha hab hP hY (hI i hi') ψ hψs y hy,Complex.ofReal_zero]
  rw [← show _ = finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hn) (fun _ => 1) (ψ.dilate hY) from
        by simpa only [one_smul] using intervalPoincare_weighted_vector_eq hq (div_pos ha hY) (ψ.dilate hY) A I hn (fun _ => 1),
    ← show _ = finiteRadialVector (div_pos ha hY) hq (negativeIntervalFrequencies B J)
      (negativeIntervalFrequencies_ne_zero hm) (fun _ => 1) (φ.dilate hY) from
        by simpa only [one_smul] using intervalPoincare_weighted_vector_eq hq (div_pos ha hY) (φ.dilate hY) B J hm (fun _ => 1),
    sum_inner]
  simp_rw [inner_sum,← sum_add_distrib]
  apply sum_congr rfl
  intro i hi'
  apply sum_congr rfl
  intro j hj
  simp only [intervalPoincareMode,dif_neg (hn i hi'),dif_neg (hm j hj)]
  rw [inner_radial_vectors_eq_gram hq (div_pos ha hY) (hn i hi') (hm j hj)]
  change (∫ z in gamma0PoincareDomain q, signedPeriodization q (B+j) f z *
    conj (signedPeriodization q (A+i) g z)) = _
  rw [sameCusp_signed_frequency_gram q (hn i hi') (hm j hj) hf hg hlo (hfS j hj) (hgS i hi')]
  congr 1
  apply sum_subset
  · intro c hc
    exact mem_filter.2 ⟨mem_Icc.2 ⟨(mem_Icc.1 (mem_filter.1 hc).1).1,
      ((mem_Icc.1 (mem_filter.1 hc).1).2.trans (hK₀.symm ▸ hK))⟩,(mem_filter.1 hc).2⟩
  · intro c hc hnot
    have hc' := mem_Icc.1 (mem_filter.1 hc).1
    exact signedSameCuspOrbitalTerm_zero_of_large hlo (hm j hj) (hfS j hj) (hgS i hi')
      (zero_lt_one.trans_le hc'.1) (lt_of_not_ge fun hcK => hnot (mem_filter.2 ⟨mem_Icc.2 ⟨hc'.1,hcK⟩,(mem_filter.1 hc).2⟩))

end
end H1.ShortC2
end
/- H1BTypeIIFullLevelWuLiSmallFactorProfile -/
section
noncomputable section
open Finset Function MeasureTheory Real Set H1Head.BFI H1.ShortC2
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped ComplexConjugate
namespace H1LowTail
private def fouvrySmallFactorProfileSum {u s : ℕ} (K : ℕ) (j n : ℤ) (W : ℝ → ℝ → ℝ) : ℂ :=
  ∑ c ∈ twoCuspModuli u s K, (twoCuspWidth c)⁻¹ •
    (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
      ∫ t in Ioi (0:ℝ), ∫ ξ : ℝ,
        gramUnfoldedIntegrand (n.natAbs:ℝ) (j.natAbs:ℝ) (twoCuspWidth c)
          (-(n:ℝ)/n.natAbs) (-(j:ℝ)/j.natAbs) (fun x y => (W x y:ℂ)) t ξ)
private theorem fouvrySmallFactorProfileSum_prod {u s : ℕ} (K : ℕ) (j n : ℤ) (f g : ℝ → ℝ) :
    fouvrySmallFactorProfileSum (u := u) (s := s) K j n (fun x y => f x*g y) =
      ∑ c ∈ twoCuspModuli u s K, (twoCuspWidth c)⁻¹ •
        (completeKloosterman c.val ((j:ZMod c.val)*(↑(twoCuspLevelUnit c)⁻¹ : ZMod c.val)) n *
          ∫ x in Ioi (0:ℝ), ∫ ξ : ℝ,
            twoCuspRadialIntegrand j n (twoCuspWidth c) (fun x => (f x:ℂ)) (fun y => (g y:ℂ)) x ξ) := by
  simp only [fouvrySmallFactorProfileSum,twoCuspRadialIntegrand,Complex.conj_ofReal,Complex.ofReal_mul]
end H1LowTail
end
end
open Filter Finset Real
open scoped ArithmeticFunction.zeta BigOperators Classical Topology FourierTransform ComplexConjugate
open scoped ContDiff
open Matrix Matrix.SpecialLinearGroup ModularGroup UpperHalfPlane
open Function MeasureTheory Set
open scoped MatrixGroups Pointwise Topology InnerProductSpace ComplexConjugate ContDiff
open scoped Interval
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open scoped NNReal ENNReal
open H1.ShortC2 H1Spectrum
open Filter Finset Real
open scoped Topology Classical BigOperators FourierTransform ContDiff ArithmeticFunction.zeta
open scoped SchwartzMap
open MeasureTheory
open scoped Interval
open UpperHalfPlane MatrixGroups ModularGroup
open scoped MatrixGroups ComplexConjugate Pointwise
open Matrix Matrix.SpecialLinearGroup

open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate
open H1Head.Spectrum

private theorem translation_closure_eq (q : ℕ) :
    (Subgroup.closure {g : effectiveGamma0 q | (g : EffectiveModularGroup) =
        effectiveModularHom ModularGroup.T}) = translationSubgroup q := by
  let t := effectiveTranslation q (Multiplicative.ofAdd (1:ℤ))
  have ht : (t : EffectiveModularGroup) = effectiveModularHom ModularGroup.T := by
    simp [t,effectiveTranslation,integerTranslation]
  have he : {g : effectiveGamma0 q | (g : EffectiveModularGroup) = effectiveModularHom ModularGroup.T} = {t} := by
    ext g
    simp only [Set.mem_setOf_eq,Set.mem_singleton_iff,← ht,Subtype.val_inj]
  rw [he,← Subgroup.zpowers_eq_closure,translationSubgroup]
  have hPow (n : ℤ) : t^n = effectiveTranslation q (Multiplicative.ofAdd n) := by
    rw [show t = effectiveTranslation q (Multiplicative.ofAdd (1:ℤ)) from rfl,← map_zpow]
    apply congrArg (effectiveTranslation q)
    change Multiplicative.ofAdd ((n:ℤ) • (1:ℤ)) = Multiplicative.ofAdd n
    rw [zsmul_eq_mul,mul_one] <;> rfl
  ext g
  rw [Subgroup.mem_zpowers_iff,MonoidHom.mem_range]
  constructor
  · rintro ⟨n,rfl⟩
    exact ⟨Multiplicative.ofAdd n,(hPow n).symm⟩
  · rintro ⟨n,rfl⟩
    exact ⟨n.toAdd,hPow n.toAdd⟩


private theorem periodization_coordinates (q : ℕ) (n : ℤ) (f : ℝ → ℝ) (z : ℍ) :
    let A:=MulAction.toPermHom (SL(2,ℤ)) ℍ
     let G(q:ℕ):=(CongruenceSubgroup.Gamma0 q).map A.rangeRestrict
     let μ(q:ℕ):=volume.restrict (⋃ i:A.range⧸G q,i.out⁻¹ • fdo)
     let U(q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:A.range)=A.rangeRestrict ModularGroup.T}
     let F(q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
      (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
    gamma0PoincareSeries q (poincareRadialHalfPlane n (fun x => (f x:ℂ))) z = F q n f z := by
  intro act G μ U F
  have hT : U q = translationSubgroup q := translation_closure_eq q
  have hterm (w : ℍ) : poincareRadialHalfPlane n (fun x => (f x:ℂ)) w =
      (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ) := by
    unfold poincareRadialHalfPlane poincareRadialMode poincarePhase
    refine congrArg (fun θ : ℂ => (f (n.natAbs*w.im):ℂ)*Complex.exp θ/(sqrt (n.natAbs:ℝ):ℂ)) ?_
    push_cast <;> ring
  simp only [gamma0PoincareSeries,poincareSeries,poincareCosetRep,F]
  change (∑' i:effectiveGamma0 q⧸translationSubgroup q, _) =
    ∑' i:effectiveGamma0 q⧸U q, _
  rw [hT]
  exact tsum_congr (fun i => hterm (i.out⁻¹ • z))

open Filter Finset Real MeasureTheory H1Head.BFI H1.ShortC2 H1Spectrum
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators ContDiff Interval InnerProductSpace ComplexConjugate

private noncomputable def geometricIntervalMassFor {a : ℝ} (ha : 0 < a) (φ : RealRadialTest a)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val)
    (A : ℤ) (I : ℕ) (Y : ℝ) (hY : 0 < Y) : ℝ :=
  ∑ q ∈ Q.attach,‖∑ i ∈ range I,intervalPoincareMode (hq q)
    (div_pos ha hY) (φ.dilate hY) A i‖^2

private noncomputable abbrev geometricIntervalMass :=
  geometricIntervalMassFor (by norm_num : (0:ℝ)<1/4096) swappedSliceReference

private theorem arithmeticReference_eq (x : ℝ) :
    x*smoothTransition (x-2)*smoothTransition (3-x)/
      (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t)) = swappedSliceReference.toFun x := by
  change _ = x*(smoothTransition ((x-2)/1)*smoothTransition (1-(x-2)/1)/
    ((∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))*1))
  rw [div_one,mul_one,show (1:ℝ)-(x-2) = 3-x by ring]
  ring

private theorem reference_orbital (c : ℕ) (j n : ℤ) (Y : ℝ) (hY : 0 < Y) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
     (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
    let G(c:ℕ)(j n:ℤ)(Y:ℝ):ℂ:=
     let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
      let r:=z^2+(w*x/N)^2
      (N/(x^2*sqrt (N*M))) • ((ρ (Y*x)/sqrt Y:ℝ)*(ρ (Y*(M*x/N/r))/sqrt Y:ℝ)*
       Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
    G c j n Y = signedSameCuspOrbitalTerm j n
      (fun x => ((swappedSliceReference.dilate hY).toFun x:ℂ))
      (fun x => ((swappedSliceReference.dilate hY).toFun x:ℂ)) c := by
  intro k ρ G
  have hρ (x : ℝ) : ρ x = swappedSliceReference.toFun x := arithmeticReference_eq x
  have hρ' (x : ℝ) : ρ (Y*x)/sqrt Y = (swappedSliceReference.dilate hY).toFun x := by
    rw [hρ,RealRadialTest.dilate_apply]
  by_cases hc : c = 0
  · simp [G,k,hc,signedSameCuspOrbitalTerm]
  have hc' := Nat.pos_of_ne_zero hc
  simp only [G,k,dif_pos hc',signedSameCuspOrbitalTerm,dif_neg hc,completeKloosterman,
    reciprocalPhase,twoCuspRadialIntegrand,gramUnfoldedIntegrand,gramSecondHeight,gramFourierCharacter,
    gramUnfoldedPhase,hρ',Complex.conj_ofReal,Complex.ofReal_mul] <;> rfl

private theorem gram_cap (P Y : ℝ) :
    ⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊ = intervalGramModulusLimit (1/4096) 64 P Y := by
  unfold intervalGramModulusLimit
  congr 1
  rw [show 2*(64:ℝ)/(1/4096) = 524288 by norm_num]
  ring

private theorem reference_diagonal {Y : ℝ} (hY : 0 < Y) :
    let ρ := swappedSliceReference.toFun
    let f (x : ℝ) := ((swappedSliceReference.dilate hY).toFun x:ℂ)
    (∫ x in Set.Ioi (0:ℝ), f x*conj (f x)/((x^2:ℝ):ℂ)) =
      (∫ x in Set.Ioi (0:ℝ), (ρ x^2/x^2:ℝ):ℂ) :=
  radialDilation_diagonal_eq swappedSliceReference.toFun hY

private theorem geometricIntervalMass_eq {P Y : ℝ} (hP : 0 < P) (hY : 0 < Y)
    (Q : Finset ℕ) (hq : ∀ q : Q, 0 < q.val) (A : ℤ) (I : ℕ)
    (hI : ∀ i ∈ range I, ((A+(i:ℤ)).natAbs:ℝ) ∈ Set.Icc P (2*P)) :
    let k(q:ℕ)(m n:ℤ):=if h:0<q then (letI:NeZero q:=⟨h.ne'⟩;
      ∑ z:ZMod q,ZMod.stdAddChar ((m:ZMod q)*z)*
       (if IsUnit z then ZMod.stdAddChar ((n:ZMod q)*z⁻¹) else 0)) else 0
    let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
     (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
    let G(c:ℕ)(j n:ℤ)(Y:ℝ):ℂ:=
     let w:ℝ:=c;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
     w⁻¹ • (k c j n*∫ x in Set.Ioi (0:ℝ),∫ z:ℝ,
      let r:=z^2+(w*x/N)^2
      (N/(x^2*sqrt (N*M))) • ((ρ (Y*x)/sqrt Y:ℝ)*(ρ (Y*(M*x/N/r))/sqrt Y:ℝ)*
       Complex.exp ((2*π*(z/w*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/r)):ℝ)*Complex.I)))
    let cap(P Y:ℝ):ℕ:=⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
     let M(P Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=
      let d:ℂ:=∫ x in Set.Ioi (0:ℝ),(ρ x^2/x^2:ℝ)
      ∑ q∈Q,‖I*d+∑ i∈range I,∑ j∈range I,
        ∑ c∈(Finset.Icc 1 (cap P Y)).filter (fun c=>q∣c),G c (A+i) (A+j) Y‖
    M P Y Q A I = geometricIntervalMass Q hq A I Y hY := by
  intro k ρ G cap M
  classical
  have hn (i : ℕ) (hi : i ∈ range I) : A+(i:ℤ) ≠ 0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hI i hi).1))
  obtain ⟨hs,h₀,h₁⟩ := swappedSliceReference_properties
  let K := intervalGramModulusLimit (1/4096) 64 P Y
  let φ := swappedSliceReference
  let a : ℝ := 1/4096
  have ha : 0 < a := by norm_num [a]
  let f (x : ℝ) := ((φ.dilate hY).toFun x:ℂ)
  let z := ∫ x in Set.Ioi (0:ℝ),((φ.toFun x^2/x^2:ℝ):ℂ)
  have hρ (x : ℝ) : ρ x = φ.toFun x := arithmeticReference_eq x
  have hdiag : (∑ i ∈ range I,∑ j ∈ range I,signedSameCuspRadialDiagonal (A+i) (A+j) f f) = I*z := by
    have hd (i j : ℕ) : signedSameCuspRadialDiagonal (A+i) (A+j) f f = if i=j then z else 0 := by
      have hEq : A+(i:ℤ) = A+(j:ℤ) ↔ i=j := by omega
      simpa only [signedSameCuspRadialDiagonal,hEq,show
        (∫ x in Set.Ioi (0:ℝ), f x*conj (f x)/((x^2:ℝ):ℂ))=z from reference_diagonal hY]
    simp_rw [hd]
    calc
      _ = ∑ i ∈ range I,z := sum_congr rfl (fun i hi => by simp [hi])
      _ = _ := by simp only [sum_const,card_range,nsmul_eq_mul]
  have hvec (q : Q) :
      let v := ∑ i ∈ range I,intervalPoincareMode (hq q) (div_pos ha hY) (φ.dilate hY) A i
      (‖v‖^2:ℝ) = ‖I*z+∑ i ∈ range I,∑ j ∈ range I,
        ∑ c ∈ (Finset.Icc 1 K).filter (fun c=>q.val∣c),signedSameCuspOrbitalTerm (A+i) (A+j) f f c‖ := by
    intro v
    have hh := sameCusp_interval_pair_eq_diagonal_add_orbital (hq q) ha
      (by norm_num [a] : a ≤ 64) hP hY A A I I hn hn hI hI φ φ hs hs (K := K) le_rfl
    dsimp only at hh
    rw [← show v = finiteRadialVector (div_pos ha hY) (hq q) (negativeIntervalFrequencies A I)
      (negativeIntervalFrequencies_ne_zero hn) (fun _ => 1) (φ.dilate hY) by
        simpa only [v,one_smul] using intervalPoincare_weighted_vector_eq
          (hq q) (div_pos ha hY) (φ.dilate hY) A I hn (fun _ => 1)] at hh
    change ⟪v,v⟫_ℂ = (∑ i ∈ range I,∑ j ∈ range I,signedSameCuspRadialDiagonal (A+i) (A+j) f f) + _ at hh
    rw [inner_self_eq_norm_sq_to_K (𝕜 := ℂ) v,hdiag] at hh
    rw [← hh]
    change ‖v‖^2 = ‖((‖v‖:ℝ):ℂ)^2‖
    rw [norm_pow,Complex.norm_of_nonneg (norm_nonneg v)]
  unfold geometricIntervalMass geometricIntervalMassFor
  dsimp only [M]
  rw [← sum_attach Q]
  refine sum_congr rfl (fun q _ => ?_)
  have he (c : ℕ) (j n : ℤ) : G c j n Y = signedSameCuspOrbitalTerm j n f f c :=
    reference_orbital c j n Y hY
  simp_rw [hρ,show cap P Y=K from gram_cap P Y,he]
  exact (hvec q).symm
private theorem interval_radial_sum_ae {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (A : ℤ) (I : ℕ) (hn : ∀ i ∈ range I,A+(i:ℤ)≠0) :
    let v := ∑ i∈range I,intervalPoincareMode hq ha φ A i
    (⇑v.val : ℍ→ℂ) =ᵐ[volume.restrict (gamma0PoincareDomain q)] (fun z =>
      ∑ i∈range I,gamma0PoincareSeries q
        (poincareRadialHalfPlane (-(A+(i:ℤ))) (fun x => (φ.toFun x:ℂ))) z) := by
  intro v
  have hval : v.val = ∑ i∈range I,(intervalPoincareMode hq ha φ A i).val := by
    exact map_sum (Submodule.subtype _) (fun i=>intervalPoincareMode hq ha φ A i) (range I)
  rw [hval]
  refine (Lp.coeFn_fun_finsetSum _ _).trans ?_
  have hh : ∀ᵐ z ∂volume.restrict (gamma0PoincareDomain q), ∀ i∈range I,
      (intervalPoincareMode hq ha φ A i).val z = gamma0PoincareSeries q
        (poincareRadialHalfPlane (-(A+(i:ℤ))) (fun x => (φ.toFun x:ℂ))) z := by
    rw [Filter.eventually_all_finset]
    intro i hi
    rw [intervalPoincareMode,dif_neg (hn i hi)]
    exact φ.vector_ae ha hq (neg_ne_zero.mpr (hn i hi))
  filter_upwards [hh] with z hz using sum_congr rfl hz

private theorem interval_radial_norm {q : ℕ} (hq : 0 < q) {a : ℝ} (ha : 0 < a)
    (φ : RealRadialTest a) (A : ℤ) (I : ℕ) (hn : ∀ i ∈ range I,A+(i:ℤ)≠0) :
    ‖∑ i∈range I,intervalPoincareMode hq ha φ A i‖^2 = ∫ z in gamma0PoincareDomain q,
      ‖∑ i∈range I,gamma0PoincareSeries q
        (poincareRadialHalfPlane (-(A+(i:ℤ))) (fun x => (φ.toFun x:ℂ))) z‖^2 := by
  let v := ∑ i∈range I,intervalPoincareMode hq ha φ A i
  let F (z : ℍ) := ∑ i∈range I,gamma0PoincareSeries q
        (poincareRadialHalfPlane (-(A+(i:ℤ))) (fun x => (φ.toFun x:ℂ))) z
  change ‖v.val‖^2 = ∫ z in gamma0PoincareDomain q,‖F z‖^2
  have hh : ((‖v.val‖:ℝ):ℂ)^2 = ⟪v.val,v.val⟫_ℂ := (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) v.val).symm
  rw [MeasureTheory.L2.inner_def] at hh
  have he : (∫ z in gamma0PoincareDomain q,⟪v.val z,v.val z⟫_ℂ) =
      ∫ z in gamma0PoincareDomain q,((‖F z‖^2:ℝ):ℂ) := by
    apply integral_congr_ae
    filter_upwards [interval_radial_sum_ae hq ha φ A I hn] with z hz
    rw [hz]
    exact (inner_self_eq_norm_sq_to_K (𝕜:=ℂ) (F z)).trans (Complex.ofReal_pow _ _).symm
  rw [he,integral_complex_ofReal,← Complex.ofReal_pow] at hh
  exact Complex.ofReal_injective hh

private theorem geometric_reference_mass_periodic (Y : ℝ) (hY : 0 < Y) (Q : Finset ℕ)
    (hq : ∀ q : Q,0 < q.val) (A : ℤ) (I : ℕ) (hn : ∀ i∈range I,A+(i:ℤ)≠0) :
    let act:=MulAction.toPermHom (SL(2,ℤ)) ℍ
     let G(q:ℕ):=(CongruenceSubgroup.Gamma0 q).map act.rangeRestrict
     let μ(q:ℕ):=volume.restrict (⋃ i:act.range⧸G q,i.out⁻¹ • fdo)
     let U(q:ℕ):Subgroup (G q):=Subgroup.closure {g|(g:act.range)=act.rangeRestrict ModularGroup.T}
     let F(q:ℕ)(n:ℤ)(f:ℝ→ℝ)(z:ℍ):ℂ:=∑' i:G q⧸U q,let w:ℍ:=i.out⁻¹ • z;
      (f (n.natAbs*w.im):ℂ)*Complex.exp (2*π*Complex.I*n*w.re)/(sqrt (n.natAbs:ℝ):ℂ)
    let ρ(x:ℝ):=x*smoothTransition (x-2)*smoothTransition (3-x)/
     (∫ t in (0:ℝ)..1,smoothTransition t*smoothTransition (1-t))
    let M(Y:ℝ)(Q:Finset ℕ)(A:ℤ)(I:ℕ):ℝ:=∑ q∈Q,∫ z,
     ‖∑ i∈range I,F q (-(A+i)) (fun x=>ρ (Y*x)/sqrt Y) z‖^2 ∂μ q
    M Y Q A I=geometricIntervalMass Q hq A I Y hY := by
  intro act G μ T F ρ M
  unfold geometricIntervalMass geometricIntervalMassFor
  change (∑ q∈Q, _) = _
  rw [← sum_attach Q]
  refine sum_congr rfl (fun q _ => ?_)
  rw [interval_radial_norm (hq q) (div_pos (by norm_num : (0:ℝ)<1/4096) hY)
    (swappedSliceReference.dilate hY) A I hn]
  apply integral_congr_ae
  refine Filter.Eventually.of_forall (fun z => ?_)
  apply congrArg (fun w : ℂ => ‖w‖^2)
  apply sum_congr rfl
  intro i _
  have hρ (x : ℝ) : ρ x = swappedSliceReference.toFun x := arithmeticReference_eq x
  simp only [RealRadialTest.dilate_apply,← hρ]
  exact (periodization_coordinates q.val (-(A+(i:ℤ))) (fun x => ρ (Y*x)/sqrt Y) z).symm

open H1LowTail

private theorem fouvry_orbital_unfold :
  let O (u s K:ℕ)(j n:ℤ)(f g:ℝ→ℝ):ℂ:=
 ∑ b∈((Finset.Icc 1 K).filter (fun c=>s∣c∧u.Coprime c)).attach,
 let c:=b.val;let hb:=Finset.mem_filter.mp b.property
 letI:NeZero c:=⟨(zero_lt_one.trans_le (Finset.mem_Icc.mp hb.1).1).ne'⟩
 let k:=∑ a:ZMod c,if IsUnit a then
 ZMod.stdAddChar ((((j:ZMod c)*(↑((ZMod.unitOfCoprime u hb.2.2)⁻¹):ZMod c))*a)+
 (n:ZMod c)*a⁻¹) else 0
 let C:=↑c*sqrt u;let N:ℝ:=n.natAbs;let M:ℝ:=j.natAbs
 C⁻¹ • (k*∫ x in Set.Ioi (0:ℝ),∫ ξ:ℝ,
 let R:=ξ^2+(C*x/N)^2
 (N/(x^2*sqrt (N*M))) • (((f x*g (M*x/N/R):ℝ):ℂ)*
 Complex.exp ((2*π*(ξ/C*((-(n:ℝ)/N)*N+(-(j:ℝ)/M)*M/R)):ℝ)*Complex.I)))
  ∀ (u s K : ℕ) (j n : ℤ) (f g : ℝ → ℝ),
    O u s K j n f g = fouvrySmallFactorProfileSum (u:=u) (s:=s) K j n (fun x y=>f x*g y) := by
  intro O u s K j n f g
  unfold O fouvrySmallFactorProfileSum twoCuspModuli
  rw [Finset.sum_map]
  refine sum_congr rfl (fun b hb => ?_)
  dsimp only [Function.Embedding.coeFn_mk]
  rw [completeKloosterman_eq]
  rfl


set_option maxRecDepth 3900 in
theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H1_R1_H3_R1_H2_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2
  intro act G μ U F O ρ M M₀ P Y Q A I hP hY hQ hI
  have hq (q : Q) : 0<q.val := hQ q.val q.property
  have hn (i : ℕ) (hi : i∈range I) : A+(i:ℤ)≠0 :=
    Int.natAbs_pos.1 (Nat.cast_pos.1 (hP.trans_le (hI i hi).1))
  have ha := geometricIntervalMass_eq hP hY Q hq A I hI
  have hb := geometric_reference_mass_periodic Y hY Q hq A I hn
  refine Eq.trans ?_ (ha.trans hb.symm)
  let r (x:ℝ) := ρ (Y*x)/sqrt Y
  let K := ⌊8192*sqrt (524288:ℝ)*(P*Y)⌋₊
  let r' := swappedSliceReference.dilate hY
  have hr (x : ℝ) : r x = r'.toFun x := by
    simp only [r,r',RealRadialTest.dilate_apply]
    exact congrArg (fun v : ℝ => v / sqrt Y) (arithmeticReference_eq (Y*x))
  have hOrb (q : ℕ) (j n : ℤ) :
      O 1 q K j n r r = ∑ c∈(Finset.Icc 1 K).filter (fun c=>q∣c),
        signedSameCuspOrbitalTerm j n (fun x=>((r'.toFun x:ℝ):ℂ))
          (fun x=>((r'.toFun x:ℝ):ℂ)) c := by
    rw [show O 1 q K j n r r = fouvrySmallFactorProfileSum (u:=1) (s:=q) K j n
      (fun x y=>r x*r y) from fouvry_orbital_unfold 1 q K j n r r]
    rw [fouvrySmallFactorProfileSum_prod,← twoCuspModuli_map_val_one q,Finset.sum_map]
    refine sum_congr rfl (fun c hc => ?_)
    simp only [Function.Embedding.coeFn_mk, hr]
    exact twoCuspOrbitalTerm_one c j n _ _
  have hTerm (c : ℕ) (j n : ℤ) :=
    reference_orbital c j n Y hY
  dsimp only [M]
  refine sum_congr rfl (fun q hq₀ => congrArg norm ?_)
  congr 1
  refine sum_congr rfl (fun i hi => sum_congr rfl (fun j hj => ?_))
  exact (hOrb q (A+i) (A+j)).trans (sum_congr rfl (fun c hc => (hTerm c (A+i) (A+j)).symm))

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
