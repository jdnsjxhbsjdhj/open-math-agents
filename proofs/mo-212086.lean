import OMAStatements.S_mo_212086
import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Sinc
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.MeasureTheory.Function.AEEqOfIntegral
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Connected.PathConnected

namespace OMA.Proof_mo_212086

open MeasureTheory Set Filter OMA.S_mo_212086
open scoped Topology

/-! ### Section 1: The round unit 2-sphere in `ℝ³` -/

abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

noncomputable def mkE3 (x y z : ℝ) : E3 :=
  (WithLp.equiv 2 (Fin 3 → ℝ)).symm ![x, y, z]

lemma mkE3_apply_0 (x y z : ℝ) : mkE3 x y z 0 = x := rfl
lemma mkE3_apply_1 (x y z : ℝ) : mkE3 x y z 1 = y := rfl
lemma mkE3_apply_2 (x y z : ℝ) : mkE3 x y z 2 = z := rfl

lemma e3_ext {p q : E3} (h0 : p 0 = q 0) (h1 : p 1 = q 1) (h2 : p 2 = q 2) : p = q := by
  ext i
  fin_cases i
  · exact h0
  · exact h1
  · exact h2

lemma norm_sq_e3 (p : E3) : ‖p‖ ^ 2 = p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 := by
  rw [EuclideanSpace.norm_eq, Real.sq_sqrt (Finset.sum_nonneg (fun _ _ => sq_nonneg _))]
  rw [Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs]

lemma inner_e3 (p q : E3) : inner ℝ p q = p 0 * q 0 + p 1 * q 1 + p 2 * q 2 := by
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, mul_comm]

noncomputable def coordCLM (i : Fin 3) : E3 →L[ℝ] ℝ := EuclideanSpace.proj i

lemma contDiff_coord (i : Fin 3) : ContDiff ℝ ⊤ (fun p : E3 => p i) :=
  (coordCLM i).contDiff

lemma contDiff_mkE3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {f g h : X → ℝ}
    (hf : ContDiff ℝ n f) (hg : ContDiff ℝ n g) (hh : ContDiff ℝ n h) :
    ContDiff ℝ n (fun x => mkE3 (f x) (g x) (h x)) := by
  have heq : (fun x => mkE3 (f x) (g x) (h x)) =
      fun x => f x • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        g x • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        h x • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
    funext x
    apply e3_ext <;> simp [mkE3]
  rw [heq]
  exact ((hf.smul contDiff_const).add (hg.smul contDiff_const)).add (hh.smul contDiff_const)

lemma contDiffOn_mkE3 {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : WithTop ℕ∞} {S : Set X} {f g h : X → ℝ}
    (hf : ContDiffOn ℝ n f S) (hg : ContDiffOn ℝ n g S) (hh : ContDiffOn ℝ n h S) :
    ContDiffOn ℝ n (fun x => mkE3 (f x) (g x) (h x)) S := by
  have heq : (fun x => mkE3 (f x) (g x) (h x)) =
      fun x => f x • PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        g x • PiLp.single 2 (1 : Fin 3) (1 : ℝ) +
        h x • PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
    funext x
    apply e3_ext <;> simp [mkE3]
  rw [heq]
  exact ((hf.smul contDiffOn_const).add (hg.smul contDiffOn_const)).add (hh.smul contDiffOn_const)

lemma sderiv_comp (f : ℝ → E3) {g : ℝ → ℝ} {v : E3} {a t : ℝ}
    (hg : HasDerivAt g a t) (hf : HasDerivAt f v (g t)) :
    HasDerivAt (fun s => f (g s)) (a • v) t :=
  hf.scomp t hg

lemma hasDerivAt_deriv_of_contDiffAt2 {γ : ℝ → E3} {t : ℝ} (h : ContDiffAt ℝ 2 γ t) :
    HasDerivAt (deriv γ) (deriv (deriv γ) t) t := by
  have hf : ContDiffAt ℝ 1 (fderiv ℝ γ) t :=
    h.fderiv_right (m := 1) (by norm_num)
  have hd : ContDiffAt ℝ 1 (fun s => fderiv ℝ γ s 1) t :=
    hf.clm_apply contDiffAt_const
  exact (hd.differentiableAt one_ne_zero).hasDerivAt

def unitSphere : Set E3 := {p | ‖p‖ = 1}

noncomputable def northPole : E3 := mkE3 0 0 1
noncomputable def southPole : E3 := mkE3 0 0 (-1)

lemma northPole_mem : northPole ∈ unitSphere := by
  change ‖northPole‖ = 1
  have h : ‖northPole‖ ^ 2 = 1 := by
    rw [norm_sq_e3]; simp [northPole, mkE3]
  nlinarith [norm_nonneg northPole]

lemma southPole_mem : southPole ∈ unitSphere := by
  change ‖southPole‖ = 1
  have h : ‖southPole‖ ^ 2 = 1 := by
    rw [norm_sq_e3]; simp [southPole, mkE3]
  nlinarith [norm_nonneg southPole]

lemma isPreconnected_unitSphere : IsPreconnected unitSphere := by
  have hpc : IsPathConnected unitSphere := by
    refine ⟨northPole, northPole_mem, ?_⟩
    intro p hp
    have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
      rw [← norm_sq_e3, hp]; norm_num
    by_cases hsp : p = southPole
    · subst hsp
      refine ⟨{
        toFun := fun t => mkE3 (Real.sin (Real.pi * t)) 0 (Real.cos (Real.pi * t))
        continuous_toFun := (contDiff_mkE3 (n := ⊤)
          (Real.contDiff_sin.comp (contDiff_const.mul contDiff_id))
          contDiff_const
          (Real.contDiff_cos.comp (contDiff_const.mul contDiff_id))).continuous.comp
            continuous_subtype_val
        source' := by apply e3_ext <;> simp [northPole, mkE3]
        target' := by apply e3_ext <;> simp [southPole, mkE3] }, ?_⟩
      intro t
      change ‖mkE3 _ _ _‖ = 1
      have hsq : ‖mkE3 (Real.sin (Real.pi * t)) 0 (Real.cos (Real.pi * t))‖ ^ 2 = 1 := by
        rw [norm_sq_e3]; simp [mkE3, Real.sin_sq_add_cos_sq]
      nlinarith [norm_nonneg (mkE3 (Real.sin (Real.pi * t)) 0 (Real.cos (Real.pi * t)))]
    · let seg : ℝ → E3 := fun t => (1 - t) • northPole + t • p
      have hseg_ne : ∀ t ∈ Icc (0 : ℝ) 1, seg t ≠ 0 := by
        intro t ht h0
        have h0c : t * p 0 = 0 := by
          have := congr_arg (fun q : E3 => q 0) h0
          simp only [seg, northPole, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            mkE3_apply_0, smul_eq_mul] at this
          linarith
        have h1c : t * p 1 = 0 := by
          have := congr_arg (fun q : E3 => q 1) h0
          simp only [seg, northPole, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            mkE3_apply_1, smul_eq_mul] at this
          linarith
        have h2c : (1 - t) + t * p 2 = 0 := by
          have := congr_arg (fun q : E3 => q 2) h0
          simp only [seg, northPole, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
            mkE3_apply_2, smul_eq_mul] at this
          linarith
        have ht0 : t ≠ 0 := by intro r; subst r; linarith
        have hp0 : p 0 = 0 := (mul_eq_zero.mp h0c).resolve_left ht0
        have hp1 : p 1 = 0 := (mul_eq_zero.mp h1c).resolve_left ht0
        have hp2sq : p 2 ^ 2 = 1 := by nlinarith
        have hp2 : p 2 = -1 := by
          rcases sq_eq_one_iff.mp hp2sq with hp2 | hp2
          · rw [hp2] at h2c; linarith
          · exact hp2
        exact hsp (e3_ext (by simp [hp0, southPole, mkE3])
          (by simp [hp1, southPole, mkE3]) (by simp [hp2, southPole, mkE3]))
      have hcont_seg : Continuous seg :=
        ((continuous_const.sub continuous_id).smul continuous_const).add
          (continuous_id.smul continuous_const)
      refine ⟨{
        toFun := fun t => (‖seg t‖)⁻¹ • seg t
        continuous_toFun := by
          exact (Continuous.inv₀ (hcont_seg.comp continuous_subtype_val).norm
            (fun t => norm_ne_zero_iff.mpr (hseg_ne t.1 t.2))).smul
            (hcont_seg.comp continuous_subtype_val)
        source' := by simp [seg, (show ‖northPole‖ = 1 from northPole_mem)]
        target' := by simp [seg, (show ‖p‖ = 1 from hp)] }, ?_⟩
      intro t
      change ‖(‖seg t.1‖)⁻¹ • seg t.1‖ = 1
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hseg_ne t.1 t.2))]
  exact hpc.isConnected.isPreconnected

lemma unitSphere_chart_pos_z {p : E3} (hp : p ∈ unitSphere) (hp2 : 0 < p 2) :
    ∃ (U V : Set E3) (φ ψ : E3 → E3),
      IsOpen U ∧ IsOpen V ∧ p ∈ U ∧
      MapsTo φ U V ∧ MapsTo ψ V U ∧
      LeftInvOn ψ φ U ∧ RightInvOn ψ φ V ∧
      ContDiffOn ℝ ⊤ φ U ∧ ContDiffOn ℝ ⊤ ψ V ∧
      φ p = 0 ∧
      φ '' (U ∩ unitSphere) = V ∩ {z | ∀ i : Fin 3, 2 ≤ (i : ℕ) → z i = 0} := by
  let U : Set E3 := {q | 0 < q 2}
  let V : Set E3 := {z | 0 < z 2 + 1 - (z 0 + p 0) ^ 2 - (z 1 + p 1) ^ 2}
  let φ : E3 → E3 := fun q => mkE3 (q 0 - p 0) (q 1 - p 1) (q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 1)
  let radFn : E3 → ℝ := fun z => z 2 + 1 - (z 0 + p 0) ^ 2 - (z 1 + p 1) ^ 2
  let ψ : E3 → E3 := fun z => mkE3 (z 0 + p 0) (z 1 + p 1) (Real.sqrt (radFn z))
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [← norm_sq_e3, hp]; norm_num
  have hrad_cd : ContDiff ℝ ⊤ radFn :=
    (((contDiff_coord 2).add contDiff_const).sub
      (((contDiff_coord 0).add contDiff_const).pow 2)).sub
      (((contDiff_coord 1).add contDiff_const).pow 2)
  refine ⟨U, V, φ, ψ, ?_, ?_, hp2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact isOpen_lt continuous_const (contDiff_coord 2).continuous
  · exact isOpen_lt continuous_const hrad_cd.continuous
  · intro q hq
    change 0 < (φ q) 2 + 1 - ((φ q) 0 + p 0) ^ 2 - ((φ q) 1 + p 1) ^ 2
    have hq2 : 0 < q 2 := hq
    simp only [φ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
    nlinarith [sq_pos_of_pos hq2]
  · intro z hz
    change 0 < Real.sqrt (radFn z)
    exact Real.sqrt_pos.mpr hz
  · intro q hq
    have hq2 : 0 < q 2 := hq
    apply e3_ext <;> simp only [ψ, φ, radFn, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
    · ring
    · ring
    · have heq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 - 1 + 1 - (q 0 - p 0 + p 0) ^ 2 -
          (q 1 - p 1 + p 1) ^ 2 = q 2 ^ 2 := by ring
      rw [heq, Real.sqrt_sq hq2.le]
  · intro z hz
    have hz' : 0 < radFn z := hz
    apply e3_ext <;> simp only [φ, ψ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
    · ring
    · ring
    · rw [Real.sq_sqrt hz'.le]
      simp only [radFn]; ring
  · refine (contDiff_mkE3 ((contDiff_coord 0).sub contDiff_const)
      ((contDiff_coord 1).sub contDiff_const) ?_).contDiffOn
    exact ((((contDiff_coord 0).pow 2).add ((contDiff_coord 1).pow 2)).add
      ((contDiff_coord 2).pow 2)).sub contDiff_const
  · refine contDiffOn_mkE3 ((contDiff_coord 0).add contDiff_const).contDiffOn
      ((contDiff_coord 1).add contDiff_const).contDiffOn ?_
    intro z hz
    exact ((Real.contDiffAt_sqrt (ne_of_gt hz)).comp z hrad_cd.contDiffAt).contDiffWithinAt
  · apply e3_ext <;> simp [φ, mkE3, hpsq]
  · ext z
    constructor
    · rintro ⟨q, ⟨hqU, hqS⟩, rfl⟩
      refine ⟨?_, ?_⟩
      · change 0 < (φ q) 2 + 1 - ((φ q) 0 + p 0) ^ 2 - ((φ q) 1 + p 1) ^ 2
        have hq2 : 0 < q 2 := hqU
        simp only [φ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
        nlinarith [sq_pos_of_pos hq2]
      · intro i hi
        have hi2 : i = 2 := by fin_cases i <;> first | rfl | omega
        subst hi2
        have hqsq : q 0 ^ 2 + q 1 ^ 2 + q 2 ^ 2 = 1 := by
          rw [← norm_sq_e3, hqS]; norm_num
        simp [φ, mkE3, hqsq]
    · rintro ⟨hzV, hz0⟩
      refine ⟨ψ z, ⟨Real.sqrt_pos.mpr hzV, ?_⟩, ?_⟩
      · change ‖ψ z‖ = 1
        have hz2 : z 2 = 0 := hz0 2 le_rfl
        have hzV' : 0 < radFn z := hzV
        have hsq : ‖ψ z‖ ^ 2 = 1 := by
          rw [norm_sq_e3]
          simp only [ψ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
          rw [Real.sq_sqrt hzV'.le]
          simp only [radFn, hz2]; ring
        nlinarith [norm_nonneg (ψ z)]
      · have hzV' : 0 < radFn z := hzV
        apply e3_ext <;> simp only [φ, ψ, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
        · ring
        · ring
        · rw [Real.sq_sqrt hzV'.le]; dsimp only [radFn]; ring

lemma exists_orth_pos_z {p : E3} (hp : p ∈ unitSphere) :
    ∃ R : E3 ≃ₗᵢ[ℝ] E3, 0 < R p 2 := by
  have hpsq : p 0 ^ 2 + p 1 ^ 2 + p 2 ^ 2 = 1 := by
    rw [← norm_sq_e3, hp]; norm_num
  have hne : p 0 ≠ 0 ∨ p 1 ≠ 0 ∨ p 2 ≠ 0 := by
    by_contra h
    have h0 : p 0 = 0 := by tauto
    have h1 : p 1 = 0 := by tauto
    have h2 : p 2 = 0 := by tauto
    nlinarith
  have mkPerm : ∀ σ : Equiv.Perm (Fin 3), ∃ R : E3 ≃ₗᵢ[ℝ] E3, ∀ q : E3, R q 2 = q (σ 2) := by
    intro σ
    refine ⟨{
      toFun := fun q => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => q (σ i))
      invFun := fun q => (WithLp.equiv 2 (Fin 3 → ℝ)).symm (fun i => q (σ.symm i))
      left_inv := fun q => by ext i; simp
      right_inv := fun q => by ext i; simp
      map_add' := fun q₁ q₂ => by ext i; simp
      map_smul' := fun c q => by ext i; simp
      norm_map' := fun q => by
        simp only [EuclideanSpace.norm_eq]
        congr 1
        exact Equiv.sum_comp σ (fun i => ‖q i‖ ^ 2) }, fun _ => rfl⟩
  have addSign : ∀ (R : E3 ≃ₗᵢ[ℝ] E3), R p 2 ≠ 0 → ∃ R' : E3 ≃ₗᵢ[ℝ] E3, 0 < R' p 2 := by
    intro R hne2
    rcases lt_or_gt_of_ne hne2 with hlt | hgt
    · exact ⟨R.trans (LinearIsometryEquiv.neg ℝ), by simp; linarith⟩
    · exact ⟨R, hgt⟩
  rcases hne with h0 | h1 | h2
  · obtain ⟨R, hR⟩ := mkPerm (Equiv.swap 0 2)
    exact addSign R (by rw [hR]; simpa using h0)
  · obtain ⟨R, hR⟩ := mkPerm (Equiv.swap 1 2)
    exact addSign R (by rw [hR]; simpa using h1)
  · obtain ⟨R, hR⟩ := mkPerm (Equiv.refl _)
    exact addSign R (by rw [hR]; simpa using h2)

lemma isCompactSmoothSubmanifold_unitSphere : IsCompactSmoothSubmanifold 3 2 unitSphere := by
  refine ⟨by omega, by omega, ⟨northPole, northPole_mem⟩, ?_, isPreconnected_unitSphere, ?_⟩
  · have heq : unitSphere = Metric.sphere (0 : E3) 1 := by
      ext p; simp [unitSphere]
    rw [heq]; exact isCompact_sphere 0 1
  · intro p hp
    obtain ⟨R, hR2⟩ := exists_orth_pos_z hp
    have hRp : R p ∈ unitSphere := by change ‖R p‖ = 1; rw [R.norm_map]; exact hp
    obtain ⟨U, V, φ, ψ, hU, hV, hpU, hφ, hψ, hL, hR, hφs, hψs, hφ0, himg⟩ :=
      unitSphere_chart_pos_z hRp hR2
    refine ⟨R ⁻¹' U, V, φ ∘ R, R.symm ∘ ψ, hU.preimage R.continuous, hV, hpU,
      fun q hq => hφ hq, fun z hz => by simp [hψ hz],
      fun q hq => by simp [Function.comp, hL hq],
      fun z hz => by simp [Function.comp, hR hz],
      hφs.comp R.toContinuousLinearEquiv.contDiff.contDiffOn (fun _ h => h),
      R.symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn hψs,
      hφ0, ?_⟩
    rw [← himg]
    ext z
    simp only [mem_image, Function.comp, mem_inter_iff, mem_preimage]
    constructor
    · rintro ⟨q, ⟨hqU, hqS⟩, rfl⟩
      exact ⟨R q, ⟨hqU, by change ‖R q‖ = 1; rw [R.norm_map]; exact hqS⟩, rfl⟩
    · rintro ⟨q, ⟨hqU, hqS⟩, rfl⟩
      exact ⟨R.symm q, ⟨by simpa using hqU,
        by change ‖R.symm q‖ = 1; rw [R.symm.norm_map]; exact hqS⟩, by simp⟩

lemma mem_tangent_unitSphere {p : E3} (hp : p ∈ unitSphere) (w : E3) :
    w ∈ embeddedTangentSpace unitSphere p ↔ inner ℝ p w = 0 := by
  constructor
  · rintro ⟨c, hc0, hcM, hcd⟩
    have hd : HasDerivAt (fun s => inner ℝ (c s) (c s)) (inner ℝ p w + inner ℝ w p) 0 := by
      simpa [hc0] using hcd.inner ℝ hcd
    have hconst : (fun s => inner ℝ (c s) (c s)) =ᶠ[nhds (0 : ℝ)] fun _ => (1 : ℝ) := by
      filter_upwards [hcM] with s hs
      rw [real_inner_self_eq_norm_sq, hs]; norm_num
    have hd0 : HasDerivAt (fun s => inner ℝ (c s) (c s)) 0 0 :=
      (hasDerivAt_const (0 : ℝ) (1 : ℝ)).congr_of_eventuallyEq hconst
    have hsum : inner ℝ p w + inner ℝ w p = 0 := hd.unique hd0
    have hcomm : inner ℝ w p = inner ℝ p w := real_inner_comm p w
    linarith
  · intro hpw
    by_cases hw : w = 0
    · subst hw
      exact ⟨fun _ => p, rfl, Eventually.of_forall (fun _ => hp), hasDerivAt_const 0 p⟩
    · have hwn : 0 < ‖w‖ := norm_pos_iff.mpr hw
      let c : ℝ → E3 := fun s =>
        Real.cos (s * ‖w‖) • p + (Real.sin (s * ‖w‖) / ‖w‖) • w
      refine ⟨c, by simp [c], Eventually.of_forall (fun s => ?_), ?_⟩
      · change ‖c s‖ = 1
        have hsq : ‖c s‖ ^ 2 = 1 := by
          rw [← real_inner_self_eq_norm_sq]
          have hwp : inner ℝ w p = 0 := by rw [real_inner_comm]; exact hpw
          have hp1 : ‖p‖ = 1 := hp
          simp only [c, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
            RCLike.conj_to_real, hpw, hwp, real_inner_self_eq_norm_sq, hp1]
          have hcs := Real.sin_sq_add_cos_sq (s * ‖w‖)
          field_simp [hwn.ne']
          nlinarith
        nlinarith [norm_nonneg (c s)]
      · have hlin : HasDerivAt (fun s : ℝ => s * ‖w‖) ‖w‖ 0 := by
          simpa using (hasDerivAt_id (0 : ℝ)).mul_const ‖w‖
        have h1 : HasDerivAt (fun s : ℝ => Real.cos (s * ‖w‖)) 0 0 := by
          have hc := (Real.hasDerivAt_cos (0 * ‖w‖)).comp (0 : ℝ) hlin
          rwa [zero_mul, Real.sin_zero, neg_zero, zero_mul] at hc
        have h2 : HasDerivAt (fun s : ℝ => Real.sin (s * ‖w‖) / ‖w‖) 1 0 := by
          have hs := ((Real.hasDerivAt_sin (0 * ‖w‖)).comp (0 : ℝ) hlin).div_const ‖w‖
          rwa [zero_mul, Real.cos_zero, one_mul, div_self hwn.ne'] at hs
        have hsum : HasDerivAt c ((0 : ℝ) • p + (1 : ℝ) • w) 0 :=
          HasDerivAt.add (h1.smul_const p) (h2.smul_const w)
        rwa [zero_smul, one_smul, zero_add] at hsum

/-! ### Section 2: Basic operators and uniqueness on `H¹([0, 1], ℝ³)` -/

noncomputable abbrev μ01 : Measure ℝ := volume.restrict (Icc (0 : ℝ) 1)
abbrev L2Path : Type := Lp E3 2 μ01
abbrev H1 : Type := H1PathSpace 3

lemma mu01_univ : μ01 univ = 1 := by
  simp [μ01, Real.volume_Icc]

instance : IsFiniteMeasure μ01 := ⟨by rw [mu01_univ]; exact ENNReal.one_lt_top⟩

lemma l2_integrable (f : L2Path) : Integrable (f : ℝ → E3) μ01 := by
  have hmem : MemLp (f : ℝ → E3) 2 μ01 := Lp.memLp f
  exact hmem.integrable one_le_two

lemma norm_setIntegral_le_l2 (f : L2Path) (A : Set ℝ) :
    ‖∫ s in A, (f : ℝ → E3) s ∂μ01‖ ≤ ‖f‖ := by
  calc ‖∫ s in A, (f : ℝ → E3) s ∂μ01‖
      ≤ ∫ s in A, ‖(f : ℝ → E3) s‖ ∂μ01 := norm_integral_le_integral_norm _
    _ ≤ ∫ s, ‖(f : ℝ → E3) s‖ ∂μ01 :=
        setIntegral_le_integral (l2_integrable f).norm
          (Eventually.of_forall (fun _ => norm_nonneg _))
    _ ≤ ‖f‖ := by
        have hle := eLpNorm_le_eLpNorm_mul_rpow_measure_univ (p := (1 : ENNReal))
          (q := (2 : ENNReal)) one_le_two (Lp.aestronglyMeasurable f)
        rw [mu01_univ, ENNReal.one_rpow, mul_one,
          eLpNorm_one_eq_lintegral_enorm] at hle
        rw [Lp.norm_def, integral_eq_lintegral_of_nonneg_ae
          (Eventually.of_forall (fun _ => norm_nonneg _))
          (Lp.aestronglyMeasurable f).norm]
        have heq : (∫⁻ a, ENNReal.ofReal ‖(f : ℝ → E3) a‖ ∂μ01) =
            ∫⁻ a, ‖(f : ℝ → E3) a‖ₑ ∂μ01 :=
          lintegral_congr (fun a => ofReal_norm _)
        rw [heq]
        exact ENNReal.toReal_mono (Lp.memLp f).eLpNorm_lt_top.ne hle

lemma h1_norm_snd_le (ξ : H1) : ‖ξ.snd‖ ≤ ‖ξ‖ := by
  have hsq := WithLp.prod_norm_sq_eq_of_L2 ξ
  nlinarith [sq_nonneg ‖ξ.fst‖, norm_nonneg ξ, norm_nonneg ξ.snd]

lemma h1_ext {ξ η : H1} (h1 : ξ.fst = η.fst) (h2 : ξ.snd = η.snd) : ξ = η :=
  (WithLp.equiv 2 (E3 × L2Path)).injective (Prod.ext h1 h2)

noncomputable def setIntCLM (t : ℝ) : L2Path →L[ℝ] E3 :=
  LinearMap.mkContinuous
    { toFun := fun f => ∫ s in Ioc (0 : ℝ) t, (f : ℝ → E3) s ∂μ01
      map_add' := fun f g => by
        rw [← integral_add (l2_integrable f).integrableOn (l2_integrable g).integrableOn]
        exact setIntegral_congr_ae measurableSet_Ioc
          (by filter_upwards [Lp.coeFn_add f g] with s hs _ using hs)
      map_smul' := fun c f => by
        simp only [RingHom.id_apply, ← integral_smul c]
        exact setIntegral_congr_ae measurableSet_Ioc
          (by filter_upwards [Lp.coeFn_smul c f] with s hs _ using hs) }
    1
    (fun f => by simpa using norm_setIntegral_le_l2 f (Ioc 0 t))

noncomputable def pathEvalCLM (t : ℝ) : H1 →L[ℝ] E3 :=
  (WithLp.fstL 2 ℝ E3 L2Path) + (setIntCLM t).comp (WithLp.sndL 2 ℝ E3 L2Path)

lemma pathEval_eq_interval (ξ : H1) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathEval ξ t = ξ.fst + ∫ s in (0 : ℝ)..t, (ξ.snd : ℝ → E3) s := by
  simp only [pathEval]
  congr 1
  rw [intervalIntegral.integral_of_le ht.1, Measure.restrict_restrict measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]

lemma continuousOn_pathEval (ξ : H1) : ContinuousOn (pathEval ξ) (Icc (0 : ℝ) 1) := by
  have hint : IntervalIntegrable (ξ.snd : ℝ → E3) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    exact (l2_integrable ξ.snd).mono_measure
      (Measure.restrict_mono Ioc_subset_Icc_self le_rfl)
  have hprim : ContinuousOn (fun t => ξ.fst + ∫ s in (0 : ℝ)..t, (ξ.snd : ℝ → E3) s)
      (Icc 0 1) :=
    continuousOn_const.add (by simpa [uIcc_of_le (zero_le_one : (0 : ℝ) ≤ 1)] using
      intervalIntegral.continuousOn_primitive_interval' hint (left_mem_uIcc))
  exact hprim.congr (fun t ht => pathEval_eq_interval ξ ht)

lemma h1_eq_of_pathEval_eq {ξ η : H1}
    (h : ∀ t ∈ Icc (0 : ℝ) 1, pathEval ξ t = pathEval η t) : ξ = η := by
  have hfst : ξ.fst = η.fst := by
    have h0 := h 0 ⟨le_rfl, zero_le_one⟩
    simpa [pathEval] using h0
  have hsnd : ξ.snd = η.snd := by
    rw [← sub_eq_zero]
    let d : L2Path := ξ.snd - η.snd
    have hd_int : Integrable (d : ℝ → E3) μ01 := l2_integrable d
    have hIoc0 : ∀ t ∈ Icc (0 : ℝ) 1, ∫ s in Ioc (0 : ℝ) t, (d : ℝ → E3) s ∂μ01 = 0 := by
      intro t ht
      have hsub : ∫ s in Ioc (0 : ℝ) t, (d : ℝ → E3) s ∂μ01 =
          (∫ s in Ioc (0 : ℝ) t, (ξ.snd : ℝ → E3) s ∂μ01) -
          (∫ s in Ioc (0 : ℝ) t, (η.snd : ℝ → E3) s ∂μ01) := by
        rw [← integral_sub (l2_integrable ξ.snd).integrableOn
          (l2_integrable η.snd).integrableOn]
        refine setIntegral_congr_ae measurableSet_Ioc ?_
        filter_upwards [Lp.coeFn_sub ξ.snd η.snd] with s hs _
        exact hs
      have ht' := h t ht
      simp only [pathEval, hfst, add_right_inj] at ht'
      rw [hsub, ht', sub_self]
    have hIoc_all : ∀ a b : ℝ, ∫ s in Ioc a b, (d : ℝ → E3) s ∂μ01 = 0 := by
      intro a b
      by_cases hab : a < b
      · let a' : ℝ := max 0 (min 1 a)
        let b' : ℝ := max 0 (min 1 b)
        have ha' : a' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have hb' : b' ∈ Icc (0 : ℝ) 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
        have hab' : a' ≤ b' := max_le_max_left 0 (min_le_min_left 1 hab.le)
        have hset : (Ioc a b ∩ Icc (0 : ℝ) 1 : Set ℝ) =ᵐ[volume]
            (Ioc a' b' ∩ Icc (0 : ℝ) 1 : Set ℝ) := by
          have hsub1 : (Ioc a b ∩ Icc (0 : ℝ) 1) \ (Ioc a' b' ∩ Icc (0 : ℝ) 1) ⊆ {(0 : ℝ)} := by
            rintro s ⟨⟨⟨hsa, hsb⟩, ⟨hs0, hs1⟩⟩, hnot⟩
            change s = 0
            by_contra hsne
            have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hsne)
            have ha's : a' < s := max_lt hspos ((min_le_right 1 a).trans_lt hsa)
            have hsb' : s ≤ b' := le_max_of_le_right (le_min hs1 hsb)
            exact hnot ⟨⟨ha's, hsb'⟩, ⟨hs0, hs1⟩⟩
          have hsub2 : (Ioc a' b' ∩ Icc (0 : ℝ) 1) \ (Ioc a b ∩ Icc (0 : ℝ) 1) = ∅ := by
            ext s
            constructor
            · rintro ⟨⟨⟨ha's, hsb'⟩, ⟨hs0, hs1⟩⟩, hnot⟩
              have hspos : 0 < s := (le_max_left 0 _).trans_lt ha's
              have hmin_a : min 1 a < s := (le_max_right 0 _).trans_lt ha's
              have hsa : a < s := by
                rcases le_total 1 a with h1a | ha1
                · rw [min_eq_left h1a] at hmin_a; linarith
                · rwa [min_eq_right ha1] at hmin_a
              have hmin_b : s ≤ min 1 b := by
                rcases le_max_iff.mp hsb' with h0 | hmb
                · linarith
                · exact hmb
              exact hnot ⟨⟨hsa, hmin_b.trans (min_le_right 1 b)⟩, ⟨hs0, hs1⟩⟩
            · exact False.elim
          rw [ae_eq_set]
          exact ⟨measure_mono_null hsub1 (by simp), by simp [hsub2]⟩
        have hcongr : ∫ s in Ioc a b, (d : ℝ → E3) s ∂μ01 =
            ∫ s in Ioc a' b', (d : ℝ → E3) s ∂μ01 := by
          simp only [μ01, Measure.restrict_restrict measurableSet_Ioc]
          exact setIntegral_congr_set hset
        rw [hcongr]
        have hunion : Ioc (0 : ℝ) a' ∪ Ioc a' b' = Ioc (0 : ℝ) b' :=
          Ioc_union_Ioc_eq_Ioc ha'.1 hab'
        have hdisj : Disjoint (Ioc (0 : ℝ) a') (Ioc a' b') := Ioc_disjoint_Ioc_of_le le_rfl
        have hadd := setIntegral_union hdisj measurableSet_Ioc
          hd_int.integrableOn hd_int.integrableOn
        rw [hunion, hIoc0 b' hb', hIoc0 a' ha', zero_add] at hadd
        exact hadd.symm
      · rw [Ioc_eq_empty hab, setIntegral_empty]
    have huniv0 : ∫ s, (d : ℝ → E3) s ∂μ01 = 0 := by
      rw [← setIntegral_univ]
      have hset : (Ioc (0 : ℝ) 1 : Set ℝ) =ᵐ[μ01] univ := by
        have hdiff : (univ \ Ioc (0 : ℝ) 1) ∩ Icc (0 : ℝ) 1 = {(0 : ℝ)} := by
          ext s
          constructor
          · rintro ⟨⟨_, h1⟩, ⟨h2, h3⟩⟩
            change s = 0
            by_contra hs0
            exact h1 ⟨lt_of_le_of_ne h2 (Ne.symm hs0), h3⟩
          · rintro rfl
            exact ⟨⟨mem_univ 0, fun h0 => lt_irrefl 0 h0.1⟩, ⟨le_rfl, zero_le_one⟩⟩
        rw [ae_eq_set]
        refine ⟨by simp, ?_⟩
        simp [μ01, Measure.restrict_apply (MeasurableSet.univ.diff measurableSet_Ioc), hdiff]
      rw [← setIntegral_congr_set hset]
      exact hIoc0 1 ⟨zero_le_one, le_rfl⟩
    have hall_meas : ∀ S : Set ℝ, MeasurableSet S → ∫ s in S, (d : ℝ → E3) s ∂μ01 = 0 := by
      intro S hS
      let gen : Set (Set ℝ) := {T | ∃ a b : ℝ, a < b ∧ Ioc a b = T}
      have hgen : (inferInstance : MeasurableSpace ℝ) = MeasurableSpace.generateFrom gen := by
        rw [Real.measurableSpace, borel_eq_generateFrom_Ioc (α := ℝ)]
      have hpi : IsPiSystem gen := by
        rintro _ ⟨a, b, _, rfl⟩ _ ⟨c, e, _, rfl⟩ ⟨x, hx⟩
        rw [Ioc_inter_Ioc] at hx ⊢
        exact ⟨max a c, min b e, lt_of_lt_of_le hx.1 hx.2, rfl⟩
      refine MeasurableSpace.induction_on_inter
        (C := fun T _ => ∫ s in T, (d : ℝ → E3) s ∂μ01 = 0)
        hgen hpi (by simp) ?_ ?_ ?_ S hS
      · rintro _ ⟨a, b, _, rfl⟩; exact hIoc_all a b
      · intro T hT hT0
        have hadd : (∫ s in T, (d : ℝ → E3) s ∂μ01) + (∫ s in Tᶜ, (d : ℝ → E3) s ∂μ01) =
            ∫ s, (d : ℝ → E3) s ∂μ01 := integral_add_compl hT hd_int
        rw [hT0, zero_add, huniv0] at hadd
        exact hadd
      · intro f hdisj hf hf0
        have hu : ∫ s in ⋃ i, f i, (d : ℝ → E3) s ∂μ01 =
            ∑' i, ∫ s in f i, (d : ℝ → E3) s ∂μ01 :=
          integral_iUnion hf hdisj hd_int.integrableOn
        rw [hu]; simp [hf0]
    have hae : (d : ℝ → E3) =ᵐ[μ01] 0 :=
      hd_int.ae_eq_zero_of_forall_setIntegral_eq_zero (fun S hS _ => hall_meas S hS)
    exact Lp.ext_iff.mpr (hae.trans (Lp.coeFn_zero E3 2 μ01).symm)
  exact h1_ext hfst hsnd

noncomputable def segEnergy (A : Set ℝ) (ξ : H1) : ℝ :=
  (1 / 2 : ℝ) * ∫ s in A, ‖(ξ.snd : ℝ → E3) s‖ ^ 2 ∂μ01

noncomputable abbrev seg1Energy : H1 → ℝ := segEnergy (Icc 0 (1 / 2))
noncomputable abbrev seg2Energy : H1 → ℝ := segEnergy (Ioc (1 / 2) 1)

lemma setIntegral_norm_sq_le (A : Set ℝ) (f : L2Path) :
    ∫ s in A, ‖(f : ℝ → E3) s‖ ^ 2 ∂μ01 ≤ ‖f‖ ^ 2 := by
  have hint : Integrable (fun s => ‖(f : ℝ → E3) s‖ ^ 2) μ01 := (Lp.memLp f).integrable_norm_pow
    two_ne_zero
  calc ∫ s in A, ‖(f : ℝ → E3) s‖ ^ 2 ∂μ01
      ≤ ∫ s, ‖(f : ℝ → E3) s‖ ^ 2 ∂μ01 :=
        setIntegral_le_integral hint (Eventually.of_forall (fun _ => sq_nonneg _))
    _ = ‖f‖ ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
        exact integral_congr_ae
          (Eventually.of_forall (fun _ => (real_inner_self_eq_norm_sq _).symm))

lemma differentiable_segEnergy (A : Set ℝ) (hA : MeasurableSet A) :
    Differentiable ℝ (segEnergy A) := by
  intro ξ
  have hint_inner : ∀ g : L2Path,
      Integrable (fun s => inner ℝ ((ξ.snd : ℝ → E3) s) ((g : ℝ → E3) s)) μ01 :=
    fun g => L2.integrable_inner ξ.snd g
  let L : H1 →L[ℝ] ℝ := LinearMap.mkContinuous
    { toFun := fun h => ∫ s in A, inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s) ∂μ01
      map_add' := fun u v => by
        rw [← integral_add (hint_inner u.snd).integrableOn (hint_inner v.snd).integrableOn]
        refine setIntegral_congr_ae hA ?_
        filter_upwards [Lp.coeFn_add u.snd v.snd] with s hs _
        change inner ℝ _ (((u.snd + v.snd : L2Path) : ℝ → E3) s) = _
        rw [hs, Pi.add_apply, inner_add_right]
      map_smul' := fun c u => by
        simp only [RingHom.id_apply, ← integral_smul c, smul_eq_mul]
        refine setIntegral_congr_ae hA ?_
        filter_upwards [Lp.coeFn_smul c u.snd] with s hs _
        change inner ℝ _ (((c • u.snd : L2Path) : ℝ → E3) s) = _
        rw [hs, Pi.smul_apply, inner_smul_right] }
    (‖ξ.snd‖ + 1)
    (fun h => by
      have hle : ‖∫ s in A, inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s) ∂μ01‖ ≤
          (‖ξ.snd‖ + 1) * ‖h‖ := by
        calc ‖∫ s in A, inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s) ∂μ01‖
            ≤ ∫ s in A, ‖inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s)‖ ∂μ01 :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ s, ‖inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s)‖ ∂μ01 :=
              setIntegral_le_integral (hint_inner h.snd).norm
                (Eventually.of_forall (fun _ => norm_nonneg _))
          _ ≤ ‖ξ.snd‖ * ‖h.snd‖ := by
              have hcs : ∀ s, ‖inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s)‖ ≤
                  ‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖ :=
                fun s => norm_inner_le_norm _ _
              have hmul : Integrable (fun s => ‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖)
                  μ01 := MeasureTheory.MemLp.integrable_mul (Lp.memLp ξ.snd).norm
                (Lp.memLp h.snd).norm
              calc ∫ s, ‖inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s)‖ ∂μ01
                  ≤ ∫ s, ‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖ ∂μ01 :=
                    integral_mono (hint_inner h.snd).norm hmul hcs
                _ ≤ ‖ξ.snd‖ * ‖h.snd‖ := by
                    have hsub : 0 ≤ ∫ s, (‖h.snd‖ * ‖(ξ.snd : ℝ → E3) s‖ -
                        ‖ξ.snd‖ * ‖(h.snd : ℝ → E3) s‖) ^ 2 ∂μ01 :=
                      integral_nonneg (fun _ => sq_nonneg _)
                    by_cases h0 : ‖ξ.snd‖ = 0 ∨ ‖h.snd‖ = 0
                    · rcases h0 with hx | hh
                      · have hx0 : ξ.snd = 0 := norm_eq_zero.mp hx
                        rw [hx, zero_mul]
                        have : ∫ s, ‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖ ∂μ01 = 0 :=
                          integral_eq_zero_of_ae (by
                            filter_upwards [hx0 ▸ Lp.coeFn_zero E3 2 μ01] with s hs
                            change ‖(ξ.snd : ℝ → E3) s‖ * _ = 0
                            rw [hs, Pi.zero_apply, norm_zero, zero_mul])
                        linarith
                      · have hh0 : h.snd = 0 := norm_eq_zero.mp hh
                        rw [hh, mul_zero]
                        have : ∫ s, ‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖ ∂μ01 = 0 :=
                          integral_eq_zero_of_ae (by
                            filter_upwards [hh0 ▸ Lp.coeFn_zero E3 2 μ01] with s hs
                            change _ * ‖(h.snd : ℝ → E3) s‖ = 0
                            rw [hs, Pi.zero_apply, norm_zero, mul_zero])
                        linarith
                    · have hxp : 0 < ‖ξ.snd‖ :=
                        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun e => h0 (Or.inl e)))
                      have hhp : 0 < ‖h.snd‖ :=
                        lt_of_le_of_ne (norm_nonneg _) (Ne.symm (fun e => h0 (Or.inr e)))
                      have hnx : Integrable (fun s => ‖(ξ.snd : ℝ → E3) s‖ ^ 2) μ01 :=
                        (Lp.memLp ξ.snd).integrable_norm_pow two_ne_zero
                      have hnh : Integrable (fun s => ‖(h.snd : ℝ → E3) s‖ ^ 2) μ01 :=
                        (Lp.memLp h.snd).integrable_norm_pow two_ne_zero
                      have hix : ∫ s, ‖(ξ.snd : ℝ → E3) s‖ ^ 2 ∂μ01 = ‖ξ.snd‖ ^ 2 := by
                        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                        exact integral_congr_ae
                          (Eventually.of_forall (fun _ => (real_inner_self_eq_norm_sq _).symm))
                      have hih : ∫ s, ‖(h.snd : ℝ → E3) s‖ ^ 2 ∂μ01 = ‖h.snd‖ ^ 2 := by
                        rw [← real_inner_self_eq_norm_sq, L2.inner_def]
                        exact integral_congr_ae
                          (Eventually.of_forall (fun _ => (real_inner_self_eq_norm_sq _).symm))
                      have hexp : ∫ s, (‖h.snd‖ * ‖(ξ.snd : ℝ → E3) s‖ -
                          ‖ξ.snd‖ * ‖(h.snd : ℝ → E3) s‖) ^ 2 ∂μ01 =
                          ‖h.snd‖ ^ 2 * ‖ξ.snd‖ ^ 2 -
                          2 * (‖ξ.snd‖ * ‖h.snd‖) *
                            (∫ s, ‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖ ∂μ01) +
                          ‖ξ.snd‖ ^ 2 * ‖h.snd‖ ^ 2 := by
                        have hfn : (fun s => (‖h.snd‖ * ‖(ξ.snd : ℝ → E3) s‖ -
                            ‖ξ.snd‖ * ‖(h.snd : ℝ → E3) s‖) ^ 2) = fun s =>
                            (‖h.snd‖ ^ 2 * ‖(ξ.snd : ℝ → E3) s‖ ^ 2 -
                              2 * (‖ξ.snd‖ * ‖h.snd‖) *
                                (‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖)) +
                              ‖ξ.snd‖ ^ 2 * ‖(h.snd : ℝ → E3) s‖ ^ 2 := by
                          funext s; ring
                        have h1i : Integrable (fun s => ‖h.snd‖ ^ 2 * ‖(ξ.snd : ℝ → E3) s‖ ^ 2)
                            μ01 := hnx.const_mul _
                        have h2i : Integrable (fun s => 2 * (‖ξ.snd‖ * ‖h.snd‖) *
                            (‖(ξ.snd : ℝ → E3) s‖ * ‖(h.snd : ℝ → E3) s‖)) μ01 := hmul.const_mul _
                        have h3i : Integrable (fun s => ‖ξ.snd‖ ^ 2 * ‖(h.snd : ℝ → E3) s‖ ^ 2)
                            μ01 := hnh.const_mul _
                        have ha1 := integral_add (h1i.sub h2i) h3i
                        have ha2 := integral_sub h1i h2i
                        dsimp only [Pi.add_apply, Pi.sub_apply] at ha1 ha2
                        rw [hfn, ha1, ha2,
                          integral_const_mul, integral_const_mul, integral_const_mul, hix, hih]
                      rw [hexp] at hsub
                      have hprod : 0 < ‖ξ.snd‖ * ‖h.snd‖ := mul_pos hxp hhp
                      nlinarith
          _ ≤ (‖ξ.snd‖ + 1) * ‖h‖ :=
              mul_le_mul (by linarith) (h1_norm_snd_le h) (norm_nonneg _)
                (by linarith [norm_nonneg ξ.snd])
      exact hle)
  have hfderiv : HasFDerivAt (segEnergy A) L ξ := by
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    rw [Asymptotics.isLittleO_iff]
    intro c hc
    filter_upwards [Metric.ball_mem_nhds (0 : H1) (by positivity : 0 < 2 * c)] with h hh
    have hrem : segEnergy A (ξ + h) - segEnergy A ξ - L h =
        (1 / 2 : ℝ) * ∫ s in A, ‖(h.snd : ℝ → E3) s‖ ^ 2 ∂μ01 := by
      have hi1 := ((Lp.memLp (ξ.snd + h.snd)).integrable_norm_pow two_ne_zero).integrableOn (s := A)
      have hi2 := ((Lp.memLp ξ.snd).integrable_norm_pow two_ne_zero).integrableOn (s := A)
      have hi3 := (hint_inner h.snd).integrableOn (s := A)
      change (1 / 2 : ℝ) * ∫ s in A, ‖((ξ.snd + h.snd : L2Path) : ℝ → E3) s‖ ^ 2 ∂μ01 -
        (1 / 2 : ℝ) * ∫ s in A, ‖(ξ.snd : ℝ → E3) s‖ ^ 2 ∂μ01 -
        ∫ s in A, inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s) ∂μ01 = _
      have hcomb : (1 / 2 : ℝ) * ∫ s in A, ‖((ξ.snd + h.snd : L2Path) : ℝ → E3) s‖ ^ 2 ∂μ01 -
          (1 / 2 : ℝ) * ∫ s in A, ‖(ξ.snd : ℝ → E3) s‖ ^ 2 ∂μ01 -
          ∫ s in A, inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s) ∂μ01 =
          ∫ s in A, ((1 / 2 : ℝ) * ‖((ξ.snd + h.snd : L2Path) : ℝ → E3) s‖ ^ 2 -
            (1 / 2 : ℝ) * ‖(ξ.snd : ℝ → E3) s‖ ^ 2 -
            inner ℝ ((ξ.snd : ℝ → E3) s) ((h.snd : ℝ → E3) s)) ∂μ01 := by
        have hj1 : IntegrableOn (fun s =>
            (1 / 2 : ℝ) * ‖((ξ.snd + h.snd : L2Path) : ℝ → E3) s‖ ^ 2) A μ01 := hi1.const_mul _
        have hj2 : IntegrableOn (fun s =>
            (1 / 2 : ℝ) * ‖(ξ.snd : ℝ → E3) s‖ ^ 2) A μ01 := hi2.const_mul _
        have hs1 := integral_sub (hj1.sub hj2) hi3
        have hs2 := integral_sub hj1 hj2
        dsimp only [Pi.sub_apply] at hs1 hs2
        rw [hs1, hs2, integral_const_mul, integral_const_mul]
      rw [hcomb, ← integral_const_mul]
      refine setIntegral_congr_ae hA ?_
      filter_upwards [Lp.coeFn_add ξ.snd h.snd] with s hs _
      rw [hs, Pi.add_apply, norm_add_sq_real]
      ring
    rw [hrem, Real.norm_of_nonneg (mul_nonneg (by norm_num)
      (setIntegral_nonneg hA (fun _ _ => sq_nonneg _)))]
    have hlt : ‖h‖ ≤ 2 * c := (by simpa using hh : ‖h‖ < 2 * c).le
    calc (1 / 2 : ℝ) * ∫ s in A, ‖(h.snd : ℝ → E3) s‖ ^ 2 ∂μ01
        ≤ (1 / 2 : ℝ) * ‖h.snd‖ ^ 2 :=
          mul_le_mul_of_nonneg_left (setIntegral_norm_sq_le A h.snd) (by norm_num)
      _ ≤ (1 / 2 : ℝ) * ‖h‖ ^ 2 :=
          mul_le_mul_of_nonneg_left
            (pow_le_pow_left₀ (norm_nonneg _) (h1_norm_snd_le h) 2) (by norm_num)
      _ = ((1 / 2 : ℝ) * ‖h‖) * ‖h‖ := by ring
      _ ≤ c * ‖h‖ := mul_le_mul_of_nonneg_right (by linarith) (norm_nonneg h)
  exact hfderiv.differentiableAt

/-! ### Section 3: Geodesics and two-segment broken geodesics on `S²` -/

noncomputable def rad2 (u : ℝ × ℝ) : ℝ := Real.sqrt (u.1 ^ 2 + u.2 ^ 2)

noncomputable def horiz (u : ℝ × ℝ) : E3 := mkE3 u.1 u.2 0

lemma norm_sq_horiz (u : ℝ × ℝ) : ‖horiz u‖ ^ 2 = rad2 u ^ 2 := by
  rw [norm_sq_e3, rad2, Real.sq_sqrt (by positivity)]
  simp [horiz, mkE3]

lemma rad2_nonneg (u : ℝ × ℝ) : 0 ≤ rad2 u := Real.sqrt_nonneg _

noncomputable def geoCurve (p : E3) (v : E3) (α : ℝ) : E3 :=
  Real.cos (α * ‖v‖) • p + (α * Real.sinc (α * ‖v‖)) • v

noncomputable def geoVel (p : E3) (v : E3) (α : ℝ) : E3 :=
  (-‖v‖ * Real.sin (α * ‖v‖)) • p + Real.cos (α * ‖v‖) • v

lemma alpha_sinc_mul_norm (α r : ℝ) (hr : r ≠ 0) :
    α * Real.sinc (α * r) = Real.sin (α * r) / r := by
  by_cases hα : α = 0
  · simp [hα]
  · rw [Real.sinc_of_ne_zero (mul_ne_zero hα hr)]
    field_simp [hα, hr]

lemma hasDerivAt_geoCurve (p v : E3) (α : ℝ) :
    HasDerivAt (geoCurve p v) (geoVel p v α) α := by
  by_cases hv : v = 0
  · subst hv
    have heq : geoCurve p 0 = fun _ => p := by funext t; simp [geoCurve]
    have hveq : geoVel p 0 α = 0 := by simp [geoVel]
    rw [heq, hveq]; exact hasDerivAt_const α p
  · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have heq : geoCurve p v = fun t =>
        Real.cos (t * ‖v‖) • p + (Real.sin (t * ‖v‖) / ‖v‖) • v := by
      funext t; simp only [geoCurve, alpha_sinc_mul_norm t ‖v‖ hr]
    rw [heq]
    have hlin : HasDerivAt (fun t : ℝ => t * ‖v‖) ‖v‖ α := by
      simpa using (hasDerivAt_id α).mul_const ‖v‖
    have h1 : HasDerivAt (fun t : ℝ => Real.cos (t * ‖v‖)) (-‖v‖ * Real.sin (α * ‖v‖)) α := by
      have hc := (Real.hasDerivAt_cos (α * ‖v‖)).comp α hlin
      have hv1 : -Real.sin (α * ‖v‖) * ‖v‖ = -‖v‖ * Real.sin (α * ‖v‖) := by ring
      rwa [hv1] at hc
    have h2 : HasDerivAt (fun t : ℝ => Real.sin (t * ‖v‖) / ‖v‖) (Real.cos (α * ‖v‖)) α := by
      have hs := ((Real.hasDerivAt_sin (α * ‖v‖)).comp α hlin).div_const ‖v‖
      rwa [mul_div_cancel_right₀ _ hr] at hs
    exact (h1.smul_const p).add (h2.smul_const v)

lemma hasDerivAt_geoVel (p v : E3) (α : ℝ) :
    HasDerivAt (geoVel p v) (-(‖v‖ ^ 2) • geoCurve p v α) α := by
  by_cases hv : v = 0
  · subst hv
    have heq : geoVel p 0 = fun _ => 0 := by funext t; simp [geoVel]
    have hveq : -(‖(0 : E3)‖ ^ 2) • geoCurve p 0 α = 0 := by simp
    rw [heq, hveq]; exact hasDerivAt_const α 0
  · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hlin : HasDerivAt (fun t : ℝ => t * ‖v‖) ‖v‖ α := by
      simpa using (hasDerivAt_id α).mul_const ‖v‖
    have h1 : HasDerivAt (fun t : ℝ => -‖v‖ * Real.sin (t * ‖v‖))
        (-(‖v‖ ^ 2) * Real.cos (α * ‖v‖)) α := by
      have hs := ((Real.hasDerivAt_sin (α * ‖v‖)).comp α hlin).const_mul (-‖v‖)
      have hv1 : -‖v‖ * (Real.cos (α * ‖v‖) * ‖v‖) = -(‖v‖ ^ 2) * Real.cos (α * ‖v‖) := by ring
      rwa [hv1] at hs
    have h2 : HasDerivAt (fun t : ℝ => Real.cos (t * ‖v‖))
        (-(‖v‖ ^ 2) * (α * Real.sinc (α * ‖v‖))) α := by
      rw [alpha_sinc_mul_norm α ‖v‖ hr]
      have hc := (Real.hasDerivAt_cos (α * ‖v‖)).comp α hlin
      have hv2 : -Real.sin (α * ‖v‖) * ‖v‖ = -(‖v‖ ^ 2) * (Real.sin (α * ‖v‖) / ‖v‖) := by
        field_simp [hr]
      rwa [hv2] at hc
    have hsum := (h1.smul_const p).add (h2.smul_const v)
    have hval : (-(‖v‖ ^ 2) * Real.cos (α * ‖v‖)) • p +
        (-(‖v‖ ^ 2) * (α * Real.sinc (α * ‖v‖))) • v =
        -(‖v‖ ^ 2) • geoCurve p v α := by
      simp only [geoCurve, smul_add, smul_smul, neg_mul]
    rwa [hval] at hsum

lemma geoCurve_mem_sphere {p v : E3} (hp : p ∈ unitSphere) (hpv : inner ℝ p v = 0) (α : ℝ) :
    geoCurve p v α ∈ unitSphere := by
  change ‖geoCurve p v α‖ = 1
  have hsq : ‖geoCurve p v α‖ ^ 2 = 1 := by
    by_cases hv : v = 0
    · subst hv; simp [geoCurve, show ‖p‖ = 1 from hp]
    · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      rw [← real_inner_self_eq_norm_sq]
      have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hpv
      have hp1 : ‖p‖ = 1 := hp
      have hsinc := alpha_sinc_mul_norm α ‖v‖ hr
      rw [geoCurve, hsinc]
      simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hpv, hvp, real_inner_self_eq_norm_sq, hp1]
      have hcs := Real.sin_sq_add_cos_sq (α * ‖v‖)
      field_simp [hr]
      have hmul : ‖v‖ * (Real.sin (α * ‖v‖) ^ 2 + Real.cos (α * ‖v‖) ^ 2) = ‖v‖ := by
        rw [hcs, mul_one]
      linarith
  nlinarith [norm_nonneg (geoCurve p v α)]

lemma norm_sq_geoVel {p v : E3} (hp : p ∈ unitSphere) (hpv : inner ℝ p v = 0) (α : ℝ) :
    ‖geoVel p v α‖ ^ 2 = ‖v‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq]
  have hvp : inner ℝ v p = 0 := by rw [real_inner_comm]; exact hpv
  have hp1 : ‖p‖ = 1 := hp
  have hcs := Real.sin_sq_add_cos_sq (α * ‖v‖)
  simp only [geoVel, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    RCLike.conj_to_real, hpv, hvp, real_inner_self_eq_norm_sq, hp1]
  nlinarith

lemma contDiff_geoCurve (p v : E3) : ContDiff ℝ ⊤ (geoCurve p v) := by
  by_cases hv : v = 0
  · subst hv
    have heq : geoCurve p 0 = fun _ => p := by funext α; simp [geoCurve]
    rw [heq]; exact contDiff_const
  · have hr : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have heq : geoCurve p v = fun α =>
        Real.cos (α * ‖v‖) • p + (Real.sin (α * ‖v‖) / ‖v‖) • v := by
      funext α; simp only [geoCurve, alpha_sinc_mul_norm α ‖v‖ hr]
    rw [heq]
    exact ((Real.contDiff_cos.comp (contDiff_id.mul contDiff_const)).smul contDiff_const).add
      (((Real.contDiff_sin.comp (contDiff_id.mul contDiff_const)).div_const ‖v‖).smul
        contDiff_const)

lemma unitSphere_geodesic_classify {γ : ℝ → E3} {a b : ℝ} (hab : a < b)
    (hcont : ContinuousOn γ (Icc a b)) (hgeo : IsGeodesicOn unitSphere γ a b) :
    ∃ v : E3, inner ℝ (γ a) v = 0 ∧
      ∀ t ∈ Icc a b, γ t = geoCurve (γ a) v (t - a) := by
  rcases hgeo with ⟨hc2, hmem, horth⟩
  have hdiff1 : ∀ t ∈ Ioo a b, HasDerivAt γ (deriv γ t) t := fun t ht =>
    ((hc2.differentiableOn (by norm_num) t ht).differentiableAt
      (Ioo_mem_nhds ht.1 ht.2)).hasDerivAt
  have hdiff2 : ∀ t ∈ Ioo a b, HasDerivAt (deriv γ) (deriv (deriv γ) t) t := fun t ht =>
    hasDerivAt_deriv_of_contDiffAt2 (hc2.contDiffAt (Ioo_mem_nhds ht.1 ht.2))
  have hvel_tang : ∀ t ∈ Ioo a b, inner ℝ (γ t) (deriv γ t) = 0 := fun t ht =>
    (mem_tangent_unitSphere (hmem t ht) (deriv γ t)).mp
      ⟨fun s => γ (t + s), by simp,
        by
          have hnhds : ∀ᶠ s in nhds (0 : ℝ), t + s ∈ Ioo a b :=
            (continuous_const.add continuous_id).continuousAt.preimage_mem_nhds
              (by simpa using Ioo_mem_nhds ht.1 ht.2)
          filter_upwards [hnhds] with s hs using hmem _ hs,
        by
          have hlin : HasDerivAt (fun s : ℝ => t + s) 1 0 := by
            simpa using (hasDerivAt_id (0 : ℝ)).const_add t
          have hc := sderiv_comp γ hlin (by rw [add_zero]; exact hdiff1 t ht)
          rwa [one_smul] at hc⟩
  have hspeed_deriv : ∀ t ∈ Ioo a b,
      HasDerivAt (fun s => ‖deriv γ s‖ ^ 2) 0 t := by
    intro t ht
    have h1 : HasDerivAt (fun s => inner ℝ (deriv γ s) (deriv γ s))
        (2 * inner ℝ (deriv (deriv γ) t) (deriv γ t)) t := by
      have hd := (hdiff2 t ht).inner ℝ (hdiff2 t ht)
      have hv : inner ℝ (deriv γ t) (deriv (deriv γ) t) +
          inner ℝ (deriv (deriv γ) t) (deriv γ t) =
          2 * inner ℝ (deriv (deriv γ) t) (deriv γ t) := by
        rw [real_inner_comm (deriv γ t)]; ring
      rwa [hv] at hd
    have h0 : inner ℝ (deriv (deriv γ) t) (deriv γ t) = 0 :=
      horth t ht (deriv γ t) ((mem_tangent_unitSphere (hmem t ht) _).mpr (hvel_tang t ht))
    rw [h0, mul_zero] at h1
    simpa [real_inner_self_eq_norm_sq] using h1
  let t₀ : ℝ := (a + b) / 2
  have ht₀ : t₀ ∈ Ioo a b := ⟨by simp [t₀]; linarith, by simp [t₀]; linarith⟩
  let v₀ : E3 := deriv γ t₀
  let p₀ : E3 := γ t₀
  have hspeed_const : ∀ t ∈ Ioo a b, ‖deriv γ t‖ ^ 2 = ‖v₀‖ ^ 2 := fun t ht =>
    isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hspeed_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hspeed_deriv s hs).deriv) ht ht₀
  have hode : ∀ t ∈ Ioo a b, deriv (deriv γ) t = -(‖v₀‖ ^ 2) • γ t := by
    intro t ht
    have hp : ‖γ t‖ = 1 := hmem t ht
    have hproj : inner ℝ (deriv (deriv γ) t) (γ t) = -(‖v₀‖ ^ 2) := by
      have hd : HasDerivAt (fun s => inner ℝ (γ s) (deriv γ s))
          (inner ℝ (γ t) (deriv (deriv γ) t) + inner ℝ (deriv γ t) (deriv γ t)) t :=
        (hdiff1 t ht).inner ℝ (hdiff2 t ht)
      have hcon : (fun s => inner ℝ (γ s) (deriv γ s)) =ᶠ[nhds t] fun _ => (0 : ℝ) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2] with s hs using hvel_tang s hs
      have h0 : inner ℝ (γ t) (deriv (deriv γ) t) + inner ℝ (deriv γ t) (deriv γ t) = 0 :=
        hd.unique ((hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq hcon)
      rw [real_inner_self_eq_norm_sq, hspeed_const t ht] at h0
      have hcomm : inner ℝ (deriv (deriv γ) t) (γ t) = inner ℝ (γ t) (deriv (deriv γ) t) :=
        real_inner_comm _ _
      linarith
    let u : E3 := deriv (deriv γ) t - (-(‖v₀‖ ^ 2)) • γ t
    have hu_p : inner ℝ (γ t) u = 0 := by
      have hpg : inner ℝ (γ t) (deriv (deriv γ) t) = -(‖v₀‖ ^ 2) := by
        rw [real_inner_comm]; exact hproj
      rw [show u = deriv (deriv γ) t + (‖v₀‖ ^ 2) • γ t by simp [u],
        inner_add_right, inner_smul_right, hpg, real_inner_self_eq_norm_sq, hp]
      ring
    have hu_u : inner ℝ u u = 0 := by
      simp only [u, inner_sub_left, inner_smul_left, RCLike.conj_to_real, hu_p, mul_zero, sub_zero]
      exact horth t ht u ((mem_tangent_unitSphere hp u).mpr hu_p)
    exact sub_eq_zero.mp (inner_self_eq_zero.mp hu_u)
  let η : ℝ → E3 := fun t => geoCurve p₀ v₀ (t - t₀)
  let η' : ℝ → E3 := fun t => geoVel p₀ v₀ (t - t₀)
  have hη1 : ∀ t : ℝ, HasDerivAt η (η' t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have hc := sderiv_comp (geoCurve p₀ v₀) hlin (hasDerivAt_geoCurve p₀ v₀ (t - t₀))
    rwa [one_smul] at hc
  have hη2 : ∀ t : ℝ, HasDerivAt η' (-(‖v₀‖ ^ 2) • η t) t := fun t => by
    have hlin : HasDerivAt (fun s : ℝ => s - t₀) 1 t := by
      simpa using (hasDerivAt_id t).sub_const t₀
    have hc := sderiv_comp (geoVel p₀ v₀) hlin (hasDerivAt_geoVel p₀ v₀ (t - t₀))
    rwa [one_smul] at hc
  let E : ℝ → ℝ := fun t => ‖deriv γ t - η' t‖ ^ 2 + ‖v₀‖ ^ 2 * ‖γ t - η t‖ ^ 2
  have hE_deriv : ∀ t ∈ Ioo a b, HasDerivAt E 0 t := by
    intro t ht
    have hd1 := (hdiff2 t ht).sub (hη2 t)
    have hd0 := (hdiff1 t ht).sub (hη1 t)
    have hterm1 : HasDerivAt (fun s => ‖deriv γ s - η' s‖ ^ 2)
        (2 * inner ℝ (deriv (deriv γ) t - -(‖v₀‖ ^ 2) • η t) (deriv γ t - η' t)) t := by
      have hi : HasDerivAt (fun s => inner ℝ (deriv γ s - η' s) (deriv γ s - η' s)) _ t :=
        hd1.inner ℝ hd1
      have hfn : (fun s => inner ℝ (deriv γ s - η' s) (deriv γ s - η' s)) =
          fun s => ‖deriv γ s - η' s‖ ^ 2 := funext (fun _ => real_inner_self_eq_norm_sq _)
      rw [hfn] at hi
      convert hi using 1
      change _ = inner ℝ (deriv γ t - η' t) (deriv (deriv γ) t - -(‖v₀‖ ^ 2) • η t) +
        inner ℝ (deriv (deriv γ) t - -(‖v₀‖ ^ 2) • η t) (deriv γ t - η' t)
      rw [real_inner_comm (deriv γ t - η' t)]; ring
    have hterm2 : HasDerivAt (fun s => ‖v₀‖ ^ 2 * ‖γ s - η s‖ ^ 2)
        (‖v₀‖ ^ 2 * (2 * inner ℝ (deriv γ t - η' t) (γ t - η t))) t := by
      have hi : HasDerivAt (fun s => inner ℝ (γ s - η s) (γ s - η s)) _ t := hd0.inner ℝ hd0
      have hfn : (fun s => inner ℝ (γ s - η s) (γ s - η s)) =
          fun s => ‖γ s - η s‖ ^ 2 := funext (fun _ => real_inner_self_eq_norm_sq _)
      rw [hfn] at hi
      have hm := hi.const_mul (‖v₀‖ ^ 2)
      dsimp only [Pi.sub_apply] at hm
      have hv : ‖v₀‖ ^ 2 * (inner ℝ (γ t - η t) (deriv γ t - η' t) +
          inner ℝ (deriv γ t - η' t) (γ t - η t)) =
          ‖v₀‖ ^ 2 * (2 * inner ℝ (deriv γ t - η' t) (γ t - η t)) := by
        rw [real_inner_comm (γ t - η t)]; ring
      rwa [hv] at hm
    have hsum : HasDerivAt E _ t := HasDerivAt.add hterm1 hterm2
    have hzero : 2 * inner ℝ (deriv (deriv γ) t - -(‖v₀‖ ^ 2) • η t) (deriv γ t - η' t) +
        ‖v₀‖ ^ 2 * (2 * inner ℝ (deriv γ t - η' t) (γ t - η t)) = 0 := by
      rw [hode t ht, show -(‖v₀‖ ^ 2) • γ t - -(‖v₀‖ ^ 2) • η t =
        -(‖v₀‖ ^ 2) • (γ t - η t) by rw [← smul_sub],
        inner_smul_left, RCLike.conj_to_real, real_inner_comm (γ t - η t)]
      ring
    rwa [hzero] at hsum
  have hEt0 : E t₀ = 0 := by
    simp [E, η, η', geoCurve, geoVel, p₀, v₀]
  have hE0 : ∀ t ∈ Ioo a b, E t = 0 := fun t ht => by
    rw [← hEt0]
    exact isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
      (fun s hs => (hE_deriv s hs).differentiableAt.differentiableWithinAt)
      (fun s hs => (hE_deriv s hs).deriv) ht ht₀
  have hγ_eq_oo : ∀ t ∈ Ioo a b, γ t = η t := by
    intro t ht
    have h0 := hE0 t ht
    have hn : ‖deriv γ t - η' t‖ ^ 2 = 0 := by
      nlinarith [sq_nonneg ‖deriv γ t - η' t‖, sq_nonneg ‖v₀‖, sq_nonneg ‖γ t - η t‖]
    have hd_zero : ∀ s ∈ Ioo a b, deriv (fun r => γ r - η r) s = 0 := by
      intro s hs
      have hds : HasDerivAt (fun r => γ r - η r) (deriv γ s - η' s) s :=
        (hdiff1 s hs).sub (hη1 s)
      rw [hds.deriv]
      have hs0 := hE0 s hs
      have hns : ‖deriv γ s - η' s‖ ^ 2 = 0 := by
        nlinarith [sq_nonneg ‖deriv γ s - η' s‖, sq_nonneg ‖v₀‖, sq_nonneg ‖γ s - η s‖]
      exact norm_eq_zero.mp (sq_eq_zero_iff.mp hns)
    have hsub : γ t - η t = γ t₀ - η t₀ :=
      isOpen_Ioo.is_const_of_deriv_eq_zero isPreconnected_Ioo
        (fun s hs => (show HasDerivAt (fun r => γ r - η r) _ s from
          (hdiff1 s hs).sub (hη1 s)).differentiableAt.differentiableWithinAt)
        hd_zero ht ht₀
    have ht0eq : γ t₀ - η t₀ = 0 := by simp [η, geoCurve, p₀]
    exact sub_eq_zero.mp (hsub.trans ht0eq)
  have hη_cont : Continuous η :=
    (contDiff_geoCurve p₀ v₀).continuous.comp (continuous_id.sub continuous_const)
  have hγ_eq_cc : ∀ t ∈ Icc a b, γ t = η t := by
    intro t ht
    have hcl : t ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    have : (nhdsWithin t (Ioo a b)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp hcl
    exact tendsto_nhds_unique_of_eventuallyEq
      (hcont.continuousWithinAt ht |>.mono Ioo_subset_Icc_self)
      (hη_cont.continuousAt.continuousWithinAt)
      (eventually_nhdsWithin_of_forall hγ_eq_oo)
  have hp₀ : p₀ ∈ unitSphere := hmem t₀ ht₀
  have hp₀v₀ : inner ℝ p₀ v₀ = 0 := hvel_tang t₀ ht₀
  let va : E3 := η' a
  have hγa : γ a = η a := hγ_eq_cc a ⟨le_rfl, hab.le⟩
  have hva_norm : ‖va‖ = ‖v₀‖ := by
    have hsq := norm_sq_geoVel hp₀ hp₀v₀ (a - t₀)
    have h1 := norm_nonneg va
    have h2 := norm_nonneg v₀
    nlinarith
  have hva_orth : inner ℝ (γ a) va = 0 := by
    rw [hγa]
    by_cases hv : v₀ = 0
    · simp [va, η', geoVel, hv]
    · have hr : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv
      have hv₀p₀ : inner ℝ v₀ p₀ = 0 := by rw [real_inner_comm]; exact hp₀v₀
      have hp₀1 : ‖p₀‖ = 1 := hp₀
      simp only [η, va, η', geoCurve, geoVel, alpha_sinc_mul_norm (a - t₀) ‖v₀‖ hr,
        inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
        RCLike.conj_to_real, hp₀v₀, hv₀p₀, real_inner_self_eq_norm_sq, hp₀1]
      field_simp [hr]; ring
  refine ⟨va, hva_orth, fun t ht => ?_⟩
  rw [hγ_eq_cc t ht, hγa]
  by_cases hv : v₀ = 0
  · have hva0 : va = 0 := norm_eq_zero.mp (by rw [hva_norm, hv, norm_zero])
    simp [hv, hva0, η, geoCurve]
  · have hr : ‖v₀‖ ≠ 0 := norm_ne_zero_iff.mpr hv
    have hs1 := alpha_sinc_mul_norm (t - t₀) ‖v₀‖ hr
    have hs2 := alpha_sinc_mul_norm (a - t₀) ‖v₀‖ hr
    have hs3 := alpha_sinc_mul_norm (t - a) ‖v₀‖ hr
    change geoCurve p₀ v₀ (t - t₀) = geoCurve (geoCurve p₀ v₀ (a - t₀)) va (t - a)
    rw [geoCurve, geoCurve, geoCurve, hva_norm, hs1, hs2, hs3]
    dsimp only [va, η', geoVel]
    simp only [smul_add, smul_smul]
    have harg : (t - t₀) * ‖v₀‖ = (a - t₀) * ‖v₀‖ + (t - a) * ‖v₀‖ := by ring
    rw [harg, Real.cos_add, Real.sin_add]
    ext i
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    field_simp [hr]; ring

noncomputable def tau2 : Fin 3 → ℝ := ![0, (1 / 2 : ℝ), 1]

lemma isUnitPartition_tau2 : IsUnitPartition 2 tau2 := by
  refine ⟨rfl, rfl, ?_⟩
  intro i j hij
  fin_cases i <;> fin_cases j <;> (simp [tau2] at hij ⊢; try norm_num)

noncomputable def expNorth (u : ℝ × ℝ) : E3 := geoCurve northPole (horiz u) 1
noncomputable def expSouth (w : ℝ × ℝ) : E3 := geoCurve southPole (horiz w) 1

noncomputable def brokenVel (u w : ℝ × ℝ) (s : ℝ) : E3 :=
  if s ≤ (1 / 2 : ℝ) then (2 : ℝ) • geoVel northPole (horiz u) (2 * s)
  else (-2 : ℝ) • geoVel southPole (horiz w) (2 * (1 - s))

lemma memLp_piecewise {f g : ℝ → E3} (hf : Continuous f) (hg : Continuous g) :
    MemLp (fun s => if s ≤ (1 / 2 : ℝ) then f s else g s) 2 μ01 := by
  obtain ⟨C₁, hC₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hf.continuousOn : ContinuousOn f (Icc 0 1))
  obtain ⟨C₂, hC₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (hg.continuousOn : ContinuousOn g (Icc 0 1))
  have hmeas : AEStronglyMeasurable (Set.piecewise (Iic (1 / 2 : ℝ)) f g) μ01 :=
    AEStronglyMeasurable.piecewise measurableSet_Iic hf.aestronglyMeasurable
      hg.aestronglyMeasurable
  refine MemLp.of_bound hmeas (max C₁ C₂) ?_
  rw [ae_restrict_iff' measurableSet_Icc]
  refine Eventually.of_forall (fun s hs => ?_)
  by_cases h : s ≤ (1 / 2 : ℝ)
  · simp only [if_pos h]; exact (hC₁ s hs).trans (le_max_left _ _)
  · simp only [if_neg h]; exact (hC₂ s hs).trans (le_max_right _ _)

lemma continuous_geoVel (p v : E3) : Continuous (geoVel p v) :=
  ((continuous_const.mul (Real.continuous_sin.comp (continuous_id.mul continuous_const))).smul
    continuous_const).add
    ((Real.continuous_cos.comp (continuous_id.mul continuous_const)).smul continuous_const)

lemma memLp_brokenVel (u w : ℝ × ℝ) : MemLp (brokenVel u w) 2 μ01 :=
  memLp_piecewise
    (((continuous_geoVel northPole (horiz u)).comp
      (continuous_const.mul continuous_id)).const_smul (2 : ℝ))
    (((continuous_geoVel southPole (horiz w)).comp
      (continuous_const.mul (continuous_const.sub continuous_id))).const_smul (-2 : ℝ))

noncomputable def mkBroken (u w : ℝ × ℝ) : H1 :=
  WithLp.toLp 2 (northPole, (memLp_brokenVel u w).toLp (brokenVel u w))

lemma pathEval_mkBroken {u w : ℝ × ℝ} (hmid : expNorth u = expSouth w)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    pathEval (mkBroken u w) t =
      if t ≤ (1 / 2 : ℝ) then geoCurve northPole (horiz u) (2 * t)
      else geoCurve southPole (horiz w) (2 * (1 - t)) := by
  have hcoe : ((mkBroken u w).snd : ℝ → E3) =ᵐ[μ01] brokenVel u w :=
    MemLp.coeFn_toLp (memLp_brokenVel u w)
  have hint_eq : ∫ s in Ioc (0 : ℝ) t, ((mkBroken u w).snd : ℝ → E3) s ∂μ01 =
      ∫ s in (0 : ℝ)..t, brokenVel u w s := by
    have h1 : ∫ s in Ioc (0 : ℝ) t, ((mkBroken u w).snd : ℝ → E3) s ∂μ01 =
        ∫ s in Ioc (0 : ℝ) t, brokenVel u w s ∂μ01 :=
      setIntegral_congr_ae measurableSet_Ioc (by filter_upwards [hcoe] with s hs _ using hs)
    rw [h1, intervalIntegral.integral_of_le ht.1, Measure.restrict_restrict measurableSet_Ioc,
      inter_eq_self_of_subset_left (Ioc_subset_Icc_self.trans (Icc_subset_Icc_right ht.2))]
  have hd1 : ∀ s : ℝ, HasDerivAt (fun r => geoCurve northPole (horiz u) (2 * r))
      ((2 : ℝ) • geoVel northPole (horiz u) (2 * s)) s := fun s => by
    have hlin : HasDerivAt (fun r : ℝ => 2 * r) 2 s := by
      simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
    exact (hasDerivAt_geoCurve northPole (horiz u) (2 * s)).scomp s hlin
  have hd2 : ∀ s : ℝ, HasDerivAt (fun r => geoCurve southPole (horiz w) (2 * (1 - r)))
      ((-2 : ℝ) • geoVel southPole (horiz w) (2 * (1 - s))) s := fun s => by
    have hlin : HasDerivAt (fun r : ℝ => 2 * (1 - r)) (-2) s := by
      have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (2 : ℝ)
      norm_num at h; exact h
    exact (hasDerivAt_geoCurve southPole (horiz w) (2 * (1 - s))).scomp s hlin
  have hftc1 : ∀ b ∈ Icc (0 : ℝ) (1 / 2),
      ∫ s in (0 : ℝ)..b, brokenVel u w s =
        geoCurve northPole (horiz u) (2 * b) - northPole := by
    intro b hb
    have hcon : ∫ s in (0 : ℝ)..b, brokenVel u w s =
        ∫ s in (0 : ℝ)..b, (2 : ℝ) • geoVel northPole (horiz u) (2 * s) :=
      intervalIntegral.integral_congr (fun s hs => by
        rw [uIcc_of_le hb.1] at hs
        exact if_pos (hs.2.trans hb.2))
    rw [hcon, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd1 s)]
    · simp [geoCurve]
    · exact (((continuous_geoVel northPole (horiz u)).comp
        (continuous_const.mul continuous_id)).const_smul (2 : ℝ)).intervalIntegrable 0 b
  simp only [pathEval, show (mkBroken u w).fst = northPole from rfl, hint_eq]
  by_cases hle : t ≤ (1 / 2 : ℝ)
  · rw [if_pos hle, hftc1 t ⟨ht.1, hle⟩, add_sub_cancel]
  · rw [if_neg hle]
    have hgt : (1 / 2 : ℝ) < t := lt_of_not_ge hle
    have hint_bv : ∀ a b : ℝ, a ∈ Icc (0 : ℝ) 1 → b ∈ Icc (0 : ℝ) 1 → a ≤ b →
        IntervalIntegrable (brokenVel u w) volume a b := by
      intro a b ha hb hab
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hab]
      exact ((memLp_brokenVel u w).integrable one_le_two).mono_measure
        (Measure.restrict_mono (Ioc_subset_Icc_self.trans (Icc_subset_Icc ha.1 hb.2)) le_rfl)
    rw [← intervalIntegral.integral_add_adjacent_intervals
      (hint_bv 0 (1 / 2) ⟨le_rfl, zero_le_one⟩ ⟨by norm_num, by norm_num⟩ (by norm_num))
      (hint_bv (1 / 2) t ⟨by norm_num, by norm_num⟩ ht hgt.le)]
    rw [hftc1 (1 / 2) ⟨by norm_num, le_rfl⟩]
    have hcon2 : ∫ s in (1 / 2 : ℝ)..t, brokenVel u w s =
        ∫ s in (1 / 2 : ℝ)..t, (-2 : ℝ) • geoVel southPole (horiz w) (2 * (1 - s)) := by
      rw [intervalIntegral.integral_of_le hgt.le, intervalIntegral.integral_of_le hgt.le]
      exact setIntegral_congr_fun measurableSet_Ioc (fun s hs => if_neg (not_le_of_gt hs.1))
    have hc2 : Continuous (fun s : ℝ => (-2 : ℝ) • geoVel southPole (horiz w) (2 * (1 - s))) :=
      ((continuous_geoVel southPole (horiz w)).comp
        (continuous_const.mul (continuous_const.sub continuous_id))).const_smul (-2 : ℝ)
    rw [hcon2, intervalIntegral.integral_eq_sub_of_hasDerivAt (fun s _ => hd2 s)
      (hc2.intervalIntegrable _ _)]
    have h1 : geoCurve northPole (horiz u) (2 * (1 / 2 : ℝ)) = expNorth u := by
      simp [expNorth]
    have h2 : geoCurve southPole (horiz w) (2 * (1 - (1 / 2 : ℝ))) = expSouth w := by
      norm_num [expSouth]
    rw [h1, h2, hmid]; abel

abbrev S_geod : Set H1 := HxyPiecewiseGeodesics unitSphere northPole southPole 2 tau2

lemma mkBroken_mem_S {u w : ℝ × ℝ} (hmid : expNorth u = expSouth w) :
    mkBroken u w ∈ S_geod := by
  have hnu : inner ℝ northPole (horiz u) = 0 := by
    rw [inner_e3]; simp [northPole, horiz, mkE3]
  have hsw : inner ℝ southPole (horiz w) = 0 := by
    rw [inner_e3]; simp [southPole, horiz, mkE3]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · intro t ht
    rw [pathEval_mkBroken hmid ht]
    by_cases hle : t ≤ (1 / 2 : ℝ)
    · rw [if_pos hle]; exact geoCurve_mem_sphere northPole_mem hnu (2 * t)
    · rw [if_neg hle]; exact geoCurve_mem_sphere southPole_mem hsw (2 * (1 - t))
  · rw [pathEval_mkBroken hmid ⟨le_rfl, zero_le_one⟩, if_pos (by norm_num)]
    simp [geoCurve]
  · rw [pathEval_mkBroken hmid ⟨zero_le_one, le_rfl⟩, if_neg (by norm_num)]
    simp [geoCurve]
  · intro j
    fin_cases j
    · change IsGeodesicOn unitSphere (pathEval (mkBroken u w)) 0 (1 / 2)
      let g : ℝ → E3 := fun t => geoCurve northPole (horiz u) (2 * t)
      have heq : EqOn (pathEval (mkBroken u w)) g (Ioo 0 (1 / 2)) := fun t ht => by
        rw [pathEval_mkBroken hmid ⟨ht.1.le, ht.2.le.trans (by norm_num)⟩, if_pos ht.2.le]
      have hcd : ContDiff ℝ ⊤ g :=
        (contDiff_geoCurve northPole (horiz u)).comp (contDiff_const.mul contDiff_id)
      refine ⟨(hcd.of_le le_top).contDiffOn.congr heq,
        fun t ht => by rw [heq ht]; exact geoCurve_mem_sphere northPole_mem hnu (2 * t), ?_⟩
      intro t ht v hv
      have hfeq : pathEval (mkBroken u w) =ᶠ[nhds t] g :=
        eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) heq
      have hlin1 : ∀ s : ℝ, HasDerivAt (fun r : ℝ => 2 * r) 2 s := fun s => by
        simpa using (hasDerivAt_id s).const_mul (2 : ℝ)
      have hdd : deriv (deriv (pathEval (mkBroken u w))) t =
          (-(4 * ‖horiz u‖ ^ 2)) • g t := by
        rw [hfeq.deriv.deriv.eq_of_nhds]
        have hd1 : deriv g = fun s => (2 : ℝ) • geoVel northPole (horiz u) (2 * s) :=
          funext (fun s => ((hasDerivAt_geoCurve northPole (horiz u) (2 * s)).scomp s
            (hlin1 s)).deriv)
        rw [hd1]
        have hd2 : HasDerivAt (fun s => (2 : ℝ) • geoVel northPole (horiz u) (2 * s))
            ((2 : ℝ) • ((2 : ℝ) • (-(‖horiz u‖ ^ 2) • g t))) t :=
          ((hasDerivAt_geoVel northPole (horiz u) (2 * t)).scomp t (hlin1 t)).const_smul (2 : ℝ)
        rw [hd2.deriv]; simp only [smul_smul]; congr 1; ring
      rw [hdd, inner_smul_left, RCLike.conj_to_real]
      have hv' : v ∈ embeddedTangentSpace unitSphere (g t) := heq ht ▸ hv
      rw [(mem_tangent_unitSphere (geoCurve_mem_sphere northPole_mem hnu (2 * t)) v).mp hv',
        mul_zero]
    · change IsGeodesicOn unitSphere (pathEval (mkBroken u w)) (1 / 2) 1
      let g : ℝ → E3 := fun t => geoCurve southPole (horiz w) (2 * (1 - t))
      have heq : EqOn (pathEval (mkBroken u w)) g (Ioo (1 / 2) 1) := fun t ht => by
        rw [pathEval_mkBroken hmid ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans ht.1.le, ht.2.le⟩,
          if_neg (not_le_of_gt ht.1)]
      have hcd : ContDiff ℝ ⊤ g :=
        (contDiff_geoCurve southPole (horiz w)).comp
          (contDiff_const.mul (contDiff_const.sub contDiff_id))
      refine ⟨(hcd.of_le le_top).contDiffOn.congr heq,
        fun t ht => by rw [heq ht]; exact geoCurve_mem_sphere southPole_mem hsw (2 * (1 - t)), ?_⟩
      intro t ht v hv
      have hfeq : pathEval (mkBroken u w) =ᶠ[nhds t] g :=
        eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) heq
      have hlin : ∀ s : ℝ, HasDerivAt (fun r : ℝ => 2 * (1 - r)) (-2) s := fun s => by
        have h := ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (2 : ℝ)
        norm_num at h; exact h
      have hdd : deriv (deriv (pathEval (mkBroken u w))) t =
          (-(4 * ‖horiz w‖ ^ 2)) • g t := by
        rw [hfeq.deriv.deriv.eq_of_nhds]
        have hd1 : deriv g = fun s => (-2 : ℝ) • geoVel southPole (horiz w) (2 * (1 - s)) :=
          funext (fun s =>
            (sderiv_comp (geoCurve southPole (horiz w)) (hlin s)
              (hasDerivAt_geoCurve southPole (horiz w) (2 * (1 - s)))).deriv)
        rw [hd1]
        have hd2 : HasDerivAt (fun s => (-2 : ℝ) • geoVel southPole (horiz w) (2 * (1 - s)))
            ((-2 : ℝ) • ((-2 : ℝ) • (-(‖horiz w‖ ^ 2) • g t))) t :=
          (sderiv_comp (geoVel southPole (horiz w)) (hlin t)
            (hasDerivAt_geoVel southPole (horiz w) (2 * (1 - t)))).const_smul (-2 : ℝ)
        rw [hd2.deriv]; simp only [smul_smul]; congr 1; ring
      rw [hdd, inner_smul_left, RCLike.conj_to_real]
      have hv' : v ∈ embeddedTangentSpace unitSphere (g t) := heq ht ▸ hv
      rw [(mem_tangent_unitSphere (geoCurve_mem_sphere southPole_mem hsw (2 * (1 - t))) v).mp hv',
        mul_zero]

lemma seg1Energy_mkBroken (u w : ℝ × ℝ) : seg1Energy (mkBroken u w) = rad2 u ^ 2 := by
  have hnu : inner ℝ northPole (horiz u) = 0 := by
    rw [inner_e3]; simp [northPole, horiz, mkE3]
  rw [seg1Energy, segEnergy]
  have hcon : ∫ s in Icc (0 : ℝ) (1 / 2), ‖((mkBroken u w).snd : ℝ → E3) s‖ ^ 2 ∂μ01 =
      ∫ _ in Icc (0 : ℝ) (1 / 2), (4 * rad2 u ^ 2 : ℝ) ∂μ01 := by
    refine setIntegral_congr_ae measurableSet_Icc ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_brokenVel u w)] with s hs hsI
    change ‖(((memLp_brokenVel u w).toLp _) s)‖ ^ 2 = _
    rw [hs, brokenVel, if_pos hsI.2, norm_smul, mul_pow,
      norm_sq_geoVel northPole_mem hnu (2 * s), norm_sq_horiz]
    norm_num
  rw [hcon, setIntegral_const, Measure.real_def, Measure.restrict_apply measurableSet_Icc,
    inter_eq_self_of_subset_left (Icc_subset_Icc_right (by norm_num))]
  simp [Real.volume_Icc]; ring

lemma seg2Energy_mkBroken (u w : ℝ × ℝ) : seg2Energy (mkBroken u w) = rad2 w ^ 2 := by
  have hsw : inner ℝ southPole (horiz w) = 0 := by
    rw [inner_e3]; simp [southPole, horiz, mkE3]
  rw [seg2Energy, segEnergy]
  have hcon : ∫ s in Ioc (1 / 2 : ℝ) 1, ‖((mkBroken u w).snd : ℝ → E3) s‖ ^ 2 ∂μ01 =
      ∫ _ in Ioc (1 / 2 : ℝ) 1, (4 * rad2 w ^ 2 : ℝ) ∂μ01 := by
    refine setIntegral_congr_ae measurableSet_Ioc ?_
    filter_upwards [MemLp.coeFn_toLp (memLp_brokenVel u w)] with s hs hsI
    change ‖(((memLp_brokenVel u w).toLp _) s)‖ ^ 2 = _
    rw [hs, brokenVel, if_neg (not_le_of_gt hsI.1), norm_smul, mul_pow,
      norm_sq_geoVel southPole_mem hsw (2 * (1 - s)), norm_sq_horiz]
    norm_num
  rw [hcon, setIntegral_const, Measure.real_def, Measure.restrict_apply measurableSet_Ioc,
    inter_eq_self_of_subset_left (Ioc_subset_Icc_self.trans (Icc_subset_Icc_left (by norm_num)))]
  simp [Real.volume_Ioc]; norm_num; ring

lemma mem_S_classify {ξ : H1} (hξ : ξ ∈ S_geod) :
    ∃ u w : ℝ × ℝ, expNorth u = expSouth w ∧ ξ = mkBroken u w := by
  rcases hξ with ⟨⟨⟨hmem, h0⟩, h1⟩, hgeo⟩
  have hcont := continuousOn_pathEval ξ
  have hgeo1 : IsGeodesicOn unitSphere (pathEval ξ) 0 (1 / 2) := hgeo 0
  have hgeo2 : IsGeodesicOn unitSphere (pathEval ξ) (1 / 2) 1 := hgeo 1
  obtain ⟨v₁, hv₁, hγ1⟩ := unitSphere_geodesic_classify (by norm_num : (0 : ℝ) < 1 / 2)
    (hcont.mono (Icc_subset_Icc_right (by norm_num))) hgeo1
  rw [h0] at hv₁ hγ1
  let rev : ℝ → E3 := fun t => pathEval ξ (1 - t)
  have hrev_cont : ContinuousOn rev (Icc 0 (1 / 2)) :=
    hcont.comp (continuousOn_const.sub continuousOn_id)
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩)
  have hrev_geo : IsGeodesicOn unitSphere rev 0 (1 / 2) := by
    rcases hgeo2 with ⟨hc2, hm2, ho2⟩
    refine ⟨hc2.comp (contDiff_const.sub contDiff_id).contDiffOn
      (fun t ht => ⟨by linarith [ht.2], by linarith [ht.1]⟩),
      fun t ht => hm2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩, ?_⟩
    intro t ht w hw
    have hs : 1 - t ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
    have hd1 : ∀ r ∈ Ioo (0 : ℝ) (1 / 2), deriv rev r = -deriv (pathEval ξ) (1 - r) := by
      intro r hr
      have hsr : 1 - r ∈ Ioo (1 / 2 : ℝ) 1 := ⟨by linarith [hr.2], by linarith [hr.1]⟩
      have hdf := ((hc2.differentiableOn (by norm_num) (1 - r) hsr).differentiableAt
        (Ioo_mem_nhds hsr.1 hsr.2)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) r := by
        have h0 := (hasDerivAt_const r (1 : ℝ)).sub (hasDerivAt_id r)
        rwa [zero_sub] at h0
      have hc := sderiv_comp (pathEval ξ) hlin hdf
      rw [neg_one_smul] at hc
      exact hc.deriv
    have hdd : deriv (deriv rev) t = deriv (deriv (pathEval ξ)) (1 - t) := by
      have hfeq : deriv rev =ᶠ[nhds t] fun r => -deriv (pathEval ξ) (1 - r) :=
        eventually_of_mem (Ioo_mem_nhds ht.1 ht.2) hd1
      rw [hfeq.deriv.eq_of_nhds]
      have hdf2 := hasDerivAt_deriv_of_contDiffAt2 (hc2.contDiffAt (Ioo_mem_nhds hs.1 hs.2))
      have hlin : HasDerivAt (fun x : ℝ => 1 - x) (-1) t := by
        have h0 := (hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)
        rwa [zero_sub] at h0
      have hc := (sderiv_comp (deriv (pathEval ξ)) hlin hdf2).neg
      rw [neg_one_smul, neg_neg] at hc
      exact hc.deriv
    rw [hdd]; exact ho2 (1 - t) hs w hw
  obtain ⟨v₂, hv₂, hγ2⟩ := unitSphere_geodesic_classify (by norm_num : (0 : ℝ) < 1 / 2)
    hrev_cont hrev_geo
  have hrev0 : rev 0 = southPole := by simp [rev, h1]
  rw [hrev0] at hv₂ hγ2
  let u : ℝ × ℝ := ((1 / 2 : ℝ) * v₁ 0, (1 / 2 : ℝ) * v₁ 1)
  let w : ℝ × ℝ := ((1 / 2 : ℝ) * v₂ 0, (1 / 2 : ℝ) * v₂ 1)
  have hhu : (2 : ℝ) • horiz u = v₁ := by
    have hv12 : v₁ 2 = 0 := by rw [inner_e3] at hv₁; simp [northPole, mkE3] at hv₁; exact hv₁
    apply e3_ext <;> simp [horiz, u, mkE3, hv12]
  have hhw : (2 : ℝ) • horiz w = v₂ := by
    have hv22 : v₂ 2 = 0 := by rw [inner_e3] at hv₂; simp [southPole, mkE3] at hv₂; exact hv₂
    apply e3_ext <;> simp [horiz, w, mkE3, hv22]
  have hscale : ∀ (p q : E3) (s : ℝ), geoCurve p ((2 : ℝ) • q) s = geoCurve p q (2 * s) := by
    intro p q s
    simp only [geoCurve, norm_smul, Real.norm_ofNat, smul_smul]
    congr 2 <;> ring
  have hmid : expNorth u = expSouth w := by
    have hL := hγ1 (1 / 2) ⟨by norm_num, le_rfl⟩
    have hR := hγ2 (1 / 2) ⟨by norm_num, le_rfl⟩
    simp only [rev, sub_zero, ← hhu, ← hhw, hscale] at hL hR
    norm_num at hL hR
    simpa [expNorth, expSouth] using hL.symm.trans hR
  refine ⟨u, w, hmid, h1_eq_of_pathEval_eq (fun t ht => ?_)⟩
  rw [pathEval_mkBroken hmid ht]
  by_cases hle : t ≤ (1 / 2 : ℝ)
  · rw [if_pos hle, hγ1 t ⟨ht.1, hle⟩, sub_zero, ← hhu, hscale]
  · rw [if_neg hle]
    have hs : 1 - t ∈ Icc (0 : ℝ) (1 / 2) := ⟨by linarith [ht.2], by linarith [hle]⟩
    have := hγ2 (1 - t) hs
    simp only [rev, sub_sub_cancel, sub_zero, ← hhw, hscale] at this
    exact this

/-! ### Section 4: Smooth polar curves, tangent dimension jump, and disproof -/

noncomputable def polarVel1 (p : ℝ × ℝ) (s : ℝ) : E3 :=
  mkE3 (2 * p.1 * Real.cos (2 * s * p.1) * Real.cos p.2)
    (2 * p.1 * Real.cos (2 * s * p.1) * Real.sin p.2)
    (-2 * p.1 * Real.sin (2 * s * p.1))

noncomputable def polarVel2 (p : ℝ × ℝ) (s : ℝ) : E3 :=
  mkE3 (-2 * p.1 * Real.cos (2 * (1 - s) * p.1) * Real.cos p.2)
    (-2 * p.1 * Real.cos (2 * (1 - s) * p.1) * Real.sin p.2)
    (-2 * p.1 * Real.sin (2 * (1 - s) * p.1))

lemma contDiff_polarVel1 : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => polarVel1 x.1 x.2) := by
  have hr : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => x.1.1) := contDiff_fst.fst
  have hθ : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => x.1.2) := contDiff_fst.snd
  have hs : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => x.2) := contDiff_snd
  have harg : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => 2 * x.2 * x.1.1) :=
    (contDiff_const.mul hs).mul hr
  exact contDiff_mkE3
    (((contDiff_const.mul hr).mul (Real.contDiff_cos.comp harg)).mul (Real.contDiff_cos.comp hθ))
    (((contDiff_const.mul hr).mul (Real.contDiff_cos.comp harg)).mul (Real.contDiff_sin.comp hθ))
    ((contDiff_const.mul hr).mul (Real.contDiff_sin.comp harg))

lemma contDiff_polarVel2 : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => polarVel2 x.1 x.2) := by
  have hr : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => x.1.1) := contDiff_fst.fst
  have hθ : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => x.1.2) := contDiff_fst.snd
  have hs : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => x.2) := contDiff_snd
  have harg : ContDiff ℝ ⊤ (fun x : (ℝ × ℝ) × ℝ => 2 * (1 - x.2) * x.1.1) :=
    (contDiff_const.mul (contDiff_const.sub hs)).mul hr
  exact contDiff_mkE3
    (((contDiff_const.mul hr).mul (Real.contDiff_cos.comp harg)).mul (Real.contDiff_cos.comp hθ))
    (((contDiff_const.mul hr).mul (Real.contDiff_cos.comp harg)).mul (Real.contDiff_sin.comp hθ))
    ((contDiff_const.mul hr).mul (Real.contDiff_sin.comp harg))

lemma polar_eq_brokenVel {r₁ θ₁ r₂ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) (s : ℝ) :
    (if s ≤ (1 / 2 : ℝ) then polarVel1 (r₁, θ₁) s else polarVel2 (r₂, θ₂) s) =
      brokenVel (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁)
        (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂) s := by
  have hnorm : ∀ (r θ : ℝ), 0 ≤ r → ‖horiz (r * Real.cos θ, r * Real.sin θ)‖ = r := by
    intro r θ hr
    have hsq : ‖horiz (r * Real.cos θ, r * Real.sin θ)‖ ^ 2 = r ^ 2 := by
      rw [norm_sq_e3]; simp only [horiz, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (horiz (r * Real.cos θ, r * Real.sin θ))]
  by_cases hle : s ≤ (1 / 2 : ℝ)
  · simp only [brokenVel, if_pos hle, polarVel1, geoVel, hnorm r₁ θ₁ hr₁]
    apply e3_ext
    · simp [northPole, horiz, mkE3]; ring
    · simp [northPole, horiz, mkE3]; ring
    · simp [northPole, horiz, mkE3]; ring
  · simp only [brokenVel, if_neg hle, polarVel2, geoVel, hnorm r₂ θ₂ hr₂]
    apply e3_ext
    · simp [southPole, horiz, mkE3]; ring
    · simp [southPole, horiz, mkE3]; ring
    · simp [southPole, horiz, mkE3]; ring

lemma expNorth_polar {r θ : ℝ} (hr : 0 < r) :
    expNorth (r * Real.cos θ, r * Real.sin θ) =
      mkE3 (Real.sin r * Real.cos θ) (Real.sin r * Real.sin θ) (Real.cos r) := by
  have hnorm : ‖horiz (r * Real.cos θ, r * Real.sin θ)‖ = r := by
    have hsq : ‖horiz (r * Real.cos θ, r * Real.sin θ)‖ ^ 2 = r ^ 2 := by
      rw [norm_sq_e3]; simp only [horiz, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (horiz (r * Real.cos θ, r * Real.sin θ))]
  simp only [expNorth, geoCurve, hnorm, one_mul, Real.sinc_of_ne_zero hr.ne']
  apply e3_ext <;> (simp [northPole, horiz, mkE3]; try field_simp [hr.ne'])

lemma expSouth_polar {r θ : ℝ} (hr : 0 < r) :
    expSouth (r * Real.cos θ, r * Real.sin θ) =
      mkE3 (Real.sin r * Real.cos θ) (Real.sin r * Real.sin θ) (-Real.cos r) := by
  have hnorm : ‖horiz (r * Real.cos θ, r * Real.sin θ)‖ = r := by
    have hsq : ‖horiz (r * Real.cos θ, r * Real.sin θ)‖ ^ 2 = r ^ 2 := by
      rw [norm_sq_e3]; simp only [horiz, mkE3_apply_0, mkE3_apply_1, mkE3_apply_2]
      nlinarith [Real.sin_sq_add_cos_sq θ]
    nlinarith [norm_nonneg (horiz (r * Real.cos θ, r * Real.sin θ))]
  simp only [expSouth, geoCurve, hnorm, one_mul, Real.sinc_of_ne_zero hr.ne']
  apply e3_ext <;> (simp [southPole, horiz, mkE3]; try field_simp [hr.ne'])

lemma hasFDerivAt_piecewise_h1 {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [FiniteDimensional ℝ P] {g₁ g₂ : P × ℝ → E3}
    (hg₁ : ContDiff ℝ ⊤ g₁) (hg₂ : ContDiff ℝ ⊤ g₂) (p₀ : P) :
    let F : P → H1 := fun p => WithLp.toLp 2 (northPole,
      (memLp_piecewise (hg₁.continuous.comp (Continuous.prodMk_right p))
        (hg₂.continuous.comp (Continuous.prodMk_right p))).toLp
        (fun s => if s ≤ (1 / 2 : ℝ) then g₁ (p, s) else g₂ (p, s)))
    ∃ L : P →L[ℝ] H1, HasFDerivAt F L p₀ ∧
      ∀ dp : P, ((L dp).snd : ℝ → E3) =ᵐ[μ01]
        fun s => if s ≤ (1 / 2 : ℝ)
          then fderiv ℝ (fun p => g₁ (p, s)) p₀ dp
          else fderiv ℝ (fun p => g₂ (p, s)) p₀ dp := by
  intro F
  let D₁ : P × ℝ → P →L[ℝ] E3 := fun x =>
    (fderiv ℝ g₁ x).comp (ContinuousLinearMap.inl ℝ P ℝ)
  let D₂ : P × ℝ → P →L[ℝ] E3 := fun x =>
    (fderiv ℝ g₂ x).comp (ContinuousLinearMap.inl ℝ P ℝ)
  have hD₁_eq : ∀ p s, D₁ (p, s) = fderiv ℝ (fun q => g₁ (q, s)) p := fun p s => by
    have hf : HasFDerivAt (fun q => g₁ (q, s)) (D₁ (p, s)) p :=
      (hg₁.differentiable (by simp) (p, s)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p s)
    exact hf.fderiv.symm
  have hD₂_eq : ∀ p s, D₂ (p, s) = fderiv ℝ (fun q => g₂ (q, s)) p := fun p s => by
    have hf : HasFDerivAt (fun q => g₂ (q, s)) (D₂ (p, s)) p :=
      (hg₂.differentiable (by simp) (p, s)).hasFDerivAt.comp p (hasFDerivAt_prodMk_left p s)
    exact hf.fderiv.symm
  have hD₁_cd : ContDiff ℝ ⊤ D₁ :=
    (ContinuousLinearMap.compL ℝ P (P × ℝ) E3).flip (ContinuousLinearMap.inl ℝ P ℝ)
      |>.contDiff.comp (hg₁.fderiv_right (m := ⊤) le_top)
  have hD₂_cd : ContDiff ℝ ⊤ D₂ :=
    (ContinuousLinearMap.compL ℝ P (P × ℝ) E3).flip (ContinuousLinearMap.inl ℝ P ℝ)
      |>.contDiff.comp (hg₂.fderiv_right (m := ⊤) le_top)
  have hmemL : ∀ dp : P, MemLp
      (fun s => if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) dp else D₂ (p₀, s) dp) 2 μ01 := fun dp =>
    memLp_piecewise
      ((hD₁_cd.continuous.comp (Continuous.prodMk_right p₀)).clm_apply continuous_const)
      ((hD₂_cd.continuous.comp (Continuous.prodMk_right p₀)).clm_apply continuous_const)
  let K : Set (P × ℝ) := Metric.closedBall p₀ 1 ×ˢ Icc (0 : ℝ) 1
  have hK : IsCompact K := (isCompact_closedBall p₀ 1).prod isCompact_Icc
  obtain ⟨M₁, hM₁⟩ := hK.exists_bound_of_continuousOn
    (hD₁_cd.fderiv_right (m := ⊤) le_top).continuous.continuousOn
  obtain ⟨M₂, hM₂⟩ := hK.exists_bound_of_continuousOn
    (hD₂_cd.fderiv_right (m := ⊤) le_top).continuous.continuousOn
  obtain ⟨B₁, hB₁⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hD₁_cd.continuous.comp (Continuous.prodMk_right p₀)).continuousOn
  obtain ⟨B₂, hB₂⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (s := Icc (0 : ℝ) 1) (hD₂_cd.continuous.comp (Continuous.prodMk_right p₀)).continuousOn
  let L : P →L[ℝ] H1 := LinearMap.mkContinuous
    { toFun := fun dp => WithLp.toLp 2 (0, (hmemL dp).toLp
        (fun s => if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) dp else D₂ (p₀, s) dp))
      map_add' := fun u v => by
        refine h1_ext (zero_add 0).symm (Lp.ext_iff.mpr ?_)
        filter_upwards [MemLp.coeFn_toLp (hmemL (u + v)),
          Lp.coeFn_add ((hmemL u).toLp _) ((hmemL v).toLp _),
          MemLp.coeFn_toLp (hmemL u), MemLp.coeFn_toLp (hmemL v)] with s h1 h2 h3 h4
        have hsum : (if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) (u + v) else D₂ (p₀, s) (u + v)) =
            (if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) u else D₂ (p₀, s) u) +
            (if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) v else D₂ (p₀, s) v) := by
          by_cases hs : s ≤ (1 / 2 : ℝ)
          · simp only [if_pos hs, map_add]
          · simp only [if_neg hs, map_add]
        have h2' : (((hmemL u).toLp _ + (hmemL v).toLp _ : L2Path) : ℝ → E3) s =
            ((hmemL u).toLp _ : ℝ → E3) s + ((hmemL v).toLp _ : ℝ → E3) s := h2
        exact h1.trans (hsum.trans ((congr_arg₂ (· + ·) h3.symm h4.symm).trans h2'.symm))
      map_smul' := fun c u => by
        refine h1_ext (smul_zero c).symm (Lp.ext_iff.mpr ?_)
        filter_upwards [MemLp.coeFn_toLp (hmemL (c • u)),
          Lp.coeFn_smul c ((hmemL u).toLp _),
          MemLp.coeFn_toLp (hmemL u)] with s h1 h2 h3
        have hsm : (if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) (c • u) else D₂ (p₀, s) (c • u)) =
            c • (if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) u else D₂ (p₀, s) u) := by
          by_cases hs : s ≤ (1 / 2 : ℝ)
          · simp only [if_pos hs, map_smul]
          · simp only [if_neg hs, map_smul]
        have h2' : ((c • (hmemL u).toLp _ : L2Path) : ℝ → E3) s =
            c • ((hmemL u).toLp _ : ℝ → E3) s := h2
        exact h1.trans (hsm.trans ((congr_arg (c • ·) h3.symm).trans h2'.symm)) }
    (max 0 (max B₁ B₂))
    (fun dp => by
      have hC : 0 ≤ max 0 (max B₁ B₂) := le_max_left _ _
      have hpt : ∀ᵐ s ∂μ01,
          ‖(if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) dp else D₂ (p₀, s) dp)‖ ≤
            max 0 (max B₁ B₂) * ‖dp‖ := by
        rw [ae_restrict_iff' measurableSet_Icc]
        refine Eventually.of_forall (fun s hs => ?_)
        by_cases hle : s ≤ (1 / 2 : ℝ)
        · rw [if_pos hle]
          exact ((D₁ (p₀, s)).le_opNorm dp).trans
            (mul_le_mul_of_nonneg_right
              ((hB₁ s hs).trans ((le_max_left B₁ B₂).trans (le_max_right 0 _))) (norm_nonneg dp))
        · rw [if_neg hle]
          exact ((D₂ (p₀, s)).le_opNorm dp).trans
            (mul_le_mul_of_nonneg_right
              ((hB₂ s hs).trans ((le_max_right B₁ B₂).trans (le_max_right 0 _))) (norm_nonneg dp))
      have hbound : ‖(hmemL dp).toLp _‖ ≤ max 0 (max B₁ B₂) * ‖dp‖ := by
        rw [Lp.norm_def]
        have hpt' : ∀ᵐ s ∂μ01, ‖((hmemL dp).toLp _ : ℝ → E3) s‖ ≤ max 0 (max B₁ B₂) * ‖dp‖ := by
          filter_upwards [MemLp.coeFn_toLp (hmemL dp), hpt] with s hs hb
          rwa [hs]
        have hle := eLpNorm_le_of_ae_bound (p := 2) hpt'
        rw [mu01_univ, ENNReal.one_rpow, one_mul] at hle
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
          (by rw [ENNReal.toReal_ofReal (mul_nonneg hC (norm_nonneg dp))])
      let z : H1 := WithLp.toLp 2 ((0 : E3), (hmemL dp).toLp _)
      have hn : ‖z‖ = ‖(hmemL dp).toLp _‖ := by
        have hsq := WithLp.prod_norm_sq_eq_of_L2 z
        have hz1 : z.fst = 0 := rfl
        have hz2 : z.snd = (hmemL dp).toLp _ := rfl
        rw [hz1, hz2, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [norm_nonneg z, norm_nonneg ((hmemL dp).toLp _)]
      exact hn.trans_le hbound)
  refine ⟨L, ?_, fun dp => ?_⟩
  · have hrem_bound : ∀ (g : P × ℝ → E3) (D : P × ℝ → P →L[ℝ] E3) (M : ℝ),
        ContDiff ℝ ⊤ g → ContDiff ℝ ⊤ D →
        (∀ p s, HasFDerivAt (fun q => g (q, s)) (D (p, s)) p) →
        (∀ x ∈ K, ‖fderiv ℝ D x‖ ≤ M) →
        0 ≤ M →
        ∀ p : P, ‖p - p₀‖ ≤ 1 → ∀ s ∈ Icc (0 : ℝ) 1,
          ‖g (p, s) - g (p₀, s) - D (p₀, s) (p - p₀)‖ ≤ M * ‖p - p₀‖ ^ 2 := by
      intro g D M _ hD hgf hDM hM0 p hp s hs
      have hlip : ∀ q ∈ Metric.closedBall p₀ 1, ‖D (q, s) - D (p₀, s)‖ ≤ M * ‖q - p₀‖ := by
        intro q hq
        have hconv : Convex ℝ (Metric.closedBall p₀ 1) := convex_closedBall p₀ 1
        have hdiff : ∀ r ∈ Metric.closedBall p₀ 1,
            HasFDerivAt (fun z => D (z, s))
              ((fderiv ℝ D (r, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) r := fun r _ =>
          (hD.differentiable (by simp) (r, s)).hasFDerivAt.comp r (hasFDerivAt_prodMk_left r s)
        have hbn : ∀ r ∈ Metric.closedBall p₀ 1,
            ‖(fderiv ℝ D (r, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)‖ ≤ M := fun r hr => by
          calc ‖(fderiv ℝ D (r, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)‖
              ≤ ‖fderiv ℝ D (r, s)‖ * ‖ContinuousLinearMap.inl ℝ P ℝ‖ :=
                ContinuousLinearMap.opNorm_comp_le _ _
            _ ≤ ‖fderiv ℝ D (r, s)‖ * 1 := by
                have hinl : ‖ContinuousLinearMap.inl ℝ P ℝ‖ ≤ 1 :=
                  ContinuousLinearMap.opNorm_le_bound _ zero_le_one (fun x => by simp)
                exact mul_le_mul_of_nonneg_left hinl (norm_nonneg (fderiv ℝ D (r, s)))
            _ = ‖fderiv ℝ D (r, s)‖ := mul_one _
            _ ≤ M := hDM (r, s) ⟨hr, hs⟩
        exact hconv.norm_image_sub_le_of_norm_hasFDerivWithin_le
          (fun r hr => (hdiff r hr).hasFDerivWithinAt) hbn
          (Metric.mem_closedBall_self zero_le_one) hq
      let φ : P → E3 := fun q => g (q, s) - D (p₀, s) (q - p₀)
      have hφd : ∀ q ∈ Metric.closedBall p₀ 1,
          HasFDerivAt φ (D (q, s) - D (p₀, s)) q := fun q _ =>
        (hgf q s).sub ((D (p₀, s)).hasFDerivAt.comp q ((hasFDerivAt_id q).sub_const p₀))
      have hseg : Convex ℝ (Metric.closedBall p₀ ‖p - p₀‖) := convex_closedBall p₀ ‖p - p₀‖
      have hsub : Metric.closedBall p₀ ‖p - p₀‖ ⊆ Metric.closedBall p₀ 1 :=
        Metric.closedBall_subset_closedBall hp
      have hmvt := hseg.norm_image_sub_le_of_norm_hasFDerivWithin_le
        (f := φ) (C := M * ‖p - p₀‖)
        (fun q hq => (hφd q (hsub hq)).hasFDerivWithinAt)
        (fun q hq => (hlip q (hsub hq)).trans (mul_le_mul_of_nonneg_left
          (Metric.mem_closedBall.mp hq |> fun h => by rwa [dist_eq_norm] at h) hM0))
        (Metric.mem_closedBall_self (norm_nonneg _))
        (show p ∈ Metric.closedBall p₀ ‖p - p₀‖ by rw [Metric.mem_closedBall, dist_eq_norm])
      have hlhs : φ p - φ p₀ = g (p, s) - g (p₀, s) - D (p₀, s) (p - p₀) := by
        dsimp only [φ]; rw [sub_self, map_zero, sub_zero]; abel
      have hrhs : M * ‖p - p₀‖ * ‖p - p₀‖ = M * ‖p - p₀‖ ^ 2 := by ring
      rwa [hlhs, hrhs] at hmvt
    let M : ℝ := max 0 (max M₁ M₂)
    have hM0 : 0 ≤ M := le_max_left _ _
    refine hasFDerivAt_iff_isLittleO_nhds_zero.mpr ?_
    refine Asymptotics.IsBigO.trans_isLittleO (g := fun h : P => ‖h‖ ^ 2) ?_ ?_
    · rw [Asymptotics.isBigO_iff]
      refine ⟨M, ?_⟩
      filter_upwards [Metric.ball_mem_nhds (0 : P) one_pos] with h hh
      have hh1 : ‖(p₀ + h) - p₀‖ ≤ 1 := by
        simp only [add_sub_cancel_left]; exact (by simpa using hh : ‖h‖ < 1).le
      have hfst0 : (F (p₀ + h) - F p₀ - L h).fst = 0 := by simp [F, L]
      have hpt : ∀ᵐ s ∂μ01,
          ‖((F (p₀ + h) - F p₀ - L h).snd : ℝ → E3) s‖ ≤ M * ‖h‖ ^ 2 := by
        have hm1 := memLp_piecewise (hg₁.continuous.comp (Continuous.prodMk_right (p₀ + h)))
          (hg₂.continuous.comp (Continuous.prodMk_right (p₀ + h)))
        have hm0 := memLp_piecewise (hg₁.continuous.comp (Continuous.prodMk_right p₀))
          (hg₂.continuous.comp (Continuous.prodMk_right p₀))
        have haeI : ∀ᵐ s ∂μ01, s ∈ Icc (0 : ℝ) 1 :=
          (ae_restrict_iff' measurableSet_Icc).mpr (Eventually.of_forall (fun _ hx => hx))
        filter_upwards [Lp.coeFn_sub (F (p₀ + h) - F p₀).snd (L h).snd,
          Lp.coeFn_sub (F (p₀ + h)).snd (F p₀).snd,
          MemLp.coeFn_toLp hm1, MemLp.coeFn_toLp hm0, MemLp.coeFn_toLp (hmemL h),
          haeI] with s hs1 hs2 hc1 hc0 hcL hsI
        have hval_eq : (((F (p₀ + h) - F p₀ - L h).snd : L2Path) : ℝ → E3) s =
            (if s ≤ (1 / 2 : ℝ) then g₁ (p₀ + h, s) else g₂ (p₀ + h, s)) -
            (if s ≤ (1 / 2 : ℝ) then g₁ (p₀, s) else g₂ (p₀, s)) -
            (if s ≤ (1 / 2 : ℝ) then D₁ (p₀, s) h else D₂ (p₀, s) h) :=
          hs1.trans (congr_arg₂ (· - ·) (hs2.trans (congr_arg₂ (· - ·) hc1 hc0)) hcL)
        rw [hval_eq]
        by_cases hle : s ≤ (1 / 2 : ℝ)
        · simp only [if_pos hle]
          have := hrem_bound g₁ D₁ M hg₁ hD₁_cd
            (fun p r => (hg₁.differentiable (by simp) (p, r)).hasFDerivAt.comp p
              (hasFDerivAt_prodMk_left p r))
            (fun x hx => (hM₁ x hx).trans ((le_max_left M₁ M₂).trans (le_max_right 0 _)))
            hM0 (p₀ + h) hh1 s hsI
          simpa using this
        · simp only [if_neg hle]
          have := hrem_bound g₂ D₂ M hg₂ hD₂_cd
            (fun p r => (hg₂.differentiable (by simp) (p, r)).hasFDerivAt.comp p
              (hasFDerivAt_prodMk_left p r))
            (fun x hx => (hM₂ x hx).trans ((le_max_right M₁ M₂).trans (le_max_right 0 _)))
            hM0 (p₀ + h) hh1 s hsI
          simpa using this
      have hsnd_le : ‖(F (p₀ + h) - F p₀ - L h).snd‖ ≤ M * ‖h‖ ^ 2 := by
        rw [Lp.norm_def]
        have hle := eLpNorm_le_of_ae_bound (p := 2) hpt
        rw [mu01_univ, ENNReal.one_rpow, one_mul] at hle
        exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top hle).trans
          (by rw [ENNReal.toReal_ofReal (by positivity)])
      have hnorm_eq : ‖F (p₀ + h) - F p₀ - L h‖ = ‖(F (p₀ + h) - F p₀ - L h).snd‖ := by
        have hsq := WithLp.prod_norm_sq_eq_of_L2 (F (p₀ + h) - F p₀ - L h)
        rw [hfst0, norm_zero, zero_pow two_ne_zero, zero_add] at hsq
        nlinarith [norm_nonneg (F (p₀ + h) - F p₀ - L h),
          norm_nonneg (F (p₀ + h) - F p₀ - L h).snd]
      rw [hnorm_eq, Real.norm_of_nonneg (sq_nonneg ‖h‖)]
      exact hsnd_le
    · rw [Asymptotics.isLittleO_iff]
      intro c hc
      filter_upwards [Metric.ball_mem_nhds (0 : P) hc] with h hh
      rw [Real.norm_of_nonneg (sq_nonneg ‖h‖), sq]
      exact mul_le_mul_of_nonneg_right (by simpa using hh : ‖h‖ < c).le (norm_nonneg h)
  · filter_upwards [MemLp.coeFn_toLp (hmemL dp)] with s h1
    change ((hmemL dp).toLp _) s = _
    rw [h1]
    by_cases hs : s ≤ (1 / 2 : ℝ)
    · simp only [if_pos hs, hD₁_eq]
    · simp only [if_neg hs, hD₂_eq]

noncomputable def mkPolar (p q : ℝ × ℝ) : H1 :=
  WithLp.toLp 2 (northPole,
    (memLp_piecewise
      (contDiff_polarVel1.continuous.comp (Continuous.prodMk_right p))
      (contDiff_polarVel2.continuous.comp (Continuous.prodMk_right q))).toLp
      (fun s => if s ≤ (1 / 2 : ℝ) then polarVel1 p s else polarVel2 q s))

lemma mkPolar_eq_mkBroken {r₁ θ₁ r₂ θ₂ : ℝ} (hr₁ : 0 ≤ r₁) (hr₂ : 0 ≤ r₂) :
    mkPolar (r₁, θ₁) (r₂, θ₂) =
      mkBroken (r₁ * Real.cos θ₁, r₁ * Real.sin θ₁)
        (r₂ * Real.cos θ₂, r₂ * Real.sin θ₂) := by
  refine h1_ext rfl (Lp.ext_iff.mpr ?_)
  filter_upwards [MemLp.coeFn_toLp (memLp_piecewise
      (contDiff_polarVel1.continuous.comp (Continuous.prodMk_right (r₁, θ₁)))
      (contDiff_polarVel2.continuous.comp (Continuous.prodMk_right (r₂, θ₂)))),
    MemLp.coeFn_toLp (memLp_brokenVel _ _)] with s h1 h2
  exact h1.trans ((polar_eq_brokenVel hr₁ hr₂ s).trans h2.symm)

noncomputable def sheet (q : ℝ × ℝ) : H1 :=
  mkPolar (Real.pi + q.1, q.2) (2 * Real.pi - q.1, q.2)

noncomputable def curve1 (t : ℝ) : H1 := sheet (t, 0)
noncomputable def curve2 (t : ℝ) : H1 := mkPolar (Real.pi, t) (2 * Real.pi, 0)
noncomputable def curve3 (t : ℝ) : H1 := mkPolar (Real.pi, 0) (2 * Real.pi, t)
noncomputable def p0 : H1 := mkPolar (Real.pi, 0) (2 * Real.pi, 0)

lemma sheet_eq_mkBroken {a θ : ℝ} (ha : |a| < 1) :
    sheet (a, θ) = mkBroken ((Real.pi + a) * Real.cos θ, (Real.pi + a) * Real.sin θ)
      ((2 * Real.pi - a) * Real.cos θ, (2 * Real.pi - a) * Real.sin θ) := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have ha' := abs_lt.mp ha
  exact mkPolar_eq_mkBroken (by linarith) (by linarith)

lemma sheet_mem_S {a θ : ℝ} (ha : |a| < 1) : sheet (a, θ) ∈ S_geod := by
  have hpi : 3 < Real.pi := Real.pi_gt_three
  have ha' := abs_lt.mp ha
  rw [sheet_eq_mkBroken ha]
  refine mkBroken_mem_S ?_
  rw [expNorth_polar (by linarith), expSouth_polar (by linarith)]
  have hs1 : Real.sin (Real.pi + a) = -Real.sin a := by rw [add_comm]; exact Real.sin_add_pi a
  have hs2 : Real.sin (2 * Real.pi - a) = -Real.sin a := Real.sin_two_pi_sub a
  have hc1 : Real.cos (Real.pi + a) = -Real.cos a := by rw [add_comm]; exact Real.cos_add_pi a
  have hc2 : Real.cos (2 * Real.pi - a) = Real.cos a := Real.cos_two_pi_sub a
  rw [hs1, hs2, hc1, hc2]

lemma curve2_mem_S (t : ℝ) : curve2 t ∈ S_geod := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [curve2, mkPolar_eq_mkBroken hpi.le (by positivity)]
  refine mkBroken_mem_S ?_
  rw [expNorth_polar hpi, expSouth_polar (by positivity)]
  simp

lemma curve3_mem_S (t : ℝ) : curve3 t ∈ S_geod := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [curve3, mkPolar_eq_mkBroken hpi.le (by positivity)]
  refine mkBroken_mem_S ?_
  rw [expNorth_polar hpi, expSouth_polar (by positivity)]
  simp

lemma p0_mem_S : p0 ∈ S_geod := by simpa [p0, curve2] using curve2_mem_S 0

lemma hasFDerivAt_sheet (q₀ : ℝ × ℝ) :
    ∃ L : ℝ × ℝ →L[ℝ] H1, HasFDerivAt sheet L q₀ := by
  let g₁ : (ℝ × ℝ) × ℝ → E3 := fun x => polarVel1 (Real.pi + x.1.1, x.1.2) x.2
  let g₂ : (ℝ × ℝ) × ℝ → E3 := fun x => polarVel2 (2 * Real.pi - x.1.1, x.1.2) x.2
  have hg₁ : ContDiff ℝ ⊤ g₁ := contDiff_polarVel1.comp
    (((contDiff_const.add contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd)
  have hg₂ : ContDiff ℝ ⊤ g₂ := contDiff_polarVel2.comp
    (((contDiff_const.sub contDiff_fst.fst).prodMk contDiff_fst.snd).prodMk contDiff_snd)
  obtain ⟨L, hL, _⟩ := hasFDerivAt_piecewise_h1 hg₁ hg₂ q₀
  exact ⟨L, hL⟩

lemma three_indep_curves :
    ∃ v₁ v₂ v₃ : H1,
      HasDerivAt curve1 v₁ 0 ∧ HasDerivAt curve2 v₂ 0 ∧ HasDerivAt curve3 v₃ 0 ∧
      LinearIndependent ℝ ![v₁, v₂, v₃] := by
  let g1a : ℝ × ℝ → E3 := fun x => polarVel1 (Real.pi + x.1, 0) x.2
  let g1b : ℝ × ℝ → E3 := fun x => polarVel2 (2 * Real.pi - x.1, 0) x.2
  let g2a : ℝ × ℝ → E3 := fun x => polarVel1 (Real.pi, x.1) x.2
  let g2b : ℝ × ℝ → E3 := fun x => polarVel2 (2 * Real.pi, 0) x.2
  let g3a : ℝ × ℝ → E3 := fun x => polarVel1 (Real.pi, 0) x.2
  let g3b : ℝ × ℝ → E3 := fun x => polarVel2 (2 * Real.pi, x.1) x.2
  have h1a : ContDiff ℝ ⊤ g1a := contDiff_polarVel1.comp
    (((contDiff_const.add contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)
  have h1b : ContDiff ℝ ⊤ g1b := contDiff_polarVel2.comp
    (((contDiff_const.sub contDiff_fst).prodMk contDiff_const).prodMk contDiff_snd)
  have h2a : ContDiff ℝ ⊤ g2a := contDiff_polarVel1.comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  have h2b : ContDiff ℝ ⊤ g2b := contDiff_polarVel2.comp
    ((contDiff_const.prodMk contDiff_const).prodMk contDiff_snd)
  have h3a : ContDiff ℝ ⊤ g3a := contDiff_polarVel1.comp
    ((contDiff_const.prodMk contDiff_const).prodMk contDiff_snd)
  have h3b : ContDiff ℝ ⊤ g3b := contDiff_polarVel2.comp
    ((contDiff_const.prodMk contDiff_fst).prodMk contDiff_snd)
  obtain ⟨L₁, hL₁, hL₁v⟩ := hasFDerivAt_piecewise_h1 h1a h1b (0 : ℝ)
  obtain ⟨L₂, hL₂, hL₂v⟩ := hasFDerivAt_piecewise_h1 h2a h2b (0 : ℝ)
  obtain ⟨L₃, hL₃, hL₃v⟩ := hasFDerivAt_piecewise_h1 h3a h3b (0 : ℝ)
  refine ⟨L₁ 1, L₂ 1, L₃ 1, hL₁.hasDerivAt, hL₂.hasDerivAt, hL₃.hasDerivAt, ?_⟩
  rw [Fintype.linearIndependent_iff]
  intro c hc
  rw [Fin.sum_univ_three] at hc
  change c 0 • L₁ 1 + c 1 • L₂ 1 + c 2 • L₃ 1 = 0 at hc
  let f₁ : ℝ → E3 := fun s => if s ≤ (1 / 2 : ℝ) then deriv (fun t => g1a (t, s)) 0
    else deriv (fun t => g1b (t, s)) 0
  let f₂ : ℝ → E3 := fun s => if s ≤ (1 / 2 : ℝ) then deriv (fun t => g2a (t, s)) 0
    else deriv (fun t => g2b (t, s)) 0
  let f₃ : ℝ → E3 := fun s => if s ≤ (1 / 2 : ℝ) then deriv (fun t => g3a (t, s)) 0
    else deriv (fun t => g3b (t, s)) 0
  have hae : ∀ᵐ s ∂μ01, c 0 • f₁ s + c 1 • f₂ s + c 2 • f₃ s = 0 := by
    have hcsnd : c 0 • (L₁ 1).snd + c 1 • (L₂ 1).snd + c 2 • (L₃ 1).snd = 0 := by
      have := congr_arg WithLp.snd hc; simpa using this
    have hc1 : ((L₁ 1).snd : ℝ → E3) =ᵐ[μ01] f₁ := by
      filter_upwards [hL₁v 1] with s hs; rw [hs]; dsimp only [f₁]; rfl
    have hc2 : ((L₂ 1).snd : ℝ → E3) =ᵐ[μ01] f₂ := by
      filter_upwards [hL₂v 1] with s hs; rw [hs]; dsimp only [f₂]; rfl
    have hc3 : ((L₃ 1).snd : ℝ → E3) =ᵐ[μ01] f₃ := by
      filter_upwards [hL₃v 1] with s hs; rw [hs]; dsimp only [f₃]; rfl
    filter_upwards [Lp.coeFn_add (c 0 • (L₁ 1).snd + c 1 • (L₂ 1).snd) (c 2 • (L₃ 1).snd),
      Lp.coeFn_add (c 0 • (L₁ 1).snd) (c 1 • (L₂ 1).snd),
      Lp.coeFn_smul (c 0) (L₁ 1).snd, Lp.coeFn_smul (c 1) (L₂ 1).snd,
      Lp.coeFn_smul (c 2) (L₃ 1).snd, hc1, hc2, hc3,
      hcsnd ▸ Lp.coeFn_zero E3 2 μ01] with s ha1 ha2 hs0 hs1 hs2 e1 e2 e3 hz
    have hval : (c 0 • (L₁ 1).snd + c 1 • (L₂ 1).snd + c 2 • (L₃ 1).snd : L2Path) s = 0 := hz
    rw [ha1, Pi.add_apply, ha2, Pi.add_apply, hs0, hs1, hs2,
      Pi.smul_apply, Pi.smul_apply, Pi.smul_apply, e1, e2, e3] at hval
    exact hval
  have eval_pt : ∀ s₀ : ℝ, ∀ U : Set ℝ, IsOpen U → s₀ ∈ U → U ⊆ Icc (0 : ℝ) 1 →
      ContinuousOn (fun s => c 0 • f₁ s + c 1 • f₂ s + c 2 • f₃ s) U →
      c 0 • f₁ s₀ + c 1 • f₂ s₀ + c 2 • f₃ s₀ = 0 := by
    intro s₀ U hU hs₀ hUsub hcont
    by_contra hne
    have hpos : 0 < ‖c 0 • f₁ s₀ + c 1 • f₂ s₀ + c 2 • f₃ s₀‖ := norm_pos_iff.mpr hne
    have hnhds : ∀ᶠ s in nhds s₀, s ∈ U ∧ c 0 • f₁ s + c 1 • f₂ s + c 2 • f₃ s ≠ 0 := by
      have hc0 := (hcont s₀ hs₀).continuousAt (hU.mem_nhds hs₀)
      filter_upwards [hU.mem_nhds hs₀, hc0.eventually_ne hne] with s h1 h2 using ⟨h1, h2⟩
    obtain ⟨r, hr, hball⟩ := Metric.eventually_nhds_iff.mp hnhds
    have hmeas0 : μ01 (Metric.ball s₀ r) = 0 :=
      measure_mono_null (fun s hs => (hball hs).2) (ae_iff.mp hae)
    have hmeas_pos : 0 < μ01 (Metric.ball s₀ r) := by
      have hsub : Metric.ball s₀ r ⊆ Icc (0 : ℝ) 1 := fun s hs => hUsub (hball hs).1
      rw [Measure.restrict_apply Metric.isOpen_ball.measurableSet,
        inter_eq_self_of_subset_left hsub]
      exact Metric.measure_ball_pos volume s₀ hr
    exact hmeas_pos.ne' hmeas0
  have hf1_lo : ∀ s : ℝ, deriv (fun t => g1a (t, s)) 0 =
      mkE3 (2 * Real.cos (2 * s * Real.pi) - 4 * s * Real.pi * Real.sin (2 * s * Real.pi)) 0
        (-2 * Real.sin (2 * s * Real.pi) - 4 * s * Real.pi * Real.cos (2 * s * Real.pi)) := by
    intro s
    have harg : HasDerivAt (fun t : ℝ => 2 * s * (Real.pi + t)) (2 * s) 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) Real.pi).add (hasDerivAt_id 0)).const_mul (2 * s)
    have hlin : HasDerivAt (fun t : ℝ => 2 * (Real.pi + t)) 2 0 := by
      simpa using ((hasDerivAt_const (0 : ℝ) Real.pi).add (hasDerivAt_id 0)).const_mul 2
    have h0 : HasDerivAt (fun t : ℝ => 2 * (Real.pi + t) * Real.cos (2 * s * (Real.pi + t)))
        (2 * Real.cos (2 * s * Real.pi) - 4 * s * Real.pi * Real.sin (2 * s * Real.pi)) 0 := by
      have hc0 : HasDerivAt (fun t : ℝ => Real.cos (2 * s * (Real.pi + t)))
          (-Real.sin (2 * s * (Real.pi + 0)) * (2 * s)) 0 :=
        HasDerivAt.comp (h₂ := Real.cos) (0 : ℝ) (Real.hasDerivAt_cos _) harg
      rw [add_zero] at hc0
      have hmul := hlin.mul hc0
      have hv0 : 2 * Real.cos (2 * s * (Real.pi + 0)) +
          2 * (Real.pi + 0) * (-Real.sin (2 * s * Real.pi) * (2 * s)) =
          2 * Real.cos (2 * s * Real.pi) - 4 * s * Real.pi * Real.sin (2 * s * Real.pi) := by
        rw [add_zero]; ring
      rwa [hv0] at hmul
    have h2 : HasDerivAt (fun t : ℝ => -2 * (Real.pi + t) * Real.sin (2 * s * (Real.pi + t)))
        (-2 * Real.sin (2 * s * Real.pi) - 4 * s * Real.pi * Real.cos (2 * s * Real.pi)) 0 := by
      have hlin' : HasDerivAt (fun t : ℝ => -2 * (Real.pi + t)) (-2) 0 := by
        simpa using ((hasDerivAt_const (0 : ℝ) Real.pi).add (hasDerivAt_id 0)).const_mul (-2)
      have hs0 : HasDerivAt (fun t : ℝ => Real.sin (2 * s * (Real.pi + t)))
          (Real.cos (2 * s * (Real.pi + 0)) * (2 * s)) 0 :=
        HasDerivAt.comp (h₂ := Real.sin) (0 : ℝ) (Real.hasDerivAt_sin _) harg
      rw [add_zero] at hs0
      have hmul := hlin'.mul hs0
      have hv2 : -2 * Real.sin (2 * s * (Real.pi + 0)) +
          -2 * (Real.pi + 0) * (Real.cos (2 * s * Real.pi) * (2 * s)) =
          -2 * Real.sin (2 * s * Real.pi) - 4 * s * Real.pi * Real.cos (2 * s * Real.pi) := by
        rw [add_zero]; ring
      rwa [hv2] at hmul
    have heq : (fun t => g1a (t, s)) = fun t =>
        (2 * (Real.pi + t) * Real.cos (2 * s * (Real.pi + t))) •
          PiLp.single 2 (0 : Fin 3) (1 : ℝ) +
        (-2 * (Real.pi + t) * Real.sin (2 * s * (Real.pi + t))) •
          PiLp.single 2 (2 : Fin 3) (1 : ℝ) := by
      funext t; apply e3_ext <;> simp [g1a, polarVel1, mkE3]
    let e0 : E3 := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
    let e2 : E3 := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
    have hfull : HasDerivAt (fun t => g1a (t, s))
        ((2 * Real.cos (2 * s * Real.pi) - 4 * s * Real.pi * Real.sin (2 * s * Real.pi)) • e0 +
         (-2 * Real.sin (2 * s * Real.pi) - 4 * s * Real.pi * Real.cos (2 * s * Real.pi)) • e2)
        0 := by
      rw [heq]
      exact HasDerivAt.add (h0.smul_const e0) (h2.smul_const e2)
    rw [hfull.deriv]
    apply e3_ext <;> simp [e0, e2, mkE3]
  have hf1_hi : ∀ s : ℝ, (deriv (fun t => g1b (t, s)) 0) 1 = 0 := by
    intro s
    have h : (fun t => g1b (t, s) 1) = fun _ => 0 := by funext t; simp [g1b, polarVel2, mkE3]
    have hd : deriv (fun t => g1b (t, s) 1) 0 = (deriv (fun t => g1b (t, s)) 0) 1 := by
      have hpr : HasFDerivAt (fun t : ℝ => (t, s)) (ContinuousLinearMap.inl ℝ ℝ ℝ) 0 :=
        hasFDerivAt_prodMk_left (0 : ℝ) s
      have hf := ((h1b.differentiable (by simp) ((0 : ℝ), s)).hasFDerivAt).comp (0 : ℝ) hpr
      have hfd : deriv (fun t : ℝ => g1b (t, s)) 0 =
          (fderiv ℝ g1b ((0 : ℝ), s)).comp (ContinuousLinearMap.inl ℝ ℝ ℝ) 1 :=
        hf.hasDerivAt.deriv
      exact (((coordCLM 1).hasFDerivAt.comp (0 : ℝ) hf).hasDerivAt.deriv).trans
        (by rw [hfd]; rfl)
    rw [← hd, h]; simp
  have hf2_lo : ∀ s : ℝ, deriv (fun t => g2a (t, s)) 0 =
      mkE3 0 (2 * Real.pi * Real.cos (2 * s * Real.pi)) 0 := by
    intro s
    let e0 : E3 := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
    let e1 : E3 := PiLp.single 2 (1 : Fin 3) (1 : ℝ)
    let e2 : E3 := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
    let a : ℝ := 2 * Real.pi * Real.cos (2 * s * Real.pi)
    let b : ℝ := -2 * Real.pi * Real.sin (2 * s * Real.pi)
    have heq : (fun t => g2a (t, s)) = fun t =>
        (a * Real.cos t) • e0 + (a * Real.sin t) • e1 + b • e2 := by
      funext t; apply e3_ext <;> simp [g2a, polarVel1, mkE3, e0, e1, e2, a, b]
    have hd : HasDerivAt (fun t => g2a (t, s))
        ((a * -Real.sin 0) • e0 + (a * Real.cos 0) • e1 + 0) 0 := by
      rw [heq]
      exact HasDerivAt.add
        (HasDerivAt.add (((Real.hasDerivAt_cos 0).const_mul a).smul_const e0)
          (((Real.hasDerivAt_sin 0).const_mul a).smul_const e1))
        (hasDerivAt_const (0 : ℝ) (b • e2))
    rw [hd.deriv]; apply e3_ext <;> simp [mkE3, e0, e1, a]
  have hf2_hi : ∀ s : ℝ, deriv (fun t : ℝ => g2b (t, s)) 0 = 0 :=
    fun s => deriv_const (0 : ℝ) (polarVel2 (2 * Real.pi, 0) s)
  have hf3_lo : ∀ s : ℝ, deriv (fun t : ℝ => g3a (t, s)) 0 = 0 :=
    fun s => deriv_const (0 : ℝ) (polarVel1 (Real.pi, 0) s)
  have hf3_hi : ∀ s : ℝ, deriv (fun t => g3b (t, s)) 0 =
      mkE3 0 (-4 * Real.pi * Real.cos (4 * (1 - s) * Real.pi)) 0 := by
    intro s
    let e0 : E3 := PiLp.single 2 (0 : Fin 3) (1 : ℝ)
    let e1 : E3 := PiLp.single 2 (1 : Fin 3) (1 : ℝ)
    let e2 : E3 := PiLp.single 2 (2 : Fin 3) (1 : ℝ)
    let a : ℝ := -2 * (2 * Real.pi) * Real.cos (2 * (1 - s) * (2 * Real.pi))
    let b : ℝ := -2 * (2 * Real.pi) * Real.sin (2 * (1 - s) * (2 * Real.pi))
    have heq : (fun t => g3b (t, s)) = fun t =>
        (a * Real.cos t) • e0 + (a * Real.sin t) • e1 + b • e2 := by
      funext t; apply e3_ext <;> simp [g3b, polarVel2, mkE3, e0, e1, e2, a, b]
    have hd : HasDerivAt (fun t => g3b (t, s))
        ((a * -Real.sin 0) • e0 + (a * Real.cos 0) • e1 + 0) 0 := by
      rw [heq]
      exact HasDerivAt.add
        (HasDerivAt.add (((Real.hasDerivAt_cos 0).const_mul a).smul_const e0)
          (((Real.hasDerivAt_sin 0).const_mul a).smul_const e1))
        (hasDerivAt_const (0 : ℝ) (b • e2))
    rw [hd.deriv]; apply e3_ext
    · simp [mkE3, e0, e1]
    · simp [mkE3, e0, e1, a]; ring
    · simp [mkE3, e0, e1]
  have hcont_deriv : ∀ (g : ℝ × ℝ → E3), ContDiff ℝ ⊤ g →
      Continuous (fun s : ℝ => deriv (fun t => g (t, s)) 0) := by
    intro g hg
    have heq : (fun s : ℝ => deriv (fun t => g (t, s)) 0) = fun s =>
        fderiv ℝ g (0, s) (1, 0) := by
      funext s
      exact (((hg.differentiable (by simp) (0, s)).hasFDerivAt.comp (0 : ℝ)
        (hasFDerivAt_prodMk_left (0 : ℝ) s)).hasDerivAt).deriv
    rw [heq]
    exact ((hg.fderiv_right (m := ⊤) le_top).continuous.comp
      (Continuous.prodMk_right 0)).clm_apply continuous_const
  have hcont_lo : ContinuousOn (fun s => c 0 • f₁ s + c 1 • f₂ s + c 2 • f₃ s) (Ioo 0 (1 / 2)) := by
    refine ((((hcont_deriv g1a h1a).const_smul (c 0)).add
      ((hcont_deriv g2a h2a).const_smul (c 1))).add
      ((hcont_deriv g3a h3a).const_smul (c 2))).continuousOn.congr ?_
    intro s hs; simp only [f₁, f₂, f₃, if_pos hs.2.le]; rfl
  have hcont_hi : ContinuousOn (fun s => c 0 • f₁ s + c 1 • f₂ s + c 2 • f₃ s) (Ioo (1 / 2) 1) := by
    refine ((((hcont_deriv g1b h1b).const_smul (c 0)).add
      ((hcont_deriv g2b h2b).const_smul (c 1))).add
      ((hcont_deriv g3b h3b).const_smul (c 2))).continuousOn.congr ?_
    intro s hs; simp only [f₁, f₂, f₃, if_neg (not_le_of_gt hs.1)]; rfl
  have hc1_zero : c 1 = 0 := by
    have hev := congr_arg (fun v : E3 => v 1) (eval_pt (1 / 8) (Ioo 0 (1 / 2)) isOpen_Ioo
      ⟨by norm_num, by norm_num⟩ (fun s hs => ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩) hcont_lo)
    simp only [f₁, f₂, f₃, if_pos (by norm_num : (1 / 8 : ℝ) ≤ 1 / 2),
      hf1_lo, hf2_lo, hf3_lo, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      mkE3_apply_1, smul_eq_mul, mul_zero, add_zero, zero_add] at hev
    have harg : 2 * (1 / 8 : ℝ) * Real.pi = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four] at hev
    have hne : 2 * Real.pi * (Real.sqrt 2 / 2) ≠ 0 := by positivity
    exact (mul_eq_zero.mp hev).resolve_right hne
  have hc2_zero : c 2 = 0 := by
    have hev := congr_arg (fun v : E3 => v 1) (eval_pt (15 / 16) (Ioo (1 / 2) 1) isOpen_Ioo
      ⟨by norm_num, by norm_num⟩ (fun s hs => ⟨(by norm_num : (0 : ℝ) ≤ 1 / 2).trans hs.1.le,
        hs.2.le⟩) hcont_hi)
    simp only [f₁, f₂, f₃, if_neg (by norm_num : ¬((15 / 16 : ℝ) ≤ 1 / 2)),
      hf1_hi, hf2_hi, hf3_hi, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      mkE3_apply_1, smul_eq_mul, mul_zero, add_zero, zero_add] at hev
    have harg : 4 * (1 - (15 / 16 : ℝ)) * Real.pi = Real.pi / 4 := by ring
    rw [harg, Real.cos_pi_div_four] at hev
    have hne : -4 * Real.pi * (Real.sqrt 2 / 2) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) Real.pi_ne_zero) (by positivity)
    exact (mul_eq_zero.mp hev).resolve_right hne
  have hc0_zero : c 0 = 0 := by
    have hev := congr_arg (fun v : E3 => v 0) (eval_pt (1 / 4) (Ioo 0 (1 / 2)) isOpen_Ioo
      ⟨by norm_num, by norm_num⟩ (fun s hs => ⟨hs.1.le, hs.2.le.trans (by norm_num)⟩) hcont_lo)
    simp only [f₁, f₂, f₃, if_pos (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2),
      hf1_lo, hf2_lo, hf3_lo, PiLp.add_apply, PiLp.smul_apply, PiLp.zero_apply,
      mkE3_apply_0, smul_eq_mul, mul_zero, add_zero] at hev
    have harg : 2 * (1 / 4 : ℝ) * Real.pi = Real.pi / 2 := by ring
    rw [harg, Real.cos_pi_div_two, Real.sin_pi_div_two] at hev
    have hne : 2 * (0 : ℝ) - 4 * (1 / 4) * Real.pi * 1 ≠ 0 := by
      simp [Real.pi_ne_zero]
    exact (mul_eq_zero.mp hev).resolve_right hne
  intro i; fin_cases i
  · exact hc0_zero
  · exact hc1_zero
  · exact hc2_zero

noncomputable def aCoord (ξ : H1) : ℝ := Real.sqrt (seg1Energy ξ) - Real.pi

noncomputable def thetaCoord (ξ : H1) : ℝ :=
  Real.arcsin (pathEvalCLM (1 / 8) ξ 1 / Real.sin ((Real.pi + aCoord ξ) / 4))

noncomputable def coordExtract (ξ : H1) : ℝ × ℝ := (aCoord ξ, thetaCoord ξ)

lemma differentiableAt_coordExtract {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    DifferentiableAt ℝ coordExtract (curve1 ε) := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hεabs : |ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpe : curve1 ε = mkBroken (Real.pi + ε, 0) (2 * Real.pi - ε, 0) := by
    simpa [curve1] using sheet_eq_mkBroken (θ := 0) hεabs
  have he1_val : seg1Energy (curve1 ε) = (Real.pi + ε) ^ 2 := by
    rw [hpe, seg1Energy_mkBroken, rad2, Real.sq_sqrt (by positivity)]; ring
  have he1_diff : DifferentiableAt ℝ seg1Energy (curve1 ε) :=
    (differentiable_segEnergy (Icc 0 (1 / 2)) measurableSet_Icc) (curve1 ε)
  have ha_diff : DifferentiableAt ℝ aCoord (curve1 ε) :=
    (((Real.hasDerivAt_sqrt (by rw [he1_val]; positivity)).differentiableAt).comp (curve1 ε)
      he1_diff).sub (differentiableAt_const _)
  have ha_val : aCoord (curve1 ε) = ε := by
    rw [aCoord, he1_val, Real.sqrt_sq (by linarith)]; ring
  have hsin_pos : 0 < Real.sin ((Real.pi + aCoord (curve1 ε)) / 4) := by
    rw [ha_val]
    exact Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hnum_diff : DifferentiableAt ℝ (fun ξ : H1 => pathEvalCLM (1 / 8) ξ 1) (curve1 ε) :=
    ((coordCLM 1).comp (pathEvalCLM (1 / 8))).differentiableAt
  have hden_diff : DifferentiableAt ℝ
      (fun ξ : H1 => Real.sin ((Real.pi + aCoord ξ) / 4)) (curve1 ε) := by
    have heqd : (fun ξ : H1 => Real.sin ((Real.pi + aCoord ξ) / 4)) =
        fun ξ => Real.sin ((Real.pi + aCoord ξ) * (1 / 4 : ℝ)) := by funext ξ; ring_nf
    rw [heqd]
    exact Real.differentiable_sin.differentiableAt.comp (curve1 ε)
      (((differentiableAt_const (c := Real.pi)).add ha_diff).mul_const (1 / 4 : ℝ))
  have hnum_val : pathEvalCLM (1 / 8) (curve1 ε) 1 = 0 := by
    change pathEval (curve1 ε) (1 / 8) 1 = 0
    have hmid : expNorth (Real.pi + ε, 0) = expSouth (2 * Real.pi - ε, 0) := by
      have h1 := expNorth_polar (r := Real.pi + ε) (θ := 0) (by linarith)
      have h2 := expSouth_polar (r := 2 * Real.pi - ε) (θ := 0) (by linarith)
      rw [show Real.pi + ε = ε + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi] at h1
      rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub] at h2
      simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h1 h2
      rw [show ε + Real.pi = Real.pi + ε by ring] at h1
      exact h1.trans h2.symm
    rw [hpe, pathEval_mkBroken hmid ⟨by norm_num, by norm_num⟩, if_pos (by norm_num)]
    simp [geoCurve, northPole, horiz, mkE3]
  let numFn : H1 → ℝ := fun ξ => pathEvalCLM (1 / 8) ξ 1
  let denFn : H1 → ℝ := fun ξ => Real.sin ((Real.pi + aCoord ξ) / 4)
  have hnum' : DifferentiableAt ℝ numFn (curve1 ε) := hnum_diff
  have hden' : DifferentiableAt ℝ denFn (curve1 ε) := hden_diff
  have hinv' : DifferentiableAt ℝ (fun ξ : H1 => (denFn ξ)⁻¹) (curve1 ε) :=
    (hasDerivAt_inv hsin_pos.ne').differentiableAt.comp (curve1 ε) hden'
  have hquot_diff : DifferentiableAt ℝ (fun ξ : H1 => numFn ξ / denFn ξ) (curve1 ε) := by
    have hm : DifferentiableAt ℝ (fun ξ : H1 => numFn ξ * (denFn ξ)⁻¹) (curve1 ε) :=
      hnum'.mul hinv'
    simpa only [div_eq_mul_inv] using hm
  have hθ_diff : DifferentiableAt ℝ thetaCoord (curve1 ε) :=
    (Real.differentiableAt_arcsin.mpr
      (by dsimp [numFn, denFn]; rw [hnum_val, zero_div]; constructor <;> norm_num)).comp
      (curve1 ε) hquot_diff
  exact ha_diff.prodMk hθ_diff

lemma eventually_sheet_coordExtract {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 4) :
    ∀ᶠ ξ in nhds (curve1 ε), ξ ∈ S_geod → sheet (coordExtract ξ) = ξ := by
  have hpi3 : 3 < Real.pi := Real.pi_gt_three
  have hpi4 : Real.pi < 4 := Real.pi_lt_four
  have hεabs : |ε| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpe : curve1 ε = mkBroken (Real.pi + ε, 0) (2 * Real.pi - ε, 0) := by
    simpa [curve1] using sheet_eq_mkBroken (θ := 0) hεabs
  have hmid_e : expNorth (Real.pi + ε, 0) = expSouth (2 * Real.pi - ε, 0) := by
    have h1 := expNorth_polar (r := Real.pi + ε) (θ := 0) (by linarith)
    have h2 := expSouth_polar (r := 2 * Real.pi - ε) (θ := 0) (by linarith)
    rw [show Real.pi + ε = ε + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi] at h1
    rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub] at h2
    simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h1 h2
    rw [show ε + Real.pi = Real.pi + ε by ring] at h1
    exact h1.trans h2.symm
  let r1Fn : H1 → ℝ := fun ξ => Real.sqrt (seg1Energy ξ)
  let r2Fn : H1 → ℝ := fun ξ => Real.sqrt (seg2Energy ξ)
  have hr1_cont : Continuous r1Fn :=
    Real.continuous_sqrt.comp
      (differentiable_segEnergy (Icc 0 (1 / 2)) measurableSet_Icc).continuous
  have hr2_cont : Continuous r2Fn :=
    Real.continuous_sqrt.comp
      (differentiable_segEnergy (Ioc (1 / 2) 1) measurableSet_Ioc).continuous
  have hr1_pe : r1Fn (curve1 ε) = Real.pi + ε := by
    simp only [r1Fn, hpe, seg1Energy_mkBroken, rad2]
    rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  have hr2_pe : r2Fn (curve1 ε) = 2 * Real.pi - ε := by
    simp only [r2Fn, hpe, seg2Energy_mkBroken, rad2]
    rw [Real.sq_sqrt (by positivity), zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
  have hsin_e : 0 < Real.sin ((Real.pi + ε) / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hev0_cont : Continuous (fun ξ : H1 => pathEvalCLM (1 / 8) ξ 0) :=
    ((coordCLM 0).comp (pathEvalCLM (1 / 8))).continuous
  have hev0_pe : 0 < pathEvalCLM (1 / 8) (curve1 ε) 0 := by
    change 0 < pathEval (curve1 ε) (1 / 8) 0
    rw [hpe, pathEval_mkBroken hmid_e ⟨by norm_num, by norm_num⟩, if_pos (by norm_num)]
    have hn : ‖horiz (Real.pi + ε, 0)‖ = Real.pi + ε := by
      have hsq : ‖horiz (Real.pi + ε, 0)‖ ^ 2 = (Real.pi + ε) ^ 2 := by
        rw [norm_sq_e3]; simp [horiz, mkE3]
      nlinarith [norm_nonneg (horiz (Real.pi + ε, 0))]
    have hne : Real.pi + ε ≠ 0 := by linarith
    have hsinc := alpha_sinc_mul_norm (2 * (1 / 8 : ℝ)) (Real.pi + ε) hne
    rw [geoCurve, hn, hsinc]
    simp only [northPole, horiz, PiLp.add_apply, PiLp.smul_apply, mkE3_apply_0, smul_eq_mul,
      mul_zero, zero_add, show 2 * (1 / 8 : ℝ) * (Real.pi + ε) = (Real.pi + ε) / 4 by ring]
    rw [div_mul_cancel₀ _ hne]
    exact hsin_e
  have h1 : ∀ᶠ ξ in nhds (curve1 ε), r1Fn ξ ∈ Ioo (Real.pi + ε / 2) (Real.pi + 3 * ε / 2) :=
    hr1_cont.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by rw [hr1_pe]; linarith) (by rw [hr1_pe]; linarith))
  have h2 : ∀ᶠ ξ in nhds (curve1 ε),
      r2Fn ξ ∈ Ioo (2 * Real.pi - 3 * ε / 2) (2 * Real.pi - ε / 2) :=
    hr2_cont.continuousAt.preimage_mem_nhds
      (Ioo_mem_nhds (by rw [hr2_pe]; linarith) (by rw [hr2_pe]; linarith))
  have h3 : ∀ᶠ ξ in nhds (curve1 ε), 0 < pathEvalCLM (1 / 8) ξ 0 :=
    hev0_cont.continuousAt.preimage_mem_nhds (Ioi_mem_nhds hev0_pe)
  filter_upwards [h1, h2, h3] with ξ hξ1 hξ2 hξ3 hξS
  obtain ⟨u, w, hmid, rfl⟩ := mem_S_classify hξS
  have hru : rad2 u = r1Fn (mkBroken u w) := by
    simp [r1Fn, seg1Energy_mkBroken, Real.sqrt_sq (rad2_nonneg u)]
  have hrw : rad2 w = r2Fn (mkBroken u w) := by
    simp [r2Fn, seg2Energy_mkBroken, Real.sqrt_sq (rad2_nonneg w)]
  let a : ℝ := rad2 u - Real.pi
  let b : ℝ := 2 * Real.pi - rad2 w
  have ha_pos : 0 < a := by simp only [a, hru]; linarith [hξ1.1]
  have ha_lt : a < 1 := by simp only [a, hru]; linarith [hξ1.2]
  have hb_pos : 0 < b := by simp only [b, hrw]; linarith [hξ2.2]
  have hb_lt : b < 1 := by simp only [b, hrw]; linarith [hξ2.1]
  have hru_pos : 0 < rad2 u := by linarith
  have hrw_pos : 0 < rad2 w := by linarith
  have hnu : ‖horiz u‖ = rad2 u := by
    nlinarith [norm_sq_horiz u, norm_nonneg (horiz u), rad2_nonneg u]
  have hnw : ‖horiz w‖ = rad2 w := by
    nlinarith [norm_sq_horiz w, norm_nonneg (horiz w), rad2_nonneg w]
  have hab : a = b := by
    have hz := congr_arg (fun q : E3 => q 2) hmid
    rw [expNorth, expSouth, geoCurve, geoCurve, hnu, hnw, one_mul, one_mul] at hz
    simp only [northPole, southPole, horiz, PiLp.add_apply, PiLp.smul_apply, mkE3_apply_2,
      smul_eq_mul, mul_zero, add_zero, mul_one, mul_neg] at hz
    have hru' : rad2 u = a + Real.pi := by dsimp [a]; ring
    have hrw' : rad2 w = 2 * Real.pi - b := by dsimp [b]; ring
    rw [hru', Real.cos_add_pi, hrw', one_mul, Real.cos_two_pi_sub] at hz
    have hcos : Real.cos a = Real.cos b := by linarith
    exact Real.strictAntiOn_cos.injOn ⟨ha_pos.le, by linarith⟩ ⟨hb_pos.le, by linarith⟩ hcos
  have ha_eq : aCoord (mkBroken u w) = a := by simp [aCoord, a, ← hru, r1Fn]
  have hsin_pos : 0 < Real.sin ((Real.pi + a) / 4) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith)
  have hev_eq : ∀ i : Fin 2, pathEvalCLM (1 / 8) (mkBroken u w) i.castSucc =
      Real.sin ((Real.pi + a) / 4) * ((if i = 0 then u.1 else u.2) / rad2 u) := by
    intro i
    change pathEval (mkBroken u w) (1 / 8) i.castSucc = _
    rw [pathEval_mkBroken hmid ⟨by norm_num, by norm_num⟩, if_pos (by norm_num)]
    have hsinc := alpha_sinc_mul_norm (2 * (1 / 8 : ℝ)) (rad2 u) hru_pos.ne'
    rw [geoCurve, hnu, hsinc,
      show 2 * (1 / 8 : ℝ) * rad2 u = (Real.pi + a) / 4 by simp [a]; ring]
    fin_cases i
    · simp [northPole, horiz, mkE3]; ring
    · simp [northPole, horiz, mkE3]; ring
  have hu1_pos : 0 < u.1 := by
    have h0 := hev_eq 0
    simp only [Fin.castSucc_zero, if_true] at h0
    rw [h0] at hξ3
    have hdiv : 0 < u.1 / rad2 u := (mul_pos_iff_of_pos_left hsin_pos).mp hξ3
    exact (div_pos_iff_of_pos_right hru_pos).mp hdiv
  have htheta_eq : thetaCoord (mkBroken u w) = Real.arcsin (u.2 / rad2 u) := by
    rw [thetaCoord, ha_eq]
    have h1 := hev_eq 1
    simp only [show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
      show ¬((1 : Fin 2) = 0) by omega, if_false] at h1
    rw [h1, mul_div_cancel_left₀ _ hsin_pos.ne']
  let θ : ℝ := thetaCoord (mkBroken u w)
  have hu_sq : u.1 ^ 2 + u.2 ^ 2 = rad2 u ^ 2 := (Real.sq_sqrt (by positivity)).symm
  have hu2_le : |u.2 / rad2 u| ≤ 1 := by
    rw [abs_div, abs_of_pos hru_pos, div_le_one hru_pos]
    have : u.2 ^ 2 ≤ rad2 u ^ 2 := by nlinarith [sq_nonneg u.1]
    exact abs_le_of_sq_le_sq this hru_pos.le
  have hsinθ : Real.sin θ = u.2 / rad2 u := by
    rw [show θ = _ from htheta_eq]
    exact Real.sin_arcsin (abs_le.mp hu2_le).1 (abs_le.mp hu2_le).2
  have hcosθ : Real.cos θ = u.1 / rad2 u := by
    rw [show θ = _ from htheta_eq, Real.cos_arcsin]
    have heq : 1 - (u.2 / rad2 u) ^ 2 = (u.1 / rad2 u) ^ 2 := by
      field_simp [hru_pos.ne']; linarith
    rw [heq, Real.sqrt_sq (div_pos hu1_pos hru_pos).le]
  have hu_rec : ((Real.pi + a) * Real.cos θ, (Real.pi + a) * Real.sin θ) = u := by
    have hpa : Real.pi + a = rad2 u := by simp [a]
    rw [hpa, hcosθ, hsinθ, mul_div_cancel₀ _ hru_pos.ne', mul_div_cancel₀ _ hru_pos.ne']
  have hw_rec : ((2 * Real.pi - a) * Real.cos θ, (2 * Real.pi - a) * Real.sin θ) = w := by
    have hpa : 2 * Real.pi - a = rad2 w := by rw [hab]; simp [b]
    have hsin_a : Real.sin a ≠ 0 := (Real.sin_pos_of_pos_of_lt_pi ha_pos (by linarith)).ne'
    have hxy : ∀ i : Fin 2,
        -Real.sin a * ((if i = 0 then u.1 else u.2) / rad2 u) =
        -Real.sin a * ((if i = 0 then w.1 else w.2) / rad2 w) := by
      intro i
      have hi := congr_arg (fun q : E3 => q i.castSucc) hmid
      rw [expNorth, expSouth, geoCurve, geoCurve, hnu, hnw,
        alpha_sinc_mul_norm 1 (rad2 u) hru_pos.ne',
        alpha_sinc_mul_norm 1 (rad2 w) hrw_pos.ne', one_mul, one_mul] at hi
      have hsu : Real.sin (rad2 u) = -Real.sin a := by
        rw [show rad2 u = a + Real.pi by dsimp [a]; ring, Real.sin_add_pi]
      have hsw : Real.sin (rad2 w) = -Real.sin a := by
        rw [← hpa, Real.sin_two_pi_sub]
      rw [hsu, hsw] at hi
      fin_cases i
      · change _ at hi
        simp only [Fin.zero_eta, Fin.castSucc_zero, northPole, southPole, horiz,
          PiLp.add_apply, PiLp.smul_apply, mkE3_apply_0, smul_eq_mul, mul_zero, zero_add,
          if_true] at hi ⊢
        calc -Real.sin a * (u.1 / rad2 u) = -Real.sin a / rad2 u * u.1 := by ring
          _ = -Real.sin a / rad2 w * w.1 := hi
          _ = -Real.sin a * (w.1 / rad2 w) := by ring
      · have hne1 : ¬((1 : Fin 2) = 0) := by omega
        simp only [Fin.mk_one, show (1 : Fin 2).castSucc = (1 : Fin 3) from rfl,
          northPole, southPole, horiz, PiLp.add_apply, PiLp.smul_apply, mkE3_apply_1,
          smul_eq_mul, mul_zero, zero_add, if_neg hne1] at hi ⊢
        calc -Real.sin a * (u.2 / rad2 u) = -Real.sin a / rad2 u * u.2 := by ring
          _ = -Real.sin a / rad2 w * w.2 := hi
          _ = -Real.sin a * (w.2 / rad2 w) := by ring
    have h0 := mul_left_cancel₀ (neg_ne_zero.mpr hsin_a) (hxy 0)
    have h1 := mul_left_cancel₀ (neg_ne_zero.mpr hsin_a) (hxy 1)
    simp only [if_true, show ¬((1 : Fin 2) = 0) by omega, if_false] at h0 h1
    rw [hpa, hcosθ, hsinθ, h0, h1, mul_div_cancel₀ _ hrw_pos.ne', mul_div_cancel₀ _ hrw_pos.ne']
  change sheet (aCoord (mkBroken u w), θ) = mkBroken u w
  rw [ha_eq, sheet_eq_mkBroken (abs_lt.mpr ⟨by linarith, ha_lt⟩), hu_rec, hw_rec]

theorem not_submanifold_S_geod :
    ¬ IsFiniteDimSmoothSubmanifold (HxyPaths unitSphere northPole southPole) S_geod := by
  intro ⟨_, hchart⟩
  obtain ⟨H, F, U, V, φ, ψ, _, _, hFfin, hU, hV, hp0U, hφUV, hψVU, hL, hR,
    hφs, hψs, hφ0, _, himgS⟩ := hchart p0 p0_mem_S
  have : Module.Finite ℝ F := hFfin
  have hFclosed : IsClosed (F : Set H1) := F.closed_of_finiteDimensional
  -- Lower bound: `3 ≤ finrank F` at `p0`
  have hφ_diff0 : HasFDerivAt φ (fderiv ℝ φ p0) p0 :=
    ((hφs.differentiableOn (by simp) p0 hp0U).differentiableAt (hU.mem_nhds hp0U)).hasFDerivAt
  have h0V : (0 : H1) ∈ V := hφ0 ▸ hφUV hp0U
  have hψ_diff0 : HasFDerivAt ψ (fderiv ℝ ψ 0) 0 :=
    ((hψs.differentiableOn (by simp) 0 h0V).differentiableAt (hV.mem_nhds h0V)).hasFDerivAt
  have hD0_inj : Function.Injective (fderiv ℝ φ p0) := by
    have hcomp : HasFDerivAt (ψ ∘ φ) ((fderiv ℝ ψ 0).comp (fderiv ℝ φ p0)) p0 :=
      (show HasFDerivAt ψ (fderiv ℝ ψ 0) (φ p0) by rwa [hφ0]).comp p0 hφ_diff0
    have hid : HasFDerivAt (ψ ∘ φ) (ContinuousLinearMap.id ℝ H1) p0 :=
      (hasFDerivAt_id p0).congr_of_eventuallyEq
        (eventually_of_mem (hU.mem_nhds hp0U) (fun q hq => hL hq))
    have heq := hcomp.unique hid
    intro x y hxy
    have := congr_arg (fun T : H1 →L[ℝ] H1 => T x) heq
    have that := congr_arg (fun T : H1 →L[ℝ] H1 => T y) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at this that
    rw [← this, ← that, hxy]
  have curve_mem_F : ∀ (c : ℝ → H1) (v : H1), c 0 = p0 →
      (∀ᶠ t in nhds (0 : ℝ), c t ∈ S_geod) → HasDerivAt c v 0 → fderiv ℝ φ p0 v ∈ F := by
    intro c v hc0 hcS hcd
    have hd : HasDerivAt (φ ∘ c) (fderiv ℝ φ p0 v) 0 :=
      (show HasFDerivAt φ (fderiv ℝ φ p0) (c 0) by rwa [hc0]).comp_hasDerivAt 0 hcd
    have hlim : Tendsto (fun t : ℝ => t⁻¹ • φ (c t)) (nhdsWithin 0 {(0 : ℝ)}ᶜ)
        (nhds (fderiv ℝ φ p0 v)) := by
      simpa [Function.comp, hc0, hφ0, slope_def_module] using hd.tendsto_slope_zero
    have hcU : ∀ᶠ t in nhds (0 : ℝ), c t ∈ U :=
      hcd.continuousAt.preimage_mem_nhds (hc0.symm ▸ hU.mem_nhds hp0U)
    have hmemF : ∀ᶠ t in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, t⁻¹ • φ (c t) ∈ (F : Set H1) := by
      refine eventually_nhdsWithin_of_eventually_nhds ?_
      filter_upwards [hcU, hcS] with t htU htS
      have hφm : φ (c t) ∈ V ∩ (F : Set H1) := himgS ▸ ⟨c t, ⟨htU, htS⟩, rfl⟩
      exact F.smul_mem t⁻¹ hφm.2
    exact hFclosed.mem_of_tendsto hlim hmemF
  obtain ⟨v₁, v₂, v₃, hd₁, hd₂, hd₃, hli⟩ := three_indep_curves
  have h1F : fderiv ℝ φ p0 v₁ ∈ F := curve_mem_F curve1 v₁ (by simp [curve1, sheet, p0])
    (by filter_upwards [Metric.ball_mem_nhds (0 : ℝ) one_pos] with t ht
        exact sheet_mem_S (by simpa using ht)) hd₁
  have h2F : fderiv ℝ φ p0 v₂ ∈ F := curve_mem_F curve2 v₂ rfl
    (Eventually.of_forall curve2_mem_S) hd₂
  have h3F : fderiv ℝ φ p0 v₃ ∈ F := curve_mem_F curve3 v₃ rfl
    (Eventually.of_forall curve3_mem_S) hd₃
  let w : Fin 3 → F := ![⟨fderiv ℝ φ p0 v₁, h1F⟩, ⟨fderiv ℝ φ p0 v₂, h2F⟩,
    ⟨fderiv ℝ φ p0 v₃, h3F⟩]
  have hw_li : LinearIndependent ℝ w := by
    rw [Fintype.linearIndependent_iff]
    intro c hc
    rw [Fin.sum_univ_three] at hc
    have hval : c 0 • fderiv ℝ φ p0 v₁ + c 1 • fderiv ℝ φ p0 v₂ + c 2 • fderiv ℝ φ p0 v₃ = 0 :=
      congr_arg Subtype.val hc
    have hmap : fderiv ℝ φ p0 (c 0 • v₁ + c 1 • v₂ + c 2 • v₃) = fderiv ℝ φ p0 0 := by
      simp only [map_add, map_smul, map_zero]; exact hval
    have h0 : c 0 • v₁ + c 1 • v₂ + c 2 • v₃ = 0 := hD0_inj hmap
    exact Fintype.linearIndependent_iff.mp hli c (by simpa [Fin.sum_univ_three] using h0)
  have hge3 : 3 ≤ Module.finrank ℝ F := by
    simpa using hw_li.fintype_card_le_finrank
  -- Upper bound: `finrank F ≤ 2` at a nearby point `curve1 ε ∈ U` with `0 < ε < 1/4`
  have hc1_U : ∀ᶠ t in nhds (0 : ℝ), curve1 t ∈ U :=
    hd₁.continuousAt.preimage_mem_nhds (by simpa [curve1, sheet, p0] using hU.mem_nhds hp0U)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hc1_U
  let ε : ℝ := min (δ / 2) (1 / 8)
  have hε0 : 0 < ε := lt_min (half_pos hδ) (by norm_num)
  have hε1 : ε < 1 / 4 := (min_le_right _ _).trans_lt (by norm_num)
  have hpεU : curve1 ε ∈ U := hball (by
    rw [Real.dist_eq, sub_zero, abs_of_pos hε0]
    exact (min_le_left _ _).trans_lt (half_lt_self hδ))
  have hpεS : curve1 ε ∈ S_geod := sheet_mem_S (abs_lt.mpr ⟨by linarith, by linarith⟩)
  let qε : H1 := φ (curve1 ε)
  have hqεVF : qε ∈ V ∩ (F : Set H1) := himgS ▸ ⟨curve1 ε, ⟨hpεU, hpεS⟩, rfl⟩
  have hψ_diffe : HasFDerivAt ψ (fderiv ℝ ψ qε) qε :=
    ((hψs.differentiableOn (by simp) qε hqεVF.1).differentiableAt (hV.mem_nhds hqεVF.1)).hasFDerivAt
  have hφ_diffe : HasFDerivAt φ (fderiv ℝ φ (curve1 ε)) (curve1 ε) :=
    ((hφs.differentiableOn (by simp) (curve1 ε) hpεU).differentiableAt
      (hU.mem_nhds hpεU)).hasFDerivAt
  have hψqε : ψ qε = curve1 ε := hL hpεU
  have hDe_inj : Function.Injective (fderiv ℝ ψ qε) := by
    have hcomp : HasFDerivAt (φ ∘ ψ) ((fderiv ℝ φ (curve1 ε)).comp (fderiv ℝ ψ qε)) qε :=
      (show HasFDerivAt φ (fderiv ℝ φ (curve1 ε)) (ψ qε) by rwa [hψqε]).comp qε hψ_diffe
    have hid : HasFDerivAt (φ ∘ ψ) (ContinuousLinearMap.id ℝ H1) qε :=
      (hasFDerivAt_id qε).congr_of_eventuallyEq
        (eventually_of_mem (hV.mem_nhds hqεVF.1) (fun z hz => hR hz))
    have heq := hcomp.unique hid
    intro x y hxy
    have h1 := congr_arg (fun T : H1 →L[ℝ] H1 => T x) heq
    have h2 := congr_arg (fun T : H1 →L[ℝ] H1 => T y) heq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply] at h1 h2
    rw [← h1, ← h2, hxy]
  have hce_val : coordExtract (curve1 ε) = (ε, 0) := by
    have hpi3 : 3 < Real.pi := Real.pi_gt_three
    have hpe : curve1 ε = mkBroken (Real.pi + ε, 0) (2 * Real.pi - ε, 0) := by
      simpa [curve1] using sheet_eq_mkBroken (θ := 0) (abs_lt.mpr ⟨by linarith, by linarith⟩)
    have hmid_e : expNorth (Real.pi + ε, 0) = expSouth (2 * Real.pi - ε, 0) := by
      have h1 := expNorth_polar (r := Real.pi + ε) (θ := 0) (by linarith)
      have h2 := expSouth_polar (r := 2 * Real.pi - ε) (θ := 0) (by linarith)
      rw [show Real.pi + ε = ε + Real.pi by ring, Real.sin_add_pi, Real.cos_add_pi] at h1
      rw [Real.sin_two_pi_sub, Real.cos_two_pi_sub] at h2
      simp only [Real.cos_zero, Real.sin_zero, mul_one, mul_zero] at h1 h2
      rw [show ε + Real.pi = Real.pi + ε by ring] at h1
      exact h1.trans h2.symm
    have ha : aCoord (curve1 ε) = ε := by
      rw [aCoord, hpe, seg1Energy_mkBroken, rad2, Real.sq_sqrt (by positivity),
        zero_pow two_ne_zero, add_zero, Real.sqrt_sq (by linarith)]
      ring
    have hθ : thetaCoord (curve1 ε) = 0 := by
      rw [thetaCoord]
      have h0 : pathEvalCLM (1 / 8) (curve1 ε) 1 = 0 := by
        change pathEval (curve1 ε) (1 / 8) 1 = 0
        rw [hpe, pathEval_mkBroken hmid_e ⟨by norm_num, by norm_num⟩, if_pos (by norm_num)]
        simp [geoCurve, northPole, horiz, mkE3]
      rw [h0, zero_div, Real.arcsin_zero]
    exact Prod.ext ha hθ
  obtain ⟨Ls, hLs⟩ := hasFDerivAt_sheet (ε, 0)
  have hce_diff : HasFDerivAt coordExtract (fderiv ℝ coordExtract (curve1 ε)) (curve1 ε) :=
    (differentiableAt_coordExtract hε0 hε1).hasFDerivAt
  have hret := eventually_sheet_coordExtract hε0 hε1
  let K2 : Submodule ℝ H1 := LinearMap.range (Ls : ℝ × ℝ →ₗ[ℝ] H1)
  have hmap_le : F.map (fderiv ℝ ψ qε : H1 →ₗ[ℝ] H1) ≤ K2 := by
    rintro _ ⟨y, hyF, rfl⟩
    let σ : ℝ → H1 := fun t => ψ (qε + t • y)
    have hline : HasDerivAt (fun t : ℝ => qε + t • y) y 0 := by
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const y).const_add qε
    have hσd : HasDerivAt σ (fderiv ℝ ψ qε y) 0 :=
      (show HasFDerivAt ψ (fderiv ℝ ψ qε) (qε + (0 : ℝ) • y) by
        simpa using hψ_diffe).comp_hasDerivAt
        0 hline
    have hσ0 : σ 0 = curve1 ε := by simp [σ, hψqε]
    have hσS : ∀ᶠ t in nhds (0 : ℝ), σ t ∈ S_geod := by
      have htV : ∀ᶠ t in nhds (0 : ℝ), qε + t • y ∈ V :=
        hline.continuousAt.preimage_mem_nhds (by simpa using hV.mem_nhds hqεVF.1)
      filter_upwards [htV] with t ht
      have hmem : qε + t • y ∈ V ∩ (F : Set H1) :=
        ⟨ht, F.add_mem hqεVF.2 (F.smul_mem t hyF)⟩
      rw [← himgS] at hmem
      rcases hmem with ⟨ξ, ⟨hξU, hξS⟩, hφξ⟩
      have : σ t = ξ := by simp only [σ, ← hφξ, hL hξU]
      exact this ▸ hξS
    have hσ_ret : (fun t => sheet (coordExtract (σ t))) =ᶠ[nhds (0 : ℝ)] σ := by
      filter_upwards [hσd.continuousAt.preimage_mem_nhds (hσ0.symm ▸ hret), hσS] with t h1 h2
      exact h1 h2
    have hsc : HasFDerivAt (sheet ∘ coordExtract)
        (Ls.comp (fderiv ℝ coordExtract (curve1 ε))) (curve1 ε) :=
      (show HasFDerivAt sheet Ls (coordExtract (curve1 ε)) by rwa [hce_val]).comp
        (curve1 ε) hce_diff
    have hcomp_d : HasDerivAt (fun t => sheet (coordExtract (σ t)))
        (Ls (fderiv ℝ coordExtract (curve1 ε) (fderiv ℝ ψ qε y))) 0 :=
      (show HasFDerivAt (sheet ∘ coordExtract)
        (Ls.comp (fderiv ℝ coordExtract (curve1 ε))) (σ 0) by rwa [hσ0]).comp_hasDerivAt 0 hσd
    have heq : fderiv ℝ ψ qε y = Ls (fderiv ℝ coordExtract (curve1 ε) (fderiv ℝ ψ qε y)) :=
      hσd.unique (hcomp_d.congr_of_eventuallyEq hσ_ret.symm)
    exact ⟨fderiv ℝ coordExtract (curve1 ε) (fderiv ℝ ψ qε y), heq.symm⟩
  have : FiniteDimensional ℝ K2 := LinearMap.finiteDimensional_range (Ls : ℝ × ℝ →ₗ[ℝ] H1)
  let Tlin : F →ₗ[ℝ] H1 := (fderiv ℝ ψ qε : H1 →ₗ[ℝ] H1).comp F.subtype
  have hTinj : Function.Injective Tlin := fun a b hab => Subtype.ext (hDe_inj hab)
  have hTrange : LinearMap.range Tlin = F.map (fderiv ℝ ψ qε : H1 →ₗ[ℝ] H1) := by
    ext z; simp [Tlin]
  have hle2 : Module.finrank ℝ F ≤ 2 := by
    calc Module.finrank ℝ F
        = Module.finrank ℝ (LinearMap.range Tlin) :=
          (LinearEquiv.ofInjective Tlin hTinj).finrank_eq
      _ = Module.finrank ℝ (F.map (fderiv ℝ ψ qε : H1 →ₗ[ℝ] H1)) := by rw [hTrange]
      _ ≤ Module.finrank ℝ K2 := Submodule.finrank_mono hmap_le
      _ ≤ Module.finrank ℝ (ℝ × ℝ) := LinearMap.finrank_range_le (Ls : ℝ × ℝ →ₗ[ℝ] H1)
      _ = 2 := by simp
  omega

end OMA.Proof_mo_212086

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_212086.main) := by
  intro h
  exact OMA.Proof_mo_212086.not_submanifold_S_geod
    (h 3 2 OMA.Proof_mo_212086.unitSphere
      OMA.Proof_mo_212086.isCompactSmoothSubmanifold_unitSphere
      OMA.Proof_mo_212086.northPole OMA.Proof_mo_212086.northPole_mem
      OMA.Proof_mo_212086.southPole OMA.Proof_mo_212086.southPole_mem
      2 (by omega) OMA.Proof_mo_212086.tau2 OMA.Proof_mo_212086.isUnitPartition_tau2)
