import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of R1.H1: unbounded integerization of normalized full-span Morse
configurations. By the inverse function theorem on the joint parameter-state
map (q, a, x) -> (q, a, F(q, a, x)), any finite sample S of nondegenerate
equilibria persists as a disjoint family of nondegenerate equilibria for all
(q, a) in a neighborhood of (p, b). Picking a nearby rational configuration
with nonzero total charge and clearing denominators yields an integer
configuration with an equal-cardinality sample of nondegenerate equilibria.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1

open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ
abbrev P (n : ℕ) := (Fin n → ℝ) × (Fin n → E)

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def dCoulomb (v : E) : E →L[ℝ] E :=
  (‖v‖ ^ 3)⁻¹ •
    (ContinuousLinearMap.id ℝ E -
      (3 / ‖v‖ ^ 2) • ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ v) v)

noncomputable def force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E :=
  ∑ j, (q j / ‖x - a j‖ ^ 3) • (x - a j)

noncomputable def dForce {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) : E →L[ℝ] E :=
  ∑ j, q j • dCoulomb (x - a j)

lemma force_eq_sum_coulomb {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    force q a x = ∑ j, q j • coulomb (x - a j) := by
  simp [force, coulomb, div_eq_mul_inv, smul_smul]

lemma grad_zero {V : E → ℝ} {x : E} :
    ∇ V x = 0 ↔ fderiv ℝ V x = 0 := by
  rw [← toDual_gradient]
  exact (toDual ℝ _).map_eq_zero_iff.symm

lemma hessian_iff (V : E → ℝ) (x : E) :
    HasNondegenerateHessianAt V x ↔ (fderiv ℝ (fderiv ℝ V) x).IsInvertible := by
  let L := fderiv ℝ (fderiv ℝ V) x
  change (∀ v : E, v ≠ 0 → ∃ w, iteratedFDeriv ℝ 2 V x ![v, w] ≠ 0) ↔ L.IsInvertible
  simp only [iteratedFDeriv_two_apply, Matrix.cons_val_zero, Matrix.cons_val_one]
  change (∀ v : E, v ≠ 0 → ∃ w, L v w ≠ 0) ↔ L.IsInvertible
  constructor
  · intro h
    have hk : L.ker = ⊥ := by
      apply LinearMap.ker_eq_bot'.mpr
      intro v hv
      by_contra hn
      obtain ⟨w, hw⟩ := h v hn
      change L v = 0 at hv
      exact hw (by rw [hv]; rfl)
    have hdim : Module.finrank ℝ E = Module.finrank ℝ Dual :=
      (toDual ℝ E).toLinearEquiv.finrank_eq
    have hr : L.range = ⊤ := LinearMap.range_eq_top.mpr
      ((LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp
        (LinearMap.ker_eq_bot.mp hk))
    exact ⟨ContinuousLinearEquiv.ofBijective L hk hr, rfl⟩
  · rintro ⟨A, hA⟩ v hv
    by_contra! h
    apply hv
    apply A.injective
    rw [map_zero]
    change (A : E →L[ℝ] Dual) v = 0
    rw [hA]
    ext w
    exact h w

lemma dist_derivative (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => dist y a) ((dist x a)⁻¹ • innerSL ℝ (x - a)) x := by
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr h)
  have hs : HasFDerivAt (fun y : E => ‖y - a‖ ^ 2) (2 • innerSL ℝ (x - a)) x := by
    simpa using ((hasFDerivAt_id x).sub_const a).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    simp [dist_eq_norm, Real.sqrt_sq (norm_nonneg _)]
  · simp only [dist_eq_norm, Real.sqrt_sq (norm_nonneg _), ← Nat.cast_smul_eq_nsmul ℝ, smul_smul]
    congr 1
    field_simp
    norm_num

noncomputable def dCharge (q : ℝ) (a x : E) : E →L[ℝ] ℝ :=
  (-q / dist x a ^ 3) • innerSL ℝ (x - a)

lemma charge_derivative (q : ℝ) (a x : E) (h : x ≠ a) :
    HasFDerivAt (fun y => q / dist y a) (dCharge q a x) x := by
  have hn : dist x a ≠ 0 := dist_ne_zero.mpr h
  have hd := dist_derivative a x h
  convert! ((hasDerivAt_inv hn).comp_hasFDerivAt x hd).const_mul q using 1
  dsimp [dCharge]
  rw [smul_smul, smul_smul]
  congr 1
  field_simp

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))).fderiv

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma force_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (force q a) x := by
  have heq : force q a = fun y => ∑ j, q j • coulomb (y - a j) :=
    funext (force_eq_sum_coulomb q a)
  rw [heq]
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma hasFDerivAt_norm' {v : E} (hv : v ≠ 0) :
    HasFDerivAt (fun y : E => ‖y‖) (‖v‖⁻¹ • innerSL ℝ v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hs : HasFDerivAt (fun y : E => ‖y‖ ^ 2) ((2 : ℝ) • innerSL ℝ v) v := by
    simpa [← Nat.cast_smul_eq_nsmul ℝ] using (hasFDerivAt_id v).norm_sq
  convert! hs.sqrt (pow_ne_zero 2 hn) using 1
  · funext y
    exact (Real.sqrt_sq (norm_nonneg y)).symm
  · ext w
    simp only [ContinuousLinearMap.smul_apply, innerSL_apply_apply, Real.sqrt_sq (norm_nonneg v)]
    field_simp
    ring

lemma hasFDerivAt_coulomb {v : E} (hv : v ≠ 0) :
    HasFDerivAt coulomb (dCoulomb v) v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have h1 := (hasFDerivAt_norm' hv).pow 3
  have h2 := (hasDerivAt_inv (pow_ne_zero 3 hn)).comp_hasFDerivAt v h1
  have h3 := h2.smul (hasFDerivAt_id v)
  convert! h3 using 1
  apply ContinuousLinearMap.ext
  intro w
  simp only [dCoulomb, ContinuousLinearMap.smul_apply, ContinuousLinearMap.sub_apply,
    ContinuousLinearMap.id_apply, ContinuousLinearMap.smulRightL_apply_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.add_apply, innerSL_apply_apply,
    Function.comp_apply, id_eq, nsmul_eq_mul, Nat.cast_ofNat]
  rw [sub_eq_add_neg, smul_add, smul_neg]
  simp only [smul_smul, ← neg_smul]
  congr 1
  congr 1
  simp only [show (3 - 1 : ℕ) = 2 from rfl, smul_eq_mul]
  field_simp [hn]

lemma hasFDerivAt_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasFDerivAt (force q a) (dForce q a x) x := by
  rw [show force q a = fun y => ∑ j, q j • coulomb (y - a j) from funext (force_eq_sum_coulomb q a)]
  apply HasFDerivAt.fun_sum
  intro j _
  have hsub : HasFDerivAt (fun y : E => y - a j) (ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).sub_const (a j)
  have hcomp := ((hasFDerivAt_coulomb (sub_ne_zero.mpr (hx j))).comp x hsub).const_smul (q j)
  convert! hcomp using 1

lemma fderiv_force_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (force q a) x = dForce q a x :=
  (hasFDerivAt_force q a hx).fderiv

lemma continuousAt_dCoulomb {v : E} (hv : v ≠ 0) :
    ContinuousAt dCoulomb v := by
  have hn : ‖v‖ ≠ 0 := norm_ne_zero_iff.mpr hv
  have hnorm : Continuous (fun w : E => ‖w‖) := continuous_norm
  have hinv3 : ContinuousAt (fun w : E => (‖w‖ ^ 3)⁻¹) v :=
    ((hnorm.pow 3).continuousAt).inv₀ (pow_ne_zero 3 hn)
  have hdiv2 : ContinuousAt (fun w : E => 3 / ‖w‖ ^ 2) v :=
    continuousAt_const.div ((hnorm.pow 2).continuousAt) (pow_ne_zero 2 hn)
  have hbilin : Continuous (fun w : E =>
      ContinuousLinearMap.smulRightL ℝ E E (innerSL ℝ w) w) :=
    ((ContinuousLinearMap.smulRightL ℝ E E).continuous.comp (innerSL ℝ).continuous).clm_apply
      continuous_id
  exact hinv3.smul (continuousAt_const.sub (hdiv2.smul hbilin.continuousAt))

lemma continuousAt_dForce {n : ℕ} {q : Fin n → ℝ} {a : Fin n → E} {x : E}
    (hx : ∀ j, x ≠ a j) :
    ContinuousAt (fun z : P n × E => dForce z.1.1 z.1.2 z.2) ((q, a), x) := by
  change Tendsto (fun z : P n × E => ∑ j, z.1.1 j • dCoulomb (z.2 - z.1.2 j))
    (𝓝 ((q, a), x)) (𝓝 (∑ j, q j • dCoulomb (x - a j)))
  apply tendsto_finsetSum
  intro j _
  have hq : ContinuousAt (fun z : P n × E => z.1.1 j) ((q, a), x) :=
    ((continuous_apply j).comp (continuous_fst.comp continuous_fst)).continuousAt
  have hsub : ContinuousAt (fun z : P n × E => z.2 - z.1.2 j) ((q, a), x) :=
    continuous_snd.continuousAt.sub
      (((continuous_apply j).comp (continuous_snd.comp continuous_fst)).continuousAt)
  exact (hq.smul (ContinuousAt.comp (g := dCoulomb)
    (continuousAt_dCoulomb (sub_ne_zero.mpr (hx j))) hsub)).tendsto

lemma deriv_force {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-force q a x) := by
  rw [potential_derivative _ _ _ hx, force_eq_sum_coulomb, map_neg, map_sum,
    ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, coulomb, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ force q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_force q a hx]
  change (toDual ℝ E) (-force q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (force q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-force q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_force q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((force_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-force q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (force q a) x
  constructor
  · rintro ⟨A, hA⟩ v w h
    apply A.injective
    change (A : E →L[ℝ] (E →L[ℝ] ℝ)) v = (A : E →L[ℝ] (E →L[ℝ] ℝ)) w
    rw [hA]
    simp only [ContinuousLinearMap.comp_apply, neg_apply, h]
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let B := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨(B.trans (ContinuousLinearEquiv.neg ℝ)).trans (toDual ℝ E).toContinuousLinearEquiv, ?_⟩
    rfl

lemma isUnit_iff_injective (L : E →L[ℝ] E) :
    IsUnit L ↔ Function.Injective L := by
  constructor
  · rintro ⟨u, rfl⟩ v w h
    have h3 : ∀ z : E, ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) z) = z := by
      intro z
      change (((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) * (u : E →L[ℝ] E)) z = z
      rw [u.inv_mul]
      rfl
    calc v = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) v) := (h3 v).symm
      _ = ((u⁻¹ : (E →L[ℝ] E)ˣ) : E →L[ℝ] E) ((u : E →L[ℝ] E) w) := by rw [h]
      _ = w := h3 w
  · intro h
    have hsur := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := L.toLinearMap) rfl).mp h
    let e := ContinuousLinearEquiv.ofBijective L (LinearMap.ker_eq_bot.mpr h)
      (LinearMap.range_eq_top.mpr hsur)
    refine ⟨⟨L, (e.symm : E →L[ℝ] E), ?_, ?_⟩, rfl⟩
    · ext v : 1
      exact e.apply_symm_apply v
    · ext v : 1
      exact e.symm_apply_apply v

noncomputable def jointMap {n : ℕ} : P n × E → P n × E :=
  fun z => (z.1, force z.1.1 z.1.2 z.2)

lemma jointMap_contDiffAt {n : ℕ} {p : Fin n → ℝ} {b : Fin n → E} {x : E}
    (hx : ∀ j, x ≠ b j) :
    ContDiffAt ℝ 1 (jointMap (n := n)) ((p, b), x) := by
  refine contDiffAt_fst.prodMk ?_
  have heq : (fun z : P n × E => force z.1.1 z.1.2 z.2) =
      fun z => ∑ j, z.1.1 j • coulomb (z.2 - z.1.2 j) := by
    funext z
    exact force_eq_sum_coulomb z.1.1 z.1.2 z.2
  rw [heq]
  apply ContDiffAt.sum
  intro j _
  have hq : ContDiffAt ℝ 1 (fun z : P n × E => z.1.1 j) ((p, b), x) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => ℝ) j).contDiff.contDiffAt).comp
      ((p, b), x) (contDiffAt_fst.comp ((p, b), x) contDiffAt_fst)
  have ha : ContDiffAt ℝ 1 (fun z : P n × E => z.1.2 j) ((p, b), x) :=
    ((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n => E) j).contDiff.contDiffAt).comp
      ((p, b), x) (contDiffAt_snd.comp ((p, b), x) contDiffAt_fst)
  have hsub : ContDiffAt ℝ 1 (fun z : P n × E => z.2 - z.1.2 j) ((p, b), x) :=
    contDiffAt_snd.sub ha
  have hc : ContDiffAt ℝ 1 (fun z : P n × E => coulomb (z.2 - z.1.2 j)) ((p, b), x) :=
    ContDiffAt.comp (g := coulomb) (f := fun z : P n × E => z.2 - z.1.2 j) ((p, b), x)
      (coulomb_smooth (sub_ne_zero.mpr (hx j))) hsub
  exact hq.smul hc

lemma jointMap_fderiv_injective {n : ℕ} {p : Fin n → ℝ} {b : Fin n → E} {x : E}
    (hx : ∀ j, x ≠ b j) (hinj : Function.Injective (fderiv ℝ (force p b) x)) :
    Function.Injective (fderiv ℝ (jointMap (n := n)) ((p, b), x)) := by
  have hdiff : DifferentiableAt ℝ (jointMap (n := n)) ((p, b), x) :=
    (jointMap_contDiffAt hx).differentiableAt one_ne_zero
  have hfst_comp : HasFDerivAt (Prod.fst ∘ jointMap (n := n))
      ((ContinuousLinearMap.fst ℝ (P n) E).comp (fderiv ℝ (jointMap (n := n)) ((p, b), x)))
      ((p, b), x) :=
    (ContinuousLinearMap.fst ℝ (P n) E).hasFDerivAt.comp ((p, b), x) hdiff.hasFDerivAt
  have hfst_eq : (ContinuousLinearMap.fst ℝ (P n) E).comp
      (fderiv ℝ (jointMap (n := n)) ((p, b), x)) = ContinuousLinearMap.fst ℝ (P n) E :=
    hfst_comp.unique (ContinuousLinearMap.fst ℝ (P n) E).hasFDerivAt
  let ι : E → P n × E := fun y => ((p, b), y)
  have hι : HasFDerivAt ι ((0 : E →L[ℝ] P n).prod (ContinuousLinearMap.id ℝ E)) x :=
    (hasFDerivAt_const (p, b) x).prodMk (hasFDerivAt_id x)
  have hsnd_comp : HasFDerivAt (fun y : E => force p b y)
      (((ContinuousLinearMap.snd ℝ (P n) E).comp (fderiv ℝ (jointMap (n := n)) ((p, b), x))).comp
        ((0 : E →L[ℝ] P n).prod (ContinuousLinearMap.id ℝ E))) x :=
    ((ContinuousLinearMap.snd ℝ (P n) E).hasFDerivAt.comp ((p, b), x) hdiff.hasFDerivAt).comp x hι
  have hsnd_eq : fderiv ℝ (force p b) x =
      ((ContinuousLinearMap.snd ℝ (P n) E).comp (fderiv ℝ (jointMap (n := n)) ((p, b), x))).comp
        ((0 : E →L[ℝ] P n).prod (ContinuousLinearMap.id ℝ E)) :=
    hsnd_comp.fderiv
  change Function.Injective (fderiv ℝ (jointMap (n := n)) ((p, b), x)).toLinearMap
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨v₁, v₂⟩ hv
  change fderiv ℝ (jointMap (n := n)) ((p, b), x) (v₁, v₂) = 0 at hv
  have hv₁ : v₁ = 0 := by
    have h1 := congrArg (fun L : P n × E →L[ℝ] P n => L (v₁, v₂)) hfst_eq
    change (fderiv ℝ (jointMap (n := n)) ((p, b), x) (v₁, v₂)).1 = v₁ at h1
    rw [hv] at h1
    exact h1.symm
  subst hv₁
  have hv₂ : v₂ = 0 := by
    apply hinj
    rw [map_zero, hsnd_eq]
    change (fderiv ℝ (jointMap (n := n)) ((p, b), x) (0, v₂)).2 = 0
    rw [hv]
    rfl
  subst hv₂
  rfl

lemma local_persistence_point {n : ℕ} {p : Fin n → ℝ} {b : Fin n → E} {x : E} {r : ℝ}
    (hr : 0 < r) (hx : x ∈ nondegenerateEquilibria p b) :
    ∃ g : P n → E,
      ∀ᶠ u in 𝓝 (p, b), g u ∈ nondegenerateEquilibria u.1 u.2 ∧ g u ∈ Metric.ball x r := by
  obtain ⟨hxeq, hxnd⟩ := hx
  obtain ⟨hx_away, hfx⟩ := (mem_eq p b x).mp hxeq
  have hinj : Function.Injective (fderiv ℝ (force p b) x) :=
    (hessian_iff_inj p b hx_away).mp hxnd
  have hsmooth : ContDiffAt ℝ 1 (jointMap (n := n)) ((p, b), x) := jointMap_contDiffAt hx_away
  have hstrict : HasStrictFDerivAt (jointMap (n := n))
      (fderiv ℝ (jointMap (n := n)) ((p, b), x)) ((p, b), x) :=
    hsmooth.hasStrictFDerivAt one_ne_zero
  have hΦinj : Function.Injective (fderiv ℝ (jointMap (n := n)) ((p, b), x)) :=
    jointMap_fderiv_injective hx_away hinj
  have hΦsur : Function.Surjective (fderiv ℝ (jointMap (n := n)) ((p, b), x)) :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (f := (fderiv ℝ (jointMap (n := n)) ((p, b), x)).toLinearMap) rfl).mp hΦinj
  let L_eq : (P n × E) ≃L[ℝ] (P n × E) :=
    ContinuousLinearEquiv.ofBijective (fderiv ℝ (jointMap (n := n)) ((p, b), x))
      (LinearMap.ker_eq_bot.mpr hΦinj) (LinearMap.range_eq_top.mpr hΦsur)
  have hstrict' : HasStrictFDerivAt (jointMap (n := n)) (L_eq : P n × E →L[ℝ] P n × E) ((p, b), x) :=
    hstrict
  let inv : P n × E → P n × E := hstrict'.localInverse (jointMap (n := n)) L_eq ((p, b), x)
  let g : P n → E := fun u => (inv (u, 0)).2
  have hΦval : jointMap (n := n) ((p, b), x) = ((p, b), 0) := by
    simp [jointMap, hfx]
  have hcont0 : ContinuousAt (fun u : P n => (u, (0 : E))) (p, b) :=
    continuousAt_id.prodMk continuousAt_const
  have hright : ∀ᶠ u in 𝓝 (p, b), jointMap (n := n) (inv (u, 0)) = (u, 0) := by
    have h0 := hstrict'.eventually_right_inverse
    rw [hΦval] at h0
    exact hcont0.tendsto.eventually h0
  have htend_inv : Tendsto (fun u : P n => inv (u, 0)) (𝓝 (p, b)) (𝓝 ((p, b), x)) := by
    have h0 := hstrict'.localInverse_tendsto
    rw [hΦval] at h0
    exact h0.comp hcont0.tendsto
  have htend_g : Tendsto g (𝓝 (p, b)) (𝓝 x) :=
    continuous_snd.continuousAt.tendsto.comp htend_inv
  have haway_ev : ∀ᶠ u in 𝓝 (p, b), ∀ j, g u ≠ u.2 j := by
    rw [eventually_all]
    intro j
    have htd : Tendsto (fun u : P n => dist (g u) (u.2 j)) (𝓝 (p, b)) (𝓝 (dist x (b j))) :=
      htend_g.dist (((continuous_apply j).comp continuous_snd).continuousAt.tendsto)
    filter_upwards [htd.eventually (Ioi_mem_nhds (dist_pos.mpr (hx_away j)))] with u hu
    exact dist_pos.mp hu
  have hunit_x : IsUnit (dForce p b x) := by
    rw [isUnit_iff_injective, ← fderiv_force_eq p b hx_away]
    exact hinj
  have hunit_ev : ∀ᶠ u in 𝓝 (p, b), IsUnit (dForce u.1 u.2 (g u)) := by
    have ht : Tendsto (fun u : P n => (u, g u)) (𝓝 (p, b)) (𝓝 ((p, b), x)) :=
      tendsto_id.prodMk_nhds htend_g
    have hcd : ContinuousAt (fun z : P n × E => dForce z.1.1 z.1.2 z.2) ((p, b), x) :=
      continuousAt_dForce hx_away
    exact (hcd.tendsto.comp ht).eventually (Units.isOpen.mem_nhds hunit_x)
  have hball_ev : ∀ᶠ u in 𝓝 (p, b), g u ∈ Metric.ball x r :=
    htend_g.eventually (Metric.ball_mem_nhds x hr)
  refine ⟨g, ?_⟩
  filter_upwards [hright, haway_ev, hunit_ev, hball_ev] with u hru haw hu hba
  have hu1 : (inv (u, 0)).1 = u := congrArg Prod.fst hru
  have hfu : force u.1 u.2 (g u) = 0 := by
    have h2 := congrArg Prod.snd hru
    dsimp [jointMap] at h2
    rwa [hu1] at h2
  refine ⟨⟨(mem_eq u.1 u.2 (g u)).mpr ⟨haw, hfu⟩, ?_⟩, hba⟩
  rw [hessian_iff_inj u.1 u.2 haw, fderiv_force_eq u.1 u.2 haw, ← isUnit_iff_injective]
  exact hu

lemma scale_nondegenerate {n : ℕ} {q : Fin n → ℝ} {a : Fin n → E} {cq ca : ℝ}
    (hcq : 0 < cq) (hca : 0 < ca) {x : E} (hx : x ∈ nondegenerateEquilibria q a) :
    ca • x ∈ nondegenerateEquilibria (fun j => cq * q j) (fun j => ca • a j) := by
  obtain ⟨hxeq, hxnd⟩ := hx
  obtain ⟨hx_away, hfx⟩ := (mem_eq q a x).mp hxeq
  have hsmul_inj : Function.Injective (fun y : E => ca • y) :=
    smul_right_injective E hca.ne'
  have haway' : ∀ j, ca • x ≠ ca • a j := fun j h => hx_away j (hsmul_inj h)
  have hforce_scale : ∀ y : E,
      force (fun j => cq * q j) (fun j => ca • a j) (ca • y) =
        (cq / ca ^ 2) • force q a y := by
    intro y
    simp only [force, Finset.smul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos hca, smul_smul, smul_smul]
    congr 1
    by_cases hny : ‖y - a j‖ = 0
    · simp [hny]
    · field_simp [hca.ne', hny]
  have hfx' : force (fun j => cq * q j) (fun j => ca • a j) (ca • x) = 0 := by
    rw [hforce_scale x, hfx, smul_zero]
  refine ⟨(mem_eq _ _ _).mpr ⟨haway', hfx'⟩, ?_⟩
  rw [hessian_iff_inj _ _ haway']
  have hx_inj : Function.Injective (fderiv ℝ (force q a) x) :=
    (hessian_iff_inj q a hx_away).mp hxnd
  have hφd : HasFDerivAt (fun y : E => ca • y) (ca • ContinuousLinearMap.id ℝ E) x :=
    (hasFDerivAt_id x).const_smul ca
  have hcomp :=
    (((force_smooth (fun j => cq * q j) (fun j => ca • a j) haway').differentiableAt
      one_ne_zero).hasFDerivAt).comp x hφd
  have hrhs : HasFDerivAt (fun y : E => (cq / ca ^ 2) • force q a y)
      ((cq / ca ^ 2) • fderiv ℝ (force q a) x) x :=
    ((force_smooth q a hx_away).differentiableAt one_ne_zero).hasFDerivAt.const_smul (cq / ca ^ 2)
  have heq : (force (fun j => cq * q j) (fun j => ca • a j) ∘ fun y : E => ca • y) =
      fun y : E => (cq / ca ^ 2) • force q a y := funext hforce_scale
  rw [heq] at hcomp
  have huniq := hcomp.unique hrhs
  have hfd_eq : fderiv ℝ (force (fun j => cq * q j) (fun j => ca • a j)) (ca • x) =
      (cq / ca ^ 3) • fderiv ℝ (force q a) x := by
    ext u : 1
    have hu := congrArg (fun L : E →L[ℝ] E => L (ca⁻¹ • u)) huniq
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.smul_apply,
      ContinuousLinearMap.id_apply, smul_smul, mul_inv_cancel₀ hca.ne', one_smul] at hu
    rw [ContinuousLinearMap.smul_apply, hu, map_smul, smul_smul]
    congr 1
    field_simp [hca.ne']
  rw [hfd_eq]
  have hc_ne : cq / ca ^ 3 ≠ 0 := div_ne_zero hcq.ne' (pow_ne_zero 3 hca.ne')
  intro u w huw
  exact hx_inj (smul_right_injective E hc_ne huw)

lemma exists_rat_charges {n : ℕ} (hn : 0 < n) (p : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : Fin n → ℚ, (∀ j, |(q j : ℝ) - p j| < δ) ∧ (∑ j, q j) ≠ 0 := by
  classical
  let j₀ : Fin n := ⟨0, hn⟩
  have hq_raw : ∀ j : Fin n, ∃ r : ℚ, p j - δ < (r : ℝ) ∧ (r : ℝ) < p j + δ :=
    fun j => exists_rat_btwn (by linarith)
  choose q_raw hq_lo hq_hi using hq_raw
  obtain ⟨r₁, hr₁_lo, hr₁_hi⟩ := exists_rat_btwn (by linarith : p j₀ - δ < p j₀)
  obtain ⟨r₂, hr₂_lo, hr₂_hi⟩ := exists_rat_btwn (by linarith : p j₀ < p j₀ + δ)
  let s_rest : ℚ := ∑ j ∈ Finset.univ.erase j₀, q_raw j
  have hr12 : r₁ ≠ r₂ := by
    intro heq
    have : (r₁ : ℝ) = (r₂ : ℝ) := by exact_mod_cast heq
    linarith
  let r₀ : ℚ := if r₁ + s_rest ≠ 0 then r₁ else r₂
  have hr₀_sum : r₀ + s_rest ≠ 0 := by
    dsimp only [r₀]
    split_ifs with h
    · exact h
    · push Not at h
      intro h2
      apply hr12
      linarith
  have hr₀_abs : |(r₀ : ℝ) - p j₀| < δ := by
    dsimp only [r₀]
    split_ifs <;> rw [abs_lt] <;> constructor <;> linarith
  let q : Fin n → ℚ := Function.update q_raw j₀ r₀
  refine ⟨q, ?_, ?_⟩
  · intro j
    by_cases hj : j = j₀
    · subst hj
      simpa [q] using hr₀_abs
    · simp only [q, Function.update_of_ne hj]
      rw [abs_lt]
      exact ⟨by linarith [hq_lo j], by linarith [hq_hi j]⟩
  · have hsum : (∑ j, q j) = r₀ + s_rest := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ j₀)]
      have h0 : q j₀ = r₀ := by simp [q]
      have hrest : ∑ j ∈ Finset.univ.erase j₀, q j = s_rest := by
        apply Finset.sum_congr rfl
        intro j hj
        exact Function.update_of_ne (Finset.mem_erase.mp hj).1 _ _
      rw [h0, hrest]
    rw [hsum]
    exact hr₀_sum

theorem main_proof :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 := by
  classical
  intro n hn p b S hb _hspan _hb0 _hble _hbeq hp _hpl1 hmorse hS
  let pairs : Finset (E × E) := (S ×ˢ S).filter (fun xy => xy.1 ≠ xy.2)
  have hr_S_ex : ∃ r_S : ℝ, 0 < r_S ∧ ∀ x ∈ S, ∀ y ∈ S, x ≠ y → 2 * r_S ≤ dist x y := by
    by_cases h : pairs.Nonempty
    · obtain ⟨xy, hxy, hmin⟩ := Finset.exists_min_image pairs (fun uv => dist uv.1 uv.2) h
      refine ⟨dist xy.1 xy.2 / 2, div_pos (dist_pos.mpr (Finset.mem_filter.mp hxy).2) (by norm_num), ?_⟩
      intro x hx y hy hne
      have hmem : (x, y) ∈ pairs :=
        Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩
      have hle := hmin (x, y) hmem
      linarith
    · refine ⟨1, by norm_num, ?_⟩
      intro x hx y hy hne
      exfalso
      exact h ⟨(x, y), Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨hx, hy⟩, hne⟩⟩
  obtain ⟨r_S, hr_S_pos, hr_S_sep⟩ := hr_S_ex
  have hpers : ∀ x : E, x ∈ S →
      ∃ g : P n → E,
        ∀ᶠ u in 𝓝 (p, b), g u ∈ nondegenerateEquilibria u.1 u.2 ∧ g u ∈ Metric.ball x r_S := by
    intro x hx
    exact local_persistence_point hr_S_pos ⟨hS x hx, hmorse x (hS x hx)⟩
  choose g hg using hpers
  have hS_ev : ∀ᶠ u in 𝓝 (p, b),
      ∀ (x : E) (hx : x ∈ S),
        g x hx u ∈ nondegenerateEquilibria u.1 u.2 ∧ g x hx u ∈ Metric.ball x r_S := by
    have hfin : ∀ᶠ u in 𝓝 (p, b),
        ∀ x ∈ S, ∀ hx : x ∈ S,
          g x hx u ∈ nondegenerateEquilibria u.1 u.2 ∧ g x hx u ∈ Metric.ball x r_S := by
      rw [eventually_all_finset]
      intro x hx
      filter_upwards [hg x hx] with u hu _
      exact hu
    filter_upwards [hfin] with u hu x hx
    exact hu x hx hx
  have hq_ev : ∀ᶠ u in 𝓝 (p, b), ∀ j : Fin n, u.1 j ≠ 0 := by
    rw [eventually_all]
    intro j
    have hc : ContinuousAt (fun u : P n => u.1 j) (p, b) :=
      ((continuous_apply j).comp continuous_fst).continuousAt
    exact hc.eventually_ne (hp j)
  have ha_ev : ∀ᶠ u in 𝓝 (p, b), Function.Injective u.2 := by
    have hpair : ∀ᶠ u in 𝓝 (p, b), ∀ i : Fin n, ∀ j : Fin n, i ≠ j → u.2 i ≠ u.2 j := by
      rw [eventually_all]
      intro i
      rw [eventually_all]
      intro j
      by_cases hij : i = j
      · exact Eventually.of_forall (fun _ h => (h hij).elim)
      · have htd : Tendsto (fun u : P n => dist (u.2 i) (u.2 j)) (𝓝 (p, b)) (𝓝 (dist (b i) (b j))) :=
          (((continuous_apply i).comp continuous_snd).continuousAt.tendsto).dist
            (((continuous_apply j).comp continuous_snd).continuousAt.tendsto)
        have hne : b i ≠ b j := fun h => hij (hb h)
        filter_upwards [htd.eventually (Ioi_mem_nhds (dist_pos.mpr hne))] with u hu _
        exact dist_pos.mp hu
    filter_upwards [hpair] with u hu i j hij
    by_contra hne
    exact hu i j hne hij
  have hall_ev : ∀ᶠ u in 𝓝 (p, b),
      (∀ j, u.1 j ≠ 0) ∧ Function.Injective u.2 ∧
        ∀ (x : E) (hx : x ∈ S),
          g x hx u ∈ nondegenerateEquilibria u.1 u.2 ∧ g x hx u ∈ Metric.ball x r_S := by
    filter_upwards [hq_ev, ha_ev, hS_ev] with u h1 h2 h3
    exact ⟨h1, h2, h3⟩
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.eventually_nhds_iff.mp hall_ev
  obtain ⟨q_Q, hq_Q_close, hq_Q_sum⟩ := exists_rat_charges hn p hδ_pos
  have ha_Q_ex : ∀ (j : Fin n) (k : Fin 3),
      ∃ r : ℚ, b j k - δ / 2 < (r : ℝ) ∧ (r : ℝ) < b j k + δ / 2 :=
    fun j k => exists_rat_btwn (by linarith)
  choose a_Q ha_Q_lo ha_Q_hi using ha_Q_ex
  let q_QR : Fin n → ℝ := fun j => (q_Q j : ℝ)
  let a_QR : Fin n → E := fun j => WithLp.toLp 2 (fun k => (a_Q j k : ℝ))
  have hdist_u : dist (q_QR, a_QR) (p, b) < δ := by
    rw [Prod.dist_eq, max_lt_iff]
    constructor
    · rw [dist_pi_lt_iff hδ_pos]
      intro j
      simpa [q_QR, Real.dist_eq] using hq_Q_close j
    · rw [dist_pi_lt_iff hδ_pos]
      intro j
      rw [dist_eq_norm, EuclideanSpace.norm_eq]
      have hsum : ∑ k : Fin 3, ‖(a_QR j - b j) k‖ ^ 2 < δ ^ 2 := by
        have hterm : ∀ k : Fin 3, ‖(a_QR j - b j) k‖ ^ 2 < (δ / 2) ^ 2 := by
          intro k
          have hk : |(a_Q j k : ℝ) - b j k| < δ / 2 := by
            rw [abs_lt]
            exact ⟨by linarith [ha_Q_lo j k], by linarith [ha_Q_hi j k]⟩
          have hsub : ‖(a_QR j - b j) k‖ = |(a_Q j k : ℝ) - b j k| := by
            simp [a_QR, Real.norm_eq_abs]
          rw [hsub]
          exact sq_lt_sq' (by linarith [abs_nonneg ((a_Q j k : ℝ) - b j k)]) hk
        calc ∑ k : Fin 3, ‖(a_QR j - b j) k‖ ^ 2
            < ∑ _k : Fin 3, (δ / 2) ^ 2 :=
              Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty (fun k _ => hterm k)
          _ = 3 * (δ / 2) ^ 2 := by simp
          _ < δ ^ 2 := by nlinarith
      calc Real.sqrt (∑ k : Fin 3, ‖(a_QR j - b j) k‖ ^ 2)
          < Real.sqrt (δ ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg (fun k _ => sq_nonneg _)) hsum
        _ = δ := Real.sqrt_sq hδ_pos.le
  obtain ⟨hq_QR_ne, ha_QR_inj, hS_QR⟩ := hball hdist_u
  let D_q : ℕ := ∏ j : Fin n, (q_Q j).den
  have hDq_pos : 0 < D_q := Finset.prod_pos (fun j _ => (q_Q j).den_pos)
  have hDq_posR : (0 : ℝ) < (D_q : ℝ) := by exact_mod_cast hDq_pos
  let p₀ : Fin n → ℤ := fun j => (q_Q j).num * ((D_q / (q_Q j).den : ℕ) : ℤ)
  have hp₀_eq : ∀ j : Fin n, (p₀ j : ℝ) = (D_q : ℝ) * q_QR j := by
    intro j
    have hdvd : (q_Q j).den ∣ D_q := Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hmul : (D_q / (q_Q j).den) * (q_Q j).den = D_q := Nat.div_mul_cancel hdvd
    have hmulR : ((D_q / (q_Q j).den : ℕ) : ℝ) * ((q_Q j).den : ℝ) = (D_q : ℝ) := by
      exact_mod_cast hmul
    have hden_ne : ((q_Q j).den : ℝ) ≠ 0 := by exact_mod_cast (q_Q j).den_ne_zero
    simp only [p₀, q_QR, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    field_simp [hden_ne]
    rw [mul_assoc, hmulR, mul_comm]
  let D_a : ℕ := ∏ j : Fin n, ∏ k : Fin 3, (a_Q j k).den
  have hDa_pos : 0 < D_a :=
    Finset.prod_pos (fun j _ => Finset.prod_pos (fun k _ => (a_Q j k).den_pos))
  have hDa_posR : (0 : ℝ) < (D_a : ℝ) := by exact_mod_cast hDa_pos
  let b₀ : Fin n → Fin 3 → ℤ := fun j k => (a_Q j k).num * ((D_a / (a_Q j k).den : ℕ) : ℤ)
  have hb₀_eq : ∀ (j : Fin n) (k : Fin 3), (b₀ j k : ℝ) = (D_a : ℝ) * (a_Q j k : ℝ) := by
    intro j k
    have hdvd1 : (a_Q j k).den ∣ ∏ k' : Fin 3, (a_Q j k').den :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ k)
    have hdvd2 : (∏ k' : Fin 3, (a_Q j k').den) ∣ D_a :=
      Finset.dvd_prod_of_mem _ (Finset.mem_univ j)
    have hdvd : (a_Q j k).den ∣ D_a := dvd_trans hdvd1 hdvd2
    have hmul : (D_a / (a_Q j k).den) * (a_Q j k).den = D_a := Nat.div_mul_cancel hdvd
    have hmulR : ((D_a / (a_Q j k).den : ℕ) : ℝ) * ((a_Q j k).den : ℝ) = (D_a : ℝ) := by
      exact_mod_cast hmul
    have hden_ne : ((a_Q j k).den : ℝ) ≠ 0 := by exact_mod_cast (a_Q j k).den_ne_zero
    simp only [b₀, Int.cast_mul, Int.cast_natCast, Rat.cast_def]
    field_simp [hden_ne]
    rw [mul_assoc, hmulR, mul_comm]
  have hpR_eq : (fun j => (p₀ j : ℝ)) = (fun j => (D_q : ℝ) * q_QR j) := funext hp₀_eq
  have hbR_eq : (fun j => WithLp.toLp 2 (fun k => (b₀ j k : ℝ))) =
      (fun j => (D_a : ℝ) • a_QR j) := by
    funext j
    ext k
    simp [a_QR, hb₀_eq j k]
  let f : E → E := fun x =>
    if hx : x ∈ S then (D_a : ℝ) • g x hx (q_QR, a_QR) else 0
  let S₀ : Finset E := S.image f
  have hf_inj : Set.InjOn f (S : Set E) := by
    intro x hx y hy hxy
    have hxf : f x = (D_a : ℝ) • g x hx (q_QR, a_QR) := dif_pos hx
    have hyf : f y = (D_a : ℝ) • g y hy (q_QR, a_QR) := dif_pos hy
    rw [hxf, hyf] at hxy
    have hgeq : g x hx (q_QR, a_QR) = g y hy (q_QR, a_QR) :=
      smul_right_injective E hDa_posR.ne' hxy
    by_contra hne
    have hsep := hr_S_sep x hx y hy hne
    have hbx : dist (g x hx (q_QR, a_QR)) x < r_S := Metric.mem_ball.mp (hS_QR x hx).2
    have hby : dist (g y hy (q_QR, a_QR)) y < r_S := Metric.mem_ball.mp (hS_QR y hy).2
    have htri : dist x y ≤ dist x (g x hx (q_QR, a_QR)) + dist (g y hy (q_QR, a_QR)) y := by
      rw [← hgeq]
      exact dist_triangle _ _ _
    rw [dist_comm x (g x hx (q_QR, a_QR))] at htri
    linarith
  refine ⟨p₀, b₀, S₀, ?_, ?_, ?_, ?_, ?_⟩
  · intro j h0
    have hR : (p₀ j : ℝ) = 0 := by exact_mod_cast h0
    rw [hp₀_eq j] at hR
    exact hq_QR_ne j ((mul_eq_zero.mp hR).resolve_left hDq_posR.ne')
  · intro hsum0
    have hR : ((∑ j, p₀ j : ℤ) : ℝ) = 0 := by exact_mod_cast hsum0
    rw [Int.cast_sum] at hR
    have hsumR : (∑ j, (p₀ j : ℝ)) = (D_q : ℝ) * ((∑ j, q_Q j : ℚ) : ℝ) := by
      simp only [hp₀_eq, q_QR, ← Finset.mul_sum, Rat.cast_sum]
    rw [hsumR] at hR
    have hq0 : ((∑ j, q_Q j : ℚ) : ℝ) = 0 := (mul_eq_zero.mp hR).resolve_left hDq_posR.ne'
    exact hq_Q_sum (by exact_mod_cast hq0)
  · intro i j hij
    apply ha_QR_inj
    have hR : WithLp.toLp 2 (fun k => (b₀ i k : ℝ)) = WithLp.toLp 2 (fun k => (b₀ j k : ℝ)) := by
      rw [hij]
    have hR' : (D_a : ℝ) • a_QR i = (D_a : ℝ) • a_QR j := by
      have hi : WithLp.toLp 2 (fun k => (b₀ i k : ℝ)) = (D_a : ℝ) • a_QR i := congrFun hbR_eq i
      have hj : WithLp.toLp 2 (fun k => (b₀ j k : ℝ)) = (D_a : ℝ) • a_QR j := congrFun hbR_eq j
      rw [← hi, ← hj]
      exact hR
    exact smul_right_injective E hDa_posR.ne' hR'
  · dsimp only
    rw [hpR_eq, hbR_eq]
    intro y hy
    obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hy
    rw [show f x = (D_a : ℝ) • g x hx (q_QR, a_QR) from dif_pos hx]
    exact scale_nondegenerate hDq_posR hDa_posR (hS_QR x hx).1
  · exact Finset.card_image_of_injOn hf_inj

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1

theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1.H1 :=
  OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H1.main_proof
