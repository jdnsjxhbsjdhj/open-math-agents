import OMAReductions.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of H1 for R2.H2.R1.H2.R1.H2.R1.H3.R1:
Exact affine and charge normalization translating c to 0, scaling lengths by R⁻¹,
and rescaling charges so that ∑ |q' i| / ‖a' i‖² = 1 preserves injectivity,
nonzero charges, nondegenerate equilibria, and pointwise ill-conditioning.
-/

namespace OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1

open Arxiv.«2607.27197» Filter InnerProductSpace
open scoped Topology Gradient RealInnerProductSpace BigOperators

abbrev E := EuclideanSpace ℝ (Fin 3)
abbrev Dual := E →L[ℝ] ℝ

noncomputable def coulomb (v : E) : E := (‖v‖ ^ 3)⁻¹ • v

noncomputable def field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (y : E) : E :=
  ∑ i, q i • ((‖y - a i‖ ^ 3)⁻¹ • (y - a i))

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

lemma potential_hasFDerivAt {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    HasFDerivAt (potential q a) (∑ j, dCharge (q j) (a j) x) x :=
  HasFDerivAt.fun_sum (u := Finset.univ)
    (fun j _ => charge_derivative (q j) (a j) x (hx j))

lemma potential_derivative {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E)
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = ∑ j, dCharge (q j) (a j) x :=
  (potential_hasFDerivAt q a x hx).fderiv

lemma coulomb_smooth {v : E} (h : v ≠ 0) : ContDiffAt ℝ 1 coulomb v := by
  have hn : ContDiffAt ℝ 1 (fun z : E => ‖z‖) v := contDiffAt_id.norm ℝ h
  exact ((hn.pow 3).inv (pow_ne_zero 3 (norm_ne_zero_iff.mpr h))).smul contDiffAt_id

lemma field_smooth {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) : ContDiffAt ℝ 1 (field q a) x := by
  have heq : field q a = fun y => ∑ j, q j • coulomb (y - a j) := rfl
  rw [heq]
  apply ContDiffAt.sum
  intro j _
  have hs : ContDiffAt ℝ 1 (fun y : E => y - a j) x := contDiffAt_id.sub contDiffAt_const
  have hk := (coulomb_smooth (sub_ne_zero.mpr (hx j))).comp x hs
  exact (contDiffAt_const (c := q j)).smul hk

lemma deriv_field {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    fderiv ℝ (potential q a) x = (innerSL ℝ) (-field q a x) := by
  rw [potential_derivative _ _ _ hx, field, map_neg, map_sum, ← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro j _
  simp [dCharge, map_smul, smul_smul, dist_eq_norm, div_eq_mul_inv]

lemma mem_eq {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (x : E) :
    x ∈ equilibria q a ↔ (∀ j, x ≠ a j) ∧ field q a x = 0 := by
  change (x ∉ Set.range a ∧ _) ↔ _
  have haway : x ∉ Set.range a ↔ ∀ j, x ≠ a j := by simp [eq_comm]
  rw [haway]
  apply and_congr_right
  intro hx
  rw [grad_zero, deriv_field q a hx]
  change (toDual ℝ E) (-field q a x) = 0 ↔ _
  simp

lemma hessian_iff_inj {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) {x : E}
    (hx : ∀ j, x ≠ a j) :
    HasNondegenerateHessianAt (potential q a) x ↔ Function.Injective (fderiv ℝ (field q a) x) := by
  have hh : fderiv ℝ (potential q a) =ᶠ[𝓝 x] fun y => innerSL ℝ (-field q a y) := by
    filter_upwards [eventually_all.mpr (fun j => isOpen_compl_singleton.mem_nhds (hx j))] with y hy
    exact deriv_field q a hy
  have hd := (innerSL ℝ (E := E)).hasFDerivAt.comp x
    ((field_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt.neg
  rw [hessian_iff, hh.fderiv_eq]
  change (fderiv ℝ (innerSL ℝ (E := E) ∘ (-field q a)) x).IsInvertible ↔ _
  rw [hd.fderiv]
  let L := fderiv ℝ (field q a) x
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

lemma field_rescale {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (c : E) {α R : ℝ}
    (hR : 0 < R) (y : E) :
    field (fun j => α * q j) (fun j => R⁻¹ • (a j - c)) y =
      (α * R ^ 2) • field q a (R • y + c) := by
  simp only [field, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  have hsub : y - R⁻¹ • (a i - c) = R⁻¹ • (R • y + c - a i) := by
    rw [smul_sub, smul_sub, smul_add, smul_smul, inv_mul_cancel₀ hR.ne', one_smul]
    abel
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hR)]
  rw [mul_pow, mul_inv, inv_pow, inv_inv, smul_smul, smul_smul, smul_smul, smul_smul]
  congr 1
  field_simp [hR.ne']

lemma fderiv_field_rescale {n : ℕ} (q : Fin n → ℝ) (a : Fin n → E) (c : E) {α R : ℝ}
    (hR : 0 < R) {x' : E} (hx : ∀ j, R • x' + c ≠ a j) :
    fderiv ℝ (field (fun j => α * q j) (fun j => R⁻¹ • (a j - c))) x' =
      (α * R ^ 3) • fderiv ℝ (field q a) (R • x' + c) := by
  have heq : field (fun j => α * q j) (fun j => R⁻¹ • (a j - c)) =
      fun y => (α * R ^ 2) • field q a (R • y + c) :=
    funext (field_rescale q a c hR)
  rw [heq]
  have hf : HasFDerivAt (field q a) (fderiv ℝ (field q a) (R • x' + c)) (R • x' + c) :=
    ((field_smooth q a hx).differentiableAt one_ne_zero).hasFDerivAt
  have haff : HasFDerivAt (fun y : E => R • y + c) (R • ContinuousLinearMap.id ℝ E) x' := by
    simpa using ((hasFDerivAt_id x').const_smul R).add_const c
  have hcomp : HasFDerivAt (fun y : E => (α * R ^ 2) • field q a (R • y + c))
      ((α * R ^ 2) • ((fderiv ℝ (field q a) (R • x' + c)).comp (R • ContinuousLinearMap.id ℝ E)))
      x' :=
    (hf.comp x' haff).const_smul (α * R ^ 2)
  rw [hcomp.fderiv]
  ext v
  simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.id_apply, map_smul, smul_smul]
  rw [show α * R ^ 2 * R = α * R ^ 3 by ring]

end OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.P_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1_H1 Arxiv.«2607.27197» in
theorem OMA.solution :
    OMA.R_Arxiv_2607_27197_maxwell_conjecture_variants_polynomial_bound_R2_H2_R1_H2_R1_H2_R1_H3_R1.H1 := by
  classical
  intro n hn2 q a T L ha hq hTnd hTbad c r R hcT hr hrR hclear
  have hR : 0 < R := lt_of_lt_of_le hr hrR
  have hRinv : 0 < R⁻¹ := inv_pos.mpr hR
  let A₀ : ℝ := ∑ i : Fin n, |q i| / dist c (a i) ^ 2
  have hA₀ : 0 < A₀ := by
    let i₀ : Fin n := ⟨0, by omega⟩
    have hterm : 0 < |q i₀| / dist c (a i₀) ^ 2 := by
      have hd : 0 < dist c (a i₀) := hR.trans (hclear i₀)
      exact div_pos (abs_pos.mpr (hq i₀)) (pow_pos hd 2)
    have hnonneg : ∀ i ∈ (Finset.univ : Finset (Fin n)), 0 ≤ |q i| / dist c (a i) ^ 2 :=
      fun i _ => div_nonneg (abs_nonneg _) (sq_nonneg _)
    exact lt_of_lt_of_le hterm (Finset.single_le_sum hnonneg (Finset.mem_univ i₀))
  let α : ℝ := (A₀ * R ^ 2)⁻¹
  have hα : 0 < α := inv_pos.mpr (mul_pos hA₀ (pow_pos hR 2))
  let q' : Fin n → ℝ := fun j => α * q j
  let a' : Fin n → E := fun j => R⁻¹ • (a j - c)
  let φ : E → E := fun x => R⁻¹ • (x - c)
  let S : Finset E := T.filter (fun x => dist x c < r)
  let T' : Finset E := S.image φ
  have hφ_inj : Function.Injective φ := by
    intro x y hxy
    have h1 : x - c = y - c := smul_right_injective E hRinv.ne' hxy
    exact sub_left_injective h1
  have hψφ : ∀ x : E, R • φ x + c = x := by
    intro x
    simp only [φ, smul_smul, mul_inv_cancel₀ hR.ne', one_smul, sub_add_cancel]
  have hdist_scale : ∀ x y : E, dist (φ x) (φ y) = R⁻¹ * dist x y := by
    intro x y
    simp only [φ, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_eq_abs, abs_of_pos hRinv]
  have ha'_norm : ∀ j : Fin n, ‖a' j‖ = R⁻¹ * dist c (a j) := by
    intro j
    simp only [a', norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, dist_comm c (a j), dist_eq_norm]
  refine ⟨q', a', T', ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    exact ha (hφ_inj hij)
  · intro j
    exact mul_ne_zero hα.ne' (hq j)
  · intro j
    rw [ha'_norm j]
    have hlt : R⁻¹ * R < R⁻¹ * dist c (a j) := mul_lt_mul_of_pos_left (hclear j) hRinv
    simpa [inv_mul_cancel₀ hR.ne'] using hlt
  · have hsum : (∑ i : Fin n, |q' i| / ‖a' i‖ ^ 2) = (α * R ^ 2) * A₀ := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ha'_norm i]
      simp only [q', abs_mul, abs_of_pos hα, mul_pow, inv_pow]
      field_simp [hR.ne']
    rw [hsum]
    dsimp only [α]
    have hne : A₀ * R ^ 2 ≠ 0 := (mul_pos hA₀ (pow_pos hR 2)).ne'
    field_simp [hne, hA₀.ne', hR.ne']
  · refine Finset.mem_image.mpr ⟨c, ?_, ?_⟩
    · exact Finset.mem_filter.mpr ⟨hcT, by simp [hr]⟩
    · simp [φ]
  · intro x' hx'
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hx'
    have hxr : dist x c < r := (Finset.mem_filter.mp hxS).2
    have hnx : ‖φ x‖ = R⁻¹ * dist x c := by
      simp only [φ, norm_smul, Real.norm_eq_abs, abs_of_pos hRinv, dist_eq_norm]
    rw [hnx, div_eq_inv_mul]
    exact mul_lt_mul_of_pos_left hxr hRinv
  · intro x' hx'
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hx'
    have hxT : x ∈ T := (Finset.mem_filter.mp hxS).1
    have hxnd := hTnd x hxT
    have hxeq := (mem_eq q a x).mp hxnd.1
    have hx'away : ∀ j, φ x ≠ a' j := fun j h => hxeq.1 j (hφ_inj h)
    have hx'eq : φ x ∈ equilibria q' a' := by
      refine (mem_eq q' a' (φ x)).mpr ⟨hx'away, ?_⟩
      rw [field_rescale q a c hR (φ x), hψφ x, hxeq.2, smul_zero]
    have hx'hess : HasNondegenerateHessianAt (potential q' a') (φ x) := by
      rw [hessian_iff_inj q' a' hx'away]
      have hxaway' : ∀ j, R • φ x + c ≠ a j := by simpa [hψφ x] using hxeq.1
      rw [fderiv_field_rescale q a c hR hxaway', hψφ x]
      have hinj : Function.Injective (fderiv ℝ (field q a) x) :=
        (hessian_iff_inj q a hxeq.1).mp hxnd.2
      have hcne : α * R ^ 3 ≠ 0 := (mul_pos hα (pow_pos hR 3)).ne'
      intro v w hvw
      simp only [ContinuousLinearMap.coe_smul', Pi.smul_apply] at hvw
      exact hinj (smul_right_injective E hcne hvw)
    exact ⟨hx'eq, hx'hess⟩
  · intro x' hx' hgood'
    obtain ⟨x, hxS, rfl⟩ := Finset.mem_image.mp hx'
    have hxT : x ∈ T := (Finset.mem_filter.mp hxS).1
    have hxeq := (mem_eq q a x).mp (hTnd x hxT).1
    have hxaway' : ∀ j, R • φ x + c ≠ a j := by simpa [hψφ x] using hxeq.1
    apply hTbad x hxT
    intro v j
    have h1 := hgood' v j
    have hfd : fderiv ℝ (field q' a') (φ x) = (α * R ^ 3) • fderiv ℝ (field q a) x := by
      simpa [hψφ x] using fderiv_field_rescale q a c hR hxaway'
    change (∑ i, |q' i| / dist (φ x) (a' i) ^ 2) * ‖v‖ ≤
        (2 : ℝ) ^ L * dist (φ x) (a' j) * ‖fderiv ℝ (field q' a') (φ x) v‖ at h1
    rw [hfd, ContinuousLinearMap.coe_smul', Pi.smul_apply, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mul_pos hα (pow_pos hR 3))] at h1
    have hsum_eq : (∑ i : Fin n, |q' i| / dist (φ x) (a' i) ^ 2) =
        (α * R ^ 2) * (∑ i : Fin n, |q i| / dist x (a i) ^ 2) := by
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      change |α * q i| / dist (φ x) (φ (a i)) ^ 2 = (α * R ^ 2) * (|q i| / dist x (a i) ^ 2)
      rw [hdist_scale x (a i), abs_mul, abs_of_pos hα, mul_pow, inv_pow]
      field_simp [hR.ne']
    have hdj : dist (φ x) (a' j) = R⁻¹ * dist x (a j) := hdist_scale x (a j)
    rw [hsum_eq, hdj] at h1
    have hfactor : 0 < α * R ^ 2 := mul_pos hα (pow_pos hR 2)
    have h1' : (α * R ^ 2) * ((∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖) ≤
        (α * R ^ 2) * ((2 : ℝ) ^ L * dist x (a j) * ‖fderiv ℝ (field q a) x v‖) := by
      calc
        (α * R ^ 2) * ((∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖)
          = (α * R ^ 2) * (∑ i, |q i| / dist x (a i) ^ 2) * ‖v‖ := by ring
        _ ≤ (2 : ℝ) ^ L * (R⁻¹ * dist x (a j)) *
              (α * R ^ 3 * ‖fderiv ℝ (field q a) x v‖) := h1
        _ = (α * R ^ 2) * ((2 : ℝ) ^ L * dist x (a j) *
              ‖fderiv ℝ (field q a) x v‖) := by
            field_simp [hR.ne']
    exact le_of_mul_le_mul_left h1' hfactor
  · have hcoe : (S : Set E) = (T : Set E) ∩ Metric.ball c r := by
      ext y
      simp [S, Metric.mem_ball]
    rw [← hcoe, Set.encard_coe_eq_coe_finsetCard]
    congr 1
    exact (Finset.card_image_of_injective S hφ_inj).symm
