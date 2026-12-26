import OMAStatements.S_mo_143849

open OMA.S_mo_143849
open scoped ContinuousMap

namespace OMA.S_mo_143849

noncomputable section

section Coordinates

variable {E : Type} [NormedAddCommGroup E]

private abbrev Exterior (E : Type) [NormedAddCommGroup E] :=
  {p : ↥(Metric.sphere (0 : WithLp 2 (E × ℂ)) 1) // p.val.snd ≠ 0}

private def vector (q : E × Circle) : WithLp 2 (E × ℂ) :=
  WithLp.toLp 2 (q.1, (q.2 : ℂ))

private lemma vector_ne (q : E × Circle) : vector q ≠ 0 := by
  intro h
  exact q.2.coe_ne_zero (congrArg WithLp.snd h)

variable [NormedSpace ℝ E]

/-- 沿正射线缩放，令复坐标的模为 1。 -/
private def toCylinder (p : Exterior E) : E × Circle :=
  (‖p.val.val.snd‖⁻¹ • p.val.val.fst,
   ⟨NormedSpace.normalize p.val.val.snd,
     mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize p.property)⟩)

/-- 反向缩放，令整个向量的范数为 1。 -/
private def fromCylinder (q : E × Circle) : Exterior E :=
  ⟨⟨NormedSpace.normalize (vector q),
    mem_sphere_zero_iff_norm.mpr (NormedSpace.norm_normalize (vector_ne q))⟩,
    smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.mpr (vector_ne q))) q.2.coe_ne_zero⟩

private def cylinder (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] :
    Exterior E ≃ₜ E × Circle where
  toFun := toCylinder
  invFun := fromCylinder
  left_inv p := by
    apply Subtype.ext
    apply Subtype.ext
    change NormedSpace.normalize (‖p.val.val.snd‖⁻¹ • p.val.val) = p.val.val
    rw [NormedSpace.normalize_smul_of_pos (inv_pos.mpr (norm_pos_iff.mpr p.property))]
    exact NormedSpace.normalize_eq_self_of_norm_eq_one
      (mem_sphere_zero_iff_norm.mp p.val.property)
  right_inv q := by
    let r := ‖vector q‖⁻¹
    have hr : 0 < r := inv_pos.mpr (norm_pos_iff.mpr (vector_ne q))
    apply Prod.ext
    · change ‖r • (q.2 : ℂ)‖⁻¹ • r • q.1 = q.1
      rw [norm_smul, Real.norm_of_nonneg hr.le, Circle.norm_coe, mul_one,
        inv_smul_smul₀ hr.ne']
    · apply Circle.ext
      change NormedSpace.normalize (r • (q.2 : ℂ)) = (q.2 : ℂ)
      rw [NormedSpace.normalize_smul_of_pos hr]
      exact NormedSpace.normalize_eq_self_of_norm_eq_one (Circle.norm_coe q.2)
  continuous_toFun := by
    have hf : Continuous (fun p : Exterior E => p.val.val.fst) := by fun_prop
    have hz : Continuous (fun p : Exterior E => p.val.val.snd) := by fun_prop
    have hi := hz.norm.inv₀ (fun p => norm_ne_zero_iff.mpr p.property)
    exact (hi.smul hf).prodMk ((hi.smul hz).subtype_mk _)
  continuous_invFun := by
    have hc : Continuous (fun z : Circle => (z : ℂ)) := continuous_subtype_val
    have hv : Continuous (vector (E := E)) :=
      (WithLp.prod_continuous_toLp 2 E ℂ).comp (continuous_fst.prodMk (hc.comp continuous_snd))
    have hi := hv.norm.inv₀ (fun q => norm_ne_zero_iff.mpr (vector_ne q))
    exact ((hi.smul hv).subtype_mk _).subtype_mk _

end Coordinates

private def onComplements {X : Type} [TopologicalSpace X] {K L : Set X}
    (h : X ≃ₜ X) (hk : h '' K = L) : ↥(Kᶜ) ≃ₜ ↥(Lᶜ) :=
  h.sets (by rw [← hk, Set.preimage_compl, Set.preimage_image_eq K h.injective])

/-- 基本群胚的等价在每个对象的自同态群上给出群同构。 -/
private def onLoops {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]
    (e : X ≃ₕ Y) (x : X) : FundamentalGroup X x ≃* FundamentalGroup Y (e x) := by
  let F : CategoryTheory.Equivalence (FundamentalGroupoid X) (FundamentalGroupoid Y) :=
    FundamentalGroupoidFunctor.equivOfHomotopyEquiv e
  exact F.fullyFaithfulFunctor.mulEquivEnd (FundamentalGroupoid.mk x)

/-- 圆周的指数覆盖的周期群是 2πℤ。 -/
private def circleGroup (z : Circle) : FundamentalGroup Circle z ≃* Multiplicative ℤ := by
  have hp : 2 * Real.pi ≠ 0 := by positivity
  let periods : ℤ ≃+ AddSubgroup.zmultiples (2 * Real.pi) :=
    AddMonoidHom.ofInjective (f := zmultiplesHom ℝ (2 * Real.pi)) (smul_left_injective ℤ hp)
  let lift : ↥(Circle.exp ⁻¹' {z}) := ⟨Complex.arg (z : ℂ), Circle.exp_arg z⟩
  exact ((Circle.isAddQuotientCoveringMap_exp.fundamentalGroupEquiv lift).trans
    MulOpposite.opMulEquiv.symm).trans periods.symm.toMultiplicative

private lemma groupOfCylinder {X E : Type} [TopologicalSpace X] [TopologicalSpace E]
    [ContractibleSpace E] (h : X ≃ₜ E × Circle) (x : X) :
    Nonempty (FundamentalGroup X x ≃* Multiplicative ℤ) := by
  obtain ⟨c⟩ := ContractibleSpace.hequiv_unit E
  let e : X ≃ₕ Circle := (h.toHomotopyEquiv.trans
    (c.prodCongr (.refl Circle))).trans (Homeomorph.uniqueProd Unit Circle).toHomotopyEquiv
  exact ⟨(onLoops e x).trans (circleGroup (e x))⟩

end

end OMA.S_mo_143849

theorem OMA.solution : type_of% @OMA.S_mo_143849.main := by
  intro n K
  constructor
  · intro L h hk
    let e := onComplements h hk
    exact ⟨e, fun x => ⟨rfl, ⟨onLoops e.toHomotopyEquiv x⟩⟩⟩
  · rintro ⟨h, hk⟩
    let e := (onComplements h hk).trans (cylinder (EuclideanSpace ℝ (Fin (n + 1))))
    exact ⟨⟨e⟩, groupOfCylinder e⟩
