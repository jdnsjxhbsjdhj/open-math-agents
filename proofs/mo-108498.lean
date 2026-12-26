import OMAStatements.S_mo_108498
import Mathlib

-- Credit: @bigdegenenergy

open scoped Manifold ContDiff

namespace Mo108498

noncomputable section

private abbrev E := EuclideanSpace ℝ (Fin 1)
private abbrev EN := E × E
private abbrev EM := EN × EN
private abbrev N := Circle × Circle
private abbrev M := N × N
private abbrev I := modelWithCornersSelf ℝ E
private abbrev J := I.prod I
private abbrev K := J.prod J
private abbrev G := Multiplicative (ZMod 2)

private def angle (z : Circle) : ℝ := (Real.pi / 2) * (z : ℂ).re
private def twist (z : Circle) : Circle := Circle.exp (angle z)

-- The first base coordinate is measured in a frame depending on a fiber coordinate.
private def project (x : M) : N := (x.1.1 * twist x.2.1, x.1.2)
private def param (y : N) (v : N) : M := ((y.1 * (twist v.1)⁻¹, y.2), v)
private def sectionMap (y : N) : M := param y (1, 1)

private theorem project_param (y v : N) : project (param y v) = y := by
  simp [project, param, mul_assoc]

private theorem param_project (x : M) : param (project x) x.2 = x := by
  rcases x with ⟨⟨a,b⟩,v⟩
  simp [project, param, mul_assoc]

private theorem twist_an : ContMDiff I I ω twist := by
  letI : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have hcoe : ContMDiff I (modelWithCornersSelf ℝ ℂ) ω (fun z : Circle => (z : ℂ)) :=
    contMDiff_coe_sphere (E := ℂ) (n := 1)
  have hre : ContMDiff (modelWithCornersSelf ℝ ℂ) (modelWithCornersSelf ℝ ℝ) ω
      (fun z : ℂ => z.re) := Complex.reCLM.contDiff.contMDiff
  have hmul : ContMDiff (modelWithCornersSelf ℝ ℝ) (modelWithCornersSelf ℝ ℝ) ω
      (fun r : ℝ => (Real.pi / 2) * r) := (contDiff_const.mul contDiff_id).contMDiff
  exact contMDiff_circleExp.comp (hmul.comp (hre.comp hcoe))

private theorem project_an : ContMDiff K J ω project := by
  change ContMDiff K J ω (fun x : M => (x.1.1 * twist x.2.1, x.1.2))
  have hf : ContMDiff K J ω (@Prod.fst N N) := contMDiff_fst
  have hg : ContMDiff K J ω (@Prod.snd N N) := contMDiff_snd
  have h₁ : ContMDiff J I ω (@Prod.fst Circle Circle) := contMDiff_fst
  have h₂ : ContMDiff J I ω (@Prod.snd Circle Circle) := contMDiff_snd
  exact ((h₁.comp hf).mul (twist_an.comp (h₁.comp hg))).prodMk (h₂.comp hf)

private theorem param_an (y : N) : ContMDiff J K ω (param y) := by
  change ContMDiff J K ω (fun v : N => ((y.1 * (twist v.1)⁻¹, y.2), v))
  have h₁ : ContMDiff J I ω (@Prod.fst Circle Circle) := contMDiff_fst
  exact ((contMDiff_const.mul (twist_an.comp h₁).inv).prodMk contMDiff_const).prodMk contMDiff_id

private theorem section_an : ContMDiff J K ω sectionMap := by
  change ContMDiff J K ω (fun y : N => ((y.1 * (twist 1)⁻¹, y.2), (1, 1)))
  have h₁ : ContMDiff J I ω (@Prod.fst Circle Circle) := contMDiff_fst
  have h₂ : ContMDiff J I ω (@Prod.snd Circle Circle) := contMDiff_snd
  exact ((h₁.mul contMDiff_const).prodMk h₂).prodMk contMDiff_const

private theorem fiber_connected (y : N) : IsConnected (project ⁻¹' {y}) := by
  have he : project ⁻¹' {y} = Set.range (param y) := by
    ext x
    constructor
    · intro h
      change project x = y at h
      exact ⟨x.2, h ▸ param_project x⟩
    · rintro ⟨v, rfl⟩
      exact project_param y v
  rw [he]
  exact isConnected_range (param_an y).continuous

private def flip : Circle := Circle.exp Real.pi
private def oddElem : G := Multiplicative.ofAdd 1

private theorem flip_coe : (flip : ℂ) = -1 := by
  exact Complex.exp_pi_mul_I

private theorem flip_ne_one : flip ≠ 1 := by
  intro h
  have hh := congrArg (fun z : Circle => (z : ℂ)) h
  rw [flip_coe] at hh
  change (-1 : ℂ) = 1 at hh
  norm_num at hh

private theorem flip_sq : flip * flip = 1 := by
  apply Subtype.ext
  change (flip : ℂ) * (flip : ℂ) = 1
  rw [flip_coe]
  norm_num

private theorem odd_ne_one : oddElem ≠ 1 := by decide
private theorem odd_sq : oddElem * oddElem = 1 := by decide
private theorem group_cases (a : G) : a = 1 ∨ a = oddElem := by
  have hh : ∀ x : ZMod 2, x = 0 ∨ x = 1 := by decide
  exact hh a.toAdd

private def rot : G →* Circle where
  toFun a := if a = 1 then 1 else flip
  map_one' := if_pos rfl
  map_mul' a b := by
    rcases group_cases a with rfl | rfl <;> rcases group_cases b with rfl | rfl <;>
      simp [odd_ne_one, odd_sq, flip_sq]

private theorem rot_odd : rot oddElem = flip := by
  change (if oddElem = 1 then (1 : Circle) else flip) = flip
  exact if_neg odd_ne_one

private def actFun (a : G) (x : M) : M := (x.1, (rot a * x.2.1, x.2.2))

private abbrev action : MulAction G M where
  smul := actFun
  one_smul x := by
    change actFun 1 x = x
    simp [actFun]
  mul_smul a b x := by
    change actFun (a * b) x = actFun a (actFun b x)
    simp [actFun, mul_assoc]

private theorem free (a : G) (ha : a ≠ 1) (x : M) : actFun a x ≠ x := by
  rcases group_cases a with rfl | rfl
  · exact (ha rfl).elim
  intro h
  have hh := congrArg (fun z : M => z.2.1) h
  change rot oddElem * x.2.1 = x.2.1 at hh
  rw [rot_odd] at hh
  exact flip_ne_one (mul_right_cancel (hh.trans (one_mul _).symm))

private theorem action_an (a : G) : ContMDiff K K ω (actFun a) := by
  change ContMDiff K K ω (fun x : M => (x.1, (rot a * x.2.1, x.2.2)))
  have hf : ContMDiff K J ω (@Prod.fst N N) := contMDiff_fst
  have hg : ContMDiff K J ω (@Prod.snd N N) := contMDiff_snd
  have h₁ : ContMDiff J I ω (@Prod.fst Circle Circle) := contMDiff_fst
  have h₂ : ContMDiff J I ω (@Prod.snd Circle Circle) := contMDiff_snd
  exact hf.prodMk ((contMDiff_const.mul (h₁.comp hg)).prodMk (h₂.comp hg))

private theorem action_homotopy (a : G) : ∃ g : C(M, M),
    (∀ x : M, g x = actFun a x) ∧ Nonempty (ContinuousMap.Homotopy (ContinuousMap.id M) g) := by
  refine ⟨⟨actFun a, (action_an a).continuous⟩, fun _ => rfl, ⟨?_⟩⟩
  refine { toFun := fun p => (p.2.1, (Circle.exp ((p.1 : ℝ) * Complex.arg (rot a : ℂ)) * p.2.2.1, p.2.2.2))
           continuous_toFun := ?_
           map_zero_left := ?_
           map_one_left := ?_ }
  · exact continuous_snd.fst.prodMk
      (((Circle.exp.continuous.comp ((continuous_subtype_val.comp continuous_fst).mul
        continuous_const)).mul continuous_snd.snd.fst).prodMk continuous_snd.snd.snd)
  · intro x
    simp
  · intro x
    simp [actFun, Circle.exp_arg]

private def imag : Circle := ⟨Complex.I, mem_sphere_zero_iff_norm.mpr Complex.norm_I⟩

private theorem split_fiber : ∃ a : G, ∃ p q : M, project p = project q ∧
    project (actFun a p) ≠ project (actFun a q) := by
  refine ⟨oddElem, param (1, 1) (1, 1), param (1, 1) (imag, 1), ?_, ?_⟩
  · rw [project_param, project_param]
  have h1 : angle 1 = Real.pi / 2 := by simp [angle]
  have hi : angle imag = 0 := by
    change (Real.pi / 2) * Complex.I.re = 0
    simp
  have hfi : angle (flip * imag) = 0 := by
    change (Real.pi / 2) * ((flip : ℂ) * Complex.I).re = 0
    simp [flip_coe]
  have hf : angle flip = -(Real.pi / 2) := by simp [angle, flip_coe]
  intro h
  have hh := congrArg Prod.fst h
  change 1 * (twist 1)⁻¹ * twist (rot oddElem * 1) =
    1 * (twist imag)⁻¹ * twist (rot oddElem * imag) at hh
  simp only [rot_odd, mul_one, one_mul, twist, h1, hi, hfi, hf, Circle.exp_zero, inv_one] at hh
  have hh' : Circle.exp (-(Real.pi / 2) + -(Real.pi / 2)) = 1 := by
    rw [Circle.exp_add]
    have hInv : Circle.exp (-(Real.pi / 2)) = (Circle.exp (Real.pi / 2))⁻¹ := by
      apply eq_inv_of_mul_eq_one_left
      rw [← Circle.exp_add, neg_add_cancel, Circle.exp_zero]
    rw [hInv] at hh ⊢
    exact hh
  have ht : -(Real.pi / 2) + -(Real.pi / 2) = -Real.pi := by ring
  rw [ht] at hh'
  have hprod : Circle.exp (-Real.pi) * flip = 1 := by
    rw [flip, ← Circle.exp_add, neg_add_cancel, Circle.exp_zero]
  rw [hh', one_mul] at hprod
  exact flip_ne_one hprod

end

end Mo108498

open Mo108498 in
set_option maxHeartbeats 1000000 in
theorem OMA.solution : type_of% @OMA.S_mo_108498.main := by
  letI cN : ChartedSpace EN N := prodChartedSpace E Circle E Circle
  letI cM : ChartedSpace EM M := prodChartedSpace EN N EN N
  have hN : modelWithCornersSelf ℝ EN = J := modelWithCornersSelf_prod
  have hM : modelWithCornersSelf ℝ EM = K := by
    simp only [EM, EN, modelWithCornersSelf_prod, K, J, I]
  have mN : IsManifold (modelWithCornersSelf ℝ EN) ω N := by
    rw [hN]
    exact (inferInstance : IsManifold J ω N)
  have mM : IsManifold (modelWithCornersSelf ℝ EM) ω M := by
    rw [hM]
    exact (inferInstance : IsManifold K ω M)
  refine ⟨M, N, EM, EN, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, cM, cN,
    mM, mN, project, sectionMap, action, ?_⟩
  refine ⟨?_, ?_, ?_, ?_, fiber_connected, ?_, fun y => project_param y (1, 1),
    free, ?_, action_homotopy, split_fiber, ?_⟩
  · simp [EM, EN, E, Module.finrank_prod]
  · simp [EN, E, Module.finrank_prod]
  · rw [hM, hN]
    exact project_an
  · intro y
    exact ⟨sectionMap y, project_param y (1, 1)⟩
  · rw [hN, hM]
    exact section_an
  · rw [hM]
    exact action_an
  · intro ⟨_, he⟩
    obtain ⟨a, p, q, hpq, hne⟩ := split_fiber
    apply hne
    exact (he a p).trans ((congrArg (fun y : N => a • y) hpq).trans (he a q).symm)
