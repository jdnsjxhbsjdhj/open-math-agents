import OMAStatements.S_mo_366334
import Mathlib

namespace OMA.P_mo_366334

open CategoryTheory Opposite

private def conjAe : ℂ ≃ₐ[ℝ] ℂ where
  toFun := star
  invFun := star
  left_inv := star_star
  right_inv := star_star
  map_mul' z w := by
    rw [star_mul, mul_comm]
  map_add' := star_add
  commutes' r := by
    change star (r : ℂ) = (r : ℂ)
    exact Complex.conj_ofReal r

private lemma conjAe_sq : conjAe * conjAe = 1 := by
  ext z
  change star (star z) = z
  exact star_star z

private lemma conjAe_ne_one : conjAe ≠ 1 := by
  intro h
  have hI : conjAe Complex.I = Complex.I := congrArg (fun f : ℂ ≃ₐ[ℝ] ℂ => f Complex.I) h
  have hI' : -Complex.I = Complex.I := by
    simpa [conjAe, Complex.conj_I] using hI
  have h2 : (2 : ℂ) * Complex.I = 0 := by linear_combination -hI'
  rcases mul_eq_zero.mp h2 with h20 | hI0
  · norm_num at h20
  · exact Complex.I_ne_zero hI0

private lemma aut_eq_one_or_conj (σ : ℂ ≃ₐ[ℝ] ℂ) : σ = 1 ∨ σ = conjAe := by
  have hsq : σ Complex.I * σ Complex.I = -1 := by
    calc σ Complex.I * σ Complex.I = σ (Complex.I * Complex.I) := (map_mul σ _ _).symm
      _ = σ (-1) := by rw [Complex.I_mul_I]
      _ = -1 := by rw [map_neg, map_one]
  have hfac : (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I) = 0 := by
    calc (σ Complex.I - Complex.I) * (σ Complex.I + Complex.I)
        = σ Complex.I * σ Complex.I - Complex.I * Complex.I := by ring
      _ = -1 - (-1) := by rw [hsq, Complex.I_mul_I]
      _ = 0 := by ring
  have hdecomp : ∀ z : ℂ, z = (z.re : ℂ) + (z.im : ℂ) * Complex.I := fun z =>
    (Complex.re_add_im z).symm
  rcases mul_eq_zero.mp hfac with hpos | hneg
  · left
    have hI : σ Complex.I = Complex.I := sub_eq_zero.mp hpos
    ext z
    conv_lhs => rw [hdecomp z]
    rw [map_add, map_mul, show σ (z.re : ℂ) = (z.re : ℂ) from σ.commutes z.re,
      show σ (z.im : ℂ) = (z.im : ℂ) from σ.commutes z.im, hI]
    exact (hdecomp z).symm
  · right
    have hI : σ Complex.I = -Complex.I := eq_neg_of_add_eq_zero_left hneg
    ext z
    conv_lhs => rw [hdecomp z]
    rw [map_add, map_mul, show σ (z.re : ℂ) = (z.re : ℂ) from σ.commutes z.re,
      show σ (z.im : ℂ) = (z.im : ℂ) from σ.commutes z.im, hI]
    change (z.re : ℂ) + (z.im : ℂ) * (-Complex.I) = starRingEnd ℂ z
    apply Complex.ext <;> simp

private lemma conjAe_mem_zpowers (σ : ℂ ≃ₐ[ℝ] ℂ) : σ ∈ Subgroup.zpowers conjAe := by
  rcases aut_eq_one_or_conj σ with rfl | rfl
  · exact one_mem _
  · exact Subgroup.mem_zpowers conjAe

private lemma zmod2_cases : ∀ t : ZMod 2, t = 0 ∨ t = 1 := by decide

private noncomputable def galCREquiv : (ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2) :=
  let f : Multiplicative (ZMod 2) →* (ℂ ≃ₐ[ℝ] ℂ) :=
    { toFun := fun x => if x.toAdd = 0 then 1 else conjAe
      map_one' := by simp
      map_mul' := fun x y => by
        rcases zmod2_cases x.toAdd with hx0 | hx1 <;> rcases zmod2_cases y.toAdd with hy0 | hy1
        · simp [toAdd_mul, hx0, hy0]
        · simp [toAdd_mul, hx0, hy1]
        · simp [toAdd_mul, hx1, hy0]
        · have h11 : ((1 : ZMod 2) + 1) = 0 := by decide
          simp [toAdd_mul, hx1, hy1, h11, conjAe_sq] }
  have hbij : Function.Bijective f := by
    constructor
    · intro x y hxy
      rcases zmod2_cases x.toAdd with hx0 | hx1 <;> rcases zmod2_cases y.toAdd with hy0 | hy1
      · exact Multiplicative.toAdd.injective (hx0.trans hy0.symm)
      · exfalso
        have h1 : f x = 1 := by change (if x.toAdd = 0 then 1 else conjAe) = 1; rw [hx0]; simp
        have h2 : f y = conjAe := by change (if y.toAdd = 0 then 1 else conjAe) = conjAe; rw [hy1]; simp
        exact conjAe_ne_one (h2.symm.trans (hxy.symm.trans h1))
      · exfalso
        have h1 : f x = conjAe := by change (if x.toAdd = 0 then 1 else conjAe) = conjAe; rw [hx1]; simp
        have h2 : f y = 1 := by change (if y.toAdd = 0 then 1 else conjAe) = 1; rw [hy0]; simp
        exact conjAe_ne_one (h1.symm.trans (hxy.trans h2))
      · exact Multiplicative.toAdd.injective (hx1.trans hy1.symm)
    · intro σ
      rcases aut_eq_one_or_conj σ with rfl | rfl
      · exact ⟨1, by simp [f]⟩
      · exact ⟨Multiplicative.ofAdd (1 : ZMod 2), by simp [f]⟩
  (MulEquiv.ofBijective f hbij).symm

private lemma gal_CR_equiv : Nonempty ((ℂ ≃ₐ[ℝ] ℂ) ≃* Multiplicative (ZMod 2)) :=
  ⟨galCREquiv⟩

private lemma part_presentation (G : Type u) [Group G] :
    ∃ (R : Subgroup (FreeGroup G)) (_ : R.Normal), R = (FreeGroup.lift (id : G → G)).ker ∧
      Nonempty (FreeGroup G ⧸ R ≃* G) := by
  let π : FreeGroup G →* G := FreeGroup.lift (id : G → G)
  have hsurj : Function.Surjective π := fun g => ⟨FreeGroup.of g, by simp [π]⟩
  exact ⟨π.ker, inferInstance, rfl, ⟨QuotientGroup.quotientKerEquivOfSurjective π hsurj⟩⟩

private lemma part_nerve (G : Type u) [Group G] :
    Subsingleton ((nerve (SingleObj G)).obj (op (SimplexCategory.mk 0))) ∧
    Nonempty ((nerve (SingleObj G)).obj (op (SimplexCategory.mk 0))) ∧
    Nonempty ((nerve (SingleObj G)).obj (op (SimplexCategory.mk 1)) ≃ G) ∧
    Nonempty ((nerve (SingleObj G)).obj (op (SimplexCategory.mk 2)) ≃ G × G) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · constructor
    intro a b
    exact ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun _ hi => (Nat.not_lt_zero _ hi).elim)
  · exact ⟨ComposableArrows.mk₀ (SingleObj.star G)⟩
  · refine ⟨{
      toFun := fun x => x.map (homOfLE (show (0 : Fin 2) ≤ 1 by decide))
      invFun := fun g => ComposableArrows.mk₁ (show (SingleObj.star G : SingleObj G) ⟶ SingleObj.star G from g)
      left_inv := fun x => ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun i hi => by
        have hi0 : i = 0 := Nat.lt_one_iff.mp hi
        subst hi0
        simp [ComposableArrows.mk₁, ComposableArrows.map'])
      right_inv := fun g => by simp [ComposableArrows.mk₁] }⟩
  · refine ⟨{
      toFun := fun x =>
        (x.map (homOfLE (show (0 : Fin 3) ≤ 1 by decide)),
         x.map (homOfLE (show (1 : Fin 3) ≤ 2 by decide)))
      invFun := fun p =>
        ComposableArrows.mk₂
          (show (SingleObj.star G : SingleObj G) ⟶ SingleObj.star G from p.1)
          (show (SingleObj.star G : SingleObj G) ⟶ SingleObj.star G from p.2)
      left_inv := fun x => ComposableArrows.ext (fun _ => Subsingleton.elim _ _) (fun i hi => by
        have hi01 : i = 0 ∨ i = 1 := by omega
        rcases hi01 with rfl | rfl
        · simp [ComposableArrows.mk₂, ComposableArrows.map']
        · simp [ComposableArrows.mk₂, ComposableArrows.map', ComposableArrows.Precomp.map])
      right_inv := fun p => by
        ext
        · simp [ComposableArrows.mk₂]
        · rfl }⟩

private lemma part_cohom (n : ℕ) :
    ¬ Limits.IsZero (groupCohomology (Rep.trivial (ZMod 2) (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)) n) := by
  let A : Rep (ZMod 2) (ℂ ≃ₐ[ℝ] ℂ) := Rep.trivial (ZMod 2) (ℂ ≃ₐ[ℝ] ℂ) (ZMod 2)
  haveI : Fintype (ℂ ≃ₐ[ℝ] ℂ) := Fintype.ofEquiv (Multiplicative (ZMod 2)) galCREquiv.symm.toEquiv
  letI : CommGroup (ℂ ≃ₐ[ℝ] ℂ) :=
    { (inferInstance : Group (ℂ ≃ₐ[ℝ] ℂ)) with
      mul_comm := fun a b => galCREquiv.injective (by rw [map_mul, map_mul, mul_comm]) }
  have hcard : Fintype.card (ℂ ≃ₐ[ℝ] ℂ) = 2 := by
    rw [Fintype.card_congr galCREquiv.toEquiv]
    change Fintype.card (ZMod 2) = 2
    exact ZMod.card 2
  have hsub_zero : (Rep.applyAsHom A conjAe - 𝟙 A).hom.toLinearMap = 0 :=
    LinearMap.ext fun x => by
      rw [LinearMap.zero_apply]
      change A.ρ conjAe x - x = 0
      exact sub_self x
  have hnorm_zero : A.norm.hom.toLinearMap = 0 :=
    LinearMap.ext fun x => by
      rw [LinearMap.zero_apply]
      change (∑ g : ℂ ≃ₐ[ℝ] ℂ, A.ρ g) x = 0
      rw [LinearMap.sum_apply]
      have htriv : ∀ g : ℂ ≃ₐ[ℝ] ℂ, A.ρ g x = x := fun _ => rfl
      simp_rw [htriv, Finset.sum_const, Finset.card_univ, hcard]
      rw [nsmul_eq_mul]
      change (2 : ZMod 2) * x = 0
      have h2 : (2 : ZMod 2) = 0 := by decide
      rw [h2, zero_mul]
  have h1ne : (1 : ZMod 2) ≠ 0 := by decide
  intro hz
  have hid0 : 𝟙 (groupCohomology A n) = 0 := (Limits.IsZero.iff_id_eq_zero _).mp hz
  cases n with
  | zero =>
    let e0 := Rep.FiniteCyclicGroup.groupCohomologyIso₀ A conjAe conjAe_mem_zpowers
    let x0 : LinearMap.ker (Rep.applyAsHom A conjAe - 𝟙 A).hom.toLinearMap :=
      ⟨(1 : ZMod 2), by simp [hsub_zero]⟩
    have hx : e0.inv x0 = 0 := by
      have hcomp := congrArg (fun f => f (e0.inv x0)) hid0
      simpa using hcomp
    have hx0 : x0 = 0 := by
      have hinv := congrArg e0.hom hx
      simpa using hinv
    exact h1ne (congrArg Subtype.val hx0)
  | succ m =>
    rcases Nat.even_or_odd (m + 1) with he | ho
    · have : NeZero (m + 1) := ⟨Nat.succ_ne_zero m⟩
      let πe := Rep.FiniteCyclicGroup.groupCohomologyπEven A conjAe conjAe_mem_zpowers (m + 1) he
      let x0 : LinearMap.ker (Rep.applyAsHom A conjAe - 𝟙 A).hom.toLinearMap :=
        ⟨(1 : ZMod 2), by simp [hsub_zero]⟩
      have hzero : πe x0 = 0 := by
        have hcomp := congrArg (fun f => f (πe x0)) hid0
        simpa using hcomp
      have hmem : (1 : ZMod 2) ∈ LinearMap.range A.norm.hom.toLinearMap :=
        (Rep.FiniteCyclicGroup.groupCohomologyπEven_eq_zero_iff A conjAe conjAe_mem_zpowers (m + 1) he x0).mp hzero
      obtain ⟨y, hy⟩ := hmem
      rw [hnorm_zero] at hy
      exact h1ne hy.symm
    · let πo := Rep.FiniteCyclicGroup.groupCohomologyπOdd A conjAe conjAe_mem_zpowers (m + 1) ho
      let x0 : LinearMap.ker A.norm.hom.toLinearMap :=
        ⟨(1 : ZMod 2), by simp [hnorm_zero]⟩
      have hzero : πo x0 = 0 := by
        have hcomp := congrArg (fun f => f (πo x0)) hid0
        simpa using hcomp
      have hmem : (1 : ZMod 2) ∈ LinearMap.range (Rep.applyAsHom A conjAe - 𝟙 A).hom.toLinearMap :=
        (Rep.FiniteCyclicGroup.groupCohomologyπOdd_eq_zero_iff A conjAe conjAe_mem_zpowers (m + 1) ho x0).mp hzero
      obtain ⟨y, hy⟩ := hmem
      rw [hsub_zero] at hy
      exact h1ne hy.symm

end OMA.P_mo_366334

theorem OMA.solution : type_of% @OMA.S_mo_366334.main :=
  ⟨fun G _ => ⟨OMA.P_mo_366334.part_presentation G, OMA.P_mo_366334.part_nerve G⟩,
   OMA.P_mo_366334.gal_CR_equiv,
   OMA.P_mo_366334.part_cohom⟩
