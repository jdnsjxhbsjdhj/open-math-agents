import OMAStatements.S_mo_186098

-- Credit: @pankajarm

open OMA.S_mo_186098
open CategoryTheory HomotopicalAlgebra
open scoped TensorProduct

namespace OMA.P_mo_186098

variable (k : Type) [Field k]

private def zeroGrade (R : Type) [Ring R] [Algebra k R] (n : ℕ) : Submodule k R :=
  if n = 0 then ⊤ else ⊥

private def concentrated (R : Type) [Ring R] [Algebra k R] : DGA k where
  carrier := R
  grade := zeroGrade k R
  internal := by
    rw [DirectSum.isInternal_submodule_iff_iSupIndep_and_iSup_eq_top]
    constructor
    · rw [iSupIndep_def]
      intro i
      by_cases hi : i = 0
      · subst i
        have h : (⨆ (j : ℕ) (_ : j ≠ 0), zeroGrade k R j) = ⊥ := by
          simp only [iSup_eq_bot]
          intro j hj
          simp [zeroGrade, hj]
        rw [h]
        exact disjoint_bot_right
      · simp [zeroGrade, hi]
    · apply top_unique
      simpa [zeroGrade] using le_iSup (zeroGrade k R) 0
  one_mem := by simp [zeroGrade]
  mul_mem {p q} {x y} hx hy := by
    by_cases hp : p = 0
    · subst p
      by_cases hq : q = 0
      · subst q
        simp [zeroGrade]
      · have hy0 : y = 0 := by simpa [zeroGrade, hq] using hy
        simp [hy0]
    · have hx0 : x = 0 := by simpa [zeroGrade, hp] using hx
      simp [hx0]
  d := 0
  d_mem _ := by simp
  d_sq _ := by simp
  leibniz _ _ := by simp

private theorem mem_grade_zero {R : Type} [Ring R] [Algebra k R] (x : R) :
    x ∈ (concentrated k R).grade 0 := by
  change x ∈ (⊤ : Submodule k R)
  exact Submodule.mem_top

private def concentratedMap {R S : Type} [Ring R] [Ring S] [Algebra k R] [Algebra k S]
    (f : R →ₐ[k] S) : concentrated k R ⟶ concentrated k S where
  hom := f
  grade_mem := by
    intro n x hx
    change x ∈ zeroGrade k R n at hx
    change f x ∈ zeroGrade k S n
    by_cases hn : n = 0
    · simp [zeroGrade, hn]
    · rw [zeroGrade, if_neg hn] at hx
      have hx0 : (x : R) = (0 : R) := (Submodule.mem_bot k).mp hx
      rw [hx0, map_zero]
      exact Submodule.zero_mem _
  comm_d x := by
    change f 0 = 0
    exact map_zero f

private theorem noSurjectiveCofibrations : ¬ CaseOne k := by
  rintro ⟨M, h⟩
  let _ := M
  obtain ⟨hw, hc⟩ := h
  let f : concentrated k k ⟶ concentrated k (k × k) :=
    concentratedMap k ((AlgHom.id k k).prod (AlgHom.id k k))
  let F := MorphismProperty.factorizationData (cofibrations (DGA k))
    (trivialFibrations (DGA k)) f
  have hi := (hc F.i).mp F.hi
  have hp := (hw F.p).mp F.hp.2
  let y : k × k := (0, 1)
  obtain ⟨z, hz, _, hyz⟩ := (hp 0).1 y (mem_grade_zero k y) rfl
  obtain ⟨x, _, hx⟩ := hi 0 z hz
  have heq : y = F.p.hom z := sub_eq_zero.mp hyz
  have hcomp : F.p.hom (F.i.hom x) = f.hom x :=
    congrArg (fun g : concentrated k k ⟶ concentrated k (k × k) => g.hom x) F.fac
  have hdiag : y = f.hom x := by
    rw [heq, ← hx, hcomp]
  have h₀ : (0 : k) = x := congrArg Prod.fst hdiag
  have h₁ : (1 : k) = x := congrArg Prod.snd hdiag
  exact zero_ne_one (h₀.trans h₁.symm)

private theorem noMultiplicationFibrations : ¬ CaseTwo k := by
  rintro ⟨M, h⟩
  let _ := M
  let X := concentrated k (k × k)
  let f : X ⟶ X := 𝟙 X
  have : Fibration f := inferInstanceAs (Fibration (𝟙 X))
  have hiso := (h.2 f).mp (mem_fibrations f) 0 0
  obtain ⟨_, e, he⟩ := hiso
  let V := (nextProducts f 0 0).comap (X.grade 0).subtype
  have hV : V = ⊥ := by
    change (⊥ : Submodule k X.carrier).comap (X.grade 0).subtype = ⊥
    rw [Submodule.comap_bot, Submodule.ker_subtype]
  let b : image f 0 :=
    ⟨(1, 0), Submodule.mem_map.2 ⟨(1, 0), mem_grade_zero k (1, 0), rfl⟩⟩
  let x : X.grade 0 := ⟨(0, 1), mem_grade_zero k (0, 1)⟩
  have hprod : productElement b x = 0 := by
    apply Subtype.ext
    change ((1 : k) * 0, (0 : k) * 1) = ((0 : k), (0 : k))
    simp
  have hz : b ⊗ₜ[k] V.mkQ x = 0 := by
    apply e.injective
    rw [he, hprod, map_zero, map_zero]
  let l : image f 0 →ₗ[k] k := (LinearMap.fst k k k).comp (image f 0).subtype
  let r : X.grade 0 →ₗ[k] k := (LinearMap.snd k k k).comp (X.grade 0).subtype
  let rQ := V.liftQ r (by rw [hV]; exact bot_le)
  let eval := (TensorProduct.lid k k).toLinearMap.comp (TensorProduct.map l rQ)
  have hl : l b = 1 := rfl
  have hr : rQ (V.mkQ x) = 1 := rfl
  have hne : (1 : k) = 0 := by
    simpa only [eval, LinearMap.comp_apply, TensorProduct.map_tmul, LinearEquiv.coe_coe,
      TensorProduct.lid_tmul, hl, hr, one_smul, map_zero] using congrArg eval hz
  exact one_ne_zero hne

end OMA.P_mo_186098

theorem OMA.solution : type_of% @OMA.S_mo_186098.main := by
  intro k _
  exact ⟨OMA.P_mo_186098.noSurjectiveCofibrations k, OMA.P_mo_186098.noMultiplicationFibrations k⟩
