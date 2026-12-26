import OMAStatements.S_mo_90007

namespace OMA.S_mo_90007

open MvPolynomial

-- 去掉标记与 0、1 或彼此碰撞的超平面。每对取两个次序不改变主开集。
private noncomputable def boundary (k : Type) [CommRing k] (m : ℕ) :
    MvPolynomial (Fin m) k :=
  (∏ i : Fin m, X i * (X i - 1)) *
    ∏ i : Fin m, ∏ j ∈ Finset.univ.filter (fun j => i ≠ j), (X i - X j)

private theorem boundary_ne_zero (k : Type) [CommRing k] [IsDomain k] (m : ℕ) :
    boundary k m ≠ 0 := by
  unfold boundary
  apply mul_ne_zero
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => mul_ne_zero (X_ne_zero i) ?_
    apply sub_ne_zero.mpr
    intro h
    have he := congrArg (eval (fun _ : Fin m => (0 : k))) h
    simp at he
  · refine Finset.prod_ne_zero_iff.mpr fun i _ => Finset.prod_ne_zero_iff.mpr fun j hj => ?_
    exact sub_ne_zero.mpr (X_injective.ne (Finset.mem_filter.mp hj).2)

private theorem boundary_unit_iff {k B : Type} [CommRing k] [CommRing B] [Algebra k B]
    {m : ℕ} (f : MvPolynomial (Fin m) k →ₐ[k] B) :
    IsUnit (f (boundary k m)) ↔ IsConfiguration (fun i => f (X i)) := by
  simp [boundary, IsConfiguration, IsUnit.mul_iff, IsUnit.prod_iff]

-- 由多项式环及局部化的泛性质，逐个测试代数证明所需的双射。
private theorem represents_away (k : Type) [CommRing k] (m : ℕ) (A : Type)
    [CommRing A] [Algebra k A] [Algebra (MvPolynomial (Fin m) k) A]
    [IsScalarTower k (MvPolynomial (Fin m) k) A] [IsLocalization.Away (boundary k m) A] :
    RepresentsM0 k A (fun i => algebraMap (MvPolynomial (Fin m) k) A (X i)) := by
  intro B _ _
  refine ⟨?_, ?_, ?_⟩
  · intro f _
    apply (boundary_unit_iff (f.comp (Algebra.algHom k (MvPolynomial (Fin m) k) A))).mp
    exact (IsLocalization.Away.algebraMap_isUnit (S := A) (boundary k m)).map f
  · intro f _ g _ h
    apply IsLocalization.algHom_ext (Submonoid.powers (boundary k m))
    exact MvPolynomial.algHom_ext fun i => congrFun h i
  · intro y hy
    change IsConfiguration y at hy
    have hu : IsUnit ((aeval y) (boundary k m)) := by
      rw [boundary_unit_iff]
      simpa only [aeval_X] using hy
    refine ⟨IsLocalization.Away.liftAlgHom (boundary k m) hu, Set.mem_univ _, ?_⟩
    funext i
    simp

-- 两套通用坐标给出互逆的代数同态。
private theorem unique_model {k A B : Type} [CommRing k] [CommRing A] [CommRing B]
    [Algebra k A] [Algebra k B] {m : ℕ} {x : Fin m → A} {y : Fin m → B}
    (hx : RepresentsM0 k A x) (hy : RepresentsM0 k B y) : Nonempty (A ≃ₐ[k] B) := by
  have cx : IsConfiguration x := (hx A).1 (Set.mem_univ (AlgHom.id k A))
  have cy : IsConfiguration y := (hy B).1 (Set.mem_univ (AlgHom.id k B))
  obtain ⟨f, _, hf⟩ := (hx B).2.2 (show y ∈ {z | IsConfiguration z} from cy)
  obtain ⟨g, _, hg⟩ := (hy A).2.2 (show x ∈ {z | IsConfiguration z} from cx)
  have hf' (i) : f (x i) = y i := congrFun hf i
  have hg' (i) : g (y i) = x i := congrFun hg i
  refine ⟨AlgEquiv.ofAlgHom f g ?_ ?_⟩
  · apply (hy B).2.1 (Set.mem_univ _) (Set.mem_univ _)
    funext i
    exact (congrArg f (hg' i)).trans (hf' i)
  · apply (hx A).2.1 (Set.mem_univ _) (Set.mem_univ _)
    funext i
    exact (congrArg g (hf' i)).trans (hg' i)

end OMA.S_mo_90007

open OMA.S_mo_90007

theorem OMA.solution : type_of% @OMA.S_mo_90007.main := by
  intro k _ _ _ m
  have : IsDomain k := {}
  let L := Localization.Away (boundary k m)
  have hL := represents_away k m L
  refine ⟨⟨L, inferInstance, inferInstance, _, hL⟩, ?_⟩
  intro A _ _ x hx
  obtain ⟨e⟩ := unique_model hL hx
  -- 非零元局部化仍是唯一分解整环，故所有可逆模均自由。
  have : IsDomain L := Localization.Away.isDomain (boundary_ne_zero k m)
  have : IsDomain A := e.toMulEquiv.isDomain_iff.mp inferInstance
  have : UniqueFactorizationMonoid A := e.toMulEquiv.uniqueFactorizationMonoid inferInstance
  infer_instance
