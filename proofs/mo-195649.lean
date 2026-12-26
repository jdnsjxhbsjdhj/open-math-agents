import OMAStatements.S_mo_195649

open OMA.S_mo_195649 CategoryTheory

universe u v

private noncomputable def groupAlgebraEquiv (R : Type v) (G : Type u)
    [CommRing R] [Group G] :
    ModuleCat.{u} (MonoidAlgebra R G) ≌ (SingleObj G ⥤ ModuleCat.{u} R) :=
  Rep.equivalenceModuleMonoidAlgebra.symm.trans
    ((Rep.repIsoAction R G).trans (Action.functorCategoryEquivalence _ G))

private theorem torsorEvaluation (G E M : Type u) [Group G] [AddCommGroup M]
    [DistribMulAction G M] [MulAction G E] (e₀ : E)
    (h : ∀ e : E, ∃! g : G, g • e₀ = e) :
    Nonempty (EquivariantMaps G E M ≃+ M) := by
  classical
  let k (e : E) : G := Classical.choose (h e)
  have hk (e : E) : k e • e₀ = e := (Classical.choose_spec (h e)).1
  have uniq (e : E) (g : G) (hg : g • e₀ = e) : g = k e :=
    (Classical.choose_spec (h e)).2 g hg
  have hk₀ : k e₀ = 1 := (uniq e₀ 1 (one_smul G e₀)).symm
  have hkg (g : G) (e : E) : k (g • e) = g * k e :=
    (uniq (g • e) (g * k e) (by rw [mul_smul, hk])).symm
  refine ⟨{
    toFun := fun f => f.val e₀
    invFun := fun m => ⟨fun e => k e • m, fun g e => by
      change k (g • e) • m = g • (k e • m)
      rw [hkg, mul_smul]⟩
    left_inv := ?_
    right_inv := ?_
    map_add' := fun _ _ => rfl }⟩
  · intro f
    apply Subtype.ext
    funext e
    change k e • f.val e₀ = f.val e
    have hf : f.val (k e • e₀) = k e • f.val e₀ := f.property (k e) e₀
    rw [hk] at hf
    exact hf.symm
  · intro m
    change k e₀ • m = m
    rw [hk₀, one_smul]

theorem OMA.solution : type_of% @OMA.S_mo_195649.main := by
  refine ⟨?_, ?_, ?_, torsorEvaluation⟩
  · intro R G _ _
    exact ⟨groupAlgebraEquiv R G⟩
  · intro G _
    exact ⟨(groupAlgebraEquiv ℤ G).trans
      (forget₂ (ModuleCat ℤ) AddCommGrpCat).asEquivalence.congrRight⟩
  · intro R G M N _ _ _ _ _ _
    let S := MonoidAlgebra R G
    letI : Module R N := Module.compHom N (algebraMap R S)
    letI : IsScalarTower R S N := IsScalarTower.of_compHom R S N
    let forward (f : TensorProduct R S M →ₗ[S] N) : M →ₗ[R] N :=
      (f.restrictScalars R).comp (TensorProduct.mk R S M 1)
    let bilinear (g : M →ₗ[R] N) : S →ₗ[S] M →ₗ[R] N :=
      { toFun := fun a =>
          { toFun := fun m => a • g m
            map_add' := by intros; rw [map_add, smul_add]
            map_smul' := by
              intro r m
              rw [map_smul]
              change a • (r • g m) = r • (a • g m)
              rw [← IsScalarTower.algebraMap_smul S r (g m),
                ← IsScalarTower.algebraMap_smul S r (a • g m), ← mul_smul, ← mul_smul,
                Algebra.commutes] }
        map_add' := by
          intro a b
          ext m
          exact add_smul a b (g m)
        map_smul' := by
          intro a b
          ext m
          exact mul_smul a b (g m) }
    let backward (g : M →ₗ[R] N) : TensorProduct R S M →ₗ[S] N :=
      TensorProduct.AlgebraTensorModule.lift (bilinear g)
    have hf (f : TensorProduct R S M →ₗ[S] N) (m : M) :
        forward f m = f (TensorProduct.tmul R (1 : S) m) := rfl
    have hb (g : M →ₗ[R] N) (a : S) (m : M) :
        backward g (TensorProduct.tmul R a m) = a • g m := rfl
    let equiv : (TensorProduct R S M →ₗ[S] N) ≃ (M →ₗ[R] N) :=
      { toFun := forward
        invFun := backward
        left_inv := by
          intro f
          apply TensorProduct.AlgebraTensorModule.ext
          intro a m
          rw [hb, hf, ← map_smul, TensorProduct.smul_tmul']
          change f (TensorProduct.tmul R (a * 1) m) = _
          rw [mul_one]
        right_inv := by
          intro g
          ext m
          rw [hf, hb, one_smul] }
    exact ⟨equiv, hf⟩
