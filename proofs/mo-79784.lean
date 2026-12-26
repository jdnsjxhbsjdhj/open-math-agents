import OMAStatements.S_mo_79784

open CategoryTheory MonoidalCategory Functor.LaxMonoidal
open scoped TensorProduct

namespace OMA.S_mo_79784

variable {k : Type} [Field k]

/-- 辛平移的交换子条件迫使每条直线在 f 下不变。 -/
private theorem scalar_of_commuting {V : Type} [AddCommGroup V] [Module k V]
    (B : LinearMap.BilinForm k V) (ha : B.IsAlt) (hn : B.Nondegenerate)
    (f : V →ₗ[k] V) (hc : ∀ g ∈ similitudes B, ∀ x, g (f x) = f (g x)) :
    ∃ c : k, f = c • (1 : Module.End k V) := by
  apply LinearMap.exists_eq_smul_id_of_forall_notLinearIndependent
  intro v h
  let g : V ≃ₗ[k] V := LinearEquiv.transvection (f := B v) (v := v) (ha.self_eq_zero v)
  have hg : ∀ x, g x = x + B v x • v := fun _ => rfl
  have hgB : g ∈ similitudes B := by
    refine ⟨1, fun x y => ?_⟩
    rw [hg, hg, LinearMap.BilinForm.add_left, LinearMap.BilinForm.smul_left,
      LinearMap.BilinForm.add_right, LinearMap.BilinForm.add_right,
      LinearMap.BilinForm.smul_right, LinearMap.BilinForm.smul_right,
      ha.self_eq_zero, ← ha.neg_eq v x, Units.val_one]
    ring
  have hv : v = 0 := by
    apply hn.1
    intro x
    have hx := hc g hgB x
    rw [hg, hg, map_add, map_smul] at hx
    have he := add_left_cancel hx
    have hl := Fintype.linearIndependent_iffₛ.mp h ![B v (f x), 0] ![0, B v x]
    exact (hl (by simpa [Fin.sum_univ_two] using he) 1).symm
  exact h.ne_zero 0 hv

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C]
    (F : C ⥤ ModuleCat.{0} k) [F.Monoidal]

private def component (X : C) (a : Aut (LaxMonoidalFunctor.of F)) : F.obj X ≅ F.obj X where
  hom := a.hom.hom.app X
  inv := a.inv.hom.app X
  hom_inv_id := congrArg (fun f : LaxMonoidalFunctor.of F ⟶ LaxMonoidalFunctor.of F =>
    f.hom.app X) a.hom_inv_id
  inv_hom_id := congrArg (fun f : LaxMonoidalFunctor.of F ⟶ LaxMonoidalFunctor.of F =>
    f.hom.app X) a.inv_hom_id

private def evaluate (X : C) : Aut (LaxMonoidalFunctor.of F) →* (F.obj X ≃ₗ[k] F.obj X) where
  toFun a := (component F X a).toLinearEquiv
  map_one' := by apply LinearEquiv.ext; intro x; rfl
  map_mul' a b := by apply LinearEquiv.ext; intro x; rfl

private theorem pairing (α : F ⟶ F) (hα : α.IsMonoidal) {X Y Z : C}
    (p : X ⊗ Y ⟶ Z) (x : F.obj X) (y : F.obj Y) :
    F.map p (μ F X Y (α.app X x ⊗ₜ[k] α.app Y y)) =
      α.app Z (F.map p (μ F X Y (x ⊗ₜ[k] y))) := by
  have h : (α.app X ⊗ₘ α.app Y) ≫ μ F X Y ≫ F.map p =
      μ F X Y ≫ F.map p ≫ α.app Z := by
    rw [α.naturality, ← Category.assoc, ← Category.assoc, hα.tensor]
  exact ConcreteCategory.congr_hom h (x ⊗ₜ[k] y)

/-- 在生成对象上为恒等的张量自同构，在所有对象上均为恒等。 -/
private theorem fixed_on_generated (M : C) (hgen : TensorGenerates F M)
    (α : F ⟶ F) (hα : α.IsMonoidal) (hM : α.app M = 𝟙 (F.obj M)) :
    ∀ X, α.app X = 𝟙 (F.obj X) := by
  have hu : α.app (𝟙_ C) = 𝟙 (F.obj (𝟙_ C)) := (cancel_epi_id (ε F)).mp hα.unit
  refine hgen (fun X => α.app X = 𝟙 (F.obj X)) hM hu ?_ ?_ ?_ ?_ ?_
  · intro X Y hx hy
    apply (cancel_epi_id (μ F X Y)).mp
    rw [hα.tensor, hx, hy, tensorHom_id, id_whiskerRight, Category.id_comp]
  · intro X Y i hi hy
    apply (cancel_mono (F.map i)).mp
    rw [← α.naturality, hy, Category.comp_id, Category.id_comp]
  · intro X Y q hq hx
    apply (cancel_epi (F.map q)).mp
    rw [α.naturality, hx, Category.id_comp, Category.comp_id]
  · intro X Y Z i j hspan hx hy
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro z
    obtain ⟨x, y, rfl⟩ := hspan z
    have hi : F.map i ≫ α.app Z = F.map i := by
      rw [α.naturality, hx, Category.id_comp]
    have hj : F.map j ≫ α.app Z = F.map j := by
      rw [α.naturality, hy, Category.id_comp]
    rw [map_add]
    exact congrArg₂ (· + ·) (ConcreteCategory.congr_hom hi x) (ConcreteCategory.congr_hom hj y)
  · intro X Y p hsep hx
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro u
    apply hsep
    intro x
    have h := pairing F α hα p u x
    rw [hx, hu] at h
    exact h

private theorem evaluate_injective (M : C) (hgen : TensorGenerates F M) :
    Function.Injective (evaluate F M) := by
  apply (injective_iff_map_eq_one (evaluate F M)).mpr
  intro a ha
  have hm : a.hom.hom.app M = 𝟙 (F.obj M) := by
    apply ModuleCat.hom_ext
    apply LinearMap.ext
    intro x
    exact congrArg (fun g : F.obj M ≃ₗ[k] F.obj M => g x) ha
  apply Aut.ext
  apply LaxMonoidalFunctor.hom_ext
  apply NatTrans.ext
  funext X
  exact fixed_on_generated F M hgen a.hom.hom a.hom.isMonoidal hm X

variable {L : Type} [AddCommGroup L] [Module k L]

private theorem line_scale (t : L ≃ₗ[k] k) (g : L ≃ₗ[k] L) (z : L) :
    t (g z) = t (g (t.symm 1)) * t z := by
  have hz : z = t z • t.symm 1 := by
    apply t.injective
    simp
  calc
    t (g z) = t (g (t z • t.symm 1)) := congrArg (fun w => t (g w)) hz
    _ = t (g (t.symm 1)) * t z := by rw [map_smul, map_smul, smul_eq_mul, mul_comm]

private def lineCharacter (t : L ≃ₗ[k] k) : (L ≃ₗ[k] L) →* kˣ :=
  MonoidHom.toHomUnits ({
    toFun g := t (g (t.symm 1))
    map_one' := t.apply_symm_apply 1
    map_mul' g h := line_scale t g (h (t.symm 1))
  } : (L ≃ₗ[k] L) →* k)

end OMA.S_mo_79784

open OMA.S_mo_79784

theorem OMA.solution : type_of% @OMA.S_mo_79784.main := by
  intro k _ C _ _ F _ M T p t B hp ha hn
  let ρ := evaluate F M
  let χ := (lineCharacter t).comp (evaluate F T)
  have hχ : ∀ a z, t (a.hom.hom.app T z) = (χ a : k) * t z :=
    fun a z => line_scale t (evaluate F T a) z
  have hc : ∀ a (e : M ⟶ M) x, ρ a (F.map e x) = F.map e (ρ a x) :=
    fun a e x => ConcreteCategory.congr_hom (a.hom.hom.naturality e) x
  have hB : ∀ a x y, B (ρ a x) (ρ a y) = (χ a : k) * B x y := by
    intro a x y
    rw [hp, hp]
    exact (congrArg t (pairing F a.hom.hom a.hom.isMonoidal p x y)).trans
      (hχ a (F.map p (μ F M M (x ⊗ₜ[k] y))))
  have hsub : Set.range ρ ⊆ similitudes B := by
    rintro _ ⟨a, rfl⟩
    exact ⟨χ a, hB a⟩
  refine ⟨ρ, χ, fun _ _ => rfl, hχ, evaluate_injective F M, hc, hB, hsub, ?_⟩
  rintro ⟨e, he⟩
  refine ⟨hsub, fun hfull => he ?_⟩
  apply scalar_of_commuting B ha hn
  intro g hg x
  obtain ⟨a, rfl⟩ := hfull hg
  exact hc a e x
