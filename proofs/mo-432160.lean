import OMAStatements.S_mo_432160

open CategoryTheory CommAlgCat
open scoped TensorProduct

namespace OMA.S_mo_432160

section

variable {R S : Type} [CommRing R] [CommRing S] [Algebra R S]
  (hs : Function.Surjective (algebraMap R S)) (hn : IsNilpotent (RingHom.ker (algebraMap R S)))

include hs hn

-- 在任意目标代数 Y 上，y ↦ 1 ⊗ y 的核仍是幂零理想。
private theorem nilpotent_includeRight (Y : Type) [CommRing Y] [Algebra R Y] :
    IsNilpotent (RingHom.ker (Algebra.TensorProduct.includeRight : Y →ₐ[R] S ⊗[R] Y)) := by
  let e := Algebra.TensorProduct.lid R Y
  let p := Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id R Y)
  let q : Y →ₐ[R] S ⊗[R] Y := Algebra.TensorProduct.includeRight
  have hp : IsNilpotent (RingHom.ker p) := by
    dsimp only [p]
    rw [Algebra.TensorProduct.rTensor_ker _ hs]
    exact hn.map (Ideal.mapHom (Algebra.TensorProduct.includeLeft : R →ₐ[R] R ⊗[R] Y))
  have he (y : Y) : p (e.symm y) = q y := by
    change Algebra.TensorProduct.map (Algebra.ofId R S) (AlgHom.id R Y) (1 ⊗ₜ[R] y) =
      (1 : S) ⊗ₜ[R] y
    rw [Algebra.TensorProduct.map_tmul, map_one]
    rfl
  have hk : (RingHom.ker q).comap e = RingHom.ker p := by
    ext x
    change q (e x) = 0 ↔ p x = 0
    rw [← he, e.symm_apply_apply]
  change IsNilpotent (RingHom.ker q)
  rw [← Ideal.map_comap_eq_self_of_equiv e (RingHom.ker q), hk]
  exact hp.map (Ideal.mapHom e)

-- 张量积的泛性质将特化后的态射识别为到 Y 的幂零商的态射。
private theorem hom_bijective (X Y : Type) [CommRing X] [CommRing Y]
    [Algebra R X] [Algebra R Y] [Algebra.Etale R X] :
    Function.Bijective (fun f : X →ₐ[R] Y =>
      Algebra.TensorProduct.map (AlgHom.id S S) f) := by
  let q : Y →ₐ[R] S ⊗[R] Y := Algebra.TensorProduct.includeRight
  have hq : Function.Surjective q := Algebra.TensorProduct.includeRight_surjective Y hs
  have hnil : IsNilpotent (RingHom.ker q.toRingHom) := nilpotent_includeRight hs hn Y
  let e := Algebra.TensorProduct.liftEquivRight R S X (S ⊗[R] Y)
  apply (Function.Bijective.of_comp_iff' e.symm.bijective _).mp
  change Function.Bijective (fun f : X →ₐ[R] Y => q.comp f)
  constructor
  · exact fun f g h => Algebra.FormallyUnramified.lift_unique' q hnil f g h
  · intro f
    exact ⟨Algebra.FormallySmooth.liftOfSurjective f q hq hnil,
      Algebra.FormallySmooth.comp_liftOfSurjective f q hq hnil⟩

-- 先把几何纤维上的对象下降到 A，再将它拉回到 R。
private theorem specialization (A : Type) [CommRing A] [Algebra A R] [Algebra A S]
    [IsScalarTower A R S] (hd : (FiniteEtale.baseChange.{0} A S).EssSurj) :
    (FiniteEtale.baseChange.{0} R S).IsEquivalence := by
  refine ⟨⟨?_⟩, ⟨?_⟩, ⟨?_⟩⟩
  · intro X Y f g h
    apply ObjectProperty.hom_ext
    apply CommAlgCat.hom_ext
    apply (hom_bijective hs hn X.obj Y.obj).injective
    exact congrArg (fun u => u.hom.hom) h
  · intro X Y f
    obtain ⟨g, hg⟩ := (hom_bijective hs hn X.obj Y.obj).surjective f.hom.hom
    refine ⟨ObjectProperty.homMk (CommAlgCat.ofHom g), ?_⟩
    exact ObjectProperty.hom_ext _ (CommAlgCat.hom_ext hg)
  · intro Y
    obtain ⟨X, ⟨i⟩⟩ := hd.mem_essImage Y
    refine ⟨(FiniteEtale.baseChange A R).obj X, ⟨?_ ≪≫ i⟩⟩
    exact FiniteEtale.isoMk (Algebra.TensorProduct.cancelBaseChange A R S S X.obj)

end

end OMA.S_mo_432160

theorem OMA.solution : type_of% @OMA.S_mo_432160.main := by
  intro k _ A R _ _ _ _ Ω _ _ q hs hn hd
  let p := Algebra.TensorProduct.map (AlgHom.id A A) q
  let _ := p.toRingHom.toAlgebra
  have : IsScalarTower A (A ⊗[k] R) (A ⊗[k] Ω) := IsScalarTower.of_algHom p
  have hp : Function.Surjective p :=
    Algebra.TensorProduct.map_surjective _ _ (fun a => ⟨a, rfl⟩) hs
  have hnil : IsNilpotent (RingHom.ker p) := by
    have hk : RingHom.ker p = (RingHom.ker q).map
        (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R) :=
      Algebra.TensorProduct.lTensor_ker q hs
    rw [hk]
    exact hn.map (Ideal.mapHom (Algebra.TensorProduct.includeRight : R →ₐ[k] A ⊗[k] R))
  exact OMA.S_mo_432160.specialization (R := A ⊗[k] R) (S := A ⊗[k] Ω) hp hnil A hd
