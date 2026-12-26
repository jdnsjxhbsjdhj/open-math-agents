import Mathlib

namespace OMA.S_mo_485768

open CategoryTheory MonoidalCategory

/-- 富集单位范畴只有一个对象，其自同态对象为 V 的张量单位。 -/
abbrev unitEnrichment (V : Type*) [Category* V] [MonoidalCategory V] :
    EnrichedCategory V Unit where
  Hom _ _ := 𝟙_ V
  id _ := 𝟙 _
  comp _ _ _ := (λ_ (𝟙_ V)).hom
  id_comp _ _ := by simp
  comp_id _ _ := by simp [unitors_equal]
  assoc _ _ _ _ := by monoidal_coherence

/-- 在唯一对象上对富集函子和富集自然变换取值。 -/
def pointEval (V : Type*) [Category* V] [MonoidalCategory V] [EnrichedCategory V Unit]
    (C : Type*) [EnrichedCategory V C] :
    EnrichedFunctor V Unit C ⥤ ForgetEnrichment V C where
  obj F := F.forget.obj (ForgetEnrichment.of V ())
  map f := f.out.app (ForgetEnrichment.of V ())
  map_id _ := rfl
  map_comp _ _ := rfl

/-- 普通富集情形的外部刻画。富集点的取值给出范畴等价，且可使张量与单位
逐点计算。由单点幺半范畴到富集点范畴的 lax monoidal 函子及其幺半自然变换，
经取值给出 C 中结合含幺代数及其同态的整个范畴。 -/
theorem main :
    ∀ (V : Type*) [Category* V] [MonoidalCategory V]
      (C : Type*) [Category* C] [MonoidalCategory C] [EnrichedOrdinaryCategory V C],
      letI := unitEnrichment V
      let ev := pointEval V C ⋙ ForgetEnrichment.equivFunctor V C
      ev.IsEquivalence ∧
        ∃ m : MonoidalCategory (EnrichedFunctor V Unit C),
          letI := m
          ev.obj (𝟙_ _) = 𝟙_ C ∧
          (∀ F G, ev.obj (F ⊗ G) = ev.obj F ⊗ ev.obj G) ∧
          ∃ t : ev.Monoidal,
            letI := t
            ((Mon.equivLaxMonoidalFunctorPUnit.{0} (C := EnrichedFunctor V Unit C)).functor ⋙
              ev.mapMon).IsEquivalence := by sorry

end OMA.S_mo_485768
