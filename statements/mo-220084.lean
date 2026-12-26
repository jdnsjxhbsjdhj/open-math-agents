import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic
import Mathlib.CategoryTheory.MorphismProperty.Limits
import Mathlib.CategoryTheory.MorphismProperty.Retract
import Mathlib.CategoryTheory.MorphismProperty.TransfiniteComposition

universe u

open CategoryTheory Simplicial SSet Limits

namespace OMA.S_mo_220084

structure MarkedSSet where
  carrier : SSet.{u}
  marked : Set (carrier _⦋1⦌)
  deg_mem : ∀ x : carrier _⦋0⦌, carrier.σ 0 x ∈ marked

structure MarkedHom (X Y : MarkedSSet.{u}) where
  hom : X.carrier ⟶ Y.carrier
  map_marked : ∀ ⦃e : X.carrier _⦋1⦌⦄,
    e ∈ X.marked → hom.app (Opposite.op ⦋1⦌) e ∈ Y.marked

instance instCategoryMarkedSSet : Category.{u} MarkedSSet.{u} where
  Hom := MarkedHom
  id X :=
    { hom := 𝟙 X.carrier
      map_marked := fun _ he => he }
  comp f g :=
    { hom := f.hom ≫ g.hom
      map_marked := fun _ he => g.map_marked (f.map_marked he) }
  id_comp _ := rfl
  comp_id _ := rfl
  assoc _ _ _ := rfl

def flat (X : SSet.{u}) : MarkedSSet.{u} where
  carrier := X
  marked := Set.range (X.σ 0)
  deg_mem x := ⟨x, rfl⟩

def sharp (X : SSet.{u}) : MarkedSSet.{u} where
  carrier := X
  marked := Set.univ
  deg_mem _ := Set.mem_univ _

def flatMap {X Y : SSet.{u}} (f : X ⟶ Y) : flat X ⟶ flat Y where
  hom := f
  map_marked := fun _ ⟨x, hx⟩ =>
    ⟨f.app (Opposite.op ⦋0⦌) x,
      (ConcreteCategory.congr_hom (f.naturality (SimplexCategory.σ (n := 0) 0).op) x).symm.trans
        (hx ▸ rfl)⟩

def sharpMap {X Y : SSet.{u}} (f : X ⟶ Y) : sharp X ⟶ sharp Y where
  hom := f
  map_marked := fun _ _ => Set.mem_univ _

def flatToSharp (X : SSet.{u}) : flat X ⟶ sharp X where
  hom := 𝟙 X
  map_marked := fun _ _ => Set.mem_univ _

def finalEdgeFun (n : ℕ) (j : Fin 2) : Fin (n + 2) :=
  if j = 0 then ⟨n, Nat.lt_succ_of_lt (Nat.lt_succ_self n)⟩ else Fin.last (n + 1)

def finalEdgeHom (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 1⦌ :=
  SimplexCategory.Hom.mk
    { toFun := finalEdgeFun n
      monotone' := fun i j hij =>
        if hi : i = 0 then
          if hj : j = 0 then
            le_of_eq (congr_arg (finalEdgeFun n) (hi.trans hj.symm))
          else
            le_trans (Fin.le_last _) (le_of_eq (if_neg hj).symm)
        else
          have hj : j ≠ 0 := fun h => hi (Fin.le_zero_iff.mp (h ▸ hij))
          le_of_eq ((if_neg hi).trans (if_neg hj).symm) }

def finalEdge (n : ℕ) : (Δ[n + 1] : SSet.{u}) _⦋1⦌ :=
  SSet.stdSimplex.objEquiv.symm (finalEdgeHom n)

def stdSimplexFinalMarked (n : ℕ) : MarkedSSet.{u} where
  carrier := Δ[n + 1]
  marked := Set.range ((Δ[n + 1] : SSet.{u}).σ 0) ∪ {finalEdge.{u} n}
  deg_mem x := Or.inl ⟨x, rfl⟩

def outerHornFinalMarked (n : ℕ) : MarkedSSet.{u} where
  carrier := (Λ[n + 1, Fin.last (n + 1)] : SSet.{u})
  marked :=
    { e | Λ[n + 1, Fin.last (n + 1)].ι.app (Opposite.op ⦋1⦌) e ∈
        (stdSimplexFinalMarked.{u} n).marked }
  deg_mem x :=
    Or.inl
      ⟨Λ[n + 1, Fin.last (n + 1)].ι.app (Opposite.op ⦋0⦌) x,
        (ConcreteCategory.congr_hom
          (Λ[n + 1, Fin.last (n + 1)].ι.naturality
            (SimplexCategory.σ (n := 0) 0).op) x).symm⟩

def outerHornFinalInclusion (n : ℕ) :
    outerHornFinalMarked.{u} n ⟶ stdSimplexFinalMarked.{u} n where
  hom := Λ[n + 1, Fin.last (n + 1)].ι
  map_marked := fun _ he => he

def NoThreeAlt {n : ℕ} (v : Fin (n + 1) → Bool) : Prop :=
  ∀ i₀ i₁ i₂ i₃ : Fin (n + 1),
    i₀ < i₁ → i₁ < i₂ → i₂ < i₃ → ¬ (v i₀ ≠ v i₁ ∧ v i₁ ≠ v i₂ ∧ v i₂ ≠ v i₃)

def twoSimplexEquiv : SSet.{u} where
  obj m := ULift.{u} { v : Fin (m.unop.len + 1) → Bool // NoThreeAlt v }
  map φ := TypeCat.ofHom fun s =>
    ULift.up
      ⟨fun i => s.down.1 (φ.unop.toOrderHom i),
        fun i₀ i₁ i₂ i₃ h₀₁ h₁₂ h₂₃ ⟨e₀₁, e₁₂, e₂₃⟩ =>
          s.down.2
            (φ.unop.toOrderHom i₀) (φ.unop.toOrderHom i₁)
            (φ.unop.toOrderHom i₂) (φ.unop.toOrderHom i₃)
            (lt_of_le_of_ne (φ.unop.toOrderHom.monotone h₀₁.le) (fun h => e₀₁ (congr_arg _ h)))
            (lt_of_le_of_ne (φ.unop.toOrderHom.monotone h₁₂.le) (fun h => e₁₂ (congr_arg _ h)))
            (lt_of_le_of_ne (φ.unop.toOrderHom.monotone h₂₃.le) (fun h => e₂₃ (congr_arg _ h)))
            ⟨e₀₁, e₁₂, e₂₃⟩⟩
  map_id _ := rfl
  map_comp _ _ := rfl

def IsMarkedAnodyneGen1 : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    ∃ (n : ℕ) (i : Fin (n + 1)),
      0 < i ∧ i < Fin.last n ∧ Arrow.mk f = Arrow.mk (flatMap (Λ[n, i].ι : _ ⟶ (Δ[n] : SSet.{u})))

def IsMarkedAnodyneGen2 : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    ∃ n : ℕ, Arrow.mk f = Arrow.mk (outerHornFinalInclusion.{u} n)

def IsMarkedAnodyneGen3 : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    ∃ (P : MarkedSSet.{u})
      (inl : sharp (Λ[2, 1] : SSet.{u}) ⟶ P)
      (inr : flat (Δ[2] : SSet.{u}) ⟶ P)
      (h : P ⟶ sharp (Δ[2] : SSet.{u})),
      IsPushout (flatToSharp (Λ[2, 1] : SSet.{u}))
          (flatMap (Λ[2, 1].ι : _ ⟶ (Δ[2] : SSet.{u}))) inl inr ∧
        inl ≫ h = sharpMap (Λ[2, 1].ι : _ ⟶ (Δ[2] : SSet.{u})) ∧
        inr ≫ h = flatToSharp (Δ[2] : SSet.{u}) ∧
        Arrow.mk f = Arrow.mk h

def IsMarkedAnodyneGen4 : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    ∃ Q : SSet.{u}, KanComplex Q ∧ Arrow.mk f = Arrow.mk (flatToSharp Q)

def IsMarkedAnodyneGen4Single : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    Arrow.mk f = Arrow.mk (flatToSharp twoSimplexEquiv.{u})

def markedAnodyneGenerators : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    IsMarkedAnodyneGen1 f ∨ IsMarkedAnodyneGen2 f ∨
      IsMarkedAnodyneGen3 f ∨ IsMarkedAnodyneGen4 f

def markedAnodyneSingleGenerators : MorphismProperty MarkedSSet.{u} :=
  fun _ _ f =>
    IsMarkedAnodyneGen1 f ∨ IsMarkedAnodyneGen2 f ∨
      IsMarkedAnodyneGen3 f ∨ IsMarkedAnodyneGen4Single f

def IsWeaklySaturated (W : MorphismProperty MarkedSSet.{u}) : Prop :=
  MorphismProperty.isomorphisms MarkedSSet.{u} ≤ W ∧
    W.IsStableUnderCobaseChange ∧
    W.IsStableUnderTransfiniteComposition.{u} ∧
    W.IsStableUnderRetracts

def IsMarkedAnodyne : MorphismProperty MarkedSSet.{u} :=
  sInf { W | IsWeaklySaturated W ∧ markedAnodyneGenerators.{u} ≤ W }

def IsMarkedAnodyneSingle : MorphismProperty MarkedSSet.{u} :=
  sInf { W | IsWeaklySaturated W ∧ markedAnodyneSingleGenerators.{u} ≤ W }

theorem main : IsMarkedAnodyne.{u} = IsMarkedAnodyneSingle.{u} := by
  sorry

end OMA.S_mo_220084
