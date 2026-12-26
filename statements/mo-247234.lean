import Mathlib

/-!
# Factoring stable maps through finite skeleta of an infinite complex

Source: https://mathoverflow.net/questions/247234

The question asks for a factorisation of certain maps from the sphere S^(2r) to S^0 (constructed by
Lin through Brown-Gitler spectra) through the suspension spectrum of a finite complex, and remarks
that the Kahn-Priddy theorem gives a factorisation through an infinite one, the suspension spectrum
of P^infinity. The theorem below shows that finiteness comes for free.

The setting is an arbitrary pretriangulated category with countable coproducts, for instance the
stable homotopy category. `F : ℕ ⥤ C` is a sequence of objects (the skeleta P^n), and `Y` is its
mapping telescope: it sits in a distinguished triangle whose first map is the identity minus the
shift on the coproduct of the sequence. `U` is a compact object (the sphere S^0) and `U⟦k⟧` is the
sphere of dimension `k`.
-/

namespace OMA.S_mo_247234

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v u

variable {C : Type u} [Category.{v} C]

/-- Compactness for countable coproducts: a map into a coproduct is a finite sum of maps into the
summands. -/
def IsCompactObject [Preadditive C] [HasCoproductsOfShape ℕ C] (U : C) : Prop :=
  ∀ (Z : ℕ → C) (g : U ⟶ ∐ Z), ∃ (N : ℕ) (h : ∀ i, U ⟶ Z i),
    g = ∑ i ∈ Finset.range N, h i ≫ Sigma.ι Z i

/-- The transition map of a sequence. -/
abbrev step (F : ℕ ⥤ C) (n : ℕ) : F.obj n ⟶ F.obj (n + 1) := F.map (homOfLE n.le_succ)

/-- Identity minus shift on the coproduct of a sequence. -/
noncomputable def oneSubShift [Preadditive C] [HasCoproductsOfShape ℕ C] (F : ℕ ⥤ C) :
    (∐ fun n => F.obj n) ⟶ ∐ fun n => F.obj n :=
  Sigma.desc fun n => Sigma.ι (fun n => F.obj n) n -
    step F n ≫ Sigma.ι (fun n => F.obj n) (n + 1)

/-- The canonical map from the `n`th term to the telescope. -/
noncomputable def incl [HasCoproductsOfShape ℕ C] (F : ℕ ⥤ C) {Y : C}
    (q : (∐ fun n => F.obj n) ⟶ Y) (n : ℕ) : F.obj n ⟶ Y :=
  Sigma.ι (fun n => F.obj n) n ≫ q

theorem main :
    ∀ (C : Type u) [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] [HasCoproductsOfShape ℕ C]
      (F : ℕ ⥤ C) (Y : C) (q : (∐ fun n => F.obj n) ⟶ Y)
      (d : Y ⟶ (∐ fun n => F.obj n)⟦(1 : ℤ)⟧),
      Triangle.mk (oneSubShift F) q d ∈ distTriang C →
      ∀ U : C, IsCompactObject U → ∀ k : ℤ,
        -- the shifted sphere is again compact
        IsCompactObject (U⟦k⟧) ∧
        -- every map from a sphere to the telescope comes from a finite stage
        (∀ f : U⟦k⟧ ⟶ Y, ∃ (n : ℕ) (g : U⟦k⟧ ⟶ F.obj n), f = g ≫ incl F q n) ∧
        -- two lifts of the same map become equal at a later finite stage
        (∀ (n m : ℕ) (g : U⟦k⟧ ⟶ F.obj n) (g' : U⟦k⟧ ⟶ F.obj m),
          g ≫ incl F q n = g' ≫ incl F q m →
            ∃ (l : ℕ) (hn : n ≤ l) (hm : m ≤ l),
              g ≫ F.map (homOfLE hn) = g' ≫ F.map (homOfLE hm)) ∧
        -- if a class of maps to V factors through the infinite object, as in the Kahn-Priddy
        -- theorem, then each of them factors through a finite stage
        (∀ (V : C) (t : Y ⟶ V) (P : (U⟦k⟧ ⟶ V) → Prop),
          (∀ a, P a → ∃ f : U⟦k⟧ ⟶ Y, f ≫ t = a) →
            ∀ a, P a → ∃ (n : ℕ) (g : U⟦k⟧ ⟶ F.obj n), a = g ≫ (incl F q n ≫ t)) := by
  sorry

end OMA.S_mo_247234
