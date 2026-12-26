import Mathlib.Init

namespace OMA.S_mo_54363

/-- A based type `(X, pt)` modeling a pointed space. -/
structure BasedType where
  carrier : Type
  pt : carrier

/-- The finite-set indexed wedge `X^{∨ T} ⊆ X^T`: maps `T → X` sending all but at most
    one point to the basepoint. -/
structure Wedge (X : BasedType) (T : Type) where
  val : T → X.carrier
  at_most_one : ∀ i j : T, val i ≠ X.pt → val j ≠ X.pt → i = j

/-- Basepoint of `X^{∨ T}` (the constant map to `X.pt`). -/
def wedgePt (X : BasedType) (T : Type) : Wedge X T where
  val := fun _ => X.pt
  at_most_one := by
    intro i j hi _
    exact False.elim (hi rfl)

/-- Projection `X^{∨ T} → X^{∨ S}` induced by a subset inclusion `S ⊆ T`
    (represented as an injection / embedding `S → T`). -/
def wedgeProj {X : BasedType} {S T : Type} (ι : S → T)
    (hι : ∀ a b : S, ι a = ι b → a = b) (f : Wedge X T) : Wedge X S where
  val := fun s => f.val (ι s)
  at_most_one := by
    intro a b ha hb
    exact hι a b (f.at_most_one (ι a) (ι b) ha hb)

/-- A proper subset of `Fin k`, represented by a predicate `P : Fin k → Prop`
    that omits at least one element. -/
structure ProperSubset (k : Nat) where
  mem : Fin k → Prop
  proper : ∃ i : Fin k, ¬ mem i

/-- A compatible family in the strict limit `lim_{T ⊊ {1,...,k}} X^{∨ T}` over the
    punctured `k`-cube. -/
structure PuncturedCubeLimit (X : BasedType) (k : Nat) where
  comp : ∀ T : ProperSubset k, Wedge X { i : Fin k // T.mem i }
  compat : ∀ (S T : ProperSubset k) (hST : ∀ i, S.mem i → T.mem i)
    (i : Fin k) (hi : S.mem i),
    (comp S).val ⟨i, hi⟩ = (comp T).val ⟨i, hST i hi⟩

/-- Core combinatorial theorem on the wedge projections and punctured `k`-cube diagram
    from the dual James construction:
    1. Projections `X^{∨ T} → X^{∨ S}` preserve basepoints and are functorial.
    2. `X^{∨ Fin 1} ≃ X` (matching `L₁(X) = X`).
    3. For `k = 2`, the strict punctured `2`-cube limit is in bijection with `X × X`.
    4. For `k ≥ 3`, the strict punctured `k`-cube limit is in bijection with `X^{∨ Fin k}`. -/
theorem main :
    (∀ (X : BasedType) (S T : Type) (ι : S → T) (hι : ∀ a b, ι a = ι b → a = b),
      wedgeProj ι hι (wedgePt X T) = wedgePt X S) ∧
    (∀ (X : BasedType) (R S T : Type)
      (ι₁ : R → S) (hι₁ : ∀ a b, ι₁ a = ι₁ b → a = b)
      (ι₂ : S → T) (hι₂ : ∀ a b, ι₂ a = ι₂ b → a = b)
      (f : Wedge X T),
      wedgeProj ι₁ hι₁ (wedgeProj ι₂ hι₂ f) =
        wedgeProj (fun r => ι₂ (ι₁ r)) (fun _ _ h => hι₁ _ _ (hι₂ _ _ h)) f) ∧
    (∀ (X : BasedType),
      ∃ (toFun : Wedge X (Fin 1) → X.carrier) (invFun : X.carrier → Wedge X (Fin 1)),
        (∀ f, invFun (toFun f) = f) ∧ (∀ x, toFun (invFun x) = x)) ∧
    (∀ (X : BasedType),
      ∃ (toFun : PuncturedCubeLimit X 2 → X.carrier × X.carrier)
        (invFun : X.carrier × X.carrier → PuncturedCubeLimit X 2),
        (∀ p, invFun (toFun p) = p) ∧ (∀ q, toFun (invFun q) = q)) ∧
    (∀ (X : BasedType) (k : Nat), 3 ≤ k →
      ∃ (toFun : PuncturedCubeLimit X k → Wedge X (Fin k))
        (invFun : Wedge X (Fin k) → PuncturedCubeLimit X k),
        (∀ p, invFun (toFun p) = p) ∧ (∀ f, toFun (invFun f) = f)) := by
  sorry

end OMA.S_mo_54363
