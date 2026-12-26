import Mathlib

namespace OMA.S_mo_409522


/- Symmetric bilinear forms on a space, as a submodule. -/
def SymForms (K V : Type) [Field K] [AddCommGroup V] [Module K V] :
    Submodule K (LinearMap.BilinForm K V) where
  carrier := {B | ∀ x y, B x y = B y x}
  add_mem' h h' x y := by simp [h x y, h' x y]
  zero_mem' x y := by simp
  smul_mem' c B h x y := by simp [h x y]

/- Restriction of a symmetric form to the radical of B. -/
def restrictKer {K V : Type} [Field K] [AddCommGroup V] [Module K V] (B : LinearMap.BilinForm K V) :
    SymForms K V →ₗ[K] SymForms K (LinearMap.ker B) where
  toFun P := ⟨P.1.compl₁₂ (LinearMap.ker B).subtype (LinearMap.ker B).subtype, fun x y => P.2 x y⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V],
      (2 : K) ≠ 0 → ∀ B : LinearMap.BilinForm K V, (∀ x y, B x y = B y x) →
      Function.Surjective (restrictKer B) ∧
      (∀ P : SymForms K V, P ∈ LinearMap.ker (restrictKer B) ↔
        ∃ X : V →ₗ[K] V, ∀ x y, P.1 x y = B (X x) y + B x (X y)) := by
  sorry

end OMA.S_mo_409522
