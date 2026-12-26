import Mathlib

/-! MathOverflow 481455: what a degree k self map does on higher homotopy groups.
Scope: when the target is a topological group G (this includes the spheres of dimension 1 and 3),
composing with the k th power map of G acts on every homotopy group of positive degree as the k th
power in that group. That the power map of a sphere group has degree k is not formalized, and
spheres which are not groups (where Hilton Hopf invariant terms appear) are not treated. -/

namespace OMA.S_mo_481455

def powLoop {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] {n : ℕ} (k : ℤ)
    (f : GenLoop (Fin (n + 1)) G 1) : GenLoop (Fin (n + 1)) G 1 :=
  ⟨⟨fun y => f y ^ k, (map_continuous f.1).zpow k⟩, fun y hy => by
    change f y ^ k = 1
    rw [show f y = 1 from f.2 y hy, one_zpow]⟩

def cls {G : Type} [Group G] [TopologicalSpace G] {n : ℕ}
    (f : GenLoop (Fin (n + 1)) G 1) : HomotopyGroup (Fin (n + 1)) G 1 :=
  Quotient.mk _ f

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (n : ℕ) (k : ℤ)
    (f : GenLoop (Fin (n + 1)) G 1),
    cls (powLoop k f) = cls f ^ k := by
  sorry

end OMA.S_mo_481455
