import Mathlib

namespace OMA.S_mo_373945

/- Finite-stage criterion for the level limit, modeled by a directed sequence of finite groups with compatible maps into a jointly covered limit. Finiteness is equivalent to one level representing every class, and equivalently every later class eventually agrees with a class from that level. Eventual equality is the direct-limit identification rule. No Siegel cohomology bound is assumed or proved. -/

theorem main :
    ∀ (V : ℕ → Type) [∀ n, Finite (V n)] (C : Type)
      (f : ∀ i j, i ≤ j → V i → V j) (ι : ∀ i, V i → C),
      (∀ i j h x, ι j (f i j h x) = ι i x) →
      (∀ c, ∃ i x, ι i x = c) →
      (∀ i j x y, ι i x = ι j y → ∃ (k : ℕ) (h : i ≤ k) (l : j ≤ k), f i k h x = f j k l y) →
      (Finite C ↔ ∃ n, ∀ j, n ≤ j → ∀ y : V j,
        ∃ x : V n, ∃ (k : ℕ) (h : n ≤ k) (l : j ≤ k), f n k h x = f j k l y) := by
  sorry

end OMA.S_mo_373945
