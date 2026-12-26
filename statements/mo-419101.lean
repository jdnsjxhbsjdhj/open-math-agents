import Mathlib

/- Strict diagram model of pointwise stabilization. For a test quiver and a loop operation on types, diagrams of spectrum maps between objectwise towers are equivalent to sequences of diagram maps with natural structure equivalences. The inverse constructions transpose the data and their commuting squares. Higher coherences and the infinity categorical universal property are outside this model. -/
namespace OMA.S_mo_419101

variable {I : Type} (E : I → I → Type) (L : Type → Type)
  (mapL : {A B : Type} → (A → B) → L A → L B) (X : I → ℕ → Type)

structure Objectwise where
  loop : ∀ i n, X i n ≃ L (X i (n+1))
  arrow : ∀ i j, E i j → ∀ n, X i n → X j n
  square : ∀ i j e n x, loop j n (arrow i j e n x) =
    mapL (arrow i j e (n+1)) (loop i n x)

structure Levelwise where
  arrow : ∀ n i j, E i j → X i n → X j n
  loop : ∀ n i, X i n ≃ L (X i (n+1))
  square : ∀ n i j e x, loop n j (arrow n i j e x) =
    mapL (arrow (n+1) i j e) (loop n i x)

theorem main : ∀ (I : Type) (E : I → I → Type) (L : Type → Type)
    (mapL : {A B : Type} → (A → B) → L A → L B)
    (X : I → ℕ → Type),
    Nonempty (Objectwise E L mapL X ≃ Levelwise E L mapL X) := by
  sorry

end OMA.S_mo_419101
