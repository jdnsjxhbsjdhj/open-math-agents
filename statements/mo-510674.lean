import Mathlib

namespace OMA.S_mo_510674


theorem main :
    (∀ (A B A' B' : Type) [AddCommGroup A] [AddCommGroup B] [AddCommGroup A'] [AddCommGroup B']
      (e : A →+ B) (e' : A' →+ B') (β : A →+ A') (γ : B →+ B') (α : A' →+ A) (δ : B' →+ B),
      (∀ x, e' (β x) = γ (e x)) → (∀ y, e (α y) = δ (e' y)) →
      (∀ x, α (β x) = x) → (∀ x, δ (γ x) = x) → Function.Bijective e' → Function.Bijective e) ∧
    (∀ (L : Type) [DistribLattice L] (A B : ℤ → L → Type) [∀ n U, AddCommGroup (A n U)]
      [∀ n U, AddCommGroup (B n U)] (e : ∀ n U, A n U →+ B n U)
      (rA : ∀ (n : ℤ) (U V : L), A n (U ⊓ V) →+ A n U × A n V)
      (sA : ∀ (n : ℤ) (U V : L), A n U × A n V →+ A n (U ⊔ V))
      (dA : ∀ (n : ℤ) (U V : L), A (n + 1) (U ⊔ V) →+ A n (U ⊓ V))
      (rB : ∀ (n : ℤ) (U V : L), B n (U ⊓ V) →+ B n U × B n V)
      (sB : ∀ (n : ℤ) (U V : L), B n U × B n V →+ B n (U ⊔ V))
      (dB : ∀ (n : ℤ) (U V : L), B (n + 1) (U ⊔ V) →+ B n (U ⊓ V)),
      (∀ n U V, Function.Exact (rA n U V) (sA n U V)) →
      (∀ n U V, Function.Exact (sA (n + 1) U V) (dA n U V)) →
      (∀ n U V, Function.Exact (dA n U V) (rA n U V)) →
      (∀ n U V, Function.Exact (rB n U V) (sB n U V)) →
      (∀ n U V, Function.Exact (sB (n + 1) U V) (dB n U V)) →
      (∀ n U V, Function.Exact (dB n U V) (rB n U V)) →
      (∀ n U V x, rB n U V (e n (U ⊓ V) x) = Prod.map (e n U) (e n V) (rA n U V x)) →
      (∀ n U V x, sB n U V (Prod.map (e n U) (e n V) x) = e n (U ⊔ V) (sA n U V x)) →
      (∀ n U V x, dB n U V (e (n + 1) (U ⊔ V) x) = e n (U ⊓ V) (dA n U V x)) →
      ∀ S : Set L, (∀ U ∈ S, ∀ V ∈ S, U ⊓ V ∈ S) → (∀ n, ∀ U ∈ S, Function.Bijective (e n U)) →
      ∀ a ∈ S, ∀ l : List L, (∀ U ∈ l, U ∈ S) → ∀ n, Function.Bijective (e n (l.foldr (· ⊔ ·) a))) := by
  sorry

end OMA.S_mo_510674
