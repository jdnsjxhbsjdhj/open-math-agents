import Mathlib

/-!
# Cohomological Dimension Subadditivity `cd(g ∘ f) ≤ cd(g) + cd(f)`

Source: https://mathoverflow.net/questions/40773 (question body on finiteness
of the `ℓ`-cohomological dimension of `Rf_*` in the étale topology).

1. Grothendieck spectral-sequence vanishing: if `E : ℕ → ℕ → Type` (modeling
   `E₂^{p,q} = R^p g_* (R^q f_* ℱ)`) vanishes whenever `p > d₂` or `q > d₁`, then:
   - `E p q` is trivial (`Subsingleton`) for all `p + q > d₁ + d₂` (giving
     `cd(g ∘ f) ≤ cd(g) + cd(f)`!).
   - At the edge `p + q = d₁ + d₂`, only `(p, q) = (d₂, d₁)` can be nontrivial.
   - The number of potentially nonzero entries `(p, q)` is at most
     `(d₂ + 1) * (d₁ + 1)`.

What is not formalized: finiteness of `ℓ`-cohomological dimension of étale
pushforward `Rf_*` for open immersions of schemes of finite type over `ℂ`.

Credit: @yhay81
-/

namespace OMA.S_mo_40773

theorem main : ∀ (d₁ d₂ : ℕ) (E : ℕ → ℕ → Type), (∀ p q : ℕ, (d₂ < p ∨ d₁ < q) → Subsingleton (E p q)) → (∀ p q : ℕ, d₁ + d₂ < p + q → Subsingleton (E p q)) ∧ (∀ p q : ℕ, p + q = d₁ + d₂ → (p, q) ≠ (d₂, d₁) → Subsingleton (E p q)) ∧ (Finset.univ.filter (fun pq : Fin (d₁ + d₂ + 1) × Fin (d₁ + d₂ + 1) ↦ pq.1.val ≤ d₂ ∧ pq.2.val ≤ d₁)).card = (d₂ + 1) * (d₁ + 1) := by sorry

end OMA.S_mo_40773
