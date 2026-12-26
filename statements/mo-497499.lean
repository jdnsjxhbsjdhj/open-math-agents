import Mathlib

namespace OMA.S_mo_497499

/- Cusp Fourier model with a positive additive monoid and unit action.
At indecomposable exponents coefficient evaluation satisfies the derivation
rule for convolution. Distinct unit orbits give independent evaluations
on invariant series by orbit indicators. No orbit count, spanning assertion
or identification with a particular completed local ring is assumed proved. -/

variable {M G : Type} [AddCommMonoid M] [Group G] [MulAction G M]

noncomputable def coeffProd (s : Finset (M × M)) (f g : M → ℂ) : ℂ :=
  ∑ p ∈ s, f p.1 * g p.2

def Invariant (G : Type) [Group G] [MulAction G M] (f : M → ℂ) : Prop :=
  ∀ (u : G) x, f (u • x) = f x

theorem main : ∀ (M G I : Type) [AddCommMonoid M] [Group G] [MulAction G M]
    [Fintype I] (a : I → M) (s : I → Finset (M × M)),
    (∀ i, a i ≠ 0) →
    (∀ i x y, x + y = a i → x = 0 ∨ y = 0) →
    (∀ i x y, (x,y) ∈ s i ↔ x + y = a i) →
    (∀ i j (u : G), u • a i = a j → i = j) →
    (∀ i (f g : M → ℂ), coeffProd (s i) f g = f 0 * g (a i) + f (a i) * g 0) ∧
    (∀ c : I → ℂ, (∀ f : M → ℂ, Invariant G f → ∑ i, c i * f (a i) = 0) →
      ∀ i, c i = 0) := by
  sorry

end OMA.S_mo_497499
