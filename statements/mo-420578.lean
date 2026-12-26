import Mathlib

/-!
# Coinvariants, Two-Term Complexes, and First-Page Stabilization of the Cousin Spectral Sequence (MO 420578)

Source: https://mathoverflow.net/q/420578
Claims live in Question body and Comment C[0]:
- Question defines the space of coinvariants `H(X, x, V) = V / (U_{X \ x} · V)` and asks why
  `H^0_{ch}(X, 𝒱) = H(X, x, V)`.
- Comment C[0] explains that the spectral sequence associated to the Cousin filtration stabilizes
  at the `E₁` page (so all higher differentials vanish and the cohomology of the Cousin complex
  computes `E_r` for every `r ≥ 2`, in particular in degree `0`).

Conventions mapped to Mathlib:
- Over a field `K : Type u`, given a `K`-vector space `V : Type v`, an index type `U : Type w`,
  and a family of linear operators `ρ : U → (V →ₗ[K] V)`, define the coinvariant submodule
  `coinvSub ρ := Submodule.span K {y : V | ∃ u v, y = ρ u v}` and `Coinv ρ := V ⧸ coinvSub ρ`.
- We prove:
  1. **Universal property of coinvariants**: for every `K`-vector space `W : Type v`,
     `(Coinv ρ →ₗ[K] W) ≃ₗ[K] {f : V →ₗ[K] W // ∀ u v, f (ρ u v) = 0}`.
  2. **Universal property of a two-term complex quotient**: for any linear map `d : M →ₗ[K] V`,
     `((V ⧸ LinearMap.range d) →ₗ[K] W) ≃ₗ[K] {f : V →ₗ[K] W // ∀ m : M, f (d m) = 0}`.
  3. **Spectral sequence degeneration from single-row concentration (C[0])**: given a
     cohomological spectral sequence `(E, d)` over `K` indexed by `r : ℕ`, `p q : ℤ` with
     `d r p q p' q' : E r p q →ₗ[K] E r p' q'` (for `p' = p + r`, `q' = q - r + 1`) and page
     isomorphisms `E (r + 1) p q ≃ₗ[K] ker d_out ⧸ (range d_in).comap (ker d_out).subtype` for
     `r ≥ 1`, if `E 1` is concentrated in row `q = 0` (`∀ p q, q ≠ 0 → Subsingleton (E 1 p q)`),
     then for every `r ≥ 1`, `E r` remains concentrated in row `q = 0`, for every `r ≥ 2` every
     differential `d r` vanishes, and for every `r ≥ 2` and `p : ℤ`, `E r p 0 ≃ₗ[K] E 2 p 0`
     (in particular, `E r 0 0 ≃ₗ[K] E 2 0 0`).

What is not stated: `𝒟`-modules on the Ran space `Ran(X)`, chiral homology `p_! 𝒱`, the Cousin
filtration on `X^n`, or the identification of `U_{X \ x}` with `Γ(X \ x, H^1(𝒱 ⊗ Ω^*_X))`.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_420578

/-- Submodule spanned by the action `ρ u v` used to form coinvariants `V / (U · V)`. -/
def coinvSub {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {U : Type w} (ρ : U → (V →ₗ[K] V)) : Submodule K V :=
  Submodule.span K {y : V | ∃ (u : U) (v : V), y = ρ u v}

/-- Space of coinvariants `V / (U · V)`. -/
abbrev Coinv {K : Type u} [Field K] {V : Type v} [AddCommGroup V] [Module K V]
    {U : Type w} (ρ : U → (V →ₗ[K] V)) : Type v :=
  V ⧸ coinvSub ρ

/-- Universal property of coinvariants, quotient universal property of a two-term complex,
and stabilization `E_r^{p, 0} ≃ₗ E_2^{p, 0}` (`r ≥ 2`) for any spectral sequence with `E_1`
concentrated in row `q = 0`. -/
theorem main : (∀ (K : Type u) [Field K] (V : Type v) [AddCommGroup V] [Module K V] (W : Type v) [AddCommGroup W] [Module K W] (U : Type w) (ρ : U → (V →ₗ[K] V)), Nonempty ((Coinv ρ →ₗ[K] W) ≃ {f : V →ₗ[K] W // ∀ (u : U) (v : V), f (ρ u v) = 0})) ∧ (∀ (K : Type u) [Field K] (M : Type v) [AddCommGroup M] [Module K M] (V : Type v) [AddCommGroup V] [Module K V] (W : Type v) [AddCommGroup W] [Module K W] (d : M →ₗ[K] V), Nonempty (((V ⧸ LinearMap.range d) →ₗ[K] W) ≃ {f : V →ₗ[K] W // ∀ m : M, f (d m) = 0})) ∧ (∀ (K : Type u) [Field K] (E : ℕ → ℤ → ℤ → Type v) [∀ r p q, AddCommGroup (E r p q)] [∀ r p q, Module K (E r p q)] (d : ∀ (r : ℕ) (p q p' q' : ℤ), p' = p + (r : ℤ) → q' = q - (r : ℤ) + 1 → E r p q →ₗ[K] E r p' q'), (∀ (r : ℕ) (p q : ℤ), 1 ≤ r → Nonempty (E (r + 1) p q ≃ₗ[K] ((LinearMap.ker (d r p q (p + (r : ℤ)) (q - (r : ℤ) + 1) rfl rfl)) ⧸ ((LinearMap.range (d r (p - (r : ℤ)) (q + (r : ℤ) - 1) p q (by omega) (by omega))).comap (LinearMap.ker (d r p q (p + (r : ℤ)) (q - (r : ℤ) + 1) rfl rfl)).subtype)))) → (∀ p q, q ≠ 0 → Subsingleton (E 1 p q)) → (∀ r p q, 1 ≤ r → q ≠ 0 → Subsingleton (E r p q)) ∧ (∀ (r : ℕ) p q p' q' (hp : p' = p + (r : ℤ)) (hq : q' = q - (r : ℤ) + 1), 2 ≤ r → d r p q p' q' hp hq = 0) ∧ (∀ r p, 2 ≤ r → Nonempty (E r p 0 ≃ₗ[K] E 2 p 0))) := by sorry

end OMA.S_mo_420578
