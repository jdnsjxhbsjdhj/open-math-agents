import Mathlib

/-!
# Generalized Moore Spectra M(1,4): Split Precomposition, Cell Degrees, and Duality

Source: https://mathoverflow.net/q/509801 (question body).

The question discusses the generalized Moore spectra `M(1) = S/(2)` and
`M(1, 4) = S/(2, v_1^4)` at prime `p = 2`, a `v_2^{32}`-self map, and the
split surjection `i^* : Map(M(1, 4), M(1, 4)) -> Map(M(1), M(1, 4))` along the
bottom-cell inclusion `i : M(1) ↪ M(1, 4)` (phrased via Spanier-Whitehead duals).

We formalize the exact algebraic and chromatic degree-arithmetic components:
1. Split surjectivity of precomposition (algebraic model of `i^*`): for any
   commutative ring `R`, modules `A, B, C`, and `R`-linear maps `i : A →ₗ[R] B`,
   `r : B →ₗ[R] A` with `r.comp i = id`, precomposition
   `i^* : (B →ₗ[R] C) →ₗ[R] (A →ₗ[R] C)` is a split surjection with linear
   section `s(φ) = φ.comp r` (and `i^*` splits `(B →ₗ[R] C) ≃ₗ[R] (A →ₗ[R] C) × ker i^*`).
2. Surjectivity characterization over a field `K`: for finite/arbitrary vector
   spaces over a field `K` with a nontrivial target `C`, `i^* : (B →ₗ[K] C) →
   (A →ₗ[K] C)` is surjective iff `i : A →ₗ[K] B` is injective.
3. Exact chromatic degree arithmetic at prime `p = 2`: `|v_1| = 2(p - 1) = 2`,
   `|v_1^4| = 8`, `M(1, 4)` has its four cells in degrees `[0, 1, 9, 10]`,
   `|v_2| = 2(p^2 - 1) = 6`, and `|v_2^{32}| = 192`.
4. Mod-2 differential vanishing on `M(1)`: multiplication by `2` on `ℤ` is
   injective with quotient `ZMod 2` (so `H_0 = ZMod 2, H_1 = 0`), while after
   reducing mod `2` multiplication by `(2 : ZMod 2)` vanishes identically.

Not stated: stable homotopy category spectra, `Map(M(1, 4), M(1, 4))`,
Adams-Novikov spectral sequences, and existence of the `v_2^{32}` self-map,
which are not currently in Mathlib.

Credit: @yhay81
-/

namespace OMA.S_mo_509801

universe u v w z

/-- Chromatic generator degree `|v_n| = 2 (p^n - 1)` at prime `p`. -/
def vnDeg (p n : ℕ) : ℕ :=
  2 * (p ^ n - 1)

/-- Precomposition `R`-linear map `φ ↦ φ.comp f` on `Hom_R(-, C)`. -/
def precomp {R : Type u} [CommRing R]
    {A : Type v} {B : Type w} (C : Type z)
    [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C]
    (f : A →ₗ[R] B) : (B →ₗ[R] C) →ₗ[R] (A →ₗ[R] C) where
  toFun φ := φ.comp f
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

theorem main : (∀ (R : Type u) (A : Type v) (B : Type w) (C : Type z) [CommRing R] [AddCommGroup A] [Module R A] [AddCommGroup B] [Module R B] [AddCommGroup C] [Module R C] (i : A →ₗ[R] B) (r : B →ₗ[R] A), r.comp i = LinearMap.id → (precomp C i).comp (precomp C r) = LinearMap.id ∧ Function.Surjective (precomp C i)) ∧ (∀ (K : Type u) (A : Type v) (B : Type w) (C : Type z) [Field K] [AddCommGroup A] [Module K A] [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C], Nontrivial C → ∀ i : A →ₗ[K] B, Function.Surjective (precomp C i) ↔ Function.Injective i) ∧ (vnDeg 2 1 = 2 ∧ 4 * vnDeg 2 1 = 8 ∧ vnDeg 2 2 = 6 ∧ 32 * vnDeg 2 2 = 192 ∧ (0 : ℕ) + 1 = 1 ∧ (4 * vnDeg 2 1 + 1) = 9 ∧ (4 * vnDeg 2 1 + 2) = 10) ∧ (Function.Injective (fun x : ℤ => (2 : ℤ) * x) ∧ (∀ x : ZMod 2, (2 : ZMod 2) * x = 0)) := by sorry

end OMA.S_mo_509801
