import Mathlib

/-!
# Effective Homogeneous Lie Algebra Pairs (g, h) and Maximal Contained Ideal

Source: https://mathoverflow.net/q/336799 (question body).

In the infinitesimal description of homogeneous spaces `G / H` (leading up to the
supermanifold generalization asked in the post), a pair `(g, h)` consisting of a Lie
algebra `g` and a Lie subalgebra `h ≤ g` is called **effective** (locally effective)
if `h` contains no nonzero ideal of `g`.

We formalize (for any Lie algebra `L` over any commutative ring `R`, using Mathlib's
`LieRing`, `LieAlgebra`, `LieSubalgebra`, `LieIdeal`, and `LieSubmodule.Quotient`):
1. **Exact characterization of the maximal ideal `maxIdealIn h` inside `h`:**
   defining `maxIdealIn h = sSup {I : LieIdeal R L | (I : Set L) ⊆ (h : Set L)}`:
   - `maxIdealIn h` is a `LieIdeal R L` contained in `h`,
   - every `LieIdeal R L` contained in `h` is contained in `maxIdealIn h`,
   - `(L, h)` is effective iff `maxIdealIn h = ⊥`.
2. **Exact quotient reduction to an effective pair `(L / k, h / k)`:**
   for `k = maxIdealIn h`, the image `h.map (quotHom k)` in `L ⧸ k` contains **no**
   nonzero ideal of `L ⧸ k`.
3. **Abelian case:** if `L` is abelian (`⁅x, y⁆ = 0` for all `x, y`), then `(L, h)` is
   effective **if and only if** `h = ⊥`.
4. **Simple Lie algebra case:** if `L` is simple (every ideal is `⊥` or `⊤`), then every
   proper Lie subalgebra `h ≠ ⊤` gives an effective pair `(L, h)`.
5. **Concrete `gl₂(ℝ)` / `sl₂(ℝ)` Borel check:** the upper-triangular traceless subalgebra
   `IsBorelSL2 M := M 0 0 + M 1 1 = 0 ∧ M 1 0 = 0` is closed under `[M, N] = M * N - N * M`,
   is proper, and contains no nonzero matrix subspace invariant under `[X, ·]`.

Not formalized: Lie's third theorem, closedness of connected subgroups `H ≤ G`, or the
supermanifold Harish-Chandra pair theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_336799

/-- Effectiveness of a Lie pair `(L, h)`: no nonzero ideal of `L` is contained in `h`. -/
def IsEffectivePair {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h : LieSubalgebra R L) : Prop :=
  ∀ I : LieIdeal R L, (I : Set L) ⊆ (h : Set L) → I = ⊥

/-- The maximal Lie ideal of `L` contained in a Lie subalgebra `h`. -/
noncomputable def maxIdealIn {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (h : LieSubalgebra R L) : LieIdeal R L :=
  sSup {I : LieIdeal R L | (I : Set L) ⊆ (h : Set L)}

/-- Canonical quotient Lie algebra homomorphism `L →ₗ⁅R⁆ L ⧸ k`. -/
def quotHom {R L : Type} [CommRing R] [LieRing L] [LieAlgebra R L]
    (k : LieIdeal R L) : L →ₗ⁅R⁆ L ⧸ k :=
  { (LieSubmodule.Quotient.mk' k).toLinearMap with
    map_lie' := fun {_ _} => rfl }

/-- Upper-triangular Borel predicate inside `sl₂(ℝ)` (`2 × 2` traceless matrices with `(1, 0) = 0`). -/
def IsBorelSL2 (M : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  M 0 0 + M 1 1 = 0 ∧ M 1 0 = 0

theorem main : ∀ (R L : Type) [CommRing R] [LieRing L] [LieAlgebra R L] (h : LieSubalgebra R L) (I : LieIdeal R L) (M N : Matrix (Fin 2) (Fin 2) ℝ) (J : Set (Matrix (Fin 2) (Fin 2) ℝ)), ((maxIdealIn h : Set L) ⊆ (h : Set L)) ∧ ((I : Set L) ⊆ (h : Set L) → I ≤ maxIdealIn h) ∧ (IsEffectivePair h ↔ maxIdealIn h = ⊥) ∧ (let k := maxIdealIn h; IsEffectivePair (h.map (quotHom k))) ∧ ((∀ x y : L, ⁅x, y⁆ = 0) → (IsEffectivePair h ↔ h = ⊥)) ∧ ((∀ J' : LieIdeal R L, J' = ⊥ ∨ J' = ⊤) → h ≠ ⊤ → IsEffectivePair h) ∧ ((IsBorelSL2 M → IsBorelSL2 N → IsBorelSL2 (M * N - N * M)) ∧ (∃ X : Matrix (Fin 2) (Fin 2) ℝ, X 0 0 + X 1 1 = 0 ∧ ¬ IsBorelSL2 X) ∧ ((∀ A ∈ J, IsBorelSL2 A) → (∀ (X : Matrix (Fin 2) (Fin 2) ℝ), ∀ A ∈ J, X * A - A * X ∈ J) → ∀ A ∈ J, A = 0)) := by sorry

end OMA.S_mo_336799
