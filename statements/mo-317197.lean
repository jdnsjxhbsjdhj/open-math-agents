import Mathlib

/-!
# Splitting Decomposition of Generalized Bordism / Homology Groups for `B(ℤ × G₂)` and `B(ℤᵏ × G₂)`

Source: https://mathoverflow.net/questions/317197
Where the claim lives: question body (explicit example
`Ω^{Spin}_d(B(ℤ × G₂)) = Ω^{Spin}_d(BG₂) × Ω^{Spin}_{d-1}(BG₂)` for any group `G₂`, generalized
by iterating to `B(ℤᵏ × G₂)`).

Formalized here (universe-polymorphic in `u`):
1. Define a minimal `SplitHomology` package modeling a generalized homology theory `H_d` equipped
   with the product-with-circle operation `X ↦ S¹ × X` (corresponding on classifying spaces to
   `G₂ ↦ ℤ × G₂`, since `B(ℤ × G₂) ≃ S¹ × BG₂`):
   - Additive groups `H d X` for `d : ℕ`, `X : Obj`.
   - For `d = 0`, an additive equivalence `zeroEquiv : H 0 X ≃+ H 0 (mulS1 X)`.
   - For every `d : ℕ`, additive homomorphisms `incl : H (d + 1) X →+ H (d + 1) (mulS1 X)`,
     `proj : H (d + 1) (mulS1 X) →+ H (d + 1) X`, and `bdry : H (d + 1) (mulS1 X) →+ H d X`
     satisfying `proj.comp incl = id`, `Function.Surjective bdry`, and
     `∀ x, bdry x = 0 ↔ x ∈ Set.range incl` (the exact sequence of the pair `(S¹ × X, X)`
     with the left retraction induced by the projection `S¹ × X → X`).
2. Prove the **splitting isomorphism**:
   - `H (d + 1) (mulS1 X) ≃+ H (d + 1) X × H d X`, canonically given by `x ↦ (proj x, bdry x)`
     (requiring no choice of additive section for `bdry`).
3. Prove the **iterated binomial decomposition** for `B(ℤᵏ × G₂) ≃ Tᵏ × BG₂`:
   - `H d (mulS1^[k] X) ≃+ ∀ j : Fin (d + 1), Fin (k.choose j.1) → H (d - j.1) X`
     for all `k, d : ℕ` (note terms with `j > k` are automatically trivial since `k.choose j = 0`),
     proved by induction on `k` via Pascal's identity
     `(k + 1).choose (j + 1) = k.choose j + k.choose (j + 1)`.
4. Prove the **total-multiplicity identity**: `∑ j : Fin (d + 1), k.choose j.1 = 2 ^ k` when `k ≤ d`.
5. Prove **non-vacuity** by exhibiting a concrete `SplitHomology.{0} ℕ` instance where
   `mulS1 k = k + 1` and `H d k = Fin (k.choose d) → ℤ` (the integral homology `H_d(Tᵏ; ℤ)`
   of the `k`-torus `B(ℤᵏ)`).

What is not stated: construction of Spin/Pin bordism spectra, `B(G)` classifying spaces, or
Künneth decompositions for general finite/compact Lie groups `G₁, G₂`.

Credit: @yhay81
-/

namespace OMA.S_mo_317197

universe u

/-- Abstract homology theory on objects closed under `X ↦ S¹ × X` (`B(ℤ × G₂) ≃ S¹ × BG₂`). -/
structure SplitHomology (Obj : Type u) where
  H : ℕ → Obj → Type u
  instACG : ∀ d X, AddCommGroup (H d X)
  mulS1 : Obj → Obj
  zeroEquiv : ∀ X, @AddEquiv (H 0 X) (H 0 (mulS1 X)) (instACG 0 X).toAdd (instACG 0 (mulS1 X)).toAdd
  incl : ∀ d X, @AddMonoidHom (H (d + 1) X) (H (d + 1) (mulS1 X)) (instACG (d + 1) X).toAddZero (instACG (d + 1) (mulS1 X)).toAddZero
  proj : ∀ d X, @AddMonoidHom (H (d + 1) (mulS1 X)) (H (d + 1) X) (instACG (d + 1) (mulS1 X)).toAddZero (instACG (d + 1) X).toAddZero
  bdry : ∀ d X, @AddMonoidHom (H (d + 1) (mulS1 X)) (H d X) (instACG (d + 1) (mulS1 X)).toAddZero (instACG d X).toAddZero
  proj_incl : ∀ d X (a : H (d + 1) X), proj d X (incl d X a) = a
  bdry_surj : ∀ d X, Function.Surjective (bdry d X)
  exact : ∀ d X (x : H (d + 1) (mulS1 X)), bdry d X x = (instACG d X).zero ↔ ∃ a, incl d X a = x

/-- Binomial direct sum `∏_{j=0}^{d} H_{d-j}(X)^{C(k,j)}` (terms with `j > k` are trivial). -/
def BinomSum {Obj : Type u} (S : SplitHomology Obj) (k d : ℕ) (X : Obj) : Type u :=
  ∀ j : Fin (d + 1), Fin (k.choose j.1) → S.H (d - j.1) X

/-- Componentwise additive group structure on `BinomSum`. -/
instance binomSumACG {Obj : Type u} (S : SplitHomology Obj) (k d : ℕ) (X : Obj) :
    AddCommGroup (BinomSum S k d X) := by
  unfold BinomSum
  exact @Pi.addCommGroup (Fin (d + 1)) (fun j => Fin (k.choose j.1) → S.H (d - j.1) X)
    (fun j => by letI := S.instACG (d - j.1) X; infer_instance)

theorem main : (∀ (Obj : Type u) (S : SplitHomology Obj) (d : ℕ) (X : Obj), ∃ e : @AddEquiv (S.H (d + 1) (S.mulS1 X)) (S.H (d + 1) X × S.H d X) (S.instACG (d + 1) (S.mulS1 X)).toAdd (@Prod.instAdd _ _ (S.instACG (d + 1) X).toAdd (S.instACG d X).toAdd), ∀ x, e x = (S.proj d X x, S.bdry d X x)) ∧ (∀ (Obj : Type u) (S : SplitHomology Obj) (k d : ℕ) (X : Obj), Nonempty (@AddEquiv (S.H d (S.mulS1^[k] X)) (BinomSum S k d X) (S.instACG d (S.mulS1^[k] X)).toAdd (binomSumACG S k d X).toAdd)) ∧ (∀ (k d : ℕ), k ≤ d → ∑ j : Fin (d + 1), k.choose j.1 = 2 ^ k) ∧ (∃ S : SplitHomology.{0} ℕ, S.mulS1 = (· + 1) ∧ ∀ d k, S.H d k = (Fin (k.choose d) → ℤ)) := by sorry

end OMA.S_mo_317197
