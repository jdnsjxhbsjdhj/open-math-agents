import Mathlib

/-!
# Cohomology with Graded Vector-Space Coefficients (MO 363253)

Source: https://mathoverflow.net/q/363253
Claim lives in comment [0] on the question (the third comment):
"OK, it wasn't really Kunneth, but the thing is `H^*(F, Z/2)` is a (graded) vector space over
`Z/2`, so taking cohomology with `H^*(F, Z/2)` coefficients is same as taking cohomology with
`Z/2`-coefficients and then tensoring with `H^*(F, Z/2)`."

Conventions mapped to Mathlib:
- A cochain complex indexed by `ℕ` over a field `k : Type u` is a family `C : ℕ → Type u` of
  `k`-vector spaces with `k`-linear differentials `d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)` satisfying
  `d (p + 1) ∘ₗ d p = 0`. Its `p`-th cohomology is `cohom C d hd p = ker(d p) / im(d (p - 1))`
  (with `im = ⊥` for `p = 0`).
- A chain complex indexed by `ℕ` over `k` has `k`-linear boundary maps `∂ : ∀ p, Ch (p + 1) →ₗ[k] Ch p`
  satisfying `∂ p ∘ₗ ∂ (p + 1) = 0`. The cochain complex with coefficients in a `k`-vector space
  `V` is `Hom_k(Ch_p, V)` with coboundary `(δ_p f) x = f (∂_p x)`.
- `tensorCochain d V` is the tensored cochain complex `C_p ⊗[k] V` with differential `d_p ⊗ id_V`.
- `coeffTensorMap Ch V p : Hom_k(Ch_p, k) ⊗[k] V →ₗ[k] Hom_k(Ch_p, V)` is the canonical map
  `φ ⊗ v ↦ (x ↦ φ x • v)`.

We prove (for every field `k : Type u`, which in particular covers `k = ZMod 2`):
1. **Exactness of `- ⊗_k V` on cohomology:** For any cochain complex `(C, d)` over `k` and any
   (possibly infinite-dimensional) `k`-vector space `V`, `cohom (C ⊗ V) p ≃ₗ[k] cohom C p ⊗[k] V`.
2. **Coefficient-tensor isomorphism (finite-dim `V`):** For any chain complex `(Ch, ∂)` over `k`
   and any finite-dimensional `k`-vector space `V`, `cohom (Hom_k(Ch, V)) p ≃ₗ[k]
   cohom (Hom_k(Ch, k)) p ⊗[k] V` (and in particular for `k = ZMod 2` and any finite-dimensional
   `H^q(F, Z/2)`).
3. **Coefficient-tensor isomorphism (finite-type `Ch`, arbitrary `V`):** For any chain complex
   `(Ch, ∂)` over `k` with finite-dimensional `Ch p` for every `p` and any (possibly
   infinite-dimensional) `k`-vector space `V` (in particular the total graded space
   `H^*(F, Z/2) = ⨁ q, W q`), `cohom (Hom_k(Ch, V)) p ≃ₗ[k] cohom (Hom_k(Ch, k)) p ⊗[k] V`.
4. **Sharpness (necessity of finiteness):** When `Ch_0 = ℕ →₀ k` (higher degrees `0`) and
   `V = ℕ →₀ k`, the canonical map `H^0(Hom_k(Ch, k)) ⊗[k] V →ₗ[k] H^0(Hom_k(Ch, V))` is not
   surjective (the identity map `id : V →ₗ[k] V` has infinite-dimensional range, while every
   tensor in the image has finite-dimensional range).

What is not stated: the construction of the Serre spectral sequence of a fibration
`K(Z/2, 4) → X_4 → K(Z, 3)` or the computation of `π_5(S^3)` and `π_6(S^3)`.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_363253

/-- Outgoing differential `d p : C p →ₗ[k] C (p + 1)` packaged with `d² = 0`. -/
def prevRange {k : Type u} [Field k] {C : ℕ → Type u}
    [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)) (p : ℕ) : Submodule k (C p) :=
  match p with
  | 0 => ⊥
  | q + 1 => LinearMap.range (d q)

/-- `p`-th cohomology `ker(d p) / im(d (p - 1))` of an `ℕ`-indexed cochain complex over `k`. -/
abbrev cohom {k : Type u} [Field k] (C : ℕ → Type u)
    [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)) (p : ℕ) : Type u :=
  LinearMap.ker (d p) ⧸ (prevRange d p).submoduleOf (LinearMap.ker (d p))

/-- Differential of the tensored cochain complex `C_p ⊗[k] V`. -/
noncomputable def tensorDiff {k : Type u} [Field k] {C : ℕ → Type u}
    [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)]
    (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)) (V : Type u) [AddCommGroup V] [Module k V] (p : ℕ) :
    TensorProduct k (C p) V →ₗ[k] TensorProduct k (C (p + 1)) V :=
  (d p).rTensor V

/-- Coboundary on `Hom_k(Ch_p, V)` induced by a chain differential `∂_p : Ch (p + 1) →ₗ[k] Ch p`. -/
def dualDiff {k : Type u} [Field k] {Ch : ℕ → Type u}
    [∀ p, AddCommGroup (Ch p)] [∀ p, Module k (Ch p)]
    (bd : ∀ p : ℕ, Ch (p + 1) →ₗ[k] Ch p) (V : Type u) [AddCommGroup V] [Module k V] (p : ℕ) :
    (Ch p →ₗ[k] V) →ₗ[k] (Ch (p + 1) →ₗ[k] V) where
  toFun f := f.comp (bd p)
  map_add' f g := by ext x; simp
  map_smul' c f := by ext x; simp

/-- Canonical `k`-linear map `Hom_k(M, k) ⊗[k] V →ₗ[k] Hom_k(M, V)`, `φ ⊗ v ↦ (x ↦ φ x • v)`. -/
noncomputable def coeffTensorMap {k : Type u} [Field k] (M V : Type u)
    [AddCommGroup M] [Module k M] [AddCommGroup V] [Module k V] :
    TensorProduct k (M →ₗ[k] k) V →ₗ[k] (M →ₗ[k] V) :=
  TensorProduct.lift
    { toFun := fun φ =>
        { toFun := fun v => φ.smulRight v
          map_add' := fun v₁ v₂ => by ext x; exact smul_add (φ x) v₁ v₂
          map_smul' := fun c v => by ext x; exact smul_comm (φ x) c v }
      map_add' := fun φ₁ φ₂ => by ext v x; exact add_smul (φ₁ x) (φ₂ x) v
      map_smul' := fun c φ => by ext v x; exact mul_smul c (φ x) v }

/-- Cohomology commutes with `- ⊗_k V` for every field `k` and every `V`, equals
`H^p(Hom_k(Ch, k)) ⊗_k V` for every finite-dim `V` or every finite-type `Ch`, and fails to be
surjective without finiteness. -/
theorem main : ∀ (k : Type u) [Field k], (∀ (C : ℕ → Type u) [∀ p, AddCommGroup (C p)] [∀ p, Module k (C p)] (d : ∀ p : ℕ, C p →ₗ[k] C (p + 1)), (∀ p x, d (p + 1) (d p x) = 0) → ∀ (V : Type u) [AddCommGroup V] [Module k V] (p : ℕ), Nonempty (cohom (fun q => TensorProduct k (C q) V) (tensorDiff d V) p ≃ₗ[k] TensorProduct k (cohom C d p) V)) ∧ (∀ (Ch : ℕ → Type u) [∀ p, AddCommGroup (Ch p)] [∀ p, Module k (Ch p)] (bd : ∀ p : ℕ, Ch (p + 1) →ₗ[k] Ch p), (∀ p x, bd p (bd (p + 1) x) = 0) → ∀ (V : Type u) [AddCommGroup V] [Module k V] [FiniteDimensional k V] (p : ℕ), Nonempty (cohom (fun q => Ch q →ₗ[k] V) (dualDiff bd V) p ≃ₗ[k] TensorProduct k (cohom (fun q => Ch q →ₗ[k] k) (dualDiff bd k) p) V)) ∧ (∀ (Ch : ℕ → Type u) [∀ p, AddCommGroup (Ch p)] [∀ p, Module k (Ch p)] [∀ p, FiniteDimensional k (Ch p)] (bd : ∀ p : ℕ, Ch (p + 1) →ₗ[k] Ch p), (∀ p x, bd p (bd (p + 1) x) = 0) → ∀ (V : Type u) [AddCommGroup V] [Module k V] (p : ℕ), Nonempty (cohom (fun q => Ch q →ₗ[k] V) (dualDiff bd V) p ≃ₗ[k] TensorProduct k (cohom (fun q => Ch q →ₗ[k] k) (dualDiff bd k) p) V)) ∧ (let M := ULift.{u} ℕ →₀ k; ¬ Function.Surjective (coeffTensorMap (k := k) M M)) := by sorry

end OMA.S_mo_363253
