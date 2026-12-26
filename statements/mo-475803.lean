import Mathlib

/-!
# Weil / Koszul-de Rham Algebra Acyclicity and Differential Complexes (MO 475803)

Source: https://mathoverflow.net/q/475803
Claims live in Question body and Comment C[0]:
- Question notes that `H^0(Ω^1(-; g); Ω^q)` equals the degree-`q` component of the Weil algebra
  `W(g)` of a Lie algebra `g`, equipped with the de Rham differential
  `d : H^0(..., Ω^q) → H^0(..., Ω^{q+1})`.

Conventions mapped to Mathlib:
- Over any commutative ring `R : Type u`, model the 1-generator Weil / Koszul-de Rham algebra
  `W₁(R) = R[c, θ] / (θ²)` (`deg c = 2`, `deg θ = 1`) as `Polynomial R × Polynomial R`, where
  `(f, g)` represents `f(c) + θ g(c)`.
- Multiplication is `(f₁, g₁) * (f₂, g₂) = (f₁ * f₂, g₁ * f₂ + f₁ * g₂)` (so `θ² = 0`).
- Differential is `d₁ (f, g) = (Polynomial.X * g, 0)` (so `d₁(c) = 0`, `d₁(θ) = c`).
- Augmentation is `ε₁ (f, g) = f.coeff 0`, inclusion is `ι₁ r = (Polynomial.C r, 0)`, and
  contracting homotopy is `h₁ (f, g) = (0, f.divX)`.
- We prove:
  1. **DG-algebra laws on `W₁(R)`**: `d₁` is `R`-linear, `d₁ (d₁ p) = 0`, `d₁` satisfies the
     graded Leibniz rule on homogeneous even elements `(f₁, 0)` and odd elements `(0, g₁)`, and
     `d₁` raises degree by `1` (`deg(c^m) = 2m`, `deg(θ c^m) = 2m + 1`).
  2. **Acyclicity of `W₁(R)`**: `d₁ (h₁ p) + h₁ (d₁ p) = p - ι₁ (ε₁ p)` for all `p`, `ε₁ ∘ ι₁ = id`,
     `ε₁ ∘ d₁ = 0`, and `d₁ ∘ ι₁ = 0`. Consequently, every cocycle `p` (`d₁ p = 0`) with `ε₁ p = 0`
     is a coboundary (`∃ q, d₁ q = p`), so `H^0(W₁(R)) ≃ R` and `H^q(W₁(R)) = 0` for all `q ≥ 1`.
  3. **Tensor-product acyclicity (for multi-generator Weil algebras `W(g) = W₁(R)^{⊗ n}`)**:
     for any two `ℤ/2`-graded augmented cochain complexes `(C, dC, εC, ιC, hC)` and
     `(D, dD, εD, ιD, hD)` over `R` satisfying `d h + h d = id - ι ∘ ε` with odd `d, h` and even
     `ι ∘ ε`, the graded tensor product complex on `TensorProduct R C D` satisfies `d² = 0` and
     `d H + H d = id - (ιC ∘ εC) ⊗ (ιD ∘ εD)`, so every reduced cocycle is a coboundary!

What is not stated: the derived mapping space `ℝMap(Ω¹(-; g), Ω^q[i])` in the local projective
model structure on simplicial presheaves over Cartesian spaces, the Chevalley-Eilenberg term for
non-abelian `g`, or the higher cohomology groups `H^i` for `i > 0`.

Credit: @yhay81
-/

universe u v w

namespace OMA.S_mo_475803

/-- Underlying carrier of the 1-generator Weil algebra `R[c, θ] / (θ²)`. -/
abbrev Weil1 (R : Type u) [CommRing R] : Type u := Polynomial R × Polynomial R

/-- Graded multiplication `(f₁ + θ g₁)(f₂ + θ g₂) = f₁ f₂ + θ (g₁ f₂ + f₁ g₂)`. -/
noncomputable def w1Mul {R : Type u} [CommRing R] (p q : Weil1 R) : Weil1 R :=
  (p.1 * q.1, p.2 * q.1 + p.1 * q.2)

/-- Koszul-de Rham differential `d(f + θ g) = c g`. -/
noncomputable def w1Diff {R : Type u} [CommRing R] : Weil1 R →ₗ[R] Weil1 R where
  toFun p := (Polynomial.X * p.2, 0)
  map_add' p q := Prod.ext (mul_add _ _ _) (add_zero 0).symm
  map_smul' r p := Prod.ext (by simp) (by simp)

/-- Augmentation `ε(f + θ g) = f(0)`. -/
noncomputable def w1Aug {R : Type u} [CommRing R] : Weil1 R →ₗ[R] R where
  toFun p := p.1.coeff 0
  map_add' p q := Polynomial.coeff_add p.1 q.1 0
  map_smul' r p := Polynomial.coeff_smul r p.1 0

/-- Inclusion `ι(r) = (C r, 0)`. -/
noncomputable def w1Inc {R : Type u} [CommRing R] : R →ₗ[R] Weil1 R where
  toFun r := (Polynomial.C r, 0)
  map_add' r s := Prod.ext (Polynomial.C_add) (add_zero 0).symm
  map_smul' r s := Prod.ext (by simp [Polynomial.smul_eq_C_mul]) (by simp)

/-- Contracting homotopy `h(f + θ g) = θ * (f - f(0)) / c`. -/
noncomputable def w1Hom {R : Type u} [CommRing R] : Weil1 R →ₗ[R] Weil1 R where
  toFun p := (0, p.1.divX)
  map_add' p q := Prod.ext (add_zero 0).symm Polynomial.divX_add
  map_smul' r p := Prod.ext (by simp) (by
    ext n
    simp [Polynomial.coeff_divX, Polynomial.coeff_smul])

/-- A `ℤ/2`-graded augmented cochain complex with contracting homotopy over `R`. -/
structure AugContractible (R : Type u) [CommRing R] (C : Type v)
    [AddCommGroup C] [Module R C] where
  parity : C →ₗ[R] C
  d : C →ₗ[R] C
  h : C →ₗ[R] C
  aug : C →ₗ[R] R
  inc : R →ₗ[R] C
  d_sq : ∀ x, d (d x) = 0
  parity_sq : ∀ x, parity (parity x) = x
  parity_d : ∀ x, parity (d x) = -d (parity x)
  parity_h : ∀ x, parity (h x) = -h (parity x)
  parity_inc : ∀ r, parity (inc r) = inc r
  aug_parity : ∀ x, aug (parity x) = aug x
  aug_inc : ∀ r, aug (inc r) = r
  aug_d : ∀ x, aug (d x) = 0
  d_inc : ∀ r, d (inc r) = 0
  htpy : ∀ x, d (h x) + h (d x) = x - inc (aug x)

/-- Graded Leibniz rule, `d² = 0`, contracting homotopy and acyclicity of `W₁(R)`, degree-1 shift,
and tensor-product acyclicity for augmented contractible cochain complexes over any `CommRing R`. -/
theorem main : (∀ (R : Type u) [CommRing R] (p : Weil1 R) (f₁ g₁ f₂ g₂ : Polynomial R) (r : R) (m : ℕ), w1Diff (w1Diff p) = 0 ∧ w1Diff (w1Mul (f₁, 0) (f₂, g₂)) = w1Mul (w1Diff (f₁, 0)) (f₂, g₂) + w1Mul (f₁, 0) (w1Diff (f₂, g₂)) ∧ w1Diff (w1Mul (0, g₁) (f₂, g₂)) = w1Mul (w1Diff (0, g₁)) (f₂, g₂) - w1Mul (0, g₁) (w1Diff (f₂, g₂)) ∧ w1Diff (w1Hom p) + w1Hom (w1Diff p) = p - w1Inc (w1Aug p) ∧ w1Aug (w1Inc r) = r ∧ w1Aug (w1Diff p) = 0 ∧ w1Diff (w1Inc r) = 0 ∧ (w1Diff p = 0 → w1Aug p = 0 → ∃ q : Weil1 R, w1Diff q = p) ∧ w1Diff ((0 : Polynomial R), Polynomial.X ^ m) = (Polynomial.X ^ (m + 1), (0 : Polynomial R))) ∧ (∀ (R : Type u) [CommRing R] (C : Type v) [AddCommGroup C] [Module R C] (D : Type w) [AddCommGroup D] [Module R D] (c : AugContractible R C) (e : AugContractible R D), ∃ (dCD hCD : TensorProduct R C D →ₗ[R] TensorProduct R C D), (∀ t, dCD (dCD t) = 0) ∧ (∀ t, dCD (hCD t) + hCD (dCD t) = t - (TensorProduct.lift (LinearMap.mk₂ R (fun x y => TensorProduct.tmul R (c.inc (c.aug x)) (e.inc (e.aug y))) (by intro x₁ x₂ y; simp [TensorProduct.add_tmul]) (by intro r x y; rw [map_smul, smul_eq_mul, ← smul_eq_mul, map_smul, TensorProduct.smul_tmul']) (by intro x y₁ y₂; simp [TensorProduct.tmul_add]) (by intro r x y; rw [map_smul, smul_eq_mul, ← smul_eq_mul, map_smul, TensorProduct.tmul_smul]))) t)) := by sorry

end OMA.S_mo_475803
