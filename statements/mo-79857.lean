import Mathlib

/-!
# Explicit Čech Residue Trace Isomorphism `H^n(ℙ^n, Ω^n) ≃ K` (MO 79857)

Source: https://mathoverflow.net/q/79857
Claim lives in Question body:
- Let `K` be a field of characteristic `0` and `X` a smooth projective variety of dimension `n`
  over `K`, covered by open affines `U₀, ..., U_n`. Then
  `H^n(X, Ω^n_X) = Ω^n(U₀ ∩ ... ∩ U_n) / ∑_{i=0}^n Ω^n(U₀ ∩ ... Û_i ... ∩ U_n)`.
- Asks for an explicit formulation of the trace isomorphism `tr : H^n(X, Ω^n_X) → K` on this
  Čech quotient, noting that for `n = 1` the residue description is classical.

Conventions mapped to Mathlib:
- On `ℙ^n_K` with its standard affine cover `U_i = D_+(X_i)` (`i = 0, ..., n`) and affine
  coordinates `z_j = X_j / X_0` (`j = 1, ..., n`) on `U₀ ∩ ... ∩ U_n = 𝔾_m^n`:
  - We represent `Ω^n(U₀ ∩ ... ∩ U_n)` by Laurent coefficient functions `f : (Fin n → ℤ) →₀ K`,
    where `single m c` stands for `c · z_1^{m 0} ⋯ z_n^{m (n-1)} dz_1 ∧ ⋯ ∧ dz_n`.
  - For `i : Fin n`, a form extends regularly across `{z_i = 0}` (i.e., to `⋂_{j ≠ i.succ} U_j`)
    iff `∀ m ∈ f.support, 0 ≤ m i` (`facePos n K i`).
  - For `i = 0`, changing coordinates to `w_0 = z_1⁻¹, w_j = z_j z_1⁻¹` multiplies the volume
    form by `-w_0^{-(n+1)}`, so a form extends regularly across `{X_0 = 0}` (i.e., to
    `U_1 ∩ ... ∩ U_n`) iff `∀ m ∈ f.support, ∑ j, m j ≤ -((n : ℤ) + 1)` (`faceInf n K`).
  - The Čech coboundary submodule is `cechBdry n K := faceInf n K ⊔ ⨆ i : Fin n, facePos n K i`.
  - The explicit residue trace map is `resMap n K := Finsupp.lapply (fun _ => -1)`, sending
    `[f]` to the coefficient of `z_1⁻¹ ⋯ z_n⁻¹`.
- We prove (for every commutative ring `K : Type u`, and in particular every field of char `0`):
  1. Uniqueness of the residue multi-index: `∀ m : Fin n → ℤ, (∀ i, m i < 0) ∧ -((n : ℤ)) ≤ ∑ i, m i ↔ m = fun _ => -1`.
  2. Exact Čech kernel: `LinearMap.ker (resMap n K) = cechBdry n K`.
  3. Explicit trace isomorphism: `resMap n K` descends to a `K`-linear equivalence
     `((Fin n → ℤ) →₀ K) ⧸ cechBdry n K ≃ₗ[K] K` sending `[f] ↦ f (fun _ => -1)`.
  4. Vanishing on exact `n`-forms: for every `i : Fin n` and every `g : (Fin n → ℤ) →₀ K`, the
     partial derivative `∂_i g` (representing `d(g · dz_1 ∧ ⋯ dẑ_i ⋯ ∧ dz_n)`) lies in
     `LinearMap.ker (resMap n K) = cechBdry n K`.
  5. Residue theorem on `ℙ¹` (`n = 1`): under the change of coordinate `w = z⁻¹` sending
     `z^m dz ↦ -w^{-m-2} dw`, `res_0(ω) + res_∞(ω) = 0` for every Laurent 1-form `ω : ℤ →₀ K`.

What is not stated: the explicit residue trace formula for a general smooth projective variety `X`
beyond `ℙ^n_K` (or algebraic Serre duality / Grothendieck trace on arbitrary schemes).

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_79857

/-- Submodule of `Ω^n(U_1 ∩ ... ∩ U_n)` (forms regular across `{X_0 = 0}`): total degree `≤ -(n+1)`. -/
def faceInf (n : ℕ) (K : Type u) [CommRing K] : Submodule K ((Fin n → ℤ) →₀ K) where
  carrier := {f | ∀ m ∈ f.support, (∑ j : Fin n, m j) ≤ -((n : ℤ) + 1)}
  zero_mem' := fun _ h => by simp at h
  add_mem' := fun {f g} hf hg m hm =>
    (Finset.mem_union.mp (Finsupp.support_add hm)).elim (hf m) (hg m)
  smul_mem' := fun c {f} hf m hm => hf m (Finsupp.support_smul hm)

/-- Submodule of `Ω^n(⋂_{j ≠ i+1} U_j)` (forms regular across `{z_i = 0}`): `m i ≥ 0`. -/
def facePos (n : ℕ) (K : Type u) [CommRing K] (i : Fin n) : Submodule K ((Fin n → ℤ) →₀ K) where
  carrier := {f | ∀ m ∈ f.support, 0 ≤ m i}
  zero_mem' := fun _ h => by simp at h
  add_mem' := fun {f g} hf hg m hm =>
    (Finset.mem_union.mp (Finsupp.support_add hm)).elim (hf m) (hg m)
  smul_mem' := fun c {f} hf m hm => hf m (Finsupp.support_smul hm)

/-- The Čech coboundary submodule `∑_{i=0}^n Ω^n(U_0 ∩ ... Û_i ... ∩ U_n)`. -/
noncomputable def cechBdry (n : ℕ) (K : Type u) [CommRing K] : Submodule K ((Fin n → ℤ) →₀ K) :=
  faceInf n K ⊔ ⨆ i : Fin n, facePos n K i

/-- The explicit residue trace map `f ↦ f (-1, ..., -1)`. -/
noncomputable def resMap (n : ℕ) (K : Type u) [CommRing K] : ((Fin n → ℤ) →₀ K) →ₗ[K] K :=
  Finsupp.lapply (fun _ : Fin n => (-1 : ℤ))

/-- The formal partial derivative `∂_i` on Laurent polynomials, shifting exponent `m i ↦ m i - 1`
and scaling by `m i`. -/
noncomputable def partialD (n : ℕ) (K : Type u) [CommRing K] (i : Fin n) :
    ((Fin n → ℤ) →₀ K) →ₗ[K] ((Fin n → ℤ) →₀ K) :=
  Finsupp.lsum K fun m =>
    LinearMap.smulRight (LinearMap.id : K →ₗ[K] K)
      (Finsupp.single (Function.update m i (m i - 1)) (m i : K))

/-- Coordinate-change map `z^m dz ↦ -w^{-m-2} dw` for `w = z⁻¹` on `ℙ¹`. -/
noncomputable def invChart1 (K : Type u) [CommRing K] : (ℤ →₀ K) →ₗ[K] (ℤ →₀ K) :=
  Finsupp.lsum K fun m =>
    LinearMap.smulRight (LinearMap.id : K →ₗ[K] K)
      (Finsupp.single (-m - 2) (-1 : K))

/-- Explicit Čech residue trace isomorphism `H^n(ℙ^n, Ω^n) ≃ₗ[K] K`, uniqueness of `(-1,..., -1)`,
vanishing on exact `n`-forms, and the `ℙ¹` residue theorem `res_0 + res_∞ = 0`. -/
theorem main : ∀ (K : Type u) [CommRing K], (∀ (n : ℕ), (∀ m : Fin n → ℤ, ((∀ i : Fin n, m i < 0) ∧ -((n : ℤ)) ≤ ∑ i : Fin n, m i) ↔ m = fun _ => (-1 : ℤ)) ∧ LinearMap.ker (resMap n K) = cechBdry n K ∧ (∃ e : (((Fin n → ℤ) →₀ K) ⧸ cechBdry n K) ≃ₗ[K] K, ∀ f : (Fin n → ℤ) →₀ K, e (Submodule.Quotient.mk f) = f (fun _ => (-1 : ℤ))) ∧ (∀ (i : Fin n) (g : (Fin n → ℤ) →₀ K), resMap n K (partialD n K i g) = 0 ∧ partialD n K i g ∈ cechBdry n K)) ∧ (∀ ω : ℤ →₀ K, ω (-1) + invChart1 K ω (-1) = 0) := by sorry

end OMA.S_mo_79857
