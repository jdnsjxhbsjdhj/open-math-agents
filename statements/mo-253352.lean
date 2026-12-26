import Mathlib

/-!
# Flag-Variety Filtration of `Λ² V`, Fiberwise Čech Cohomology, and Non-Splitting on `ℙ²`

Source: https://mathoverflow.net/questions/253352

This file formalizes the exact linear-algebraic and Čech-cohomological solution
proposed in the comments on MathOverflow 253352 for the case `λ = (1, 0)`, `a = 1`
(`V` a 3-dimensional vector space over an arbitrary field `k`, `π : Fl(V) → ℙ(V)`,
tautological flag `L ⊂ H ⊂ V`):
1. **Canonical flag filtration of `Λ² V` (comment `[1]`):**
   For any `3`-dimensional `k`-vector space `V` and any flag `L ≤ H ≤ V` with
   `finrank k L = 1` and `finrank k H = 2`:
   - There exists a unique `k`-linear map `φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H)`
     satisfying `φ (ιMulti ![h.1, v]) = h ⊗ₜ (mk v)` for all `h : H` and `v : V`.
   - `φ` fits into the short exact sequence
     `0 → ⋀[k]^2 H →[ext2Incl H] ⋀[k]^2 V →[φ] H ⊗[k] (V ⧸ H) → 0`
     (injectivity of `ext2Incl H`, `ker φ = range (ext2Incl H)`, surjectivity of `φ`).
   - There is a unique `k`-linear isomorphism `ψ : (H ⧸ L) ⊗[k] (V ⧸ H) ≃ₗ[k] ⋀[k]^2 (V ⧸ L)`
     sending `(mk h) ⊗ₜ (mk v) ↦ ιMulti ![mk h, mk v]`, and the canonical short exact
     sequences
     `0 → L ⊗[k] (V ⧸ H) →[ιL] H ⊗[k] (V ⧸ H) →[πQ] (H ⧸ L) ⊗[k] (V ⧸ H) → 0`
     and
     `0 → L ⊗[k] (V ⧸ L) →[ιV] ⋀[k]^2 V →[ext2Proj L] ⋀[k]^2 (V ⧸ L) → 0`
     commute via `φ`, `id_L ⊗ proj`, and `ψ`.
   - Moreover, `finrank k (⋀[k]^2 H) = 1`, `finrank k (V ⧸ H) = 1`, `finrank k (H ⧸ L) = 1`,
     and `finrank k (⋀[k]^2 (V ⧸ L)) = 1`.
2. **Fiberwise Čech cohomology on `ℙ¹`:**
   Using the standard 2-chart affine cover of `ℙ¹` (`U₀ ≅ Spec k[t]`, `U₁ ≅ Spec k[s]`,
   overlap `k[t, t⁻¹]` with `s = t⁻¹`), define `H0P1 k d` and `H1P1 k d` for every `d : ℤ`,
   and prove:
   - `Subsingleton (H0P1 k (-1))` and `Subsingleton (H1P1 k (-1))` (kernel `⋀[k]^2 H ≅ L ⊗ 𝒪(-1)`
     has vanishing `H⁰` and `H¹` on each fiber),
   - `H0P1 k 0 ≃ₗ[k] k` and `Subsingleton (H1P1 k 0)`,
   - `H0P1 k 1 ≃ₗ[k] (k × k)` and `Subsingleton (H1P1 k 1)`,
   - `H1P1 k (-2) ≃ₗ[k] k` (matching `H¹(ℙ¹, (H/L)^⊗2) ≅ k`).
3. **Global non-splitting on `ℙ²` (comment `[0]`):**
   Using the standard 3-chart affine cover of `ℙ²` (`U₀, U₁, U₂ ≅ Spec k[u, v]`), define
   `H0P2 k d` for every `d : ℤ`, prove `Subsingleton (H0P2 k (-1))`, `H0P2 k 1 ≃ₗ[k] (Fin 3 → k)`,
   and deduce that no bundle map `s : Fin 3 → H0P2 k (-1)` splits the Euler surjection
   `Λ² V ⊗ 𝒪 → 𝒪(1)` (i.e., `∑ i, (s i).1 * (coord i).1 ≠ (1, 1, 1)`).

Conventions:
- Uses `ExteriorPower`, `TensorProduct`, `Submodule`, `Polynomial`, `MvPolynomial`,
  `Finsupp`, and `Module.finrank` from Mathlib.

What is not stated:
- General relative Borel-Weil-Bott formulas for arbitrary Schur functors `𝕊_λ(H) ⊗ (ℂ^n/H)^⊗a`
  and `n ≥ 3`, and scheme-theoretic derived pushforward functors `R^i π_*` on `Fl(V)`
  are not formalized here.

Credit: @yhay81
-/

namespace OMA.S_mo_253352

universe u

open scoped TensorProduct

/-- Inclusion `⋀[k]^2 H →ₗ[k] ⋀[k]^2 V` induced by `H.subtype`. -/
noncomputable def ext2Incl {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (H : Submodule k V) : ⋀[k]^2 H →ₗ[k] ⋀[k]^2 V :=
  exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.ιMulti k 2).compLinearMap H.subtype)

/-- Quotient projection `⋀[k]^2 V →ₗ[k] ⋀[k]^2 (V ⧸ L)` induced by `L.mkQ`. -/
noncomputable def ext2Proj {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    (L : Submodule k V) : ⋀[k]^2 V →ₗ[k] ⋀[k]^2 (V ⧸ L) :=
  exteriorPower.alternatingMapLinearEquiv
    ((exteriorPower.ιMulti k 2).compLinearMap L.mkQ)

/-- Quotient map `V ⧸ L →ₗ[k] V ⧸ H` for `L ≤ H`. -/
def quotProj {k V : Type u} [Field k] [AddCommGroup V] [Module k V]
    {L H : Submodule k V} (hLH : L ≤ H) : (V ⧸ L) →ₗ[k] (V ⧸ H) :=
  Submodule.mapQ L H LinearMap.id hLH

/-- Global sections `H⁰(ℙ¹, 𝒪(d))` in the standard 2-chart Čech cover (`U₀ = k[t]`, `U₁ = k[s]`, `s = t⁻¹`). -/
def H0P1 (k : Type u) [Field k] (d : ℤ) : Submodule k (Polynomial k × Polynomial k) where
  carrier := { pq | (∀ i : ℕ, pq.1.coeff i = if (i : ℤ) ≤ d then pq.2.coeff (d - i).toNat else 0) ∧
                    (∀ j : ℕ, d < (j : ℤ) → pq.2.coeff j = 0) }
  add_mem' := fun {a b} ha hb =>
    ⟨fun i => by
      have ha1 := ha.1 i; have hb1 := hb.1 i
      change a.1.coeff i + b.1.coeff i = _
      rw [ha1, hb1]; split_ifs <;> simp,
     fun j hj => by change a.2.coeff j + b.2.coeff j = 0; rw [ha.2 j hj, hb.2 j hj, add_zero]⟩
  zero_mem' := ⟨fun i => by split_ifs <;> simp, fun _ _ => rfl⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun i => by
      change c * a.1.coeff i = _
      rw [ha.1 i]; split_ifs <;> simp,
     fun j hj => by change c * a.2.coeff j = 0; rw [ha.2 j hj, mul_zero]⟩

/-- Coboundary subspace `k[t] + t^d k[t⁻¹] ⊆ k[t, t⁻¹]` (represented on `ℤ →₀ k`). -/
def B1P1 (k : Type u) [Field k] (d : ℤ) : Submodule k (ℤ →₀ k) where
  carrier := { f | ∀ m : ℤ, m < 0 → d < m → f m = 0 }
  add_mem' := fun {a b} ha hb m hm1 hm2 => by
    change a m + b m = 0; rw [ha m hm1 hm2, hb m hm1 hm2, add_zero]
  zero_mem' := fun _ _ _ => rfl
  smul_mem' := fun c {a} ha m hm1 hm2 => by
    change c * a m = 0; rw [ha m hm1 hm2, mul_zero]

/-- First Čech cohomology `H¹(ℙ¹, 𝒪(d)) = k[t, t⁻¹] ⧸ (k[t] + t^d k[t⁻¹])`. -/
abbrev H1P1 (k : Type u) [Field k] (d : ℤ) : Type u := (ℤ →₀ k) ⧸ B1P1 k d

/-- Global sections `H⁰(ℙ², 𝒪(d))` in the standard 3-chart Čech cover (`U₀, U₁, U₂ ≅ k[u, v]`). -/
def H0P2 (k : Type u) [Field k] (d : ℤ) :
    Submodule k (MvPolynomial (Fin 2) k × MvPolynomial (Fin 2) k × MvPolynomial (Fin 2) k) where
  carrier := { t |
    (∀ e : Fin 2 →₀ ℕ, d < ((e 0 + e 1 : ℕ) : ℤ) → MvPolynomial.coeff e t.1 = 0) ∧
    (∀ e : Fin 2 →₀ ℕ, MvPolynomial.coeff e t.2.1 =
      if ((e 0 + e 1 : ℕ) : ℤ) ≤ d then
        MvPolynomial.coeff (Finsupp.single 0 (d - e 0 - e 1).toNat + Finsupp.single 1 (e 1)) t.1
      else 0) ∧
    (∀ e : Fin 2 →₀ ℕ, MvPolynomial.coeff e t.2.2 =
      if ((e 0 + e 1 : ℕ) : ℤ) ≤ d then
        MvPolynomial.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (d - e 0 - e 1).toNat) t.1
      else 0) }
  add_mem' := fun {a b} ha hb =>
    ⟨fun e he => by
      change MvPolynomial.coeff e (a.1 + b.1) = 0
      rw [MvPolynomial.coeff_add, ha.1 e he, hb.1 e he, add_zero],
     fun e => by
      change MvPolynomial.coeff e (a.2.1 + b.2.1) =
        if ((e 0 + e 1 : ℕ) : ℤ) ≤ d then
          MvPolynomial.coeff (Finsupp.single 0 (d - e 0 - e 1).toNat + Finsupp.single 1 (e 1)) (a.1 + b.1)
        else 0
      rw [MvPolynomial.coeff_add, ha.2.1 e, hb.2.1 e]
      split_ifs <;> simp [MvPolynomial.coeff_add],
     fun e => by
      change MvPolynomial.coeff e (a.2.2 + b.2.2) =
        if ((e 0 + e 1 : ℕ) : ℤ) ≤ d then
          MvPolynomial.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (d - e 0 - e 1).toNat) (a.1 + b.1)
        else 0
      rw [MvPolynomial.coeff_add, ha.2.2 e, hb.2.2 e]
      split_ifs <;> simp [MvPolynomial.coeff_add]⟩
  zero_mem' := ⟨fun _ _ => rfl, fun _ => by split_ifs <;> rfl, fun _ => by split_ifs <;> rfl⟩
  smul_mem' := fun c {a} ha =>
    ⟨fun e he => by
      change MvPolynomial.coeff e (c • a.1) = 0
      rw [MvPolynomial.coeff_smul, smul_eq_mul, ha.1 e he, mul_zero],
     fun e => by
      change MvPolynomial.coeff e (c • a.2.1) =
        if ((e 0 + e 1 : ℕ) : ℤ) ≤ d then
          MvPolynomial.coeff (Finsupp.single 0 (d - e 0 - e 1).toNat + Finsupp.single 1 (e 1)) (c • a.1)
        else 0
      rw [MvPolynomial.coeff_smul, smul_eq_mul, ha.2.1 e]; split_ifs <;> simp,
     fun e => by
      change MvPolynomial.coeff e (c • a.2.2) =
        if ((e 0 + e 1 : ℕ) : ℤ) ≤ d then
          MvPolynomial.coeff (Finsupp.single 0 (e 1) + Finsupp.single 1 (d - e 0 - e 1).toNat) (c • a.1)
        else 0
      rw [MvPolynomial.coeff_smul, smul_eq_mul, ha.2.2 e]; split_ifs <;> simp⟩

/-- The three coordinate sections `X₀, X₁, X₂ ∈ H⁰(ℙ², 𝒪(1))`. -/
noncomputable def coordP2 (k : Type u) [Field k] :
    Fin 3 → MvPolynomial (Fin 2) k × MvPolynomial (Fin 2) k × MvPolynomial (Fin 2) k
  | 0 => (1, MvPolynomial.X 0, MvPolynomial.X 0)
  | 1 => (MvPolynomial.X 0, 1, MvPolynomial.X 1)
  | 2 => (MvPolynomial.X 1, MvPolynomial.X 1, 1)

/-- Canonical flag filtration of `Λ² V`, commutative `3 × 2` diagram with `0 → L → H → H/L → 0`,
fiberwise Čech cohomology of `𝒪(d)` on `ℙ¹` for `d = -2, -1, 0, 1`, and non-splitting of the
pushed-forward Euler extension `0 → L ⊗ V/L → Λ² V ⊗ 𝒪 → Λ²(V/L) → 0` on `ℙ²`. -/
theorem main : (∀ (k V : Type u) [Field k] [AddCommGroup V] [Module k V] (L H : Submodule k V), Module.finrank k V = 3 → Module.finrank k L = 1 → Module.finrank k H = 2 → ∀ (hLH : L ≤ H), (∃! φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H), ∀ (h : H) (v : V), φ (exteriorPower.ιMulti k 2 ![h.1, v]) = h ⊗ₜ[k] Submodule.Quotient.mk v) ∧ (∃ (φ : ⋀[k]^2 V →ₗ[k] H ⊗[k] (V ⧸ H)) (ιV : L ⊗[k] (V ⧸ L) →ₗ[k] ⋀[k]^2 V) (ψ : (H ⧸ L.comap H.subtype) ⊗[k] (V ⧸ H) ≃ₗ[k] ⋀[k]^2 (V ⧸ L)), (∀ (h : H) (v : V), φ (exteriorPower.ιMulti k 2 ![h.1, v]) = h ⊗ₜ[k] Submodule.Quotient.mk v) ∧ (∀ (l : L) (v : V), ιV (l ⊗ₜ[k] Submodule.Quotient.mk v) = exteriorPower.ιMulti k 2 ![l.1, v]) ∧ (∀ (h : H) (v : V), ψ (Submodule.Quotient.mk h ⊗ₜ[k] Submodule.Quotient.mk v) = exteriorPower.ιMulti k 2 ![Submodule.Quotient.mk h.1, Submodule.Quotient.mk v]) ∧ Function.Injective (ext2Incl H) ∧ Function.Surjective φ ∧ LinearMap.ker φ = LinearMap.range (ext2Incl H) ∧ Function.Injective ιV ∧ Function.Surjective (ext2Proj L) ∧ LinearMap.ker (ext2Proj L) = LinearMap.range ιV ∧ (∀ x, φ (ιV x) = TensorProduct.map (Submodule.inclusion hLH) (quotProj hLH) x) ∧ (∀ y, ψ (TensorProduct.map (L.comap H.subtype).mkQ LinearMap.id (φ y)) = ext2Proj L y) ∧ Module.finrank k (⋀[k]^2 H) = 1 ∧ Module.finrank k (V ⧸ H) = 1 ∧ Module.finrank k (H ⧸ L.comap H.subtype) = 1 ∧ Module.finrank k (⋀[k]^2 (V ⧸ L)) = 1)) ∧ (∀ (k : Type u) [Field k], Subsingleton (H0P1 k (-1)) ∧ Subsingleton (H1P1 k (-1)) ∧ Nonempty (H0P1 k 0 ≃ₗ[k] k) ∧ Subsingleton (H1P1 k 0) ∧ Nonempty (H0P1 k 1 ≃ₗ[k] (k × k)) ∧ Subsingleton (H1P1 k 1) ∧ Nonempty (H1P1 k (-2) ≃ₗ[k] k)) ∧ ∀ (k : Type u) [Field k], Subsingleton (H0P2 k (-1)) ∧ (∀ i : Fin 3, coordP2 k i ∈ H0P2 k 1) ∧ Nonempty (H0P2 k 1 ≃ₗ[k] (Fin 3 → k)) ∧ (∀ s : Fin 3 → H0P2 k (-1), (s 0).1.1 * (coordP2 k 0).1 + (s 1).1.1 * (coordP2 k 1).1 + (s 2).1.1 * (coordP2 k 2).1 ≠ 1) := by sorry

end OMA.S_mo_253352
