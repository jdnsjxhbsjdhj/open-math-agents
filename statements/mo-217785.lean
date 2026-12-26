import Mathlib

/-!
# The dual curve of degree 3n - 6 from the conormal sequence of a plane curve

Source: https://mathoverflow.net/questions/217785

Let `C = V(F) ⊂ ℙ² = ℙ(V)` be a smooth complex plane projective curve of degree `n ≥ 3`.
The conormal exact sequence
  `0 → O_C(-n) → Ω_{ℙ²}|_C → ω_C = O_C(n - 3) → 0`
defines an extension class `σ ∈ H¹(C, O_C(3 - 2n))`, and the connecting homomorphism of
  `0 → O_{ℙ²}(-n) → O_{ℙ²} → O_C → 0`
maps `σ` injectively to `δ(σ) ∈ H²(ℙ², O_{ℙ²}(3 - 3n)) ≅ (S^{3n-6} V*)* ≅ S^{3n-6} V`,
corresponding to a curve `V(Φ) ⊂ ℙ²*` of degree `3n - 6` in the dual projective plane.

We formalize the Čech cohomology of `O_{ℙ²}(d)` and `O_C(d)` on the standard affine open cover
`{D(x₀), D(x₁), D(x₂)}` via homogeneous Laurent polynomials `ℂ[x₀±¹, x₁±¹, x₂±¹]`, the conormal
sequence via the Euler exact sequence, the connecting homomorphism `δ`, Serre duality, and the
apolarity differential operator `P(∂₀, ∂₁, ∂₂)`.

Our main theorem confirms that the construction has no mistake (`δ` is injective, `σ ≠ 0`,
`δ(σ) ≠ 0`, and `Φ ∈ S^{3n-6} V` is canonically well-defined and nonzero) and identifies the
curve `V(Φ) ⊂ ℙ²*` completely:
1. `Φ` is the unique (up to nonzero scalar) nonzero homogeneous polynomial of degree `3n - 6`
   in the Macaulay inverse system of the Jacobian ideal `J(F) = (∂₀F, ∂₁F, ∂₂F)`, i.e.
   `(∂_i F)(∂_u)(Φ) = 0` for `i = 0, 1, 2`.
2. Under Serre duality, `⟨δ(σ), g⟩ = 0 ↔ g ∈ J(F)` for all homogeneous `g` of degree `3n - 6`.
3. Geometrically, a dual point `[u₀ : u₁ : u₂] ∈ ℙ²*` (the line `u₀x₀ + u₁x₁ + u₂x₂ = 0`)
   lies on `V(Φ)` if and only if `(u₀x₀ + u₁x₁ + u₂x₂)^{3n-6} ∈ J(F)`.
-/

namespace OMA.S_mo_217785

/-- Homogeneous coordinate ring `ℂ[x₀, x₁, x₂]` of `ℙ²` (and dual ring `ℂ[u₀, u₁, u₂]`). -/
abbrev Poly3 := MvPolynomial (Fin 3) ℂ

/-- Ring of Laurent polynomials `ℂ[x₀±¹, x₁±¹, x₂±¹] = R_{x₀ x₁ x₂}`. -/
abbrev Laurent3 := AddMonoidAlgebra ℂ (Fin 3 → ℤ)

/-- Canonical `ℂ`-algebra embedding `ℂ[x₀, x₁, x₂] ↪ ℂ[x₀±¹, x₁±¹, x₂±¹]`. -/
noncomputable def polyToLaurent : Poly3 →ₐ[ℂ] Laurent3 :=
  MvPolynomial.aeval (fun i : Fin 3 => AddMonoidAlgebra.single (Pi.single i (1 : ℤ)) (1 : ℂ))

/-- Smooth complex plane projective curve `C = V(F) ⊂ ℙ²` of degree `n ≥ 3`: `F` is homogeneous
of degree `n` and its partial derivatives have no nontrivial common zero in `ℂ³`. -/
def IsSmoothPlaneCurve (n : ℕ) (F : Poly3) : Prop :=
  3 ≤ n ∧ F.IsHomogeneous n ∧
    ∀ v : Fin 3 → ℂ, (∀ i : Fin 3, MvPolynomial.eval v (MvPolynomial.pderiv i F) = 0) → v = 0

/-- The Jacobian ideal `J(F) = (∂₀F, ∂₁F, ∂₂F)` in `ℂ[x₀, x₁, x₂]`. -/
noncomputable def jacobianIdeal (F : Poly3) : Ideal Poly3 :=
  Ideal.span (Set.range fun i : Fin 3 => MvPolynomial.pderiv i F)

/-- Homogeneity of degree `d : ℤ` in `Laurent3`. -/
def IsHomog (d : ℤ) (α : Laurent3) : Prop :=
  ∀ e : Fin 3 → ℤ, α.coeff e ≠ 0 → e 0 + e 1 + e 2 = d

/-- Membership in `R_{x_i} ⊂ R_{x₀ x₁ x₂}` (regular on the standard affine open `D(x_i)`). -/
def OnOpen1 (i : Fin 3) (α : Laurent3) : Prop :=
  ∀ e : Fin 3 → ℤ, α.coeff e ≠ 0 → ∀ k : Fin 3, k ≠ i → 0 ≤ e k

/-- Membership in `R_{x_i x_j} ⊂ R_{x₀ x₁ x₂}` (regular on `D(x_i) ∩ D(x_j)`). -/
def OnOpen2 (i j : Fin 3) (α : Laurent3) : Prop :=
  ∀ e : Fin 3 → ℤ, α.coeff e ≠ 0 → ∀ k : Fin 3, k ≠ i → k ≠ j → 0 ≤ e k

/-- A degree-`d` Čech 2-coboundary on `{D(x₀), D(x₁), D(x₂)}`. -/
def IsCech2Coboundary (d : ℤ) (h : Laurent3) : Prop :=
  ∃ g12 g02 g01 : Laurent3,
    IsHomog d g12 ∧ OnOpen2 1 2 g12 ∧
    IsHomog d g02 ∧ OnOpen2 0 2 g02 ∧
    IsHomog d g01 ∧ OnOpen2 0 1 g01 ∧
    h = g12 - g02 + g01

/-- Dot product in `Laurent3³`. -/
noncomputable def dot3 (u v : Fin 3 → Laurent3) : Laurent3 :=
  u 0 * v 0 + u 1 * v 1 + u 2 * v 2

/-- Cross product in `Laurent3³`. -/
noncomputable def cross3 (u v : Fin 3 → Laurent3) : Fin 3 → Laurent3 :=
  ![u 1 * v 2 - u 2 * v 1, u 2 * v 0 - u 0 * v 2, u 0 * v 1 - u 1 * v 0]

/-- The coordinate vector `(x₀, x₁, x₂)` in `Laurent3³`. -/
noncomputable def coordVec : Fin 3 → Laurent3 :=
  fun i => polyToLaurent (MvPolynomial.X i)

/-- The gradient vector `(∂₀F, ∂₁F, ∂₂F)` in `Laurent3³`. -/
noncomputable def gradVec (F : Poly3) : Fin 3 → Laurent3 :=
  fun i => polyToLaurent (MvPolynomial.pderiv i F)

/-- `h` represents the image `δ(σ) ∈ H²(ℙ², O_{ℙ²}(3 - 3n))` of the conormal extension class
`σ ∈ H¹(C, O_C(3 - 2n))` under the connecting homomorphism of
`0 → O_{ℙ²}(-n) →[·F] O_{ℙ²} → O_C → 0` on the standard affine open cover `{D(x₀), D(x₁), D(x₂)}`.
Here `t i` are local splittings of `0 → O_C(-n) →[dF] Ω_{ℙ²}|_C →[ρ] O_C(n - 3) → 0` twisted by
`3 - n` (via the Euler sequence `x · t i ≡ 0 (mod F)` and residue map `∇F × t i ≡ x (mod F)`),
`(σ12, σ02, σ01)` lifts the Čech 1-cocycle `t j - t i ≡ σ_{ij} ∇F (mod F)`, and
`F · h = σ12 - σ02 + σ01`. -/
def IsConormalConnectingClass (n : ℕ) (F : Poly3) (h : Laurent3) : Prop :=
  IsHomog (3 - 3 * (n : ℤ)) h ∧
  ∃ (t : Fin 3 → Fin 3 → Laurent3) (σ12 σ02 σ01 : Laurent3),
    (∀ i k, IsHomog (2 - (n : ℤ)) (t i k) ∧ OnOpen1 i (t i k)) ∧
    (∀ i, ∃ q : Laurent3, IsHomog (3 - 2 * (n : ℤ)) q ∧ OnOpen1 i q ∧
      dot3 coordVec (t i) = polyToLaurent F * q) ∧
    (∀ i k, ∃ r : Laurent3, IsHomog (1 - (n : ℤ)) r ∧ OnOpen1 i r ∧
      cross3 (gradVec F) (t i) k - coordVec k = polyToLaurent F * r) ∧
    IsHomog (3 - 2 * (n : ℤ)) σ12 ∧ OnOpen2 1 2 σ12 ∧
    IsHomog (3 - 2 * (n : ℤ)) σ02 ∧ OnOpen2 0 2 σ02 ∧
    IsHomog (3 - 2 * (n : ℤ)) σ01 ∧ OnOpen2 0 1 σ01 ∧
    (∀ k, ∃ w : Laurent3, IsHomog (2 - 2 * (n : ℤ)) w ∧ OnOpen2 1 2 w ∧
      t 2 k - t 1 k - σ12 * gradVec F k = polyToLaurent F * w) ∧
    (∀ k, ∃ w : Laurent3, IsHomog (2 - 2 * (n : ℤ)) w ∧ OnOpen2 0 2 w ∧
      t 2 k - t 0 k - σ02 * gradVec F k = polyToLaurent F * w) ∧
    (∀ k, ∃ w : Laurent3, IsHomog (2 - 2 * (n : ℤ)) w ∧ OnOpen2 0 1 w ∧
      t 1 k - t 0 k - σ01 * gradVec F k = polyToLaurent F * w) ∧
    polyToLaurent F * h = σ12 - σ02 + σ01

/-- Serre duality pairing `H²(ℙ², O_{ℙ²}(3 - 3n)) × S^{3n-6} V* → ℂ`, extracting the
`x₀⁻¹ x₁⁻¹ x₂⁻¹` residue coefficient of `g · h`. -/
noncomputable def serrePairing (h : Laurent3) (g : Poly3) : ℂ :=
  (polyToLaurent g * h).coeff (fun _ => -1)

/-- Index set of exponent pairs `(a₀, a₁)` with `a₀ + a₁ ≤ k` (setting `a₂ = k - a₀ - a₁`). -/
def degTriples (k : ℕ) : Finset (ℕ × ℕ) :=
  (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter (fun p => p.1 + p.2 ≤ k)

/-- The homogeneous polynomial `Φ(h) ∈ S^{3n-6} V = ℂ[u₀, u₁, u₂]_{3n-6}` corresponding to
`[h] ∈ H²(ℙ², O_{ℙ²}(3 - 3n))` via Serre duality:
`Φ(h)(u₀, u₁, u₂) = ⟨h, (u₀ x₀ + u₁ x₁ + u₂ x₂)^{3n - 6}⟩`. -/
noncomputable def dualCurvePoly (n : ℕ) (h : Laurent3) : Poly3 :=
  let k := 3 * n - 6
  ∑ p ∈ degTriples k,
    let a0 := p.1
    let a1 := p.2
    let a2 := k - p.1 - p.2
    MvPolynomial.C (((k.factorial : ℂ) /
      ((a0.factorial : ℂ) * (a1.factorial : ℂ) * (a2.factorial : ℂ))) *
      h.coeff ![-1 - (a0 : ℤ), -1 - (a1 : ℤ), -1 - (a2 : ℤ)]) *
    (MvPolynomial.X 0 ^ a0 * MvPolynomial.X 1 ^ a1 * MvPolynomial.X 2 ^ a2)

/-- The constant-coefficient differential operator `P(∂₀, ∂₁, ∂₂)` acting on `Q ∈ ℂ[u₀, u₁, u₂]`
(the apolarity action of `S• V*` on `S• V`). -/
noncomputable def diffOp (P Q : Poly3) : Poly3 :=
  ∑ e ∈ P.support,
    MvPolynomial.coeff e P •
      (((MvPolynomial.pderiv (0 : Fin 3)).toLinearMap ^ e 0)
        (((MvPolynomial.pderiv (1 : Fin 3)).toLinearMap ^ e 1)
          (((MvPolynomial.pderiv (2 : Fin 3)).toLinearMap ^ e 2) Q)))

/-- Complete characterization of the dual curve of degree `3n - 6` arising from the conormal
sequence of a smooth plane curve `C = V(F) ⊂ ℙ²` of degree `n ≥ 3`:
- `δ : H¹(C, O_C(3 - 2n)) → H²(ℙ², O_{ℙ²}(3 - 3n))` is injective;
- `δ(σ)` exists, is canonically well-defined in `H²`, and is nonzero (the sequence is non-split);
- its Serre-dual polynomial `Φ ∈ S^{3n-6} V` is nonzero, homogeneous of degree `3n - 6`, and is
  uniquely characterized (up to scalar) as the Macaulay inverse system / apolar generator of the
  Jacobian ideal `J(F) = (∂₀F, ∂₁F, ∂₂F)`, vanishing at `[u₀ : u₁ : u₂] ∈ ℙ²*` if and only if
  `(u₀x₀ + u₁x₁ + u₂x₂)^{3n-6} ∈ J(F)`. -/
theorem main :
    ∀ (n : ℕ) (F : Poly3), IsSmoothPlaneCurve n F →
      (∀ σ12 σ02 σ01 h : Laurent3,
        IsHomog (3 - 2 * (n : ℤ)) σ12 → OnOpen2 1 2 σ12 →
        IsHomog (3 - 2 * (n : ℤ)) σ02 → OnOpen2 0 2 σ02 →
        IsHomog (3 - 2 * (n : ℤ)) σ01 → OnOpen2 0 1 σ01 →
        IsHomog (3 - 3 * (n : ℤ)) h →
        polyToLaurent F * h = σ12 - σ02 + σ01 →
        IsCech2Coboundary (3 - 3 * (n : ℤ)) h →
        ∃ (f : Fin 3 → Laurent3) (q12 q02 q01 : Laurent3),
          (∀ i, IsHomog (3 - 2 * (n : ℤ)) (f i) ∧ OnOpen1 i (f i)) ∧
          IsHomog (3 - 3 * (n : ℤ)) q12 ∧ OnOpen2 1 2 q12 ∧
          IsHomog (3 - 3 * (n : ℤ)) q02 ∧ OnOpen2 0 2 q02 ∧
          IsHomog (3 - 3 * (n : ℤ)) q01 ∧ OnOpen2 0 1 q01 ∧
          σ12 - (f 2 - f 1) = polyToLaurent F * q12 ∧
          σ02 - (f 2 - f 0) = polyToLaurent F * q02 ∧
          σ01 - (f 1 - f 0) = polyToLaurent F * q01) ∧
      (∃ h : Laurent3, IsConormalConnectingClass n F h) ∧
      (∀ h₁ h₂ : Laurent3, IsConormalConnectingClass n F h₁ →
        IsConormalConnectingClass n F h₂ →
          IsCech2Coboundary (3 - 3 * (n : ℤ)) (h₁ - h₂) ∧
          dualCurvePoly n h₁ = dualCurvePoly n h₂) ∧
      (∀ h : Laurent3, IsConormalConnectingClass n F h →
        let Φ := dualCurvePoly n h
        Φ.IsHomogeneous (3 * n - 6) ∧
        Φ ≠ 0 ∧
        ¬ IsCech2Coboundary (3 - 3 * (n : ℤ)) h ∧
        (∀ Ψ : Poly3, Ψ.IsHomogeneous (3 * n - 6) →
          ((∀ i : Fin 3, diffOp (MvPolynomial.pderiv i F) Ψ = 0) ↔
            ∃ lam : ℂ, Ψ = MvPolynomial.C lam * Φ)) ∧
        (∀ g : Poly3, g.IsHomogeneous (3 * n - 6) →
          (serrePairing h g = 0 ↔ g ∈ jacobianIdeal F)) ∧
        (∀ u : Fin 3 → ℂ,
          MvPolynomial.eval u Φ = 0 ↔
            (u 0 • MvPolynomial.X 0 + u 1 • MvPolynomial.X 1 +
              u 2 • MvPolynomial.X 2) ^ (3 * n - 6) ∈ jacobianIdeal F)) := by
  sorry

end OMA.S_mo_217785
