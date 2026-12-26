import Mathlib

/-!
# Unramifiedness for Galois Representations, Integral de Rham Models over $\mathbb{Z}[1/S]$,
and Fontaine Weak Admissibility for Filtered $\varphi$-Modules

Source: https://mathoverflow.net/questions/118158
- Question: "Corresponding notion of unramified for motives (or de Rham cohomology)"
  Asks whether there is an analogue of "unramified outside $S$" (known for $\ell$-adic étale
  cohomology of varieties with smooth models over $\mathcal{O}_K[1/S]$) for de Rham cohomology
  or motives, and whether de Rham cohomology sees reduction behavior over $\mathcal{O}_K$.

Conventions & Scope:
- Part 1 (Galois Unramifiedness for Étale Representations):
  For any group $G$, normal subgroup $I \trianglelefteq G$ (modeling inertia), and
  finite-dimensional linear representation $\rho : G \to^* \operatorname{GL}_K(V)$, we prove
  that the inertia-fixed subspace $V^I$ is $G$-stable, and establish the equivalence:
  $\rho$ is unramified on $I$ ($\forall g \in I, \rho(g) = 1$)
  $\iff V^I = \top$
  $\iff \dim_K V^I = \dim_K V$
  $\iff \rho$ factors through the quotient $G / I$.
- Part 2 (Blindness of Rational Filtered $H_{\mathrm{dR}}$ vs. Integral Smooth Models over $\mathbb{Z}[1/S]$):
  1. Any two finite-dimensional filtered vector spaces $(V_1, F_1)$ and $(V_2, F_2)$ over a
     field $K$ with the same total dimension and filtration dimension are isomorphic as
     filtered $K$-vector spaces (so plain rational filtered $H_{\mathrm{dR}}(X/K)$ cannot
     detect the bad-reduction locus $S$).
  2. Exact smoothness criterion for short Weierstrass curves $y^2 = x^3 + ax + b$:
     over any field $k$ with $2 \ne 0, 3 \ne 0$, smoothness (`IsSmoothWeierstrass k a b`) holds
     if and only if `weierstrassDisc k a b ≠ 0` (where $\Delta = -16(4a^3 + 27b^2)$).
  3. Exact characterization of the good-reduction ring $\mathbb{Z}[1/S]$:
     for any $a, b \in \mathbb{Z}$ with $\Delta(a, b) \ne 0$, every prime $p \ge 5$ not dividing
     $\Delta(a, b)$ gives smooth reduction in $\mathbb{F}_p$, and for any finite set of primes
     $S$, $\Delta(a, b)$ becomes a unit in `Localization.Away (∏ p ∈ S, (p : ℤ))` if and only
     if every prime divisor of $\Delta(a, b)$ lies in $S$.
- Part 3 (Crystalline de Rham Analogue — Fontaine Weak Admissibility for Rank-2 Filtered $\varphi$-Modules):
  Formalizing `IsWeaklyAdmissible p D F¹ φ` for a 2-dimensional $\mathbb{Q}$-vector space $D$
  with 1-dimensional Hodge filtration $F^1$ and Frobenius $\varphi \in \operatorname{GL}_\mathbb{Q}(D)$
  of determinant valuation $1$:
  1. Every irreducible Frobenius (no rational eigenvectors) with $v_p(\det \varphi) = 1$ is
     weakly admissible for EVERY 1-dimensional Hodge line $F^1$.
  2. Explicit supersingular witness $\varphi_{\mathrm{ss}} = \begin{pmatrix} 0 & -p \\ 1 & 0 \end{pmatrix}$
     (for every prime $p$): weakly admissible for every 1-dimensional $F^1 \subseteq \mathbb{Q}^2$.
  3. Explicit ordinary witness $\varphi_{\mathrm{ord}} = \begin{pmatrix} 1 & 0 \\ 0 & p \end{pmatrix}$
     (for every prime $p$): weakly admissible when $F^1 = \operatorname{span}\{e_2\}$ or
     $F^1 = \operatorname{span}\{e_1 + e_2\}$, and NOT weakly admissible when
     $F^1 = \operatorname{span}\{e_1\}$ (the unit-root eigenline).
-/

namespace OMA.S_mo_118158

/-- A representation `ρ : G →* (V ≃ₗ[K] V)` is unramified on a subgroup `I` if `I` acts trivially. -/
def IsUnramified {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* (V ≃ₗ[K] V)) (I : Subgroup G) : Prop :=
  ∀ g ∈ I, ρ g = LinearEquiv.refl K V

/-- The inertia-fixed subspace `V^I = { v ∈ V | ∀ g ∈ I, ρ g v = v }`. -/
def fixedSubspace {G K V : Type} [Group G] [Field K] [AddCommGroup V] [Module K V]
    (ρ : G →* (V ≃ₗ[K] V)) (I : Subgroup G) : Submodule K V where
  carrier := { v : V | ∀ g ∈ I, ρ g v = v }
  add_mem' := fun {u v} hu hv g hg => by rw [map_add, hu g hg, hv g hg]
  zero_mem' := fun g _ => map_zero (ρ g)
  smul_mem' := fun c {v} hv g hg => by rw [map_smul, hv g hg]

/-- The discriminant `-16 * (4 * a^3 + 27 * b^2)` of the short Weierstrass curve `y^2 = x^3 + a x + b`. -/
def weierstrassDisc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Jacobian smoothness of the short Weierstrass curve `y^2 = x^3 + a x + b` over `k`. -/
def IsSmoothWeierstrass (k : Type*) [Field k] (a b : k) : Prop :=
  ∀ x y : k, y ^ 2 = x ^ 3 + a * x + b → ¬ (2 * y = 0 ∧ 3 * x ^ 2 + a = 0)

/-- Fontaine weak admissibility for a rank-2 filtered `φ`-module `(D, F1, φ)` over `ℚ`
    with Hodge–Tate weights `{0, 1}` at a prime `p`. -/
def IsWeaklyAdmissible (p : ℕ) {D : Type} [AddCommGroup D] [Module ℚ D]
    (F1 : Submodule ℚ D) (φ : D ≃ₗ[ℚ] D) : Prop :=
  padicValRat p (LinearMap.det φ.toLinearMap) = 1 ∧
  ∀ (L : Submodule ℚ D) (lam : ℚ),
    Module.finrank ℚ L = 1 → (∀ x ∈ L, φ x = lam • x) →
    (if L = F1 then (1 : ℤ) else 0) ≤ padicValRat p lam

/-- Supersingular Frobenius automorphism `!![0, -p; 1, 0]` on `ℚ²`. -/
noncomputable def supersingularFrob (p : ℕ) (hp : p.Prime) :
    (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' !![(0 : ℚ), -(p : ℚ); 1, 0])
    (Matrix.toLin' !![(0 : ℚ), 1; -(1 / (p : ℚ)), 0])
    (by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply LinearMap.ext; intro v; ext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp0])
    (by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply LinearMap.ext; intro v; ext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp0])

/-- Ordinary Frobenius automorphism `!![1, 0; 0, p]` on `ℚ²`. -/
noncomputable def ordinaryFrob (p : ℕ) (hp : p.Prime) :
    (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ) :=
  LinearEquiv.ofLinearMap
    (Matrix.toLin' !![(1 : ℚ), 0; 0, (p : ℚ)])
    (Matrix.toLin' !![(1 : ℚ), 0; 0, 1 / (p : ℚ)])
    (by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply LinearMap.ext; intro v; ext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp0])
    (by
      have hp0 : (p : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
      apply LinearMap.ext; intro v; ext i
      fin_cases i <;> simp [Matrix.toLin'_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two, hp0])

/-- Main theorem addressing MO 118158: Galois unramifiedness, blindness of plain rational
    filtered de Rham cohomology vs. integral smooth models over `ℤ[1/S]`, and Fontaine weak
    admissibility for rank-2 filtered `φ`-modules (supersingular vs. ordinary). -/
theorem main :
    -- Part 1: Galois unramifiedness equivalence for finite-dimensional representations
    (∀ (G K V : Type) [Group G] [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
        (I : Subgroup G) [I.Normal] (ρ : G →* (V ≃ₗ[K] V)),
      (∀ g : G, ∀ v ∈ fixedSubspace ρ I, ρ g v ∈ fixedSubspace ρ I) ∧
      (IsUnramified ρ I ↔ fixedSubspace ρ I = ⊤) ∧
      (IsUnramified ρ I ↔ Module.finrank K (fixedSubspace ρ I) = Module.finrank K V) ∧
      (IsUnramified ρ I ↔ ∃ rhoBar : (G ⧸ I) →* (V ≃ₗ[K] V), ∀ g : G, ρ g = rhoBar (QuotientGroup.mk g))) ∧
    -- Part 2: Rational filtered de Rham blindness vs. Weierstrass smooth models over ℤ[1/S]
    ((∀ (K V₁ V₂ : Type) [Field K] [AddCommGroup V₁] [Module K V₁] [FiniteDimensional K V₁]
        [AddCommGroup V₂] [Module K V₂] [FiniteDimensional K V₂]
        (F₁ : Submodule K V₁) (F₂ : Submodule K V₂),
        Module.finrank K V₁ = Module.finrank K V₂ →
        Module.finrank K F₁ = Module.finrank K F₂ →
        ∃ e : V₁ ≃ₗ[K] V₂, F₁.map e.toLinearMap = F₂) ∧
     (∀ (k : Type) [Field k] (a b : k),
        (2 : k) ≠ 0 → (3 : k) ≠ 0 →
        (IsSmoothWeierstrass k a b ↔ weierstrassDisc a b ≠ 0)) ∧
     (∀ (a b : ℤ) (p : ℕ) [Fact p.Prime],
        5 ≤ p → ¬ ((p : ℤ) ∣ weierstrassDisc a b) →
        IsSmoothWeierstrass (ZMod p) (a : ZMod p) (b : ZMod p)) ∧
     (∀ (a b : ℤ) (S : Finset ℕ),
        weierstrassDisc a b ≠ 0 → (∀ p ∈ S, p.Prime) →
        (IsUnit (algebraMap ℤ (Localization.Away (∏ p ∈ S, (p : ℤ))) (weierstrassDisc a b)) ↔
          ∀ p : ℕ, p.Prime → (p : ℤ) ∣ weierstrassDisc a b → p ∈ S))) ∧
    -- Part 3: Fontaine weak admissibility for rank-2 filtered φ-modules (supersingular vs. ordinary)
    ((∀ (p : ℕ) (D : Type) [AddCommGroup D] [Module ℚ D] (F1 : Submodule ℚ D) (φ : D ≃ₗ[ℚ] D),
        padicValRat p (LinearMap.det φ.toLinearMap) = 1 →
        (∀ (lam : ℚ) (v : D), v ≠ 0 → φ v ≠ lam • v) →
        IsWeaklyAdmissible p F1 φ) ∧
     (∀ (p : ℕ) (hp : p.Prime) (F1 : Submodule ℚ (Fin 2 → ℚ)),
        IsWeaklyAdmissible p F1 (supersingularFrob p hp)) ∧
     (∀ (p : ℕ) (hp : p.Prime),
        IsWeaklyAdmissible p (Submodule.span ℚ {![(0 : ℚ), 1]}) (ordinaryFrob p hp) ∧
        IsWeaklyAdmissible p (Submodule.span ℚ {![(1 : ℚ), 1]}) (ordinaryFrob p hp) ∧
        ¬ IsWeaklyAdmissible p (Submodule.span ℚ {![(1 : ℚ), 0]}) (ordinaryFrob p hp))) := by
  sorry

end OMA.S_mo_118158
