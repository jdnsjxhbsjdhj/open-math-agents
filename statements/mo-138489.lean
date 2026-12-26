import Mathlib

/-!
# Algebraic & Representation-Theoretic Structure of the $p$-adic / Étale K3 Torelli Problem

Source: https://mathoverflow.net/questions/138489
- Question: "Torelli-like theorem for K3 surfaces on terms of its étale cohomology"
  Given K3 surfaces $X, X'$ over a non-complex (e.g., $p$-adic local) field $K$, Faltings'
  $p$-adic Hodge-Tate comparison gives a $G_K$-equivariant decomposition
  $$H^2_{\mathrm{et}}(X_{\bar K}, \mathbb{Z}_p) \otimes \mathbb{C}_p \cong
    H^0(X, \Omega^2_X)(-2) \oplus H^1(X, \Omega^1_X)(-1) \oplus H^2(X, \Omega^0_X)(0).$$
  Does a map $\phi : H^2_{\mathrm{et}}(X_{\bar K}, \mathbb{Z}_p) \to H^2_{\mathrm{et}}(X'_{\bar K}, \mathbb{Z}_p)$
  preserving the Hodge-like decomposition after tensoring with a Fontaine ring (such as $B_{\mathrm{dR}}$)
  arise from an isomorphism $f : X \to X'$?

Conventions & Scope:
This file formalizes four core algebraic and lattice-theoretic theorems governing the
$p$-adic / étale K3 Torelli problem:
1. **Automatic Preservation of the Hodge-Tate Decomposition by $G$-Equivariance**:
   For any group $G$, field $K$, and character $\chi : G \to K^\times$ with an element $g \in G$
   satisfying $\chi(g) \neq 1$ and $\chi(g)^2 \neq 1$ (e.g., the $p$-adic cyclotomic character
   on $G_K$): if $V = V_0 + V_1 + V_2$ and $V' = V'_0 + V'_1 + V'_2$ are $G$-representations
   where $G$ acts on $V_i, V'_i$ via $\chi^{-i}$ ($i = 0, 1, 2$), then the decomposition is
   automatically direct (unique) and EVERY $G$-equivariant $K$-linear map $\phi : V \to V'$
   automatically preserves every Hodge-Tate summand ($\phi(V_i) \subseteq V'_i$). Thus
   Hodge-Tate preservation adds no constraint beyond $G$-equivariance, explaining why the
   non-split $B_{\mathrm{dR}}$-filtration is essential.
2. **Self-Dual K3 Period Filtration Rigidity ($F^1 = (F^2)^\perp$)**:
   For symmetric bilinear spaces $(V, B)$ and $(V', B')$ with isotropic subspaces $F^2 \le V$
   and $(F')^2 \le V'$, one has $F^2 \le (F^2)^\perp$, and any linear isometry
   $\phi : (V, B) \simeq (V', B')$ preserving $F^2$ ($\phi(F^2) = (F')^2$) automatically
   preserves $F^1 = (F^2)^\perp$.
3. **Picard-Lefschetz $(-2)$-Reflections and Ample-Cone Obstructions to Naive Torelli**:
   Over any commutative ring $R$ (and ordered integral domains such as $\mathbb{Z}$), for a
   symmetric bilinear $R$-module $(M, B)$:
   - The sign involution $-\mathrm{id}_M$ is a $G$-equivariant isometry preserving every
     filtration subspace, yet reverses positivity ($B(h, -h) < 0$ whenever $B(h, h) > 0$).
   - For any $(-2)$-vector $\delta \in M$ ($B(\delta, \delta) = -2$), the Picard-Lefschetz
     reflection $s_\delta(x) = x + B(x, \delta)\,\delta$ is an involutive isometry with
     $s_\delta(\delta) = -\delta$, fixing $\delta^\perp$ pointwise. Whenever $\delta$ is
     $G$-invariant and orthogonal to $F^2$ (an algebraic $(-2)$-class in $\mathrm{NS}(X)$),
     $s_\delta$ is a $G$-equivariant isometry fixing $F^2$ pointwise and preserving
     $F^1 = (F^2)^\perp$; yet for any ample class $h$ with $B(h, \delta) > 0$, one has
     $B(s_\delta(h), \delta) = -B(h, \delta) < 0$ (and conversely $s_\delta$ corrects any
     isometry sending $B(\phi(h), \delta) < 0$ back to positivity).
4. **Explicit Realization on the Hyperbolic Summand $U \subset \Lambda_{\mathrm{K3}}$**:
   On the hyperbolic plane $U = \mathbb{Z}^2$ with $B((a_1, b_1), (a_2, b_2)) = a_1 b_2 + b_1 a_2$,
   $B$ is symmetric, even, and unimodular (its Gram matrix has determinant $-1$); $\delta = (1, -1)$
   is a $(-2)$-vector whose Picard-Lefschetz reflection is $(a, b) \mapsto (b, a)$, which
   maps the positive class $h = (1, 2)$ ($B(h, h) = 4 > 0$, $B(h, \delta) = 1 > 0$) to
   $s_\delta(h) = (2, 1)$ with $B(s_\delta(h), \delta) = -1 < 0$.
-/

namespace OMA.S_mo_138489

universe u

/-- Orthogonal complement of a submodule `W` with respect to a bilinear form `B`. -/
def bilinOrth {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] R) (W : Submodule R M) : Submodule R M where
  carrier := {x | ∀ w ∈ W, B x w = 0}
  add_mem' := fun {x y} hx hy w hw => by
    rw [map_add, LinearMap.add_apply, hx w hw, hy w hw, add_zero]
  zero_mem' := fun w _ => by simp
  smul_mem' := fun c {x} hx w hw => by
    rw [map_smul, LinearMap.smul_apply, hx w hw, smul_zero]

/-- Picard-Lefschetz reflection $s_\delta(x) = x + B(x, \delta)\,\delta$ associated to a
$(-2)$-vector $\delta$ in a bilinear $R$-module $(M, B)$. -/
def plReflection {R : Type u} [CommRing R] {M : Type u} [AddCommGroup M] [Module R M]
    (B : M →ₗ[R] M →ₗ[R] R) (δ : M) : M →ₗ[R] M where
  toFun x := x + B x δ • δ
  map_add' x y := by
    rw [map_add, LinearMap.add_apply, add_smul]
    abel
  map_smul' c x := by
    simp only [map_smul, LinearMap.smul_apply, RingHom.id_apply, smul_add, smul_eq_mul, mul_smul]

/-- The hyperbolic plane lattice $U = \mathbb{Z} \times \mathbb{Z}$ with symmetric bilinear form
$B((a_1, b_1), (a_2, b_2)) = a_1 b_2 + b_1 a_2$. -/
def hypBilin : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun x :=
    { toFun := fun y => x.1 * y.2 + x.2 * y.1
      map_add' := fun y z => by simp only [Prod.fst_add, Prod.snd_add]; ring
      map_smul' := fun c y => by
        simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul, RingHom.id_apply]; ring }
  map_add' x y := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.add_apply, Prod.fst_add, Prod.snd_add]
    ring
  map_smul' c x := by
    apply LinearMap.ext; intro z
    simp only [LinearMap.coe_mk, AddHom.coe_mk, LinearMap.smul_apply, Prod.smul_fst, Prod.smul_snd,
      smul_eq_mul, RingHom.id_apply]
    ring

/-- The $2 \times 2$ Gram matrix of the hyperbolic plane $U$. -/
def hypGram : Matrix (Fin 2) (Fin 2) ℤ :=
  fun i j =>
    hypBilin
      (if i = 0 then (1, 0) else (0, 1))
      (if j = 0 then (1, 0) else (0, 1))

theorem main :
    -- Pillar 1: Automatic Hodge-Tate preservation by G-equivariance
    (∀ (G : Type u) [Group G] (K : Type u) [Field K] (χ : G →* Kˣ)
        (V V' : Type u) [AddCommGroup V] [Module K V] [AddCommGroup V'] [Module K V']
        (ρ : G →* (V ≃ₗ[K] V)) (ρ' : G →* (V' ≃ₗ[K] V'))
        (V0 V1 V2 : Submodule K V) (V0' V1' V2' : Submodule K V'),
        (∃ g : G, (χ g : K) ≠ 1 ∧ (χ g : K) ^ 2 ≠ 1) →
        (∀ v : V, ∃ v0 ∈ V0, ∃ v1 ∈ V1, ∃ v2 ∈ V2, v = v0 + v1 + v2) →
        (∀ w : V', ∃ w0 ∈ V0', ∃ w1 ∈ V1', ∃ w2 ∈ V2', w = w0 + w1 + w2) →
        (∀ g : G, ∀ v ∈ V0, ρ g v = v) →
        (∀ g : G, ∀ v ∈ V1, ρ g v = ((χ g)⁻¹ : Kˣ) • v) →
        (∀ g : G, ∀ v ∈ V2, ρ g v = (((χ g)⁻¹ : Kˣ) ^ 2) • v) →
        (∀ g : G, ∀ w ∈ V0', ρ' g w = w) →
        (∀ g : G, ∀ w ∈ V1', ρ' g w = ((χ g)⁻¹ : Kˣ) • w) →
        (∀ g : G, ∀ w ∈ V2', ρ' g w = (((χ g)⁻¹ : Kˣ) ^ 2) • w) →
        (∀ v0 ∈ V0, ∀ v1 ∈ V1, ∀ v2 ∈ V2, v0 + v1 + v2 = 0 → v0 = 0 ∧ v1 = 0 ∧ v2 = 0) ∧
        (∀ φ : V →ₗ[K] V', (∀ g v, φ (ρ g v) = ρ' g (φ v)) →
          (∀ v ∈ V0, φ v ∈ V0') ∧ (∀ v ∈ V1, φ v ∈ V1') ∧ (∀ v ∈ V2, φ v ∈ V2'))) ∧
    -- Pillar 2: Self-dual K3 period filtration rigidity (F^1 = (F^2)^perp)
    (∀ (R : Type u) [CommRing R] (V V' : Type u) [AddCommGroup V] [Module R V]
        [AddCommGroup V'] [Module R V']
        (B : V →ₗ[R] V →ₗ[R] R) (B' : V' →ₗ[R] V' →ₗ[R] R)
        (F2 : Submodule R V) (F2' : Submodule R V') (φ : V ≃ₗ[R] V'),
        (∀ u ∈ F2, ∀ v ∈ F2, B u v = 0) →
        (∀ x y, B' (φ x) (φ y) = B x y) →
        Submodule.map φ.toLinearMap F2 = F2' →
        F2 ≤ bilinOrth B F2 ∧
        Submodule.map φ.toLinearMap (bilinOrth B F2) = bilinOrth B' F2') ∧
    -- Pillar 3: Picard-Lefschetz (-2)-reflections & ample-cone obstructions
    (∀ (R : Type u) [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]
        (G : Type u) [Group G] (M : Type u) [AddCommGroup M] [Module R M]
        (B : M →ₗ[R] M →ₗ[R] R) (ρ : G →* (M ≃ₗ[R] M)) (F2 : Submodule R M),
        (∀ x y, B x y = B y x) →
        (∀ g x y, B (ρ g x) (ρ g y) = B x y) →
        -- Part 3a: Sign obstruction (-id)
        ((∀ x y, B (-x) (-y) = B x y) ∧
         (∀ g x, -(ρ g x) = ρ g (-x)) ∧
         (∀ (W : Submodule R M) x, x ∈ W → -x ∈ W) ∧
         (∀ h : M, 0 < B h h → B h (-h) < 0)) ∧
        -- Part 3b: Picard-Lefschetz (-2)-reflection properties & ample-cone obstruction
        (∀ δ : M, B δ δ = -2 →
          (∀ x, plReflection B δ (plReflection B δ x) = x) ∧
          (∀ x y, B (plReflection B δ x) (plReflection B δ y) = B x y) ∧
          plReflection B δ δ = -δ ∧
          (∀ x, B x δ = 0 → plReflection B δ x = x) ∧
          ((∀ g, ρ g δ = δ) → ∀ g x, plReflection B δ (ρ g x) = ρ g (plReflection B δ x)) ∧
          (δ ∈ bilinOrth B F2 →
            (∀ ω ∈ F2, plReflection B δ ω = ω) ∧
            (∀ x ∈ bilinOrth B F2, plReflection B δ x ∈ bilinOrth B F2)) ∧
          (∀ h : M, 0 < B h δ → B (plReflection B δ h) δ < 0) ∧
          (∀ (φ : M ≃ₗ[R] M) (h : M), B (φ h) δ < 0 →
            0 < B (plReflection B δ (φ h)) δ))) ∧
    -- Pillar 4: Explicit realization on the hyperbolic summand U of the K3 lattice
    ((∀ x y : ℤ × ℤ, hypBilin x y = hypBilin y x) ∧
     (∀ x : ℤ × ℤ, Even (hypBilin x x)) ∧
     hypGram.det = -1 ∧
     hypBilin (1, -1) (1, -1) = -2 ∧
     (∀ a b : ℤ, plReflection hypBilin (1, -1) (a, b) = (b, a)) ∧
     0 < hypBilin (1, 2) (1, 2) ∧
     0 < hypBilin (1, 2) (1, -1) ∧
     hypBilin (plReflection hypBilin (1, -1) (1, 2)) (1, -1) < 0) := by
  sorry

end OMA.S_mo_138489
