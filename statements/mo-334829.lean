import Mathlib

/-!
# Lusternik–Schnirelmann Category of Spaces and 4-Manifolds: Homotopy Invariance, Cup-Length Lower Bound, Intersection-Form Dichotomy, and Maximal 4-Torus Exterior Algebra

Source: https://mathoverflow.net/questions/334829
- Question: "Lusternik-Schnirelmann Category of 4-Manifolds"
  By Gómez-Larrañaga and González-Acuña, the (normalized) Lusternik–Schnirelmann category
  $\operatorname{cat}(M^3)$ of a closed 3-manifold depends solely on $\pi_1(M^3)$ ($1$ if
  $\pi_1 = 1$, $2$ if $\pi_1$ is nontrivial free, $3$ otherwise). The question asks for
  structural characterizations of $\operatorname{cat}(M^4)$ for closed 4-manifolds and connections
  with 4-manifold invariants (intersection form, signature, symplectic structure).

Conventions & Scope:
We use the normalized Lusternik–Schnirelmann category convention (matching the question:
$\operatorname{cat}(*) = 0$, $\operatorname{cat}(S^n) = 1$, $\operatorname{cat}(M^4) \le 4$) and
formalize four genuine topological and algebraic pillars for $\operatorname{cat}(M^4)$:
1. **Topological LS Category (`HasLSCatLe X k`) — Homotopy Invariance, Contractibility, and Spheres $S^n$ (incl. $S^4$)**:
   - A subset $U \subseteq X$ is categorical (`IsCategorical U`) if $U$ is open and its inclusion
     $U \hookrightarrow X$ is nullhomotopic; `HasLSCatLe X k` asserts $X$ is covered by $k + 1$
     categorical open sets.
   - **Homotopy Invariance**: Homotopy equivalent spaces have identical LS category bounds.
   - **Contractibility**: For nonempty $X$, `HasLSCatLe X 0 ↔ ContractibleSpace X`.
   - **Spheres $S^n$ ($n \ge 0$, including $S^4$)**: Every unit sphere $S^n \subset \mathbb{R}^{n+1}$
     satisfies `HasLSCatLe S^n 1` via explicit punctured-hemisphere radial contractions.
2. **The Lusternik–Schnirelmann Cup-Length Lower Bound Theorem**:
   For any topological space $X$ equipped with a relative multiplicative cohomology theory
   `RelativeCupCohomology X R` (where categorical open sets kill the reduced ideal $\widetilde{H}$
   and relative cup products lift products to $H^*(X, U \cup V)$ with $H^*(X, X) = 0$):
   - If `HasLSCatLe X k`, then EVERY $(k+1)$-fold product of elements of $\widetilde{H}$ vanishes;
   - Contrapositively, a nonzero $m$-fold product in $\widetilde{H}$ forces $\operatorname{cat}(X) \ge m$.
3. **Simply-Connected 4-Manifold Cohomology Ring, Intersection Form, Signature, and Symplectic Dichotomy**:
   For the truncated Poincaré-duality 4-manifold cohomology ring $H^*(M^4; R) = R \oplus V \oplus R$
   associated to any symmetric bilinear intersection form $Q : V \times V \to R$ on $V = H^2(M^4; R)$:
   - $H^*(M^4; R)$ is a commutative ring whose every 3-fold reduced product vanishes;
   - **Exact $b_2$ / Intersection-Form Dichotomy**:
     - If $V = 0$ ($b_2 = 0$, the $S^4$ case): every 2-fold reduced product is $0$, while
       $(0, 0, 1) \neq 0$ (exact cup-length $= 1$);
     - If $Q$ is non-degenerate on a nonzero $V$ (e.g. unimodular intersection form with $b_2 > 0$,
       or a symplectic class $\omega$ with $Q(\omega, \omega) \neq 0$): there exists a nonzero
       2-fold reduced product, so exact cup-length $= 2$ (forcing $\operatorname{cat}(M^4) \ge 2$,
       unlike dimension 3 where $\pi_1 = 1$ forces $\operatorname{cat} = 1$!).
   - **Signature Bound & Nonzero-Signature Corollary**: For any real diagonal intersection form
     with $b_2^+$ positive and $b_2^-$ negative eigenvalues, $|\sigma| = |b_2^+ - b_2^-| \le b_2^+ + b_2^-$,
     and whenever $\sigma \neq 0$ (or $b_2^+ > 0$, e.g. symplectic 4-manifolds), the intersection
     form is non-degenerate with nonzero cup-square, forcing cup-length $= 2$ and $\operatorname{cat}(M^4) \ge 2$.
4. **Maximal Cup-Length 4-Manifolds ($T^4$): Exact Cup-Length $4$ in $\Lambda^*(\mathbb{R}^4)$**:
   In `ExteriorAlgebra ℝ (Fin 4 → ℝ)` (modeling $H^*(T^4; \mathbb{R})$):
   - The 4-fold product $\iota(e_0)\iota(e_1)\iota(e_2)\iota(e_3) \neq 0$ (cup-length $\ge 4$,
     forcing $\operatorname{cat}(T^4) \ge 4$);
   - Every 5-fold product $\iota(v_0)\iota(v_1)\iota(v_2)\iota(v_3)\iota(v_4) = 0$ (matching the
     dimensional upper bound $\operatorname{cat}(M^4) \le 4$).
-/

namespace OMA.S_mo_334829

open scoped unitInterval

universe u v

section LSCategory

/-- An open subset `U ⊆ X` is categorical in `X` if its inclusion `U ↪ X` is nullhomotopic. -/
def IsCategorical {X : Type u} [TopologicalSpace X] (U : Set X) : Prop :=
  IsOpen U ∧ ∃ x₀ : X, ContinuousMap.Homotopic
    (⟨Subtype.val, continuous_subtype_val⟩ : C(U, X))
    (ContinuousMap.const U x₀)

/-- Normalized Lusternik–Schnirelmann category bound `cat(X) ≤ k`: `X` is covered by `k + 1`
categorical open subsets (so `cat(*) = 0`, `cat(S^n) = 1`). -/
def HasLSCatLe (X : Type u) [TopologicalSpace X] (k : ℕ) : Prop :=
  ∃ U : Fin (k + 1) → Set X, (∀ i, IsCategorical (U i)) ∧ (⋃ i, U i) = Set.univ

/-- The unit `n`-sphere `S^n ⊂ ℝ^(n+1)` as a topological space. -/
abbrev UnitSphere (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

end LSCategory

section RelativeCupCohomology

/-- Abstract relative multiplicative cohomology theory on a space `X`, capturing the exact
axioms of the Lusternik–Schnirelmann cup-length lower bound theorem:
- A ring `H` with a reduced ideal/subset `Htilde` of positive-degree classes;
- Relative groups `HRel U` for subsets `U ⊆ X` with maps `j U : HRel U → H`;
- Exactness on categorical open sets: every `a ∈ Htilde` lifts to `HRel U` when `IsCategorical U`;
- Relative cup product `relCup : HRel U → HRel V → HRel (U ∪ V)` compatible with `j`;
- Vanishing on `(X, X)`: `j Set.univ b = 0` for all `b : HRel Set.univ`. -/
structure RelativeCupCohomology (X : Type u) [TopologicalSpace X] (H : Type v) [Ring H] where
  Htilde : Set H
  HRel : Set X → Type v
  j : ∀ U : Set X, HRel U → H
  lift_categorical : ∀ {U : Set X}, IsCategorical U →
    ∀ a ∈ Htilde, ∃ b : HRel U, j U b = a
  relCup : ∀ {U V : Set X}, HRel U → HRel V → HRel (U ∪ V)
  j_relCup : ∀ {U V : Set X} (b₁ : HRel U) (b₂ : HRel V),
    j (U ∪ V) (relCup b₁ b₂) = j U b₁ * j V b₂
  j_univ_eq_zero : ∀ b : HRel Set.univ, j Set.univ b = 0

end RelativeCupCohomology

section FourManifoldCohomology

/-- The truncated Poincaré-duality cohomology ring `H*(M^4; R) = R ⊕ V ⊕ R` (degrees 0, 2, 4)
of a simply-connected closed oriented 4-manifold with intersection form `Q : V →ₗ[R] V →ₗ[R] R`. -/
structure FourManifoldCohom (R : Type u) (V : Type u) where
  deg0 : R
  deg2 : V
  deg4 : R

namespace FourManifoldCohom

variable {R : Type u} [CommRing R] {V : Type u} [AddCommGroup V] [Module R V]

/-- Addition on `H*(M^4; R)`. -/
def add (x y : FourManifoldCohom R V) : FourManifoldCohom R V :=
  ⟨x.deg0 + y.deg0, x.deg2 + y.deg2, x.deg4 + y.deg4⟩

/-- Negation on `H*(M^4; R)`. -/
def neg (x : FourManifoldCohom R V) : FourManifoldCohom R V :=
  ⟨-x.deg0, -x.deg2, -x.deg4⟩

/-- Zero element of `H*(M^4; R)`. -/
def zero : FourManifoldCohom R V := ⟨0, 0, 0⟩

/-- Unit element `1 ∈ H^0(M^4; R)`. -/
def one : FourManifoldCohom R V := ⟨1, 0, 0⟩

/-- Cup product on `H*(M^4; R)` induced by the intersection form `Q : V →ₗ[R] V →ₗ[R] R`. -/
def mul (Q : V →ₗ[R] V →ₗ[R] R) (x y : FourManifoldCohom R V) : FourManifoldCohom R V :=
  ⟨x.deg0 * y.deg0,
   x.deg0 • y.deg2 + y.deg0 • x.deg2,
   x.deg0 * y.deg4 + y.deg0 * x.deg4 + Q x.deg2 y.deg2⟩

/-- The reduced cohomology ideal `H̃*(M^4; R) = {x | x.deg0 = 0}`. -/
def reduced (R V : Type u) [Zero R] : Set (FourManifoldCohom R V) :=
  {x | x.deg0 = 0}

/-- Standard diagonal real intersection form of signature `(p, q)` on `ℝ^(p + q)`. -/
noncomputable def diagForm (p q : ℕ) :
    (Fin (p + q) → ℝ) →ₗ[ℝ] (Fin (p + q) → ℝ) →ₗ[ℝ] ℝ :=
  LinearMap.mk₂ ℝ
    (fun x y => ∑ i : Fin (p + q), (if i.val < p then (1 : ℝ) else -1) * x i * y i)
    (fun x₁ x₂ y => by
      simp only [Pi.add_apply, mul_add, add_mul, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1; ext i; ring)
    (fun x y₁ y₂ => by
      simp only [Pi.add_apply, mul_add, Finset.sum_add_distrib])
    (fun c x y => by
      simp only [Pi.smul_apply, smul_eq_mul, Finset.mul_sum]
      congr 1; ext i; ring)

end FourManifoldCohom

end FourManifoldCohomology

/-- **Main Theorem (Lusternik–Schnirelmann Category of Spaces & 4-Manifolds)**:
1. **Topological LS Category**:
   - Homotopy invariance: `ContinuousMap.HomotopyEquiv X Y → (HasLSCatLe X k ↔ HasLSCatLe Y k)`;
   - Contractibility characterization: `[Nonempty X] → (HasLSCatLe X 0 ↔ ContractibleSpace X)`;
   - Monotonicity: `k ≤ m → HasLSCatLe X k → HasLSCatLe X m`;
   - All spheres `S^n` (including `S^4`) satisfy `HasLSCatLe (UnitSphere n) 1`.
2. **Cup-Length Lower Bound Theorem**:
   For any `C : RelativeCupCohomology X`, if `HasLSCatLe X k`, then every `(k + 1)`-fold product
   of elements in `C.Htilde` vanishes; equivalently, if `m` elements of `C.Htilde` have nonzero
   product, then `∀ k < m, ¬ HasLSCatLe X k`.
3. **Simply-Connected 4-Manifold Intersection Form, Signature & Symplectic Dichotomy**:
   - For any symmetric bilinear form `Q : V →ₗ[R] V →ₗ[R] R`, `FourManifoldCohom.mul Q` is
     associative, commutative, unital, and annihilates every 3-fold reduced product;
   - If `Subsingleton V` (`b₂ = 0`, the `S^4` case), every 2-fold reduced product is `0`, while
     for nontrivial `R` the fundamental class `⟨0, 0, 1⟩ ∈ reduced` is nonzero (cup-length 1);
   - If `∃ v w : V, Q v w ≠ 0` (in particular for any non-degenerate form on a nontrivial `V`,
     or any symplectic class `ω` with `Q ω ω ≠ 0`), there exist two reduced classes with nonzero
     cup product (exact cup-length 2);
   - For the real diagonal intersection form `diagForm p q` with signature `σ = (p : ℤ) - q` and
     `b₂ = p + q`: `|σ| ≤ b₂`, and whenever `σ ≠ 0` or `0 < p`, there exists a reduced class
     with nonzero cup-square (cup-length 2).
4. **Maximal 4-Manifold Cup-Length (`T^4`, Exterior Algebra `Λ*(ℝ^4)`)**:
   In `ExteriorAlgebra ℝ (Fin 4 → ℝ)`:
   - The 4-fold product `ι e₀ * ι e₁ * ι e₂ * ι e₃ ≠ 0` (cup-length ≥ 4);
   - Every 5-fold product `ι (v 0) * ι (v 1) * ι (v 2) * ι (v 3) * ι (v 4) = 0`. -/
theorem main :
    -- Part 1: Homotopy invariance, contractibility, monotonicity, and S^n (incl. S^4) bound
    (∀ (X Y : Type u) [TopologicalSpace X] [TopologicalSpace Y]
      (_e : ContinuousMap.HomotopyEquiv X Y) (k : ℕ),
      HasLSCatLe X k ↔ HasLSCatLe Y k) ∧
    (∀ (X : Type u) [TopologicalSpace X] [Nonempty X],
      HasLSCatLe X 0 ↔ ContractibleSpace X) ∧
    (∀ (X : Type u) [TopologicalSpace X] {k m : ℕ},
      k ≤ m → HasLSCatLe X k → HasLSCatLe X m) ∧
    (∀ n : ℕ, HasLSCatLe (UnitSphere n) 1) ∧
    -- Part 2: Lusternik–Schnirelmann Cup-Length Lower Bound Theorem
    (∀ (X : Type u) [TopologicalSpace X] (H : Type v) [Ring H]
      (C : RelativeCupCohomology.{u, v} X H) (k : ℕ),
      HasLSCatLe X k →
      ∀ (a : Fin (k + 1) → H), (∀ i, a i ∈ C.Htilde) →
        (List.ofFn a).prod = 0) ∧
    (∀ (X : Type u) [TopologicalSpace X] (H : Type v) [Ring H]
      (C : RelativeCupCohomology.{u, v} X H) (m : ℕ)
      (a : Fin m → H), (∀ i, a i ∈ C.Htilde) → (List.ofFn a).prod ≠ 0 →
      ∀ k : ℕ, k < m → ¬ HasLSCatLe X k) ∧
    -- Part 3: Simply-connected 4-manifold cohomology ring, intersection form & signature dichotomy
    (∀ (R : Type u) [CommRing R] (V : Type u) [AddCommGroup V] [Module R V]
      (Q : V →ₗ[R] V →ₗ[R] R),
      (∀ v w, Q v w = Q w v) →
      (∀ x y z : FourManifoldCohom R V,
        FourManifoldCohom.mul Q (FourManifoldCohom.mul Q x y) z =
        FourManifoldCohom.mul Q x (FourManifoldCohom.mul Q y z)) ∧
      (∀ x y : FourManifoldCohom R V,
        FourManifoldCohom.mul Q x y = FourManifoldCohom.mul Q y x) ∧
      (∀ x : FourManifoldCohom R V,
        FourManifoldCohom.mul Q FourManifoldCohom.one x = x) ∧
      (∀ x y z : FourManifoldCohom R V,
        x ∈ FourManifoldCohom.reduced R V →
        y ∈ FourManifoldCohom.reduced R V →
        z ∈ FourManifoldCohom.reduced R V →
        FourManifoldCohom.mul Q (FourManifoldCohom.mul Q x y) z = FourManifoldCohom.zero) ∧
      (Subsingleton V →
        (∀ x y : FourManifoldCohom R V,
          x ∈ FourManifoldCohom.reduced R V → y ∈ FourManifoldCohom.reduced R V →
          FourManifoldCohom.mul Q x y = FourManifoldCohom.zero) ∧
        (Nontrivial R → (⟨0, 0, 1⟩ : FourManifoldCohom R V) ≠ FourManifoldCohom.zero)) ∧
      ((∃ v w : V, Q v w ≠ 0) →
        ∃ x y : FourManifoldCohom R V,
          x ∈ FourManifoldCohom.reduced R V ∧ y ∈ FourManifoldCohom.reduced R V ∧
          FourManifoldCohom.mul Q x y ≠ FourManifoldCohom.zero)) ∧
    (∀ (p q : ℕ),
      (|(p : ℤ) - (q : ℤ)| ≤ (p + q : ℤ)) ∧
      (((p : ℤ) - (q : ℤ) ≠ 0 ∨ 0 < p) →
        ∃ x : FourManifoldCohom ℝ (Fin (p + q) → ℝ),
          x ∈ FourManifoldCohom.reduced ℝ (Fin (p + q) → ℝ) ∧
          FourManifoldCohom.mul (FourManifoldCohom.diagForm p q) x x ≠
            FourManifoldCohom.zero)) ∧
    -- Part 4: Maximal cup-length 4-manifold (T^4) in ExteriorAlgebra ℝ (Fin 4 → ℝ)
    (let ι := ExteriorAlgebra.ι ℝ (M := Fin 4 → ℝ)
     (ι (Pi.single 0 1) * ι (Pi.single 1 1) * ι (Pi.single 2 1) * ι (Pi.single 3 1) ≠ 0) ∧
     (∀ v : Fin 5 → (Fin 4 → ℝ),
       ι (v 0) * ι (v 1) * ι (v 2) * ι (v 3) * ι (v 4) = 0)) := by
  sorry

end OMA.S_mo_334829
