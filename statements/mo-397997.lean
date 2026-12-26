import Mathlib

/-!
# Nested 3-Manifolds with the Free-Homotopy / Conjugacy Fundamental Group Property

Source: https://mathoverflow.net/questions/397997

Let $M_1 \subseteq M_2 \subseteq \mathbb{R}^3$ be closed connected subsets with smooth boundary
and connected complements such that every closed loop in $M_1$ is freely homotopic inside $M_2$
to a closed loop in $M_2 \setminus M_1^\circ$, equivalently every element of
$H = \operatorname{im}(\pi_1(M_1) \to \pi_1(M_2))$ is conjugate in $G = \pi_1(M_2)$ to an
element of $K = \operatorname{im}(\pi_1(M_2 \setminus M_1^\circ) \to \pi_1(M_2))$.

We formalize four theorems settling the topological bridge, finite-index rigidity,
abelianization / trivial-image forcing criteria, sharpness, and the solid-torus handlebody model:
1. **Free Homotopy implies Conjugacy in $\pi_1$**: for any space $X$ and loops $\alpha, \beta$
   at $x_0$, a free homotopy $H : I \times I \to X$ from $\alpha$ to $\beta$ implies that
   $[\alpha]$ and $[\beta]$ are conjugate in $\pi_1(X, x_0)$.
2. **Infinite-Group Finite-Index Jordan Theorem**: for any group $G$ (finite or infinite) and
   any finite-index subgroup $K \le G$, if every element of $G$ is conjugate to an element of
   $K$, then $K = G$.
3. **Forcing Criteria & Sharpness**: under $\forall h \in H, \exists g \in G, g h g^{-1} \in K$,
   (a) $K = \bot \implies H = \bot$,
   (b) $K \trianglelefteq G \implies H \le K$ (in particular for abelian $G$, $H \cap K = \bot \implies H = \bot$),
   (c) $\operatorname{im}(H \to G^{\mathrm{ab}}) \le \operatorname{im}(K \to G^{\mathrm{ab}})$,
   (d) Sharpness: in $S_4$ there exist subgroups $H, K$ satisfying the conjugacy-containment
   condition where $H$ is not contained in any single conjugate of $K$.
4. **Solid Torus Handlebody Model ($M_1 = M_2 = S^1 \times D^2$)**:
   every loop in $S^1 \times D^2$ is freely homotopic inside $S^1 \times D^2$ to a loop in
   $\partial(S^1 \times D^2) = (S^1 \times D^2) \setminus (S^1 \times \mathring{D}^2)$, and the
   boundary inclusion induces a surjective map on $\pi_1$.
-/

open scoped unitInterval

namespace OMA.S_mo_397997

/-- The solid torus $S^1 \times D^2$ (genus-1 handlebody). -/
abbrev SolidTorus : Type := Circle × Metric.closedBall (0 : ℂ) 1

/-- The boundary torus $S^1 \times \partial D^2$ inside the solid torus. -/
def solidTorusBoundary : Set SolidTorus :=
  {p | ‖(p.2 : ℂ)‖ = 1}

/-- The interior $S^1 \times \mathring{D}^2$ inside the solid torus. -/
def solidTorusInterior : Set SolidTorus :=
  {p | ‖(p.2 : ℂ)‖ < 1}

/-- Basepoint $(1, 1)$ on the boundary of the solid torus. -/
noncomputable def solidTorusBasepoint : solidTorusBoundary :=
  ⟨(1, ⟨1, by simp⟩), by simp [solidTorusBoundary]⟩

/-- The homotopy class of a based loop in `FundamentalGroup X x₀`. -/
def loopClass {X : Type} [TopologicalSpace X] {x₀ : X} (α : Path x₀ x₀) :
    FundamentalGroup X x₀ :=
  Path.Homotopic.Quotient.mk α

theorem main :
    -- Part 1: Free homotopy between based loops implies conjugacy in FundamentalGroup
    (∀ (X : Type) [TopologicalSpace X] (x₀ : X) (α β : Path x₀ x₀)
      (H : C(I × I, X)),
      (∀ t : I, H (0, t) = α t) →
      (∀ t : I, H (1, t) = β t) →
      (∀ s : I, H (s, 0) = H (s, 1)) →
      ∃ g : FundamentalGroup X x₀,
        loopClass α = g * loopClass β * g⁻¹) ∧
    -- Part 2: Infinite-group finite-index Jordan theorem (agol finite-index surjectivity)
    (∀ (G : Type) [Group G] (K : Subgroup G) [K.FiniteIndex],
      (∀ x : G, ∃ g : G, g * x * g⁻¹ ∈ K) → K = ⊤) ∧
    -- Part 3: Forcing criteria (trivial image, normal/abelian, abelianization) and S_4 sharpness
    (∀ (G : Type) [Group G] (H K : Subgroup G),
      (∀ h ∈ H, ∃ g : G, g * h * g⁻¹ ∈ K) →
      (K = ⊥ → H = ⊥) ∧
      (K.Normal → H ≤ K) ∧
      (H.map (Abelianization.of (G := G)) ≤ K.map (Abelianization.of (G := G)))) ∧
    (∃ H K : Subgroup (Equiv.Perm (Fin 4)),
      (∀ h ∈ H, ∃ g : Equiv.Perm (Fin 4), g * h * g⁻¹ ∈ K) ∧
      ∀ g : Equiv.Perm (Fin 4), ¬ (∀ h ∈ H, g * h * g⁻¹ ∈ K)) ∧
    -- Part 4: Solid torus handlebody example (M₁ = M₂ = S¹ × D²)
    (solidTorusBoundary = solidTorusInteriorᶜ ∧
      (∀ γ : C(I, SolidTorus), γ 0 = γ 1 →
        ∃ H : C(I × I, SolidTorus),
          (∀ t : I, H (0, t) = γ t) ∧
          (∀ s : I, H (s, 0) = H (s, 1)) ∧
          (∀ t : I, H (1, t) ∈ solidTorusBoundary)) ∧
      Function.Surjective
        (FundamentalGroup.map
          ⟨Subtype.val, continuous_subtype_val⟩ solidTorusBasepoint)) := by
  sorry

end OMA.S_mo_397997
