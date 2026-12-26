import Mathlib

/-!
# Milnor Fibration and Fiber-Closure Structure of Torus Knots in S³

Source: https://mathoverflow.net/questions/473650

We formalize the explicit Milnor fibration of every `(p, q)`-torus knot `K_{p,q} ⊂ S³ ⊂ ℂ²`
(`p, q ≥ 1`, including the unknot `(1, 1)` and trefoil `(2, 3)`) and prove:
1. Well-definedness, continuity, and surjectivity of the Milnor map
   `Φ_{p,q}(z, w) = (z^p + w^q) / ‖z^p + w^q‖ : S³ \ K_{p,q} → S¹`.
2. Explicit `S¹`-equivariant flow `flow p q θ (z, w) = (e^{iqθ} z, e^{ipθ} w)` giving
   explicit local trivializations `(-π, π) × F_{u₀} ≃ Φ_{p,q}⁻¹(S¹ \ {-u₀})` over every
   slit circle `S¹ \ {-u₀}` and geometric monodromy of period dividing `pq`.
3. Exact fiber closure / boundary behavior near the knot: for every `u ∈ S¹`,
   `closure (F_u) = F_u ∪ K_{p,q}` in `ℂ²` (and `S³`).
4. Covering-lift decomposition of fibers under `z ↦ z^n` on `S¹`.
-/

namespace OMA.S_mo_473650

noncomputable section

/-- The unit 3-sphere `S³ = {(z, w) ∈ ℂ² | ‖z‖² + ‖w‖² = 1}`. -/
def sphere3 : Set (ℂ × ℂ) :=
  {x | ‖x.1‖ ^ 2 + ‖x.2‖ ^ 2 = 1}

/-- The unit circle `S¹ = {u ∈ ℂ | ‖u‖ = 1}`. -/
def sphere1 : Set ℂ :=
  {u | ‖u‖ = 1}

/-- The `(p, q)`-torus knot (or link) `K_{p,q} = {(z, w) ∈ S³ | z^p + w^q = 0}`. -/
def torusKnot (p q : ℕ) : Set (ℂ × ℂ) :=
  {x | x ∈ sphere3 ∧ x.1 ^ p + x.2 ^ q = 0}

/-- The Milnor fibration map `Φ_{p,q}(z, w) = (z^p + w^q) / ‖z^p + w^q‖`. -/
def milnorMap (p q : ℕ) (x : ℂ × ℂ) : ℂ :=
  (x.1 ^ p + x.2 ^ q) / (‖x.1 ^ p + x.2 ^ q‖ : ℂ)

/-- The Milnor fiber `F_u = Φ_{p,q}⁻¹(u) ⊂ S³ \ K_{p,q}`. -/
def milnorFiber (p q : ℕ) (u : ℂ) : Set (ℂ × ℂ) :=
  {x | x ∈ sphere3 ∧ x.1 ^ p + x.2 ^ q ≠ 0 ∧ milnorMap p q x = u}

/-- The weighted `S¹`-action `Ψ_{p,q}(θ)(z, w) = (e^{iqθ} z, e^{ipθ} w)` on `S³`. -/
def milnorFlow (p q : ℕ) (θ : ℝ) (x : ℂ × ℂ) : ℂ × ℂ :=
  (Complex.exp (((q : ℝ) * θ : ℝ) * Complex.I) * x.1,
   Complex.exp (((p : ℝ) * θ : ℝ) * Complex.I) * x.2)

/-- The geometric monodromy `h_{p,q}(z, w) = Ψ_{p,q}(2π / (pq))(z, w)` on the Milnor fiber. -/
def monodromy (p q : ℕ) (x : ℂ × ℂ) : ℂ × ℂ :=
  milnorFlow p q (2 * Real.pi / ((p : ℝ) * (q : ℝ))) x

/-- Main theorem on Milnor fibrations of `(p, q)`-torus knots and fiber-bundle covering lifts:
1. For every `p, q ≥ 1`, `Φ_{p,q}` maps `S³ \ K_{p,q}` continuously and surjectively onto `S¹`.
2. For every `u₀ ∈ S¹`, `Ψ_{p,q}` defines an explicit local trivialization bijection between
   `(-π, π) × F_{u₀}` and `{y ∈ S³ \ K_{p,q} | Φ_{p,q}(y) ≠ -u₀}` intertwining `Φ_{p,q}` with
   `θ ↦ e^{iθ} u₀`, and `monodromy p q` preserves every fiber `F_u` with `(monodromy p q)^[p*q] = id`.
3. For every `p, q ≥ 1` and `u ∈ S¹`, the closure of the fiber `F_u` is exactly `F_u ∪ K_{p,q}`.
4. For any lift `q` of `p : X → ℂ` through `z ↦ z^n`, each fiber `p⁻¹(u)` decomposes into
   pairwise disjoint fibers `q⁻¹(ζ)` over the `n`-th roots `ζ^n = u`. -/
theorem main :
    (∀ p q : ℕ, 1 ≤ p → 1 ≤ q →
      -- (1) Well-defined, continuous on `S³ \ K_{p,q}`, surjective onto `S¹`
      (∀ x ∈ sphere3 \ torusKnot p q, milnorMap p q x ∈ sphere1) ∧
      ContinuousOn (milnorMap p q) (sphere3 \ torusKnot p q) ∧
      (∀ u ∈ sphere1, (milnorFiber p q u).Nonempty) ∧
      -- (2) Explicit local trivialization over `S¹ \ {-u₀}` and finite-order monodromy
      (∀ u₀ ∈ sphere1,
        (∀ θ ∈ Set.Ioo (-Real.pi) Real.pi, ∀ x ∈ milnorFiber p q u₀,
          let y := milnorFlow p q (θ / ((p : ℝ) * (q : ℝ))) x
          y ∈ sphere3 \ torusKnot p q ∧
          milnorMap p q y = Complex.exp ((θ : ℂ) * Complex.I) * u₀ ∧
          milnorMap p q y ≠ -u₀) ∧
        (∀ y ∈ sphere3 \ torusKnot p q, milnorMap p q y ≠ -u₀ →
          ∃! pθ : ℝ × (ℂ × ℂ),
            pθ.1 ∈ Set.Ioo (-Real.pi) Real.pi ∧
            pθ.2 ∈ milnorFiber p q u₀ ∧
            milnorFlow p q (pθ.1 / ((p : ℝ) * (q : ℝ))) pθ.2 = y)) ∧
      (∀ u ∈ sphere1, ∀ x ∈ milnorFiber p q u,
        monodromy p q x ∈ milnorFiber p q u ∧ (monodromy p q)^[p * q] x = x) ∧
      -- (3) Exact fiber closure near the knot: `closure F_u = F_u ∪ K_{p,q}`
      (∀ u ∈ sphere1, closure (milnorFiber p q u) = milnorFiber p q u ∪ torusKnot p q)) ∧
    -- (4) Covering-lift fiber decomposition under `z ↦ z^n`
    (∀ (X : Type) (p q : X → ℂ) (n : ℕ),
      (∀ x, p x = (q x) ^ n) →
      ∀ u : ℂ,
        p ⁻¹' {u} = ⋃ ζ ∈ {z : ℂ | z ^ n = u}, q ⁻¹' {ζ} ∧
        Set.PairwiseDisjoint {z : ℂ | z ^ n = u} (fun ζ => q ⁻¹' {ζ})) := by
  sorry

end

end OMA.S_mo_473650
