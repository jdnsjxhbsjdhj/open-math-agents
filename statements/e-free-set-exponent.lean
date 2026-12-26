import Mathlib

/-!
# Largest free (collinear) sets in planar graphs: exponent between 1/2 and 0.9859

Source: https://arxiv.org/abs/2403.17090
Credit: @Qwert-ly

An unordered vertex subset `S` of a planar graph `G` is a free set if there exists an ordering
`v₁, ..., vₛ` of `S` such that for any real numbers `x₁ < ... < xₛ` and any `y₁, ..., yₛ`,
`G` admits a plane straight-line drawing placing `vᵢ` at `(xᵢ, yᵢ)` for every `i` (Dujmović &
Morin, arXiv:2403.17090, Section 2, Definition 4; equivalent to collinear, free-collinear, and
proper-good sets by Theorem 1 of the survey). Let `α` be the supremum of exponents `β` such
that every `n`-vertex planar graph (`n ≥ 1`) has a free set of size at least `c * n ^ β` for
some constant `c > 0` independent of `n` and `G`. Known: `1 / 2 ≤ α ≤ log 22 / log 23 ≈ 0.9859`
(Dujmović 2017 / Bose et al. for the lower bound; Grünbaum–Walther 1973 via dual circumference
for the upper bound). The problem asks to improve either bound: prove `1 / 2 < α` or
`α < log 22 / log 23`.

Conventions:
- Graphs are finite simple graphs on `Fin n`.
- A plane straight-line drawing maps vertices injectively to `ℝ × ℝ` so that no vertex lies in
  the open segment of any edge and distinct edges have disjoint open segments. By Fáry's
  theorem, a finite simple graph is planar iff it admits a plane straight-line drawing.
- Requiring `1 ≤ n` in `HasFreeSetExponent` is equivalent to `∀ᶠ n` for `β ≥ 0`, since every
  nonempty planar graph has a 1-vertex free set.
-/

namespace OMA.S_e_free_set_exponent

/-- A plane straight-line drawing of `G` in `ℝ × ℝ`: vertices are placed at distinct points,
no vertex lies in the open segment of any edge, and distinct edges have disjoint open segments. -/
def IsPlaneDrawing {n : ℕ} (G : SimpleGraph (Fin n)) (pos : Fin n → ℝ × ℝ) : Prop :=
  Function.Injective pos ∧
  (∀ u v : Fin n, G.Adj u v → ∀ w : Fin n, pos w ∉ openSegment ℝ (pos u) (pos v)) ∧
  (∀ u v x y : Fin n, G.Adj u v → G.Adj x y → s(u, v) ≠ s(x, y) →
    Disjoint (openSegment ℝ (pos u) (pos v)) (openSegment ℝ (pos x) (pos y)))

/-- A finite simple graph is planar iff it admits a plane straight-line drawing (Fáry's theorem). -/
def IsPlanar {n : ℕ} (G : SimpleGraph (Fin n)) : Prop :=
  ∃ pos : Fin n → ℝ × ℝ, IsPlaneDrawing G pos

/-- An unordered vertex subset `S` of `G` is a free set (arXiv:2403.17090, Section 2,
Definition 4) if there exists an ordering `v : Fin S.card → Fin n` of `S` such that for any
strictly increasing `x : Fin S.card → ℝ` and any `y : Fin S.card → ℝ`, `G` admits a plane
straight-line drawing placing `v i` at `(x i, y i)` for all `i`. -/
def IsFreeSet {n : ℕ} (G : SimpleGraph (Fin n)) (S : Finset (Fin n)) : Prop :=
  ∃ v : Fin S.card → Fin n, Function.Injective v ∧ (∀ i, v i ∈ S) ∧
    ∀ (x : Fin S.card → ℝ), StrictMono x → ∀ (y : Fin S.card → ℝ),
      ∃ pos : Fin n → ℝ × ℝ, IsPlaneDrawing G pos ∧
        ∀ i, pos (v i) = (x i, y i)

/-- Every `n`-vertex planar graph (`n ≥ 1`) has a free set of size `Ω(n ^ β)`. -/
def HasFreeSetExponent (β : ℝ) : Prop :=
  ∃ c : ℝ, 0 < c ∧
    ∀ (n : ℕ), 1 ≤ n → ∀ (G : SimpleGraph (Fin n)), IsPlanar G →
      ∃ S : Finset (Fin n), IsFreeSet G S ∧ c * (n : ℝ) ^ β ≤ (S.card : ℝ)

/-- The largest exponent `α` such that every `n`-vertex planar graph has a free set of size
`Ω(n ^ α)`. -/
noncomputable def freeSetExponent : ℝ :=
  sSup {β : ℝ | HasFreeSetExponent β}

/-- Improve either bound on `α`: prove `1 / 2 < α` or `α < log 22 / log 23`. -/
theorem main :
    (1 / 2 : ℝ) < freeSetExponent ∨ freeSetExponent < Real.log 22 / Real.log 23 := by
  sorry

end OMA.S_e_free_set_exponent
