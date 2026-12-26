import Mathlib

namespace OMA.S_e_topp22_minlink

/-- A point in the Euclidean plane `ℝ²`. -/
abbrev Pt := ℝ × ℝ

/-- Closed Euclidean line segment between `p` and `q`. -/
def seg (p q : Pt) : Set Pt :=
  {r : Pt | ∃ t : ℝ, 0 ≤ t ∧ t ≤ 1 ∧
    r.1 = (1 - t) * p.1 + t * q.1 ∧ r.2 = (1 - t) * p.2 + t * q.2}

/-- Mutual visibility between `p` and `q` inside a free-space domain `D ⊆ ℝ²`:
the entire closed line segment `[p, q]` lies inside `D`. -/
def Visible (D : Set Pt) (p q : Pt) : Prop :=
  seg p q ⊆ D

/-- Predicate that `D` contains a `k`-link polygonal path from `s` to `t`
(`k` consecutive line segments contained in `D`). -/
def HasLinkPath (D : Set Pt) : ℕ → Pt → Pt → Prop
  | 0, s, t => s = t ∧ s ∈ D
  | k + 1, s, t => ∃ w : Pt, HasLinkPath D k s w ∧ Visible D w t

/-- Exact minimum-link distance between `s` and `t` in domain `D` (in `ℕ∞ = ENat`),
equal to `⊤` iff no finite-link path connects `s` to `t` inside `D`. -/
noncomputable def linkDist (D : Set Pt) (s t : Pt) : ENat :=
  sInf {k : ENat | ∃ m : ℕ, k = (m : ENat) ∧ HasLinkPath D m s t}

/-- Convexity of a planar domain `D ⊆ ℝ²`: every pair of points in `D` is mutually visible. -/
def IsConvexDomain (D : Set Pt) : Prop :=
  ∀ p ∈ D, ∀ q ∈ D, Visible D p q

/-- Suri / Mitchell–Rote–Woeginger `k`-link visibility wavefront from `s` in `D`:
the set of points reachable from `s` by a polygonal path of at most `k` segments. -/
def visRegion (D : Set Pt) (s : Pt) : ℕ → Set Pt
  | 0 => {p : Pt | p = s ∧ s ∈ D}
  | k + 1 => {q : Pt | ∃ p ∈ visRegion D s k, Visible D p q}

/-- `k`-hop walk predicate in the finite visibility graph on vertex set `V : Fin n → Pt`. -/
def VisGraphWalk {n : ℕ} (D : Set Pt) (V : Fin n → Pt) : ℕ → Fin n → Fin n → Prop
  | 0, i, j => i = j ∧ V i ∈ D
  | k + 1, i, j => ∃ r : Fin n, VisGraphWalk D V k i r ∧ Visible D (V r) (V j)

/-- Explicit `k`-barrier alternating comb-maze polygonal domain in `ℝ²`:
`ℝ²` minus `k` vertical barrier rays at `x = 1, 2, …, k`, alternating between
lower barriers `{y ≤ 1}` (even indices) and upper barriers `{y ≥ 0}` (odd indices). -/
def combDomain (k : ℕ) : Set Pt :=
  {p : Pt | ∀ j : ℕ, j < k → p.1 = (j + 1 : ℝ) →
    (Even j → 1 < p.2) ∧ (Odd j → p.2 < 0)}

/-- Core geometric, metric, wavefront, and lower-bound theorems for minimum-link paths in
polygonal domains (`e-topp22-minlink`):
1. **Visibility & Link-Distance Metric Axioms**:
   `Visible` is symmetric; `linkDist D` satisfies reflexivity on `D`, symmetry, triangle
   inequality, and obstacle-removal monotonicity (`D₁ ⊆ D₂ → linkDist D₂ s t ≤ linkDist D₁ s t`).
2. **Convex & Star-Shaped Domain Characterizations**:
   - `IsConvexDomain D ↔ ∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 1`.
   - If `D` is star-shaped from `c ∈ D` (`∀ p ∈ D, Visible D c p`), then
     `∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 2`.
3. **Suri / MRW Visibility-Wavefront Layering Theorem**:
   For every `D`, `s`, `t`, `k`:
   - `t ∈ visRegion D s k ↔ HasLinkPath D k s t`;
   - `visRegion D s k ⊆ visRegion D s (k + 1)`;
   - `linkDist D s t ≤ (k : ENat) ↔ t ∈ visRegion D s k`.
4. **Finite Visibility-Graph Upper Bound**:
   Any `k`-hop walk in the visibility graph on `V : Fin n → Pt` witnesses
   `linkDist D (V i) (V j) ≤ (k : ENat)`.
5. **Exact `Θ(k)` Alternating Comb-Maze Link-Distance Separation**:
   For every `k : ℕ`, with `s = (0, 0)` and `t = ((k + 1 : ℝ), 0)` in `combDomain k`:
   - every `m`-link path from `s` to `t` requires `k ≤ 2 * m`;
   - an explicit `(k + 1)`-link path exists;
   - consequently `(((k + 1) / 2 : ℕ) : ENat) ≤ linkDist (combDomain k) s t` and
     `linkDist (combDomain k) s t ≤ ((k + 1 : ℕ) : ENat)`. -/
theorem main :
    (∀ (D : Set Pt) (p q : Pt), Visible D p q ↔ Visible D q p) ∧
    (∀ (D : Set Pt) (s : Pt), s ∈ D → linkDist D s s = 0) ∧
    (∀ (D : Set Pt) (s t : Pt), linkDist D s t = linkDist D t s) ∧
    (∀ (D : Set Pt) (s t u : Pt), linkDist D s u ≤ linkDist D s t + linkDist D t u) ∧
    (∀ (D₁ D₂ : Set Pt) (s t : Pt), D₁ ⊆ D₂ → linkDist D₂ s t ≤ linkDist D₁ s t) ∧
    (∀ (D : Set Pt), IsConvexDomain D ↔ ∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 1) ∧
    (∀ (D : Set Pt) (c : Pt), c ∈ D → (∀ p ∈ D, Visible D c p) →
      ∀ s ∈ D, ∀ t ∈ D, linkDist D s t ≤ 2) ∧
    (∀ (D : Set Pt) (s t : Pt) (k : ℕ),
      (t ∈ visRegion D s k ↔ HasLinkPath D k s t) ∧
      visRegion D s k ⊆ visRegion D s (k + 1) ∧
      (linkDist D s t ≤ (k : ENat) ↔ t ∈ visRegion D s k)) ∧
    (∀ (n k : ℕ) (D : Set Pt) (V : Fin n → Pt) (i j : Fin n),
      VisGraphWalk D V k i j → linkDist D (V i) (V j) ≤ (k : ENat)) ∧
    (∀ (k : ℕ),
      (∀ m : ℕ, HasLinkPath (combDomain k) m (0, 0) ((k + 1 : ℝ), 0) → k ≤ 2 * m) ∧
      HasLinkPath (combDomain k) (k + 1) (0, 0) ((k + 1 : ℝ), 0) ∧
      ((((k + 1) / 2 : ℕ) : ENat) ≤ linkDist (combDomain k) (0, 0) ((k + 1 : ℝ), 0)) ∧
      linkDist (combDomain k) (0, 0) ((k + 1 : ℝ), 0) ≤ ((k + 1 : ℕ) : ENat)) := by
  sorry

end OMA.S_e_topp22_minlink
