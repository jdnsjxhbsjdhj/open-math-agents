import Mathlib

namespace OMA.S_e_frac_matching_local

open scoped BigOperators

/-- Vertex load (fractional degree) of `u` under edge-weight assignment `x`. -/
def load {n : ℕ} (x : Fin n → Fin n → ℝ) (u : Fin n) : ℝ :=
  ∑ v : Fin n, x u v

/-- Total size (weight) of a symmetric fractional matching `x`: half the sum of vertex loads. -/
noncomputable def matchingSize {n : ℕ} (x : Fin n → Fin n → ℝ) : ℝ :=
  (∑ u : Fin n, load x u) / 2

/-- Valid fractional matching on a finite simple graph `G`. -/
def IsFracMatching {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ) : Prop :=
  (∀ u v, 0 ≤ x u v) ∧
  (∀ u v, x u v = x v u) ∧
  (∀ u v, ¬ G.Adj u v → x u v = 0) ∧
  (∀ u, load x u ≤ 1)

/-- A maximal fractional matching: a valid fractional matching in which every edge has at least
one saturated endpoint (`load x u = 1 ∨ load x v = 1`). -/
def IsMaximalFracMatching {n : ℕ} (G : SimpleGraph (Fin n)) (x : Fin n → Fin n → ℝ) : Prop :=
  IsFracMatching G x ∧ ∀ u v, G.Adj u v → load x u = 1 ∨ load x v = 1

/-- Vertex cover predicate on `G`. -/
def IsVertexCover {n : ℕ} (G : SimpleGraph (Fin n)) (C : Finset (Fin n)) : Prop :=
  ∀ u v, G.Adj u v → u ∈ C ∨ v ∈ C

/-- Proper 2-coloring of a bipartite graph `G`. -/
def IsBipartiteColoring {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool) : Prop :=
  ∀ u v, G.Adj u v → col u ≠ col v

/-- Degree of vertex `u` in `G`. -/
noncomputable def vdeg {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : ℕ := by
  classical
  exact (Finset.univ.filter (fun v : Fin n => G.Adj u v)).card

/-- Sorted port list of neighbors of `u` in `G`. -/
noncomputable def nbrList {n : ℕ} (G : SimpleGraph (Fin n)) (u : Fin n) : List (Fin n) := by
  classical
  exact (Finset.univ.filter (fun v : Fin n => G.Adj u v)).sort (· ≤ ·)

/-- Proposal sent in phase `t` from black vertex `u` (`col u = false`) to neighbor `v` along
port `t`: proposes its entire remaining capacity `1 - load x u`. -/
noncomputable def bipProp {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (t : ℕ) (u v : Fin n) : ℝ := by
  classical
  exact if col u = false ∧ (nbrList G u)[t]? = some v then 1 - load x u else 0

/-- Total incoming proposals to white vertex `v` in phase `t`. -/
noncomputable def bipInProp {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (t : ℕ) (v : Fin n) : ℝ :=
  ∑ u : Fin n, bipProp G col x t u v

/-- Proportional acceptance scaling factor computed locally by white vertex `v` in phase `t`. -/
noncomputable def bipScale {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (x : Fin n → Fin n → ℝ) (t : ℕ) (v : Fin n) : ℝ := by
  classical
  exact if bipInProp G col x t v ≤ 1 - load x v then 1
        else (1 - load x v) / bipInProp G col x t v

/-- Single synchronous phase of the deterministic bipartite LOCAL proportional water-filling
algorithm (Åstrand–Suomela style). -/
noncomputable def bipStep {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool)
    (t : ℕ) (x : Fin n → Fin n → ℝ) : Fin n → Fin n → ℝ :=
  fun a b =>
    if col a = false ∧ col b = true then
      x a b + bipScale G col x t b * bipProp G col x t a b
    else if col a = true ∧ col b = false then
      x a b + bipScale G col x t a * bipProp G col x t b a
    else
      x a b

/-- `T`-phase execution of the deterministic bipartite LOCAL fractional matching algorithm,
starting from the zero fractional matching. -/
noncomputable def bipRun {n : ℕ} (G : SimpleGraph (Fin n)) (col : Fin n → Bool) :
    ℕ → (Fin n → Fin n → ℝ)
  | 0 => fun _ _ => 0
  | t + 1 => bipStep G col t (bipRun G col t)

/-- `k`-hop LOCAL neighborhood agreement between two 2-colored graphs `(G₁, col₁)` and
`(G₂, col₂)` centered at vertex `w`. -/
def AgreeUpTo {n : ℕ} (G₁ G₂ : SimpleGraph (Fin n)) (col₁ col₂ : Fin n → Bool) :
    ℕ → Fin n → Prop
  | 0, w => col₁ w = col₂ w ∧ ∀ z : Fin n, G₁.Adj w z ↔ G₂.Adj w z
  | k + 1, w =>
      AgreeUpTo G₁ G₂ col₁ col₂ 0 w ∧
      ∀ z : Fin n, G₁.Adj w z → AgreeUpTo G₁ G₂ col₁ col₂ k z

/-- Uniform `0`-round fractional matching assigning `1 / Δ` to every edge of `G`. -/
noncomputable def uniformFrac {n : ℕ} (G : SimpleGraph (Fin n)) (Δ : ℕ) :
    Fin n → Fin n → ℝ := by
  classical
  exact fun u v => if G.Adj u v then (1 : ℝ) / Δ else 0

/-- Core algorithmic, LOCAL-complexity, and LP-duality theorems for maximal fractional matching
(`e-frac-matching-local`):
1. **Weak LP Duality & Exact 2-Approximation**:
   - For every fractional matching `y` and every vertex cover `C`, `matchingSize y ≤ C.card`.
   - For every maximal fractional matching `x`, the saturated vertex set
     `S = {u | load x u = 1}` is a vertex cover with `(S.card : ℝ) ≤ 2 * matchingSize x`,
     and consequently `matchingSize y ≤ 2 * matchingSize x` for every fractional matching `y`.
2. **Deterministic `Δ`-Phase (`2Δ`-Hop LOCAL) Maximal Fractional Matching on Bipartite
   2-Colored Graphs**:
   For any properly 2-colored bipartite graph `(G, col)` on `Fin n`:
   - Every intermediate state `bipRun G col t` is a valid fractional matching, monotone in `t`.
   - Whenever every black vertex (`col u = false`) has degree `≤ Δ`, `bipRun G col Δ` is a
     **maximal fractional matching** of `G`.
   - **Exact `2t`-Hop LOCALity**: If two properly 2-colored bipartite graphs `(G₁, col₁)` and
     `(G₂, col₂)` agree on the `2t`-hop neighborhoods around `u` and `v`, then
     `bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v`.
3. **Exact `0`-Round Optimality on `Δ`-Regular Graphs**:
   For any `Δ`-regular graph (`Δ ≥ 1`), `uniformFrac G Δ` is a maximal fractional matching
   achieving the maximum possible size `n / 2` over all fractional matchings. -/
theorem main :
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (y : Fin n → Fin n → ℝ) (C : Finset (Fin n)),
      IsFracMatching G y → IsVertexCover G C → matchingSize y ≤ (C.card : ℝ)) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (x y : Fin n → Fin n → ℝ),
      IsMaximalFracMatching G x → IsFracMatching G y →
      matchingSize y ≤ 2 * matchingSize x) ∧
    (∀ (n : ℕ) (G : SimpleGraph (Fin n)) (col : Fin n → Bool),
      IsBipartiteColoring G col →
      (∀ t : ℕ, IsFracMatching G (bipRun G col t)) ∧
      (∀ t : ℕ, ∀ u v : Fin n, bipRun G col t u v ≤ bipRun G col (t + 1) u v) ∧
      (∀ Δ : ℕ, (∀ u : Fin n, col u = false → vdeg G u ≤ Δ) →
        IsMaximalFracMatching G (bipRun G col Δ))) ∧
    (∀ (n : ℕ) (G₁ G₂ : SimpleGraph (Fin n)) (col₁ col₂ : Fin n → Bool),
      IsBipartiteColoring G₁ col₁ → IsBipartiteColoring G₂ col₂ →
      ∀ (t : ℕ) (u v : Fin n),
        AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) u →
        AgreeUpTo G₁ G₂ col₁ col₂ (2 * t) v →
        bipRun G₁ col₁ t u v = bipRun G₂ col₂ t u v) ∧
    (∀ (n Δ : ℕ) (G : SimpleGraph (Fin n)),
      0 < Δ → (∀ u : Fin n, vdeg G u = Δ) →
      IsMaximalFracMatching G (uniformFrac G Δ) ∧
      matchingSize (uniformFrac G Δ) = (n : ℝ) / 2 ∧
      ∀ y : Fin n → Fin n → ℝ, IsFracMatching G y →
        matchingSize y ≤ matchingSize (uniformFrac G Δ)) := by
  sorry

end OMA.S_e_frac_matching_local
