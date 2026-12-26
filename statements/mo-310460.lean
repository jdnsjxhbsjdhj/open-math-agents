import Mathlib

/-!
# Generating a Penrose tessellation around a given tile (MathOverflow 310460)

Source: <https://mathoverflow.net/questions/310460>

The question asks, starting from a given Penrose rhombus tile (a thin rhombus):
1. How to write an algorithm generating the `n`-th tile of a spiraling Penrose tessellation around
   the starting tile; and
2. Whether there is a closed-form formula for the resulting binary sequence `s(n)` of tile types
   (`1` = fat rhombus, `0` = thin rhombus).

## Encoding

We formalise N. G. de Bruijn's (1981) algebraic pentagrid construction of Penrose P3 rhombus
tilings of the plane:
* `starVec j = exp(2πi j / 5)` (`j : Fin 5`) are the five unit star vectors.
* `IsRegularPentagrid γ` requires de Bruijn's zero-sum condition `∑ j, γ j = 0` and regularity
  (no three grid lines from distinct families are concurrent).
* Each tile `q : TileIx` corresponds to the intersection of two pentagrid lines `(r, kr)` and
  `(s, ks)` (`r < s`), with closed-form intersection coordinate `gridIntersect γ q : ℂ`,
  tile type `isFat q : Bool` (`true` for `72°`/`108°` fat rhombi, `false` for `36°`/`144°` thin
  rhombi), de Bruijn integer corner 5-tuples `tileCornerCode γ q er es : Fin 5 → ℤ`, and vertex
  coordinates `dualPoint (tileCornerCode γ q er es) : ℂ`.
* `RealizesStartTile γ` requires `γ` to be a regular Penrose P3 pentagrid containing the fixed
  starting thin rhombus `startTile = ((0, 2), 0, 0)` at the origin with its canonical corner
  5-tuples (and hence identical vertices in `ℂ` and identical Penrose matching-rule vertex
  indices `{2, 3, 3, 4}`).
* `IsRadialEnum γ e` specifies a radial-spiral enumeration `e : ℕ ≃ TileIx` starting at
  `startTile` in non-decreasing Euclidean distance from the origin.
* `IsPositiveRibbonEnum γ seq` specifies the canonical edge-to-edge positive ribbon walk along
  grid line `(0, 0)` starting at `startTile`.

Because the question illustrates the spiral tie-breaking rule only in pictures (and, as noted in
the MathOverflow comments, a single starting tile admits many valid Penrose extensions), `main`
establishes both halves of the answer:
1. **Algorithmic generation and validity**: every regular pentagrid realizing `startTile` yields
   unit rhombi whose vertices all satisfy de Bruijn's P3 matching-rule invariant
   `1 ≤ ∑ j, n_j ≤ 4`, admits a radial-spiral enumeration `ℕ ≃ TileIx` outward from `startTile`,
   and admits the canonical edge-adjacent positive ribbon walk.
2. **Immediate edge-neighbor non-uniqueness**: there exist two regular pentagrids realizing the
   exact same `startTile` such that in the first all four edge-adjacent neighbors of `startTile`
   are fat (matching the `1, 1, 1, 1` opening in the question), while in the second `startTile`
   has a thin edge-adjacent neighbor.
3. **Uncountable non-uniqueness of tile-type sequences**: the set of binary tile-type sequences
   `n ↦ isFat (seq n)` along the canonical positive ribbon through `startTile` across all regular
   Penrose P3 pentagrids realizing `startTile` is uncountable, so no single formula (nor any
   countable family of formulas) determines the sequence from the starting tile alone.
-/

namespace OMA.S_mo_310460

/-- The five unit star vectors `ζ_j = exp(2πi j / 5)` of de Bruijn's pentagrid. -/
noncomputable def starVec (j : Fin 5) : ℂ :=
  Complex.exp (2 * Real.pi * Complex.I * (j.val : ℂ) / 5)

/-- The `j`-th pentagrid coordinate `Re(z * conj(ζ_j)) + γ_j`. -/
noncomputable def gridCoord (γ : Fin 5 → ℝ) (j : Fin 5) (z : ℂ) : ℝ :=
  (z * starRingEnd ℂ (starVec j)).re + γ j

/-- A shift vector `γ : Fin 5 → ℝ` defines a regular Penrose P3 pentagrid if `∑ j, γ j = 0`
(de Bruijn's zero-sum condition) and no three grid lines from distinct families are concurrent. -/
def IsRegularPentagrid (γ : Fin 5 → ℝ) : Prop :=
  (∑ j : Fin 5, γ j) = 0 ∧
  ∀ (r s t : Fin 5), r ≠ s → r ≠ t → s ≠ t →
    ∀ (kr ks kt : ℤ) (z : ℂ),
      ¬ (gridCoord γ r z = kr ∧ gridCoord γ s z = ks ∧ gridCoord γ t z = kt)

/-- Ordered pairs of distinct pentagrid families `r < s`. -/
abbrev GridPair := {p : Fin 5 × Fin 5 // p.1 < p.2}

/-- Index of a dual Penrose rhombus tile: two distinct grid families `r < s` and integer line
indices `(kr, ks)`. -/
abbrev TileIx := GridPair × ℤ × ℤ

/-- Tile type of a Penrose rhombus: `true` (`1`) for a fat rhombus (`72°`/`108°`, adjacent
families mod 5), `false` (`0`) for a thin rhombus (`36°`/`144°`, non-adjacent families mod 5). -/
def isFat (q : TileIx) : Bool :=
  q.1.1.2.val - q.1.1.1.val == 1 || q.1.1.2.val - q.1.1.1.val == 4

/-- Closed-form intersection point in `ℂ` of the pentagrid lines `(r, kr)` and `(s, ks)`. -/
noncomputable def gridIntersect (γ : Fin 5 → ℝ) (q : TileIx) : ℂ :=
  let r := q.1.1.1
  let s := q.1.1.2
  let cr := (q.2.1 : ℝ) - γ r
  let cs := (q.2.2 : ℝ) - γ s
  let ar := (starVec r).re
  let br := (starVec r).im
  let as_ := (starVec s).re
  let bs := (starVec s).im
  let det := ar * bs - br * as_
  ⟨(cr * bs - br * cs) / det, (ar * cs - cr * as_) / det⟩

/-- The de Bruijn integer 5-tuple of a corner `(er, es) ∈ Fin 2 × Fin 2` of the dual rhombus
tile `q`. -/
noncomputable def tileCornerCode (γ : Fin 5 → ℝ) (q : TileIx) (er es : Fin 2) : Fin 5 → ℤ :=
  let r := q.1.1.1
  let s := q.1.1.2
  let z := gridIntersect γ q
  fun j =>
    if j = r then q.2.1 + er.val
    else if j = s then q.2.2 + es.val
    else Int.ceil (gridCoord γ j z)

/-- The complex plane vertex corresponding to a de Bruijn integer 5-tuple `n`. -/
noncomputable def dualPoint (n : Fin 5 → ℤ) : ℂ :=
  ∑ j : Fin 5, (n j : ℂ) * starVec j

/-- The finite set of the four de Bruijn corner 5-tuples of tile `q`. -/
noncomputable def tileCornerCodes (γ : Fin 5 → ℝ) (q : TileIx) : Finset (Fin 5 → ℤ) :=
  Finset.image (fun e : Fin 2 × Fin 2 => tileCornerCode γ q e.1 e.2) Finset.univ

/-- Two distinct tiles are edge-adjacent if they share at least two de Bruijn corner 5-tuples
(an entire rhombus edge with matching Penrose vertex indices). -/
def EdgeAdjacent (γ : Fin 5 → ℝ) (q₁ q₂ : TileIx) : Prop :=
  q₁ ≠ q₂ ∧ 2 ≤ (tileCornerCodes γ q₁ ∩ tileCornerCodes γ q₂).card

/-- The fixed starting thin rhombus `((0, 2), 0, 0)` (`isFat startTile = false`). -/
def startTile : TileIx :=
  (⟨(0, 2), by decide⟩, 0, 0)

/-- The canonical de Bruijn corner 5-tuples of `startTile` (with vertex indices `{2, 3, 3, 4}`). -/
def startCornerCode (er es : Fin 2) : Fin 5 → ℤ :=
  fun j =>
    if j = 0 then (er.val : ℤ)
    else if j = 2 then (es.val : ℤ)
    else if j = 1 || j = 3 then 1
    else 0

/-- `γ` is a regular Penrose P3 pentagrid realizing the fixed starting thin rhombus `startTile`
at the origin with its canonical corner 5-tuples. -/
def RealizesStartTile (γ : Fin 5 → ℝ) : Prop :=
  IsRegularPentagrid γ ∧
  gridIntersect γ startTile = 0 ∧
  ∀ er es : Fin 2, tileCornerCode γ startTile er es = startCornerCode er es

/-- A radial-spiral enumeration of all tiles of the pentagrid tiling `γ` starting at `startTile`,
ordered by non-decreasing Euclidean distance from the origin. -/
def IsRadialEnum (γ : Fin 5 → ℝ) (e : ℕ ≃ TileIx) : Prop :=
  e 0 = startTile ∧ ∀ m n : ℕ, m ≤ n → ‖gridIntersect γ (e m)‖ ≤ ‖gridIntersect γ (e n)‖

/-- The canonical positive ribbon enumeration of all tiles on the nonnegative ray of grid line
`(0, 0)` starting at `startTile`, ordered by strictly increasing imaginary part. -/
def IsPositiveRibbonEnum (γ : Fin 5 → ℝ) (seq : ℕ → TileIx) : Prop :=
  seq 0 = startTile ∧
  (∀ n : ℕ, (seq n).1.1.1 = 0 ∧ (seq n).2.1 = 0) ∧
  (∀ n : ℕ, (gridIntersect γ (seq n)).im < (gridIntersect γ (seq (n + 1))).im) ∧
  (∀ q : TileIx, q.1.1.1 = 0 → q.2.1 = 0 → 0 ≤ (gridIntersect γ q).im → ∃ n : ℕ, seq n = q)

theorem main :
    (∀ γ : Fin 5 → ℝ, RealizesStartTile γ →
      (∀ (q : TileIx) (er es : Fin 2),
        1 ≤ ∑ j : Fin 5, tileCornerCode γ q er es j ∧
        ∑ j : Fin 5, tileCornerCode γ q er es j ≤ 4) ∧
      (∀ (q : TileIx) (er es : Fin 2),
        ‖dualPoint (tileCornerCode γ q 1 es) - dualPoint (tileCornerCode γ q 0 es)‖ = 1 ∧
        ‖dualPoint (tileCornerCode γ q er 1) - dualPoint (tileCornerCode γ q er 0)‖ = 1) ∧
      (∃ e : ℕ ≃ TileIx, IsRadialEnum γ e) ∧
      (∃ seq : ℕ → TileIx, IsPositiveRibbonEnum γ seq ∧
        ∀ n : ℕ, EdgeAdjacent γ (seq n) (seq (n + 1)))) ∧
    (∃ γ₁ γ₂ : Fin 5 → ℝ,
      RealizesStartTile γ₁ ∧ RealizesStartTile γ₂ ∧
      (∃ S : Finset TileIx, S.card = 4 ∧
        ∀ q : TileIx, q ∈ S ↔ EdgeAdjacent γ₁ startTile q) ∧
      (∀ q : TileIx, EdgeAdjacent γ₁ startTile q → isFat q = true) ∧
      (∃ q : TileIx, EdgeAdjacent γ₂ startTile q ∧ isFat q = false)) ∧
    ¬ Set.Countable {s : ℕ → Bool |
      ∃ (γ : Fin 5 → ℝ) (seq : ℕ → TileIx),
        RealizesStartTile γ ∧ IsPositiveRibbonEnum γ seq ∧ s = fun n => isFat (seq n)} := by
  sorry

end OMA.S_mo_310460
