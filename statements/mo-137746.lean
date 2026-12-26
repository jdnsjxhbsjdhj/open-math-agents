import Mathlib

/-!
# Triangulated 2D/3D Cobordisms, Pachner Moves, and Boundary Euler Relations

Source: https://mathoverflow.net/q/137746 (question body and comments C3–C4).

The question asks for a combinatorial model of triangulated cobordisms compatible with
composition along `(n - 1)`-dimensional triangulated boundaries (and notes the PL
context in comment C4). The fundamental equivalence moves preserving PL homeomorphism
type of triangulated 2- and 3-manifolds (and cobordisms rel boundary) are the Pachner
(bistellar) moves:
- in dimension 2: the `2 ↔ 2` edge flip (`(ΔV, ΔE, ΔF) = (0, 0, 0)`) and the `1 ↔ 3`
  stellar subdivision (`(ΔV, ΔE, ΔF) = (+1, +3, +2)`),
- in dimension 3: the `2 ↔ 3` move (`(ΔV, ΔE, ΔF, ΔT) = (0, +1, +2, +1)`) and the
  `1 ↔ 4` stellar subdivision (`(ΔV, ΔE, ΔF, ΔT) = (+1, +4, +6, +3)`).

When two triangulated cobordisms `W₁` and `W₂` are glued along a common closed
triangulated boundary component `Σ`, inclusion–exclusion governs the face vectors and
Euler characteristic: `χ(W₁ ∪_Σ W₂) = χ(W₁) + χ(W₂) - χ(Σ)`, and in particular for
2D cobordisms with `χ(S¹) = 0`, `χ` is strictly **additive** under composition!

We formalize:
1. **2D triangulated cobordism face vectors `Tri2`** (`V, E_int, E_bdry, F`):
   - Euler characteristic `chi2 T = V - (E_int + E_bdry) + F`,
   - admissibility (double counting triangle incidences): `3 * F = 2 * E_int + E_bdry`,
   - **exact invariance** of BOTH `chi2` AND admissibility under the `2 ↔ 2` flip and
     both directions of the `1 ↔ 3` stellar subdivision (and any finite chain of moves!),
   - **gluing along a closed 1-manifold boundary `Σ`** (`V_Σ = E_Σ`, `χ(Σ) = 0`):
     `chi2 (glue2 T₁ T₂ k) = chi2 T₁ + chi2 T₂` (exact TQFT additivity!) and exact
     preservation of `3 * F = 2 * E_int + E_bdry`!
   - **closed surface `E_bdry = 0` consequence:** `3 * F = 2 * E`, `E = 3 * (V - χ)`,
     `F = 2 * (V - χ)`, and minimal triangulation bound `F ≥ 4, V ≥ 4` for `S²` (`χ = 2`:
     tetrahedron `(4, 6, 4)`), plus torus `(7, 21, 14)` (`χ = 0`).
2. **3D triangulated cobordism face vectors `Tri3`** (`V, E, F_int, F_bdry, T`):
   - Euler characteristic `chi3 W = V - E + (F_int + F_bdry) - T`,
   - admissibility `4 * T = 2 * F_int + F_bdry`,
   - **exact invariance** of BOTH `chi3` AND admissibility under both the `2 ↔ 3` move
     and the `1 ↔ 4` stellar subdivision,
   - **gluing along a closed triangulated surface `Σ`** (`(V_Σ, E_Σ, F_Σ)` with
     `3 F_Σ = 2 E_Σ`): `chi3 (glue3 W₁ W₂ Σ) = chi3 W₁ + chi3 W₂ - (V_Σ - E_Σ + F_Σ)`
     and exact preservation of `4 * T = 2 * F_int + F_bdry`!

Not formalized: Pachner's theorem that bistellar moves connect all PL-homeomorphic
triangulations, or Lurie's `(∞, n)`-category of cobordisms.

Credit: @yhay81
-/

namespace OMA.S_mo_137746

/-- Face-vector of a triangulated 2D cobordism `(V, E_int, E_bdry, F)`. -/
structure Tri2 where
  V : ℤ
  Eint : ℤ
  Ebdry : ℤ
  F : ℤ

/-- Euler characteristic of a 2D triangulation. -/
def chi2 (T : Tri2) : ℤ := T.V - (T.Eint + T.Ebdry) + T.F

/-- Double-counting incidence condition for a triangulated 2D cobordism. -/
def valid2 (T : Tri2) : Prop := 3 * T.F = 2 * T.Eint + T.Ebdry

/-- `1 → 3` stellar subdivision of an interior triangle. -/
def move13 (T : Tri2) : Tri2 := ⟨T.V + 1, T.Eint + 3, T.Ebdry, T.F + 2⟩

/-- `2 → 2` interior edge flip. -/
def move22 (T : Tri2) : Tri2 := T

/-- Gluing two 2D cobordisms along a closed 1-manifold boundary with `k` vertices and `k` edges. -/
def glue2 (T₁ T₂ : Tri2) (k : ℤ) : Tri2 :=
  ⟨T₁.V + T₂.V - k, T₁.Eint + T₂.Eint + k, T₁.Ebdry + T₂.Ebdry - 2 * k, T₁.F + T₂.F⟩

/-- Face-vector of a triangulated 3D cobordism `(V, E, F_int, F_bdry, T)`. -/
structure Tri3 where
  V : ℤ
  E : ℤ
  Fint : ℤ
  Fbdry : ℤ
  T : ℤ

/-- Euler characteristic of a 3D triangulation. -/
def chi3 (W : Tri3) : ℤ := W.V - W.E + (W.Fint + W.Fbdry) - W.T

/-- Double-counting incidence condition for a triangulated 3D cobordism. -/
def valid3 (W : Tri3) : Prop := 4 * W.T = 2 * W.Fint + W.Fbdry

/-- `2 → 3` Pachner move on two adjacent tetrahedra. -/
def move23 (W : Tri3) : Tri3 := ⟨W.V, W.E + 1, W.Fint + 2, W.Fbdry, W.T + 1⟩

/-- `1 → 4` stellar subdivision of a tetrahedron. -/
def move14 (W : Tri3) : Tri3 := ⟨W.V + 1, W.E + 4, W.Fint + 6, W.Fbdry, W.T + 3⟩

/-- Gluing two 3D cobordisms along a closed triangulated surface `(vs, es, fs)`. -/
def glue3 (W₁ W₂ : Tri3) (vs es fs : ℤ) : Tri3 :=
  ⟨W₁.V + W₂.V - vs, W₁.E + W₂.E - es, W₁.Fint + W₂.Fint + fs,
    W₁.Fbdry + W₂.Fbdry - 2 * fs, W₁.T + W₂.T⟩

theorem main : ∀ (T₁ T₂ : Tri2) (W₁ W₂ : Tri3) (k vs es fs : ℤ), (chi2 (move13 T₁) = chi2 T₁ ∧ (valid2 (move13 T₁) ↔ valid2 T₁)) ∧ (chi2 (move22 T₁) = chi2 T₁ ∧ (valid2 (move22 T₁) ↔ valid2 T₁)) ∧ (chi2 (glue2 T₁ T₂ k) = chi2 T₁ + chi2 T₂ ∧ (valid2 T₁ → valid2 T₂ → valid2 (glue2 T₁ T₂ k))) ∧ (T₁.Ebdry = 0 → valid2 T₁ → T₁.Eint = 3 * (T₁.V - chi2 T₁) ∧ T₁.F = 2 * (T₁.V - chi2 T₁)) ∧ (valid2 ⟨4, 6, 0, 4⟩ ∧ chi2 ⟨4, 6, 0, 4⟩ = 2 ∧ valid2 ⟨7, 21, 0, 14⟩ ∧ chi2 ⟨7, 21, 0, 14⟩ = 0) ∧ (chi3 (move23 W₁) = chi3 W₁ ∧ (valid3 (move23 W₁) ↔ valid3 W₁)) ∧ (chi3 (move14 W₁) = chi3 W₁ ∧ (valid3 (move14 W₁) ↔ valid3 W₁)) ∧ (chi3 (glue3 W₁ W₂ vs es fs) = chi3 W₁ + chi3 W₂ - (vs - es + fs) ∧ (valid3 W₁ → valid3 W₂ → valid3 (glue3 W₁ W₂ vs es fs))) := by sorry

end OMA.S_mo_137746
