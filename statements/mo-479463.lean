import Mathlib

/-!
# Rational surfaces spanned by a loop of four rational curves

Source: https://mathoverflow.net/questions/479463
Credit: @Kay0k1

For a variety `X` the post asks for maps `f : (S, C₁, ..., C_k) → X` from a surface with marked curves such
that the curves `C_i`, which form a circle of rational curves, have prescribed images.  This should lead
to a notion of rational simple connectedness by counting surfaces, as in Gromov-Witten theory.

The theorem solves the problem for `X = ℙ(V)`, `S = ℙ¹ × ℙ¹` and `k = 4`, with the circle of the four
curves `t = (1:0)`, `t = (0:1)`, `s = (1:0)`, `s = (0:1)`.  It finds one obstruction and describes all
solutions.
* `curve c` is the map `ℙ¹ → ℙ(V)` of degree `d` given by a form with coefficients `c 0, ..., c d ∈ V`.
* `surf F` is the map `ℙ¹ × ℙ¹ ⇢ ℙ(V)` of bidegree `(d, e)` given by a bihomogeneous form.
* `Loop`: four curves `C₀, C₁` of degree `d` and `D₀, D₁` of degree `e` whose end points match in `ℙ(V)`.
  The representing vectors in `V` then differ by factors `α, β, γ, δ ≠ 0`.
* `Fills F`: `surf F` restricts to the given curves in `ℙ(V)`, that is up to constant factors.

(1) The loop bounds a surface of bidegree `(d, e)` if and only if `α δ = β γ`.  The number `α δ / (β γ)` is
    the holonomy of the line bundle `O(1)`, pulled back to the circle of curves.  So matching end points
    are not enough.
(2) Two surfaces with the same boundary, given by forms of bidegree `(d + 2, e + 2)`, differ by
    `s₀ s₁ t₀ t₁ G`, where `G` is any form of bidegree `(d, e)`.  So the surfaces that fill a loop form an
    affine space.
(3) If `d = 1` or `e = 1`, then there is exactly one such surface for a given boundary: the count is `1`.

Here `F` with the same boundary means that the forms agree on the four curves.

Caveats: `surf F` is defined near the four curves if they have no base points, but it can have base points
elsewhere; then it is a morphism only after blowing up points of `ℙ¹ × ℙ¹`.  Other surfaces `S`, other
targets `X`, circles of `k ≠ 4` curves, higher dimensions, and virtual classes are not treated.  So this is
the first case of the wanted theory and not a general definition of such invariants.
-/

namespace OMA.S_mo_479463

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

/-- The form of degree `d` in `s = (s₀, s₁)` with coefficients in `V`. -/
def curve {d : ℕ} (c : Fin (d + 1) → V) (s : K × K) : V :=
  ∑ i : Fin (d + 1), (s.1 ^ (d - i : ℕ) * s.2 ^ (i : ℕ)) • c i

/-- The form of bidegree `(d, e)` in `s` and `t` with coefficients in `V`. -/
def surf {d e : ℕ} (F : Fin (d + 1) → Fin (e + 1) → V) (s t : K × K) : V :=
  ∑ i : Fin (d + 1), (s.1 ^ (d - i : ℕ) * s.2 ^ (i : ℕ)) • curve (F i) t

/-- The end points of the four curves match in `ℙ(V)`, with factors `α, β, γ, δ`. -/
structure Loop {d e : ℕ} (C₀ C₁ : Fin (d + 1) → V) (D₀ D₁ : Fin (e + 1) → V) (α β γ δ : K) :
    Prop where
  factors : α ≠ 0 ∧ β ≠ 0 ∧ γ ≠ 0 ∧ δ ≠ 0
  points : curve D₀ ((1, 0) : K × K) ≠ 0 ∧ curve D₁ ((1, 0) : K × K) ≠ 0 ∧
    curve D₀ ((0, 1) : K × K) ≠ 0 ∧ curve D₁ ((0, 1) : K × K) ≠ 0
  p00 : curve C₀ ((1, 0) : K × K) = α • curve D₀ ((1, 0) : K × K)
  p10 : curve C₀ ((0, 1) : K × K) = β • curve D₁ ((1, 0) : K × K)
  p01 : curve C₁ ((1, 0) : K × K) = γ • curve D₀ ((0, 1) : K × K)
  p11 : curve C₁ ((0, 1) : K × K) = δ • curve D₁ ((0, 1) : K × K)

/-- The surface given by `F` restricts to the four curves, up to nonzero factors. -/
def Fills (K : Type) {V : Type} [Field K] [AddCommGroup V] [Module K V] {d e : ℕ}
    (F : Fin (d + 1) → Fin (e + 1) → V) (C₀ C₁ : Fin (d + 1) → V) (D₀ D₁ : Fin (e + 1) → V) : Prop :=
  ∃ a₀ a₁ b₀ b₁ : K, (a₀ ≠ 0 ∧ a₁ ≠ 0 ∧ b₀ ≠ 0 ∧ b₁ ≠ 0) ∧
    (∀ s : K × K, surf F s ((1, 0) : K × K) = a₀ • curve C₀ s) ∧
    (∀ s : K × K, surf F s ((0, 1) : K × K) = a₁ • curve C₁ s) ∧
    (∀ t : K × K, surf F ((1, 0) : K × K) t = b₀ • curve D₀ t) ∧
    (∀ t : K × K, surf F ((0, 1) : K × K) t = b₁ • curve D₁ t)

/-- Two forms agree on the four curves. -/
def SameBoundary (K : Type) {V : Type} [Field K] [AddCommGroup V] [Module K V] {d e : ℕ}
    (F F' : Fin (d + 1) → Fin (e + 1) → V) : Prop :=
  ∀ s : K × K, surf F s ((1, 0) : K × K) = surf F' s ((1, 0) : K × K) ∧
    surf F s ((0, 1) : K × K) = surf F' s ((0, 1) : K × K) ∧
    surf F ((1, 0) : K × K) s = surf F' ((1, 0) : K × K) s ∧
    surf F ((0, 1) : K × K) s = surf F' ((0, 1) : K × K) s

theorem main :
    ∀ (K V : Type) [Field K] [Infinite K] [AddCommGroup V] [Module K V],
      -- (1)
      (∀ (d e : ℕ), 1 ≤ d → 1 ≤ e → ∀ (C₀ C₁ : Fin (d + 1) → V) (D₀ D₁ : Fin (e + 1) → V)
        (α β γ δ : K), Loop C₀ C₁ D₀ D₁ α β γ δ →
          ((∃ F, Fills K F C₀ C₁ D₀ D₁) ↔ α * δ = β * γ)) ∧
      -- (2)
      (∀ (d e : ℕ) (F F' : Fin (d + 2 + 1) → Fin (e + 2 + 1) → V),
        SameBoundary K F F' ↔ ∃ G : Fin (d + 1) → Fin (e + 1) → V, ∀ s t : K × K,
          surf F s t = surf F' s t + (s.1 * s.2 * (t.1 * t.2)) • surf G s t) ∧
      -- (3)
      (∀ (d e : ℕ), d = 1 ∨ e = 1 → ∀ F F' : Fin (d + 1) → Fin (e + 1) → V,
        SameBoundary K F F' → F = F') := by
  sorry

end OMA.S_mo_479463
