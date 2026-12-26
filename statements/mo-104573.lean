import Mathlib

/-!
# Sub-Riemannian Heisenberg Group H^3: Contact Form and Bracket Generation

Source: https://mathoverflow.net/q/104573 (question title and answer 1 citing
Montgomery, A Tour of Subriemannian Geometries, Ch. 10).

The question asks for open problems in sub-Riemannian geometry, and the answers
point to Montgomery's book (whose canonical archetype is the 3D Heisenberg
group `H^3` with its contact distribution and horizontal vector fields).

We formalize the exact Lie-group, contact-form, and Hörmander bracket-generating
structure of the 3D Heisenberg group `ℍ^3` on `ℝ × ℝ × ℝ`:
1. Group law `(x₁, y₁, z₁) * (x₂, y₂, z₂) = (x₁ + x₂, y₁ + y₂, z₁ + z₂ + (x₁ y₂ - y₁ x₂)/2)`:
   associative, with identity `(0, 0, 0)` and inverse `(-x, -y, -z)`.
2. Horizontal frame and contact 1-form: at `p = (x, y, z)`, let
   `X p = (1, 0, -y/2)`, `Y p = (0, 1, x/2)`, `Z p = (0, 0, 1)`, and
   `ω p v = v.2.2 - (x * v.2.1 - y * v.1) / 2`. Then `X, Y` lie in `ker ω`
   (`ω p (X p) = 0`, `ω p (Y p) = 0`), while `ω p (Z p) = 1`.
3. Left-invariance of the horizontal frame: the differential of left translation
   `L_g(p) = g * p` pushes `X p, Y p, Z p` forward to `X (g * p), Y (g * p), Z (g * p)`.
4. Hörmander bracket-generating condition: for every `C^2` function
   `f : ℝ × ℝ × ℝ → ℝ` (with explicit partial derivatives `f_x, f_y, f_z` and
   symmetric mixed partials), the commutator `[X, Y] f = X(Y f) - Y(X f)`
   equals `Z f = f_z` (spanning all of `T_p ℝ^3` with `{X, Y, [X, Y]}`).

Not stated: Chow-Rashevskii connectivity theorem, abnormal extremals, and the
four open problems in Chapter 10 of Montgomery's book.

Credit: @yhay81
-/

namespace OMA.S_mo_104573

/-- Heisenberg group multiplication on `ℝ × ℝ × ℝ`. -/
noncomputable def heisMul (g p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (g.1 + p.1, g.2.1 + p.2.1, g.2.2 + p.2.2 + (g.1 * p.2.1 - g.2.1 * p.1) / 2)

/-- Left-invariant horizontal vector field `X = ∂_x - (y/2) ∂_z`. -/
noncomputable def vecX (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (1, 0, -p.2.1 / 2)

/-- Left-invariant horizontal vector field `Y = ∂_y + (x/2) ∂_z`. -/
noncomputable def vecY (p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 1, p.1 / 2)

/-- Central Reeb vector field `Z = ∂_z`. -/
def vecZ (_p : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (0, 0, 1)

/-- Contact 1-form `ω = dz - (x dy - y dx)/2`. -/
noncomputable def contactForm (p v : ℝ × ℝ × ℝ) : ℝ :=
  v.2.2 - (p.1 * v.2.1 - p.2.1 * v.1) / 2

/-- Jacobian pushforward of a tangent vector `v` by left translation `L_g`. -/
noncomputable def leftPush (g v : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (v.1, v.2.1, v.2.2 + (g.1 * v.2.1 - g.2.1 * v.1) / 2)

theorem main : (∀ g h p : ℝ × ℝ × ℝ, heisMul (heisMul g h) p = heisMul g (heisMul h p) ∧ heisMul g (0, 0, 0) = g ∧ heisMul (0, 0, 0) g = g ∧ heisMul g (-g.1, -g.2.1, -g.2.2) = (0, 0, 0) ∧ heisMul (-g.1, -g.2.1, -g.2.2) g = (0, 0, 0)) ∧ (∀ p : ℝ × ℝ × ℝ, contactForm p (vecX p) = 0 ∧ contactForm p (vecY p) = 0 ∧ contactForm p (vecZ p) = 1) ∧ (∀ g p : ℝ × ℝ × ℝ, leftPush g (vecX p) = vecX (heisMul g p) ∧ leftPush g (vecY p) = vecY (heisMul g p) ∧ leftPush g (vecZ p) = vecZ (heisMul g p)) ∧ (∀ (x y fxy fxz fyz fzz fz : ℝ), (fxy + (x / 2) * fxz + (1 / 2) * fz - (y / 2) * (fyz + (x / 2) * fzz)) - (fxy - (y / 2) * fyz - (1 / 2) * fz + (x / 2) * (fxz - (y / 2) * fzz)) = fz) := by sorry

end OMA.S_mo_104573
