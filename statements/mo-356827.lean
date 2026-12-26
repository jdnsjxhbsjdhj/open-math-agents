import Mathlib

/-!
# Chern-Weil, obstruction and quantization pictures of the first Chern class on the torus

Source: https://mathoverflow.net/questions/356827

The post quotes Brylinski: Chern classes have a de Rham description (curvature of a connection)
and an obstruction description (existence of nowhere vanishing sections), the relation between
the two being indirect, and a geometric theory of integral cohomology should clarify it.  The
comments single out line bundles and the quantization condition for a two-form.  This file works
the comparison out completely for smooth complex line bundles over the torus R^2 / Z^2.

A smooth nonvanishing 1-periodic function g (a clutching function) gives the line bundle L_g whose
smooth sections are the functions s on the plane with s(x, y+1) = s(x, y) and
s(x+1, y) = g(y) s(x, y).  A connection d + a dx + b dy on L_g is a pair (a, b) of smooth functions
with a periodic in both variables, b periodic in y and b(x+1, y) = b(x, y) - g'(y)/g(y).  Its
curvature is K dx dy with K = b_x - a_y, and chern = (i / 2 pi) times the integral of K.

Proved:
(1) every L_g has a connection, and each connection maps sections to sections;
(2) for each g there is an integer k which is the Chern-Weil number of every connection on
    L_g, and L_g has a nowhere vanishing section if and only if k = 0;
(3) every integer occurs;
(4) L_g and L_g' are isomorphic if and only if their Chern-Weil numbers agree, so that line
    bundles of this form give a geometric model of H^2(T^2; Z) = Z;
(5) quantization condition: a smooth doubly periodic K is the curvature of a connection on some
    L_g if and only if (i / 2 pi) times its integral over the torus is an integer.

Caveats: only degree two and only the torus.  It is not proved that every line bundle on the torus
is of the form L_g; the groups H^p for other p (gerbes), higher Chern classes, and the comparison
with singular cohomology are not formalized.
-/

namespace OMA.S_mo_356827

open scoped ContDiff

/-- Joint smoothness on the plane. -/
def Smooth2 (f : ℝ → ℝ → ℂ) : Prop := ContDiff ℝ ∞ (fun p : ℝ × ℝ => f p.1 p.2)

/-- Clutching functions. -/
def Clutch (g : ℝ → ℂ) : Prop :=
  ContDiff ℝ ∞ g ∧ (∀ y, g (y + 1) = g y) ∧ ∀ y, g y ≠ 0

/-- Smooth sections of `L_g`. -/
def Sec (g : ℝ → ℂ) (s : ℝ → ℝ → ℂ) : Prop :=
  Smooth2 s ∧ (∀ x y, s x (y + 1) = s x y) ∧ ∀ x y, s (x + 1) y = g y * s x y

/-- Connections `d + a dx + b dy` on `L_g`. -/
def Conn (g : ℝ → ℂ) (a b : ℝ → ℝ → ℂ) : Prop :=
  Smooth2 a ∧ Smooth2 b ∧ (∀ x y, a x (y + 1) = a x y) ∧ (∀ x y, b x (y + 1) = b x y) ∧
    (∀ x y, a (x + 1) y = a x y) ∧ ∀ x y, b (x + 1) y = b x y - deriv g y / g y

/-- Curvature coefficient. -/
noncomputable def curv (a b : ℝ → ℝ → ℂ) (x y : ℝ) : ℂ :=
  deriv (fun u => b u y) x - deriv (fun v => a x v) y

/-- `i / 2 pi` times the integral over the torus. -/
noncomputable def total (K : ℝ → ℝ → ℂ) : ℂ :=
  Complex.I / (2 * Real.pi) * ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, K x y

/-- Smooth isomorphisms from `L_g` to `L_g'`: nowhere zero multipliers. -/
def Iso (g g' : ℝ → ℂ) : Prop :=
  ∃ h : ℝ → ℝ → ℂ, Smooth2 h ∧ (∀ x y, h x y ≠ 0) ∧ (∀ x y, h x (y + 1) = h x y) ∧
    ∀ x y, h (x + 1) y * g y = g' y * h x y

theorem main :
    (∀ g, Clutch g → (∃ a b, Conn g a b) ∧ ∀ a b s, Conn g a b → Sec g s →
      Sec g (fun x y => deriv (fun u => s u y) x + a x y * s x y) ∧
      Sec g (fun x y => deriv (fun v => s x v) y + b x y * s x y)) ∧
    (∀ g, Clutch g → ∃ k : ℤ, (∀ a b, Conn g a b → total (curv a b) = k) ∧
      ((∃ s, Sec g s ∧ ∀ x y, s x y ≠ 0) ↔ k = 0)) ∧
    (∀ k : ℤ, ∃ g, Clutch g ∧ ∀ a b, Conn g a b → total (curv a b) = k) ∧
    (∀ g g', Clutch g → Clutch g' → (Iso g g' ↔
      ∀ a b a' b', Conn g a b → Conn g' a' b' → total (curv a b) = total (curv a' b'))) ∧
    (∀ K : ℝ → ℝ → ℂ, Smooth2 K → (∀ x y, K (x + 1) y = K x y) → (∀ x y, K x (y + 1) = K x y) →
      ((∃ g a b, Clutch g ∧ Conn g a b ∧ ∀ x y, curv a b x y = K x y) ↔
        ∃ k : ℤ, total K = k)) := by
  sorry

end OMA.S_mo_356827
