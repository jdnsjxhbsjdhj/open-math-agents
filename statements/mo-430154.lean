import Mathlib

/-
MathOverflow 430154: the spectral sequence of the filtration of forms on a fibred manifold by
horizontal degree.  Is it the Serre spectral sequence, and how do the groups H^k(Y, S_l) relate to
de Rham cohomology of base and fibre?

This computes the first two pages explicitly for the trivial circle bundle of the torus,
Y = S^1 x S^1 over X = S^1 by (x, y) -> x, with smooth functions written as doubly 1-periodic
smooth functions on the plane.  In this model a form of horizontal degree l and vertical degree
k is one such function, d_0 is the y derivative and d_1 the x derivative.
(1) Vertical degree 0: d_0 f = 0 exactly when f depends on x only.
(2) Vertical degree 1: g is d_0 exact exactly when its fibre integral vanishes identically.
(3) Every smooth periodic function of x is a fibre integral, so E_1^{l,1} is the space of smooth
    periodic functions of x (the fibre integral), matching Omega^l(S^1) tensor H^1(S^1).
(4) Fibre integration commutes with d/dx, so d_1 is the base de Rham differential.
(5) On the base, the kernel of d/dx is the constants and the image is the functions of integral
    zero.  Hence each E_2^{l,k} with l, k in {0, 1} is one dimensional, the Serre E_2 page
    H^l(S^1) tensor H^k(S^1), with total dimensions 1, 2, 1 equal to the Betti numbers of T^2.

Caveats: only the trivial torus bundle is treated, not general fibre bundles with monodromy; the
sheaf theoretic de Rham-Weil argument and the identification of the whole spectral sequence with
the Serre spectral sequence are not formalized.
-/
namespace OMA.S_mo_430154

open intervalIntegral

def Sm (g : ℝ → ℝ → ℝ) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) (fun p : ℝ × ℝ => g p.1 p.2) ∧
    (∀ x y, g (x + 1) y = g x y) ∧ (∀ x y, g x (y + 1) = g x y)

def Base (h : ℝ → ℝ) : Prop := ContDiff ℝ (⊤ : ℕ∞) h ∧ ∀ x, h (x + 1) = h x

theorem main : (∀ f, Sm f → ((∀ x y, HasDerivAt (f x) 0 y) ↔ ∀ x y, f x y = f x 0)) ∧
    (∀ g, Sm g → ((∃ f, Sm f ∧ ∀ x y, HasDerivAt (f x) (g x y) y) ↔
      ∀ x, (∫ y in (0 : ℝ)..1, g x y) = 0)) ∧
    (∀ h, Base h → ∃ g, Sm g ∧ ∀ x, (∫ y in (0 : ℝ)..1, g x y) = h x) ∧
    (∀ g, Sm g → Base (fun x => ∫ y in (0 : ℝ)..1, g x y) ∧
      ∀ x, HasDerivAt (fun x => ∫ y in (0 : ℝ)..1, g x y)
        (∫ y in (0 : ℝ)..1, deriv (fun z => g z y) x) x) ∧
    (∀ h, Base h → ((∀ x, HasDerivAt h 0 x) ↔ ∀ x, h x = h 0) ∧
      ((∃ k, Base k ∧ ∀ x, HasDerivAt k (h x) x) ↔ (∫ x in (0 : ℝ)..1, h x) = 0)) := by
  sorry

end OMA.S_mo_430154
