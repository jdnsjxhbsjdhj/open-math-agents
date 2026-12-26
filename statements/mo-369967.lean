import Mathlib

/-!
# A smooth proper Deligne-Mumford curve of general type, without rational curves, whose coarse space is the projective line

Source: https://mathoverflow.net/questions/369967

The post asks why the birational geometry of the moduli space of curves is done on the coarse space and not on the smooth
stack: (1) can one not use the canonical sheaf of the stack to define the Kodaira dimension, and (2) do the arguments with
rational curves not go through on the stack?

We show that both notions differ between a smooth proper Deligne-Mumford stack and its coarse space, in the simplest
example. Let g be at least 2, let a_0, ..., a_(2g+1) be distinct complex numbers, let C be the smooth projective curve
y^2 = f(x), f = (x - a_0) ... (x - a_(2g+1)), of genus g, and let S = [C / mu_2] for the hyperelliptic involution. The coarse
space of S is the projective line with coordinate x.

* An m-canonical form on S is an invariant one on C. It is h(x) dx^m with h rational in x, such that its pull back to C is
  regular: at a branch point a_i the coordinate is s with x = a_i + s^2, so the order of the pull back is
  2 ord(h) + m; at another finite point it is ord(h); over infinity (not a branch point) it is ord(h) - 2m.
* An m-canonical form on the coarse space is h(x) dx^m with ord(h) nonnegative at finite points and ord(h) - 2m at infinity.
* A morphism from the projective line to S is a mu_2-torsor on the line with an equivariant map to C. Generically the torsor
  is w^2 = d with d in C(t), of even order at every point since it is unramified, and the map is x = X(t), y = Y(t) w with
  d Y^2 = f(X). Its composition with S -> P^1 is X.

Results. (a) The coarse space has no pluricanonical forms. (b) The space of 2n-canonical forms on S has dimension
n(2g-2) + 1, so S has Kodaira dimension 1 = dim S. (c) Every morphism from the projective line to S has constant X. So S is
of general type and no two of its points with different image are joined by rational curves, while its coarse space is a
rational curve. For the moduli stack of stable curves the same ramification in codimension one occurs along the elliptic
tails divisor.
-/

open Polynomial

namespace OMA.S_mo_369967

/-- The order of a rational function at the finite point c (0 for the zero function). -/
noncomputable def ordAt (c : ℂ) (h : RatFunc ℂ) : ℤ := (h.num.rootMultiplicity c : ℤ) - h.denom.rootMultiplicity c

/-- The order of a rational function at infinity (0 for the zero function). -/
noncomputable def ordInfty (h : RatFunc ℂ) : ℤ := (h.denom.natDegree : ℤ) - h.num.natDegree

/-- h(x) dx^m is a regular m-canonical form on the projective line, the coarse space. -/
def CoarseCanonical (m : ℕ) (h : RatFunc ℂ) : Prop :=
  h = 0 ∨ ((∀ c, 0 ≤ ordAt c h) ∧ 0 ≤ ordInfty h - 2 * m)

/-- h(x) dx^m is a regular m-canonical form on the stack [C / mu_2], where C is the double cover of the line with branch
points a_i. -/
def StackCanonical {r : ℕ} (a : Fin r → ℂ) (m : ℕ) (h : RatFunc ℂ) : Prop :=
  h = 0 ∨ ((∀ i, 0 ≤ 2 * ordAt (a i) h + m) ∧ (∀ c, c ∉ Set.range a → 0 ≤ ordAt c h) ∧ 0 ≤ ordInfty h - 2 * m)

/-- The rational function X is the x-coordinate of a morphism from the projective line to the stack [C / mu_2]. -/
def LiftsToStack {r : ℕ} (a : Fin r → ℂ) (X : RatFunc ℂ) : Prop :=
  ∃ d Y : RatFunc ℂ, d ≠ 0 ∧ (∀ c, Even (ordAt c d)) ∧ Even (ordInfty d) ∧ d * Y ^ 2 = ∏ i, (X - RatFunc.C (a i))

theorem main :
    ∀ (g : ℕ) (a : Fin (2 * g + 2) → ℂ), 2 ≤ g → Function.Injective a →
      (∀ (m : ℕ) (h : RatFunc ℂ), 1 ≤ m → CoarseCanonical m h → h = 0) ∧
      (∀ n : ℕ, ∃ φ : degreeLT ℂ (n * (2 * g - 2) + 1) →ₗ[ℂ] RatFunc ℂ,
        Function.Injective φ ∧ Set.range φ = {h | StackCanonical a (2 * n) h}) ∧
      (∀ X : RatFunc ℂ, LiftsToStack a X → ∃ c, X = RatFunc.C c) := by
  sorry

end OMA.S_mo_369967
