import Mathlib

namespace OMA.S_mo_359751

/-!
# Translation distance of isometric group actions and Nielsen-Thurston trichotomy

Source: https://mathoverflow.net/q/359751 (question body recalls Bers' classification of mapping
class group elements by translation distance D(phi) = inf_{x in T(S)} d_Teich(x, phi * x):
periodic if D(phi) = 0 is realized, pseudo-Anosov if D(phi) > 0 is realized, reducible if
the infimum is not realized).

Formalized here are the exact metric-geometric properties of D(g) = sInf {d(x, g * x) | x in X}
for any isometric action of a group G on a nonempty metric space X:
(1) nonnegativity, upper bound D(g) <= d(x, g * x), and D(1) = 0;
(2) conjugacy invariance D(h * g * h^{-1}) = D(g) and inverse invariance D(g^{-1}) = D(g);
(3) power subadditivity D(g^n) <= n * D(g) for all n : N;
(4) realized-zero characterization: (D(g) = 0 and exists x, d(x, g * x) = D(g)) iff exists x,
    g * x = x (periodic/fixed-point case);
(5) loxodromic/pseudo-Anosov axis lower bound: if gamma : R -> X is an isometric axis with
    g * gamma(t) = gamma(t + L) (L > 0) and L <= d(x, g * x) for all x, then D(g) = L > 0,
    d(gamma(0), g^m * gamma(0)) = m * L, g^m != 1 for all m > 0 (infinite order), and whenever
    m * L <= d(x, g^m * x) for all x we have D(g^m) = m * L;
(6) existence of an isometric Z-action on a nonempty metric space (N x AddCircle 1 with fiberwise
    circle distance and inter-fiber distance 1, rotated by 1/(n+2) on fiber n) having D(g) = 0
    with the infimum NOT realized (d(x, g * x) != 0 for every x), demonstrating that the
    realized condition in the trichotomy is genuinely needed.

Not formalized: the Teichmuller-metric analytic identification of the three cases for MCG(S).

Credit: @yhay81
-/

universe u v

noncomputable def transDist {G : Type u} {X : Type v} [Group G] [MetricSpace X]
    [MulAction G X] (g : G) : ℝ :=
  sInf { r : ℝ | ∃ x : X, r = dist x (g • x) }

theorem main : (∀ (G : Type u) (X : Type v) [Group G] [MetricSpace X] [Nonempty X] [MulAction G X], (∀ (g : G) (x y : X), dist (g • x) (g • y) = dist x y) → (∀ g : G, 0 ≤ transDist (X := X) g ∧ ∀ x : X, transDist (X := X) g ≤ dist x (g • x)) ∧ transDist (G := G) (X := X) 1 = 0 ∧ (∀ g h : G, transDist (X := X) (h * g * h⁻¹) = transDist (X := X) g ∧ transDist (X := X) g⁻¹ = transDist (X := X) g) ∧ (∀ (g : G) (n : ℕ), transDist (X := X) (g ^ n) ≤ (n : ℝ) * transDist (X := X) g) ∧ (∀ g : G, (transDist (X := X) g = 0 ∧ ∃ x : X, dist x (g • x) = transDist (X := X) g) ↔ ∃ x : X, g • x = x) ∧ (∀ (g : G) (γ : ℝ → X) (L : ℝ), 0 < L → (∀ s t : ℝ, dist (γ s) (γ t) = |s - t|) → (∀ t : ℝ, g • γ t = γ (t + L)) → (∀ x : X, L ≤ dist x (g • x)) → transDist (X := X) g = L ∧ (∀ m : ℕ, dist (γ 0) ((g ^ m) • γ 0) = (m : ℝ) * L) ∧ (∀ m : ℕ, 0 < m → g ^ m ≠ 1) ∧ (∀ m : ℕ, (∀ x : X, (m : ℝ) * L ≤ dist x ((g ^ m) • x)) → transDist (X := X) (g ^ m) = (m : ℝ) * L))) ∧ (∃ (X : Type) (_ : MetricSpace X) (_ : Nonempty X) (_ : MulAction (Multiplicative ℤ) X) (g : Multiplicative ℤ), (∀ (h : Multiplicative ℤ) (x y : X), dist (h • x) (h • y) = dist x y) ∧ transDist (X := X) g = 0 ∧ ∀ x : X, dist x (g • x) ≠ 0) := by sorry

end OMA.S_mo_359751
