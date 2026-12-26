import Mathlib

/-!
# Large volume central charges restricted to the fibre classes of a K3 fibration

Source: https://mathoverflow.net/questions/337049

X is a Calabi-Yau threefold with f : X -> P^1 whose fibres are K3 surfaces. The post asks whether
Bridgeland stability makes sense for a restricted set of Kahler moduli, for instance only those
that measure curve classes in the fibres of f.

Data. V is the real space of divisor classes on X with its triple intersection form kappa, F in V
is the fibre class, W is the space of divisor classes on a fibre S with intersection form Q, and
rho : V -> W is restriction. FibrationData records kappa(F, D, E) = Q(rho D, rho E), the vanishing
rho F = 0 (two fibres are disjoint), that Q is symmetric, and the Hodge index theorem on S.

A sheaf on the fibre has a Mukai vector v = (r, D, s) with v^2 = D^2 - 2rs, and the large volume
central charge of X at B + i omega, computed on the pushforward of such a sheaf, is
  Z(v) = D.(B + i omega) - s - (r/2) F.(B + i omega)^2.

main states:
1. two complexified classes give the same central charge on all fibre classes if and only if they
   have the same restriction to the fibre (Q nondegenerate). In particular Z does not see the
   modulus along F, that is the volume of the base, so the restricted moduli are the image of rho;
2. this image has smaller dimension than V when F is not zero;
3. stability function property (the numerical part of the K3 argument of Bridgeland): if
   F.omega^2 > 2, r >= 1 and v^2 >= -2 (the bound satisfied by stable sheaves), then Im Z(v) = 0
   forces Re Z(v) > 0. So no such class is sent to the closed negative real axis;
4. the bound 2 is sharp: the spherical class with r = 1 and D = rho B has Z = (F.omega^2 - 2)/2,
   which vanishes on the wall F.omega^2 = 2.

Scope: numerical statements about central charges on classes supported on fibres. Hearts,
Harder-Narasimhan filtrations, the support property and the conjectural large volume chart for
the whole threefold X are not formalized.
-/

namespace OMA.S_mo_337049

/-- Numerical data of a threefold fibred in K3 surfaces. -/
structure FibrationData (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    where
  κ : V →ₗ[ℝ] V →ₗ[ℝ] V →ₗ[ℝ] ℝ
  Q : W →ₗ[ℝ] W →ₗ[ℝ] ℝ
  ρ : V →ₗ[ℝ] W
  F : V
  restrict : ∀ D E, κ F D E = Q (ρ D) (ρ E)
  fibre : ρ F = 0
  symm : ∀ D E, Q D E = Q E D
  hodge : ∀ H D, 0 < Q H H → Q H D = 0 → Q D D ≤ 0

variable {V W : Type} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The central charge at B + i omega of the fibre class (r, D, s). -/
noncomputable def Z (X : FibrationData V W) (B ω : V) (r : ℝ) (D : W) (s : ℝ) : ℂ :=
  ⟨X.Q D (X.ρ B) - s - r / 2 * (X.κ X.F B B - X.κ X.F ω ω), X.Q D (X.ρ ω) - r * X.κ X.F B ω⟩

/-- The square of the Mukai vector (r, D, s). -/
noncomputable def mukaiSq (X : FibrationData V W) (r : ℝ) (D : W) (s : ℝ) : ℝ :=
  X.Q D D - 2 * r * s

theorem main : ∀ (V W : Type) [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
    (X : FibrationData V W),
    ((∀ D, (∀ E, X.Q E D = 0) → D = 0) → ∀ B ω B' ω' : V,
      (∀ r D s, Z X B ω r D s = Z X B' ω' r D s) ↔ X.ρ B = X.ρ B' ∧ X.ρ ω = X.ρ ω') ∧
    (∀ (B ω : V) (x y r : ℝ) (D : W) (s : ℝ),
      Z X (B + x • X.F) (ω + y • X.F) r D s = Z X B ω r D s) ∧
    (FiniteDimensional ℝ V → X.F ≠ 0 →
      Module.finrank ℝ (LinearMap.range X.ρ) < Module.finrank ℝ V) ∧
    (∀ (B ω : V) (r : ℝ) (D : W) (s : ℝ), 2 < X.κ X.F ω ω → 1 ≤ r → -2 ≤ mukaiSq X r D s →
      (Z X B ω r D s).im = 0 → 0 < (Z X B ω r D s).re) ∧
    (∀ (B ω : V) (s : ℝ), mukaiSq X 1 (X.ρ B) s = -2 →
      Z X B ω 1 (X.ρ B) s = (((X.κ X.F ω ω - 2) / 2 : ℝ) : ℂ)) := by
  sorry

end OMA.S_mo_337049
