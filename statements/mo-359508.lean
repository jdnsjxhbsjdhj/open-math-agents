import Mathlib

/-!
# Global functions on the generic fiber of Lubin-Tate space versus L tensor Q_p

Source: https://mathoverflow.net/questions/359508
Credit: @Kay0k1

Lubin-Tate space of height h is LT = Spf L with L = W(k)[[u_1, ..., u_(h-1)]]. The sub-question
of the post asks whether the global functions on the rigid generic fiber LT^eta agree with
L tensor Q_p, that is with L[1/p], the power series with bounded denominators.

The post itself writes LT^eta as the increasing union over m of the affinoid polydiscs
Spa(L<u^m/p>[1/p]) of radius |p|^(1/m). We work over any normed field K with 0 < |p| < 1
(for instance K = W(k)[1/p]) and d = h - 1 variables, and model:

* BddDenom f: f lies in L[1/p], i.e. p^k f has integral coefficients for some k;
* OnDisc r f: f lies in the affinoid algebra of the closed polydisc of radius r, i.e. the
  coefficients times r^(total degree) tend to zero;
* RigidFn f: f is a global function on LT^eta = union of the polydiscs of radius |p|^(1/m),
  so f lies in every affinoid algebra L<u^m/p>[1/p] (global sections are the inverse limit).

main shows that L[1/p] always embeds in the functions on the generic fiber, and that the two
agree exactly when d = 0, i.e. h = 1. For h at least 2 the answer to the sub-question is no.
-/

namespace OMA.S_mo_359508

/-- f lies in L[1/p]: bounded denominators. -/
def BddDenom (K : Type) [NormedField K] (p : ℕ) {d : ℕ} (f : MvPowerSeries (Fin d) K) : Prop :=
  ∃ k : ℕ, ∀ s, ‖(p : K) ^ k * MvPowerSeries.coeff s f‖ ≤ 1

/-- f converges on the closed polydisc of radius r. -/
def OnDisc (K : Type) [NormedField K] {d : ℕ} (r : ℝ) (f : MvPowerSeries (Fin d) K) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ s : Fin d →₀ ℕ, N ≤ Finsupp.degree s →
    ‖MvPowerSeries.coeff s f‖ * r ^ (Finsupp.degree s) < ε

/-- f is a global function on the generic fiber: it converges on every polydisc of radius
|p|^(1/m). -/
def RigidFn (K : Type) [NormedField K] (p : ℕ) {d : ℕ} (f : MvPowerSeries (Fin d) K) : Prop :=
  ∀ m : ℕ, 0 < m → OnDisc K (‖(p : K)‖ ^ ((1 : ℝ) / m)) f

theorem main : ∀ (K : Type) [NormedField K] (p : ℕ), 2 ≤ p → 0 < ‖(p : K)‖ → ‖(p : K)‖ < 1 →
    ∀ d : ℕ,
      (∀ f : MvPowerSeries (Fin d) K, BddDenom K p f → RigidFn K p f) ∧
      ((∀ f : MvPowerSeries (Fin d) K, RigidFn K p f → BddDenom K p f) ↔ d = 0) := by
  sorry

end OMA.S_mo_359508
