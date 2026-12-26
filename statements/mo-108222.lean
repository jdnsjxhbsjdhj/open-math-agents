import Mathlib

namespace OMA.S_mo_108222

/-!
# Cheeger-Gromov finite-volume exhaustion: coarea slice decay, volume tails, and curvature scaling

Source: https://mathoverflow.net/q/108222 (question body cites Cheeger-Gromov Assertion 0.1: a
complete manifold M^n with |K| <= 1 and Vol(M) < infty admits a compact exhaustion M_k with
Vol(dM_k) -> 0 and uniformly bounded second fundamental form).

Formalized here are the exact coarea-slice, finite-volume tail, and curvature-scaling theorems:
(1) exact coarea average-slice bound: if f : R -> R is continuous on [R, 2*R] (R > 0) with
    int_R^{2*R} f(t) dt <= V, then there exists r in [R, 2*R] with f(r) <= V / R (hence
    boundary volumes decay at least as O(tail_vol / R) -> 0!);
(2) exact finite-volume liminf vanishing: if f : R -> R is nonnegative, continuous, and satisfies
    forall T >= 0, int_0^T f(t) dt <= V (finite total volume!), then for every eps > 0 and every
    R_0 >= 0 there exists r >= R_0 with f(r) < eps (proving liminf_{r -> infty} Vol(dB_r) = 0!);
(3) exact summable exhaustion tail decay: for any nonnegative summable sequence a : N -> R
    (modeling Vol(M_{k+1} \ M_k)), the tail sum sum_{j=0}^{infty} a(k + j) -> 0 as k -> infty;
(4) exact curvature-bound normalization under metric scaling g |-> c^2 * g: for any K0 : R and
    Lambda > 0 with |K0| <= Lambda, taking c = sqrt(Lambda) yields |K0 / c^2| <= 1 (and volume
    scales by c^n = Lambda^{n/2}).

Not formalized: Gromov's almost-flat-manifold chopping construction yielding uniformly bounded
second fundamental forms II(dM_k).

Credit: @yhay81
-/

theorem main : (∀ (R V : ℝ) (f : ℝ → ℝ), 0 < R → ContinuousOn f (Set.Icc R (2 * R)) → (∫ t in R..(2 * R), f t) ≤ V → ∃ r ∈ Set.Icc R (2 * R), f r ≤ V / R) ∧ (∀ (V ε R0 : ℝ) (f : ℝ → ℝ), 0 < ε → 0 ≤ R0 → Continuous f → (∀ t : ℝ, 0 ≤ f t) → (∀ T : ℝ, 0 ≤ T → (∫ t in (0 : ℝ)..T, f t) ≤ V) → ∃ r : ℝ, R0 ≤ r ∧ f r < ε) ∧ (∀ (a : ℕ → ℝ), (∀ n, 0 ≤ a n) → Summable a → Filter.Tendsto (fun k : ℕ => ∑' j : ℕ, a (k + j)) Filter.atTop (nhds 0)) ∧ (∀ (K0 Λ : ℝ), 0 < Λ → |K0| ≤ Λ → |K0 / (Real.sqrt Λ) ^ 2| ≤ 1) := by sorry

end OMA.S_mo_108222
