import Mathlib

namespace OMA.S_mo_458864

/-!
# Power-law singularity jet spaces J^{r, eta}_p: equivalence, Taylor uniqueness, and order algebra

Source: https://mathoverflow.net/q/458864 (question body defines functions with a power-law
singularity of order eta via H_{f, gamma}(t) = t^eta f(gamma(t)) extending smoothly to [0, 1)
with H_{f, gamma}(0) != 0, modulo H_{f, gamma} - H_{g, gamma} in o(t^r), forming J^{r, eta}_p).

Formalized here are the exact analytic and algebraic properties of this polyhomogeneous jet space:
(1) equivalence-relation axioms for the o(t^r) jet relation (H_f(t) - H_g(t)) / t^r -> 0 as t -> 0+:
    reflexive, symmetric, and transitive (so the quotient J^{r, eta}_p is well defined);
(2) exact uniqueness of polynomial representatives in J^{r, eta}_p: two polynomials
    sum_{k=0}^r a_k t^k and sum_{k=0}^r b_k t^k agree modulo o(t^r) as t -> 0+ iff a_k = b_k
    for all k <= r (so the r-jet has dimension r + 1);
(3) exact curve-reparametrization scaling: replacing t by c t (c > 0) scales
    t^eta f(c t) = c^{-eta} (c t)^eta f(c t), preserving nonvanishing of the leading coefficient;
(4) exact order-of-singularity product and dominant-sum laws: if t^{eta1} f(t) -> a != 0 and
    t^{eta2} g(t) -> b != 0 as t -> 0+, then t^{eta1 + eta2} (f g)(t) -> a b != 0, and if
    eta2 < eta1 then t^{eta1} (f + g)(t) -> a != 0.

Not formalized: global manifold-level transverse-immersion jet bundles along embedded
submanifolds N subset M.

Credit: @yhay81
-/

def jetEquiv (r : ℕ) (H1 H2 : ℝ → ℝ) : Prop :=
  Filter.Tendsto (fun t : ℝ => (H1 t - H2 t) / t ^ r) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0)

theorem main : (∀ (r : ℕ), Equivalence (jetEquiv r)) ∧ (∀ (r : ℕ) (a b : ℕ → ℝ), jetEquiv r (fun t => ∑ k ∈ Finset.range (r + 1), a k * t ^ k) (fun t => ∑ k ∈ Finset.range (r + 1), b k * t ^ k) ↔ ∀ k : ℕ, k ≤ r → a k = b k) ∧ (∀ (f : ℝ → ℝ) (η c a : ℝ), 0 < c → Filter.Tendsto (fun t : ℝ => t ^ η * f t) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) → Filter.Tendsto (fun t : ℝ => t ^ η * f (c * t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (c ^ (-η) * a))) ∧ (∀ (f g : ℝ → ℝ) (η1 η2 a b : ℝ), a ≠ 0 → b ≠ 0 → Filter.Tendsto (fun t : ℝ => t ^ η1 * f t) (nhdsWithin 0 (Set.Ioi 0)) (nhds a) → Filter.Tendsto (fun t : ℝ => t ^ η2 * g t) (nhdsWithin 0 (Set.Ioi 0)) (nhds b) → Filter.Tendsto (fun t : ℝ => t ^ (η1 + η2) * (f t * g t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds (a * b)) ∧ a * b ≠ 0 ∧ (η2 < η1 → Filter.Tendsto (fun t : ℝ => t ^ η1 * (f t + g t)) (nhdsWithin 0 (Set.Ioi 0)) (nhds a))) := by sorry

end OMA.S_mo_458864
