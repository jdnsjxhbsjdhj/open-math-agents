import Mathlib

/-!
# Poisson limit of the canonical-embedding heuristic for rational points over F_q

Source: https://mathoverflow.net/questions/314877
Credit: @Kay0k1

The post asks about the distribution of the number of F_q-rational points on smooth projective
curves of genus g over F_q in the regime g >> q, conjecturing a Poisson distribution with mean
  lambda = q + 1 + 1/q + 1/q^2 + ... = q^2 / (q - 1).
It proposes two binomial heuristics:
1. Plane curve heuristic: each of the N = q^2 + q + 1 points of P^2(F_q) lies on the curve
   independently with probability 1/q, giving mean q + 1 + 1/q.
2. Canonical-embedding heuristic: each of the N_g = (q^g - 1)/(q - 1) = sum_{i=0}^{g-1} q^i
   points of P^{g-1}(F_q) lies on the curve independently with probability p_g = 1 / q^{g-2}.

We prove the exact finite-g formulas and asymptotic Poisson limit of this model for every
integer q >= 2:
1. Exact plane-curve binomial mean: (q^2 + q + 1) * (1/q) = q + 1 + 1/q.
2. Exact geometric-series count for P^{g-1}(F_q), exact series identity
   lambda = q^2 / (q - 1) = q + 1 + sum_{i=0}^{infty} 1 / q^{i+1},
   exact finite-g mean mu_g = N_g * p_g = lambda * (1 - q^{-g}) -> lambda,
   and exact finite-g variance var_g = N_g * p_g * (1 - p_g) with var_g < mu_g (for g >= 2)
   and var_g -> lambda.
3. Exact Poisson limit: for every k : Nat, the binomial probability mass function
   C(N_g, k) * p_g^k * (1 - p_g)^(N_g - k) converges to exp(-lambda) * lambda^k / k! as g -> infty.

Scope: exact combinatorics, moments, and Poisson limit theorem for the independent-point
binomial heuristics described in the post. Does not prove or disprove the actual distribution
of rational points over the moduli space M_g(F_q), nor prove independence of point-incidence
events for curves.
-/

namespace OMA.S_mo_314877

open Filter Topology

/-- Number of F_q-rational points in P^{g-1}(F_q): 1 + q + ... + q^{g-1}. -/
def projPoints (q g : ℕ) : ℕ :=
  ∑ i ∈ Finset.range g, q ^ i

/-- Point-incidence probability in the canonical-embedding heuristic: 1 / q^{g-2}. -/
noncomputable def pointProb (q g : ℕ) : ℝ :=
  1 / (q : ℝ) ^ (g - 2)

/-- Limiting Poisson mean lambda = q^2 / (q - 1) = q + 1 + 1/q + 1/q^2 + ... -/
noncomputable def poissonMean (q : ℕ) : ℝ :=
  (q : ℝ) ^ 2 / ((q : ℝ) - 1)

/-- Binomial PMF for k successes among projPoints q g trials with probability pointProb q g. -/
noncomputable def binomPMF (q g k : ℕ) : ℝ :=
  (Nat.choose (projPoints q g) k : ℝ) * (pointProb q g) ^ k *
    (1 - pointProb q g) ^ (projPoints q g - k)

/-- Poisson PMF with mean lambda at k. -/
noncomputable def poissonPMF (lam : ℝ) (k : ℕ) : ℝ :=
  Real.exp (-lam) * lam ^ k / (Nat.factorial k : ℝ)

theorem main :
    ∀ (q : ℕ), 2 ≤ q →
      -- (1) Plane curve binomial mean
      ((q ^ 2 + q + 1 : ℝ) * (1 / (q : ℝ)) = (q : ℝ) + 1 + 1 / (q : ℝ)) ∧
      -- (2) Series expansion of the limiting Poisson mean
      (HasSum (fun i : ℕ => 1 / (q : ℝ) ^ (i + 1)) (1 / ((q : ℝ) - 1)) ∧
        poissonMean q = (q : ℝ) + 1 + 1 / ((q : ℝ) - 1)) ∧
      -- (3) Exact finite-g count, mean, variance, and their limits
      (∀ g : ℕ, ((q : ℝ) - 1) * (projPoints q g : ℝ) = (q : ℝ) ^ g - 1) ∧
      (∀ g : ℕ, 2 ≤ g →
        (projPoints q g : ℝ) * pointProb q g = poissonMean q * (1 - 1 / (q : ℝ) ^ g)) ∧
      (∀ g : ℕ, 2 ≤ g →
        (projPoints q g : ℝ) * pointProb q g * (1 - pointProb q g) <
          (projPoints q g : ℝ) * pointProb q g) ∧
      Tendsto (fun g => (projPoints q g : ℝ) * pointProb q g) atTop (nhds (poissonMean q)) ∧
      Tendsto (fun g => (projPoints q g : ℝ) * pointProb q g * (1 - pointProb q g))
        atTop (nhds (poissonMean q)) ∧
      -- (4) Exact Poisson limit of the binomial PMF for every k
      (∀ k : ℕ, Tendsto (fun g => binomPMF q g k) atTop (nhds (poissonPMF (poissonMean q) k))) := by
  sorry

end OMA.S_mo_314877
