import Mathlib

/-!
# Points of a Hida family with coefficient ring Lambda, and their topology

Source: https://mathoverflow.net/questions/240074

The post asks how Hom_cont,R-alg(I, Qpbar) relates to the points of the component C_F of the
ordinary eigencurve, whether nu -> nu(F) is a bijection, and whether Hom(I, Qpbar) carries a
natural topology (without the eigencurve) making it a homeomorphism.

main settles the basic case I = Lambda = Z_p[[T]] (R = Z_p, the Iwasawa algebra of 1 + p Z_p
with [1 + p] = 1 + T) for Q_p-valued points:
1. every Z_p-algebra map nu : Lambda -> Q_p (no continuity assumed) satisfies |nu(T)| < 1, takes
   values in Z_p, and is evaluation of power series at nu(T);
2. nu -> nu(T) is a bijection onto the open unit disc {x : |x| < 1} of Q_p;
3. |nu(f) - mu(f)| <= |nu(T) - mu(T)| for every f: the topology of pointwise convergence on
   Hom(Lambda, Q_p) is the p-adic topology of the disc (sequential form stated);
4. the arithmetic weight k points nu_k with nu_k(1 + T) = (1 + p)^k exist and are unique.
-/

namespace OMA.S_mo_240074

/-- The Iwasawa algebra Lambda = Z_p[[T]]. -/
abbrev Lambda (p : ℕ) [Fact p.Prime] : Type := PowerSeries ℤ_[p]

theorem main :
    ∀ (p : ℕ) [Fact p.Prime],
      -- 1. automatic continuity and evaluation formula
      (∀ ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p], ‖ν PowerSeries.X‖ < 1 ∧ (∀ f, ‖ν f‖ ≤ 1) ∧
        ∀ f : Lambda p,
          HasSum (fun n : ℕ => ((PowerSeries.coeff n f : ℤ_[p]) : ℚ_[p]) * ν PowerSeries.X ^ n)
            (ν f)) ∧
      -- 2. bijection with the open unit disc
      (∀ x : ℚ_[p], ‖x‖ < 1 → ∃! ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p], ν PowerSeries.X = x) ∧
      -- 3. Lipschitz estimate and the topology of pointwise convergence
      (∀ (ν μ : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) (f : Lambda p),
        ‖ν f - μ f‖ ≤ ‖ν PowerSeries.X - μ PowerSeries.X‖) ∧
      (∀ (ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p]) (νs : ℕ → Lambda p →ₐ[ℤ_[p]] ℚ_[p]),
        (∀ f : Lambda p, Filter.Tendsto (fun k => νs k f) Filter.atTop (nhds (ν f))) ↔
          Filter.Tendsto (fun k => νs k PowerSeries.X) Filter.atTop
            (nhds (ν PowerSeries.X))) ∧
      -- 4. arithmetic points of weight k
      (∀ k : ℕ, ∃! ν : Lambda p →ₐ[ℤ_[p]] ℚ_[p],
        ν (1 + PowerSeries.X) = (1 + (p : ℚ_[p])) ^ k) := by
  sorry

end OMA.S_mo_240074
