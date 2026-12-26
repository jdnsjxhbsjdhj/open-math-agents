import Mathlib

/-!
# Limits of Galois representations of classical forms are 2 dimensional pseudocharacters

Source: https://mathoverflow.net/questions/374325

The post asks whether one can attach objects to (overconvergent) p-adic modular forms of weight 2
by a limiting process from classical forms, and at least construct Galois representations over
Q_p. The dimension of the abelian varieties A_f grows along such a limit, so one cannot pass to
the limit on the geometric side; the standard route (Wiles) passes to the limit on traces. The
theorem main proves the algebraic core of that route, for an arbitrary group G (a Galois group)
and an arbitrary Hausdorff topological field R (for instance Q_p or C_p) with 2 nonzero: if
rho_n : G to GL_2(R) are representations whose traces converge pointwise to T, then
1. T is a 2 dimensional pseudocharacter: T(1) = 2, T(gh) = T(hg), and T satisfies the degree 3
   Cayley-Hamilton identity of 2 by 2 matrices;
2. the determinants det rho_n(g) converge to D(g) = (T(g)^2 - T(g^2)) / 2, and D is a
   character: D(1) = 1 and D(gh) = D(g) D(h), so the dimension stays 2 in the limit;
3. if moreover each rho_n is continuous and the traces converge uniformly, T is continuous.
-/

namespace OMA.S_mo_374325

/-- T is a 2 dimensional pseudocharacter (pseudorepresentation in the sense of Wiles and
Taylor): normalised, central, and killed by the alternating sum over S_3 of the products of
traces along cycles. -/
def IsPseudo2 {G R : Type} [Group G] [CommRing R] (T : G → R) : Prop :=
  T 1 = 2 ∧ (∀ g h : G, T (g * h) = T (h * g)) ∧
    ∀ g h k : G, T g * T h * T k - T g * T (h * k) - T h * T (g * k) - T k * T (g * h)
      + T (g * h * k) + T (g * k * h) = 0

/-- The determinant attached to a 2 dimensional pseudocharacter. -/
noncomputable def detOf {G R : Type} [Group G] [Field R] (T : G → R) (g : G) : R :=
  (T g ^ 2 - T (g * g)) / 2

theorem main : ∀ (G R : Type) [Group G] [TopologicalSpace G] [Field R] [UniformSpace R]
    [IsTopologicalRing R] [T2Space R] (ρ : ℕ → G →* Matrix.GeneralLinearGroup (Fin 2) R)
    (T : G → R), (2 : R) ≠ 0 →
    (∀ g : G, Filter.Tendsto (fun n => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace)
      Filter.atTop (nhds (T g))) →
    IsPseudo2 T ∧
    (∀ g : G, Filter.Tendsto (fun n => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).det)
      Filter.atTop (nhds (detOf T g))) ∧
    detOf T 1 = 1 ∧ (∀ g h : G, detOf T (g * h) = detOf T g * detOf T h) ∧
    ((∀ n, Continuous (ρ n)) →
      TendstoUniformly (fun n g => ((ρ n g : Matrix (Fin 2) (Fin 2) R)).trace) T
        Filter.atTop → Continuous T) := by
  sorry

end OMA.S_mo_374325
