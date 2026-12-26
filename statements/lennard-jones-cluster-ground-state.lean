import Mathlib

/-!
# Global minimum of the 13-atom Lennard–Jones cluster

Source: https://doi.org/10.1038/physci230005a0
Credit: Adm Bin Harbi (0xnoag) - Corvo Security

Source statement (Hoare and Pal, 1971; text from the Left to Solve problem page):
consider N = 13 distinct points x_1, ..., x_13 in R^3. For i != j put
r_ij = ||x_i - x_j||_2. In units where the Lennard-Jones length and energy
parameters both equal one, the energy of the free cluster is
E(x_1, ..., x_13) = 4 * sum_{1 <= i < j <= 13} (r_ij^{-12} - r_ij^{-6}).
Question: is the global minimum of E attained by the relaxed icosahedral cluster
(one central point and twelve points near the vertices of a regular
icosahedron), with putative minimum energy about -44.326801?

Formalization notes:
* The relaxed icosahedral cluster is the Ih-symmetric Mackay icosahedron: one
  central point at the origin and twelve points at the vertices of a regular
  icosahedron with a common circumradius rho > 0. Under icosahedral symmetry,
  radial relaxation leaves a single parameter rho. The phrase near the vertices
  in the source is physical shorthand for this regular-icosahedron family; no
  tolerance is encoded.
* The variables x range over 13 distinct points (Function.Injective), so
  collisions are excluded and every r_ij is positive.
* energy carries the factor 4 and exponents -12 and -6, and sums over each
  unordered pair {i, j} exactly once (the condition i < j).
* The approximate energy -44.326801 is explanatory and is not encoded as an
  equality. For the exhibited family one computes E(icoCluster rho) =
  4 * (A * rho^(-12) - B * rho^(-6)) with A = 58329/2048 and B = 1137/32,
  uniquely minimized at rho = (19443/12128)^(1/6) with minimum
  -287282/6481, about -44.3268014195.
* The Lean statement asserts the existence of a circumradius rho > 0 such that
  every injective configuration of 13 points has energy at least that of
  icoCluster rho. Its negation says that for every rho > 0 some injective
  configuration has strictly smaller energy, which is exactly the failure of
  the relaxed icosahedral cluster to be a global minimizer. This matches the
  resolution demanded by the source: a lower bound valid for every
  configuration that matches the energy of an exhibited configuration, or an
  exhibited configuration of lower energy.
-/

namespace OMA.S_lennard_jones_cluster_ground_state

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The golden ratio (1 + sqrt 5) / 2. -/
noncomputable def phi : ℝ := (1 + Real.sqrt 5) / 2

/-- The 12 vertices of a regular icosahedron, built from three mutually
orthogonal golden-ratio rectangles: (0, +-1, +-phi), (+-1, +-phi, 0),
(+-phi, 0, +-1). Each vertex has Euclidean norm sqrt (1 + phi ^ 2). -/
noncomputable def icoVertex : Fin 12 → E3 :=
  ![ WithLp.toLp 2 ![0, 1, phi]
   , WithLp.toLp 2 ![0, 1, -phi]
   , WithLp.toLp 2 ![0, -1, phi]
   , WithLp.toLp 2 ![0, -1, -phi]
   , WithLp.toLp 2 ![1, phi, 0]
   , WithLp.toLp 2 ![1, -phi, 0]
   , WithLp.toLp 2 ![-1, phi, 0]
   , WithLp.toLp 2 ![-1, -phi, 0]
   , WithLp.toLp 2 ![phi, 0, 1]
   , WithLp.toLp 2 ![phi, 0, -1]
   , WithLp.toLp 2 ![-phi, 0, 1]
   , WithLp.toLp 2 ![-phi, 0, -1] ]

/-- The relaxed icosahedral cluster with circumradius rho: one central point
at the origin and the twelve regular-icosahedron vertices scaled by
rho / sqrt (1 + phi ^ 2) so that each outer point has distance rho from the
centre. -/
noncomputable def icoCluster (rho : ℝ) : Fin 13 → E3 :=
  Fin.cons (0 : E3)
    (fun k : Fin 12 => (rho / Real.sqrt (1 + phi ^ 2)) • icoVertex k)

/-- Lennard-Jones energy of a configuration of 13 points in R^3, in units
where both the length and energy parameters equal one:
4 * sum over unordered pairs {i, j} of (r_ij ^ (-12) - r_ij ^ (-6)), where
r_ij = dist (x i) (x j). -/
noncomputable def energy (x : Fin 13 → E3) : ℝ :=
  ∑ i : Fin 13, ∑ j : Fin 13,
    if i < j then
      4 * (dist (x i) (x j) ^ (-12 : ℤ) - dist (x i) (x j) ^ (-6 : ℤ))
    else 0

/-- The global minimum of the 13-atom Lennard-Jones energy is attained by the
relaxed icosahedral cluster: there is a circumradius rho > 0 such that every
configuration of 13 distinct points in R^3 has energy at least the energy of
icoCluster rho. -/
theorem main : ∃ rho : ℝ, 0 < rho ∧ ∀ x : Fin 13 → E3,
    Function.Injective x → energy (icoCluster rho) ≤ energy x := by
  sorry

end OMA.S_lennard_jones_cluster_ground_state
