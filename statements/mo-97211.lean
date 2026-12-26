import Mathlib

/-!
# From torus localization to capped localization

Source: https://mathoverflow.net/questions/97211

The question asks for the general idea of virtual localization in the paper on the GW/DT correspondence for toric 3-folds, and
in particular how capped localization expresses the invariants of `X` as a sum of capped vertex and capped edge data.

`main` consists of three statements.

1. Localization for projective space: the integral of a polynomial in the hyperplane class is the sum of its values at the
   torus fixed points divided by the Euler classes of the tangent spaces. The weights cancel in the sum.
2. Capped localization, in the combinatorial form in which it is used. The toric 3-fold is given by its graph: vertices are
   fixed points, edges are compact invariant lines, each edge has two ends. A fixed locus consists of a partition on each edge
   and a local configuration at each vertex which is asymptotic to these partitions along the edges. Its contribution is a
   product of vertex and edge factors. The rubber factors at the ends of the edges are invertible matrices indexed by
   partitions. Capped vertices are obtained from the bare vertices, and capped edges from the bare edges, by absorbing these
   factors. Then the total sum over fixed loci equals the sum over all markings of the edge ends by partitions of the product
   of the capped vertices and capped edges.
3. Hence, if the capped vertices and the capped edges of two theories correspond to each other under a homomorphism of
   coefficient rings (a change of variables), so do the partition functions.
-/

namespace OMA.S_mo_97211

/-- Partitions of the numbers `0, ..., N`. -/
abbrev Part (N : ℕ) := Σ n : Fin (N + 1), Nat.Partition n

/-- The ends of the edges. -/
abbrev End (E : Type) := E × Bool

/-- The localization data of one theory (Gromov-Witten or Donaldson-Thomas) on a toric 3-fold with set of vertices `V` and set
of compact edges `E`. `at_ h` is the vertex at the edge end `h`. All partitions have at most `N` boxes. -/
structure LocData (V E : Type) (N : ℕ) (K : Type) [Field K] where
  at_ : End E → V
  /-- local configurations at a vertex (for Donaldson-Thomas theory, 3-dimensional partitions with legs) -/
  Conf : V → Type
  fin : ∀ v, Fintype (Conf v)
  /-- the asymptotics of a configuration along the edges at the vertex -/
  leg : ∀ v, Conf v → {h : End E // at_ h = v} → Part N
  /-- contribution of a configuration at a vertex, with insertions -/
  vert : ∀ v, Conf v → K
  /-- contribution of an edge with a partition, including the variable for the curve class -/
  edge : E → Part N → K
  /-- rubber factor at an edge end -/
  rub : End E → Matrix (Part N) (Part N) K
  rub_unit : ∀ h, IsUnit (rub h)

variable {V E : Type} [Fintype V] [Fintype E] {N : ℕ} {K : Type} [Field K]

namespace LocData

variable (D : LocData V E N K)

instance (v : V) : Fintype (D.Conf v) := D.fin v

/-- The torus fixed loci: a partition on each edge and a configuration at each vertex with these asymptotics. -/
def Fixed : Type :=
  {x : (E → Part N) × (∀ v, D.Conf v) // ∀ (v : V) (h : {h : End E // D.at_ h = v}), D.leg v (x.2 v) h = x.1 h.1.1}

noncomputable instance [DecidableEq E] : Fintype D.Fixed := by
  classical exact inferInstanceAs (Fintype {x : (E → Part N) × (∀ v, D.Conf v) // _})

/-- The partition function given by localization: the sum of the contributions of all fixed loci. -/
noncomputable def Z [DecidableEq E] : K :=
  ∑ x : D.Fixed, (∏ v, D.vert v (x.1.2 v)) * ∏ e, D.edge e (x.1.1 e)

open Classical in
/-- The bare vertex: all configurations with given asymptotics. -/
noncomputable def bareVertex (v : V) (l : {h : End E // D.at_ h = v} → Part N) : K :=
  ∑ c : D.Conf v, if D.leg v c = l then D.vert v c else 0

open Classical in
/-- The capped vertex: the bare vertex with a rubber factor on each leg. -/
noncomputable def cappedVertex (v : V) (m : {h : End E // D.at_ h = v} → Part N) : K :=
  ∑ l : {h : End E // D.at_ h = v} → Part N, D.bareVertex v l * ∏ h, D.rub h.1 (l h) (m h)

open Classical in
/-- The capped edge: the bare edge with inverse rubber factors at both ends. -/
noncomputable def cappedEdge (e : E) (m m' : Part N) : K :=
  ∑ l : Part N, (D.rub (e, false))⁻¹ m l * D.edge e l * (D.rub (e, true))⁻¹ m' l

/-- The capped localization formula: sum over all markings of the edge ends by partitions. -/
noncomputable def cappedZ [DecidableEq E] : K :=
  ∑ m : End E → Part N, (∏ v, D.cappedVertex v fun h => m h.1) * ∏ e, D.cappedEdge e (m (e, false)) (m (e, true))

end LocData

theorem main :
    -- localization on projective space, `a i` being the weights and `f` a polynomial in the hyperplane class
    (∀ (K : Type) [Field K] (n : ℕ) (a : Fin (n + 1) → K), Function.Injective a →
      ∀ f : Polynomial K, f.natDegree ≤ n → ∑ i, f.eval (a i) / ∏ j ∈ Finset.univ.erase i, (a i - a j) = f.coeff n) ∧
    -- capped localization
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (N : ℕ) (K : Type) [Field K] (D : LocData V E N K),
      D.Z = D.cappedZ) ∧
    -- matching of capped vertices and edges gives matching of the invariants
    (∀ (V E : Type) [Fintype V] [Fintype E] [DecidableEq E] (N : ℕ) (K K' : Type) [Field K] [Field K']
      (D : LocData V E N K) (D' : LocData V E N K') (φ : K →+* K') (hat : ∀ h, D.at_ h = D'.at_ h),
      (∀ v m, φ (D.cappedVertex v m) = D'.cappedVertex v fun h => m ⟨h.1, (hat h.1).trans h.2⟩) →
      (∀ e m m', φ (D.cappedEdge e m m') = D'.cappedEdge e m m') → φ D.Z = D'.Z) := by
  sorry

end OMA.S_mo_97211
