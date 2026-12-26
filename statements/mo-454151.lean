import Mathlib

/-!
# The pairing of cobordism and bordism is given by the transverse fibre product

Source: https://mathoverflow.net/questions/454151

A bordism class of X is a map from a sphere S to the smash product of X with a Thom space, a
cobordism class is a map from X to a Thom space, and the pairing is the composite map from S to
the smash product of the Thom spaces. The question asks why this homotopical definition agrees
with the geometric one, namely the pullback (intersection) M x_X N.

Encoding. The Thom space of a trivial bundle with fibre K over a point is the one point
compactification of K, and for compact X the smash product of X with a disjoint base point and this
sphere is the one point compactification of X x K. So a bordism class is a continuous map
a from S to OnePoint (X x K), a cobordism class is a continuous map x from X to OnePoint L, and
pairing x a is the composite of the definition. M is the set where a meets the zero section, f from
M to X is the first component of a, and N is the zero set of x.

Proved scope.
(1) pairing x a is continuous, and its homotopy class depends only on the homotopy classes of x and
a.
(2) The preimage of the origin under pairing x a is homeomorphic, by the identity on points of S,
to the fibre product of f and the inclusion of N, that is of M and N over X.
(3) Local differential picture. Let v from E to K, f from E to X and s from X to L be strictly
differentiable local expressions of the normal coordinate of a, the map to X, and the class x, with
v and s submersive at the point. Then the local expression (s o f, v) of the pairing is submersive
exactly when f restricted to the tangent space of M is transverse to the tangent space of N. In
that case its zero set is locally a manifold modelled on the fibre product of the tangent spaces,
of dimension dim E - dim L - dim K, and its normal space is L x K, the sum of the normal space of N
in X and the normal space of M in the sphere. This is how the stable normal structure of the
product arises.

Caveats. Thom spaces of trivial bundles over a point are used, so this is the framed case with
fibres L and K; for MU(l) the same formulas hold in local trivializations of the universal bundles,
which is not formalized. Transverse approximation, the global Pontryagin Thom isomorphism and the
second question of the post, about representing cobordism classes by submanifolds, are not treated.
-/

namespace OMA.S_mo_454151

open Topology

/-- The smash product of two one point compactifications. -/
def smash {L K : Type} (a : OnePoint L) (b : OnePoint K) : OnePoint (L × K) :=
  a.elim OnePoint.infty (fun l => b.elim OnePoint.infty (fun k => ((l, k) : L × K)))

/-- The composite defining the pairing of the cobordism class x and the bordism class a. -/
def pairing {S X L K : Type} (x : X → OnePoint L) (a : S → OnePoint (X × K)) (s : S) :
    OnePoint (L × K) :=
  (a s).elim OnePoint.infty (fun p => smash (x p.1) (p.2 : OnePoint K))

/-- The points of the sphere sent to the zero section. -/
abbrev Mfd {S X K : Type} [Zero K] (a : S → OnePoint (X × K)) :=
  {s : S // ∃ y : X, a s = ((y, 0) : X × K)}

/-- The zero set of the cobordism class. -/
abbrev Nfd {X L : Type} [Zero L] (x : X → OnePoint L) := {y : X // x y = (0 : L)}

theorem main :
    (∀ (S X L K : Type) [TopologicalSpace S] [TopologicalSpace X] [CompactSpace X]
      [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
      [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K] [T2Space X],
      (∀ (x : C(X, OnePoint L)) (a : C(S, OnePoint (X × K))), Continuous (pairing x a)) ∧
      (∀ (x x' : C(X, OnePoint L)) (a a' : C(S, OnePoint (X × K)))
        (c c' : C(S, OnePoint (L × K))), (∀ s, c s = pairing x a s) → (∀ s, c' s = pairing x' a' s) →
        x.Homotopic x' → a.Homotopic a' → c.Homotopic c') ∧
      (∀ (x : C(X, OnePoint L)) (a : C(S, OnePoint (X × K))),
        ∃ f : C(Mfd a, X), (∀ s, a s.1 = ((f s, 0) : X × K)) ∧
          ∃ e : {s : S // pairing x a s = ((0, 0) : L × K)} ≃ₜ
              {p : Mfd a × Nfd x // f p.1 = p.2.1},
            ∀ s, ((e s).1.1 : S) = s.1)) ∧
    (∀ (E X L K : Type) [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
      [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
      [NormedAddCommGroup L] [NormedSpace ℝ L] [FiniteDimensional ℝ L]
      [NormedAddCommGroup K] [NormedSpace ℝ K] [FiniteDimensional ℝ K]
      (v : E → K) (f : E → X) (s : X → L) (e : E) (v' : E →L[ℝ] K) (f' : E →L[ℝ] X)
      (s' : X →L[ℝ] L),
      HasStrictFDerivAt v v' e → HasStrictFDerivAt f f' e → HasStrictFDerivAt s s' (f e) →
      Function.Surjective v' → Function.Surjective s' →
      ∃ D : E →L[ℝ] L × K, HasStrictFDerivAt (fun z => (s (f z), v z)) D e ∧
        (∀ z, z ∈ D.ker ↔ z ∈ v'.ker ∧ f' z ∈ s'.ker) ∧
        (Function.Surjective D ↔ v'.ker.map (f' : E →ₗ[ℝ] X) ⊔ s'.ker = ⊤) ∧
        (Function.Surjective D →
          Module.finrank ℝ D.ker + (Module.finrank ℝ L + Module.finrank ℝ K) =
            Module.finrank ℝ E ∧
          (∃ q : (E ⧸ D.ker) ≃ₗ[ℝ] L × K, ∀ z, q (Submodule.Quotient.mk z) = (s' (f' z), v' z)) ∧
          ∃ c : OpenPartialHomeomorph E ((L × K) × D.ker), e ∈ c.source ∧
            ∀ z, (c z).1 = (s (f z), v z))) := by
  sorry

end OMA.S_mo_454151
