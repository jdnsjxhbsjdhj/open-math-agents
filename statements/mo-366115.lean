import Mathlib

/-!
# A canonical map from a Euclidean cone-manifold $M^3$ to $\mathbb{E}^3 / \mathrm{Hol}(M)$

Source: https://mathoverflow.net/questions/366115

Let $M$ be a 3-dimensional Euclidean cone-manifold with singular locus $M_s$, universal cover
$p : \tilde{M} \to M$, developing map $\mathrm{dev} : \tilde{M} \to \mathbb{E}^3$, and holonomy
group $H = \mathrm{Hol}(M) \le \mathrm{E}(3)$. The canonical map
$q_M : M \to \mathbb{E}^3 / H$ satisfies $q_M(p(\tilde{x})) = q(\mathrm{dev}(\tilde{x}))$ and is a
local homeomorphism on the regular locus $M \setminus M_s$.

This statement captures both halves of the answer:
1. When $M$ is compact (and the quotient $\mathbb{E}^3 / H$ is Hausdorff), $q_M$ is a ramified
   covering: it is proper, the branch locus $B = q_M(M_s)$ is closed, the restriction
   $q_M : M \setminus q_M^{-1}(B) \to (\mathbb{E}^3 / H) \setminus B$ is a covering map, and every
   regular point has finite fiber.
2. When only the quotient $\mathbb{E}^3 / H$ is compact, $q_M$ need not be a covering map or
   proper, even with empty singular locus and surjective $q_M$ (witnessed by puncturing a 2-fold
   cover of the flat 3-torus $\mathbb{E}^3 / \mathbb{Z}^3$).
-/

namespace OMA.S_mo_366115

/-- Three-dimensional Euclidean space `𝔼³`. -/
abbrev E3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The quotient `𝔼³ / H` of Euclidean 3-space by a group action. -/
abbrev QuotSpace (H : Type) [Group H] [MulAction H E3] : Type :=
  Quotient (MulAction.orbitRel H E3)

/-- Data of a 3-dimensional Euclidean cone-manifold developing map into `𝔼³` and the induced
canonical map `qM : M → 𝔼³ / H`. -/
structure ConeManifoldDevData (M Mtilde H : Type)
    [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Mtilde]
    [Group H] [MulAction H E3] [T2Space (QuotSpace H)] where
  isomH : ∀ h : H, Isometry (fun x : E3 => h • x)
  p : Mtilde → M
  hp_surj : Function.Surjective p
  dev : Mtilde → E3
  hdev_equiv : ∀ a b : Mtilde, p a = p b → ∃ h : H, h • dev a = dev b
  qM : M → QuotSpace H
  hqM_spec : ∀ x : Mtilde, qM (p x) = Quotient.mk (MulAction.orbitRel H E3) (dev x)
  hqM_cont : Continuous qM
  sing : Set M
  hsing_closed : IsClosed sing
  hloc_reg : ∀ x : M, x ∉ sing →
    ∃ e : OpenPartialHomeomorph M (QuotSpace H),
      x ∈ e.source ∧ ∀ y ∈ e.source, e y = qM y

/-- The canonical map `qM : M → 𝔼³ / H` is a ramified covering: it is proper, its branch locus
`B = qM(M_s)` is closed, its restriction over `(𝔼³ / H) \ B` is a covering map, and every regular
point has finite fiber. -/
def IsRamifiedCovering {M Mtilde H : Type}
    [TopologicalSpace M] [T2Space M]
    [TopologicalSpace Mtilde]
    [Group H] [MulAction H E3] [T2Space (QuotSpace H)]
    (d : ConeManifoldDevData M Mtilde H) : Prop :=
  let B : Set (QuotSpace H) := d.qM '' d.sing
  IsProperMap d.qM ∧
  IsClosed B ∧
  IsCoveringMap (fun u : {x : M // d.qM x ∉ B} =>
    (⟨d.qM u.1, u.2⟩ : {y : QuotSpace H // y ∉ B})) ∧
  (∀ y : {y : QuotSpace H // y ∉ B}, (d.qM ⁻¹' {y.1}).Finite)

theorem main :
    (∀ (M Mtilde H : Type)
      [TopologicalSpace M] [T2Space M] [CompactSpace M]
      [TopologicalSpace Mtilde]
      [Group H] [MulAction H E3] [T2Space (QuotSpace H)]
      (d : ConeManifoldDevData M Mtilde H),
      IsRamifiedCovering d) ∧
    (∃ (M Mtilde H : Type)
      (_ : TopologicalSpace M) (_ : T2Space M)
      (_ : TopologicalSpace Mtilde)
      (_ : Group H) (_ : MulAction H E3) (_ : T2Space (QuotSpace H))
      (_ : CompactSpace (QuotSpace H))
      (d : ConeManifoldDevData M Mtilde H),
      d.sing = ∅ ∧
      Function.Surjective d.qM ∧
      ¬ IsCoveringMap (fun u : {x : M // d.qM x ∉ d.qM '' d.sing} =>
        (⟨d.qM u.1, u.2⟩ : {y : QuotSpace H // y ∉ d.qM '' d.sing})) ∧
      ¬ IsProperMap d.qM) := by
  sorry

end OMA.S_mo_366115
