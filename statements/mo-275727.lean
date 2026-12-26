import Mathlib

namespace OMA.S_mo_275727

/- Lower Vietoris continuity of quotient hyperaddition. For an open continuous projection from a topological field, the multivalued sum formed from all pairs of representatives meets an open set on an open locus of input pairs. This applies to open quotient projections by multiplicative subgroups. The other hyperfield laws and the literature question are outside scope. -/
def hyperSum {K Q : Type} [Add K] (q : K → Q) (x y : Q) : Set Q :=
  {z | ∃ a b, q a = x ∧ q b = y ∧ q (a + b) = z}

theorem main : ∀ (K Q : Type) [Field K] [TopologicalSpace K] [ContinuousAdd K]
    [TopologicalSpace Q] (q : K → Q), Continuous q → IsOpenMap q →
    ∀ U : Set Q, IsOpen U →
    IsOpen {p : Q × Q | (hyperSum q p.1 p.2 ∩ U).Nonempty} := by sorry

end OMA.S_mo_275727
