import Mathlib

namespace OMA.S_mo_485515


-- After coefficient comparison, continuous trace and determinant agreeing on a dense Frobenius set give identical projective kernels and isomorphic projective images under the scalar discriminant criterion. Density and that criterion for semisimple matrices are inputs. No residual image is computed.
theorem main : ∀ (G P Q K : Type) [Group G] [TopologicalSpace G] [Group P] [Group Q]
    [Field K] [TopologicalSpace K] [T2Space K]
    (f : G →* P) (g : G →* Q) (t u d e : G → K) (S : Set G),
    Dense S → Continuous t → Continuous u → Continuous d → Continuous e →
    (∀ x ∈ S, t x = u x ∧ d x = e x) →
    (∀ x, f x = 1 ↔ t x ^ 2 = 4 * d x) →
    (∀ x, g x = 1 ↔ u x ^ 2 = 4 * e x) →
    f.ker = g.ker ∧ Nonempty (f.range ≃* g.range) := by sorry

end OMA.S_mo_485515
