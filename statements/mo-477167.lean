import Mathlib

/-!
Source: https://mathoverflow.net/questions/477167
Credit: @Kay0k1

Proved scope: Algebraic core of the Gauss-Manin projection formula over a field K
(modeling C). For any 3-term cochain complex A -> B -> C of K-vector spaces with g . f = 0
and any K-vector space M (modeling sections of O_Y), tensoring with M preserves both
kernels and images, so the cohomology of the tensored complex is canonically isomorphic
to H(A -> B -> C) tensor_K M.

Caveat: This formalizes the linear-algebraic base-change / projection isomorphism
H^k(C^bullet) tensor_K M ~= H^k(C^bullet tensor_K M) over a field K, without the
analytic sheaf cohomology machinery R^k f_* on complex manifolds or the relative
holomorphic Poincare lemma Omega_{X/Y}^bullet ~= f^(-1) O_Y.
-/

namespace OMA.S_mo_477167

open TensorProduct

theorem main :
  ∀ (K A B C M : Type) [Field K] [AddCommGroup A] [Module K A]
    [AddCommGroup B] [Module K B] [AddCommGroup C] [Module K C]
    [AddCommGroup M] [Module K M]
    (f : A →ₗ[K] B) (g : B →ₗ[K] C),
    g.comp f = 0 →
    Nonempty ((LinearMap.ker g ⧸ (LinearMap.range f).comap (LinearMap.ker g).subtype) ⊗[K] M
      ≃ₗ[K]
      (LinearMap.ker (g.rTensor M) ⧸ (LinearMap.range (f.rTensor M)).comap (LinearMap.ker (g.rTensor M)).subtype)) := by
  sorry

end OMA.S_mo_477167
