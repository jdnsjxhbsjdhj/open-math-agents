import Mathlib

/-!
# Zariski cotangent space obstruction to local surjections R ->> T

Source: https://mathoverflow.net/questions/100397
Credit: @Kay0k1

In Mazur's Galois deformation theory, a candidate R = T surjection between a local deformation
ring R (such as O[[x_1, x_2, x_3]]) and a localized completed Hecke algebra T is a surjective
local ring homomorphism phi : (R, m_R) ->+* (T, m_T) of local rings with residue field k.
We prove:
1. For any surjective local homomorphism phi : R ->+* T of commutative local rings, phi maps
   m_R onto m_T and m_R^2 into m_T^2, inducing a surjective additive group homomorphism on
   Zariski cotangent spaces m_R / m_R^2 ->+ m_T / m_T^2.
2. When phi is a surjective local k-algebra homomorphism (between local k-algebras), the induced
   map on Zariski cotangent spaces is a surjective k-linear map, the dual map on Zariski tangent
   spaces Hom_k(m_T / m_T^2, k) -> Hom_k(m_R / m_R^2, k) is injective, and whenever
   m_R / m_R^2 is finite-dimensional over k,
   finrank_k(m_T / m_T^2) <= finrank_k(m_R / m_R^2).
3. Obstruction: if finrank_k(m_R / m_R^2) < finrank_k(m_T / m_T^2) (in particular, if R has
   reduced cotangent dimension 3 like O[[x_1, x_2, x_3]] / (varpi) and T has dimension >= 4),
   then no surjective k-algebra homomorphism R ->ₐ[k] T exists.

Scope: exact Zariski cotangent/tangent space obstruction for surjective local homomorphisms of
local rings and k-algebras. Does not construct the specific local deformation ring R(rho_p)^det
or the completed Hecke algebra T_{m, Sigma}, nor decide whether R(rho_p)^det ->> T_{m, Sigma}
holds in the specific arithmetic setting of the post.
-/

namespace OMA.S_mo_100397

theorem main :
    -- (1) General local ring surjection induces surjection on m / m^2
    (∀ (R T : Type) [CommRing R] [IsLocalRing R] [CommRing T] [IsLocalRing T]
      (φ : R →+* T),
      Function.Surjective φ →
      let mR := IsLocalRing.maximalIdeal R
      let mT := IsLocalRing.maximalIdeal T
      (∀ y ∈ mT, ∃ x ∈ mR, φ x = y) ∧
      ∃ (dφ : (mR.toAddSubgroup ⧸ (mR ^ 2).toAddSubgroup.addSubgroupOf mR.toAddSubgroup) →+
              (mT.toAddSubgroup ⧸ (mT ^ 2).toAddSubgroup.addSubgroupOf mT.toAddSubgroup)),
        Function.Surjective dφ) ∧
    -- (2) Surjective local k-algebra homomorphism: k-linear surjection on cotangent spaces,
    --     injection on tangent spaces, dimension bound
    (∀ (k R T : Type) [Field k]
      [CommRing R] [IsLocalRing R] [Algebra k R]
      [CommRing T] [IsLocalRing T] [Algebra k T]
      (φ : R →ₐ[k] T),
      Function.Surjective φ →
      let mR := (IsLocalRing.maximalIdeal R).restrictScalars k
      let mT := (IsLocalRing.maximalIdeal T).restrictScalars k
      let mR2 := ((IsLocalRing.maximalIdeal R ^ 2).restrictScalars k).comap mR.subtype
      let mT2 := ((IsLocalRing.maximalIdeal T ^ 2).restrictScalars k).comap mT.subtype
      let cotR := mR ⧸ mR2
      let cotT := mT ⧸ mT2
      ∃ (dφ : cotR →ₗ[k] cotT),
        Function.Surjective dφ ∧
        Function.Injective (dφ.dualMap : (cotT →ₗ[k] k) →ₗ[k] (cotR →ₗ[k] k)) ∧
        (Module.Finite k cotR → Module.finrank k cotT ≤ Module.finrank k cotR)) ∧
    -- (3) Dimension obstruction (no surjection when dim cot T > dim cot R)
    (∀ (k R T : Type) [Field k]
      [CommRing R] [IsLocalRing R] [Algebra k R]
      [CommRing T] [IsLocalRing T] [Algebra k T],
      let mR := (IsLocalRing.maximalIdeal R).restrictScalars k
      let mT := (IsLocalRing.maximalIdeal T).restrictScalars k
      let mR2 := ((IsLocalRing.maximalIdeal R ^ 2).restrictScalars k).comap mR.subtype
      let mT2 := ((IsLocalRing.maximalIdeal T ^ 2).restrictScalars k).comap mT.subtype
      let cotR := mR ⧸ mR2
      let cotT := mT ⧸ mT2
      Module.Finite k cotR →
      Module.finrank k cotR < Module.finrank k cotT →
      ¬ ∃ (φ : R →ₐ[k] T), Function.Surjective φ) := by
  sorry

end OMA.S_mo_100397
