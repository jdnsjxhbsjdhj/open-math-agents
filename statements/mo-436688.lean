import Mathlib

/- Algebraic Spencer and de Rham complexes in dimension two. For any commutative ring R and any R-module M equipped with two commuting R-linear endomorphisms d1 and d2, the two-variable de Rham complex and Spencer complex are cochain complexes linked by an explicit bijective chain isomorphism that is natural with respect to every equivariant R-linear map. This models the algebraic Koszul core of the functorial isomorphism referenced in the post, without developing full D-module sheaves or arbitrary-dimension jet bundles. -/
namespace OMA.S_mo_436688

def dr0 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d1 d2 : M →ₗ[R] M) : M →ₗ[R] M × M :=
  d1.prod d2

def dr1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d1 d2 : M →ₗ[R] M) : M × M →ₗ[R] M :=
  d2.comp (LinearMap.fst R M M) - d1.comp (LinearMap.snd R M M)

def sp0 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d1 d2 : M →ₗ[R] M) : M →ₗ[R] M × M :=
  (-d2).prod d1

def sp1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M]
    (d1 d2 : M →ₗ[R] M) : M × M →ₗ[R] M :=
  d1.comp (LinearMap.fst R M M) + d2.comp (LinearMap.snd R M M)

def phi1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] : M × M →ₗ[R] M × M :=
  (-LinearMap.snd R M M).prod (LinearMap.fst R M M)

def psi1 {R M : Type*} [CommRing R] [AddCommGroup M] [Module R M] : M × M →ₗ[R] M × M :=
  (LinearMap.snd R M M).prod (-LinearMap.fst R M M)

theorem main : ∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M]
    [AddCommGroup N] [Module R N]
    (d1 d2 : M →ₗ[R] M) (e1 e2 : N →ₗ[R] N) (f : M →ₗ[R] N),
    d1.comp d2 = d2.comp d1 →
    f.comp d1 = e1.comp f →
    f.comp d2 = e2.comp f →
    (dr1 d1 d2).comp (dr0 d1 d2) = 0 ∧
    (sp1 d1 d2).comp (sp0 d1 d2) = 0 ∧
    (phi1 (R := R) (M := M)).comp (psi1 (R := R) (M := M)) = LinearMap.id ∧
    (psi1 (R := R) (M := M)).comp (phi1 (R := R) (M := M)) = LinearMap.id ∧
    (phi1 (R := R) (M := M)).comp (dr0 d1 d2) = sp0 d1 d2 ∧
    (sp1 d1 d2).comp (phi1 (R := R) (M := M)) = dr1 d1 d2 ∧
    (phi1 (R := R) (M := N)).comp (f.prodMap f) = (f.prodMap f).comp (phi1 (R := R) (M := M)) := by
  sorry

end OMA.S_mo_436688
