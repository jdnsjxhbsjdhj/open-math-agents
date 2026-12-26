import Mathlib

/-!
# The polarization on the quotient A/Λ in the Hecke action of Carayol, on Tate modules

Source: https://mathoverflow.net/questions/92495

The post is about the action of an element γ of G'(A_f) on a point (A, ι, θ, k) of the Shimura curve of Carayol. With
Λ = γ(V_Z^)/V_Z^ inside A_m and A' = A/Λ, it asks (1) whether the dual of A' is a quotient of the dual of A, as Carayol
writes, or the other way round, and (2) how to get a polarization θ' of A' with the same degree as θ, since the map
built from f^{-1} θ and the isogeny from the dual of A to the dual of A' has a degree that grows with m.

The file answers on the level of Tate modules. `K` is the ring of finite adeles, `R` its subring Z^, `V` the adelic Tate
module of A, `L` the lattice of A (the image of V_Z^ under k), and `ψ` the pairing of the polarization θ. An abelian
variety isogenous to A is a lattice `M` in `V`; its dual abelian variety has lattice `dualLat R M` in the dual space;
a polarization is a form `β`, a morphism when β maps M into `dualLat R M`, with kernel `dualFor R β M` modulo M.
The lattice of A' is `img γ L`, and γ multiplies ψ by ν = f u with f a unit of K and u a unit of R.
`scaled f ψ` is the pairing of f^{-1} θ.

`main` states:
1. f^{-1} θ is a morphism from A' to its dual: it maps `img γ L` into `dualLat R (img γ L)`.
2. γ carries ψ on L to u times `scaled f ψ` on `img γ L`, so the level structure of A' is again symplectic up to a unit.
3. The dual lattice of `img γ L` for `scaled f ψ` is the image by γ of the dual lattice of L for ψ.
4. Hence the kernel of θ' has the same order as the kernel of θ (equal indices), and θ' is principal when θ is.
5. The form m times `scaled f ψ` (the map of the post, which passes through the dual of A) has the dual lattice
   of all x with m x in the dual lattice of θ': it is m θ', which explains the growing degree.
6. If L is inside `img γ L` and m maps `img γ L` into L, then `dualLat R (img γ L)` is inside `dualLat R L` (the dual of A is a
   quotient of the dual of A') and m maps `dualLat R L` into `dualLat R (img γ L)` (the dual of A' is a quotient of the dual
   of A). Both descriptions hold.
-/

namespace OMA.S_mo_92495

/-- The dual of the lattice `M` for the form `β`: the vectors of `V` whose pairing with every element of `M` is in `R`. -/
def dualFor {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (R : Subring K)
    (β : V →ₗ[K] V →ₗ[K] K) (M : AddSubgroup V) : AddSubgroup V where
  carrier := {x | ∀ y ∈ M, β x y ∈ R}
  zero_mem' := fun y _ => by rw [map_zero, LinearMap.zero_apply]; exact R.zero_mem
  add_mem' := fun {a b} ha hb y hy => by
    rw [map_add, LinearMap.add_apply]; exact R.add_mem (ha y hy) (hb y hy)
  neg_mem' := fun {a} ha y hy => by
    rw [map_neg, LinearMap.neg_apply]; exact R.neg_mem (ha y hy)

/-- The lattice of the dual abelian variety: the linear forms on `V` with values in `R` on `M`. -/
def dualLat {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (R : Subring K)
    (M : AddSubgroup V) : AddSubgroup (V →ₗ[K] K) where
  carrier := {φ | ∀ x ∈ M, φ x ∈ R}
  zero_mem' := fun x _ => by rw [LinearMap.zero_apply]; exact R.zero_mem
  add_mem' := fun {a b} ha hb x hx => by
    rw [LinearMap.add_apply]; exact R.add_mem (ha x hx) (hb x hx)
  neg_mem' := fun {a} ha x hx => by
    rw [LinearMap.neg_apply]; exact R.neg_mem (ha x hx)

/-- The lattice `γ L`. -/
def img {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (γ : V ≃ₗ[K] V) (L : AddSubgroup V) :
    AddSubgroup V := L.map γ.toLinearMap.toAddMonoidHom

/-- The form `f^{-1} ψ`. -/
def scaled {K V : Type} [CommRing K] [AddCommGroup V] [Module K V] (f : Kˣ)
    (ψ : V →ₗ[K] V →ₗ[K] K) : V →ₗ[K] V →ₗ[K] K := (↑f⁻¹ : K) • ψ

theorem main :
    ∀ (K V : Type) [CommRing K] [AddCommGroup V] [Module K V] (R : Subring K)
      (ψ : V →ₗ[K] V →ₗ[K] K) (L : AddSubgroup V) (γ : V ≃ₗ[K] V) (f : Kˣ) (u : (↥R)ˣ),
      (∀ x y, ψ (γ x) (γ y) = (f : K) * ((u : ↥R) : K) * ψ x y) →
      (∀ x ∈ L, ∀ y ∈ L, ψ x y ∈ R) →
      -- 1. the quotient polarization is a morphism
      (∀ x ∈ img γ L, scaled f ψ x ∈ dualLat R (img γ L)) ∧
      -- 2. γ is an isometry up to the unit u
      (∀ x y, scaled f ψ (γ x) (γ y) = ((u : ↥R) : K) * ψ x y) ∧
      -- 3. dual lattices
      dualFor R (scaled f ψ) (img γ L) = img γ (dualFor R ψ L) ∧
      -- 4. equal degrees
      (img γ L).relIndex (dualFor R (scaled f ψ) (img γ L)) = L.relIndex (dualFor R ψ L) ∧
      (dualFor R ψ L = L → dualFor R (scaled f ψ) (img γ L) = img γ L) ∧
      -- 5. the map of the post is m times the quotient polarization
      (∀ (m : ℕ) (x : V), x ∈ dualFor R ((m : K) • scaled f ψ) (img γ L) ↔
        m • x ∈ dualFor R (scaled f ψ) (img γ L)) ∧
      -- 6. the two descriptions of the dual of the quotient
      (∀ m : ℕ, L ≤ img γ L → (∀ x ∈ img γ L, m • x ∈ L) →
        dualLat R (img γ L) ≤ dualLat R L ∧ ∀ φ ∈ dualLat R L, m • φ ∈ dualLat R (img γ L)) := by
  sorry

end OMA.S_mo_92495
