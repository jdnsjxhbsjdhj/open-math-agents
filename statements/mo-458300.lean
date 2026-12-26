import Mathlib

/- Algebraic Kummer-Selmer exact sequence underlying both elliptic curve Selmer groups over
number fields and Drinfeld module Selmer groups over function fields F_q(T). Given a commutative
diagram of A-modules consisting of a global short exact sequence 0 -> G -> H -> T -> 0 and
local short exact sequences 0 -> G_v -> H_v -> T_v -> 0 connected by localization maps
locG, locH, locT, define the Selmer module Sel = { h in H | forall v, locH v h in range k_v }
and the Tate-Shafarevich module Sha = { t in T | forall v, locT v t = 0 }. Then
Sel = i^{-1}(Sha) and 0 -> G -> Sel -> Sha -> 0 is exact. This does not formalize Galois
cohomology or the cofiniteness / finiteness theorems for Drinfeld modules over F_q(T). -/
namespace OMA.S_mo_458300

theorem main :
    ∀ (A : Type*) [CommRing A]
      (V : Type*)
      (G H T : Type*) [AddCommGroup G] [AddCommGroup H] [AddCommGroup T]
      [Module A G] [Module A H] [Module A T]
      (κ : G →ₗ[A] H) (ι : H →ₗ[A] T)
      (Gv Hv Tv : V → Type*)
      [∀ v, AddCommGroup (Gv v)] [∀ v, AddCommGroup (Hv v)] [∀ v, AddCommGroup (Tv v)]
      [∀ v, Module A (Gv v)] [∀ v, Module A (Hv v)] [∀ v, Module A (Tv v)]
      (κv : ∀ v, Gv v →ₗ[A] Hv v) (ιv : ∀ v, Hv v →ₗ[A] Tv v)
      (locG : ∀ v, G →ₗ[A] Gv v) (locH : ∀ v, H →ₗ[A] Hv v) (locT : ∀ v, T →ₗ[A] Tv v),
      Function.Injective κ →
      Function.Surjective ι →
      Function.Exact κ ι →
      (∀ v, Function.Exact (κv v) (ιv v)) →
      (∀ v, (locH v).comp κ = (κv v).comp (locG v)) →
      (∀ v, (locT v).comp ι = (ιv v).comp (locH v)) →
      let Sel : Submodule A H := ⨅ v, (LinearMap.range (κv v)).comap (locH v)
      let Sha : Submodule A T := ⨅ v, LinearMap.ker (locT v)
      Sel = Sha.comap ι ∧
      (∀ g : G, κ g ∈ Sel) ∧
      (∀ s ∈ Sel, ι s ∈ Sha) ∧
      (∀ t ∈ Sha, ∃ s ∈ Sel, ι s = t) ∧
      (∀ s ∈ Sel, ι s = 0 ↔ ∃ g : G, κ g = s) := by
  sorry

end OMA.S_mo_458300
