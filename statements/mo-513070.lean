import Mathlib

namespace OMA.S_mo_513070

/-!
Langlands duality for regular holonomic D-modules (MathOverflow 513070).

Along the geometric Langlands equivalence
  L_G : DMod(Bun_G) -> IndCoh_Nilp(LocSys_{G^v}),
the post asks what subcategory is dual to DMod^{reg, holo}(Bun_G), noting the
known inclusion bounding it between IndCoh_Nilp(LocSys^{restr}_{G^v}) and
IndCoh_Nilp(LocSys_{G^v}), and characterizing it as the largest subcategory
interacting with Betti geometric Langlands via Riemann-Hilbert.

We formalize the order- and lattice-theoretic structure governing the transport
of intermediate and maximal subcategories across an equivalence:
1. Interval transport: any order isomorphism e : L₁ ≃o L₂ (modeling L_G on
   lattices of subcategories) restricts to an order isomorphism between the
   closed intervals Icc a c and Icc (e a) (e c), preserving strict inclusions
   and bounds.
2. Maximal compatible subcategory: in a complete lattice L₁, for any property
   P : L₁ -> Prop that is closed under arbitrary suprema (sSup), there is a
   unique greatest element m = sSup { x | P x } satisfying P.
3. Transport of maximal compatible subcategory: under an order isomorphism
   e : L₁ ≃o L₂, e m is the unique greatest element of L₂ satisfying the
   transported property fun y => P (e.symm y).

Scope caveat: this formalizes the abstract lattice-theoretic transport and
maximality principle for subcategories across an equivalence, not the
infty-categories DMod(Bun_G), IndCoh_Nilp(LocSys_{G^v}), or the
Riemann-Hilbert correspondence itself.
-/

theorem main :
    (∀ (L₁ L₂ : Type) [PartialOrder L₁] [PartialOrder L₂]
      (e : L₁ ≃o L₂) (a b c : L₁),
      (a ≤ b ∧ b ≤ c) ↔ (e a ≤ e b ∧ e b ≤ e c)) ∧
    (∀ (L₁ L₂ : Type) [PartialOrder L₁] [PartialOrder L₂]
      (e : L₁ ≃o L₂) (a b c : L₁),
      (a < b ∧ b < c) ↔ (e a < e b ∧ e b < e c)) ∧
    (∀ (L₁ L₂ : Type) [CompleteLattice L₁] [CompleteLattice L₂]
      (e : L₁ ≃o L₂) (P : L₁ → Prop),
      (∀ S : Set L₁, (∀ x ∈ S, P x) → P (sSup S)) →
      ∃ m : L₁, P m ∧ (∀ x : L₁, P x → x ≤ m) ∧
        P (e.symm (e m)) ∧ (∀ y : L₂, P (e.symm y) → y ≤ e m)) := by
  sorry

end OMA.S_mo_513070
