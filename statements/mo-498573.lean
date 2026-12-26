import Mathlib

/-!
# Artin-Verdier duality and the mod-n Artin reciprocity map

Source: https://mathoverflow.net/questions/498573
Credit: @Kay0k1

In Milne's formulation of unramified class field theory via Artin-Verdier duality for a global
curve/ring of integers X, taking F = Z/nZ, S = empty, and r = 2 yields a duality map
  alpha^2 : Ext^2_X(Z/nZ, G_m) -> H^1(X, Z/nZ)^vee.
We formalize the exact algebraic duality skeleton relating this map to a reciprocity homomorphism
r : A ->+ G (modeling Ar : Pic(X) -> pi_1^{ab}(X)):
1. Exactness of the mod-n quotient sequence induced by 0 -> Z ->[n] Z -> Z/nZ -> 0:
   for any exact sequence A ->[n] A ->[q] E ->[d] B ->[n] B of abelian groups, q induces an
   injection A / nA ->+ E with image ker(d), d surjects onto B[n], and when B[n] = 0 we obtain
   an additive equivalence A / nA ≃+ E.
2. Mod-n Pontryagin biduality: for every finite abelian group G and positive n : Nat, the
   evaluation map ev : G / nG ->+ Hom(Hom(G, Z/nZ), Z/nZ) is an additive equivalence.
3. Explicit reciprocity compatibility: given r : A ->+ G, the induced duality map
   alpha : A / nA ->+ Hom(Hom(G, Z/nZ), Z/nZ) induced by the pairing (a, chi) |-> chi(r(a))
   factors as alpha = ev ∘ r_mod_n; its transpose alpha^vee : Hom(G, Z/nZ) ->+ Hom(A / nA, Z/nZ)
   equals precomposition with r_mod_n; and for finite G, alpha is bijective iff r_mod_n is
   bijective.

Scope: purely algebraic exact-sequence and finite-abelian-group Pontryagin duality skeleton
corresponding to the post's diagram. Does not construct etale cohomology, Ext groups of sheaves,
Artin-Verdier duality itself, or profinite pi_1^{ab}(X), nor prove global class field theory.
-/

namespace OMA.S_mo_498573

/-- The mod-n quotient A / nA of an additive commutative group. -/
abbrev ModN (A : Type*) [AddCommGroup A] (n : ℕ) : Type _ :=
  A ⧸ (nsmulAddMonoidHom n : A →+ A).range

/-- The evaluation homomorphism G / nG ->+ Hom(Hom(G, ZMod n), ZMod n). -/
def evalModN (G : Type*) [AddCommGroup G] (n : ℕ) :
    ModN G n →+ ((G →+ ZMod n) →+ ZMod n) :=
  QuotientAddGroup.lift (nsmulAddMonoidHom n : G →+ G).range
    { toFun := fun g =>
        { toFun := fun χ => χ g
          map_zero' := rfl
          map_add' := fun _ _ => rfl }
      map_zero' := by ext χ; exact χ.map_zero
      map_add' := fun g h => by ext χ; exact χ.map_add g h }
    (by
      rintro g ⟨x, rfl⟩
      ext χ
      change χ (n • x) = 0
      rw [map_nsmul, nsmul_eq_mul]
      simp)

/-- The mod-n homomorphism A / nA ->+ G / nG induced by r : A ->+ G. -/
def mapModN {A G : Type*} [AddCommGroup A] [AddCommGroup G] (n : ℕ) (r : A →+ G) :
    ModN A n →+ ModN G n :=
  QuotientAddGroup.lift (nsmulAddMonoidHom n : A →+ A).range
    ((QuotientAddGroup.mk' (nsmulAddMonoidHom n : G →+ G).range).comp r)
    (by
      rintro a ⟨x, rfl⟩
      change QuotientAddGroup.mk' _ (r (n • x)) = 0
      rw [map_nsmul]
      exact (QuotientAddGroup.eq_zero_iff _).mpr ⟨r x, rfl⟩)

theorem main :
    -- (1) Bockstein exact sequence: 0 -> A/nA -> E -> B[n] -> 0, and A/nA ≃+ E when B[n] = 0
    (∀ (A E B : Type) [AddCommGroup A] [AddCommGroup E] [AddCommGroup B] (n : ℕ)
      (q : A →+ E) (d : E →+ B),
      Function.Exact (nsmulAddMonoidHom n : A →+ A) q →
      Function.Exact q d →
      Function.Exact d (nsmulAddMonoidHom n : B →+ B) →
      ∃ qbar : ModN A n →+ E,
        Function.Injective qbar ∧
        qbar.range = d.ker ∧
        (∀ b : B, n • b = 0 → ∃ e : E, d e = b) ∧
        ((∀ b : B, n • b = 0 → b = 0) → Function.Bijective qbar)) ∧
    -- (2) Finite abelian mod-n Pontryagin biduality: G/nG ≃+ Hom(Hom(G, ZMod n), ZMod n)
    (∀ (G : Type) [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n],
      Function.Bijective (evalModN G n)) ∧
    -- (3) Reciprocity compatibility and dual-of-reciprocity identity
    (∀ (A G : Type) [AddCommGroup A] [AddCommGroup G] [Finite G] (n : ℕ) [NeZero n]
      (r : A →+ G),
      let α : ModN A n →+ ((G →+ ZMod n) →+ ZMod n) := (evalModN G n).comp (mapModN n r)
      (∀ (a : A) (χ : G →+ ZMod n), α (QuotientAddGroup.mk a) χ = χ (r a)) ∧
      (∀ (χ : G →+ ZMod n) (a : A),
        α (QuotientAddGroup.mk a) χ =
          (χ.comp r) a) ∧
      (Function.Bijective α ↔ Function.Bijective (mapModN n r))) := by
  sorry

end OMA.S_mo_498573
