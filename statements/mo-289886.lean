import Mathlib

/-!
# Lichtenbaum cohomology groups are not the points of a scheme

Source: https://mathoverflow.net/questions/289886

Question (1) of the post asks for a scheme H over the field of definition k whose k-points are
the Lichtenbaum group of X_0, whose complex points are the Lichtenbaum group of X, and such
that the map induced by k -> C is the natural base change map. The post expects a negative
answer because of the Brauer group, the case (n, d) = (3, 1). The statement makes this precise.

1. For every scheme Y over k and every field extension K of k the map Y(k) -> Y(K) is
   injective. Hence no scheme represents a pair of sets with a non-injective comparison map.
2. Take X_0 = Spec k, a smooth projective variety, and (n, d) = (3, 1). The group
   H^3_L(Spec k, Z(1)) is H^2_et(Spec k, G_m), that is, the Brauer group of k, and base change
   sends the class of A to the class of C tensor A. For every field k with an embedding
   in C that carries a field ordering (for instance k = Q or any subfield of R) there is no
   scheme Y over k with bijections Y(k) = Br(k) and Y(C) = Br(C) compatible with base change.

BrauerGroup is the set of Brauer classes of finite-dimensional central simple algebras, as in
Mathlib. Its identification with H^3_L(Spec k, Z(1)) is standard and is used only as
motivation: it is not part of the formal statement. Question (2), on higher (group) stacks and
their homotopy, is not addressed.
-/

open AlgebraicGeometry CategoryTheory TensorProduct

namespace OMA.S_mo_289886

/-- The K-points over k of a k-scheme s : Y -> Spec k. -/
def Pts (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Scheme.{0})
    (s : Y ⟶ Spec (CommRingCat.of k)) : Type :=
  {g : Spec (CommRingCat.of K) ⟶ Y // g ≫ s = Spec.map (CommRingCat.ofHom (algebraMap k K))}

/-- The natural map Y(k) -> Y(K). -/
noncomputable def basePt (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Scheme.{0})
    (s : Y ⟶ Spec (CommRingCat.of k)) (g : Pts k k Y s) : Pts k K Y s :=
  ⟨Spec.map (CommRingCat.ofHom (algebraMap k K)) ≫ g.1, by
    rw [Category.assoc, g.2, ← Spec.map_comp, ← CommRingCat.ofHom_comp]⟩

/-- The Brauer class of a central simple algebra. -/
def cls {k : Type} [Field k] (A : CSA.{0, 0} k) : BrauerGroup.{0, 0} k :=
  Quotient.mk (Brauer.CSA_Setoid k) A

theorem main :
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (Y : Scheme.{0})
      (s : Y ⟶ Spec (CommRingCat.of k)), Function.Injective (basePt k K Y s)) ∧
    (∀ (k K : Type) [Field k] [Field K] [Algebra k K] (H₀ H : Type) (res : H₀ → H),
      ¬ Function.Injective res →
      ¬ ∃ (Y : Scheme.{0}) (s : Y ⟶ Spec (CommRingCat.of k)) (e₀ : Pts k k Y s ≃ H₀)
        (e : Pts k K Y s ≃ H), ∀ g, e (basePt k K Y s g) = res (e₀ g)) ∧
    (∀ (k : Type) [Field k] [LinearOrder k] [IsStrictOrderedRing k] [Algebra k ℂ],
      ¬ ∃ (Y : Scheme.{0}) (s : Y ⟶ Spec (CommRingCat.of k))
        (e₀ : Pts k k Y s ≃ BrauerGroup.{0, 0} k) (e : Pts k ℂ Y s ≃ BrauerGroup.{0, 0} ℂ),
        ∀ (g : Pts k k Y s) (A : CSA.{0, 0} k) (B : CSA.{0, 0} ℂ),
          e₀ g = cls A → Nonempty ((ℂ ⊗[k] A) ≃ₐ[ℂ] B) →
          e (basePt k ℂ Y s g) = cls B) := by
  sorry

end OMA.S_mo_289886
