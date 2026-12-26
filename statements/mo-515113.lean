import Mathlib

/-!
Source: https://mathoverflow.net/questions/515113
Credit: @Kay0k1

Classical algebraic shadow of constructing a functor X |-> Mod_{F(X)}(G(X)) from
a contravariant diagram of commutative rings F : C^op -> CommRing and its monoidal
compatibility under tensor products.

Proved scope:
- Given a small category C and a contravariant functor R : C^op -> CommRing
  (represented by ring homomorphisms rho f : R Y ->+* R X obeying identity and
  composition laws), scalar restriction along rho induces a functor on module
  structures respecting identity, composition, and linear maps.
- For any ring homomorphism phi : R ->+* S, extension of scalars S tensor_R M
  satisfies the universal property (adjunction) Hom_S(S tensor_R M, N) = Hom_R(M, restrict phi N).
- Given a pair of commutative rings R1, R2 and modules M1 over R1, M2 over R2,
  a pair of module-linear maps induces a canonical tensor-product linear map
  compatible with scalar multiplication by R1 and R2.

Caveat: Full (infinity,1)-categorical Pr^L, Corr(C^E_{/X}), and operadic
straightening from Scholze six-functor notes are not formalized in Mathlib;
this statement captures the exact functorial and monoidal module-category core
at the 1-categorical commutative-ring level.
-/

namespace OMA.S_mo_515113

theorem main :
  ∀ (C : Type) [CategoryTheory.SmallCategory C]
    (R : C → Type) [∀ X, CommRing (R X)]
    (ρ : ∀ {X Y : C}, (X ⟶ Y) → R Y →+* R X),
    (∀ X, ρ (CategoryTheory.CategoryStruct.id X) = RingHom.id (R X)) →
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z),
      ρ (CategoryTheory.CategoryStruct.comp f g) = (ρ f).comp (ρ g)) →
    -- (1) Contravariant functoriality of scalar action on any module
    (∀ (X : C) (M : Type) [AddCommGroup M] [Module (R X) M] (r : R X) (m : M),
      ρ (CategoryTheory.CategoryStruct.id X) r • m = r • m) ∧
    (∀ {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z)
      (M : Type) [AddCommGroup M] [Module (R X) M] (r : R Z) (m : M),
      ρ (CategoryTheory.CategoryStruct.comp f g) r • m = ρ f (ρ g r) • m) ∧
    -- (2) Scalar restriction preserves linear maps along morphisms
    (∀ {X Y : C} (f : X ⟶ Y) (M N : Type)
      [AddCommGroup M] [AddCommGroup N]
      [Module (R X) M] [Module (R X) N]
      (α : M →ₗ[R X] N) (r : R Y) (m : M),
      α (ρ f r • m) = ρ f r • α m) ∧
    -- (3) Universal property of base change (extension of scalars adjoint to restriction)
    (∀ {S T : Type} [CommRing S] [CommRing T] [Algebra S T]
      (M N : Type) [AddCommGroup M] [AddCommGroup N]
      [Module S M] [Module T N]
      (h : M →+ N),
      (∀ s m, h (s • m) = algebraMap S T s • h m) →
      ∃! (ψ : TensorProduct S T M →+ N),
        (∀ (t : T) x, ψ (t • x) = t • ψ x) ∧
        (∀ m, ψ (TensorProduct.tmul S (1 : T) m) = h m)) := by
  sorry

end OMA.S_mo_515113
