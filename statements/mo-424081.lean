import Mathlib

/-!
# Commutative `C*`-Algebra Functoriality and Algebraic Even Fredholm Modules

Source: https://mathoverflow.net/questions/424081

MathOverflow question 424081 asks for a geometric/topological description of
Kasparov's bivariant `KK`-theory `KK(C(X), C(Y))` for compact Hausdorff spaces
`X, Y` and the Kasparov pairing in that setting.

This statement formalizes the foundational functorial and `K`-homological
properties of `C(X, ℂ)` and even Fredholm modules over unital `ℂ`-algebras:
1. Pullback contravariance: every continuous map `f : C(X, Y)` induces a unital
   `⋆`-algebra homomorphism `pullback f : C(Y, ℂ) →⋆ₐ[ℂ] C(X, ℂ)` satisfying
   `pullback id = id` and `pullback (g.comp f) = (pullback f).comp (pullback g)`.
2. For compact Hausdorff spaces `X, Y`, `pullback f` is injective iff `f` is
   surjective, and `pullback f` is surjective iff `f` is injective (via
   Urysohn's lemma and Tietze's extension theorem).
3. Character separation: for any compact Hausdorff space `X`, point evaluation
   `x ↦ (g ↦ g x)` injects `X` into `C(X, ℂ) →⋆ₐ[ℂ] ℂ`, and continuous maps
   `f : C(X, Y)` are uniquely determined by `pullback f`.
4. Even Fredholm modules (finite-dimensional / compact-commutator model) over
   any unital `⋆`-algebra `A`: defined as pairs of `⋆`-representations `(ρ₊, ρ₋)`
   on `ℂ`-Hilbert spaces `(H₊, H₋)` together with a bounded operator
   `F : H₊ →L[ℂ] H₋` having a parametrix `G : H₋ →L[ℂ] H₊` such that
   `G F - 1`, `F G - 1`, and `F ρ₊(a) - ρ₋(a) F` are all compact operators.
   We prove functoriality of pullback along any unital `⋆`-algebra homomorphism
   `φ : B →⋆ₐ[ℂ] A`, giving covariant functoriality
   `pullFredholm (pullback (g.comp f)) M = pullFredholm (pullback g) (pullFredholm (pullback f) M)`
   on `C(X, ℂ)`.

What is not stated: the full Kasparov product `KK(A, B) × KK(B, C) → KK(A, C)`,
Hilbert `C*`-modules over `C(Y)`, Gelfand-Naimark surjectivity of point
evaluations onto the spectrum of `C(X, ℂ)`, direct sums, opposite/inversion,
or finite-dimensional Fredholm index vanishing.

Credit: @yhay81
-/

namespace OMA.S_mo_424081

universe u

/-- Pullback unital `⋆`-algebra homomorphism `f* : C(Y, ℂ) →⋆ₐ[ℂ] C(X, ℂ)`. -/
noncomputable def pullback {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) :
    C(Y, ℂ) →⋆ₐ[ℂ] C(X, ℂ) where
  toFun g := g.comp f
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- Point-evaluation `⋆`-algebra homomorphism `ev_x : C(X, ℂ) →⋆ₐ[ℂ] ℂ`. -/
noncomputable def evalChar {X : Type u} [TopologicalSpace X] (x : X) : C(X, ℂ) →⋆ₐ[ℂ] ℂ where
  toFun g := g x
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl
  commutes' _ := rfl
  map_star' _ := rfl

/-- An algebraic even Fredholm module over a unital `ℂ`-`⋆`-algebra `A`. -/
structure EvenFredholm (A : Type u) [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A] where
  Hp : Type u
  Hm : Type u
  [instNp : NormedAddCommGroup Hp]
  [instIp : InnerProductSpace ℂ Hp]
  [instCp : CompleteSpace Hp]
  [instNm : NormedAddCommGroup Hm]
  [instIm : InnerProductSpace ℂ Hm]
  [instCm : CompleteSpace Hm]
  ρp : A →⋆ₐ[ℂ] (Hp →L[ℂ] Hp)
  ρm : A →⋆ₐ[ℂ] (Hm →L[ℂ] Hm)
  F : Hp →L[ℂ] Hm
  G : Hm →L[ℂ] Hp
  comp_GF : IsCompactOperator (G.comp F - ContinuousLinearMap.id ℂ Hp)
  comp_FG : IsCompactOperator (F.comp G - ContinuousLinearMap.id ℂ Hm)
  comm_F : ∀ a : A, IsCompactOperator (F.comp (ρp a) - (ρm a).comp F)
  comm_G : ∀ a : A, IsCompactOperator (G.comp (ρm a) - (ρp a).comp G)

/-- Pullback (functorial restriction) of an even Fredholm module along a `⋆`-algebra map. -/
noncomputable def pullFredholm {A B : Type u} [Ring A] [Algebra ℂ A] [StarRing A] [StarModule ℂ A]
    [Ring B] [Algebra ℂ B] [StarRing B] [StarModule ℂ B]
    (φ : B →⋆ₐ[ℂ] A) (M : EvenFredholm A) : EvenFredholm B :=
  letI := M.instNp; letI := M.instIp; letI := M.instCp
  letI := M.instNm; letI := M.instIm; letI := M.instCm
  { Hp := M.Hp
    Hm := M.Hm
    instNp := M.instNp
    instIp := M.instIp
    instCp := M.instCp
    instNm := M.instNm
    instIm := M.instIm
    instCm := M.instCm
    ρp := M.ρp.comp φ
    ρm := M.ρm.comp φ
    F := M.F
    G := M.G
    comp_GF := M.comp_GF
    comp_FG := M.comp_FG
    comm_F := fun b => M.comm_F (φ b)
    comm_G := fun b => M.comm_G (φ b) }

theorem main : (∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)), pullback (ContinuousMap.id X) = StarAlgHom.id ℂ C(X, ℂ) ∧ pullback (g.comp f) = (pullback f).comp (pullback g)) ∧ (∀ {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y] (f : C(X, Y)), (Function.Injective (pullback f) ↔ Function.Surjective f) ∧ (Function.Surjective (pullback f) ↔ Function.Injective f)) ∧ (∀ {X Y : Type u} [TopologicalSpace X] [CompactSpace X] [T2Space X] [TopologicalSpace Y] [CompactSpace Y] [T2Space Y], Function.Injective (evalChar (X := X)) ∧ ∀ f g : C(X, Y), pullback f = pullback g → f = g) ∧ (∀ {X Y Z : Type u} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z] (f : C(X, Y)) (g : C(Y, Z)) (M : EvenFredholm C(X, ℂ)), pullFredholm (pullback (g.comp f)) M = pullFredholm (pullback g) (pullFredholm (pullback f) M)) := by sorry

end OMA.S_mo_424081
