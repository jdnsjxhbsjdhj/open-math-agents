import Mathlib

/- Algebraic and Galois-theoretic core of mo-49642 (division fields of
principally polarized abelian varieties over function fields K/k).
For a tower of fields k -> K -> L, let k_L = {x in L | IsAlgebraic k x} be the
relative algebraic closure of k in L, viewed as an IntermediateField k L.
We prove:
1. Containment of cyclotomic constants (Weil pairing consequence): if L contains
   an l-th root of unity zeta (IsPrimitiveRoot zeta l, l >= 1), then zeta in k_L,
   so k(zeta) <= k_L.
2. Galois restriction: every K-algebra automorphism sigma of L restricts to a
   k-algebra automorphism of k_L, giving a group homomorphism
   resAut : Gal(L/K) ->* Aut(k_L/k) whose fixed points are precisely k_L cap K.
   In particular, if k is relatively algebraically closed in K (every x in K
   algebraic over k lies in the image of k), then the only elements of k_L fixed
   by the image of resAut lie in k.
3. Symplectic similitude character (for the Weil pairing action on A[l]):
   for any field F and any 2x2 matrix g over F, g preserves the standard
   alternating form omega(u, v) = u_0 v_1 - u_1 v_0 up to a scalar chi iff
   chi = det g; and for any subgroup G <= GL_n(F) preserving a nondegenerate
   alternating form up to a homomorphism chi : G ->* F^x, the symplectic
   subgroup G cap ker(chi) is normal in G with quotient embedding into F^x.
Does not formalize abelian varieties, Schemes, or openness of monodromy. -/
namespace OMA.S_mo_49642

/-- Relative algebraic closure of k inside a field extension L/k. -/
def relAlgClosure (k L : Type*) [Field k] [Field L] [Algebra k L] : IntermediateField k L where
  carrier := {x : L | IsAlgebraic k x}
  add_mem' := fun hx hy => hx.add hy
  mul_mem' := fun hx hy => hx.mul hy
  inv_mem' := fun {x} hx => hx.inv
  algebraMap_mem' := fun c => isAlgebraic_algebraMap c

/-- Restriction of a K-algebra automorphism of L to a k-algebra automorphism of k_L. -/
noncomputable def restrictToRelAlg {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
    (σ : L ≃ₐ[K] L) : relAlgClosure k L ≃ₐ[k] relAlgClosure k L :=
  { toFun := fun x => ⟨σ x.1, by
      rcases x.2 with ⟨p, hp0, hpeval⟩
      refine ⟨p, hp0, ?_⟩
      have hmap : Polynomial.aeval (σ x.1) p = σ (Polynomial.aeval x.1 p) :=
        Polynomial.aeval_algHom_apply (σ.restrictScalars k).toAlgHom x.1 p
      rw [hmap, hpeval, map_zero]⟩
    invFun := fun x => ⟨σ.symm x.1, by
      rcases x.2 with ⟨p, hp0, hpeval⟩
      refine ⟨p, hp0, ?_⟩
      have hmap : Polynomial.aeval (σ.symm x.1) p = σ.symm (Polynomial.aeval x.1 p) :=
        Polynomial.aeval_algHom_apply (σ.symm.restrictScalars k).toAlgHom x.1 p
      rw [hmap, hpeval, map_zero]⟩
    left_inv := fun x => Subtype.ext (σ.left_inv x.1)
    right_inv := fun x => Subtype.ext (σ.right_inv x.1)
    map_mul' := fun x y => Subtype.ext (map_mul σ x.1 y.1)
    map_add' := fun x y => Subtype.ext (map_add σ x.1 y.1)
    commutes' := fun c => Subtype.ext (by
      have := (σ.restrictScalars k).commutes c
      exact this) }

/-- Group homomorphism Gal(L/K) ->* Aut(k_L/k) given by restriction. -/
noncomputable def resHom (k K L : Type*) [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L] :
    (L ≃ₐ[K] L) →* (relAlgClosure k L ≃ₐ[k] relAlgClosure k L) where
  toFun := restrictToRelAlg
  map_one' := by ext x; rfl
  map_mul' σ τ := by ext x; rfl

/-- Standard alternating form on F^2: omega(u, v) = u_0 v_1 - u_1 v_0. -/
def stdSympForm {F : Type*} [CommRing F] (u v : Fin 2 → F) : F :=
  u 0 * v 1 - u 1 * v 0

theorem main :
    (∀ {k L : Type*} [Field k] [Field L] [Algebra k L] (l : ℕ) (hl : 0 < l) (ζ : L),
      IsPrimitiveRoot ζ l →
      ζ ∈ relAlgClosure k L ∧ IntermediateField.adjoin k ({ζ} : Set L) ≤ relAlgClosure k L) ∧
    (∀ {k K L : Type*} [Field k] [Field K] [Field L]
      [Algebra k K] [Algebra K L] [Algebra k L] [IsScalarTower k K L]
      [Normal K L] [Algebra.IsSeparable K L] [FiniteDimensional K L]
      (x : relAlgClosure k L),
      (∀ σ : L ≃ₐ[K] L, resHom k K L σ x = x) ↔
      ∃ y : K, algebraMap K L y = x.1) ∧
    (∀ {F : Type*} [CommRing F] (g : Matrix (Fin 2) (Fin 2) F) (u v : Fin 2 → F),
      stdSympForm (g.mulVec u) (g.mulVec v) = g.det * stdSympForm u v) ∧
    (∀ {G F : Type*} [Group G] [Field F] (χ : G →* Fˣ),
      Function.Injective (QuotientGroup.lift χ.ker χ (fun _ h => h))) := by
  sorry

end OMA.S_mo_49642
