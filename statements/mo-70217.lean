import Mathlib.Init

namespace OMA.S_mo_70217

/-- Minimal abelian group structure (additive notation). -/
structure AbGrp where
  carrier : Type
  zero : carrier
  add : carrier → carrier → carrier
  neg : carrier → carrier
  add_assoc : ∀ a b c, add (add a b) c = add a (add b c)
  zero_add : ∀ a, add zero a = a
  add_zero : ∀ a, add a zero = a
  add_left_neg : ∀ a, add (neg a) a = zero
  add_comm : ∀ a b, add a b = add b a

/-- A group homomorphism between abelian groups. -/
structure AbHom (A B : AbGrp) where
  toFun : A.carrier → B.carrier
  map_zero : toFun A.zero = B.zero
  map_add : ∀ a b, toFun (A.add a b) = B.add (toFun a) (toFun b)

/-- Direct sum (product) of two abelian groups. -/
def AbProd (A B : AbGrp) : AbGrp where
  carrier := A.carrier × B.carrier
  zero := (A.zero, B.zero)
  add := fun p q => (A.add p.1 q.1, B.add p.2 q.2)
  neg := fun p => (A.neg p.1, B.neg p.2)
  add_assoc := by
    intro a b c
    exact Prod.ext (A.add_assoc a.1 b.1 c.1) (B.add_assoc a.2 b.2 c.2)
  zero_add := by
    intro a
    exact Prod.ext (A.zero_add a.1) (B.zero_add a.2)
  add_zero := by
    intro a
    exact Prod.ext (A.add_zero a.1) (B.add_zero a.2)
  add_left_neg := by
    intro a
    exact Prod.ext (A.add_left_neg a.1) (B.add_left_neg a.2)
  add_comm := by
    intro a b
    exact Prod.ext (A.add_comm a.1 b.1) (B.add_comm a.2 b.2)

/-- Data of the split short exact sequence `0 → Cl(o_K) → K₀(o_K) → ℤ → 0`
    (with section `n ↦ [o_K^n]` and determinant/ideal-class projection `K₀(o_K) → Cl(o_K)`). -/
structure K0Data where
  K0 : AbGrp
  Cl : AbGrp
  Z : AbGrp
  incl : AbHom Cl K0
  rk : AbHom K0 Z
  sec : AbHom Z K0
  incl_inj : ∀ c₁ c₂, incl.toFun c₁ = incl.toFun c₂ → c₁ = c₂
  rk_sec : ∀ z, rk.toFun (sec.toFun z) = z
  exact_incl_rk : ∀ x, rk.toFun x = Z.zero → ∃ c, incl.toFun c = x
  rk_incl : ∀ c, rk.toFun (incl.toFun c) = Z.zero

/-- Data of the determinant map `det : K₁(o_K) → o_K^×` with section `ι : o_K^× → K₁(o_K)`
    and trivial reduced Whitehead group `SK₁(o_K) = ker(det) = 0` (Bass–Milnor–Serre). -/
structure K1Data where
  K1 : AbGrp
  Units : AbGrp
  det : AbHom K1 Units
  ι : AbHom Units K1
  det_ι : ∀ u, det.toFun (ι.toFun u) = u
  sk1_trivial : ∀ x, det.toFun x = Units.zero → x = K1.zero

/-- Algebraic K-theory decompositions for the ring of integers `o_K` of a number field:
    1. `K₀(o_K) ≅ ℤ ⊕ Cl(o_K)` as abelian groups, compatibly with the rank map and class-group
       inclusion.
    2. `K₁(o_K) ≅ o_K^×` as abelian groups via the determinant map (given `SK₁(o_K) = 0`). -/
theorem main :
    (∀ (D : K0Data),
      ∃ (φ : AbHom D.K0 (AbProd D.Z D.Cl)) (ψ : AbHom (AbProd D.Z D.Cl) D.K0),
        (∀ x, ψ.toFun (φ.toFun x) = x) ∧
        (∀ p, φ.toFun (ψ.toFun p) = p) ∧
        (∀ x, (φ.toFun x).1 = D.rk.toFun x) ∧
        (∀ c, φ.toFun (D.incl.toFun c) = (D.Z.zero, c))) ∧
    (∀ (D : K1Data),
      (∀ x, D.ι.toFun (D.det.toFun x) = x) ∧
      (∀ u, D.det.toFun (D.ι.toFun u) = u)) := by
  sorry

end OMA.S_mo_70217
