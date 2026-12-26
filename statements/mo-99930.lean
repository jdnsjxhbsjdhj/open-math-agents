import Mathlib

/- Algebraic core of Wiles' numerical criterion for augmented rings and the
explicit complete intersection model R_n = Z[x] / (x * (x - n)) (mo-99930).
In the post, Wiles' numerical criterion (Darmon-Diamond-Taylor, Theorem 5.3)
states that a surjective morphism phi : R -> T of augmented complete
intersections over O with augmentations pi_R, pi_T is an isomorphism iff
  |ker pi_R / (ker pi_R)^2| <= |O / pi_T(Ann_T(ker pi_T))|.
We prove:
1. (Functoriality of augmentation ideals and cotangent spaces) For any
   surjective ring homomorphism phi : R ->+* T compatible with augmentations
   pi_R : R ->+* O and pi_T : T ->+* O (i.e. pi_T.comp phi = pi_R), writing
   I_R = RingHom.ker pi_R and I_T = RingHom.ker pi_T, we have I_R.map phi = I_T
   and I_R^2.map phi = I_T^2, so phi induces a surjective ring/additive map
   R / I_R^2 ->> T / I_T^2 restricting to a surjection I_R / I_R^2 ->> I_T / I_T^2.
2. (Invariance under isomorphisms) If phi : R ≃+* T is a ring equivalence
   compatible with augmentations pi_R, pi_T, then phi maps Ann_R(I_R) onto
   Ann_T(I_T), so the congruence ideals pi_R(Ann_R(I_R)) and pi_T(Ann_T(I_T))
   coincide, and the cotangent quotients R / I_R^2 and T / I_T^2 are equivalent.
3. (Exact Wiles criterion for the model family R_n = Z[X] / (X*(X-n)))
   For any integer n >= 1, define R_n = Z[X] / (X*(X-n)) with augmentation
   pi_n : R_n ->+* Z sending X |-> 0. Prove that:
   - the cotangent quotient I_{R_n} / I_{R_n}^2 is isomorphic (as an additive
     group) to ZMod n, hence has cardinality n;
   - the congruence ideal pi_n(Ann_{R_n}(I_{R_n})) equals Ideal.span {(n : Z)},
     so Z / pi_n(Ann_{R_n}(I_{R_n})) has cardinality n;
   - for any positive integers m, k, the square-zero extension
     R_{m,k} = WilesModel m ⊕ ZMod k (augmented via pi_m) maps surjectively
     onto WilesModel m by first projection phi, and phi is bijective iff
     Nat.card (I_{R_{m,k}} / I_{R_{m,k}}^2) <= Nat.card (Z / pi_m(Ann(I_m)))
     (both equivalent to k = 1).
Does not formalize the Bloch-Kato conjecture or general complete intersections
over discrete valuation rings. -/
namespace OMA.S_mo_99930

/-- The augmented ring R_n = Z[X] / (X * (X - n)). -/
abbrev WilesModel (n : ℕ) : Type :=
  Polynomial ℤ ⧸ Ideal.span {Polynomial.X * (Polynomial.X - Polynomial.C (n : ℤ))}

/-- The augmentation pi_n : R_n ->+* Z sending X |-> 0. -/
noncomputable def wilesAug (n : ℕ) : WilesModel n →+* ℤ :=
  Ideal.Quotient.lift
    (Ideal.span {Polynomial.X * (Polynomial.X - Polynomial.C (n : ℤ))})
    (Polynomial.evalRingHom 0)
    (by
      intro p hp
      rw [Ideal.mem_span_singleton] at hp
      rcases hp with ⟨q, rfl⟩
      simp)

/-- The augmentation ideal I_n = ker(pi_n) of R_n. -/
noncomputable def wilesAugIdeal (n : ℕ) : Ideal (WilesModel n) :=
  RingHom.ker (wilesAug n)

/-- The congruence ideal eta_n = pi_n(Ann_{R_n}(I_n)) in Z. -/
noncomputable def wilesCongIdeal (n : ℕ) : Ideal ℤ :=
  (Submodule.annihilator (wilesAugIdeal n)).map (wilesAug n)

/-- The cotangent group I_n / I_n^2 realized as the image of I_n in R_n / I_n^2. -/
noncomputable def cotangent {R O : Type*} [CommRing R] [CommRing O]
    (π : R →+* O) : Submodule R (R ⧸ (RingHom.ker π) ^ 2) :=
  Submodule.map (Ideal.Quotient.mkₐ R ((RingHom.ker π) ^ 2)).toLinearMap (RingHom.ker π)

/-- Square-zero extension of WilesModel m by ZMod k along the augmentation pi_m. -/
def WilesExt (m k : ℕ) : Type := WilesModel m × ZMod k

/-- Commutative ring structure on WilesExt m k with (r1, y1)*(r2, y2) = (r1*r2, pi(r1)*y2 + pi(r2)*y1). -/
noncomputable instance instCommRingWilesExt (m k : ℕ) : CommRing (WilesExt m k) where
  add a b := (a.1 + b.1, a.2 + b.2)
  add_assoc a b c := Prod.ext (add_assoc _ _ _) (add_assoc _ _ _)
  zero := (0, 0)
  zero_add a := Prod.ext (zero_add _) (zero_add _)
  add_zero a := Prod.ext (add_zero _) (add_zero _)
  neg a := (-a.1, -a.2)
  sub a b := (a.1 - b.1, a.2 - b.2)
  sub_eq_add_neg a b := Prod.ext (sub_eq_add_neg _ _) (sub_eq_add_neg _ _)
  neg_add_cancel a := Prod.ext (neg_add_cancel _) (neg_add_cancel _)
  add_comm a b := Prod.ext (add_comm _ _) (add_comm _ _)
  nsmul n a := (n • a.1, n • a.2)
  nsmul_zero a := Prod.ext (zero_nsmul _) (zero_nsmul _)
  nsmul_succ n a := Prod.ext (succ_nsmul _ _) (succ_nsmul _ _)
  zsmul z a := (z • a.1, z • a.2)
  zsmul_zero' a := Prod.ext (zero_zsmul _) (zero_zsmul _)
  zsmul_succ' n a := Prod.ext (SubNegMonoid.zsmul_succ' n _) (SubNegMonoid.zsmul_succ' n _)
  zsmul_neg' n a := Prod.ext (SubNegMonoid.zsmul_neg' n _) (SubNegMonoid.zsmul_neg' n _)
  mul a b := (a.1 * b.1, (wilesAug m a.1 : ZMod k) * b.2 + (wilesAug m b.1 : ZMod k) * a.2)
  mul_assoc a b c := Prod.ext (mul_assoc _ _ _) (by
    change (wilesAug m (a.1 * b.1) : ZMod k) * c.2 + (wilesAug m c.1 : ZMod k) *
        ((wilesAug m a.1 : ZMod k) * b.2 + (wilesAug m b.1 : ZMod k) * a.2) =
      (wilesAug m a.1 : ZMod k) *
        ((wilesAug m b.1 : ZMod k) * c.2 + (wilesAug m c.1 : ZMod k) * b.2) +
        (wilesAug m (b.1 * c.1) : ZMod k) * a.2
    simp only [map_mul, Int.cast_mul]; ring)
  one := (1, 0)
  one_mul a := Prod.ext (one_mul _) (by
    change (wilesAug m 1 : ZMod k) * a.2 + (wilesAug m a.1 : ZMod k) * 0 = a.2
    simp)
  mul_one a := Prod.ext (mul_one _) (by
    change (wilesAug m a.1 : ZMod k) * 0 + (wilesAug m 1 : ZMod k) * a.2 = a.2
    simp)
  mul_comm a b := Prod.ext (mul_comm _ _) (by
    change (wilesAug m a.1 : ZMod k) * b.2 + (wilesAug m b.1 : ZMod k) * a.2 =
      (wilesAug m b.1 : ZMod k) * a.2 + (wilesAug m a.1 : ZMod k) * b.2
    ring)
  left_distrib a b c := Prod.ext (left_distrib _ _ _) (by
    change (wilesAug m a.1 : ZMod k) * (b.2 + c.2) + (wilesAug m (b.1 + c.1) : ZMod k) * a.2 =
      ((wilesAug m a.1 : ZMod k) * b.2 + (wilesAug m b.1 : ZMod k) * a.2) +
      ((wilesAug m a.1 : ZMod k) * c.2 + (wilesAug m c.1 : ZMod k) * a.2)
    simp only [map_add, Int.cast_add]; ring)
  right_distrib a b c := Prod.ext (right_distrib _ _ _) (by
    change (wilesAug m (a.1 + b.1) : ZMod k) * c.2 + (wilesAug m c.1 : ZMod k) * (a.2 + b.2) =
      ((wilesAug m a.1 : ZMod k) * c.2 + (wilesAug m c.1 : ZMod k) * a.2) +
      ((wilesAug m b.1 : ZMod k) * c.2 + (wilesAug m c.1 : ZMod k) * b.2)
    simp only [map_add, Int.cast_add]; ring)
  zero_mul a := Prod.ext (zero_mul _) (by
    change (wilesAug m 0 : ZMod k) * a.2 + (wilesAug m a.1 : ZMod k) * 0 = 0
    simp)
  mul_zero a := Prod.ext (mul_zero _) (by
    change (wilesAug m a.1 : ZMod k) * 0 + (wilesAug m 0 : ZMod k) * a.2 = 0
    simp)

/-- First projection WilesExt m k ->+* WilesModel m. -/
noncomputable def wilesExtProj (m k : ℕ) : WilesExt m k →+* WilesModel m where
  toFun := Prod.fst
  map_one' := rfl
  map_mul' _ _ := rfl
  map_zero' := rfl
  map_add' _ _ := rfl

/-- Augmentation on WilesExt m k induced by wilesAug m. -/
noncomputable def wilesExtAug (m k : ℕ) : WilesExt m k →+* ℤ :=
  (wilesAug m).comp (wilesExtProj m k)

theorem main :
    (∀ {R T O : Type*} [CommRing R] [CommRing T] [CommRing O]
        (φ : R →+* T) (πR : R →+* O) (πT : T →+* O),
        Function.Surjective φ → πT.comp φ = πR →
        (RingHom.ker πR).map φ = RingHom.ker πT ∧
        ((RingHom.ker πR) ^ 2).map φ = (RingHom.ker πT) ^ 2) ∧
    (∀ {R T O : Type*} [CommRing R] [CommRing T] [CommRing O]
        (e : R ≃+* T) (πR : R →+* O) (πT : T →+* O),
        πT.comp e.toRingHom = πR →
        (Submodule.annihilator (RingHom.ker πR)).map πR =
        (Submodule.annihilator (RingHom.ker πT)).map πT) ∧
    (∀ (n : ℕ), 0 < n →
        Nat.card (cotangent (wilesAug n)) = n ∧
        wilesCongIdeal n = Ideal.span {(n : ℤ)} ∧
        Nat.card (ℤ ⧸ wilesCongIdeal n) = n) ∧
    (∀ (m k : ℕ), 0 < m → 0 < k →
        Function.Surjective (wilesExtProj m k) ∧
        (wilesAug m).comp (wilesExtProj m k) = wilesExtAug m k ∧
        Nat.card (cotangent (wilesExtAug m k)) = m * k ∧
        (Function.Bijective (wilesExtProj m k) ↔
          Nat.card (cotangent (wilesExtAug m k)) ≤ Nat.card (ℤ ⧸ wilesCongIdeal m))) := by
  sorry

end OMA.S_mo_99930
