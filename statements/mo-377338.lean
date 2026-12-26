import Mathlib

/-!
# Weight two Dyer-Lashof operations with coefficients Z/2^k

Source: https://mathoverflow.net/questions/377338
Credit: @Kay0k1

The post asks whether mod p^k Dyer-Lashof operations make sense and to which extent they are relevant;
the motivation is p = 2 and the homology of H Z/2^k with coefficients Z/2^k.

For an E_infinity-ring X, a class of degree n in H_*(X; Z/2^k) is a map to X tensor Z/2^k from a free
module on one generator of degree n over the E_infinity-ring Z/2^k.  Its natural operations of
weight two are therefore the homotopy groups of the homotopy orbits of the symmetric group S_2 on the
tensor square of that module: the operations raising n to 2n+i form the group H_i(S_2; Z/2^k (n)), where
Z/2^k (n) is Z/2^k with the transposition acting by the sign (-1)^n.  This file computes these groups and
compares them with the mod 2 operations.  S_2 is written as the group {1, -1} of units of Z, by the sign.

1. For i = 0 (the square of the class) the group is Z/2^k when n is even and Z/2 when n is odd.
2. For every i >= 1 the group is Z/2, for every k >= 1.
3. For i >= 1 with n + i odd, reduction of coefficients Z/2^k -> Z/2 is an isomorphism on these groups.
4. For i >= 1 with n + i even, the inclusion Z/2 -> Z/2^k, 1 |-> 2^(k-1), is an isomorphism.
5. For k >= 2 the reduction is zero in case 4 and the inclusion is zero in case 3.

So apart from the square of an even class, every weight two operation over Z/2^k takes values killed
by 2, and is either a lift of a mod 2 operation or the image of one under Z/2 -> Z/2^k.
-/

namespace OMA.S_mo_377338

open CategoryTheory

/-- The action of S_2 = {1, -1} on an abelian group where -1 acts by the sign (-1)^n. -/
def signAct (n : ℕ) (A : Type) [AddCommGroup A] : Representation ℤ ℤˣ A where
  toFun u := LinearMap.lsmul ℤ A ((u ^ n : ℤˣ) : ℤ)
  map_one' := by ext x; simp
  map_mul' u v := by
    ext x
    simp only [mul_pow, Units.val_mul]
    exact mul_smul _ _ x

/-- The coefficients A(n): the group A with the transposition acting by (-1)^n. -/
abbrev Coef (n : ℕ) (A : Type) [AddCommGroup A] : Rep ℤ ℤˣ := Rep.of (signAct n A)

/-- A homomorphism of coefficient groups is equivariant for the sign actions. -/
def coefMap (n : ℕ) {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    Coef n A ⟶ Coef n B :=
  Rep.ofHom ⟨f.toIntLinearMap, fun u => by ext x; simp [signAct]⟩

/-- The group of weight two operations from degree n to degree 2n+i with coefficients A. -/
noncomputable abbrev Ops (n i : ℕ) (A : Type) [AddCommGroup A] : ModuleCat ℤ :=
  groupHomology (Coef n A) i

/-- The map on operations induced by a homomorphism of coefficients. -/
noncomputable def opsMap (n i : ℕ) {A B : Type} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    Ops n i A →ₗ[ℤ] Ops n i B :=
  (groupHomology.map (MonoidHom.id ℤˣ) (coefMap n f) i).hom

/-- Reduction Z/2^(k+1) -> Z/2. -/
def red (k : ℕ) : ZMod (2 ^ (k + 1)) →+ ZMod 2 :=
  (ZMod.castHom (dvd_pow_self 2 (Nat.succ_ne_zero k)) (ZMod 2)).toAddMonoidHom

/-- The inclusion Z/2 -> Z/2^(k+1), sending 1 to 2^k. -/
def inc (k : ℕ) : ZMod 2 →+ ZMod (2 ^ (k + 1)) :=
  ZMod.lift 2 ⟨(AddMonoidHom.mulLeft ((2 : ZMod (2 ^ (k + 1))) ^ k)).comp
    (Int.castAddHom _), by
      have h : ((2 ^ (k + 1) : ℕ) : ZMod (2 ^ (k + 1))) = 0 := ZMod.natCast_self _
      simpa [pow_succ] using h⟩

theorem main :
    -- (1) the square of the class
    (∀ n k : ℕ, Even n → Nonempty (Ops n 0 (ZMod (2 ^ (k + 1))) ≃+ ZMod (2 ^ (k + 1)))) ∧
    (∀ n k : ℕ, Odd n → Nonempty (Ops n 0 (ZMod (2 ^ (k + 1))) ≃+ ZMod 2)) ∧
    -- (2) all other operations
    (∀ n k i : ℕ, 1 ≤ i → Nonempty (Ops n i (ZMod (2 ^ (k + 1))) ≃+ ZMod 2)) ∧
    -- (3) lifts of mod 2 operations
    (∀ n k i : ℕ, 1 ≤ i → Odd (n + i) → Function.Bijective (opsMap n i (red k))) ∧
    -- (4) images of mod 2 operations
    (∀ n k i : ℕ, 1 ≤ i → Even (n + i) → Function.Bijective (opsMap n i (inc k))) ∧
    -- (5) the other comparison maps vanish when the coefficients are not Z/2
    (∀ n k i : ℕ, 1 ≤ k → 1 ≤ i → (Even (n + i) → opsMap n i (red k) = 0) ∧
      (Odd (n + i) → opsMap n i (inc k) = 0)) := by
  sorry

end OMA.S_mo_377338
