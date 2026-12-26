/-
Braid group mutation action on exceptional collections in K_0 (Gorodentsev-Rudakov)

Source: https://mathoverflow.net/questions/309922
The question asks whether the braid group action by mutations on full exceptional
collections in D^b(X) is always transitive. A comment notes that even on P^1 one
must include shifts for transitivity.

We formalize the exact Gorodentsev-Rudakov / Bondal braid group action by left
and right mutations on exceptional collections in any abelian group / Z-module K
equipped with an arbitrary bilinear Euler form chi : K ->ₗ[Z] K ->ₗ[Z] Z:
1. Definition of IsExcColl chi e:
   chi (e i) (e i) = 1 for all i, and chi (e i) (e j) = 0 for all j < i.
2. Left mutation leftMut chi i e (swapping positions i, i+1 to
   (e_{i+1} - chi(e_i, e_{i+1}) • e_i, e_i)) and right mutation rightMut chi i e
   (swapping positions i, i+1 to (e_{i+1}, e_i - chi(e_i, e_{i+1}) • e_{i+1})).
3. Exact braid-group axioms for ALL n, ALL K, ALL bilinear forms chi, and ALL
   exceptional collections e:
   - Preservation of exceptionality: leftMut and rightMut preserve IsExcColl;
   - Invertibility: rightMut chi i (leftMut chi i e) = e and
     leftMut chi i (rightMut chi i e) = e;
   - Far commutativity: if i + 2 <= j and j + 1 < n,
     leftMut chi i (leftMut chi j e) = leftMut chi j (leftMut chi i e);
   - Artin braid relation: if i + 2 < n,
     leftMut chi i (leftMut chi (i+1) (leftMut chi i e)) =
     leftMut chi (i+1) (leftMut chi i (leftMut chi (i+1) e)).
4. Concrete P^1 helix (K_0(P^1) = Z x Z with Riemann-Roch form
   chi((r1, d1), (r2, d2)) = r1 * d2 - r2 * d1 + r1 * r2):
   (O(0), O(1)) = ((1, 0), (1, 1)) is an exceptional collection, and iterating
   leftMut 0 produces (s(k)*(1, -k), s(k-1)*(1, 1-k)) with cohomological shift
   sign s(k) = (-1)^((k + 1) / 2) for all k : Nat (hence infinitely many
   distinct collections without shifts).

Not formalized: derived-category mutation functors and transitivity on surfaces.

Conventions: Explicit universe u for K; Z-bilinear Euler form via LinearMap.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_309922

universe u

/-- An exceptional collection of length n with respect to a Z-bilinear Euler form chi. -/
def IsExcColl {K : Type u} [AddCommGroup K] (χ : K →ₗ[ℤ] K →ₗ[ℤ] ℤ) {n : ℕ}
    (e : Fin n → K) : Prop :=
  (∀ i : Fin n, χ (e i) (e i) = 1) ∧ (∀ i j : Fin n, j < i → χ (e i) (e j) = 0)

/-- Left mutation L_i swapping positions i and i+1 (for i + 1 < n). -/
def leftMut {K : Type u} [AddCommGroup K] (χ : K →ₗ[ℤ] K →ₗ[ℤ] ℤ) {n : ℕ}
    (i : ℕ) (hi : i + 1 < n) (e : Fin n → K) : Fin n → K :=
  fun k =>
    if k.val = i then e ⟨i + 1, hi⟩ - χ (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩) • e ⟨i, by omega⟩
    else if k.val = i + 1 then e ⟨i, by omega⟩
    else e k

/-- Right mutation R_i swapping positions i and i+1 (for i + 1 < n). -/
def rightMut {K : Type u} [AddCommGroup K] (χ : K →ₗ[ℤ] K →ₗ[ℤ] ℤ) {n : ℕ}
    (i : ℕ) (hi : i + 1 < n) (e : Fin n → K) : Fin n → K :=
  fun k =>
    if k.val = i then e ⟨i + 1, hi⟩
    else if k.val = i + 1 then e ⟨i, by omega⟩ - χ (e ⟨i, by omega⟩) (e ⟨i + 1, hi⟩) • e ⟨i + 1, hi⟩
    else e k

/-- Riemann-Roch Euler form on K_0(P^1) = Z x Z. -/
def p1Euler : (ℤ × ℤ) →ₗ[ℤ] (ℤ × ℤ) →ₗ[ℤ] ℤ where
  toFun x :=
    { toFun := fun y => x.1 * y.2 - y.1 * x.2 + x.1 * y.1
      map_add' := fun y1 y2 => by dsimp; ring
      map_smul' := fun c y => by dsimp; ring }
  map_add' x1 x2 := LinearMap.ext fun y => by dsimp; ring
  map_smul' c x := LinearMap.ext fun y => by dsimp; ring

/-- Standard full exceptional collection (O(0), O(1)) in K_0(P^1). -/
def p1Coll : Fin 2 → (ℤ × ℤ) := ![(1, 0), (1, 1)]

theorem main : (∀ (K : Type u) [AddCommGroup K] (χ : K →ₗ[ℤ] K →ₗ[ℤ] ℤ) (n : ℕ) (e : Fin n → K), IsExcColl χ e → (∀ (i : ℕ) (hi : i + 1 < n), IsExcColl χ (leftMut χ i hi e) ∧ IsExcColl χ (rightMut χ i hi e) ∧ rightMut χ i hi (leftMut χ i hi e) = e ∧ leftMut χ i hi (rightMut χ i hi e) = e) ∧ (∀ (i j : ℕ) (hi : i + 1 < n) (hj : j + 1 < n), i + 2 ≤ j → leftMut χ i hi (leftMut χ j hj e) = leftMut χ j hj (leftMut χ i hi e)) ∧ (∀ (i : ℕ) (hi : i + 2 < n), leftMut χ i (by omega) (leftMut χ (i + 1) hi (leftMut χ i (by omega) e)) = leftMut χ (i + 1) hi (leftMut χ i (by omega) (leftMut χ (i + 1) hi e)))) ∧ (IsExcColl p1Euler p1Coll ∧ ∀ k : ℕ, (leftMut p1Euler 0 (by omega))^[k] p1Coll = ![((-1 : ℤ) ^ ((k + 1) / 2), -((-1 : ℤ) ^ ((k + 1) / 2)) * (k : ℤ)), ((-1 : ℤ) ^ (k / 2), ((-1 : ℤ) ^ (k / 2)) * (1 - (k : ℤ)))]) := by sorry

end OMA.S_mo_309922
