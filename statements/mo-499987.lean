import Mathlib

namespace OMA.S_mo_499987

/-- Riemann-Roch data of the class T + a e1(delta) + b e1(delta)^2 + c e2(delta) on a smooth projective
surface with intersection form B, canonical class K, chi(O) = z and boundary components D i.
Here delta i is the class of the structure sheaf of D i, chi(T) = 2 K^2 - 10 z,
chi(delta i) = -(D i^2 + K D i) / 2 and chi(delta i delta j) = D i . D j. -/
def chiRen {L : Type} [AddCommGroup L] (B : L →+ L →+ ℤ) (K : L) (z : ℤ) (a b c : ℤ)
    {n : ℕ} (D : Fin n → L) : ℚ :=
  (2 * B K K - 10 * z : ℚ)
  + a * ∑ i, (-((B (D i) (D i) : ℚ) + B K (D i)) / 2)
  + b * (B (∑ i, D i) (∑ i, D i) : ℚ)
  + c * ∑ i, ∑ j, (if i < j then (B (D i) (D j) : ℚ) else 0)

/-- Intersection form after blowing up a point; the pair (x, m) means pullback of x plus m times E, with E^2 = -1. -/
def blowB {L : Type} [AddCommGroup L] (B : L →+ L →+ ℤ) : (L × ℤ) →+ (L × ℤ) →+ ℤ :=
  AddMonoidHom.mk' (fun x => AddMonoidHom.mk' (fun y => B x.1 y.1 - x.2 * y.2)
      (fun u v => by simp [mul_add]; ring))
    (fun u v => by
      refine AddMonoidHom.ext fun y => ?_
      simp [add_mul]; ring)

/-- Boundary after blowing up a point lying on exactly the components in S: strict transforms followed by E. -/
def blowD {L : Type} [AddCommGroup L] {n : ℕ} (D : Fin n → L) (S : Finset (Fin n)) : Fin (n + 1) → L × ℤ :=
  Fin.snoc (fun i => (D i, if i ∈ S then -1 else 0)) (0, 1)

theorem main :
    (∀ (L : Type) [AddCommGroup L] (B : L →+ L →+ ℤ), (∀ x y, B x y = B y x) →
      ∀ (K : L) (z : ℤ) (n : ℕ) (D : Fin n → L) (S : Finset (Fin n)), S.card = 1 ∨ S.card = 2 →
        chiRen (blowB B) (K, 1) z 2 0 0 (blowD D S) = chiRen B K z 2 0 0 D ∧
        (-(K, (1 : ℤ)) + (2 : ℤ) • ∑ i, blowD D S i).1 = -K + (2 : ℤ) • ∑ i, D i) ∧
    (∀ a b c : ℤ,
      (∀ (L : Type) [AddCommGroup L] (B : L →+ L →+ ℤ), (∀ x y, B x y = B y x) →
        ∀ (K : L) (z : ℤ) (n : ℕ) (D : Fin n → L) (S : Finset (Fin n)), S.card = 1 ∨ S.card = 2 →
          chiRen (blowB B) (K, 1) z a b c (blowD D S) = chiRen B K z a b c D) →
      b = 0 ∧ a + c = 2) := by
  sorry

end OMA.S_mo_499987
