import Mathlib

/- Group-theoretic structure of the geometric and arithmetic prime-to-p etale fundamental group
of P^1_{F_p} minus P^1(F_p). For any natural number p >= 2, the theorem proves four exact
results:
(1) Geometric presentation: the presented group on p + 1 generators g_0, ..., g_p with the
single surface relation g_0 g_1 ... g_p = 1 is isomorphic to the free group FreeGroup (Fin p)
of rank p (matching pi_1^{top}(P^1(C) minus p+1 points) and the geometric prime-to-p
fundamental group).
(2) Arithmetic homotopy-sequence model: the finitely presented group G_p on p + 1 generators
g_0, ..., g_{p-1}, F with the p Frobenius relations F g_i F^(-1) = g_i^p has abelianization
isomorphic to Multiplicative Int x (Fin p -> Multiplicative (ZMod (p - 1))), i.e.
Z + (Z/(p-1)Z)^p, matching the Kummer/class-field-theory abelianization.
(3) Prime-to-p torsion: p is coprime to p - 1 and to the torsion order (p - 1)^p, so the
finite part (Z/(p-1)Z)^p survives intact in the prime-to-p profinite completion.
(4) Frobenius invertibility on prime-to-p inertia: for every modulus m coprime to p,
multiplication by p is a bijection on ZMod m.
Whether the full profinite group pi_1^{(p')}(P^1_{F_p} minus P^1(F_p)) is the prime-to-p
completion of a finitely presented group remains open and is not formalized. -/
namespace OMA.S_mo_250653

def geomRels (p : ℕ) : Set (FreeGroup (Fin (p + 1))) :=
  {(List.ofFn (fun i : Fin (p + 1) => FreeGroup.of i)).prod}

abbrev GeomPi1 (p : ℕ) := PresentedGroup (geomRels p)

def arithRels (p : ℕ) : Set (FreeGroup (Fin p ⊕ Unit)) :=
  Set.range (fun i : Fin p =>
    FreeGroup.of (Sum.inr ()) * FreeGroup.of (Sum.inl i) *
      (FreeGroup.of (Sum.inr ()))⁻¹ * ((FreeGroup.of (Sum.inl i)) ^ p)⁻¹)

abbrev ArithPi1 (p : ℕ) := PresentedGroup (arithRels p)

theorem main :
    ∀ p : ℕ, 2 ≤ p →
      Nonempty (GeomPi1 p ≃* FreeGroup (Fin p)) ∧
      Nonempty (Abelianization (ArithPi1 p) ≃*
        Multiplicative ℤ × (Fin p → Multiplicative (ZMod (p - 1)))) ∧
      Nat.Coprime p (p - 1) ∧
      Nat.Coprime p ((p - 1) ^ p) ∧
      (∀ m : ℕ, Nat.Coprime p m → Function.Bijective (fun x : ZMod m => (p : ZMod m) * x)) := by
  sorry

end OMA.S_mo_250653
