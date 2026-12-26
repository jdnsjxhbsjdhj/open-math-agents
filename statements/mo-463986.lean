import Mathlib

/-!
# Fibre functors of F-isocrystals: none over Q_p when the base field contains F_(p^2)

Source: https://mathoverflow.net/questions/463986

The post asks whether the Tannakian category of convergent F-isocrystals on a smooth affine X over a finite field k can be
neutralized by a K-rational point of a lift, as for vector bundles with connection, K the fraction field of W(k).

The category of F-isocrystals is linear over Q_p, not over K (a scalar of K commutes with the semilinear Frobenius only
if it is fixed by the Frobenius of K). The fibre at a K-point is a functor to K-vector spaces. This file shows that a
functor to Q_p-vector spaces cannot exist when k contains the field with p^2 elements, for p = 3 mod 4 (so that the
unramified quadratic extension of Q_p is K_2 = Q_p (i)).

The object: the F-isocrystal E over the field with p^2 elements with basis e1, e2 over K_2 and Frobenius F e1 = e2,
F e2 = p e1 (slope 1/2). It is written on Q_p^4 in the basis e1, i e1, e2, i e2: `Jm p` is multiplication by i and `Fm p`
is the Frobenius. An endomorphism of E is a Q_p-linear map which commutes with both, so the endomorphism algebra of E
is `Subalgebra.centralizer ℚ_[p] {Jm p, Fm p}`. Pulled back to X, E is a convergent F-isocrystal of rank two, and a fibre
functor over Q_p would give a homomorphism of Q_p-algebras from End (E) to the 2 x 2 matrices over Q_p.

`main` states:
1. x^2 + y^2 = 0 has only the zero solution in Q_p (so Q_p (i) is a field);
2. `Jm p` squares to -1, `Fm p` is semilinear and its square is p;
3. End (E) contains α, β with α^2 = -1, β^2 = p, α β = - β α;
4. x^2 + y^2 = p z^2 has only the zero solution in Q_p;
5. there is no homomorphism of Q_p-algebras from End (E) to the 2 x 2 matrices over Q_p;
6. (why the fibre at a point of the lift depends only on its reduction) p^n / n! is a p-adic integer for every n.
-/

namespace OMA.S_mo_463986

/-- Multiplication by i on K_2^2 = Q_p^4, in the basis e1, i e1, e2, i e2. -/
noncomputable def Jm (p : ℕ) [Fact p.Prime] : Matrix (Fin 4) (Fin 4) ℚ_[p] :=
  !![0, -1, 0, 0; 1, 0, 0, 0; 0, 0, 0, -1; 0, 0, 1, 0]

/-- The Frobenius of E: F e1 = e2, F e2 = p e1, semilinear over K_2. -/
noncomputable def Fm (p : ℕ) [Fact p.Prime] : Matrix (Fin 4) (Fin 4) ℚ_[p] :=
  !![0, 0, (p : ℚ_[p]), 0; 0, 0, 0, -(p : ℚ_[p]); 1, 0, 0, 0; 0, -1, 0, 0]

theorem main :
    ∀ (p : ℕ) [Fact p.Prime], p % 4 = 3 →
      (∀ x y : ℚ_[p], x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0) ∧
      (Jm p * Jm p = -1 ∧ Fm p * Jm p = -(Jm p * Fm p) ∧
        Fm p * Fm p = (p : ℚ_[p]) • (1 : Matrix (Fin 4) (Fin 4) ℚ_[p])) ∧
      (∃ α β : Subalgebra.centralizer ℚ_[p] {Jm p, Fm p},
        α * α = -1 ∧ β * β = (p : ℚ_[p]) • 1 ∧ α * β = -(β * α)) ∧
      (∀ x y z : ℚ_[p], x ^ 2 + y ^ 2 = (p : ℚ_[p]) * z ^ 2 → x = 0 ∧ y = 0 ∧ z = 0) ∧
      IsEmpty (Subalgebra.centralizer ℚ_[p] {Jm p, Fm p} →ₐ[ℚ_[p]] Matrix (Fin 2) (Fin 2) ℚ_[p]) ∧
      (∀ n : ℕ, ‖(p : ℚ_[p]) ^ n / (n.factorial : ℚ_[p])‖ ≤ 1) := by
  sorry

end OMA.S_mo_463986
