import Mathlib

namespace OMA.S_mo_358857

/-!
# Mirror symmetry of T^*S^1 and C^*: Laurent polynomial ring C[x, x^{-1}] and characters

Source: https://mathoverflow.net/q/358857 (question body recalls that the wrapped Fukaya
category of T^*S^1 is mirror to Coh(C^*), with Hom_{Fuk}(F_x, F_x) = C[x, x^{-1}] =
Ext(O_{C^*}, O_{C^*}), and asks about functorial constructions of Fuk(T^*S^1) -> Coh(C^*)).

Formalized here are the exact algebraic mirror-symmetry identities for the wrapped endomorphism
algebra AddMonoidAlgebra C Z (modeling C[x, x^{-1}], with basis T^n for n in Z indexed by
winding numbers in pi_1(S^1) = Z):
(1) exact Laurent multiplication, unit, and invertibility:
    T^m * T^n = T^{m+n}, T^0 = 1, T^m * T^{-m} = 1 (so every winding generator T^m is a unit);
(2) exact C^*-character evaluation homomorphism ev(lam) : AddMonoidAlgebra C Z ->ₐ[C] C for
    every lam in C^x (modeling skyscraper sheaves O_{lam} in Coh(C^*)):
    ev(lam)(T^n) = lam^n, ev(lam)(T^1 - lam) = 0, and distinct points lam1 != lam2 give
    distinct characters ev(lam1) != ev(lam2) (separated by T^1);
(3) exact universal property of C[x, x^{-1}] = AddMonoidAlgebra C Z: for any commutative
    C-algebra B and any unit u in B^x, there is a unique C-algebra homomorphism
    Phi : AddMonoidAlgebra C Z ->ₐ[C] B sending T^1 |-> u (and T^{-1} |-> u^{-1});
(4) exact nontriviality / faithful embedding of C into C[x, x^{-1}] and linear independence of
    the winding generators {T^n | n in Z} (T^m = T^n <-> m = n).

Not formalized: dg-enhancement quasi-equivalence between Fuk(T^*S^1) and Coh(C^*).

Credit: @yhay81
-/

universe u

noncomputable def laurentGen (n : ℤ) : AddMonoidAlgebra ℂ ℤ :=
  AddMonoidAlgebra.single n (1 : ℂ)

noncomputable def charEval (lam : ℂˣ) : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] ℂ :=
  AddMonoidAlgebra.lift ℂ ℂ ℤ
    { toFun := fun n => ((lam ^ Multiplicative.toAdd n : ℂˣ) : ℂ)
      map_one' := by simp
      map_mul' := fun m n => by simp [zpow_add] }

theorem main : (∀ m n : ℤ, laurentGen m * laurentGen n = laurentGen (m + n) ∧ laurentGen 0 = 1 ∧ laurentGen m * laurentGen (-m) = 1 ∧ (laurentGen m = laurentGen n ↔ m = n)) ∧ (∀ lam : ℂˣ, (∀ n : ℤ, charEval lam (laurentGen n) = ((lam ^ n : ℂˣ) : ℂ)) ∧ charEval lam (laurentGen 1 - algebraMap ℂ (AddMonoidAlgebra ℂ ℤ) (lam : ℂ)) = 0) ∧ (∀ lam1 lam2 : ℂˣ, charEval lam1 = charEval lam2 ↔ lam1 = lam2) ∧ (∀ (B : Type u) [CommRing B] [Algebra ℂ B] (u : Bˣ), ∃! Φ : AddMonoidAlgebra ℂ ℤ →ₐ[ℂ] B, Φ (laurentGen 1) = (u : B) ∧ Φ (laurentGen (-1)) = ((u⁻¹ : Bˣ) : B)) := by sorry

end OMA.S_mo_358857
