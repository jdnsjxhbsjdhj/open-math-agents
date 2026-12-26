import Mathlib

/-!
# Fibrations between B^2 Z/2 and BSO(2), BO(2): both directions

Source: https://mathoverflow.net/questions/301573

(A) Fibrations B^2 Z/2 -> E -> BG over a connected base are classified by H^3(BG; Z/2)
(the action of pi_1 on Z/2 is trivial). With H^*(BO(2); Z/2) = Z/2[w1, w2], deg w1 = 1,
deg w2 = 2, and H^*(BSO(2); Z/2) = Z/2[w2] (quoted), main computes the degree three
part: it is exactly { a w1^3 + b w1 w2 : a, b in Z/2 } with a, b determined (four classes)
for BO(2), and zero for BSO(2) (only the product).

(B) Fibrations BSO(2) = K(Z, 2) -> E -> K(Z/2, 2) = B^2 Z/2: from the long exact sequence
E has pi_1 = 0, pi_2 an extension 0 -> Z -> pi_2 E -> Z/2 -> 0 and no other homotopy, so
E = K(pi_2 E, 2), and the fibration is the delooping of this extension (classified by
H^3(K(Z/2, 2); Z) = Ext(Z/2, Z) = Z/2). main classifies all such extensions of abelian
groups up to equivalence: either pi_2 E = Z with Z -> Z multiplication by 2 and
Z -> Z/2 reduction (this is (B) of the post: BSpin(2) -> BSO(2) -> B^2 Z/2), or the split
one Z -> Z x Z/2 -> Z/2 (the product); and these two are not isomorphic.
-/

namespace OMA.S_mo_301573

/-- Degrees of w1, w2 in H^*(BO(2); Z/2). -/
def wO2 : Fin 2 → ℕ := ![1, 2]

/-- Degree of w2 in H^*(BSO(2); Z/2). -/
def wSO2 : Fin 1 → ℕ := ![2]

/-- The class a w1^3 + b w1 w2. -/
noncomputable def cls (a b : ZMod 2) : MvPolynomial (Fin 2) (ZMod 2) :=
  MvPolynomial.C a * MvPolynomial.X 0 ^ 3 +
    MvPolynomial.C b * (MvPolynomial.X 0 * MvPolynomial.X 1)

theorem main :
    ((∀ p : MvPolynomial (Fin 2) (ZMod 2),
        p.IsWeightedHomogeneous wO2 3 ↔ ∃ a b : ZMod 2, p = cls a b) ∧
      (∀ a b a' b' : ZMod 2, cls a b = cls a' b' → a = a' ∧ b = b') ∧
      (∀ p : MvPolynomial (Fin 1) (ZMod 2), p.IsWeightedHomogeneous wSO2 3 ↔ p = 0)) ∧
    (∀ (E : Type) [AddCommGroup E] (f : ℤ →+ E) (g : E →+ ZMod 2),
      Function.Injective f → Function.Surjective g → (∀ x, g x = 0 ↔ ∃ n, f n = x) →
      ((∃ e : E ≃+ ℤ, (∀ n, e (f n) = 2 * n) ∧ ∀ x, g x = ((e x : ℤ) : ZMod 2)) ∨
        (∃ e : E ≃+ ℤ × ZMod 2, (∀ n, e (f n) = (n, 0)) ∧ ∀ x, g x = (e x).2))) ∧
    IsEmpty (ℤ ≃+ ℤ × ZMod 2) := by
  sorry

end OMA.S_mo_301573
