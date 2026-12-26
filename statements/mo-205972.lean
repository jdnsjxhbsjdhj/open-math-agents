import Mathlib

/-!
# The local Euler obstruction of plane curves: the image of [X] and the preimage of the function 1

Source: https://mathoverflow.net/questions/205972
Credit: @Kay0k1

Let Eu be the isomorphism from cycles on X to constructible functions on X given by the local Euler obstruction.  The post
asks for the image of the fundamental cycle [X] and for the preimage of the constant function 1 if X is singular.
main answers both questions for all plane curves, which can be reducible and non-reduced.

The curve X has the equation F = f_1^(m_1) ... f_r^(m_r) in the complex plane, where the f_i are irreducible and pairwise not
associated.  Its components are the curves V_i given by f_i, with multiplicities m_i.  The value of Eu(V_i) at a point P is the multiplicity
of the curve V_i at P, that is the order of vanishing of f_i at P.  This is the classical value of the
Euler obstruction of a curve, and here it serves as the definition; Eu of a point is its indicator function.
1. Eu is a bijection from cycles to constructible functions.
2. Eu([X]) is the function which maps P to the multiplicity of X at P, the order of vanishing of F at P.
3. The points where the reduced curve X_red has multiplicity ≠ 1 are finite in number, and the preimage of the function 1 is
   the sum of the [V_i] minus the sum over these points P of (mult_P(X_red) - 1) [P].
4. Eu([X]) = 1 if and only if X is smooth, that is some partial derivative of F is nonzero at each point of X.
5. Eu([X]) is the sum of the functions m_i 1_(V_i), the candidate in the post, if and only if each V_i is smooth.
-/

namespace OMA.S_mo_205972

open MvPolynomial

/-- The order of vanishing of a polynomial f in two variables at the point P: the order of the power series of f at P. -/
noncomputable def mult (f : MvPolynomial (Fin 2) ℂ) (P : Fin 2 → ℂ) : ℕ :=
  (MvPowerSeries.order ((aeval (fun i => X i + C (P i)) f : MvPolynomial (Fin 2) ℂ) : MvPowerSeries (Fin 2) ℂ)).toNat

/-- The points of the curve with components f i. -/
abbrev Curve {r : ℕ} (f : Fin r → MvPolynomial (Fin 2) ℂ) : Type := {P : Fin 2 → ℂ // ∃ i, eval P (f i) = 0}

/-- Cycles on the curve: integral combinations of the components and of finitely many points. -/
abbrev Cycle {r : ℕ} (f : Fin r → MvPolynomial (Fin 2) ℂ) : Type := (Fin r → ℤ) × (Curve f →₀ ℤ)

/-- The local Euler obstruction of a cycle. -/
noncomputable def Eu {r : ℕ} (f : Fin r → MvPolynomial (Fin 2) ℂ) (c : Cycle f) (P : Curve f) : ℤ :=
  ∑ i, c.1 i * (mult (f i) P.1 : ℤ) + c.2 P

open Classical in
/-- Constructible functions on the curve: outside a finite set they are combinations of indicator functions of components. -/
def Constructible {r : ℕ} (f : Fin r → MvPolynomial (Fin 2) ℂ) (g : Curve f → ℤ) : Prop :=
  ∃ n : Fin r → ℤ, {P : Curve f | g P ≠ ∑ i, if eval P.1 (f i) = 0 then n i else 0}.Finite

open Classical in
theorem main :
    ∀ (r : ℕ) (f : Fin r → MvPolynomial (Fin 2) ℂ) (m : Fin r → ℕ),
      (∀ i, Irreducible (f i)) → (∀ i j, i ≠ j → ¬ Associated (f i) (f j)) → (∀ i, 1 ≤ m i) →
      (∀ c, Constructible f (Eu f c)) ∧ (∀ g, Constructible f g → ∃! c, Eu f c = g) ∧
      (∀ P, Eu f (fun i => (m i : ℤ), 0) P = mult (∏ i, f i ^ m i) P.1) ∧
      (∃ z : Curve f →₀ ℤ, (∀ P, z P = (mult (∏ i, f i) P.1 : ℤ) - 1) ∧ Eu f (fun _ => 1, -z) = fun _ => 1) ∧
      ((Eu f (fun i => (m i : ℤ), 0) = fun _ => 1) ↔
        ∀ P : Curve f, ∃ j, eval P.1 (pderiv j (∏ i, f i ^ m i)) ≠ 0) ∧
      ((Eu f (fun i => (m i : ℤ), 0) = fun P => ∑ i, if eval P.1 (f i) = 0 then (m i : ℤ) else 0) ↔
        ∀ i P, eval P (f i) = 0 → ∃ j, eval P (pderiv j (f i)) ≠ 0) := by
  sorry

end OMA.S_mo_205972
