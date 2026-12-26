import Mathlib

/-!
# The map x -> sigma(x)/x from finite ideles of Q(sqrt D) to the adelic norm one torus

Source: https://mathoverflow.net/questions/352237

For K = Q(sqrt D) the post considers phi(x) = sigma(x)/x from T = Res_{K/Q} G_m to the norm one
torus U_1 and the induced map from finite ideles of K modulo K^* to U_1(A_f)/U_1(Q). It asks
whether phi is surjective and what its kernel H is (the fixed field of H is expected to be the
anticyclotomic extension).

Model. K is the quadratic algebra over Q with omega^2 = D and K tensor Q_p is the quadratic
algebra over the p-adic numbers Q_p of Mathlib with omega^2 = D; star is the conjugation sigma.
A finite idele is a family of units x_p, one for every prime, almost all of which are units of
Z_p[sqrt D] (integral coordinates and norm of absolute value one). An adelic point of U_1 is a
family u_p with u_p sigma(u_p) = 1, almost all with integral coordinates. The ring Z_p[sqrt D]
is the completion of the maximal order for all but finitely many p, so these are the usual
restricted products.

main proves, for every nonzero integer D:
(1) every adelic point u of U_1 is sigma(x)/x for a finite idele x of K, so phi is surjective on
    finite ideles and a fortiori on the quotients;
(2) Hilbert 90 over Q: every u in K of norm one is sigma(x)/x with x in K^*, so U_1(Q) = phi(K^*);
(3) a finite idele x satisfies sigma(x)/x = sigma(c)/c for a global c in K^* if and only if
    x = t c with t a finite idele of Q. Hence the kernel H of phi on ideles modulo K^* is the
    image of the finite ideles of Q.
-/

namespace OMA.S_mo_352237

instance primeFact (p : Nat.Primes) : Fact (p : ℕ).Prime := ⟨p.2⟩

/-- K = Q(sqrt D), the quadratic algebra over Q with omega^2 = D. -/
abbrev Kglob (D : ℤ) : Type := QuadraticAlgebra ℚ (D : ℚ) 0

/-- K tensor Q_p, the quadratic algebra over Q_p with omega^2 = D. -/
abbrev Kloc (D : ℤ) (p : Nat.Primes) : Type := QuadraticAlgebra ℚ_[p] (D : ℚ_[p]) 0

/-- The diagonal embedding of K into K tensor Q_p. -/
noncomputable def emb (D : ℤ) (p : Nat.Primes) (c : Kglob D) : Kloc D p := ⟨(c.re : ℚ_[p]), (c.im : ℚ_[p])⟩

/-- Both coordinates are p-adic integers. -/
def IsInt (D : ℤ) (p : Nat.Primes) (z : Kloc D p) : Prop := ‖z.re‖ ≤ 1 ∧ ‖z.im‖ ≤ 1

/-- Finite ideles of K: all components are units, almost all are units of Z_p[sqrt D]. -/
def IsIdele (D : ℤ) (x : ∀ p : Nat.Primes, Kloc D p) : Prop :=
  (∀ p, IsUnit (x p)) ∧
    ∀ᶠ p in Filter.cofinite, IsInt D p (x p) ∧ ‖QuadraticAlgebra.norm (x p)‖ = 1

/-- Finite adelic points of the norm one torus. -/
def IsNormOneAdele (D : ℤ) (u : ∀ p : Nat.Primes, Kloc D p) : Prop :=
  (∀ p, u p * star (u p) = 1) ∧ ∀ᶠ p in Filter.cofinite, IsInt D p (u p)

theorem main : ∀ D : ℤ, D ≠ 0 →
    (∀ u : ∀ p : Nat.Primes, Kloc D p, IsNormOneAdele D u →
      ∃ x : ∀ p : Nat.Primes, Kloc D p, IsIdele D x ∧ ∀ p, star (x p) = u p * x p) ∧
    (∀ u : Kglob D, u * star u = 1 → ∃ x : Kglob D, IsUnit x ∧ star x = u * x) ∧
    (∀ x : ∀ p : Nat.Primes, Kloc D p, IsIdele D x → ∀ c : Kglob D, IsUnit c →
      ((∀ p, star (x p) * emb D p c = x p * emb D p (star c)) ↔
        ∃ t : ∀ p : Nat.Primes, ℚ_[p], (∀ p, t p ≠ 0) ∧
          (∀ᶠ p in Filter.cofinite, ‖t p‖ = 1) ∧ ∀ p, x p = t p • emb D p c)) := by
  sorry

end OMA.S_mo_352237
