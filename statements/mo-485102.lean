import Mathlib

/- Belyi polynomial maps and the Belyi reduction step (mo-485102).
The post asks about explicit Belyi maps and defining Shimura curves over
number fields. We formalize the classical Belyi polynomial family over Q:
for positive natural numbers a and b,
  B_{a,b}(x) = ((a + b)^(a + b) / (a^a * b^b)) * x^a * (1 - x)^b
has:
1. Degree exactly a + b.
2. Boundary values B_{a,b}(0) = 0, B_{a,b}(1) = 0, and
   B_{a,b}(a / (a + b)) = 1 over C.
3. Exact derivative factorization:
   B_{a,b}'(x) = C * x^(a - 1) * (1 - x)^(b - 1) * (a - (a + b) * x).
4. Exact critical points in C: B_{a,b}'(z) = 0 iff z in {0, 1, a / (a + b)}.
5. Exact critical values in C: every critical point maps into {0, 1}.
6. Composition closure (Belyi reduction step): if g in C[X] has all its
   critical values in a finite set S containing {0, 1} and maps S into
   {0, 1, a / (a + b)}, then B_{a,b} composed with g has all its critical
   values in {0, 1}.
Does not formalize Shimura curves, quaternion algebras, or minimal degrees
in terms of the compact open subgroup K. -/
namespace OMA.S_mo_485102

noncomputable def belyiConst (a b : ℕ) : ℚ :=
  ((a + b : ℚ) ^ (a + b)) / ((a : ℚ) ^ a * (b : ℚ) ^ b)

noncomputable def belyiPoly (a b : ℕ) : Polynomial ℚ :=
  Polynomial.C (belyiConst a b) * Polynomial.X ^ a * (1 - Polynomial.X) ^ b

theorem main :
    ∀ (a b : ℕ), 2 ≤ a → 2 ≤ b →
      (belyiPoly a b).natDegree = a + b ∧
      Polynomial.aeval (0 : ℂ) (belyiPoly a b) = 0 ∧
      Polynomial.aeval (1 : ℂ) (belyiPoly a b) = 0 ∧
      Polynomial.aeval ((a : ℂ) / (a + b)) (belyiPoly a b) = 1 ∧
      (∀ z : ℂ,
        Polynomial.aeval z (Polynomial.derivative (belyiPoly a b)) =
          (belyiConst a b : ℂ) * z ^ (a - 1) * (1 - z) ^ (b - 1) *
            ((a : ℂ) - (a + b : ℂ) * z)) ∧
      (∀ z : ℂ,
        Polynomial.aeval z (Polynomial.derivative (belyiPoly a b)) = 0 ↔
          z = 0 ∨ z = 1 ∨ z = (a : ℂ) / (a + b)) ∧
      (∀ z : ℂ,
        Polynomial.aeval z (Polynomial.derivative (belyiPoly a b)) = 0 →
          Polynomial.aeval z (belyiPoly a b) = 0 ∨
          Polynomial.aeval z (belyiPoly a b) = 1) ∧
      (∀ (g : Polynomial ℂ),
        (∀ w : ℂ, Polynomial.eval w (Polynomial.derivative g) = 0 →
          Polynomial.eval w g = 0 ∨ Polynomial.eval w g = 1 ∨
          Polynomial.eval w g = (a : ℂ) / (a + b)) →
        ∀ w : ℂ,
          Polynomial.eval w
            (Polynomial.derivative ((Polynomial.map (algebraMap ℚ ℂ) (belyiPoly a b)).comp g)) = 0 →
          Polynomial.eval w ((Polynomial.map (algebraMap ℚ ℂ) (belyiPoly a b)).comp g) = 0 ∨
          Polynomial.eval w ((Polynomial.map (algebraMap ℚ ℂ) (belyiPoly a b)).comp g) = 1) := by
  sorry

end OMA.S_mo_485102
