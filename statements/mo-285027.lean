import Mathlib

/-!
# Cohomology of a blow-up of a real algebraic variety

Source: https://mathoverflow.net/questions/285027

For complex varieties H^k(X) + H^k(E) = H^k(Bl) + H^k(Z) for a blow-up Bl of X in Z with exceptional divisor E. The question asks
what is true for the real points.

Part 1: the formula fails for integral cohomology, already in degree 1 and for a surface. X is the sphere, the real points
of the smooth quadric surface x^2 + y^2 + z^2 = w^2 (a form of P^1 x P^1), and Z is the point N = (0, 0, 1). The
blow-up is the closure in X x P^2(R) of the set of pairs (x, line through N and x), x different from N. H^1(T, Z) is represented by the
homotopy classes of maps from T to the circle. It is shown that H^1(X) + H^1(E) and H^1(Bl) + H^1(Z) do not even have the
same cardinality: the right hand side is trivial and the left hand side is not.

Part 2: a positive statement which treats the complex case and the real case with coefficients mod 2 at the same time. Let K be a field of
coefficients, r the real codimension of the divisor E in Bl (r = 2 for complex varieties, r = 1 for real points). Suppose
that the long exact sequence of the blow-up square holds (it does for every abstract blow-up square), that there is a Gysin map
gys : H^k(E) -> H^(k+r)(Bl) with the self-intersection formula j^* gys (w) = h w, h the class of the normal bundle O(-1), and
that the powers of h generate H(E) over H(Z) (projective bundle formula). Then all connecting maps vanish and the additive formula
holds in every degree. For smooth real varieties with Z smooth these assumptions hold for K = Z/2; for other K the Gysin map does not
exist because the normal bundle of E is not orientable, which is what happens in part 1.

Part 3: rational coefficients and odd codimension. If p^* : H(Z) -> H(E) is an isomorphism, as is the case when E -> Z is a bundle of
real projective spaces of even dimension and K has characteristic other than 2, then f^* : H(X) -> H(Bl) is an isomorphism.
In parts 2 and 3 the topological inputs are hypotheses and are not formalized.
-/

namespace OMA.S_mo_285027

abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The centre of the blow-up. -/
noncomputable def N : E3 := EuclideanSpace.single 2 1

/-- The real points of the quadric surface. -/
def X : Set E3 := Metric.sphere 0 1

/-- The point of the real projective plane given by v, in the standard embedding of the projective plane in the symmetric matrices:
[v] corresponds to the matrix of the orthogonal projection onto the line spanned by v. -/
noncomputable def line (v : E3) : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of fun i j => v i * v j / ‖v‖ ^ 2

/-- The blow-up of X in N: the closure of the graph of x -> [x - N]. -/
def Bl : Set (E3 × Matrix (Fin 3) (Fin 3) ℝ) := closure {y | y.1 ∈ X ∧ y.1 ≠ N ∧ y.2 = line (y.1 - N)}

/-- The exceptional divisor. -/
def Exc : Set (E3 × Matrix (Fin 3) (Fin 3) ℝ) := {y | y ∈ Bl ∧ y.1 = N}

/-- First integral cohomology, as the set of homotopy classes of maps to the circle. -/
def H1 (T : Type) [TopologicalSpace T] : Type :=
  Quot (fun f g : C(T, Circle) => ContinuousMap.Homotopic f g)

/-- Cohomology groups with coefficients in K of the four spaces in a blow-up square, and the long exact sequence
H^k(X) -> H^k(Bl) + H^k(Z) -> H^k(E) -> H^(k+1)(X). -/
structure Square (K : Type) [Field K] (HX HB HZ HE : ℕ → Type) [∀ k, AddCommGroup (HX k)] [∀ k, Module K (HX k)]
    [∀ k, AddCommGroup (HB k)] [∀ k, Module K (HB k)] [∀ k, AddCommGroup (HZ k)] [∀ k, Module K (HZ k)]
    [∀ k, AddCommGroup (HE k)] [∀ k, Module K (HE k)] where
  f : ∀ k, HX k →ₗ[K] HB k
  i : ∀ k, HX k →ₗ[K] HZ k
  j : ∀ k, HB k →ₗ[K] HE k
  p : ∀ k, HZ k →ₗ[K] HE k
  δ : ∀ k, HE k →ₗ[K] HX (k + 1)
  exact_zero : ∀ x, f 0 x = 0 → i 0 x = 0 → x = 0
  exact_X : ∀ k x, (f (k + 1) x = 0 ∧ i (k + 1) x = 0) ↔ ∃ w, δ k w = x
  exact_BZ : ∀ k b z, j k b = p k z ↔ ∃ x, f k x = b ∧ i k x = z
  exact_E : ∀ k w, δ k w = 0 ↔ ∃ b z, j k b - p k z = w

theorem main :
    -- 1. failure for integral cohomology of real points
    ¬ Nonempty (H1 X × H1 Exc ≃ H1 Bl × H1 ({N} : Set E3)) ∧
    ∀ (K : Type) [Field K] (HX HB HZ HE : ℕ → Type) [∀ k, AddCommGroup (HX k)] [∀ k, Module K (HX k)]
      [∀ k, AddCommGroup (HB k)] [∀ k, Module K (HB k)] [∀ k, AddCommGroup (HZ k)] [∀ k, Module K (HZ k)]
      [∀ k, AddCommGroup (HE k)] [∀ k, Module K (HE k)] (Q : Square K HX HB HZ HE),
      -- 2. complex case (r = 2), and real case with coefficients mod 2 (r = 1)
      (∀ (r : ℕ) (gys : ∀ k, HE k →ₗ[K] HB (k + r)) (h : ∀ k, HE k →ₗ[K] HE (k + r)),
        (∀ k w, Q.j (k + r) (gys k w) = h k w) →
        (∀ k < r, ∀ w : HE k, ∃ z, w = Q.p k z) →
        (∀ k (w : HE (k + r)), ∃ z w', w = Q.p (k + r) z + h k w') →
        ∀ k, Q.δ k = 0 ∧ Nonempty ((HX k × HE k) ≃ₗ[K] (HB k × HZ k))) ∧
      -- 3. odd codimension away from characteristic 2
      ((∀ k, Function.Bijective (Q.p k)) → ∀ k, Function.Bijective (Q.f k)) := by
  sorry

end OMA.S_mo_285027
