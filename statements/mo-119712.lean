import Mathlib

/-!
# The gerbe on SL(2, C) from the K_2-symbol {a, c}

Source: https://mathoverflow.net/questions/119712
Credit: @Kay0k1

The post asks for an explicit construction, through algebraic K-theory, of the holomorphic gerbe with
connective structure on a complex simply connected group whose class generates H^3(G, Z), and says that
a construction special to SL(n, C) is also welcome.  For SL(2, C), with matrix entries a, b, c, d, the
construction is as follows.  Cover the group by U_a = {a nonzero} and U_c = {c nonzero}.  On the overlap
take the symbol {a, c} in K_2; it is a Cech 1-cocycle with values in K_2.  The Bloch-Deligne line bundle
of the symbol (a, c), with its connection, is the gluing datum of the gerbe.  The curvings are the
2-forms betaA = (b/a) da dc and betaC = (d/c) da dc.

Points and tangent vectors of the space of 2x2 matrices are functions Fin 4 -> C, listing a, b, c, d;
IsSL g says that the determinant is 1 and Tang g v that v is tangent to SL(2) at g.  The exterior
derivatives extd1, extd2 are given by the usual formulas on constant vector fields.

The theorem verifies all the local data:
1. U_a and U_c cover SL(2, C);
2. the map (f, h) -> dlog f dlog h is bilinear, alternating and kills the Steinberg symbols (f, 1 - f),
   so it is defined on K_2;
3. betaC - betaA = dlog a dlog c on the overlap, the image of the symbol {a, c};
4. d betaA and d betaC are both the restriction of -1/2 times the 3-form
   omega(u, v, w) = tr (x [y, z]), with x, y, z = g^(-1) u, g^(-1) v, g^(-1) w, which is invariant under
   left and right translations: this is the 3-curvature;
5. for a local logarithm l of a, the 1-form l dlog c is a connection form with curvature dlog a dlog c,
   and replacing l by l + 2 pi i n changes it by 2 pi i dlog (c^n): these are the local connection
   forms and transition functions c^n of the Bloch-Deligne line bundle;
6. the integral of dlog a dlog c over the torus |a| = |c| = 1, b = 0 is (2 pi i)^2, one unit;
7. the gluing is not trivial: no C^1 one-form on the overlap has exterior derivative dlog a dlog c.
Scope: G = SL(2, C) only; the abstract gerbe, the sheaf K_2 and the identification of its class with a
generator of H^3 are not formalised, only the explicit cocycle data above.
-/

namespace OMA.S_mo_119712

open Complex

/-- Coordinates (a, b, c, d) on 2x2 matrices, also used for tangent vectors. -/
abbrev V : Type := Fin 4 → ℂ

/-- The matrix with the given coordinates. -/
def mat (g : V) : Matrix (Fin 2) (Fin 2) ℂ := !![g 0, g 1; g 2, g 3]

/-- The point g lies in SL(2). -/
def IsSL (g : V) : Prop := (mat g).det = 1

/-- The vector v is tangent to SL(2) at g. -/
def Tang (g v : V) : Prop := g 3 * v 0 + g 0 * v 3 - g 1 * v 2 - g 2 * v 1 = 0

/-- The left-invariant form g^(-1) dg on SL(2). -/
def theta (g v : V) : Matrix (Fin 2) (Fin 2) ℂ := (mat g).adjugate * mat v

/-- The bi-invariant 3-form. -/
def omega (g u v w : V) : ℂ :=
  (theta g u * (theta g v * theta g w - theta g w * theta g v)).trace

/-- Exterior derivative of a 1-form. -/
noncomputable def extd1 (A : V → V → ℂ) (g u v : V) : ℂ :=
  fderiv ℝ (fun x => A x v) g u - fderiv ℝ (fun x => A x u) g v

/-- Exterior derivative of a 2-form. -/
noncomputable def extd2 (β : V → V → V → ℂ) (g u v w : V) : ℂ :=
  fderiv ℂ (fun x => β x v w) g u - fderiv ℂ (fun x => β x u w) g v
    + fderiv ℂ (fun x => β x u v) g w

/-- The logarithmic derivative of a function. -/
noncomputable def dlog (f : V → ℂ) (g v : V) : ℂ := fderiv ℂ f g v / f g

/-- The 2-form dlog f dlog h attached to the symbol {f, h}. -/
noncomputable def symb (f h : V → ℂ) (g v w : V) : ℂ :=
  dlog f g v * dlog h g w - dlog f g w * dlog h g v

/-- The curving on U_a. -/
noncomputable def betaA (g v w : V) : ℂ := g 1 / g 0 * (v 0 * w 2 - v 2 * w 0)

/-- The curving on U_c. -/
noncomputable def betaC (g v w : V) : ℂ := g 3 / g 2 * (v 0 * w 2 - v 2 * w 0)

/-- The coordinate function a. -/
def cA : V → ℂ := fun g => g 0

/-- The coordinate function c. -/
def cC : V → ℂ := fun g => g 2

/-- The torus |a| = |c| = 1, b = 0 in SL(2). -/
noncomputable def torus (s t : ℝ) : V := ![exp (s * I), 0, exp (t * I), exp (-(s * I))]

theorem main :
    -- 1. the cover
    (∀ g, IsSL g → g 0 ≠ 0 ∨ g 2 ≠ 0) ∧
    -- 2. the symbol map
    (∀ (f h k : V → ℂ) (g : V), DifferentiableAt ℂ f g → DifferentiableAt ℂ h g →
      DifferentiableAt ℂ k g → f g ≠ 0 → h g ≠ 0 → k g ≠ 0 → ∀ v w,
        symb (fun x => f x * h x) k g v w = symb f k g v w + symb h k g v w ∧
        symb f h g v w = - symb h f g v w ∧
        (1 - f g ≠ 0 → symb f (fun x => 1 - f x) g v w = 0)) ∧
    -- 3. the curvings differ by the image of the symbol
    (∀ g, IsSL g → g 0 ≠ 0 → g 2 ≠ 0 → ∀ v w, betaC g v w - betaA g v w = symb cA cC g v w) ∧
    -- 4. the 3-curvature
    (∀ g u v w, IsSL g → Tang g u → Tang g v → Tang g w →
      (g 0 ≠ 0 → extd2 betaA g u v w = -(1 / 2) * omega g u v w) ∧
      (g 2 ≠ 0 → extd2 betaC g u v w = -(1 / 2) * omega g u v w)) ∧
    (∀ (x y : Matrix (Fin 2) (Fin 2) ℂ) (g u v w g' u' v' w' : V), x.det = 1 → y.det = 1 →
      mat g' = x * mat g * y → mat u' = x * mat u * y → mat v' = x * mat v * y →
      mat w' = x * mat w * y → omega g' u' v' w' = omega g u v w) ∧
    -- 5. the line bundle of the symbol
    (∀ (g : V) (l : V → ℂ), g 2 ≠ 0 → DifferentiableAt ℝ l g →
      (∀ᶠ x in nhds g, exp (l x) = cA x) → ∀ v w,
        extd1 (fun x u => l x * dlog cC x u) g v w = symb cA cC g v w ∧
        ∀ n : ℤ, (l g + 2 * Real.pi * I * n) * dlog cC g v - l g * dlog cC g v =
          2 * Real.pi * I * dlog (fun x => cC x ^ n) g v) ∧
    -- 6. the period
    (∀ s t, IsSL (torus s t)) ∧
    ((∫ s in (0 : ℝ)..(2 * Real.pi), ∫ t in (0 : ℝ)..(2 * Real.pi),
      symb cA cC (torus s t) (deriv (fun r => torus r t) s) (deriv (fun r => torus s r) t))
        = (2 * Real.pi * I) ^ 2) ∧
    -- 7. nontriviality
    ¬ ∃ A : V → V →L[ℝ] ℂ, ContDiffOn ℝ 1 A {g | g 0 ≠ 0 ∧ g 2 ≠ 0} ∧
      ∀ g, IsSL g → g 0 ≠ 0 → g 2 ≠ 0 → ∀ v w, Tang g v → Tang g w →
        extd1 (fun x u => A x u) g v w = symb cA cC g v w := by
  sorry

end OMA.S_mo_119712
