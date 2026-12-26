import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Sharp regularity on the Neumann square

Source https://mathoverflow.net/questions/219191 by Math604.
Argument and formalization by @siddsg7.

Assume smooth coefficients up to the boundary. For 1<p<∞ and f in Lᵖ
one gets W²,ᵖ, hence C^{0,2−2/p} for p<2, every C^{0,α} with α<1
for p=2, and C^{1,1−2/p} for p>2, all up to the boundary. These are
the ordinary two-dimensional embeddings. They cannot be improved in
the Hölder scale even in the interior: cut off |x|^β near an interior
point, with β just above 2−2/p, and take its negative Laplacian for
the forcing. At p=2 use x₁ log log(1/|x|) with a cutoff close to zero,
whose Hessian is O(1/(|x| log(1/|x|))) but gradient is unbounded.

For smooth data the sharp guarantee is C^{3,α} for every 0<α<1.
Here is the Fourier formulation and dictionary of standard inputs.
Evenly reflect u and F=f−a·∇u−Cu in the sides, periodically of period
two. The weak Neumann equation gives −Δu=F on this torus, by summing
the reflected tests. Take U the Fourier coefficients of u times π²,
and A those of F, indexed by integer pairs. Then A=lap U.
Writing P and Q for Fourier images of Lᵖ and L² respectively, CZ is
the periodic Calderón–Zygmund multiplier theorem. Factors iπ in
the derivatives are harmless for membership.

For p≤2, F is in Lᵖ already. For p>2, F is in L², and W²,² for u
gives first derivatives in every finite Lᵖ, hence F in Lᵖ. This is
the first alternative in the implication below, including its
bootstrap branch. For smooth f one can then take p arbitrarily
large. The product rule gives F in W¹,ᵖ, preserved by even reflection.
After obtaining W³,ᵖ for u we get F in W²,ᵖ on the square. Only its
MIXED second derivative is needed on the torus. This derivative
reflects oddly in both axes with no edge measure, by applying the
one-variable W¹,ᵖ reflection rule in each coordinate separately.
The theorem gives u_xy in W²,ᵖ. Differentiating the equation twice
in each pure direction separately on the original square recovers
u_xxxx and u_yyyy from F_xx, F_yy and u_xxyy. Thus u is W⁴,ᵖ for all
finite p>1, giving the asserted embeddings.

For sharpness set a=C=0 and f=(x−1/2)(y−1/2), of mean zero. The
Neumann solution exists by the usual mean-zero variational theorem.
Then v=u_xy vanishes on both edges at the origin, and −Δv=1.
If u were C^{3,1}, v and its first derivatives would be O(r²)
and O(r) there, since v and its gradient vanish at the corner.
Integrate v against sin(2θ) on the quarter-circle in the angle
variable. Its coefficient V satisfies exactly the radial equation
below since ∫₀^{π/2} sin(2θ) dθ=1. Testing on annuli gives a
classical ODE away from zero. The second conclusion rules out
precisely these bounds by an explicit logarithmic first integral.
-/

namespace OMA.S_mo_219191

abbrev Seq2 := (ℤ × ℤ) → ℂ
def axis (i : Bool) (k : ℤ × ℤ) : ℤ := if i then k.1 else k.2
noncomputable def D (i : Bool) (U : Seq2) : Seq2 := fun k => (axis i k : ℂ) * U k
noncomputable def lap (U : Seq2) : Seq2 := fun k => ((k.1:ℂ)^2 + (k.2:ℂ)^2) * U k

def CZ (P : Seq2 → Prop) : Prop :=
  ∀ A, P A → ∀ i j : Bool, P (fun k =>
    (axis i k : ℂ) * axis j k / ((k.1:ℂ)^2 + (k.2:ℂ)^2) * A k)

def Hess (P : Seq2 → Prop) (U : Seq2) : Prop := ∀ i j, P (D i (D j U))

def Claim : Prop :=
  (∀ (P Q : Seq2 → Prop) (U A : Seq2), CZ P → CZ Q → A = lap U →
    (P A ∨ (Q A ∧ (Hess Q U → P A))) →
    Hess P U ∧
    ((Hess P U → ∀ i, P (D i A)) →
      (∀ i, Hess P (D i U)) ∧
      (((∀ i, Hess P (D i U)) → P (D true (D false A))) →
        Hess P (D true (D false U))))) ∧
  ¬ ∃ (V W Z : ℝ → ℝ) (M : ℝ), 0 < M ∧
    ∀ r : ℝ, 0 < r → r ≤ 1 →
      HasDerivAt V (W r) r ∧ HasDerivAt W (Z r) r ∧
      r^2 * Z r + r * W r - 4 * V r = -r^2 ∧
      |V r| ≤ M*r^2 ∧ |W r| ≤ M*r

theorem main : Claim := by
  sorry

end OMA.S_mo_219191
