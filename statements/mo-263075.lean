import Mathlib.Algebra.MvPolynomial.Eval
import Mathlib.Algebra.TrivSqZeroExt.Basic
import Mathlib.LinearAlgebra.Finsupp.LinearCombination
import Mathlib.LinearAlgebra.Quotient.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.Pi
import Mathlib.Algebra.Field.Rat

/-!
# Randomness in Commutative Algebra

Source: https://mathoverflow.net/questions/263075 (Vinay Helsinki, CC BY-SA)
Credit: @PianothShaveck

The question asks for a model, without prescribing a distribution. We sample
actual graded modules over K[X₀,X₁] and compute their entire mean graded Betti
table. Choose the two images of 1 in degree one independently and uniformly
in Kⁿ. This samples framed modules, with no quotient by change of basis.
-/

namespace OMA.S_mo_263075

open Module
noncomputable section

variable {K : Type*} [Field K] {n : ℕ}

/-- The module is the additive group of K ⊕ Kⁿ, in degrees 0 and 1, with
polynomials acting by multiplication through this algebra map. -/
def action (u : Fin 2 → Fin n → K) :
    MvPolynomial (Fin 2) K →ₐ[K] TrivSqZeroExt K (Fin n → K) :=
  MvPolynomial.aeval (fun i => TrivSqZeroExt.inr (u i))

def images (u : Fin 2 → Fin n → K) (i : Fin 2) : Fin n → K :=
  (action u (MvPolynomial.X i)).snd

/-- The nonzero strands of the two Koszul differentials after tensoring
with the sampled module. The first map is in internal degree 1. -/
def d₁ (u : Fin 2 → Fin n → K) : (Fin 2 → K) →ₗ[K] (Fin n → K) :=
  Fintype.linearCombination K (images u)

/-- In internal degree 2 the incoming column is (-X₁, X₀). -/
def d₂ (u : Fin 2 → Fin n → K) : K →ₗ[K] (Fin 2 → Fin n → K) :=
  LinearMap.toSpanSingleton K (Fin 2 → Fin n → K) ![-images u 1, images u 0]

/-- βᵢⱼ = dim Torᵢ(K,M)ⱼ, using the Koszul resolution of K over K[X₀,X₁].
In degree j its tensor with M is M_(j-2) → M_(j-1)² → M_j.
In degrees 0 and 3 only one term survives, in 1 and 2 only two adjacent
terms survive. Thus these are the homology spaces in all bidegrees. -/
def betti (u : Fin 2 → Fin n → K) : ℕ → ℕ → ℕ
  | 0, 0 => finrank K K
  | 0, 1 => finrank K ((Fin n → K) ⧸ LinearMap.range (d₁ u))
  | 1, 1 => finrank K (LinearMap.ker (d₁ u))
  | 1, 2 => finrank K ((Fin 2 → Fin n → K) ⧸ LinearMap.range (d₂ u))
  | 2, 2 => finrank K (LinearMap.ker (d₂ u))
  | 2, 3 => finrank K (Fin n → K)
  | _, _ => 0

def mean {Ω : Type*} [Fintype Ω] (f : Ω → ℚ) : ℚ :=
  (∑ u, f u) / (Fintype.card Ω : ℚ)

def table (n r z : ℚ) : ℕ → ℕ → ℚ
  | 0, 0 => 1
  | 0, 1 => n - r
  | 1, 1 => 2 - r
  | 1, 2 => 2 * n - 1 + z
  | 2, 2 => z
  | 2, 3 => n
  | _, _ => 0

/-- The variables raise degree by one and annihilate degree one.
With N = |Kⁿ|, z is the probability of the zero pair and r the expected
dimension of the span of the two images. -/
theorem main : ∀ (K : Type*) [Field K] [Fintype K] (n : ℕ),
    (∀ (u : Fin 2 → Fin n → K) (i : Fin 2) (m : TrivSqZeroExt K (Fin n → K)),
      m * action u (MvPolynomial.X i) = TrivSqZeroExt.inr (m.fst • u i)) ∧
    let q : ℚ := Fintype.card K
    let N := q ^ n
    let z := 1 / N ^ 2
    let r := 1 - z + (N - 1) * (N - q) / N ^ 2
    ∀ i j, mean (fun u : Fin 2 → Fin n → K => (betti u i j : ℚ)) = table n r z i j := by
  sorry

end
end OMA.S_mo_263075
