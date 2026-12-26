import Mathlib
namespace OMA.S_mo_512297

open Set Metric Filter
open scoped OnePoint Topology
noncomputable section
namespace PolygonPair

abbrev Sphere := OnePoint ℂ
abbrev Outside (U : Set Sphere) := (closure U)ᶜ
def reciprocalChart (z : ℂ) : Sphere := if z = 0 then ∞ else ↑(z⁻¹)

def regular (D : Set Sphere) (f : Sphere → ℂ) : Prop :=
  ContinuousOn f (closure D) ∧
  (∀ z : ℂ, (z : Sphere) ∈ D → DifferentiableAt ℂ (fun w : ℂ => f ↑w) z) ∧
  (∞ ∈ D → DifferentiableAt ℂ (fun w => f (reciprocalChart w)) 0)

/-- Finite Schwarz-Christoffel polygon data. Prevertices are the disk parameters
of the vertices, exponents are the angles on this side divided by π minus one.
The SC parameter problem is geometric preprocessing, independent of both functions. -/
structure SC where
  count : ℕ
  prevertex : Fin count → ℂ
  exponent : Fin count → ℝ
  offset : ℂ
  scale : ℂ
  exterior : Bool

def SC.factor (s : SC) (w : ℂ) : ℂ :=
  ∏ j, (1 - w / s.prevertex j) ^ (s.exponent j : ℂ)

/-- Radial quadrature. On the unbounded side remove the double pole before
integrating and add its primitive separately (zero SC residue). -/
def SC.point (s : SC) (w : ℂ) : Sphere :=
  if s.exterior = true ∧ w = 0 then ∞ else
    ↑(s.offset + s.scale * ((if s.exterior then -w⁻¹ else 0) +
      ∫ t : ℝ in (0 : ℝ)..1, w * (if s.exterior then
        (s.factor (t * w) - 1) / (t * w) ^ 2 else s.factor (t * w))))

/-- Invert only on the closed disk. The residual-search conclusion below
gives an evaluation procedure without access to an inverse oracle. -/
def SC.coord (s : SC) : Sphere → ℂ :=
  Function.invFunOn s.point (closedBall 0 1)

/-- Validity of a parametrized polygon side. The coordinate u is specified
uniquely on the closure by the inverse equations. The last condition is
holomorphy of the forward map in local sphere coordinates. -/
def chart (D : Set Sphere) (s : SC) (u : Sphere → ℂ) : Prop :=
  regular D u ∧
  (∀ x ∈ closure D, u x ∈ closedBall (0 : ℂ) 1 ∧ s.point (u x) = x) ∧
  (∀ w ∈ closedBall (0 : ℂ) 1, s.point w ∈ closure D ∧ u (s.point w) = w) ∧
  ContinuousOn s.point (closedBall 0 1) ∧
  ∀ w ∈ ball (0 : ℂ) 1, s.point w ∈ D ∧
    ∃ v : ℂ → ℂ, DifferentiableAt ℂ v w ∧
      ((s.point =ᶠ[𝓝 w] fun z => (v z : Sphere)) ∨
       (v w = 0 ∧ s.point =ᶠ[𝓝 w] fun z => reciprocalChart (v z)))

def grid : ℚ × ℚ → ℂ :=
  Complex.equivRealProdCLM.symm ∘ Prod.map (fun r : ℚ => (r : ℝ)) (fun r : ℚ => (r : ℝ))

/-- Inversion by residual search. Enumerate Gaussian rationals in the open
disk by increasing numerator and denominator bounds. Every positive physical
tolerance admits a hit, and every hit converges in each column as tolerance
decreases to zero. At infinity the disk coordinate is exactly zero. -/
def evaluable (D : Set Sphere) (s : SC) (u : Sphere → ℂ) : Prop :=
  (∞ ∈ closure D → u ∞ = 0) ∧
  ∀ x : ℂ, (x : Sphere) ∈ closure D →
    (∀ δ : ℝ, 0 < δ → ∃ q, grid q ∈ ball (0 : ℂ) 1 ∧
      ∃ y : ℂ, s.point (grid q) = ↑y ∧ dist x y < δ) ∧
    ∀ k : ℕ, ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ q, grid q ∈ ball (0 : ℂ) 1 → ∀ y : ℂ, s.point (grid q) = ↑y →
        dist x y < δ → dist (grid q ^ k) (u ↑x ^ k) < ε

abbrev Pair := (Sphere → ℂ) × (Sphere → ℂ)
def admissible (U : Set Sphere) (p : Pair) :=
  regular U p.1 ∧ regular (Outside U) p.2
def jump (p : Pair) (x : Sphere) := p.1 x - p.2 x
def left (u : Sphere → ℂ) (k : ℕ) : Pair := (fun x => u x ^ k, 0)
def right (v : Sphere → ℂ) (k : ℕ) : Pair := (0, fun x => v x ^ k)
def trial (u v : Sphere → ℂ) (n : ℕ) : Submodule ℂ Pair :=
  Submodule.span ℂ ((left u '' Set.Iio n) ∪ (right v '' Set.Iio n))

end PolygonPair
open PolygonPair

/-- Independent disk polynomials for the two SC descriptions of a polygon.
Only restrictions to each closed side matter. At a parametrized point each
nonzero block of the evaluation matrix is a Vandermonde row. -/
theorem main : ∀ (U : Set Sphere), IsOpen U → ∀ (s t : SC),
    chart U s s.coord → chart (Outside U) t t.coord →
    (∀ w ∈ closedBall (0 : ℂ) 1, ∀ k : ℕ,
      (left s.coord k).1 (s.point w) = w ^ k ∧ (right t.coord k).2 (t.point w) = w ^ k) ∧
    evaluable U s s.coord ∧ evaluable (Outside U) t t.coord ∧
    Monotone (trial s.coord t.coord) ∧
    (∀ n, FiniteDimensional ℂ (trial s.coord t.coord n) ∧ ∀ q ∈ trial s.coord t.coord n, admissible U q) ∧
    ∀ p : Pair, admissible U p → ∀ ε : ℝ, 0 < ε →
      ∃ N : ℕ, ∀ n ≥ N, ∃ q ∈ trial s.coord t.coord n,
        (∀ x ∈ closure U, ‖p.1 x - q.1 x‖ < ε / 2) ∧
        (∀ x ∈ closure (Outside U), ‖p.2 x - q.2 x‖ < ε / 2) ∧
        ∀ x ∈ closure U ∩ closure (Outside U), ‖jump p x - jump q x‖ < ε := by sorry

end
end OMA.S_mo_512297
