import Mathlib

/-!
# Lattice Yang-Mills theory on the torus and on the infinite lattice

Source: https://mathoverflow.net/questions/306419

The post asks what makes the difference between lattice Yang-Mills theory on the 4-torus and on ℝ^4, where the lattice has
infinitely many links. This file gives an answer for Wilson's lattice gauge theory at a fixed lattice constant, in each
dimension d ≥ 2, for each compact gauge group G and each nontrivial unitary representation ρ.

* A configuration `U : Link d A → G` gives a group element to each link (x, i) from x to x + e_i. Here A = ℤ for the infinite
  lattice and A = ZMod (L + 1) for the periodic lattice with L + 1 sites in each direction.
* `hol U p` is the ordered product around the plaquette p and `cost ρ g` is N - Re tr ρ(g), so that the Wilson action is
  β times the sum of `cost ρ (hol U p)` over all plaquettes.
* `torus L ν ρ β` is the Yang-Mills measure on the periodic lattice: the product of the Haar measures ν with the density
  exp(-action), normalized. `periodic L U` is U seen as a periodic configuration on the infinite lattice.
* `Limit ν ρ β φ μ` says that the expectations of all continuous observables on the periodic lattices of sizes φ n tend to those
  of the measure μ on the configurations on the infinite lattice.

`main` states:
1. On the torus the definition works: the partition function is positive and the measure is a probability measure.
2. On the infinite lattice the same formula has no meaning: for almost all configurations, with respect to the product of
   the Haar measures, the weight exp(-action) of a finite set of plaquettes tends to 0 as this set grows to all plaquettes.
3. The theory on the infinite lattice can be defined as a limit of the tori: there is a sequence of sizes tending to infinity
   for which the measures converge to a probability measure.
4. Each such limit is invariant under all translations of ℤ^d and under all gauge transformations, periodic or not.
-/

open MeasureTheory Filter Topology

noncomputable section

namespace OMA.S_mo_306419

/-- The link `(x, i)` goes from `x` to `x + e_i`. -/
abbrev Link (d : ℕ) (A : Type) := (Fin d → A) × Fin d

/-- The plaquette `(x, i, j)` with `i < j` has the corner `x` and the directions `i` and `j`. -/
abbrev Plaq (d : ℕ) (A : Type) := (Fin d → A) × {p : Fin d × Fin d // p.1 < p.2}

variable {G : Type} [Group G] {d N : ℕ} {A : Type} [CommRing A]

/-- The product around a plaquette. -/
def hol (U : Link d A → G) (p : Plaq d A) : G :=
  U (p.1, p.2.1.1) * U (p.1 + Pi.single p.2.1.1 1, p.2.1.2) *
    (U (p.1 + Pi.single p.2.1.2 1, p.2.1.1))⁻¹ * (U (p.1, p.2.1.2))⁻¹

/-- The contribution of a plaquette to the Wilson action. -/
def cost (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (g : G) : ℝ :=
  N - (Matrix.trace (ρ g : Matrix (Fin N) (Fin N) ℂ)).re

/-- The Yang-Mills measure on the periodic lattice with `L + 1` sites in each direction. -/
def torus [MeasurableSpace G] (L : ℕ) (ν : Measure G) (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (β : ℝ) :
    Measure (Link d (ZMod (L + 1)) → G) :=
  (Measure.pi fun _ => ν).tilted fun U => -β * ∑ p : Plaq d (ZMod (L + 1)), cost ρ (hol U p)

/-- A configuration on the torus as a periodic configuration. -/
def periodic (L : ℕ) (U : Link d (ZMod (L + 1)) → G) : Link d ℤ → G :=
  fun l => U (fun k => (l.1 k : ZMod (L + 1)), l.2)

/-- Convergence of the expectations of all continuous observables. -/
def Limit [TopologicalSpace G] [MeasurableSpace G] (ν : Measure G) (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (β : ℝ)
    (φ : ℕ → ℕ) (μ : Measure (Link d ℤ → G)) : Prop :=
  ∀ f : C(Link d ℤ → G, ℝ),
    Tendsto (fun n => ∫ U, f (periodic (φ n) U) ∂(torus (φ n) ν ρ β)) atTop (𝓝 (∫ U, f U ∂μ))

/-- Translation by `a`. -/
def shiftMap (a : Fin d → A) (U : Link d A → G) : Link d A → G := fun l => U (l.1 + a, l.2)

/-- The gauge transformation given by `g`. -/
def gaugeMap (g : (Fin d → A) → G) (U : Link d A → G) : Link d A → G :=
  fun l => g l.1 * U l * (g (l.1 + Pi.single l.2 1))⁻¹

theorem main : ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [T2Space G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (ν : Measure G) [ν.IsHaarMeasure] [IsProbabilityMeasure ν]
    (d N : ℕ) (ρ : G →* Matrix.unitaryGroup (Fin N) ℂ) (β : ℝ),
    2 ≤ d → Continuous ρ → ρ ≠ 1 → 0 < β →
    -- 1. the torus
    (∀ L : ℕ, 0 < ∫ U : Link d (ZMod (L + 1)) → G,
        Real.exp (-β * ∑ p : Plaq d (ZMod (L + 1)), cost ρ (hol U p)) ∂(Measure.pi fun _ => ν) ∧
      IsProbabilityMeasure (torus (d := d) L ν ρ β)) ∧
    -- 2. the formula on the infinite lattice
    (∀ᵐ U ∂(Measure.infinitePi fun _ : Link d ℤ => ν),
      Tendsto (fun F : Finset (Plaq d ℤ) => Real.exp (-β * ∑ p ∈ F, cost ρ (hol U p))) atTop (𝓝 0)) ∧
    -- 3. existence of the infinite volume limit
    (∃ (μ : Measure (Link d ℤ → G)) (φ : ℕ → ℕ), IsProbabilityMeasure μ ∧ StrictMono φ ∧ Limit ν ρ β φ μ) ∧
    -- 4. symmetries of each limit
    (∀ (μ : Measure (Link d ℤ → G)) (φ : ℕ → ℕ), IsProbabilityMeasure μ → Tendsto φ atTop atTop → Limit ν ρ β φ μ →
      (∀ a : Fin d → ℤ, μ.map (shiftMap a) = μ) ∧ ∀ g : (Fin d → ℤ) → G, μ.map (gaugeMap g) = μ) := by
  sorry

end OMA.S_mo_306419
