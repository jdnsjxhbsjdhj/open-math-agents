import Mathlib

/-!
# Singular Flat SO(2)-Connections with Zero Holonomy on Punctured Surfaces

Source: https://mathoverflow.net/questions/20835

We formalize the four constructions of flat and singular-flat `SO(2)`-connections on surfaces
together with the free-group character variety characterization of flat `G`-connections on
punctured surfaces:
1. Exact `SO(2)`-connections (including the flat Euclidean connection on a disk) have zero
   holonomy angle and trivial `SO(2)` parallel-transport holonomy around every `C¹` closed loop.
2. Stereographic projection gives an explicit bijection between the punctured sphere
   `S² \ {N}` and `ℝ²`, transferring Euclidean parallel transport to a singular connection on
   `S²` with zero holonomy on all loops avoiding `N`.
3. Multi-singularity vortex `SO(2)`-connections `ω = ∑ cⱼ dθ_{pⱼ}` on punctured planes
   `ℝ² \ {p₁, …, pₘ}` have identically zero curvature away from the singularities; around a
   circle centered at a singularity `(p, c)`, the holonomy angle is `2πc`, so the `SO(2)`
   holonomy matrix is trivial (`= 1`) if and only if `c ∈ ℤ` (in particular for the sphere
   singularity weight `c = -2 = -χ(S²)`).
4. For any group `G` and punctured surface fundamental group `π₁(S_{g,s}) ≅ Fᵣ` (`r = 2g + s - 1`),
   the holonomy representation space `Hom(Fᵣ, G)` is canonically bijective to `Gʳ`, and a
   representation has trivial holonomy everywhere iff it is trivial on each generator loop.
-/

namespace OMA.S_mo_20835

noncomputable section

/-- The `2 × 2` rotation matrix `R(θ) ∈ SO(2)`. -/
def rotMat (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![Real.cos θ, -Real.sin θ; Real.sin θ, Real.cos θ]

/-- The integrated `so(2)`-connection angle along a curve `γ : ℝ → ℝ × ℝ` on `[a, b]`. -/
def holAngle (A : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) : ℝ :=
  ∫ t in a..b, ((A (γ t)).1 * deriv (fun s => (γ s).1) t +
                (A (γ t)).2 * deriv (fun s => (γ s).2) t)

/-- The `SO(2)` parallel-transport holonomy matrix of connection `A` along `γ` on `[a, b]`. -/
def holonomy (A : ℝ × ℝ → ℝ × ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotMat (holAngle A γ a b)

/-- The unit sphere `S² ⊂ ℝ³`. -/
def unitSphere : Set (ℝ × ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2.1 ^ 2 + p.2.2 ^ 2 = 1}

/-- The north pole `N = (0, 0, 1) ∈ S²`. -/
def northPole : ℝ × ℝ × ℝ := (0, 0, 1)

/-- Stereographic projection `S² \ {N} → ℝ²`. -/
def stereo (p : ℝ × ℝ × ℝ) : ℝ × ℝ :=
  (p.1 / (1 - p.2.2), p.2.1 / (1 - p.2.2))

/-- Inverse stereographic projection `ℝ² → S² \ {N}`. -/
def stereoInv (q : ℝ × ℝ) : ℝ × ℝ × ℝ :=
  (2 * q.1 / (q.1 ^ 2 + q.2 ^ 2 + 1),
   2 * q.2 / (q.1 ^ 2 + q.2 ^ 2 + 1),
   (q.1 ^ 2 + q.2 ^ 2 - 1) / (q.1 ^ 2 + q.2 ^ 2 + 1))

/-- The singular flat `so(2)`-connection `c · dθ_p` with singularity at `p` and weight `c`. -/
def vortexConn (p : ℝ × ℝ) (c : ℝ) (q : ℝ × ℝ) : ℝ × ℝ :=
  (-c * (q.2 - p.2) / ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2),
    c * (q.1 - p.1) / ((q.1 - p.1) ^ 2 + (q.2 - p.2) ^ 2))

/-- A multi-singularity flat `so(2)`-connection `∑ (pⱼ, cⱼ) ↦ cⱼ dθ_{pⱼ}` on a punctured plane. -/
def multiVortexConn : List ((ℝ × ℝ) × ℝ) → ℝ × ℝ → ℝ × ℝ
  | [], _ => (0, 0)
  | (p, c) :: rest, q =>
    let a := vortexConn p c q
    let b := multiVortexConn rest q
    (a.1 + b.1, a.2 + b.2)

/-- The curvature scalar `∂_x A₂ - ∂_y A₁` of an `so(2)`-connection `A` at `q ∈ ℝ²`. -/
def curvature (A : ℝ × ℝ → ℝ × ℝ) (q : ℝ × ℝ) : ℝ :=
  deriv (fun x => (A (x, q.2)).2) q.1 - deriv (fun y => (A (q.1, y)).1) q.2

/-- Circle of radius `r` centered at `p`. -/
def circleLoop (p : ℝ × ℝ) (r : ℝ) (t : ℝ) : ℝ × ℝ :=
  (p.1 + r * Real.cos t, p.2 + r * Real.sin t)

/-- Main theorem covering exact zero-holonomy connections, stereographic flat connections on
`S² \ {N}`, multi-singularity flat vortex connections on punctured planes, and free-group
holonomy character varieties of punctured surfaces. -/
theorem main :
    -- (1) Exact connections (including Euclidean translation) have zero holonomy on closed loops
    (∀ (A : ℝ × ℝ → ℝ × ℝ) (f : ℝ × ℝ → ℝ) (γ : ℝ → ℝ × ℝ) (a b : ℝ),
      γ a = γ b →
      (∀ t ∈ Set.uIcc a b,
        HasDerivAt (fun s => f (γ s))
          ((A (γ t)).1 * deriv (fun s => (γ s).1) t +
           (A (γ t)).2 * deriv (fun s => (γ s).2) t) t) →
      IntervalIntegrable
        (fun t => (A (γ t)).1 * deriv (fun s => (γ s).1) t +
                  (A (γ t)).2 * deriv (fun s => (γ s).2) t)
        MeasureTheory.volume a b →
      holAngle A γ a b = 0 ∧ holonomy A γ a b = 1) ∧
    -- (2) Stereographic projection identifies `S² \ {N}` with `ℝ²`, giving a zero-holonomy
    --     connection on every loop avoiding `N`
    ((∀ q : ℝ × ℝ, stereoInv q ∈ unitSphere ∧ stereoInv q ≠ northPole ∧ stereo (stereoInv q) = q) ∧
     (∀ p ∈ unitSphere, p ≠ northPole → stereoInv (stereo p) = p) ∧
     (∀ (γ : ℝ → ℝ × ℝ × ℝ) (a b : ℝ),
       holAngle (fun _ => (0, 0)) (stereo ∘ γ) a b = 0 ∧
       holonomy (fun _ => (0, 0)) (stereo ∘ γ) a b = 1)) ∧
    -- (3) Multi-singularity vortex connections are flat away from the singularities, and a
    --     single vortex `(p, c)` has holonomy `R(2πc)` (trivial iff `c ∈ ℤ`)
    ((∀ (pts : List ((ℝ × ℝ) × ℝ)) (q : ℝ × ℝ),
        (∀ pc ∈ pts, q ≠ pc.1) → curvature (multiVortexConn pts) q = 0) ∧
     (∀ (p : ℝ × ℝ) (c r : ℝ), 0 < r →
        holAngle (vortexConn p c) (circleLoop p r) 0 (2 * Real.pi) = 2 * Real.pi * c ∧
        (holonomy (vortexConn p c) (circleLoop p r) 0 (2 * Real.pi) = 1 ↔
          ∃ k : ℤ, c = (k : ℝ)))) ∧
    -- (4) Character variety of flat `G`-connections on a punctured surface (`π₁ ≅ Fᵣ`)
    (∀ (G : Type) [Group G] (r : ℕ),
      Function.Bijective (fun (ρ : FreeGroup (Fin r) →* G) (i : Fin r) => ρ (FreeGroup.of i)) ∧
      ∀ (ρ : FreeGroup (Fin r) →* G),
        (∀ w : FreeGroup (Fin r), ρ w = 1) ↔ (∀ i : Fin r, ρ (FreeGroup.of i) = 1)) := by
  sorry

end

end OMA.S_mo_20835
