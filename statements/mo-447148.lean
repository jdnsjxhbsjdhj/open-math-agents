import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Connected.Basic
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Fixed points and infinite-order circle actions in Diff

Source https://mathoverflow.net/questions/447148
Question by onefishtwofish. Construction and argument by @siddsg7.

For any p,q ≥ 1 take X = Sᵖ, Y = Sᑫ with their height functions
h,k. More generally take closed connected oriented smooth manifolds
X,Y with smooth heights as below. Their critical values must lie in
{−1,1} and h has connected sublevels (spherical caps for Sᵖ).
The pole x₀ is a minimum of h, and y₀ a minimum of k. Use

  M = {(x,y,z) ∈ X × Y × ℂ : |z|² = 1 − h(x) − k(y)}.

This is a regular level. Indeed the partial differential in z is
nonzero off z = 0, and at z = 0 the two height differentials cannot
both vanish. Thus the regular level theorem gives a smooth oriented
manifold without boundary. Rotation of z is a smooth action since
it restricts ambient complex multiplication. The proof below gives
compactness, connectedness, regularity in terms of critical sets,
the action equations, a fixed point and injectivity on H₁.
This gives examples in every dimension ≥ 3.

The detector uses integer homology. Sweep the section at y₀ with
positive real z by the circle. On h(x) < 0 we can recover the circle
parameter by taking the phase of z, everywhere in M over this cap.
Localize at (1,x₀) and use excision to detect the fundamental class
of S¹ × X in the sweep. We spell out the homological inputs below.
-/

namespace OMA.S_mo_447148

open Set

noncomputable section

/-- Ordinary singular homology in one fixed degree. H S denotes
H(Z,Z ∖ S) for S ⊆ Z. Use only functoriality of maps of pairs
and excision of a closed set inside the interior of Z ∖ S.
The map on unsupported inputs is immaterial and can be set to zero. -/
structure Homology where
  H : ∀ {Z : Type} [TopologicalSpace Z], Set Z → Type
  push : ∀ {Z B : Type} [TopologicalSpace Z] [TopologicalSpace B]
    (S : Set Z) (T : Set B), (Z → B) → H S → H T
  ident : ∀ {Z : Type} [TopologicalSpace Z] (S : Set Z), push S S id = id
  compose : ∀ {Z B C : Type} [TopologicalSpace Z] [TopologicalSpace B] [TopologicalSpace C]
    {S : Set Z} {T : Set B} {R : Set C} {f : Z → B} {g : B → C},
    Continuous f → Continuous g → f ⁻¹' T ⊆ S → g ⁻¹' R ⊆ T →
    push T R g ∘ push S T f = push S R (g ∘ f)
  excise : ∀ {Z : Type} [TopologicalSpace Z] (S U : Set Z),
    IsClosed S → IsOpen U → S ⊆ U →
    Function.Bijective (push (Subtype.val ⁻¹' S : Set U) S Subtype.val)

variable {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y]

structure Height (X : Type) [TopologicalSpace X] where
  f : X → ℝ
  cont : Continuous f
  lo : X
  hi : X
  low : f lo = -1
  high : f hi = 1
  bound : ∀ x, f x ≤ 1
  critical : Set X
  values : ∀ x ∈ critical, f x = -1 ∨ f x = 1

def Level (h : Height X) (k : Height Y) : Set ((X × Y) × ℂ) :=
  {p | ‖p.2‖ ^ 2 = 1 - h.f p.1.1 - k.f p.1.2}

def Rotate (u : Circle) (p : (X × Y) × ℂ) : (X × Y) × ℂ := (p.1, u * p.2)

def SectionAt (h : Height X) (k : Height Y) (x : X) : (X × Y) × ℂ :=
  ((x,k.lo), Real.sqrt (1 - h.f x - k.f k.lo))

/-- The proof detects the action in H₁ of *any* parameter space D
that realizes the sweep by evaluation. Take D = Diff(M), a the map
from the circle action, and ev(d,x) = d(b(x)) for the section b.
Evaluation is continuous for the usual smooth topology on Diff(M).

H is H₁ and P is H_{1+dim X}. The only additional homological input
is exterior product with [X], natural in the first variable. On
S¹ × X this sends an integral generator of H₁(S¹) to the oriented
fundamental class of S¹ × X. Its image in the local homology at
each point is a generator by orientation. -/
def Detected {M : Type} [TopologicalSpace M] (s : Circle × X → M) : Prop :=
  ∀ (H P : Homology)
    (cross : ∀ (Z : Type) [TopologicalSpace Z],
      H.H (univ : Set Z) → P.H (univ : Set (Z × X))),
    (∀ (Z B : Type) [TopologicalSpace Z] [TopologicalSpace B] (f : Z → B),
      Continuous f → cross B ∘ H.push univ univ f =
        P.push univ univ (Prod.map f (id : X → X)) ∘ cross Z) →
    (∀ c : Circle × X, Function.Injective (P.push univ {c} id ∘ cross Circle)) →
    ∀ (D : Type) [TopologicalSpace D] (a : Circle → D) (ev : D × X → M),
      Continuous a → Continuous ev → (∀ u x, ev (a u,x) = s (u,x)) →
      Function.Injective (H.push univ univ a)

/-- Concrete unit spheres in ℝ × E. The tangent condition used
for the critical set is the orthogonality of (t,v) to (s,w). -/
def Round (E : Type) [NormedAddCommGroup E] : Set (ℝ × E) :=
  {p | p.1 ^ 2 + ‖p.2‖ ^ 2 = 1}

def Examples : Prop :=
  ∀ (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Nontrivial E] [FiniteDimensional ℝ E],
    CompactSpace (Round E) ∧ ConnectedSpace (Round E) ∧
    ∃ h : Height (Round E), (∀ p, h.f p = p.val.1) ∧
      (h.critical = {p | ∀ (t : ℝ) (v : E),
        p.val.1 * t + inner ℝ p.val.2 v = 0 → t = 0}) ∧
      (∀ t : ℝ, IsPreconnected {x | h.f x ≤ t})


open scoped ContDiff

abbrev Ambient (E F : Type) := ((ℝ × E) × (ℝ × F)) × ℂ

/-- For the concrete spherical examples these are arbitrary linear
combinations of the three defining functions, with level values 1.
Write M in ambient Euclidean space by forgetting the subtypes. -/
def combination {E F : Type} [NormedAddCommGroup E] [NormedAddCommGroup F]
    (a b c : ℝ) (p : Ambient E F) : ℝ :=
  a * (p.1.1.1 ^ 2 + ‖p.1.1.2‖ ^ 2) + b * (p.1.2.1 ^ 2 + ‖p.1.2.2‖ ^ 2) +
    c * (p.1.1.1 + p.1.2.1 + ‖p.2‖ ^ 2)

/-- Explicit regular-level certificate, independence of the three
differentials at every point of M. -/
def FullRank : Prop :=
  ∀ (E F : Type) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F],
    ContDiff ℝ ∞ (fun p : ℂ × Ambient E F => (p.2.1, p.1 * p.2.2)) ∧
    ∀ a b c : ℝ, ContDiff ℝ ∞ (combination (E := E) (F := F) a b c) ∧
    ∀ p : Ambient E F,
      p.1.1.1 ^ 2 + ‖p.1.1.2‖ ^ 2 = 1 → p.1.2.1 ^ 2 + ‖p.1.2.2‖ ^ 2 = 1 →
      p.1.1.1 + p.1.2.1 + ‖p.2‖ ^ 2 = 1 →
      (∀ v : Ambient E F, deriv (fun t : ℝ => combination a b c (p + t • v)) 0 = 0) →
      a = 0 ∧ b = 0 ∧ c = 0

def Claim : Prop := Examples ∧ FullRank ∧
  ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y] [T2Space X] [T2Space Y]
    [CompactSpace X] [CompactSpace Y] [ConnectedSpace X] [ConnectedSpace Y]
    (h : Height X) (k : Height Y), (∀ t : ℝ, IsPreconnected {x | h.f x ≤ t}) →
    let M := Level h k
    IsCompact M ∧ IsConnected M ∧
    (∀ p ∈ M, p.2 ≠ 0 ∨ p.1.1 ∉ h.critical ∨ p.1.2 ∉ k.critical) ∧
    (∃ p ∈ M, ∀ u, Rotate u p = p) ∧
    ∃ (ρ : Circle → M → M) (b : X → M),
      (∀ u p, (ρ u p).val = Rotate u p.val) ∧ (∀ x, (b x).val = SectionAt h k x) ∧
      Continuous (fun z : Circle × M => ρ z.1 z.2) ∧ Continuous b ∧
      (∀ p, ρ 1 p = p) ∧ (∀ u v p, ρ (u*v) p = ρ u (ρ v p)) ∧
      Detected (fun p : Circle × X => ρ p.1 (b p.2))

end

theorem main : Claim := by
  sorry

end OMA.S_mo_447148
