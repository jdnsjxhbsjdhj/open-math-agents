import Mathlib

/-!
# Branch points and Alexandrov-embedded limits of topological spheres in `ℝ³`

Source: https://mathoverflow.net/questions/180240

A sequence of smooth topological spheres `Σ_n = i_n(S²)` in `ℝ³` is Alexandrov embedded if each
`i_n` extends to an immersion `i_n : B³ → ℝ³` of the closed unit 3-ball `B³`. Assuming
`i_n|_{S²} → i` in `C²(S²)`, MathOverflow 180240 asks whether the limit surface `i : S² → ℝ³`
can acquire an isolated branch point locally modeled on `z ↦ z^k` (`k ≥ 2`), and specifically
asks whether a sequence of smooth Alexandrov-embedded spheres can converge in `C²(S²)` to
`ω ∘ (z ↦ z³)` where `ω : S² ↪ ℝ³` is the standard inclusion.

We state the complete sharp classification resolving both questions:
1. For every odd `k ≥ 3`, there exist smooth (`C^∞`) ball immersions `i_n : B³ → ℝ³` whose
   restrictions to `S²` converge in `C²(S²)` to a smooth map `lim : S² → ℝ³` with isolated
   branch points (an immersion on `S²` outside a finite set) and a `z ↦ z^k` branch point at
   the North Pole.
2. For every even `k ≥ 2`, no sequence of `C²` ball immersions `i_n : B³ → ℝ³` can converge in
   `C²(S²)` to a map having a `z ↦ z^k` branch point at the North Pole.
3. For every `k ≥ 2` (in particular `k = 3`), no sequence of `C²` ball immersions `i_n : B³ → ℝ³`
   can converge in `C²(S²)` to the standard branched sphere map `ω ∘ (z ↦ z^k) : S² → S² ↪ ℝ³`.
-/

namespace OMA.S_mo_180240

/-- Euclidean 3-space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Euclidean 2-space `ℝ²`. -/
abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- The closed unit 3-ball `B³ ⊂ ℝ³`. -/
def closedBall3 : Set E3 := Metric.closedBall 0 1

/-- The unit 2-sphere `S² ⊂ ℝ³`. -/
def sphere2 : Set E3 := Metric.sphere 0 1

/-- Inverse stereographic projection from the South Pole `(0, 0, -1)` onto `S² \ {(0, 0, -1)}`,
mapping `0 ↦ (0, 0, 1)`. -/
noncomputable def stereoNorth (w : E2) : E3 :=
  let r2 : ℝ := w 0 ^ 2 + w 1 ^ 2
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![2 * w 0 / (1 + r2), 2 * w 1 / (1 + r2), (1 - r2) / (1 + r2)]

/-- Inverse stereographic projection from the North Pole `(0, 0, 1)` onto `S² \ {(0, 0, 1)}`,
mapping `0 ↦ (0, 0, -1)`. -/
noncomputable def stereoSouth (w : E2) : E3 :=
  let r2 : ℝ := w 0 ^ 2 + w 1 ^ 2
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![2 * w 0 / (1 + r2), 2 * w 1 / (1 + r2), (r2 - 1) / (1 + r2)]

/-- A `C²` immersion of the closed unit 3-ball `B³` into `ℝ³` (defined on an open neighborhood
of `B³` with injective differential at every point of `B³`). -/
def IsBallImmersion (f : E3 → E3) : Prop :=
  ∃ U : Set E3, IsOpen U ∧ closedBall3 ⊆ U ∧ ContDiffOn ℝ 2 f U ∧
    ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p)

/-- A smooth (`C^∞`) immersion of the closed unit 3-ball `B³` into `ℝ³` defined on all of `ℝ³`. -/
def IsSmoothBallImmersion (f : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) f ∧ ∀ p ∈ closedBall3, Function.Injective (fderiv ℝ f p)

/-- Uniform `C²` convergence on a chart `ω : E2 → E3` over the closed disk `closedBall 0 2`,
whose images under `stereoNorth` and `stereoSouth` cover `S²`. -/
def TendstoC2OnChart (ω : E2 → E3) (seq : ℕ → E3 → E3) (lim : E3 → E3) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ w ∈ Metric.closedBall (0 : E2) 2,
    ‖seq n (ω w) - lim (ω w)‖ < ε ∧
    ‖fderiv ℝ (seq n ∘ ω) w - fderiv ℝ (lim ∘ ω) w‖ < ε ∧
    ‖iteratedFDeriv ℝ 2 (seq n ∘ ω) w - iteratedFDeriv ℝ 2 (lim ∘ ω) w‖ < ε

/-- Intrinsic `C²(S²)` convergence of `seq n|_{S²}` to `lim|_{S²}` on the standard stereographic
atlas `{stereoNorth, stereoSouth}` of `S²`. -/
def TendstoC2Sphere (seq : ℕ → E3 → E3) (lim : E3 → E3) : Prop :=
  TendstoC2OnChart stereoNorth seq lim ∧ TendstoC2OnChart stereoSouth seq lim

/-- Standard planar `z ↦ z^k` branch model `(x, y) ↦ (Re (x + iy)^k, Im (x + iy)^k, 0)`. -/
noncomputable def complexPow3 (k : ℕ) (w : E2) : E3 :=
  let z : ℂ := ⟨w 0, w 1⟩
  (EuclideanSpace.equiv (Fin 3) ℝ).symm ![(z ^ k).re, (z ^ k).im, 0]

/-- `lim : S² → ℝ³` has a `z ↦ z^k` branch point at the North Pole `stereoNorth 0`: near `0` in
the stereographic chart `stereoNorth`, `lim ∘ stereoNorth` is `C²` and agrees with
`lim (N) + A (z^k, 0)` up to `o(‖w‖^k)` in value and `o(‖w‖^(k-1))` in first derivative for some
linear isomorphism `A : E3 ≃L[ℝ] E3`. -/
def HasBranchPointAtNorth (lim : E3 → E3) (k : ℕ) : Prop :=
  (∃ r : ℝ, 0 < r ∧ ContDiffOn ℝ 2 (lim ∘ stereoNorth) (Metric.ball 0 r)) ∧
  ∃ A : E3 ≃L[ℝ] E3,
    ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧ ∀ w : E2, ‖w‖ ≤ δ →
      ‖lim (stereoNorth w) - lim (stereoNorth 0) - A (complexPow3 k w)‖ ≤ ε * ‖w‖ ^ k ∧
      ‖fderiv ℝ (fun u => lim (stereoNorth u) - lim (stereoNorth 0) - A (complexPow3 k u)) w‖
        ≤ ε * ‖w‖ ^ (k - 1)

/-- `lim|_{S²}` is an immersion at `p ∈ S²` in the stereographic atlas. -/
def IsSphereImmersionAt (lim : E3 → E3) (p : E3) : Prop :=
  (∀ w : E2, stereoNorth w = p → Function.Injective (fderiv ℝ (lim ∘ stereoNorth) w)) ∧
  (∀ w : E2, stereoSouth w = p → Function.Injective (fderiv ℝ (lim ∘ stereoSouth) w))

/-- `lim` is smooth on `ℝ³` and its restriction to `S²` is an immersion outside a finite set
of isolated branch points. -/
def HasIsolatedBranchPoints (lim : E3 → E3) : Prop :=
  ContDiff ℝ (⊤ : ℕ∞) lim ∧
  ∃ S : Set E3, S.Finite ∧ ∀ p ∈ sphere2 \ S, IsSphereImmersionAt lim p

/-- The branched sphere power map `ω ∘ (z ↦ z^k) : S² → S² ↪ ℝ³` written globally in Cartesian
coordinates `(x, y, t) ∈ S²`: for every `w : E2`, `spherePowerMap k (stereoNorth w)` equals
`stereoNorth (w^k)`, and `spherePowerMap k (0, 0, -1) = (0, 0, -1)`. -/
noncomputable def spherePowerMap (k : ℕ) (p : E3) : E3 :=
  let z : ℂ := ⟨p 0, p 1⟩
  let denom : ℝ := (1 + p 2) ^ k + (1 - p 2) ^ k
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    ![2 * (z ^ k).re / denom, 2 * (z ^ k).im / denom,
      ((1 + p 2) ^ k - (1 - p 2) ^ k) / denom]

/-- Complete sharp resolution of MathOverflow 180240:
1. Odd branch orders `k ≥ 3` are realizable as `C²(S²)` limits of smooth Alexandrov-embedded
   spheres with isolated branch points.
2. Even branch orders `k ≥ 2` are never realizable as `C²(S²)` limits of Alexandrov-embedded
   spheres.
3. The concrete branched sphere map `ω ∘ (z ↦ z^k)` is never realizable as a `C²(S²)` limit of
   Alexandrov-embedded spheres for any `k ≥ 2` (in particular for `k = 3`). -/
theorem main :
    (∀ k : ℕ, 3 ≤ k → Odd k →
      ∃ (i : ℕ → E3 → E3) (lim : E3 → E3),
        (∀ n, IsSmoothBallImmersion (i n)) ∧
        TendstoC2Sphere i lim ∧
        HasBranchPointAtNorth lim k ∧
        HasIsolatedBranchPoints lim) ∧
    (∀ k : ℕ, 2 ≤ k → Even k →
      ∀ (i : ℕ → E3 → E3) (lim : E3 → E3),
        (∀ n, IsBallImmersion (i n)) →
        TendstoC2Sphere i lim →
        ¬ HasBranchPointAtNorth lim k) ∧
    (∀ k : ℕ, 2 ≤ k →
      ∀ (i : ℕ → E3 → E3),
        (∀ n, IsBallImmersion (i n)) →
        ¬ TendstoC2Sphere i (spherePowerMap k)) := by
  sorry

end OMA.S_mo_180240
