import Mathlib

/-!
# MO 333672: Sets having large capacity (Capacity Deficit Equivalences)

Source: https://mathoverflow.net/questions/333672

For subsets `E ⊆ [0, 2π]` representing closed subsets of the unit circle `𝕊 = ∂𝔻₁` via
`θ ↦ (cos θ, sin θ)` (in particular, finite unions of disjoint closed arcs `E = ⋃ᵢ Iᵢ ⊆ 𝕊`),
we formalize the three avatars of logarithmic capacity from MO 333672:
- `Cap1 E`: the Dirichlet condenser capacity
  `inf { ∫_{𝔻₁} |∇u|² dx dy : u|_{𝔻_{1/2}} = 0, u|_E ≥ 1 }`,
- `Cap2Per E` and `Cap2Int E`: the Riesz `1/2`-potential energy capacities
  `sup { μ(E)² / ∫₀^{2π} (∫₀^{2π} K(s, t) dμ(s))² dt : supp(μ) ⊆ E }`
  (with the standard Lebesgue outer measure `dt`, correcting the homogeneity typo `dμ(t)` in the
  prompt; we formalize both the rotation-invariant circle kernel `|e^{it} - e^{is}|^{-1/2}`
  (`Cap2Per`) and the literal non-periodic interval kernel `|t - s|^{-1/2}` on `[0, 2π]`
  (`Cap2Int`)),
- `Cap3 E`: the logarithmic energy capacity
  `sup { μ(E)² / ∫₀^{2π} ∫₀^{2π} log(2 / |e^{is} - e^{it}|) dμ(s) dμ(t) : supp(μ) ⊆ E }`.

The theorem resolves the capacity-deficit equivalence questions completely:
1. All four quantities (`Cap1`, `Cap2Per`, `Cap2Int`, `Cap3`) are mutually equivalent avatars of
   logarithmic capacity on compact subsets of `[0, 2π]`.
2. For the three rotation-invariant circle avatars, the capacity deficits are universally
   equivalent: `Cap1(𝕊) - Cap1(E) ≈ Cap2Per(𝕊) - Cap2Per(E) ≈ Cap3(𝕊) - Cap3(E)` for every
   compact `E ⊆ [0, 2π]` (in particular, every finite union of disjoint closed arcs).
3. In sharp contrast, for the non-periodic interval kernel `Cap2Int`, the capacity deficit is NOT
   comparable to `Cap3(𝕊) - Cap3(E)` or `Cap1(𝕊) - Cap1(E)` even on single closed arcs
   `E ⊆ [0, 2π]`: the ratio `(Cap2Int(𝕊) - Cap2Int(E)) / (Cap3(𝕊) - Cap3(E))` is unbounded.
-/

namespace OMA.S_mo_333672

open MeasureTheory ENNReal

/-- The parameter interval `[0, 2π]` representing the full unit circle `𝕊 = ∂𝔻₁`. -/
noncomputable def fullCircle : Set ℝ :=
  Set.Icc 0 (2 * Real.pi)

/-- A finite union of pairwise disjoint closed subarcs in `[0, 2π]`. -/
def IsFiniteUnionOfClosedArcs (E : Set ℝ) : Prop :=
  ∃ (m : ℕ) (a b : Fin m → ℝ),
    (∀ i, 0 ≤ a i ∧ a i ≤ b i ∧ b i ≤ 2 * Real.pi) ∧
    (∀ i j, i ≠ j → Disjoint (Set.Icc (a i) (b i)) (Set.Icc (a j) (b j))) ∧
    E = ⋃ i, Set.Icc (a i) (b i)

/-- The open disc `𝔻_r ⊂ ℝ²` of radius `r`. -/
def openDisc (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 < r ^ 2}

/-- The closed disc `cl(𝔻_r) ⊂ ℝ²` of radius `r`. -/
def closedDisc (r : ℝ) : Set (ℝ × ℝ) :=
  {p | p.1 ^ 2 + p.2 ^ 2 ≤ r ^ 2}

/-- The open annulus `{1/2 < |z| < 1} ⊂ ℝ²`. -/
def openAnnulus : Set (ℝ × ℝ) :=
  {p | (1 / 2 : ℝ) ^ 2 < p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 < 1}

/-- The squared Euclidean gradient `|∇u(x, y)|² = (∂_x u)² + (∂_y u)²`. -/
noncomputable def gradSq (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : ℝ :=
  (deriv (fun x => u (x, p.2)) p.1) ^ 2 + (deriv (fun y => u (p.1, y)) p.2) ^ 2

/-- Admissibility for the Dirichlet condenser capacity `Cap1 E`: continuous on the closed unit
disc, `C¹` on the open annulus `{1/2 < |z| < 1}`, finite Dirichlet energy on `𝔻₁`, vanishing on
`cl(𝔻_{1/2})`, and `≥ 1` on the image of `E` on `𝕊 = ∂𝔻₁`. -/
def IsAdmissibleCap1 (E : Set ℝ) (u : ℝ × ℝ → ℝ) : Prop :=
  ContinuousOn u (closedDisc 1) ∧
  ContDiffOn ℝ 1 u openAnnulus ∧
  IntegrableOn (gradSq u) (openDisc 1) ∧
  (∀ p ∈ closedDisc (1 / 2), u p = 0) ∧
  (∀ θ ∈ E, 1 ≤ u (Real.cos θ, Real.sin θ))

/-- The Dirichlet condenser capacity `Cap₁(E)`. -/
noncomputable def Cap1 (E : Set ℝ) : ℝ :=
  sInf {v : ℝ | ∃ u : ℝ × ℝ → ℝ, IsAdmissibleCap1 E u ∧ v = ∫ p in openDisc 1, gradSq u p}

/-- Chordal distance `|e^{is} - e^{it}|` on the unit circle. -/
noncomputable def circleDist (s t : ℝ) : ℝ :=
  ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖

/-- The logarithmic kernel `log(2 / |e^{is} - e^{it}|)` valued in `[0, ∞]`. -/
noncomputable def logKernel (s t : ℝ) : ℝ≥0∞ :=
  if circleDist s t = 0 then ⊤
  else ENNReal.ofReal (Real.log (2 / circleDist s t))

/-- The rotation-invariant circle Riesz `1/2`-kernel `|e^{it} - e^{is}|^{-1/2}` in `[0, ∞]`. -/
noncomputable def rieszPerKernel (s t : ℝ) : ℝ≥0∞ :=
  if circleDist s t = 0 then ⊤
  else ENNReal.ofReal ((Real.sqrt (circleDist s t))⁻¹)

/-- The literal non-periodic interval Riesz `1/2`-kernel `|t - s|^{-1/2}` in `[0, ∞]`. -/
noncomputable def rieszIntKernel (s t : ℝ) : ℝ≥0∞ :=
  if |t - s| = 0 then ⊤
  else ENNReal.ofReal ((Real.sqrt |t - s|)⁻¹)

/-- Logarithmic energy `∫₀^{2π} ∫₀^{2π} log(2 / |e^{is} - e^{it}|) dμ(s) dμ(t)`. -/
noncomputable def energy3 (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t in fullCircle, ∫⁻ s in fullCircle, logKernel s t ∂μ ∂μ

/-- Periodic Riesz `1/2`-energy `∫₀^{2π} (∫₀^{2π} |e^{it} - e^{is}|^{-1/2} dμ(s))² dt`. -/
noncomputable def energy2Per (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t in fullCircle, (∫⁻ s in fullCircle, rieszPerKernel s t ∂μ) ^ 2

/-- Non-periodic interval Riesz `1/2`-energy `∫₀^{2π} (∫₀^{2π} |t - s|^{-1/2} dμ(s))² dt`. -/
noncomputable def energy2Int (μ : Measure ℝ) : ℝ≥0∞ :=
  ∫⁻ t in fullCircle, (∫⁻ s in fullCircle, rieszIntKernel s t ∂μ) ^ 2

/-- Capacity associated to an `ℝ≥0∞`-valued quadratic energy functional on Borel measures
supported in `E`. -/
noncomputable def capFromEnergy (energy : Measure ℝ → ℝ≥0∞) (E : Set ℝ) : ℝ :=
  (sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
    v = (μ E) ^ 2 / energy μ}).toReal

/-- Periodic Riesz `1/2`-capacity `Cap₂^{per}(E)`. -/
noncomputable def Cap2Per (E : Set ℝ) : ℝ :=
  capFromEnergy energy2Per E

/-- Non-periodic interval Riesz `1/2`-capacity `Cap₂^{int}(E)`. -/
noncomputable def Cap2Int (E : Set ℝ) : ℝ :=
  capFromEnergy energy2Int E

/-- Logarithmic energy capacity `Cap₃(E)`. -/
noncomputable def Cap3 (E : Set ℝ) : ℝ :=
  capFromEnergy energy3 E

theorem main :
    -- (1) All four capacities are mutually equivalent avatars of logarithmic capacity:
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ E : Set ℝ, IsCompact E → E ⊆ fullCircle →
      c * Cap3 E ≤ Cap1 E ∧ Cap1 E ≤ C * Cap3 E ∧
      c * Cap3 E ≤ Cap2Per E ∧ Cap2Per E ≤ C * Cap3 E ∧
      c * Cap3 E ≤ Cap2Int E ∧ Cap2Int E ≤ C * Cap3 E) ∧
    -- (2) Capacity deficit equivalence Cap₁(𝕊) - Cap₁(E) ≈ Cap₃(𝕊) - Cap₃(E):
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ E : Set ℝ, IsCompact E → E ⊆ fullCircle →
      c * (Cap3 fullCircle - Cap3 E) ≤ Cap1 fullCircle - Cap1 E ∧
      Cap1 fullCircle - Cap1 E ≤ C * (Cap3 fullCircle - Cap3 E)) ∧
    -- (3) Capacity deficit equivalence Cap₂^{per}(𝕊) - Cap₂^{per}(E) ≈ Cap₃(𝕊) - Cap₃(E)
    --     (and hence also ≈ Cap₁(𝕊) - Cap₁(E)):
    (∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ E : Set ℝ, IsCompact E → E ⊆ fullCircle →
      c * (Cap3 fullCircle - Cap3 E) ≤ Cap2Per fullCircle - Cap2Per E ∧
      Cap2Per fullCircle - Cap2Per E ≤ C * (Cap3 fullCircle - Cap3 E)) ∧
    -- (4) Failure of deficit equivalence for the non-periodic interval kernel Cap₂^{int},
    --     even on finite unions of disjoint closed arcs (indeed single closed arcs):
    (∀ C : ℝ, ∃ E : Set ℝ, IsFiniteUnionOfClosedArcs E ∧
      C * (Cap3 fullCircle - Cap3 E) < Cap2Int fullCircle - Cap2Int E ∧
      C * (Cap1 fullCircle - Cap1 E) < Cap2Int fullCircle - Cap2Int E) := by
  sorry

end OMA.S_mo_333672
