import OMAStatements.S_mo_495980
import Mathlib

/-!
Translations at infinity and parabolics at zero preserve the radial
primitive of the weight-two theta function. Positive dilation has period
16 modulo 1700. Negative dilation has period 9 after its first entry
modulo 189·703. This leaves 26 finite cusp comparisons.
-/
noncomputable section
open Filter OMA.S_mo_495980
open scoped Topology
namespace OMA.R_mo_495980_R1

/-- The analytic identification of the normalized CM eigensymbol with the
radial cusp primitive, including its nonzero complex period and parabolics. -/
def H1 : Prop := ∀ (tab : Array EisensteinPair) (blocks : List (List (ℤ × ℤ × ℤ × ℤ))),
  normalizedSymbol tab blocks →
  ∃ (P : ℚ → ℂ) (u : ℂ), boundary P ∧ invariant P ∧ u ≠ 0 ∧
    ∀ r : ℚ, P r-P 0=u*valueE (subE (wind tab r) (wind tab 0))
/-- Arithmetic nonvanishing of the 26 periods of the actual theta form. -/
def H2 : Prop := ∃ (tab : Array EisensteinPair) (blocks : List (List (ℤ × ℤ × ℤ × ℤ))),
  normalizedSymbol tab blocks ∧ comparisons tab ∧ ∀ c : EisensteinPair, c ≠ zeroE → valueE c ≠ 0
/-- Finite-to-infinite orbit calculation for all signed exponents. -/
def H3 : Prop := ∀ P : ℚ → ℂ, invariant P → finitePeriods P →
  ∀ k : ℤ, P ((7:ℚ)^k*cusp)≠P 0

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_495980.main := by
  intro h₁ h₂ h₃
  obtain ⟨tab,blocks,ht,hc,hv⟩ := h₂
  obtain ⟨P,u,hP,hi,hu,he⟩ := h₁ tab blocks ht
  have finite : finitePeriods P := by
    constructor
    · intro n hn
      apply sub_ne_zero.mp
      rw [he]
      exact mul_ne_zero hu (hv _ (hc.1 n hn))
    · intro n hn
      apply sub_ne_zero.mp
      rw [he]
      exact mul_ne_zero hu (hv _ (hc.2 n hn))
  refine ⟨7,4,39313,-703,95067,-1700,by decide,by decide,by decide,
    by norm_num [inGammaOne],by decide,?_⟩
  intro k
  have h := h₃ P hi finite k
  have eq : ((-703:ℤ):ℚ)/((-1700:ℤ):ℚ)=cusp := by norm_num [cusp]
  rw [eq]
  exact ⟨(P ((7:ℚ)^k*cusp)-P 0)/(7:ℂ)^k,
    div_ne_zero (sub_ne_zero.mpr h) (zpow_ne_zero _ (by norm_num)),
    ((hP _).sub (hP _)).div_const _⟩
end OMA.R_mo_495980_R1
