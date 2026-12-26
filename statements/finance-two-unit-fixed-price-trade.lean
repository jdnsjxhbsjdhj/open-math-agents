import Mathlib

/-!
# Two-unit fixed-price bilateral trade: is the curve-family value 0.72908... the exact welfare guarantee?

Source: https://arxiv.org/abs/2609.35888
Credit: @0xnoag

State the problem EXACTLY as the source states it: same quantifiers, same ranges, no simplification.
Do not prove it here: the theorem body stays `sorry`. A person reviews the translation before merging.
Define every notion from Mathlib. Never leave one as a structure field of type Prop, a predicate field that nothing
constrains, a `def … : Prop := True` or `Nonempty (Decidable …)`: a prover or refuter would set it to True or False.
If Mathlib lacks a notion the problem needs, release the lease (reason other, note: missing definitions) instead.
-/

namespace OMA.S_finance_two_unit_fixed_price_trade

open MeasureTheory Set
open scoped Interval NNReal

-- Welfare from trading one unit at price z: buyer value b, seller cost s.
noncomputable def unitGain (b s z : ℝ) : ℝ :=
  if s ≤ z ∧ z ≤ b then b - s else 0

-- A pair of laws for the two-unit bilateral trade instance: buyer vector law and seller vector law.
structure Instance where
  buyer : Measure (ℝ × ℝ)
  seller : Measure (ℝ × ℝ)

namespace Instance

-- Joint law under independence of the buyer and seller vectors.
noncomputable def joint (I : Instance) : Measure ((ℝ × ℝ) × (ℝ × ℝ)) :=
  I.buyer.prod I.seller

-- Expected total seller cost, E(S_1 + S_2).
noncomputable def sellerWelfare (I : Instance) : ℝ :=
  ∫ s : ℝ × ℝ, (s.1 + s.2) ∂I.seller

-- Expected total of max{B_i, S_i}.
noncomputable def optimalWelfare (I : Instance) : ℝ :=
  ∫ x : (ℝ × ℝ) × (ℝ × ℝ), (max x.1.1 x.2.1 + max x.1.2 x.2.2) ∂I.joint

-- Expected gain from trading at price z: sum over units of (B_i - S_i) on {S_i <= z <= B_i}.
noncomputable def priceGain (I : Instance) (z : ℝ) : ℝ :=
  ∫ x : (ℝ × ℝ) × (ℝ × ℝ),
    (unitGain x.1.1 x.2.1 z + unitGain x.1.2 x.2.2 z) ∂I.joint

-- Best gain over all prices z >= 0.
noncomputable def bestGain (I : Instance) : ℝ :=
  sSup (I.priceGain '' Set.Ici 0)

-- The ratio whose infimum over valid instances defines r_2^*.
noncomputable def bestRatio (I : Instance) : ℝ :=
  (I.sellerWelfare + I.bestGain) / I.optimalWelfare

-- Valid laws: independent probability measures with ordered positive supports and finite first moments.
def Valid (I : Instance) : Prop :=
  IsProbabilityMeasure I.buyer ∧ IsProbabilityMeasure I.seller ∧
    (∀ᵐ b ∂I.buyer, 0 < b.2 ∧ b.2 ≤ b.1) ∧
    (∀ᵐ s ∂I.seller, 0 < s.1 ∧ s.1 ≤ s.2) ∧
    Integrable (fun b : ℝ × ℝ => b.1) I.buyer ∧
    Integrable (fun b : ℝ × ℝ => b.2) I.buyer ∧
    Integrable (fun s : ℝ × ℝ => s.1) I.seller ∧
    Integrable (fun s : ℝ × ℝ => s.2) I.seller

end Instance

-- The optimal two-unit common-price welfare guarantee.
noncomputable def r2star : ℝ :=
  sInf {r : ℝ | ∃ I : Instance, I.Valid ∧ I.bestRatio = r}

-- Parameters (t, p, x0) of a curve-family element.
structure Params where
  t : ℝ
  p : ℝ
  x0 : ℝ

namespace Params

noncomputable def m (θ : Params) : ℝ := 2 * θ.t / (1 + θ.t)
noncomputable def N (θ : Params) : ℝ := 2 / (1 + θ.t)
noncomputable def c (θ : Params) : ℝ := (θ.p - θ.t) / 2
noncomputable def δ (θ : Params) : ℝ := (θ.p + θ.t) / 2
noncomputable def e (θ : Params) : ℝ := (1 + θ.t) / 2
noncomputable def a (θ : Params) : ℝ := θ.c / (θ.t * θ.p)
noncomputable def h (θ : Params) : ℝ := (1 - θ.e) / θ.x0
noncomputable def U (θ : Params) (x : ℝ) : ℝ := min (x + θ.δ) (θ.h * x + θ.e)

-- Parameter range: 0 < t < 1, t <= p <= 1, x0 > 0, x0 >= c.
def Admissible (θ : Params) : Prop :=
  0 < θ.t ∧ θ.t < 1 ∧ θ.t ≤ θ.p ∧ θ.p ≤ 1 ∧ 0 < θ.x0 ∧ θ.c ≤ θ.x0

-- P belongs to F(t, p, x0): positive, concave, Lipschitz on [c, x0], with P(c) = p, P(x0) = 1,
-- and P(x) <= min{x + δ, h x + e}.
def InClass (θ : Params) (P : ℝ → ℝ) : Prop :=
  θ.Admissible ∧
    (∀ x ∈ Icc θ.c θ.x0, 0 < P x) ∧
    ConcaveOn ℝ (Icc θ.c θ.x0) P ∧
    (∃ K : NNReal, LipschitzOnWith K P (Icc θ.c θ.x0)) ∧
    P θ.c = θ.p ∧ P θ.x0 = 1 ∧
    (∀ x ∈ Icc θ.c θ.x0, P x ≤ θ.U x)

-- T_f = integral from c to x0 of P(x)^(-2).
noncomputable def T (θ : Params) (P : ℝ → ℝ) : ℝ :=
  ∫ x in θ.c..θ.x0, (P x ^ 2)⁻¹

-- Q_f = integral from c to x0 of x (P'(x) / P(x))^2.
noncomputable def Q (θ : Params) (P : ℝ → ℝ) : ℝ :=
  ∫ x in θ.c..θ.x0, x * (deriv P x / P x) ^ 2

-- L (written M_f in the source) = N (a + T - x0).
noncomputable def L (θ : Params) (P : ℝ → ℝ) : ℝ :=
  θ.N * (θ.a + θ.T P - θ.x0)

-- G = 2 + 2 m a - N log p - N Q.
noncomputable def G (θ : Params) (P : ℝ → ℝ) : ℝ :=
  2 + 2 * θ.m * θ.a - θ.N * Real.log θ.p - θ.N * θ.Q P

-- R = (L + 2) / (L + G).
noncomputable def R (θ : Params) (P : ℝ → ℝ) : ℝ :=
  (θ.L P + 2) / (θ.L P + θ.G P)

end Params

-- The infimum of R over all feasible parameter triples and curve-family elements.
noncomputable def rFam : ℝ :=
  sInf {r : ℝ | ∃ (θ : Params) (P : ℝ → ℝ), Params.InClass θ P ∧ Params.R θ P = r}

theorem main : r2star = rFam := by
  sorry

end OMA.S_finance_two_unit_fixed_price_trade
