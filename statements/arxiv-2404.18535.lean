import Mathlib

/-!
# Priority order of releases from a multi-purpose reservoir: a zero-sum transfer limited to periods of scarcity

Source: https://arxiv.org/abs/2404.18535
Credit: @Kay0k1

The article asks to what extent the release of minimum environmental flows (MEF) from a multi-purpose reservoir affects the other
sectoral benefits, and how the order in which releases are prioritized influences the sectors. It compares two formulations for the
Nagarjuna Sagar reservoir: PF_MEF (MEF first, then water demand, then hydropower) and PF_nMEF (demand, then hydropower, then MEF).
The article calls the question open-ended and possibly site-specific; it has no single mathematical answer.

This file answers it in the mass balance model with a standard operating rule. In each period t the available water is the storage
plus the inflow q t, the three uses have targets E t (MEF), D t (demand), H t (hydropower), each use in its turn receives its target or
all the water that is left, and the water that is left after the releases is stored up to the capacity K.

main states:
1. in one period with available water a, both orders release in total min a (E + D + H); the order PF_MEF gives more to MEF and
   less to each of the two other uses, the gain of MEF is min a E - min (max (a - D - H) 0) E, and it is positive exactly when
   0 < a, 0 < E, 0 < D + H and a < E + D + H (scarcity);
2. over the periods, the two orders produce the same storage in every period, so part 1 applies in each period with the same
   available water.
-/

namespace OMA.S_arxiv_2404_18535

/-- Releases of one period: for the minimum environmental flow, for the water demand and for hydropower. -/
structure Release where
  mef : ℝ
  dem : ℝ
  hyd : ℝ

/-- The total release of one period. -/
def Release.total (r : Release) : ℝ := r.mef + r.dem + r.hyd

/-- The order PF_MEF with available water `a`: the minimum environmental flow `E` first, then the demand `D`, then hydropower `H`. -/
noncomputable def mefFirst (a E D H : ℝ) : Release where
  mef := min a E
  dem := min (a - min a E) D
  hyd := min (a - min a E - min (a - min a E) D) H

/-- The order PF_nMEF with available water `a`: the demand `D` first, then hydropower `H`, then the minimum environmental flow `E`. -/
noncomputable def mefLast (a E D H : ℝ) : Release where
  dem := min a D
  hyd := min (a - min a D) H
  mef := min (a - min a D - min (a - min a D) H) E

/-- The storage at the start of period `t` under a rule: the initial storage is `s0`, the inflow of period `t` is `q t`, and the
water left after the releases is stored up to the capacity `K` (the excess is spilled). -/
noncomputable def storage (rule : ℝ → ℝ → ℝ → ℝ → Release) (K s0 : ℝ) (q E D H : ℕ → ℝ) : ℕ → ℝ
  | 0 => s0
  | t + 1 => min K (storage rule K s0 q E D H t + q t
      - (rule (storage rule K s0 q E D H t + q t) (E t) (D t) (H t)).total)

theorem main :
    -- 1. one period
    (∀ a E D H : ℝ, 0 ≤ a → 0 ≤ E → 0 ≤ D → 0 ≤ H →
      (mefFirst a E D H).total = min a (E + D + H) ∧
      (mefLast a E D H).total = min a (E + D + H) ∧
      (mefLast a E D H).mef ≤ (mefFirst a E D H).mef ∧
      (mefFirst a E D H).dem ≤ (mefLast a E D H).dem ∧
      (mefFirst a E D H).hyd ≤ (mefLast a E D H).hyd ∧
      (mefFirst a E D H).mef - (mefLast a E D H).mef = min a E - min (max (a - D - H) 0) E ∧
      ((mefLast a E D H).mef < (mefFirst a E D H).mef ↔ 0 < a ∧ 0 < E ∧ 0 < D + H ∧ a < E + D + H)) ∧
    -- 2. the same storage in every period
    (∀ (K s0 : ℝ) (q E D H : ℕ → ℝ), 0 ≤ K → 0 ≤ s0 → (∀ t, 0 ≤ q t) → (∀ t, 0 ≤ E t) → (∀ t, 0 ≤ D t) →
      (∀ t, 0 ≤ H t) → ∀ t : ℕ,
        storage mefFirst K s0 q E D H t = storage mefLast K s0 q E D H t ∧ 0 ≤ storage mefFirst K s0 q E D H t) := by
  sorry

end OMA.S_arxiv_2404_18535
