import OMAReductions.R_mo_429783_R2

-- Reduction mo-429783.R2.H2.R1 of step mo-429783.R2.H2
-- Credit: @Gonhog-Creator

namespace OMA.R_mo_429783_R2_H2_R1

open Finset Filter Topology
open OMA.S_mo_429783 (S)

/-- The second moment of the gaps between consecutive primes is little-o of
n to the five-fourths. This is a published theorem: Theorem 1 of Stadlmann
(arXiv:2212.10867) bounds the same sum of squared gaps by O(n^(1.23+eps)),
and 1.23 < 5/4. Under RH Selberg's much older x log^3 x bound also suffices. -/
def H1 : Prop :=
  Tendsto (fun n : ℕ =>
    ((∑ k ∈ Finset.range (Nat.primeCounting n),
        (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) /
      ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))))
    atTop (𝓝 0)

/-- From the gap second moment to almost-all integers having a prime within
floor-fourth-root distance: an integer x counted in the conclusion lies at
the start of a prime gap of length more than x.sqrt.sqrt, and summing
gap^2 / sqrt(sqrt n) over the gaps starting below n converts the hypothesis
into the little-o bound. Elementary covering argument; the analytic input
is all in the hypothesis. -/
def H2 : Prop :=
  (Tendsto (fun n : ℕ =>
    ((∑ k ∈ Finset.range (Nat.primeCounting n),
        (((k + 1).nth Nat.Prime - k.nth Nat.Prime) ^ 2 : ℕ) : ℝ) /
      ((n : ℝ) * Real.sqrt (Real.sqrt (n : ℝ)))))
    atTop (𝓝 0)) →
  Tendsto (fun n : ℕ =>
    ((((Finset.Icc 1 n).filter fun x =>
      ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty).card : ℕ) : ℝ) / n)
    atTop (𝓝 0)

/-- The equality-filtered count of H2 in the parent reduction is bounded by
the unfiltered count, so any upper bound on the latter squeezes it to zero. -/
theorem main : H1 → H2 → OMA.R_mo_429783_R2.H2 := by
  intro hmom hbridge
  unfold OMA.R_mo_429783_R2.H2
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hbridge hmom) ?_ ?_
  · exact Eventually.of_forall fun _ => by positivity
  · refine Eventually.of_forall fun n => ?_
    have hcard :
        (((Finset.Icc 1 n).filter fun x => S x = Nat.primeCounting x).filter fun x =>
          ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty).card ≤
        ((Finset.Icc 1 n).filter fun x =>
          ¬ ((Finset.Ioc x (x + x.sqrt.sqrt)).filter Nat.Prime).Nonempty).card :=
      Finset.card_le_card (Finset.filter_subset_filter _ (Finset.filter_subset _ _))
    gcongr

end OMA.R_mo_429783_R2_H2_R1
