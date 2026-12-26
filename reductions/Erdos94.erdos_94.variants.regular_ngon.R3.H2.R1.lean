import OMAReductions.R_Erdos94_erdos_94_variants_regular_ngon_R3

open Filter EuclideanGeometry

namespace OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3_H2_R1

/-- Regular polygon benchmark. For odd n the energy is n times the pair count.
For even n the diameter class loses n²/4, and the pair count is at least
n/2 away from every integer multiple of n. -/
def H1 : Prop :=
  ∀ n k : ℕ, (n : ℝ) * (n.choose 2 : ℝ) ≤
    (∑ u ∈ distanceSet (Erdos94.regularNGon n),
      (distanceMultiplicity (Erdos94.regularNGon n) u : ℝ) ^ 2) +
    n / 2 * |(n.choose 2 : ℝ) - n * (k : ℝ)|

/-- Open geometric packing estimate only for polygons with an overfull class.
The total distance of ordinary class sizes from the nearer of 0 and n,
weighted by n/2, must cover the excess pair count weighted by M and
the rounding cost for the total number of pairs. -/
def H2 : Prop :=
  ∀ᶠ n : ℕ in atTop, ∀ P : Finset ℝ²,
    P.card = n → ConvexIndep (P : Set ℝ²) → ¬ Cospherical (P : Set ℝ²) →
    (∃ u ∈ distanceSet P, n < distanceMultiplicity P u) →
    ∃ (M : ℝ) (k : ℕ), (∀ u ∈ distanceSet P, (distanceMultiplicity P u : ℝ) ≤ M) ∧
      (n : ℝ) / 2 * |(n.choose 2 : ℝ) - n * (k : ℝ)| ≤
        ∑ u ∈ distanceSet P, (fun n M m : ℝ => if m ≤ n then n / 2 * min m (n - m) else -(M * (m - n))) n M (distanceMultiplicity P u)

lemma charge_le (n M m : ℝ) (hm : 0 ≤ m) (hb : m ≤ M) :
    (fun n M m : ℝ => if m ≤ n then n / 2 * min m (n - m) else -(M * (m - n))) n M m ≤ n * m - m ^ 2 := by
  dsimp only
  split
  · rcases le_total m (n - m) with h | h
    · rw [min_eq_left h]
      nlinarith
    · rw [min_eq_right h]
      nlinarith
  · nlinarith

theorem main : H1 → H2 → OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H2 := by
  intro reg pack
  unfold H2 at pack
  unfold OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3.H2
  refine pack.mono fun n hn P hc hi ho => ?_
  let s := distanceSet P
  let f := fun u : ℝ => (distanceMultiplicity P u : ℝ)
  have total : ∑ u ∈ s, f u = (n.choose 2 : ℝ) := by
    unfold s f
    exact_mod_cast (sum_distanceMultiplicity P).trans (congrArg (fun a : ℕ => a.choose 2) hc)
  have cert : ∃ (M : ℝ) (k : ℕ), (∀ u ∈ s, f u ≤ M) ∧
      (n : ℝ) / 2 * |(n.choose 2 : ℝ) - n * (k : ℝ)| ≤
        ∑ u ∈ s, (fun n M m : ℝ => if m ≤ n then n / 2 * min m (n - m) else -(M * (m - n))) n M (f u) := by
    by_cases heavy : ∃ u ∈ distanceSet P, n < distanceMultiplicity P u
    · exact hn P hc hi ho heavy
    push Not at heavy
    have cap : ∀ u ∈ s, f u ≤ (n : ℝ) := by
      intro u hu
      unfold f
      exact_mod_cast heavy u hu
    let r : ℝ → ℕ := fun u : ℝ => if f u ≤ (n : ℝ) - f u then 0 else 1
    refine ⟨n, ∑ u ∈ s, r u, cap, ?_⟩
    have err : (n.choose 2 : ℝ) - n * ((∑ u ∈ s, r u : ℕ) : ℝ) =
        ∑ u ∈ s, (f u - n * (r u : ℝ)) := by
      rw [Finset.sum_sub_distrib, total, ← Finset.mul_sum, Nat.cast_sum]
    rw [err]
    refine le_trans (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _)
      (by positivity : (0 : ℝ) ≤ n / 2)) ?_
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro u hu
    dsimp only
    rw [if_pos (cap u hu)]
    unfold r
    split
    next h =>
      rw [min_eq_left h, Nat.cast_zero, mul_zero, sub_zero, abs_of_nonneg]
      · unfold f
        positivity
    next h =>
      rw [min_eq_right (le_of_not_ge h), Nat.cast_one, mul_one,
        abs_of_nonpos (sub_nonpos.mpr (cap u hu)), neg_sub]
  obtain ⟨M, k, bound, cost⟩ := cert
  have h := cost.trans (Finset.sum_le_sum (s := s) (fun u hu =>
    charge_le n M (f u) (by unfold f; positivity) (bound u hu)))
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, total] at h
  change (∑ u ∈ s, f u ^ 2) ≤ _
  linarith only [h, reg n k]

end OMA.R_Erdos94_erdos_94_variants_regular_ngon_R3_H2_R1
