import OMAStatements.S_oeis_a248044
import Mathlib

-- Credit: @erubboli
namespace OMA.R_oeis_a248044_R2

open Finset Nat

/- The bulk estimate has no shift in the prime-counting argument. The
endpoint estimate tests just one fixed translate of the primes at a time.
The weight π(D)/D is of logarithmic order 1/log D: under a heuristic
hit rate of order 1/D this leaves a divergent series over integers but
a convergent one over primes. Both estimates below are hypotheses. -/

def H1 : Prop := ∀ c : ℕ, 0 < c → ¬ Summable (fun D : ℕ =>
    if D ∣ primeCounting D ^ 2 + c ^ 2 then (primeCounting D : ℝ) / D else 0)

def H2 : Prop := ∀ c : ℕ, 0 < c → ∀ h : ℕ, Summable (fun p : ℕ =>
    if p.Prime ∧ p + h ∣ primeCounting p ^ 2 + c ^ 2 then
      (primeCounting p : ℝ) / ((p + h : ℕ) : ℝ) else 0)

lemma last_jump {a D : ℕ} (hle : a ≤ D) (hne : primeCounting a ≠ primeCounting D) :
    ∃ p, a < p ∧ p ≤ D ∧ p.Prime ∧ primeCounting p = primeCounting D := by
  induction D, hle using Nat.le_induction with
  | base => exact (hne rfl).elim
  | succ k hk ih =>
    by_cases hp : (k+1).Prime
    · exact ⟨k+1, Nat.lt_succ_of_le hk, le_rfl, hp, rfl⟩
    · have eq : primeCounting (k+1) = primeCounting k := by
        change Nat.count Nat.Prime (k+1+1) = Nat.count Nat.Prime (k+1)
        rw [Nat.count_succ, if_neg hp, add_zero]
      obtain ⟨p, hpa, hpk, hpr, hc⟩ := ih (by rwa [eq] at hne)
      exact ⟨p, hpa, hpk.trans (Nat.le_succ _), hpr, hc.trans eq.symm⟩

/-- Removing the last L offsets from the bulk costs only a summable
series. A single D then survives all backward shifts up to L at once. -/
lemma simultaneous (bulk : H1) (edge : H2) (c : ℕ) (hc : 0 < c) (L B : ℕ) :
    ∃ D : ℕ, B < D ∧ L < D ∧ ∀ t ≤ L, D ∣ primeCounting (D-t) ^ 2 + c ^ 2 := by
  let W := fun D : ℕ => if D ∣ primeCounting D ^ 2 + c ^ 2 then
    (primeCounting D : ℝ) / D else 0
  let E := fun h p : ℕ => if p.Prime ∧ p + h ∣ primeCounting p ^ 2 + c ^ 2 then
    (primeCounting p : ℝ) / ((p + h : ℕ) : ℝ) else 0
  let S := fun h D : ℕ => E h (D-h)
  have shifts (h : ℕ) : Summable (S h) := by
    apply (summable_nat_add_iff h).mp
    simpa only [S, Nat.add_sub_cancel] using (show Summable (E h) from edge c hc h)
  have nonneg (h D : ℕ) : 0 ≤ S h D := by
    unfold S E
    split <;> positivity
  have total : Summable (fun D => ∑ h ∈ range L, S h D) :=
    summable_sum fun h _ => shifts h
  by_contra none
  apply bulk c hc
  change Summable W
  let K := B + L + 1
  apply (summable_nat_add_iff K).mp
  apply Summable.of_nonneg_of_le _ _ ((summable_nat_add_iff K).mpr total)
  · intro n
    unfold W
    split <;> positivity
  · intro n
    let D := n + K
    have large : B < D ∧ L < D := by unfold D K; omega
    change W D ≤ ∑ h ∈ range L, S h D
    unfold W
    split_ifs with hd
    · have ne : primeCounting (D-L) ≠ primeCounting D := by
        intro eq
        apply none
        refine ⟨D, large.1, large.2, fun t ht => ?_⟩
        have h : primeCounting (D-t) = primeCounting D :=
          le_antisymm (monotone_primeCounting (Nat.sub_le _ _))
            (eq ▸ monotone_primeCounting (Nat.sub_le_sub_left ht D))
        rwa [h]
      obtain ⟨p, hpd, hp, prime, eq⟩ := last_jump (Nat.sub_le _ _) ne
      have hh : D-p ∈ range L := mem_range.mpr (by omega)
      have hit : S (D-p) D = (primeCounting D : ℝ) / D := by
        unfold S E
        rw [show D-(D-p) = p by omega, Nat.add_sub_of_le hp, eq, if_pos ⟨prime, hd⟩]
      rw [← hit]
      exact single_le_sum (f := fun h => S h D) (fun h _ => nonneg h D) hh
    · exact sum_nonneg fun h _ => nonneg h D

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a248044.main := by
  intro bulk edge n hn
  by_cases h : n ≤ 1
  · have eq : n = 1 := by omega
    exact ⟨1, one_pos, by simp [eq, primeCounting_one]⟩
  have hc : 0 < primeCounting n := Nat.pos_of_ne_zero (mt primeCounting_eq_zero_iff.mp h)
  obtain ⟨D, -, hD, works⟩ := simultaneous bulk edge _ hc n 0
  exact ⟨D-n, Nat.sub_pos_of_lt hD, by rw [Nat.sub_add_cancel hD.le]; exact works n le_rfl⟩

end OMA.R_oeis_a248044_R2
