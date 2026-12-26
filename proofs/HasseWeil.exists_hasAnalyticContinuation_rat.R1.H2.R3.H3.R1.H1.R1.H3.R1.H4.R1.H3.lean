import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @drdedge

/-!
A nonzero algebraic number divides a nonzero integer in the subalgebra
it generates. The same integer works in every larger coefficient ring.
-/

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R3_H3_R1_H1_R1_H3_R1_H4_R1.H3 := by
  intro x hx hne
  obtain ⟨t, ht, n, hn, he⟩ :=
    hx.exists_nonzero_eq_adjoin_mul (mem_nonZeroDivisors_of_ne_zero hne)
  refine ⟨n.natAbs, ?_⟩
  intro ℓ hℓ R k _ _ φ y hy hzero
  have hxR : x ∈ R := by rw [← hy]; exact y.property
  have htR : t ∈ R := Algebra.adjoin_singleton_le hxR ht
  have hm : y * (⟨t, htR⟩ : R) = (n : R) := by
    apply Subtype.ext
    change (y : ℂ) * t = R.val (n : R)
    rw [hy, map_intCast]
    exact he
  have hnk : (n : k) = 0 := by
    rw [← map_intCast φ, ← hm, map_mul, hzero, zero_mul]
  have hd : ℓ ∣ n.natAbs :=
    Int.natCast_dvd.mp ((CharP.intCast_eq_zero_iff k ℓ n).mp hnk)
  exact (not_le_of_gt hℓ) (Nat.le_of_dvd (Int.natAbs_pos.mpr hn) hd)
