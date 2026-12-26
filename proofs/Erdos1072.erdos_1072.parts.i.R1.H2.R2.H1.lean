import OMAReductions.R_Erdos1072_erdos_1072_parts_i_R1_H2_R2

open Nat

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_parts_i_R1_H2_R2.H1 := by
  intro p hp m hm
  letI : Fact p.Prime := ⟨hp⟩
  induction m with
  | zero => simp [ZMod.wilsons_lemma p]
  | succ m ih =>
    specialize ih (by omega)
    let k := p - 1 - m.succ
    have hk : p - 1 - m = k + 1 := by unfold k; omega
    have hneg : ((k + 1 : ℕ) : ZMod p) = -((m + 1 : ℕ) : ZMod p) := by
      apply eq_neg_of_add_eq_zero_left
      rw [← Nat.cast_add, show k + 1 + (m + 1) = p by unfold k; omega,
        ZMod.natCast_self]
    rw [hk, factorial_succ k, Nat.cast_mul, hneg] at ih
    rw [factorial_succ m, Nat.cast_mul, pow_succ]
    change _ * (k ! : ZMod p) = _
    linear_combination -ih
