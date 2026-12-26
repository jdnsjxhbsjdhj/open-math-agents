import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4

/-!
# Proof of `Erdos396.erdos_396.R2.H2.R2.H2.R2.H2.R4.H2`

By Legendre's base-`p` digit-sum identity (`sub_one_mul_padicValNat_choose_eq_sub_sum_digits'`),
`(p - 1) * padicValNat p (Nat.choose (q + q) q) = 2 * (Nat.digits p q).sum - (Nat.digits p (2 * q)).sum`,
so a strict digit-sum drop forces `0 < padicValNat p q.centralBinom` and hence `p ∣ q.centralBinom`.
-/

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R2_H2_R4.H2 := by
  intro p q hp hlt
  have : Fact p.Prime := ⟨hp⟩
  have := sub_one_mul_padicValNat_choose_eq_sub_sum_digits' (p := p) (k := q) (n := q)
  rw [Nat.centralBinom_eq_two_mul_choose, two_mul]
  have hd : p ^ 1 ∣ (q + q).choose q :=
    (padicValNat_dvd_iff_le (Nat.choose_pos (by omega)).ne').mpr (by grind)
  grind
