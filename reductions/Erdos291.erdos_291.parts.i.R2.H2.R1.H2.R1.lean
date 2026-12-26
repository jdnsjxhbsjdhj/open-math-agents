import OMAReductions.R_Erdos291_erdos_291_parts_i_R2_H2_R1

/-! A lower density criterion for coverage by prime power intervals. -/

namespace OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1_H2_R1

open Finset Erdos291

/-- Convert a harmonic obstruction into membership in the interval union. -/
def H1 : Prop :=
  ∀ K n p : ℕ, p.Prime → K < p → p ≤ n →
    (p : ℤ) ∣ (∑ j ∈ Icc 1 (n / p ^ Nat.log p n), (1 : ℚ)/j).num →
      ∃ d p e : ℕ, 1 ≤ d ∧ d < p ∧ p.Prime ∧ K < p ∧ p ∣ a d ∧
        1 ≤ e ∧ d * p^e ≤ n ∧ n < (d+1) * p^e

/-- The set of fully covered short windows has lower natural density zero. -/
def H2 : Prop :=
  ∃ K : ℕ, ∀ q M : ℕ, ∃ N ≥ M, ∃ B : Finset ℕ, q * B.card < N ∧
    ∀ s ∈ Icc 1 N, s ∉ B → ∃ n ∈ Icc (11*s) (12*s),
      ¬ (∃ d p e : ℕ, 1 ≤ d ∧ d < p ∧ p.Prime ∧ K < p ∧ p ∣ a d ∧
        1 ≤ e ∧ d * p^e ≤ n ∧ n < (d+1) * p^e)

theorem interval_conversion : H1 := by
  intro K n p hp hk hn bad
  let e := Nat.log p n
  let b := p^e
  let d := n/b
  have bp : 0 < b := pow_pos hp.pos _
  have np := hp.pos.trans_le hn
  have lo : 1 ≤ d := Nat.div_pos (Nat.pow_log_le_self _ np.ne') bp
  have hi : d < p := by
    have h := Nat.lt_pow_succ_log_self hp.one_lt n
    rw [pow_succ, mul_comm] at h
    exact (Nat.div_lt_iff_lt_mul bp).mpr h
  have ep : 1 ≤ e := Nat.le_log_of_pow_le hp.one_lt (by simpa using hn)
  refine ⟨d,p,e,lo,hi,hp,hk,?_,ep,Nat.div_mul_le_self n b,
    (Nat.div_lt_iff_lt_mul bp).mp (Nat.lt_succ_self d)⟩
  have nd : ¬ p ∣ L d := fun h =>
    hi.not_ge (hp.dvd_factorial.mp (dvd_trans h (Nat.lcmUpto_dvd_factorial d)))
  have rat : (∑ j ∈ Icc 1 d, (1 : ℚ)/j) = (a d : ℚ) / L d := by
    have pos : 0 < L d := Nat.lcmUpto_pos _
    apply (eq_div_iff (by exact_mod_cast pos.ne' : (L d : ℚ) ≠ 0)).mpr
    rw [sum_mul, a, Nat.cast_sum]
    apply sum_congr rfl
    intro j hj
    rw [Nat.cast_div_charZero (show j ∣ L d from dvd_lcm hj)]
    ring
  exact (OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1.source_numDvd hp nd rat).mpr bad

theorem main : H1 → H2 → OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1.H2 := by
  intro convert density
  obtain ⟨K, sparse⟩ := density
  refine ⟨K, ?_⟩
  intro D M hD
  obtain ⟨N,hN,B,count,outside⟩ := sparse (D*11) M
  refine ⟨N,hN,?_⟩
  intro t ht hband
  have small : 11 * B.card < t := by
    rw [mul_assoc] at count
    exact lt_of_mul_lt_mul_left (count.trans_le hband) (Nat.zero_le D)
  by_contra! fail
  have sub : Icc (t - t/11) t ⊆ B := by
    classical
    intro s hs
    obtain ⟨sl,sh⟩ := mem_Icc.mp hs
    by_contra miss
    obtain ⟨n,hn,free⟩ := outside s (mem_Icc.mpr ⟨by omega,sh.trans ht⟩) miss
    obtain ⟨nl,nh⟩ := mem_Icc.mp hn
    obtain ⟨p,hp,hk,pn,_,bad⟩ := fail n (by omega) (by omega)
    exact free (convert K n p hp hk pn (not_not.mp bad))
  have bound := card_le_card sub
  rw [Nat.card_Icc] at bound
  omega

end OMA.R_Erdos291_erdos_291_parts_i_R2_H2_R1_H2_R1
