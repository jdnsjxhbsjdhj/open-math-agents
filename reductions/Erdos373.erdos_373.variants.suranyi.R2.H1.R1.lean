import OMAReductions.R_Erdos373_erdos_373_variants_suranyi_R2

namespace OMA.R_Erdos373_erdos_373_variants_suranyi_R2_H1_R1

open scoped Nat

private theorem lower {n k : ℕ} (h : 2 * k ≤ n) :
    2 ^ k * k ! ≤ n.descFactorial k := by
  induction k generalizing n with
  | zero => simp
  | succ k ih =>
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show n ≠ 0 by omega)
    rw [Nat.succ_descFactorial_succ, Nat.factorial_succ, pow_succ,
      show 2 ^ k * 2 * ((k + 1) * k !) = (2 * (k + 1)) * (2 ^ k * k !) by ring]
    exact Nat.mul_le_mul (by omega) (ih (n := m) (by omega))

private theorem growth (m : ℕ) (hm : 10 ≤ m) :
    6 * (m + 1) * (m + 2) ≤ 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    rw [pow_succ]
    nlinarith

private theorem carries {n k b d : ℕ} (hk : k ≤ n) (hd : d ≤ b)
    (he : n.choose k = b.descFactorial d) :
    d / 2 ≤ Nat.log 2 n := by
  have hval : d / 2 ≤ padicValNat 2 (d !) := by
    have e := padicValNat_factorial_mul_add (d / 2) (Nat.mod_lt d (by decide : 0 < 2))
    rw [Nat.div_add_mod, padicValNat_factorial_mul] at e
    omega
  have hu := padicValNat_choose (p := 2) hk (Nat.lt_succ_self (Nat.log 2 n))
  have hu' : padicValNat 2 (n.choose k) ≤ Nat.log 2 n := by
    rw [hu]
    exact (Finset.card_filter_le _ _).trans (by simp)
  rw [he, Nat.descFactorial_eq_factorial_mul_choose,
    padicValNat.mul (Nat.factorial_ne_zero d) (Nat.choose_ne_zero hd)] at hu'
  omega
/-- Finite search by bracketing each factorial between successive products.
The bracket can be found by binary search. -/
def H1 : Prop :=
  ∀ b k : ℕ, 9 ≤ b → b < 1024 → 2 ≤ k → k < b →
    ∃ m : ℕ, (m < b + k ∨ m.descFactorial k < b !) ∧ b ! < (m + 1).descFactorial k

/-- Only logarithmically many columns of Pascal's triangle remain.
The row index must be exponentially large in the complementary gap. -/
def H2 : Prop :=
  ∀ b k n : ℕ, 1024 ≤ b → 2 ≤ k → k ≤ 4 * (Nat.log 2 b + 1) →
    2 ^ ((b - k) / 2) ≤ n →
    n.choose k ≠ b.descFactorial (b - k)

theorem main : H1 → H2 → OMA.R_Erdos373_erdos_373_variants_suranyi_R2.H1 := by
  intro small large n k b hk hkb hbn he
  by_contra! hb
  by_cases hs : b < 1024
  · obtain ⟨m, hm, hu⟩ := small b k hb hs hk hkb
    have hnm : n ≤ m := by
      by_contra! h
      exact hu.not_ge ((Nat.descFactorial_le k h).trans_eq he)
    rcases hm with h | h
    · omega
    · exact h.not_ge (he ▸ Nat.descFactorial_le k hnm)
  let d := b - k
  let L := Nat.log 2 b + 1
  have hsum : b = d + k := by unfold d; omega
  have hd : d ≤ b := by omega
  have hc : n.choose k = b.descFactorial d := by
    apply Nat.mul_left_cancel k.factorial_pos
    rw [← Nat.descFactorial_eq_factorial_mul_choose, he]
    simpa only [show b - d = k by omega] using (Nat.factorial_mul_descFactorial hd).symm
  have hn : 2 ^ (d / 2) ≤ n :=
    (Nat.pow_le_pow_right (by decide : 0 < 2) (carries (by omega) hd hc)).trans
      (Nat.pow_log_le_self 2 (by omega))
  have hL : 10 ≤ Nat.log 2 b := Nat.le_log_of_pow_le (by decide) (by norm_num; omega)
  have hbL : b ≤ 2 ^ L := (Nat.lt_pow_succ_log_self (by decide : 1 < 2) b).le
  have hkd : k ≤ L * d := by
    apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
    rw [pow_mul]
    have hl := lower (n := n) (k := k) (by omega)
    rw [Nat.descFactorial_eq_factorial_mul_choose, mul_comm (2 ^ k), hc] at hl
    exact (Nat.le_of_mul_le_mul_left hl k.factorial_pos).trans
      ((b.descFactorial_le_pow d).trans (Nat.pow_le_pow_left hbL d))
  have hdL : 6 * L ≤ d := by
    have hg : 6 * L * (L + 1) ≤ b :=
      (growth _ hL).trans (Nat.pow_log_le_self 2 (by omega))
    by_contra! h
    nlinarith
  apply large b k n (by omega) hk _ hn hc
  change k ≤ 4 * L
  have hp : 2 ^ (d / 2 * k) ≤ 2 ^ (k + L * b) := by
    calc
      _ = (2 ^ (d / 2)) ^ k := pow_mul _ _ _
      _ ≤ (2 * (n + 1 - k)) ^ k := Nat.pow_le_pow_left (by omega) _
      _ = 2 ^ k * (n + 1 - k) ^ k := mul_pow _ _ _
      _ ≤ 2 ^ k * b ! := Nat.mul_le_mul_left _ ((Nat.pow_sub_le_descFactorial n k).trans_eq he)
      _ ≤ 2 ^ k * (2 ^ L) ^ b :=
        Nat.mul_le_mul_left _ (b.factorial_le_pow.trans (Nat.pow_le_pow_left hbL b))
      _ = _ := by rw [pow_add 2 k (L * b), pow_mul 2 L b]
  have hi := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp hp
  rw [hsum, mul_add] at hi
  have hL' : 11 ≤ L := by unfold L; omega
  by_contra! h
  have ht : d + 4 * L + 4 < 4 * (d / 2) := by omega
  nlinarith [Nat.mul_le_mul_right k ht.le, Nat.mul_lt_mul_of_pos_right h (show 0 < d by omega)]

end OMA.R_Erdos373_erdos_373_variants_suranyi_R2_H1_R1
