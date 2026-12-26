import OMAReductions.R_oeis_a065714_R1_H3_R1

namespace OMA.Aux065714

def digs : ℕ → ℕ → List ℕ
  | 0, _ => []
  | f+1, n => if n = 0 then [] else n % 10 :: digs f (n / 10)

theorem digs_eq : ∀ f n : ℕ, n ≤ f → digs f n = Nat.digits 10 n
  | 0, n, h => by
    obtain rfl : n = 0 := by omega
    simp [digs]
  | f+1, n, h => by
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp [digs]
    · have h0 : n ≠ 0 := by omega
      simp only [digs, h0, ↓reduceIte]
      rw [Nat.digits_def' (by norm_num) hn, digs_eq f (n / 10) (by omega)]

end OMA.Aux065714

theorem OMA.solution : OMA.R_oeis_a065714_R1_H3_R1.H1 := by
  intro x hx
  have hl : OMA.S_oeis_a065714.I.length = 19 := rfl
  have key : ∀ x, x < 19 → (OMA.Aux065714.digs (2 ^ (OMA.S_oeis_a065714.I.getD x 0)) (2 ^ (OMA.S_oeis_a065714.I.getD x 0))).count 3 = x := by
    decide +kernel
  have h := key x (by omega)
  unfold OMA.S_oeis_a065714.a
  rw [← OMA.Aux065714.digs_eq _ _ le_rfl]
  exact h
