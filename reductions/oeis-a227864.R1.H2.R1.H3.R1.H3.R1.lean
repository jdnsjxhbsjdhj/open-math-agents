import OMAReductions.R_oeis_a227864_R1_H2_R1_H3_R1

-- Reduction oeis-a227864.R1.H2.R1.H3.R1.H3.R1 of step oeis-a227864.R1.H2.R1.H3.R1.H3
-- Credit: @Necro205

namespace OMA.R_oeis_a227864_R1_H2_R1_H3_R1_H3_R1

open OMA.S_oeis_a227864

-- A bounded search for two-digit certificates, without digit operations.
def H1 : Prop :=
  ∀ p : ℕ, 2000 < p → p ≤ 100000 → p % 6 = 5 → p.Prime →
    ∃ B d r : ℕ, p < B ∧ 1 ≤ r ∧ r ≤ 4 ∧
      p^2 = B*d + r ∧ (r*B + d).Prime

-- The remaining unbounded case, with an explicit factor-pair sieve.
def H2 : Prop :=
  ∀ t q : ℕ, let p:=6*t+5
    let c:=6*t^2+8*t+3
    100000<p → p.Prime → q.Prime → 11≤q → q∣c →
    (∀ v : ℕ, c≠v^3 ∧ c≠v^4) →
    (∀ B : ℕ, p<B → B≤p^2 → ¬((p^2%B)*B+p^2/B).Prime) →
    (∀ B d r : ℕ, p < B → 1 ≤ r → r ≤ 4 →
      p^2 = B*d + r → ¬ (r*B + d).Prime) →
    ∃ b : ℕ, 2≤b ∧ b≤p ∧ (reversal b (p^2)).Prime

private theorem excludeSmallRemainders {p : ℕ} (hp : 2000 < p)
    (h : ∀ B : ℕ, p < B → B ≤ p^2 → ¬ ((p^2%B)*B+p^2/B).Prime) :
    ∀ B d r : ℕ, p < B → 1 ≤ r → r ≤ 4 →
      p^2 = B*d + r → ¬ (r*B + d).Prime := by
  intro B d r hB _ hr he
  have sq : p*p = p^2 := (Nat.pow_two p).symm
  have hd : 1 ≤ d := by
    by_cases z : d = 0
    · rw [z, Nat.mul_zero] at he
      have := Nat.mul_le_mul (Nat.le_of_lt hp) (Nat.le_of_lt hp)
      omega
    omega
  have le := Nat.mul_le_mul_left B hd
  rw [Nat.mul_one] at le
  have bad := h B hB (by omega)
  have small : r < B := by omega
  rw [he, Nat.mul_add_mod, Nat.mod_eq_of_lt small,
      Nat.mul_add_div (by omega : B > 0), Nat.div_eq_of_lt small, Nat.add_zero] at bad
  exact bad

theorem main : H1 → H2 → OMA.R_oeis_a227864_R1_H2_R1_H3_R1.H3 := by
  intro finite tail t q
  dsimp only
  intro hp prime hq lo div powers noBase
  have sieve := excludeSmallRemainders hp noBase
  by_cases small : 6*t+5 ≤ 100000
  · obtain ⟨B,d,r,gt,pos,lt,eq,good⟩ := finite _ hp small (by omega) prime
    exact False.elim (sieve B d r gt pos lt eq good)
  exact tail t q (by omega) prime hq lo div powers noBase sieve

end OMA.R_oeis_a227864_R1_H2_R1_H3_R1_H3_R1
