import OMAReductions.R_Erdos398_erdos_398_R1_H3_R1

/-!
For a prime p = n + d + 1, the last d factors of (p-1)! reduce to
t = (-1)^d d! modulo p. Wilson gives n! t = -1, so multiplying
n! + 1 by t² leaves t(t-1). The open coverage hypothesis asks for
a prime at most 2n detecting a nonsquare using only the smaller d!.
This bound strengthens the required obstruction.
-/

namespace OMA.R_Erdos398_erdos_398_R1_H3_R1_H2_R3

/-- Complementary factorials modulo a prime. -/
def H1 : Prop :=
  ∀ p n d : ℕ, p.Prime → n + d + 1 = p →
    (n.factorial : ZMod p) * ((-1 : ZMod p) ^ d * d.factorial) = -1

/-- Cover every index by a nonsquare arising from a short prime offset. -/
def H2 : Prop :=
  ∀ n : ℕ, 10000 ≤ n → ∃ p d : ℕ, p.Prime ∧ n + d + 1 = p ∧ d < n ∧
    let t : ZMod p := (-1) ^ d * d.factorial
    ¬ IsSquare (t * (t - 1))

lemma reflection : H1 := by
  intro p n d hp he
  haveI : Fact p.Prime := ⟨hp⟩
  induction d generalizing n with
  | zero =>
    have hn : n = p - 1 := by omega
    simpa [hn] using ZMod.wilsons_lemma p
  | succ d ih =>
    have h := ih (n + 1) (by omega)
    have hc : ((n : ZMod p) + 1) = -((d : ZMod p) + 1) := by
      apply eq_neg_of_add_eq_zero_left
      have he' : n + 1 + (d + 1) = p := by omega
      exact_mod_cast (show ((n + 1 + (d + 1) : ℕ) : ZMod p) = 0 by
        rw [he', ZMod.natCast_self])
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, hc] at h
    rw [Nat.factorial_succ, Nat.cast_mul, Nat.cast_add, Nat.cast_one, pow_succ]
    exact (by ring : _ = -((d : ZMod p) + 1) * n.factorial *
      ((-1 : ZMod p) ^ d * d.factorial)).trans h

theorem main : H1 → H2 → OMA.R_Erdos398_erdos_398_R1_H3_R1.H2 := by
  intro reflect cover n hn x hx
  obtain ⟨p, d, hp, he, _, hns⟩ := cover n hn
  let t : ZMod p := (-1) ^ d * d.factorial
  have ht : (n.factorial : ZMod p) * t = -1 := reflect p n d hp he
  have hd : 4 ∣ n.factorial := Nat.dvd_factorial (by decide) (by omega)
  have hf : n.factorial = 4 * (x * (x + 1)) := by
    rw [← hx, Nat.mul_div_cancel' hd]
  have hs : (2 * (x : ZMod p) + 1) ^ 2 = n.factorial + (1 : ZMod p) := by
    rw [hf]
    push_cast
    ring
  apply hns
  refine ⟨(2 * (x : ZMod p) + 1) * t, ?_⟩
  change t * (t - 1) = _
  rw [← pow_two, mul_pow, hs]
  linear_combination -t * ht

end OMA.R_Erdos398_erdos_398_R1_H3_R1_H2_R3
