import OMAStatements.S_oeis_a002586
import Mathlib

private theorem A {p : ℕ} (a k : ℕ) (hp : p.Prime) (h : p ≠ 2) :
    ∃ t < p, 2 ^ (a + 48 * k) + 1 ≡ 2 ^ (a + 48 * t) + 1 [MOD p] := by
  refine ⟨k % (p - 1), (Nat.mod_lt _ (Nat.sub_pos_of_lt hp.one_lt)).trans_le (Nat.sub_le _ _), ?_⟩
  have := ((Nat.ModEq.pow_totient ((Nat.coprime_primes Nat.prime_two hp).2 h.symm)).pow
    (48 * (k / (p - 1)))).mul_left (2 ^ (a + 48 * (k % (p - 1))))
  rw [Nat.totient_prime hp, one_pow, mul_one, ← pow_mul, ← pow_add] at this
  convert this.add_right 1 using 3
  nth_rw 1 [← Nat.div_add_mod k (p - 1)]; ring

private theorem D : ∀ p < 257, p.Prime → ∀ t < p, ∀ b < 2, ¬ p ∣ 2 ^ (8 + 32 * b + 48 * t) + 1 := by
  decide +kernel

private theorem E : ∀ t < 257, ∀ b < 2, 257 ∣ 2 ^ (8 + 32 * b + 48 * t) + 1 := by
  decide +kernel

private theorem M (b k : ℕ) (hb : b < 2) : (2 ^ (8 + 32 * b + 48 * k) + 1).minFac = 257 := by
  have hp := Nat.minFac_prime (n := 2 ^ (8 + 32 * b + 48 * k) + 1) (by simp)
  have hd := Nat.minFac_dvd (2 ^ (8 + 32 * b + 48 * k) + 1)
  obtain ⟨t, ht, h⟩ := A (8 + 32 * b) k (by norm_num : Nat.Prime 257) (by decide)
  refine le_antisymm (Nat.minFac_le_of_dvd (by decide) ((h.dvd_iff dvd_rfl).2 (E t ht b hb)))
    (not_lt.1 fun hl => ?_)
  obtain ⟨t, ht, h⟩ := A (8 + 32 * b) k hp fun h =>
    absurd ((Nat.dvd_add_right (dvd_pow_self 2 (by omega))).1 (h ▸ hd)) (by decide)
  exact D _ hl hp t ht b hb ((h.dvd_iff dvd_rfl).1 hd)

theorem OMA.solution : type_of% @OMA.S_oeis_a002586.main := by
  exact fun k => ⟨M 0 k (by decide), M 1 k (by decide)⟩
