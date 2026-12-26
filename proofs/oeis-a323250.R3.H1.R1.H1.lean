import OMAReductions.R_oeis_a323250_R3_H1_R1
import Mathlib.Algebra.Ring.GeomSum

private theorem eq_of_small_residues {a b m : ℕ} (h : a ≡ b [MOD m])
    (ha : a < m) (hb : b < m) : a = b := by
  simpa only [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using h

private theorem linear_le_pow_three (e : ℕ) : 2 * e + 1 ≤ 3 ^ e := by
  induction e with
  | zero => decide
  | succ e ih =>
    rw [pow_succ]
    omega

theorem OMA.solution : OMA.R_oeis_a323250_R3_H1_R1.H1 := by
  intro p e hp hp3 he h
  let S := ∑ i ∈ Finset.range (2 * e + 1), p ^ i
  have hsquare : (p ^ e) ^ 2 = p ^ (2 * e) := by
    rw [← pow_mul, Nat.mul_comm e 2]
  rw [hsquare, Nat.divisors_prime_pow hp] at h
  have hc : p ^ (2 * e * 3) ≡ 2 * e + 1 [MOD S] := by
    simpa only [S, Finset.card_map, Finset.card_range, Finset.sum_map,
      Function.Embedding.coeFn_mk, ← pow_mul] using h
  have hperiod : p ^ (2 * e + 1) ≡ 1 [MOD S] := by
    have hbase : p - 1 + 1 = p := by omega
    have hgeom : S * (p - 1) + 1 = p ^ (2 * e + 1) := by
      simpa only [S, hbase] using geom_sum_mul_add (p - 1) (2 * e + 1)
    rw [← hgeom]
    exact Nat.ModEq.modulus_mul_add
  have hlast : p ^ (2 * e) < S := by
    change p ^ (2 * e) < ∑ i ∈ Finset.range (2 * e + 1), p ^ i
    rw [Finset.sum_range_succ]
    have hfirst : 1 ≤ ∑ i ∈ Finset.range (2 * e), p ^ i := calc
      1 = p ^ (0 : ℕ) := (pow_zero p).symm
      _ ≤ _ := Finset.single_le_sum (fun i _ => Nat.zero_le (p ^ i))
        (Finset.mem_range.mpr (by omega))
    omega
  have hsquare_bound : p ^ 2 < S :=
    (Nat.pow_le_pow_right hp.pos (by omega)).trans_lt hlast
  have hnine : 9 ≤ p ^ 2 := Nat.pow_le_pow_left hp3 2
  by_cases he1 : e = 1
  · have hthree : p ^ 3 ≡ 1 [MOD S] := by simpa only [he1] using hperiod
    have hpow : p ^ 6 ≡ 1 [MOD S] := by
      rw [show (6 : ℕ) = 3 * 2 by decide, pow_mul]
      simpa only [one_pow] using hthree.pow 2
    have hz : p ^ 6 ≡ 3 [MOD S] := by simpa only [he1] using hc
    have hbad := eq_of_small_residues (hpow.symm.trans hz) (by omega) (by omega)
    omega
  by_cases he2 : e = 2
  · have hfive : p ^ 5 ≡ 1 [MOD S] := by simpa only [he2] using hperiod
    have hpow : p ^ 12 ≡ p ^ 2 [MOD S] := by
      rw [show (12 : ℕ) = 5 * 2 + 2 by decide, pow_add, pow_mul]
      simpa only [one_pow, one_mul] using (hfive.pow 2).mul_right (p ^ 2)
    have hz : p ^ 12 ≡ 5 [MOD S] := by simpa only [he2] using hc
    have hbad := eq_of_small_residues (hpow.symm.trans hz) hsquare_bound (by omega)
    omega
  have hlength : 2 * e + 1 ≤ p ^ e :=
    (linear_le_pow_three e).trans (Nat.pow_le_pow_left hp3 e)
  have hsmall : p ^ 3 * (2 * e + 1) < S := calc
    p ^ 3 * (2 * e + 1) ≤ p ^ 3 * p ^ e := Nat.mul_le_mul_left _ hlength
    _ = p ^ (3 + e) := (pow_add p 3 e).symm
    _ ≤ p ^ (2 * e) := Nat.pow_le_pow_right hp.pos (by omega)
    _ < S := hlast
  have hp3gt : 1 < p ^ 3 := (by omega : 1 < p).trans_le (by
    simpa only [pow_one] using Nat.pow_le_pow_right hp.pos (by decide : 1 ≤ 3))
  have hlarge : 1 < p ^ 3 * (2 * e + 1) := hp3gt.trans_le (by
    simpa only [mul_one] using Nat.mul_le_mul_left (p ^ 3) (show 1 ≤ 2 * e + 1 by omega))
  have hunit : p ^ (2 * e * 3 + 3) ≡ 1 [MOD S] := by
    rw [show 2 * e * 3 + 3 = (2 * e + 1) * 3 by omega, pow_mul]
    simpa only [one_pow] using hperiod.pow 3
  have hz : p ^ (2 * e * 3 + 3) ≡ p ^ 3 * (2 * e + 1) [MOD S] := by
    rw [pow_add, Nat.mul_comm (p ^ 3) (2 * e + 1)]
    exact hc.mul_right (p ^ 3)
  have hbad := eq_of_small_residues (hunit.symm.trans hz) (by omega) hsmall
  omega
