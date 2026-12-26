import OMAReductions.R_Erdos1093_erdos_1093_parts_i_R1_H2_R2
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-!
# Kummer's no-carry criterion for binomial coefficients

If `k ≤ n` and there is no base-`p` carry in `k + (n - k) = n` at any power `p ^ a` (`a ≥ 1`),
then `n / p ^ a = k / p ^ a + (n - k) / p ^ a` for every `a ≥ 1`. Summing Legendre's formula
for `padicValNat p` over `a ∈ [1, Nat.log p n + 1)` yields `padicValNat p (Nat.choose n k) = 0`,
so `p` does not divide `Nat.choose n k`.
-/

namespace OMA.P_Erdos1093_erdos_1093_parts_i_R1_H2_R2_H1

private theorem div_add_eq_of_mod_add_lt {x y m : ℕ} (hm : 0 < m)
    (h : x % m + y % m < m) : (x + y) / m = x / m + y / m := by
  have hx := Nat.div_add_mod x m
  have hy := Nat.div_add_mod y m
  have hsum : x + y = m * (x / m + y / m) + (x % m + y % m) := by
    linarith [Nat.mul_add m (x / m) (y / m)]
  rw [hsum, Nat.mul_add_div hm, Nat.div_eq_of_lt h, add_zero]

end OMA.P_Erdos1093_erdos_1093_parts_i_R1_H2_R2_H1

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_i_R1_H2_R2.H1 := by
  intro n k p hkn hp hnc hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hpos : 0 < Nat.choose n k := Nat.choose_pos hkn
  have h1 : 1 ≤ padicValNat p (Nat.choose n k) :=
    one_le_padicValNat_of_dvd hpos.ne' hdvd
  let b := Nat.log p n + 1
  have hnb : Nat.log p n < b := Nat.lt_succ_self _
  have hkb : Nat.log p k < b := lt_of_le_of_lt (Nat.log_mono_right hkn) hnb
  have hnkb : Nat.log p (n - k) < b := lt_of_le_of_lt (Nat.log_mono_right (Nat.sub_le n k)) hnb
  have hfn : padicValNat p (Nat.factorial n) = ∑ i ∈ Finset.Ico 1 b, n / p ^ i :=
    padicValNat_factorial hnb
  have hfk : padicValNat p (Nat.factorial k) = ∑ i ∈ Finset.Ico 1 b, k / p ^ i :=
    padicValNat_factorial hkb
  have hfnk : padicValNat p (Nat.factorial (n - k)) = ∑ i ∈ Finset.Ico 1 b, (n - k) / p ^ i :=
    padicValNat_factorial hnkb
  have hmul : Nat.choose n k * (Nat.factorial k * Nat.factorial (n - k)) = Nat.factorial n := by
    rw [← mul_assoc]
    exact Nat.choose_mul_factorial_mul_factorial hkn
  have hval : padicValNat p (Nat.factorial n) =
      padicValNat p (Nat.choose n k) +
        (padicValNat p (Nat.factorial k) + padicValNat p (Nat.factorial (n - k))) := by
    rw [← hmul,
      padicValNat.mul hpos.ne' (mul_ne_zero (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k))),
      padicValNat.mul (Nat.factorial_ne_zero k) (Nat.factorial_ne_zero (n - k))]
  have hsum : ∑ i ∈ Finset.Ico 1 b, n / p ^ i =
      (∑ i ∈ Finset.Ico 1 b, k / p ^ i) + ∑ i ∈ Finset.Ico 1 b, (n - k) / p ^ i := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi1 : 1 ≤ i := (Finset.mem_Ico.mp hi).1
    have hpi : 0 < p ^ i := pow_pos hp.pos i
    have hdiv := OMA.P_Erdos1093_erdos_1093_parts_i_R1_H2_R2_H1.div_add_eq_of_mod_add_lt hpi (hnc i hi1)
    rwa [Nat.add_sub_of_le hkn] at hdiv
  omega
