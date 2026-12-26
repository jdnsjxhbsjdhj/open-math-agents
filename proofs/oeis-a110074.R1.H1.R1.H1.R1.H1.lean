import OMAReductions.R_oeis_a110074_R1_H1_R1_H1_R1
import Mathlib

private lemma not_totient_mul_prime {v p q : ℕ} (hv : v = p * q) (hp : p.Prime) (hq : q.Prime)
    (hcop : Nat.Coprime p q) (h : 2 * v.totient + 1 = v)
    (hne : 2 * ((p - 1) * (q - 1)) + 1 ≠ p * q) : False := by
  subst hv
  rw [Nat.totient_mul hcop, Nat.totient_prime hp, Nat.totient_prime hq] at h
  exact hne h

theorem OMA.solution : OMA.R_oeis_a110074_R1_H1_R1_H1_R1.H1 := by
  intro v hv1 hv301 hcop hsf hnp hmod htot
  exfalso
  have ht0 : 1 ≤ v / 16 := by omega
  have ht1 : v / 16 ≤ 18 := by omega
  have hv : v = 16 * (v / 16) + 1 := by omega
  set t := v / 16
  interval_cases t <;> norm_num at hv <;> subst hv
  · exact hnp (by norm_num)
  · exact absurd hcop (by decide)
  · have := Nat.isUnit_iff.mp (hsf 7 (by norm_num)); omega
  · exact not_totient_mul_prime (p := 5) (q := 13) (by norm_num) (by norm_num) (by norm_num) (by decide) htot (by omega)
  · exact absurd hcop (by decide)
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · exact absurd hcop (by decide)
  · exact not_totient_mul_prime (p := 5) (q := 29) (by norm_num) (by norm_num) (by norm_num) (by decide) htot (by omega)
  · exact not_totient_mul_prime (p := 7) (q := 23) (by norm_num) (by norm_num) (by norm_num) (by decide) htot (by omega)
  · exact absurd hcop (by decide)
  · exact hnp (by norm_num)
  · exact not_totient_mul_prime (p := 11) (q := 19) (by norm_num) (by norm_num) (by norm_num) (by decide) htot (by omega)
  · exact absurd hcop (by decide)
  · exact hnp (by norm_num)
  · exact hnp (by norm_num)
  · exact absurd hcop (by decide)
  · have := Nat.isUnit_iff.mp (hsf 17 (by norm_num)); omega
