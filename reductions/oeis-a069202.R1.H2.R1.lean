import OMAReductions.R_oeis_a069202_R1
import Mathlib

/-!
# A primitive increasing cone for the Collatz-Fibonacci mixture
Credit: @Zihanbubu. Source: Benoit Cloitre, https://oeis.org/A069202.
Uses the positivity, uniqueness and shift lemmas of @hafidh561's R1.

An odd-even pair u,v forces two additions, hence the odd pair
u+v, u+2v with ratio strictly between 1 and 2. Odd scaling is an
exact symmetry even across an averaging step. Divide out the gcd,
then remove the bounded logarithmic correction and the finite shift.
Entrance is a finite descent problem (the distance halves on runs of
averages). The numerical value of the exponent remains conjectural.
-/

namespace OMA.R_oeis_a069202_R1_H2_R1
open Filter Finset OMA.S_oeis_a069202
open scoped Topology

def H1 : Prop :=
  ∀ x y : ℕ, 0 < x → 0 < y → x ≠ y → Even x → Even y →
    ∃ n : ℕ, Odd (s x y n) ∧ Even (s x y (n+1))

def H2 : Prop :=
  ∀ a b : ℕ, 0 < a → a < b → b < 2*a → Odd a → Odd b → Nat.Coprime a b →
    Tendsto (fun n : ℕ => Real.log (s a b n) / n) atTop (𝓝 (1/4))

theorem main : H1 → H2 → OMA.R_oeis_a069202_R1.H2 := by
  intro he h x y hx hy hxy hxe hye
  obtain ⟨i, ho, hv⟩ := he x y hx hy hxy hxe hye
  rw [Nat.odd_iff] at ho
  rw [Nat.even_iff] at hv
  let A := s x y (i+2)
  let B := s x y (i+3)
  have hA : A = s x y (i+1) + s x y i := by
    unfold A
    rw [s, if_neg (by omega)]
  have hB : B = A + s x y (i+1) := by
    change s x y (i+1+2) = _
    rw [s, if_neg (by change A % 2 ≠ _; omega)]
  have hu := OMA.R_oeis_a069202_R1.s_pos hx hy i
  have hw := OMA.R_oeis_a069202_R1.s_pos hx hy (i+1)
  have hAp : 0 < A := by omega
  have hAo : A % 2 = 1 := by omega
  have hBo : B % 2 = 1 := by omega
  let d := Nat.gcd A B
  let a := A / d
  let b := B / d
  have hd : 0 < d := Nat.gcd_pos_of_pos_left B hAp
  have ea : d * a = A := Nat.mul_div_cancel' (Nat.gcd_dvd_left A B)
  have eb : d * b = B := Nat.mul_div_cancel' (Nat.gcd_dvd_right A B)
  have hd1 : d % 2 = 1 := by
    rw [← ea, Nat.mul_mod] at hAo
    by_contra hn
    rw [show d % 2 = 0 by omega] at hAo
    norm_num at hAo
  have hao : Odd a := by
    rw [← ea, Nat.mul_mod, hd1, one_mul, Nat.mod_mod] at hAo
    exact Nat.odd_iff.mpr hAo
  have hbo : Odd b := by
    rw [← eb, Nat.mul_mod, hd1, one_mul, Nat.mod_mod] at hBo
    exact Nat.odd_iff.mpr hBo
  have ha : 0 < a := Nat.pos_of_ne_zero (by intro hz; rw [hz] at hao; simp at hao)
  have hab : a < b := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [ea, eb]
    omega
  have hba : b < 2*a := by
    apply lt_of_mul_lt_mul_left _ hd.le
    rw [eb, mul_left_comm d 2, ea]
    omega
  have hp : Nat.Coprime a b := Nat.coprime_div_gcd_div_gcd hd
  have scale : ∀ n, d * s a b n = s A B n := by
    apply OMA.R_oeis_a069202_R1.s_unique (v := fun n => d * s a b n)
      (by simpa [s] using ea) (by simpa [s] using eb)
    intro n
    have md (t : ℕ) : d*t % 2 = t % 2 := by rw [Nat.mul_mod, hd1, one_mul, Nat.mod_mod]
    rw [s, md, md]
    simp only [← mul_add]
    split
    · rename_i hs
      exact Nat.mul_div_assoc d (show 2 ∣ s a b (n+1) + s a b n by omega) |>.symm
    · rfl
  have hlim := h a b ha hab hba hao hbo hp
  have hz := tendsto_const_div_atTop_nhds_zero_nat (Real.log d)
  have r := hz.add hlim
  rw [zero_add] at r
  apply OMA.R_oeis_a069202_R1.tendsto_shift (u := fun n => Real.log (s x y n)) (i+2)
  apply r.congr'
  filter_upwards with n
  have e : s x y (i+2+n) = d * s a b n := by
    rw [scale]
    exact (OMA.R_oeis_a069202_R1.s_tail x y (i+2) n).symm
  have hn := OMA.R_oeis_a069202_R1.s_pos ha (lt_trans ha hab) n
  rw [e, Nat.cast_mul, Real.log_mul (by positivity) (by positivity), add_div]

end OMA.R_oeis_a069202_R1_H2_R1
