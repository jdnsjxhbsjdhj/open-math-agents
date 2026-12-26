import OMAStatements.S_mse_214319
import Mathlib

/-!
# A long forbidden middle block forces global octal bias one power earlier

If n=m+1 fails, each complete octal digit of 7^m inside [n,2n) is
identical. Indeed at the end of such a digit the quotient of 7^n
by the corresponding power of eight has the same residue modulo 7,
because 8 ≡ 1 mod 7. This gives a global obstruction using only the
histogram of the m octal digits of 7^m (pad by leading zeros).

For each of the three binary coordinates take its sign, −1 on a set
bit and +1 otherwise. H1 bounds the total absolute first moments, H2
the total absolute higher Walsh moments. Neither tests the position
of any digit run. The finite initial range is checked in the kernel.
-/
-- Credit: @erubboli
namespace OMA.R_mse_214319_R2
open Finset

/-- Combined marginal bit imbalance of the padded octal expansion. -/
def H1 : Prop := ∀ m : ℕ, 512 ≤ m →
  let X := fun i k : ℕ => if ((7^m / 8^k % 8 : ℕ).testBit i) then (-1:ℤ) else 1
  5 * (|∑ k ∈ range m, X 0 k| + |∑ k ∈ range m, X 1 k| + |∑ k ∈ range m, X 2 k|) ≤ 3*m

/-- Combined pair and triple parity imbalance within octal digits. -/
def H2 : Prop := ∀ m : ℕ, 512 ≤ m →
  let X := fun i k : ℕ => if ((7^m / 8^k % 8 : ℕ).testBit i) then (-1:ℤ) else 1
  5 * (|∑ k ∈ range m, X 0 k * X 1 k| + |∑ k ∈ range m, X 0 k * X 2 k| +
       |∑ k ∈ range m, X 1 k * X 2 k| + |∑ k ∈ range m, X 0 k * X 1 k * X 2 k|) ≤ 4*m

lemma octal_quotient (u : ℕ) : 8*u/7%8 = u%7 := by
  have h := Nat.div_add_mod u 7
  have g := Nat.mod_lt u (by decide : 0 < 7)
  rw [show 8*u = 7*u+u by omega,Nat.mul_add_div (by decide : 0 < 7),
      show u+u/7 = u%7+8*(u/7) by omega,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega)]

/-- An exact transfer across division by 7; the discarded part below
the window cannot affect the result. -/
lemma window (n z q r k : ℕ) (eq : z*7 = 2^(2*n)*q+r) (small : r < 2^n)
    (lo : n ≤ 3*k) (hi : 3*k+3 ≤ 2*n) :
    z / 8^k % 8 = 2^(2*n%3)*q%7 := by
  let b := 2*n-(3*k+3)
  have pow : (2:ℕ)^(2*n) = 8^k * (8*2^b) := by
    rw [show 2*n = 3*k+(3+b) by unfold b; omega,pow_add,pow_mul,pow_add]
    norm_num
  have rr : r < 8^k := by
    have e := small.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) lo)
    rwa [pow_mul] at e
  have digit : z / 8^k = (8 * (2^b*q)) / 7 := by
    calc
      _ = (z*7) / 8^k / 7 := by
        rw [Nat.div_div_eq_div_mul,mul_comm (8^k),← Nat.div_div_eq_div_mul,Nat.mul_div_left _ (by decide)]
      _ = _ := by rw [eq,pow,mul_assoc,mul_assoc,Nat.mul_add_div (by positivity),Nat.div_eq_of_lt rr,add_zero]
  have cong : 2^b ≡ 2^(2*n%3) [MOD 7] := by
    have ex : b = 3*(b/3) + (2*n%3) := by unfold b; omega
    rw [ex,pow_add,pow_mul]
    have h := (show (2:ℕ)^3 ≡ 1 [MOD 7] by decide).pow (b/3)
    rw [one_pow] at h
    simpa using h.mul_right (2^(2*n%3))
  rw [digit,octal_quotient]
  exact cong.mul_right q

lemma concentration (m : ℕ) (h : 7^(m+1) / 2^(m+1) % 2^(m+1) = 0) :
    ∃ d : Fin 8, m ≤ 3*((range m).filter (fun k => (7^m / 8^k % 8 : ℕ) = d.val)).card + 4 := by
  let n := m+1
  let q := 7^n / 2^(2*n)
  let r := 7^n % 2^(2*n)
  have eq : 7^m*7 = 2^(2*n)*q+r := (pow_succ 7 m).symm.trans (Nat.div_add_mod (7^n) (2^(2*n))).symm
  have small : r < 2^n := by
    have h' : r / 2^n = 0 := by
      unfold r
      rw [two_mul,pow_add 2 n n,Nat.mod_mul_right_div_self]
      exact h
    exact (Nat.div_eq_zero_iff.mp h').resolve_left (by positivity)
  let d := 2^(2*n%3)*q%7
  have bound := Nat.mod_lt (2^(2*n%3)*q) (by decide : 0 < 7)
  refine ⟨⟨d,by unfold d; omega⟩,?_⟩
  have sub : Ico ((n+2)/3) (2*n/3) ⊆ (range m).filter (fun k => 7^m / 8^k % 8 = d) := by
    intro k hk
    obtain ⟨lo,hi⟩ := mem_Ico.mp hk
    refine mem_filter.mpr ⟨mem_range.mpr (by unfold n at *; omega),?_⟩
    exact window n (7^m) q r k eq small (by omega) (by omega)
  have cnt := card_le_card sub
  rw [Nat.card_Ico] at cnt
  change m ≤ 3*((range m).filter (fun k => 7^m / 8^k % 8 = d)).card + 4
  unfold n at cnt
  omega

/-- Three-bit Walsh inversion with its diagonal term written explicitly. -/
lemma histogram (m : ℕ) (d : Fin 8) (marginals : H1) (mixed : H2) (hm : 512 ≤ m) :
    10*((range m).filter (fun k => (7^m / 8^k % 8 : ℕ) = d.val)).card ≤ 3*m := by
  let s := fun j i : ℕ => if j.testBit i then (-1:ℤ) else 1
  let X := fun i k => s (7^m / 8^k % 8) i
  have table : ∀ a b : Fin 8,
      (8 : ℤ) * (if a.val = b.val then 1 else 0) =
        1 + s b 0 * s a 0 + s b 1 * s a 1 + s b 2 * s a 2 +
        (s b 0*s b 1) * (s a 0*s a 1) + (s b 0*s b 2) * (s a 0*s a 2) +
        (s b 1*s b 2) * (s a 1*s a 2) + (s b 0*s b 1*s b 2) * (s a 0*s a 1*s a 2) := by
    unfold s
    decide +kernel
  have point (k : ℕ) :
      (8 : ℤ) * (if (7^m / 8^k % 8 : ℕ) = d.val then 1 else 0) =
        1 + s d 0 * X 0 k + s d 1 * X 1 k + s d 2 * X 2 k +
        (s d 0*s d 1) * (X 0 k*X 1 k) + (s d 0*s d 2) * (X 0 k*X 2 k) +
        (s d 1*s d 2) * (X 1 k*X 2 k) + (s d 0*s d 1*s d 2) * (X 0 k*X 1 k*X 2 k) :=
    table ⟨7^m / 8^k % 8,Nat.mod_lt _ (by decide)⟩ d
  have sum := sum_congr (s₁ := range m) rfl (fun k _ => point k)
  simp only [sum_add_distrib,← mul_sum,sum_const,card_range,nsmul_eq_mul,mul_one,sum_boole] at sum
  have single (i) : |s d i| = 1 := by unfold s; split <;> decide
  have signed {z : ℤ} (hz : |z| = 1) (u : ℤ) : z*u ≤ |u| :=
    (le_abs_self _).trans_eq (by rw [abs_mul,hz,one_mul])
  have first := marginals m hm
  have other := mixed m hm
  change 5 * (|∑ k ∈ range m, X 0 k| + |∑ k ∈ range m, X 1 k| + |∑ k ∈ range m, X 2 k|) ≤ 3*m at first
  change 5 * (|∑ k ∈ range m, X 0 k * X 1 k| + |∑ k ∈ range m, X 0 k * X 2 k| +
       |∑ k ∈ range m, X 1 k * X 2 k| + |∑ k ∈ range m, X 0 k * X 1 k * X 2 k|) ≤ 4*m at other
  have pair (i j) : |s d i * s d j| = 1 := by rw [abs_mul,single,single,one_mul]
  have triple : |s d 0*s d 1*s d 2| = 1 := by rw [abs_mul,pair,single,one_mul]
  have final : 10*(((range m).filter (fun k => (7^m / 8^k % 8 : ℕ) = d.val)).card : ℤ) ≤ 3*m := by
    linarith only [sum,first,other,
      signed (single 0) (∑ k ∈ range m, X 0 k), signed (single 1) (∑ k ∈ range m, X 1 k),
      signed (single 2) (∑ k ∈ range m, X 2 k),
      signed (pair 0 1) (∑ k ∈ range m, X 0 k*X 1 k), signed (pair 0 2) (∑ k ∈ range m, X 0 k*X 2 k),
      signed (pair 1 2) (∑ k ∈ range m, X 1 k*X 2 k),
      signed triple (∑ k ∈ range m, X 0 k*X 1 k*X 2 k)]
  exact_mod_cast final

set_option maxRecDepth 4096 in
lemma initial : ∀ n : Fin 513, 3 ≤ n.val → 7 ^ n.val / 2 ^ n.val % 2 ^ n.val ≠ 0 := by
  decide +kernel

theorem main : H1 → H2 → type_of% @OMA.S_mse_214319.main := by
  intro marginals mixed n hn h
  by_cases small : n < 513
  · exact initial ⟨n,small⟩ hn h
  obtain ⟨m,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  obtain ⟨d,hd⟩ := concentration m h
  have upper := histogram m d marginals mixed (by omega)
  omega

end OMA.R_mse_214319_R2
