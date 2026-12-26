import OMAReductions.R_oeis_a275471_R1_H1_R1_H3_R1
import Mathlib

-- Reduction oeis-a275471.R1.H1.R1.H3.R1.H1.R1 of step oeis-a275471.R1.H1.R1.H3.R1.H1
-- Credit: @tch1001

namespace OMA.R_oeis_a275471_R1_H1_R1_H3_R1_H1_R1

/-!
Write N = 512b + 945.  The source is Sun, arXiv:1604.06723,
Conjecture 4.9(i), through the fixed-exponent case in the parent reduction.

Jones and Pall, Acta Math. 70 (1939), Theorem 6, pp. 179–180,
DOI 10.1007/BF02547347, prove that x² + 8y² + 32z² represents
each positive integer congruent to 1 modulo 8.  H2 is a progression
within that theorem. H1 asks for an additional choice of coordinates.

The transfer uses (x − 8y)² + 8(x + y)² = 9(x² + 8y²).
For a multiple of nine, apply the identity to the quotient. Otherwise
the divisibility of x + y by three permits cancellation. Even y
already supplies a representation in either case.
-/

def H1 : Prop := ∀ b : ℕ, ¬ 9 ∣ b →
  ∃ x y z : ℤ, 512*(b : ℤ)+945 = x^2+8*y^2+32*z^2 ∧
    ((2 : ℤ) ∣ y ∨ (3 : ℤ) ∣ x+y)

def H2 : Prop := ∀ c : ℕ, ∃ x y z : ℤ,
  512*(c : ℤ)+105 = x^2+8*y^2+32*z^2

private theorem integral_witness {n : ℕ} {u v w : ℤ}
    (h : (n : ℤ) = w^2 + 32*(u^2+v^2)) :
    ∃ a b d : ℕ, n = d^2 + 32*(a^2+b^2) := by
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_⟩
  exact_mod_cast (show (n : ℤ) = (w.natAbs : ℤ)^2 +
    32*((u.natAbs : ℤ)^2+(v.natAbs : ℤ)^2) by simpa only [Int.natAbs_pow_two] using h)

private theorem odd_x {k x y z : ℤ} (h : 2*k+1 = x^2+8*y^2+32*z^2) :
    x % 2 = 1 := by
  by_contra hn
  obtain ⟨t, ht⟩ : (2 : ℤ) ∣ x := by omega
  rw [ht] at h
  ring_nf at h
  omega

theorem main : H1 → H2 → OMA.R_oeis_a275471_R1_H1_R1_H3_R1.H1 := by
  intro other nine b
  by_cases hb : 9 ∣ b
  · obtain ⟨c,rfl⟩ := hb
    obtain ⟨x,y,z,h⟩ := nine c
    have hx : x % 2 = 1 := odd_x (y := y) (z := z) (k := 256*c+52) (by push_cast at *; linarith only [h])
    by_cases hy : (2 : ℤ) ∣ y
    · obtain ⟨t, rfl⟩ := hy
      apply integral_witness (w := 3*x) (u := 3*t) (v := 3*z)
      push_cast
      linear_combination 9*h
    · obtain ⟨t,ht⟩ : (2 : ℤ) ∣ x+y := by omega
      apply integral_witness (w := x-8*y) (u := t) (v := 3*z)
      push_cast
      linear_combination 9*h + 8*(x+y+2*t)*ht
  · obtain ⟨x,y,z,h,hd⟩ := other b hb
    by_cases hy : (2 : ℤ) ∣ y
    · obtain ⟨t,rfl⟩ := hy
      apply integral_witness (w := x) (u := t) (v := z)
      push_cast
      linear_combination h
    · have hdiv := hd.resolve_left hy
      have hx : x % 2 = 1 := odd_x (y := y) (z := z) (k := 256*b+472)
        (by push_cast at *; linarith only [h])
      obtain ⟨t,ht⟩ : (6 : ℤ) ∣ x+y := by omega
      apply integral_witness (w := 2*t-3*y) (u := t) (v := z)
      push_cast
      have he : x = 6*t-y := by omega
      rw [he] at h
      linear_combination h

end OMA.R_oeis_a275471_R1_H1_R1_H3_R1_H1_R1
