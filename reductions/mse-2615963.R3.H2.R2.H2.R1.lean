import OMAReductions.R_mse_2615963_R3_H2_R2
import Mathlib

/-!
# Opposite-sign top primes: eliminate the completion coefficient

Credit: @bigdegenenergy

Parent leaf: the two largest primes `left < right` of a signed-Giuga number
`num = base * left * right` carry opposite signs `eps` and `-eps`.
The parent equation gives `coeff * left * right + eps * base * (right - left) = 1`.
The signed condition at `right` forces `(right + eps) ∣ num - 1`. Hence
`(right + eps) ∣ base * left + eps`. Since `right * k = base * left + eps` with
`k = eps * coeff * left + base`, and `right + eps` is coprime to `right`, we get
`k = m * (right + eps)`. With `d = -eps * coeff > 0` this gives the two-parameter form

  `base = d * left + m * (right + eps)`,  `d * left ^ 2 + eps = m * (right + eps) * (right - left)`.

`H1` is the case `eps = 1`; `H2` is the case `eps = -1`. Both keep the full signed
condition at every prime factor.
-/

namespace OMA.R_mse_2615963_R3_H2_R2_H2_R1

private theorem core (B L R : ℕ) (c e : ℤ) (he2 : e ^ 2 = 1) (hb : 1 < B) (hl : 5 ≤ L)
    (lr : L < R) (eqn : c * L * R + e * B * ((R : ℤ) - L) = 1)
    (hRdvd : ((R : ℤ) + e) ∣ (B : ℤ) * L * R - 1) :
    ∃ d m : ℤ, 0 < d ∧ 0 < m ∧ (B : ℤ) = d * L + m * ((R : ℤ) + e) ∧
      d * (L : ℤ) ^ 2 + e = m * ((R : ℤ) + e) * ((R : ℤ) - L) := by
  have hBi : (2 : ℤ) ≤ B := by exact_mod_cast hb
  have hLi : (5 : ℤ) ≤ L := by exact_mod_cast hl
  have hLR : (L : ℤ) + 1 ≤ R := by exact_mod_cast lr
  have he1 : e ≤ 1 := by nlinarith
  have he0 : -1 ≤ e := by nlinarith
  have hRk : (R : ℤ) * (e * c * L + B) = B * L + e := by
    linear_combination e * eqn - (B : ℤ) * ((R : ℤ) - L) * he2
  have h3 : ((R : ℤ) + e) ∣ (B : ℤ) * L * ((R : ℤ) + e) - ((B : ℤ) * L * R - 1) :=
    dvd_sub (dvd_mul_left _ _) hRdvd
  have h4 : ((R : ℤ) + e) ∣ (B : ℤ) * L + e := by
    have h : (B : ℤ) * L + e = e * ((B : ℤ) * L * ((R : ℤ) + e) - ((B : ℤ) * L * R - 1)) := by
      linear_combination (-((B : ℤ) * L)) * he2
    rw [h]
    exact Dvd.dvd.mul_left h3 e
  have cop : IsCoprime ((R : ℤ) + e) (R : ℤ) := ⟨e, -e, by linear_combination he2⟩
  have h5 : ((R : ℤ) + e) ∣ (e * c * L + B) * R := by
    rw [mul_comm, hRk]
    exact h4
  obtain ⟨m, hm⟩ := cop.dvd_of_dvd_mul_right h5
  have hd : (-(e * c)) * ((L : ℤ) * R) = B * ((R : ℤ) - L) - e := by
    linear_combination (-e) * eqn + (B : ℤ) * ((R : ℤ) - L) * he2
  have hQ : (-(e * c)) * (L : ℤ) ^ 2 + e = m * ((R : ℤ) + e) * ((R : ℤ) - L) := by
    linear_combination ((R : ℤ) - L) * hm - hRk
  have hLRpos : 0 < (L : ℤ) * R := mul_pos (by linarith) (by linarith)
  have hrhs : 0 < (B : ℤ) * ((R : ℤ) - L) - e := by nlinarith
  have dpos : 0 < -(e * c) := by
    by_contra hneg
    push_neg at hneg
    nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hLRpos.le]
  refine ⟨-(e * c), m, dpos, ?_, by linear_combination hm, hQ⟩
  have hpos1 : 0 < (R : ℤ) + e := by linarith
  have hpos2 : 0 < (R : ℤ) - L := by linarith
  have hprod : 0 < ((R : ℤ) + e) * ((R : ℤ) - L) := mul_pos hpos1 hpos2
  have hL2 : (25 : ℤ) ≤ (L : ℤ) ^ 2 := by nlinarith
  have hl2 : 0 < (-(e * c)) * (L : ℤ) ^ 2 + e := by
    nlinarith [mul_le_mul_of_nonneg_right (show (1 : ℤ) ≤ -(e * c) by omega) (sq_nonneg (L : ℤ))]
  by_contra hneg
  push_neg at hneg
  nlinarith [mul_nonpos_of_nonpos_of_nonneg hneg hprod.le]

-- Case eps = 1: left has sign +1, right has sign -1.
def H1 : Prop := ∀ (base left right : ℕ) (d m : ℤ),
  left.Prime → right.Prime → 5 ≤ left → left < right →
  (∀ prime ∈ base.primeFactors, prime < left) → 0 < d → 0 < m →
  (base : ℤ) = d * left + m * ((right : ℤ) + 1) →
  d * (left : ℤ) ^ 2 + 1 = m * ((right : ℤ) + 1) * ((right : ℤ) - left) →
  let num := base * left * right
  Squarefree num → Odd num → 5 ≤ num.primeFactors.card →
  (∀ prime ∈ num.primeFactors,
    ((prime - 1) ∣ (num - 1) ∧ ¬ ((prime + 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) 1) ∨
    ((prime + 1) ∣ (num - 1) ∧ ¬ ((prime - 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) (-1))) → False

-- Case eps = -1: left has sign -1, right has sign +1.
def H2 : Prop := ∀ (base left right : ℕ) (d m : ℤ),
  left.Prime → right.Prime → 5 ≤ left → left < right →
  (∀ prime ∈ base.primeFactors, prime < left) → 0 < d → 0 < m →
  (base : ℤ) = d * left + m * ((right : ℤ) - 1) →
  d * (left : ℤ) ^ 2 - 1 = m * ((right : ℤ) - 1) * ((right : ℤ) - left) →
  let num := base * left * right
  Squarefree num → Odd num → 5 ≤ num.primeFactors.card →
  (∀ prime ∈ num.primeFactors,
    ((prime - 1) ∣ (num - 1) ∧ ¬ ((prime + 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) 1) ∨
    ((prime + 1) ∣ (num - 1) ∧ ¬ ((prime - 1) ∣ (num - 1)) ∧ Int.ModEq (prime : ℤ) ((num / prime : ℕ) : ℤ) (-1))) → False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R2.H2 := by
  intro h1 h2 base left right coeff eps hb lp rp hl lr smaller epsSq nz _ _ _ factor _ _
  dsimp only
  intro sq odd many cond
  have he : eps = 1 ∨ eps = -1 := by
    have h0 : (eps - 1) * (eps + 1) = 0 := by linear_combination epsSq
    rcases mul_eq_zero.mp h0 with h | h
    · left; linarith
    · right; linarith
  have eqn : coeff * left * right + eps * base * ((right : ℤ) - left) = 1 := by
    have h0 : coeff * (coeff * left * right + eps * base * ((right : ℤ) - left)) = coeff * 1 := by
      linear_combination factor + (base : ℤ) ^ 2 * epsSq
    exact mul_left_cancel₀ nz h0
  have nn : base * left * right ≠ 0 := by
    have := lp.pos
    have := rp.pos
    positivity
  have hnum1 : 1 ≤ base * left * right := Nat.pos_of_ne_zero nn
  have hmem : right ∈ (base * left * right).primeFactors :=
    Nat.mem_primeFactors.mpr ⟨rp, ⟨base * left, by ring⟩, nn⟩
  have quo : base * left * right / right = base * left := Nat.mul_div_cancel (base * left) rp.pos
  have hRmod : (right : ℤ) ∣ 1 + eps * ((base : ℤ) * left) :=
    ⟨coeff * left + eps * base, by linear_combination -eqn⟩
  have hR6 : 6 ≤ right := by omega
  have hRdvd : ((right : ℤ) + eps) ∣ (base : ℤ) * left * right - 1 := by
    rcases cond right hmem with ⟨d1, _, m1⟩ | ⟨d1, _, m1⟩
    · rw [quo] at m1
      have r1 := m1.dvd
      push_cast at r1
      rcases he with rfl | rfl
      · exfalso
        have h2d : (right : ℤ) ∣ 2 := by
          obtain ⟨t, ht⟩ := r1
          obtain ⟨u, hu⟩ := hRmod
          first
            | exact ⟨t + u, by linear_combination ht + hu⟩
            | exact ⟨u - t, by linear_combination hu - ht⟩
        have := Int.le_of_dvd (by norm_num) h2d
        omega
      · have z := Int.natCast_dvd_natCast.mpr d1
        rw [Nat.cast_sub (show 1 ≤ right by omega), Nat.cast_sub hnum1] at z
        push_cast at z
        convert z using 1 <;> ring
    · rw [quo] at m1
      have r1 := m1.dvd
      push_cast at r1
      rcases he with rfl | rfl
      · have z := Int.natCast_dvd_natCast.mpr d1
        rw [Nat.cast_sub hnum1] at z
        push_cast at z
        exact z
      · exfalso
        have h2d : (right : ℤ) ∣ 2 := by
          obtain ⟨t, ht⟩ := r1
          obtain ⟨u, hu⟩ := hRmod
          first
            | exact ⟨t + u, by linear_combination ht + hu⟩
            | exact ⟨u - t, by linear_combination hu - ht⟩
        have := Int.le_of_dvd (by norm_num) h2d
        omega
  obtain ⟨d, m, dpos, mpos, hB, hQ⟩ := core base left right coeff eps epsSq hb hl lr eqn hRdvd
  rcases he with rfl | rfl
  · exact h1 base left right d m lp rp hl lr smaller dpos mpos hB hQ sq odd many cond
  · exact h2 base left right d m lp rp hl lr smaller dpos mpos (by rw [hB]; ring)
      (by linear_combination hQ) sq odd many cond

end OMA.R_mse_2615963_R3_H2_R2_H2_R1
