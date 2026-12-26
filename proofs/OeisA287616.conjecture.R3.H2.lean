import OMAReductions.R_OeisA287616_conjecture_R3
import Mathlib

/-! Binary norms for Sun’s conjecture. Adapted from the merged primitive seed R1.H1,
@gabriellignelli’s parity proof R1.H2.R1.H1 and @jmillertasirio’s R1.H2.R1.H2.
The orbit checker uses indexed periods and weights and sparse mask increments.
The final inverse rotation gives a binary norm outside the exceptional sector. -/
/-!
Primitive seeds for A287616 via the mate form. The two explicit integral
transfers are from Cao, Guo, Qiu, Feng and Gao, arXiv:2606.26035, Section 3.3.
The hypotheses are primitive representation by one of the two genus classes
and escape from the exceptional residue class of the mate.
-/

namespace OMA.R_OeisA287616_conjecture_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ,
    (∃ u v w : ℤ,
      15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 ∧
        Int.gcd u (Int.gcd v w) = 1) ∨
    (∃ x y z : ℤ,
      2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 23 ∧
        Int.gcd x (Int.gcd y z) = 1)

def H2 : Prop :=
  ∀ (n : ℕ) (x y z : ℤ),
    2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 23 →
    Int.gcd x (Int.gcd y z) = 1 →
    (3 : ℤ) ∣ y → (3 : ℤ) ∣ z →
    ∃ x' y' z' : ℤ,
      2 * x' ^ 2 - 2 * x' * y' + 8 * y' ^ 2 + 15 * z' ^ 2 = 120 * (n : ℤ) + 23 ∧
        Int.gcd x' (Int.gcd y' z') = 1 ∧ ¬ ((3 : ℤ) ∣ y' ∧ (3 : ℤ) ∣ z')

theorem mate_not_dvd_add {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 23) :
    ¬ (3 : ℤ) ∣ x + y := by
  rintro ⟨k, hk⟩
  have hnorm : 2 * (120 * (n : ℤ) + 23) =
      (x + y) ^ 2 + 3 * ((x - y) ^ 2 + 4 * y ^ 2 + 10 * z ^ 2) := by
    rw [← h]
    ring
  rw [hk] at hnorm
  have hdiv : (3 : ℤ) ∣ 2 * (120 * (n : ℤ) + 23) :=
    ⟨3 * k ^ 2 + (x - y) ^ 2 + 4 * y ^ 2 + 10 * z ^ 2, by rw [hnorm]; ring⟩
  omega

theorem primitive_of_inverse {x y z u v w : ℤ}
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hnot : ¬ ((3 : ℤ) ∣ u ∧ (3 : ℤ) ∣ v ∧ (3 : ℤ) ∣ w))
    (hinverse : ∀ d : ℤ, d ∣ u → d ∣ v → d ∣ w → d ∣ 3 * x ∧ d ∣ 3 * y ∧ d ∣ 3 * z) :
    Int.gcd u (Int.gcd v w) = 1 := by
  let d := Int.gcd u (Int.gcd v w)
  have hu : (d : ℤ) ∣ u := Int.gcd_dvd_left _ _
  have hvw : (d : ℤ) ∣ (Int.gcd v w : ℤ) := Int.gcd_dvd_right _ _
  have hv : (d : ℤ) ∣ v := dvd_trans hvw (Int.gcd_dvd_left _ _)
  have hw : (d : ℤ) ∣ w := dvd_trans hvw (Int.gcd_dvd_right _ _)
  obtain ⟨hx, hy, hz⟩ := hinverse d hu hv hw
  have hd := Int.dvd_gcd hx (Int.dvd_coe_gcd hy hz)
  rw [Int.gcd_mul_left] at hd
  change d ∣ Int.gcd (3 * x) ((3 * Int.gcd y z : ℕ) : ℤ) at hd
  rw [Int.natCast_mul] at hd
  change d ∣ Int.gcd (3 * x) (3 * (Int.gcd y z : ℤ)) at hd
  rw [Int.gcd_mul_left, hprim] at hd
  have hd3 : d ∣ 3 := by simpa using hd
  change d = 1
  rcases (Nat.dvd_prime (by decide : Nat.Prime 3)).mp hd3 with hone | hthree
  · exact hone
  · rw [hthree] at hu hv hw
    exact (hnot ⟨hu, hv, hw⟩).elim

private theorem norm_not_dvd_middle {n : ℕ} {u v w : ℤ}
    (h : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23) :
    ¬ (3 : ℤ) ∣ v := by
  rintro ⟨k, rfl⟩
  have hdiv : (3 : ℤ) ∣ 120 * (n : ℤ) + 23 :=
    ⟨5 * u ^ 2 + 15 * k ^ 2 + w ^ 2, by rw [← h]; ring⟩
  omega

private theorem transfer_first {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 23)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hdiv : (3 : ℤ) ∣ x + z) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  obtain ⟨s, hs⟩ := hdiv
  have hx : x = 3 * s - z := by omega
  let u := -s
  let v := -y + z
  let w := s - 2 * z - y
  have hnorm : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 := by
    rw [← h, hx]
    dsimp [u, v, w]
    ring
  refine ⟨u, v, w, hnorm, primitive_of_inverse hprim
    (fun hthree => norm_not_dvd_middle hnorm hthree.2.1) ?_⟩
  have hix : 3 * x = -8 * u - v + w := by dsimp [u, v, w]; omega
  have hiy : 3 * y = -u - 2 * v - w := by dsimp [u, v, w]; omega
  have hiz : 3 * z = -u + v - w := by dsimp [u, v, w]; omega
  rintro d ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨⟨-8 * a - b + c, ?_⟩, ⟨-a - 2 * b - c, ?_⟩, ⟨-a + b - c, ?_⟩⟩
  · rw [hix, ha, hb, hc]; ring
  · rw [hiy, ha, hb, hc]; ring
  · rw [hiz, ha, hb, hc]; ring

private theorem transfer_second {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 23)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hdiv : (3 : ℤ) ∣ x - y - z) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  obtain ⟨s, hs⟩ := hdiv
  have hx : x = 3 * s + y + z := by omega
  let u := s
  let v := y - z
  let w := s + y + 2 * z
  have hnorm : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 := by
    rw [← h, hx]
    dsimp [u, v, w]
    ring
  refine ⟨u, v, w, hnorm, primitive_of_inverse hprim
    (fun hthree => norm_not_dvd_middle hnorm hthree.2.1) ?_⟩
  have hix : 3 * x = 7 * u + v + 2 * w := by dsimp [u, v, w]; omega
  have hiy : 3 * y = w - u + 2 * v := by dsimp [u, v, w]; omega
  have hiz : 3 * z = w - u - v := by dsimp [u, v, w]; omega
  rintro d ⟨a, ha⟩ ⟨b, hb⟩ ⟨c, hc⟩
  refine ⟨⟨7 * a + b + 2 * c, ?_⟩, ⟨c - a + 2 * b, ?_⟩, ⟨c - a - b, ?_⟩⟩
  · rw [hix, ha, hb, hc]; ring
  · rw [hiy, ha, hb, hc]; ring
  · rw [hiz, ha, hb, hc]; ring

private theorem transfer_mate {n : ℕ} {x y z : ℤ}
    (h : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = 120 * (n : ℤ) + 23)
    (hprim : Int.gcd x (Int.gcd y z) = 1)
    (hgood : ¬ ((3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z)) :
    ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
  have hxy := mate_not_dvd_add h
  have hchoice : ((3 : ℤ) ∣ x + z) ∨ ((3 : ℤ) ∣ x + -z) ∨
      ((3 : ℤ) ∣ x - y - z) ∨ ((3 : ℤ) ∣ x - y - -z) := by
    have rx : x % 3 = 0 ∨ x % 3 = 1 ∨ x % 3 = 2 := by omega
    have ry : y % 3 = 0 ∨ y % 3 = 1 ∨ y % 3 = 2 := by omega
    have rz : z % 3 = 0 ∨ z % 3 = 1 ∨ z % 3 = 2 := by omega
    rcases rx with hx | hx | hx <;> rcases ry with hy | hy | hy <;>
      rcases rz with hz | hz | hz <;> omega
  have hneg : 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * (-z) ^ 2 =
      120 * (n : ℤ) + 23 := by simpa only [neg_sq] using h
  have hpneg : Int.gcd x (Int.gcd y (-z)) = 1 := by simpa only [Int.gcd_neg] using hprim
  rcases hchoice with hfirst | hfirstneg | hsecond | hsecondneg
  · exact transfer_first h hprim hfirst
  · exact transfer_first hneg hpneg hfirstneg
  · exact transfer_second h hprim hsecond
  · exact transfer_second hneg hpneg hsecondneg

theorem main : H1 → H2 → ∀ n : ℕ, ∃ u v w : ℕ, 15*u^2 + 5*v^2 + 3*w^2 = 120*n+23 ∧ u.gcd (v.gcd w) = 1 := by
  intro hgenus hescape n
  have hint : ∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * (n : ℤ) + 23 ∧
      Int.gcd u (Int.gcd v w) = 1 := by
    rcases hgenus n with hdiag | hmate
    · exact hdiag
    · obtain ⟨x, y, z, hnorm, hprim⟩ := hmate
      by_cases hbad : (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z
      · obtain ⟨x', y', z', hnorm', hprim', hgood⟩ := hescape n x y z hnorm hprim hbad.1 hbad.2
        exact transfer_mate hnorm' hprim' hgood
      · exact transfer_mate hnorm hprim hbad
  obtain ⟨u, v, w, hnorm, hprim⟩ := hint
  refine ⟨u.natAbs, v.natAbs, w.natAbs, ?_, ?_⟩
  · have habs (a : ℤ) : (a.natAbs : ℤ) ^ 2 = a ^ 2 := by simp
    have hnat : 15 * (u.natAbs : ℤ) ^ 2 + 5 * (v.natAbs : ℤ) ^ 2 +
        3 * (w.natAbs : ℤ) ^ 2 = 120 * (n : ℤ) + 23 := by
      simpa only [habs] using hnorm
    exact_mod_cast hnat
  · simpa only [Int.gcd_eq_natAbs_gcd_natAbs, Int.natAbs_natCast] using hprim

end OMA.R_OeisA287616_conjecture_R1_H1_R1

-- `H1`, carried verbatim from `proofs/OeisA287616.conjecture.R1.H1.R1.H1.lean`.
namespace LegendreLatticeArithmetic

open Matrix

private theorem square_ratio_lift (n : ℕ) (u v : ZMod n)
    (hu : IsUnit u) (h : IsSquare (u * v)) : ∃ r : ℤ, u * (r : ZMod n) ^ 2 = v := by
  obtain ⟨U, rfl⟩ := hu
  obtain ⟨w, hw⟩ := h.exists_sq
  obtain ⟨r, hr⟩ := ZMod.intCast_surjective (w * (↑U⁻¹ : ZMod n))
  refine ⟨r, ?_⟩
  rw [hr]
  calc
    (↑U : ZMod n) * (w * (↑U⁻¹ : ZMod n)) ^ 2 =
      (↑U * (↑U⁻¹ : ZMod n)) * (↑U⁻¹ * w ^ 2) := by ring
    _ = v := by rw [Units.mul_inv, one_mul, ← hw, ← mul_assoc, Units.inv_mul, one_mul]

theorem congruence_matrix (a b c : ℕ)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (ha : IsSquare ((b : ZMod a) * (c : ZMod a)))
    (hb : IsSquare ((a : ZMod b) * (c : ZMod b)))
    (hc : IsSquare (-(a : ZMod c) * (b : ZMod c))) :
    ∃ T : Matrix (Fin 3) (Fin 3) ℤ, T.det = (a : ℤ) * b * c ∧
      ∀ v : Fin 3 → ℤ, let w := T *ᵥ v
        (a : ℤ) * b * c ∣ (a : ℤ) * (w 0) ^ 2 + b * (w 1) ^ 2 - c * (w 2) ^ 2 := by
  obtain ⟨r, hr⟩ := square_ratio_lift a (b : ZMod a) (c : ZMod a)
    ((ZMod.isUnit_iff_coprime _ _).mpr hab.symm) ha
  obtain ⟨s, hs⟩ := square_ratio_lift b (a : ZMod b) (c : ZMod b)
    ((ZMod.isUnit_iff_coprime _ _).mpr hab) hb
  obtain ⟨t, ht⟩ := square_ratio_lift c (a : ZMod c) (-(b : ZMod c))
    ((ZMod.isUnit_iff_coprime _ _).mpr hac) (by simpa only [neg_mul, mul_neg] using hc)
  let U := ZMod.unitOfCoprime b hbc
  have hU : (U : ZMod c) = (b : ZMod c) := ZMod.coe_unitOfCoprime _ _
  obtain ⟨j, hj⟩ := ZMod.intCast_surjective ((↑U⁻¹ : ZMod c) * ((t : ZMod c) * (a : ZMod c)))
  obtain ⟨k, hk⟩ := ZMod.intCast_surjective ((↑U⁻¹ : ZMod c) * ((t : ZMod c) * (r : ZMod c) - (s : ZMod c)))
  have hj' : (b : ZMod c) * (j : ZMod c) = (t : ZMod c) * (a : ZMod c) := by
    rw [hj, ← hU, ← mul_assoc, Units.mul_inv, one_mul]
  have hk' : (b : ZMod c) * (k : ZMod c) = (t : ZMod c) * (r : ZMod c) - (s : ZMod c) := by
    rw [hk, ← hU, ← mul_assoc, Units.mul_inv, one_mul]
  let T : Matrix (Fin 3) (Fin 3) ℤ :=
    !![(b : ℤ) * c, (b : ℤ) * j, s + (b : ℤ) * k;
       0, (a : ℤ), r;
       0, 0, 1]
  refine ⟨T, ?_, ?_⟩
  · rw [Matrix.det_fin_three]
    simp [T]
    ring
  intro v
  let x := (b : ℤ) * c * v 0 + (b : ℤ) * j * v 1 + (s + (b : ℤ) * k) * v 2
  let y := (a : ℤ) * v 1 + r * v 2
  let z := v 2
  have hX : (T *ᵥ v) 0 = x := by simp [T, x, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hY : (T *ᵥ v) 1 = y := by simp [T, y, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hZ : (T *ᵥ v) 2 = z := by simp [T, z, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  let Q := (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2
  have hA : (a : ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hy : (y : ZMod a) = (r : ZMod a) * (z : ZMod a) := by
      simp [y, z]
    push_cast [Q]
    rw [ZMod.natCast_self, zero_mul, zero_add, hy, mul_pow, ← mul_assoc, hr, sub_self]
  have hB : (b : ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hx : (x : ZMod b) = (s : ZMod b) * (z : ZMod b) := by
      simp [x, z]
    push_cast [Q]
    rw [ZMod.natCast_self, zero_mul, add_zero, hx, mul_pow, ← mul_assoc, hs, sub_self]
  have hC : (c : ℤ) ∣ Q := by
    apply (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
    have hx : (x : ZMod c) = (t : ZMod c) * (y : ZMod c) := by
      simp only [x, y, Int.cast_add, Int.cast_mul, Int.cast_natCast, ZMod.natCast_self, mul_zero,
        zero_mul, zero_add, hj', hk']
      ring
    push_cast [Q]
    rw [ZMod.natCast_self, zero_mul, sub_zero, hx, mul_pow, ← mul_assoc, ht]
    ring
  have hAB : IsCoprime (a : ℤ) b := by exact_mod_cast hab
  have hAC : IsCoprime (a : ℤ) c := by exact_mod_cast hac
  have hBC : IsCoprime (b : ℤ) c := by exact_mod_cast hbc
  dsimp
  rw [hX, hY, hZ]
  exact (hAC.mul_left hBC).mul_dvd (hAB.mul_dvd hA hB) hC

theorem norm_descent {a b c x y z : ℚ} (ha : 0 < a) (hb : 0 < b)
    (h : a * x ^ 2 + b * y ^ 2 - c * z ^ 2 = a * b * c) :
    ∃ u v : ℚ, a * u ^ 2 + b * v ^ 2 = c := by
  let D := z ^ 2 + a * b
  have hD : 0 < D := by dsimp [D]; positivity
  let u := (x * z + b * y) / D
  let v := (y * z - a * x) / D
  have hn : a * (x * z + b * y) ^ 2 + b * (y * z - a * x) ^ 2 =
      (a * x ^ 2 + b * y ^ 2) * D := by dsimp [D]; ring
  have hc : a * x ^ 2 + b * y ^ 2 = c * D := by
    dsimp [D]
    linear_combination h
  refine ⟨u, v, ?_⟩
  dsimp [u, v]
  rw [div_pow, div_pow, ← mul_div_assoc, ← mul_div_assoc, ← add_div, hn, hc, mul_assoc, ← pow_two,
    mul_div_cancel_right₀ _ (pow_ne_zero _ hD.ne')]




theorem box_descent {a b c : ℕ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hsq : Squarefree (a * b)) (hgt : 1 < a * b)
    (x y z : ℤ) (hn : x ≠ 0 ∨ y ≠ 0 ∨ z ≠ 0)
    (hx : x ^ 2 ≤ (b : ℤ) * c) (hy : y ^ 2 ≤ (a : ℤ) * c) (hz : z ^ 2 ≤ (a : ℤ) * b)
    (hdvd : (a : ℤ) * b * c ∣ (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2) :
    ∃ u v : ℚ, (a : ℚ) * u ^ 2 + b * v ^ 2 = c := by
  let D : ℤ := (a : ℤ) * b * c
  let Q : ℤ := (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2
  have hD : 0 < D := by dsimp [D]; positivity
  have hax : 0 ≤ (a : ℤ) * x ^ 2 := by positivity
  have hby : 0 ≤ (b : ℤ) * y ^ 2 := by positivity
  have hcz : 0 ≤ (c : ℤ) * z ^ 2 := by positivity
  have hAx : (a : ℤ) * x ^ 2 ≤ D := by
    dsimp [D]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left hx (by positivity)
  have hBy : (b : ℤ) * y ^ 2 ≤ D := by
    dsimp [D]
    rw [mul_comm (a : ℤ), mul_assoc]
    exact mul_le_mul_of_nonneg_left hy (by positivity)
  have hCz : (c : ℤ) * z ^ 2 ≤ D := by
    dsimp [D]
    rw [mul_comm _ (c : ℤ)]
    exact mul_le_mul_of_nonneg_left hz (by positivity)
  obtain ⟨k, hk⟩ : D ∣ Q := hdvd
  have hlow : -D ≤ Q := by dsimp [Q]; linarith
  have hupp : Q ≤ 2 * D := by dsimp [Q]; linarith
  have hklo : -1 ≤ k := by
    by_contra h
    have hh : D * k < D * (-1) := mul_lt_mul_of_pos_left (lt_of_not_ge h) hD
    rw [← hk] at hh
    linarith
  have hkhi : k ≤ 2 := by
    by_contra h
    have hh : D * 2 < D * k := mul_lt_mul_of_pos_left (lt_of_not_ge h) hD
    rw [← hk] at hh
    linarith
  interval_cases k
  · have hcz' : (c : ℤ) * z ^ 2 = D := by dsimp [Q] at hk; linarith
    have hz' : z ^ 2 = (a : ℤ) * b := by
      apply mul_left_cancel₀ (show (c : ℤ) ≠ 0 by positivity)
      simpa only [D, mul_comm (c : ℤ)] using hcz'
    have hab : z.natAbs ^ 2 = a * b := by
      have he := congrArg Int.natAbs hz'
      simpa only [Int.natAbs_pow, Int.natAbs_mul, Int.natAbs_natCast] using he
    have hu : IsUnit z.natAbs := hsq z.natAbs (by rw [← hab, pow_two])
    have hunit := Nat.isUnit_iff.mp hu
    rw [hunit, one_pow] at hab
    omega
  · have hzero : (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2 = 0 := by
      simpa only [mul_zero] using hk
    have hzn : z ≠ 0 := by
      intro h
      rw [h] at hzero hcz
      have hAx' : (a : ℤ) * x ^ 2 = 0 := by nlinarith
      have hBy' : (b : ℤ) * y ^ 2 = 0 := by nlinarith
      have hx' : x = 0 := by
        have hh := (mul_eq_zero.mp hAx').resolve_left (by positivity : (a : ℤ) ≠ 0)
        simpa using hh
      have hy' : y = 0 := by
        have hh := (mul_eq_zero.mp hBy').resolve_left (by positivity : (b : ℤ) ≠ 0)
        simpa using hh
      exact hn.elim (fun h => h hx') (fun h' => h'.elim (fun h => h hy') (fun hh => hh h))
    have hq : (a : ℚ) * (x : ℚ) ^ 2 + b * (y : ℚ) ^ 2 - c * (z : ℚ) ^ 2 = 0 := by
      exact_mod_cast hzero
    refine ⟨(x : ℚ) / z, (y : ℚ) / z, ?_⟩
    field_simp
    · linarith
  · have hq : (a : ℚ) * (x : ℚ) ^ 2 + b * (y : ℚ) ^ 2 - c * (z : ℚ) ^ 2 = (a : ℚ) * b * c := by
      have he : (a : ℤ) * x ^ 2 + b * y ^ 2 - c * z ^ 2 = (a : ℤ) * b * c := by simpa [D, Q] using hk
      exact_mod_cast he
    exact norm_descent (by positivity) (by positivity) hq
  · have hax' : (a : ℤ) * x ^ 2 = D := by dsimp [Q] at hk; linarith
    have hbc : x ^ 2 = (b : ℤ) * c := by
      apply mul_left_cancel₀ (show (a : ℤ) ≠ 0 by positivity)
      simpa only [D, mul_assoc] using hax'
    have hq : (x : ℚ) ^ 2 = (b : ℚ) * c := by exact_mod_cast hbc
    refine ⟨0, (x : ℚ) / b, ?_⟩
    rw [zero_pow (by decide : 2 ≠ 0), mul_zero, zero_add, div_pow, hq, pow_two]
    field_simp


end LegendreLatticeArithmetic

namespace LegendreMinkowskiBox

open Matrix MeasureTheory Set
open scoped ENNReal

theorem exists_integer_point_in_box (T : Matrix (Fin 3) (Fin 3) ℤ) (hT : T.det ≠ 0)
    (R : Fin 3 → ℝ) (hR : ∀ i, 0 ≤ R i) (hsize : |(T.det : ℝ)| ≤ ∏ i, R i) :
    ∃ v : Fin 3 → ℤ, T *ᵥ v ≠ 0 ∧ ∀ i, |((T *ᵥ v) i : ℝ)| ≤ R i := by
  classical
  let M := T.map (Int.castRingHom ℝ)
  have hdet : M.det = (T.det : ℝ) := (Int.castRingHom ℝ).map_det T |>.symm
  have hM : M.det ≠ 0 := by rw [hdet]; exact_mod_cast hT
  let e : (Fin 3 → ℝ) ≃ₗ[ℝ] (Fin 3 → ℝ) :=
    M.toLinearEquiv' (Matrix.invertibleOfIsUnitDet M (isUnit_iff_ne_zero.mpr hM))
  let b := (Pi.basisFun ℝ (Fin 3)).map e
  have he (u : Fin 3 → ℝ) : e u = M *ᵥ u := rfl
  have hb : Matrix.of (b : Fin 3 → Fin 3 → ℝ) = Mᵀ := by
    ext i j
    change e ((Pi.basisFun ℝ (Fin 3)) i) j = M j i
    rw [he, Pi.basisFun_apply]
    change (M *ᵥ Pi.single i 1) j = M j i
    rw [Matrix.mulVec_single_one]
    rfl
  let L := Submodule.span ℤ (Set.range b)
  let B : Set (Fin 3 → ℝ) := Set.Icc (-R) R
  have hsym : ∀ x ∈ B, -x ∈ B := by
    intro x hx
    exact ⟨fun i => neg_le_neg (hx.2 i), fun i => by simpa using neg_le_neg (hx.1 i)⟩
  have hconv : Convex ℝ B := convex_Icc _ _
  have hcompact : IsCompact B := isCompact_Icc
  have hvol : volume (ZSpan.fundamentalDomain b) * 2 ^ Module.finrank ℝ (Fin 3 → ℝ)
      ≤ volume B := by
    rw [ZSpan.volume_fundamentalDomain, hb, Matrix.det_transpose, hdet]
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin]
    change ENNReal.ofReal |(T.det : ℝ)| * (2 : ℝ≥0∞) ^ 3 ≤ volume (Set.Icc (-R) R)
    rw [Real.volume_Icc_pi]
    simp only [Fin.prod_univ_three, Pi.neg_apply, sub_neg_eq_add, ← two_mul]
    have r0 : 0 ≤ 2 * R 0 := mul_nonneg (by norm_num) (hR 0)
    have r1 : 0 ≤ 2 * R 1 := mul_nonneg (by norm_num) (hR 1)
    rw [← ENNReal.ofReal_mul r0, ← ENNReal.ofReal_mul (mul_nonneg r0 r1)]
    have hprod : |(T.det : ℝ)| ≤ R 0 * R 1 * R 2 := by
      simpa only [Fin.prod_univ_three, mul_assoc] using hsize
    rw [show (2 : ℝ≥0∞) ^ 3 = ENNReal.ofReal (2 ^ 3 : ℝ) by norm_num,
      ← ENNReal.ofReal_mul (abs_nonneg _)]
    apply ENNReal.ofReal_le_ofReal
    nlinarith
  let : Countable (Submodule.span ℤ (Set.range b)).toAddSubgroup := by
    apply Function.Injective.countable (f :=
      fun (x : (Submodule.span ℤ (Set.range b)).toAddSubgroup) (i : Fin 3) =>
        ⌊b.repr (x : Fin 3 → ℝ) i⌋)
    intro x y hxy
    apply Subtype.ext
    have hx' := ZSpan.floor_eq_self_of_mem b (x : Fin 3 → ℝ) x.property
    have hy' := ZSpan.floor_eq_self_of_mem b (y : Fin 3 → ℝ) y.property
    rw [← hx', ← hy']
    apply b.ext_elem
    intro i
    rw [ZSpan.repr_floor_apply, ZSpan.repr_floor_apply]
    exact congrArg (fun n : ℤ => (n : ℝ)) (congrFun hxy i)
  obtain ⟨x, hx, hxB⟩ := exists_ne_zero_mem_lattice_of_measure_mul_two_pow_le_measure
    (ZSpan.isAddFundamentalDomain' b volume) hsym hconv hcompact hvol
  have hxL : (x : Fin 3 → ℝ) ∈ L := x.property
  obtain ⟨v, hv⟩ := Classical.axiomOfChoice ((b.mem_span_iff_repr_mem ℤ _).mp hxL)
  have hr : e (fun i => (v i : ℝ)) = (x : Fin 3 → ℝ) := by
    apply b.ext_elem
    intro i
    change b.repr (e (fun i => (v i : ℝ))) i = _
    rw [Module.Basis.map_repr]
    simpa [b] using hv i
  have hcast : (fun i => ((T *ᵥ v) i : ℝ)) = (x : Fin 3 → ℝ) := by
    funext i
    rw [he] at hr
    exact (RingHom.map_mulVec (Int.castRingHom ℝ) T v i).trans (congrFun hr i)
  refine ⟨v, ?_, fun i => ?_⟩
  · intro hz
    apply hx
    apply Subtype.coe_injective
    rw [hz] at hcast
    exact hcast.symm.trans (by funext i; simp)
  · rw [congrFun hcast i]
    exact abs_le.mpr ⟨hxB.1 i, hxB.2 i⟩


end LegendreMinkowskiBox

namespace LegendreMinkowskiAssembly

open Matrix LegendreLatticeArithmetic LegendreMinkowskiBox

theorem binary_representation_of_residues {a b c : ℕ}
    (ha : 0 < a) (hb : 0 < b) (hc : 0 < c)
    (hab : a.Coprime b) (hac : a.Coprime c) (hbc : b.Coprime c)
    (hsq : Squarefree (a * b)) (hgt : 1 < a * b)
    (h1 : IsSquare ((b : ZMod a) * (c : ZMod a)))
    (h2 : IsSquare ((a : ZMod b) * (c : ZMod b)))
    (h3 : IsSquare (-(a : ZMod c) * (b : ZMod c))) :
    ∃ u v : ℚ, (a : ℚ) * u ^ 2 + b * v ^ 2 = c := by
  obtain ⟨T, hT, hl⟩ := congruence_matrix a b c hab hac hbc h1 h2 h3
  let R : Fin 3 → ℝ := ![Real.sqrt ((b : ℝ) * c), Real.sqrt ((a : ℝ) * c), Real.sqrt ((a : ℝ) * b)]
  have hR (i : Fin 3) : 0 ≤ R i := by
    fin_cases i <;> apply Real.sqrt_nonneg
  have hp0 : R 0 ^ 2 = (b : ℝ) * c := Real.sq_sqrt (by positivity)
  have hp1 : R 1 ^ 2 = (a : ℝ) * c := Real.sq_sqrt (by positivity)
  have hp2 : R 2 ^ 2 = (a : ℝ) * b := Real.sq_sqrt (by positivity)
  have hT' : (T.det : ℝ) = (a : ℝ) * b * c := by exact_mod_cast hT
  have hsize : |(T.det : ℝ)| ≤ ∏ i, R i := by
    rw [hT', abs_of_nonneg (by positivity), Fin.prod_univ_three]
    apply ((sq_eq_sq₀ (mul_nonneg (mul_nonneg (hR 0) (hR 1)) (hR 2))
      (by positivity : 0 ≤ (a : ℝ) * b * c))).mp ?_ |>.ge
    rw [mul_pow, mul_pow, hp0, hp1, hp2]
    ring
  obtain ⟨v, hv, hw⟩ := exists_integer_point_in_box T (by rw [hT]; positivity) R hR hsize
  let w := T *ᵥ v
  have hn : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
    by_contra h
    push Not at h
    apply hv
    funext i
    fin_cases i
    · exact h.1
    · exact h.2.1
    · exact h.2.2
  have hs (i : Fin 3) : (w i : ℝ) ^ 2 ≤ R i ^ 2 := by
    rw [← sq_abs ((w i : ℝ))]
    exact (sq_le_sq₀ (abs_nonneg _) (hR i)).mpr (hw i)
  have h0 : (w 0) ^ 2 ≤ (b : ℤ) * c := by have h := hs 0; rw [hp0] at h; exact_mod_cast h
  have h1' : (w 1) ^ 2 ≤ (a : ℤ) * c := by have h := hs 1; rw [hp1] at h; exact_mod_cast h
  have h2' : (w 2) ^ 2 ≤ (a : ℤ) * b := by have h := hs 2; rw [hp2] at h; exact_mod_cast h
  exact box_descent ha hb hc hsq hgt (w 0) (w 1) (w 2) hn h0 h1' h2' (hl v)


end LegendreMinkowskiAssembly

namespace A287616RationalPrimes

open scoped NumberTheorySymbols

theorem square_cast_of_coprime {a b n : ℕ} (hab : a.Coprime b)
    (ha : IsSquare (n : ZMod a)) (hb : IsSquare (n : ZMod b)) :
    IsSquare (n : ZMod (a * b)) := by
  obtain ⟨x, hx⟩ := ha.exists_sq
  obtain ⟨y, hy⟩ := hb.exists_sq
  let f := ZMod.chineseRemainder hab
  refine (isSquare_iff_exists_sq _).mpr ⟨f.symm (x, y), f.injective ?_⟩
  rw [map_pow, RingEquiv.apply_symm_apply, map_natCast]
  exact Prod.ext hx hy

theorem prime_with_required_residue {m : ℕ} (hm : 0 < m)
    (hm12 : (12 : ℕ).Coprime m) (hm15 : (15 : ℕ).Coprime m) :
    ∃ p : ℕ, max 5 m < p ∧ p.Prime ∧ p % 12 = 1 ∧ (p : ZMod m) = -15 := by
  let : NeZero m := ⟨hm.ne'⟩
  let r := (-15 : ZMod m).val
  have hr : (r : ZMod m) = -15 := ZMod.natCast_zmod_val _
  let s := Nat.chineseRemainder hm12 1 r
  have hs12 : ((s : ℕ) : ZMod 12) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.1
  have hsm : ((s : ℕ) : ZMod m) = -15 :=
    ((ZMod.natCast_eq_natCast_iff _ _ _).mpr s.property.2).trans hr
  have hs12' : (s : ℕ).Coprime 12 := (ZMod.isUnit_iff_coprime _ _).mp (hs12 ▸ isUnit_one)
  have h15 : IsUnit (-(15 : ZMod m)) := ((ZMod.isUnit_iff_coprime 15 m).mpr hm15).neg
  have hsm' : (s : ℕ).Coprime m := (ZMod.isUnit_iff_coprime _ _).mp (hsm ▸ h15)
  obtain ⟨p, hp, hprime, hps⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (max 5 m) (q := 12 * m) (a := s)
      (by positivity) (hs12'.mul_right hsm')
  have hps' := (Nat.modEq_and_modEq_iff_modEq_mul hm12).mpr hps
  refine ⟨p, hp, hprime, ?_, ?_⟩
  · have hh := hps'.1.trans s.property.1
    exact hh
  · exact ((ZMod.natCast_eq_natCast_iff _ _ _).mpr hps'.2).trans hsm

theorem jacobi_neg_fifteen_of_progression (m : ℕ) (hm : m % 60 = 23 ∨ m % 60 = 47) :
    J((-15 : ℤ) | m) = 1 := by
  have hodd : Odd m := Nat.odd_iff.mpr (by omega)
  rw [jacobiSym.mod_right (-15) hodd]
  change J((-15 : ℤ) | m % 60) = 1
  rcases hm with hm | hm <;> rw [hm] <;> norm_num

theorem residue_three_mul_at_auxiliary_prime {p m : ℕ} [Fact p.Prime]
    (hm : m % 60 = 23 ∨ m % 60 = 47) (hp : p % 12 = 1) (hpm : (p : ZMod m) = -15) :
    IsSquare ((3 : ZMod p) * (m : ZMod p)) := by
  have hoddm : Odd m := Nat.odd_iff.mpr (by omega)
  have hoddp : Odd p := Nat.odd_iff.mpr (by omega)
  have hp4 : p % 4 = 1 := by omega
  have h3 : J((3 : ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right 3 hoddp]
    change J((3 : ℤ) | p % 12) = 1
    rw [hp]
    norm_num
  have hmod : ((p : ℤ) : ZMod m) = ((-15 : ℤ) : ZMod m) := by simpa using hpm
  have hx : (p : ℤ) % (m : ℤ) = -15 % (m : ℤ) :=
    (ZMod.intCast_eq_intCast_iff' _ _ _).mp hmod
  have hmp : J((m : ℤ) | p) = 1 := by
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' hoddm hp4, jacobiSym.mod_left' hx]
    exact jacobi_neg_fifteen_of_progression m hm
  have h3m : J(3 * (m : ℤ) | p) = 1 := by rw [jacobiSym.mul_left, h3, hmp, mul_one]
  simpa using ZMod.isSquare_of_jacobiSym_eq_one h3m

theorem residue_neg_three_at_auxiliary_prime {p : ℕ} [Fact p.Prime]
    (hp : p % 12 = 1) : IsSquare (-(3 : ZMod p)) := by
  have hoddp : Odd p := Nat.odd_iff.mpr (by omega)
  have hf : J((-3 : ℤ) | p) = 1 := by
    rw [jacobiSym.mod_right (-3) hoddp]
    change J((-3 : ℤ) | p % 12) = 1
    rw [hp]
    norm_num
  simpa using ZMod.isSquare_of_jacobiSym_eq_one hf


end A287616RationalPrimes

namespace A287616RationalProgression

open LegendreMinkowskiAssembly A287616RationalPrimes

private theorem residue_coprime (m n : ℕ) (h : (m % n).Coprime n) : n.Coprime m := by
  rw [Nat.Coprime, Nat.gcd_rec]
  exact h

theorem rational_rep_arithmetic_progression (m : ℕ) (hm : 0 < m)
    (hm60 : m % 60 = 23 ∨ m % 60 = 47) :
    ∃ a b c : ℚ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℚ) := by
  have hm12 : (12 : ℕ).Coprime m := residue_coprime m 12 (by
    rw [show m % 12 = 11 by omega]; decide)
  have hm15 : (15 : ℕ).Coprime m := residue_coprime m 15 (by
    have he : m % 15 = 8 ∨ m % 15 = 2 := by omega
    rcases he with h | h <;> rw [h] <;> decide)
  obtain ⟨p, hp, hprime, hp12, hpm⟩ := prime_with_required_residue hm hm12 hm15
  let : Fact p.Prime := ⟨hprime⟩
  have hp3 : (3 : ℕ).Coprime p := residue_coprime p 3 (by rw [show p % 3 = 1 by omega]; decide)
  have hp5 : (5 : ℕ).Coprime p := by
    apply (hprime.coprime_iff_not_dvd.mpr ?_).symm
    intro hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_left 5 m) hp)) (Nat.le_of_dvd (by decide) hh)
  have hmp : p.Coprime m := by
    apply hprime.coprime_iff_not_dvd.mpr
    intro hh
    exact (not_le_of_gt (lt_of_le_of_lt (le_max_right 5 m) hp)) (Nat.le_of_dvd hm hh)
  have hm3 : (3 : ℕ).Coprime m := residue_coprime m 3 (by rw [show m % 3 = 2 by omega]; decide)
  have hm5 : (5 : ℕ).Coprime m := residue_coprime m 5 (by
    have he : m % 5 = 3 ∨ m % 5 = 2 := by omega
    rcases he with h | h <;> rw [h] <;> decide)
  have cp3 : (p : ZMod 3) = 1 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    change p % 3 = 1
    omega)
  have cm3 : (m : ZMod 3) = 2 := (ZMod.natCast_eq_natCast_iff _ _ _).mpr (by
    change m % 3 = 2
    omega)
  obtain ⟨x, y, hxy⟩ := binary_representation_of_residues
    (a := 1) (b := 3) (c := p) (by decide) (by decide) hprime.pos
    (by decide) (Nat.coprime_one_left p) hp3 (by simpa using Nat.prime_three.squarefree) (by decide)
    (by exact ⟨0, Subsingleton.elim _ _⟩)
    (by rw [cp3, Nat.cast_one, one_mul]; exact IsSquare.one)
    (by simpa using residue_neg_three_at_auxiliary_prime hp12)
  have hsa : IsSquare (((5 * p : ℕ) : ZMod 3) * (m : ZMod 3)) := by
    rw [Nat.cast_mul, cp3, cm3, mul_one]
    exact ⟨1, by decide⟩
  have hsb5 : IsSquare (((3 * m : ℕ) : ZMod 5)) := by
    rw [Nat.cast_mul]
    have h : (m : ZMod 5) = 2 ∨ (m : ZMod 5) = 3 := by
      have hr : m % 5 = 2 ∨ m % 5 = 3 := by omega
      exact hr.elim (fun h => Or.inl ((ZMod.natCast_eq_natCast_iff m 2 5).mpr h))
        (fun h => Or.inr ((ZMod.natCast_eq_natCast_iff m 3 5).mpr h))
    rcases h with hh | hh
    · rw [hh]
      exact ⟨1, by decide⟩
    · rw [hh]
      exact ⟨2, by decide⟩
  have hsbp : IsSquare (((3 * m : ℕ) : ZMod p)) := by
    rw [Nat.cast_mul]
    exact residue_three_mul_at_auxiliary_prime hm60 hp12 hpm
  have hsb : IsSquare ((3 : ZMod (5 * p)) * (m : ZMod (5 * p))) := by
    change IsSquare (((3 : ℕ) : ZMod (5 * p)) * (m : ZMod (5 * p)))
    rw [← Nat.cast_mul]
    exact square_cast_of_coprime hp5 hsb5 hsbp
  have hsc : IsSquare (-(3 : ZMod m) * ((5 * p : ℕ) : ZMod m)) := by
    rw [Nat.cast_mul, hpm]
    exact ⟨-15, by ring⟩
  have hs5p : Squarefree (5 * p) :=
    (Nat.squarefree_mul hp5).mpr ⟨Nat.prime_five.squarefree, hprime.squarefree⟩
  have hcop : (3 : ℕ).Coprime (5 * p) := (by decide : Nat.Coprime 3 5).mul_right hp3
  have hsq3 : Squarefree (3 * (5 * p)) :=
    (Nat.squarefree_mul hcop).mpr ⟨Nat.prime_three.squarefree, hs5p⟩
  have hlt : 1 < 3 * (5 * p) := by nlinarith [hprime.pos]
  obtain ⟨c, t, hct⟩ := binary_representation_of_residues
    (a := 3) (b := 5 * p) (c := m) (by decide) (Nat.mul_pos (by decide) hprime.pos) hm
    hcop hm3 (hm5.mul_left hmp) hsq3 hlt hsa hsb hsc
  push_cast at hct hxy
  refine ⟨y * t, x * t, c, ?_⟩
  linear_combination 5 * t ^ 2 * hxy + hct

theorem rational_rep_120n_add_23 (n : ℕ) :
    ∃ a b c : ℚ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * n + 23 := by
  obtain ⟨a, b, c, h⟩ := rational_rep_arithmetic_progression (120 * n + 23)
    (by omega) (Or.inl (by omega))
  exact ⟨a, b, c, by exact_mod_cast h⟩


end A287616RationalProgression


namespace FiniteLatticePatching

open Finset

theorem exists_vector_with_residues {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : Pairwise fun i j => (q i).Coprime (q j)) (v : (i : ι) → ι' → ZMod (q i)) :
    ∃ w : ι' → ℤ, ∀ i j, (w j : ZMod (q i)) = v i j := by
  classical
  let M (i : ι) := ∏ k ∈ univ.erase i, q k
  have hC (i : ι) : (M i).Coprime (q i) := by
    exact Nat.Coprime.prod_left fun k hk => hq (ne_of_mem_erase hk)
  let u (i : ι) : (ZMod (q i))ˣ := ZMod.unitOfCoprime (M i) (hC i)
  let w (i : ι) (j : ι') : ℤ := (M i : ℤ) * ZMod.cast ((↑((u i)⁻¹) : ZMod (q i)) * v i j)
  have hd (i j) : (w i j : ZMod (q i)) = v i j := by
    simp only [w, Int.cast_mul, Int.cast_natCast, ZMod.intCast_zmod_cast]
    rw [← ZMod.coe_unitOfCoprime (M i) (hC i), ← mul_assoc, ← Units.val_mul]
    change (↑(u i * (u i)⁻¹) : ZMod (q i)) * v i j = _
    simp
  have hoff (i k : ι) (j : ι') (hki : k ≠ i) : (w k j : ZMod (q i)) = 0 := by
    have hdiv : q i ∣ M k := dvd_prod_of_mem q (mem_erase.mpr ⟨hki.symm, mem_univ i⟩)
    simp only [w, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hdiv, zero_mul]
  refine ⟨fun j => ∑ i, w i j, ?_⟩
  intro i j
  change (Int.castRingHom (ZMod (q i))) (∑ k, w k j) = v i j
  rw [map_sum, sum_eq_single i]
  · exact hd i j
  · intro k _ hn
    exact hoff i k j hn
  · simp

theorem local_subgroup_projection {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (hq : Pairwise fun i j => (q i).Coprime (q j))
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (i : ι) (v : ι' → ZMod (q i))
    (hv : v ∈ L i) :
    ∃ w : ι' → ℤ, (∀ k, (fun j => (w j : ZMod (q k))) ∈ L k) ∧
      ∀ j, (w j : ZMod (q i)) = v j := by
  classical
  let a (k : ι) : L k := if h : i = k then h ▸ ⟨v,hv⟩ else 0
  obtain ⟨w,hw⟩ := exists_vector_with_residues q hq fun k => (a k).val
  refine ⟨w, fun k => ?_, fun j => ?_⟩
  · have h : (fun j => (w j : ZMod (q k))) = (a k).val := funext (hw k)
    rw [h]
    exact (a k).property
  · simpa [a] using hw i j

theorem local_subgroup_high_precision {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (i : ι) {r : ℕ}
    (hdiv : q i ∣ r) (hcop : ∀ k, k ≠ i → (q k).Coprime r) (v : ι' → ZMod r)
    (hv : (fun j => ZMod.castHom hdiv (ZMod (q i)) (v j)) ∈ L i) :
    ∃ w : ι' → ℤ, (∀ k, (fun j => (w j : ZMod (q k))) ∈ L k) ∧
      ∀ j, (w j : ZMod r) = v j := by
  classical
  let m := ∏ k ∈ univ.erase i, q k
  have hc : m.Coprime r := Nat.Coprime.prod_left fun k hk => hcop k (ne_of_mem_erase hk)
  let u : (ZMod r)ˣ := ZMod.unitOfCoprime m hc
  let w (j : ι') : ℤ := (m : ℤ) * ZMod.cast ((↑u⁻¹ : ZMod r) * v j)
  have hh (j : ι') : (w j : ZMod r) = v j := by
    simp only [w, Int.cast_mul, Int.cast_natCast, ZMod.intCast_zmod_cast]
    rw [← ZMod.coe_unitOfCoprime m hc, ← mul_assoc, ← Units.val_mul]
    change (↑(u * u⁻¹) : ZMod r) * v j = _
    simp
  refine ⟨w, ?_, hh⟩
  intro k
  by_cases he : k = i
  · subst k
    have heq (j : ι') : (w j : ZMod (q i)) = ZMod.castHom hdiv (ZMod (q i)) (v j) := by
      rw [← hh j, map_intCast]
    rwa [funext heq]
  · have hk : q k ∣ m := dvd_prod_of_mem q (mem_erase.mpr ⟨he, mem_univ k⟩)
    have hz : (fun j => (w j : ZMod (q k))) = 0 := by
      funext j
      simp only [w, Int.cast_mul, Int.cast_natCast, (ZMod.natCast_eq_zero_iff _ _).mpr hk,
        zero_mul, Pi.zero_apply]
    rw [hz]
    exact (L k).zero_mem

theorem local_subgroup_padic_approximation {ι ι' : Type*} [Fintype ι] {p : ℕ} [Fact p.Prime]
    (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (i : ι) (k : ℕ)
    (hdiv : q i ∣ p ^ k) (hcop : ∀ j, j ≠ i → (q j).Coprime (p ^ k)) (v : ι' → ℤ_[p])
    (hv : (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow k (v j))) ∈ L i) :
    ∃ w : ι' → ℤ, (∀ k, (fun j => (w j : ZMod (q k))) ∈ L k) ∧
      ∀ j, ‖(w j : ℤ_[p]) - v j‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
  obtain ⟨w, hw, hres⟩ := local_subgroup_high_precision q L i hdiv hcop
    (fun j => PadicInt.toZModPow k (v j)) hv
  refine ⟨w, hw, fun j => ?_⟩
  rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow, RingHom.mem_ker,
    map_sub, map_intCast, hres j, sub_self]

theorem local_subgroup_padic_closure {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i)))
    (i : ι) (d : ℕ) (hdiv : q i ∣ p ^ d) (hcop : ∀ k, k ≠ i → (q k).Coprime p)
    (v : ι' → ℤ_[p])
    (hv : (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j))) ∈ L i) :
    v ∈ closure {x : ι' → ℤ_[p] | ∃ w : ι' → ℤ,
      (∀ j, x j = (w j : ℤ_[p])) ∧ ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k} := by
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨n, hn⟩ := PadicInt.exists_pow_neg_lt p hε
  let k := max d n
  have hdk : d ≤ k := le_max_left _ _
  have hnk : n ≤ k := le_max_right _ _
  have hpk : q i ∣ p ^ k := hdiv.trans (pow_dvd_pow p hdk)
  have hcast (j : ι') :
      ZMod.castHom hpk (ZMod (q i)) (PadicInt.toZModPow k (v j)) =
      ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j)) := by
    have hcomp : (ZMod.castHom hdiv (ZMod (q i))).comp
        (ZMod.castHom (pow_dvd_pow p hdk) (ZMod (p ^ d))) =
        ZMod.castHom hpk (ZMod (q i)) := Subsingleton.elim _ _
    rw [← hcomp, RingHom.comp_apply]
    congr 1
    exact PadicInt.cast_toZModPow d k hdk (v j)
  obtain ⟨w,hw,hnorm⟩ := local_subgroup_padic_approximation q L i k hpk
    (fun j hj => (hcop j hj).pow_right k) v (by simpa only [hcast] using hv)
  let b (j : ι') : ℤ_[p] := w j
  refine ⟨b, ⟨w, fun _ => rfl, hw⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hbound : ‖b - v‖ ≤ (p : ℝ) ^ (-k : ℤ) :=
    (pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)).mpr hnorm
  have hp' : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have hpower : (p : ℝ) ^ (-k : ℤ) ≤ (p : ℝ) ^ (-n : ℤ) :=
    zpow_le_zpow_right₀ hp' (by exact_mod_cast (neg_le_neg (Int.ofNat_le.mpr hnk)))
  exact hbound.trans_lt (hpower.trans_lt hn)

theorem local_subgroup_padic_closure_iff {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i)))
    (i : ι) (d : ℕ) (hdiv : q i ∣ p ^ d) (hcop : ∀ k, k ≠ i → (q k).Coprime p)
    (v : ι' → ℤ_[p]) :
    v ∈ closure {x : ι' → ℤ_[p] | ∃ w : ι' → ℤ,
      (∀ j, x j = (w j : ℤ_[p])) ∧ ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k} ↔
    (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j))) ∈ L i := by
  constructor
  · intro hc
    have hp : (0 : ℝ) < p := by exact_mod_cast (Fact.out (p := p.Prime)).pos
    obtain ⟨b, ⟨w, hbw, hw⟩, hb⟩ := Metric.mem_closure_iff.mp hc _ (zpow_pos hp _)
    rw [dist_eq_norm] at hb
    have hval (j : ι') : (w j : ZMod (q i)) =
        ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j)) := by
      have hcoord : ‖v j - b j‖ ≤ (p : ℝ) ^ (-d : ℤ) :=
        (pi_norm_le_iff_of_nonneg (zpow_nonneg hp.le _)).mp hb.le j
      have hzero := (PadicInt.norm_le_pow_iff_mem_span_pow _ _).mp hcoord
      rw [← PadicInt.ker_toZModPow, RingHom.mem_ker, map_sub, sub_eq_zero, hbw j,
        map_intCast] at hzero
      rw [hzero, map_intCast]
    rw [← funext hval]
    exact hw i
  · exact local_subgroup_padic_closure q L i d hdiv hcop v

def patchSubmodule {ι ι' : Type*} (q : ι → ℕ)
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) : Submodule ℤ (ι' → ℤ) where
  carrier := {w | ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k}
  zero_mem' := by
    intro k
    have he : (fun j : ι' => ((0 : ι' → ℤ) j : ZMod (q k))) = 0 := by
      ext j
      exact Int.cast_zero
    rw [he]
    exact (L k).zero_mem
  add_mem' := by
    intro a b ha hb k
    have he : (fun j => ((a + b) j : ZMod (q k))) =
        (fun j => (a j : ZMod (q k))) + (fun j => (b j : ZMod (q k))) := by
      ext j
      exact Int.cast_add _ _
    rw [he]
    exact (L k).add_mem (ha k) (hb k)
  smul_mem' := by
    intro a b hb k
    have he : (fun j => ((a • b) j : ZMod (q k))) =
        a • (fun j => (b j : ZMod (q k))) := by
      ext j
      simp [zsmul_eq_mul]
    rw [he]
    exact (L k).zsmul_mem (hb k) a

theorem product_smul_mem_patch {ι ι' : Type*} [Fintype ι] (q : ι → ℕ)
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (w : ι' → ℤ) :
    ((∏ i, q i : ℕ) : ℤ) • w ∈ patchSubmodule q L := by
  classical
  intro k
  have hq : q k ∣ ∏ i, q i := Finset.dvd_prod_of_mem q (Finset.mem_univ k)
  have hz : ((∏ i, q i : ℕ) : ZMod (q k)) = 0 := by
    obtain ⟨b, hb⟩ := hq
    rw [hb, Nat.cast_mul, ZMod.natCast_self, zero_mul]
  have he : (fun j => (((((∏ i, q i : ℕ) : ℤ) • w) j : ℤ) : ZMod (q k))) = 0 := by
    ext j
    simp only [Pi.smul_apply, smul_eq_mul, Int.cast_mul, Int.cast_natCast, hz, zero_mul, Pi.zero_apply]
  rw [he]
  exact (L k).zero_mem

theorem dense_patch_at_coprime_prime {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (hq : Pairwise fun i j => (q i).Coprime (q j))
    (L : (i : ι) → AddSubgroup (ι' → ZMod (q i))) (hpq : ∀ i, (q i).Coprime p) :
    DenseRange (fun w : patchSubmodule q L => fun j => ((w : ι' → ℤ) j : ℤ_[p])) := by
  classical
  intro v
  apply Metric.mem_closure_iff.mpr
  intro ε hε
  obtain ⟨k, hk⟩ := PadicInt.exists_pow_neg_lt p hε
  let r : Option ι → ℕ
    | none => p ^ k
    | some i => q i
  have hr : Pairwise fun i j => (r i).Coprime (r j) := by
    intro i j hij
    cases i with
    | none =>
      cases j with
      | none => exact (hij rfl).elim
      | some j => exact ((hpq j).pow_right k).symm
    | some i =>
      cases j with
      | none => exact (hpq i).pow_right k
      | some j => exact hq (fun h => hij (congrArg some h))
  let a : (i : Option ι) → ι' → ZMod (r i)
    | none => fun j => PadicInt.toZModPow k (v j)
    | some _ => 0
  obtain ⟨w, hw⟩ := exists_vector_with_residues r hr a
  have hw₀ : w ∈ patchSubmodule q L := by
    intro i
    have hh : (fun j => (w j : ZMod (q i))) = 0 := funext (hw (some i))
    rw [hh]
    exact (L i).zero_mem
  let b (j : ι') : ℤ_[p] := w j
  refine ⟨b, ⟨⟨w, hw₀⟩, rfl⟩, ?_⟩
  rw [dist_comm, dist_eq_norm]
  have hnorm (j : ι') : ‖b j - v j‖ ≤ (p : ℝ) ^ (-k : ℤ) := by
    have hj : (w j : ZMod (p ^ k)) = PadicInt.toZModPow k (v j) := hw none j
    rw [PadicInt.norm_le_pow_iff_mem_span_pow, ← PadicInt.ker_toZModPow,
      RingHom.mem_ker, map_sub]
    change PadicInt.toZModPow k (w j) - PadicInt.toZModPow k (v j) = 0
    rw [map_intCast, hj, sub_self]
  exact ((pi_norm_le_iff_of_nonneg (zpow_nonneg (Nat.cast_nonneg p) _)).mpr hnorm).trans_lt hk

theorem closure_patch_at_index {ι ι' : Type*} [Fintype ι] [Fintype ι'] {p : ℕ}
    [Fact p.Prime] (q : ι → ℕ) (L : (i : ι) → AddSubgroup (ι' → ZMod (q i)))
    (i : ι) (d : ℕ) (hdiv : q i ∣ p ^ d) (hcop : ∀ k, k ≠ i → (q k).Coprime p) :
    closure (Set.range fun w : patchSubmodule q L => fun j => ((w : ι' → ℤ) j : ℤ_[p])) =
      {v | (fun j => ZMod.castHom hdiv (ZMod (q i)) (PadicInt.toZModPow d (v j))) ∈ L i} := by
  have he : (Set.range fun w : patchSubmodule q L => fun j => ((w : ι' → ℤ) j : ℤ_[p])) =
      {x : ι' → ℤ_[p] | ∃ w : ι' → ℤ,
        (∀ j, x j = (w j : ℤ_[p])) ∧ ∀ k, (fun j => (w j : ZMod (q k))) ∈ L k} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      exact ⟨w, fun _ => rfl, w.property⟩
    · rintro ⟨w, hw, hL⟩
      exact ⟨⟨w, hL⟩, (funext hw).symm⟩
  rw [he]
  ext v
  exact local_subgroup_padic_closure_iff q L i d hdiv hcop v

end FiniteLatticePatching


namespace PadicLatticeResidues

noncomputable def coordinateReduction {n : Type*} {p : ℕ} [Fact p.Prime] (k : ℕ) :
    (n → ℤ_[p]) →+ (n → ZMod (p ^ k)) where
  toFun v i := PadicInt.toZModPow k (v i)
  map_zero' := by ext i; exact map_zero (PadicInt.toZModPow k)
  map_add' x y := by ext i; exact map_add (PadicInt.toZModPow k) _ _

theorem mem_iff_residue_mem_image {n : Type*} {p : ℕ} [Fact p.Prime] (k : ℕ)
    (S : AddSubgroup (n → ℤ_[p]))
    (hS : ∀ w : n → ℤ_[p], (p : ℤ_[p]) ^ k • w ∈ S) (v : n → ℤ_[p]) :
    v ∈ S ↔ coordinateReduction k v ∈ S.map (coordinateReduction k) := by
  constructor
  · intro hv
    exact ⟨v, hv, rfl⟩
  · rintro ⟨u, hu, huv⟩
    have hdvd (i : n) : (p : ℤ_[p]) ^ k ∣ (v - u) i := by
      have h := congrFun huv i
      change PadicInt.toZModPow k (u i) = PadicInt.toZModPow k (v i) at h
      rw [← Ideal.mem_span_singleton, ← PadicInt.ker_toZModPow, RingHom.mem_ker]
      change PadicInt.toZModPow k (v i - u i) = 0
      rw [map_sub, h, sub_self]
    choose z hz using hdvd
    have heq : v - u = (p : ℤ_[p]) ^ k • z := funext hz
    have hsub : v - u ∈ S := heq.symm ▸ hS z
    simpa using S.add_mem hsub hu


end PadicLatticeResidues

namespace IntegralLatticeBasis

open Matrix

theorem exists_matrix_basis {d : ℕ} (S : Submodule ℤ (Fin d → ℤ))
    (q : ℤ) (hq : q ≠ 0) (hS : ∀ v : Fin d → ℤ, q • v ∈ S) :
    ∃ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 ∧
      (∀ v, v ∈ S ↔ ∃ z : Fin d → ℤ, B *ᵥ z = v) ∧
      ∃ C : Matrix (Fin d) (Fin d) ℤ, B * C = q • 1 := by
  classical
  let ιq : (Fin d → ℤ) →ₗ[ℤ] S :=
    (q • LinearMap.id).codRestrict S hS
  have hi : Function.Injective ιq := by
    intro x y h
    funext i
    apply mul_left_cancel₀ hq
    exact congrArg (fun v : S => (v : Fin d → ℤ) i) h
  have hle : Module.finrank ℤ (Fin d → ℤ) ≤ Module.finrank ℤ S :=
    LinearMap.finrank_le_finrank_of_injective hi
  have hrank : Module.finrank ℤ S = Module.finrank ℤ (Fin d → ℤ) :=
    le_antisymm (Submodule.finrank_le S) hle
  let b : Module.Basis (Fin d) ℤ S :=
    S.smithNormalFormBotBasis (Pi.basisFun ℤ (Fin d)) hrank
  let B : Matrix (Fin d) (Fin d) ℤ := fun i j => (b j : Fin d → ℤ) i
  have hmul (z : Fin d → ℤ) : B *ᵥ z = ((∑ j, z j • b j : S) : Fin d → ℤ) := by
    ext i
    simp only [Matrix.mulVec, dotProduct, B, Submodule.coe_sum, Finset.sum_apply,
      Submodule.coe_smul, Pi.smul_apply, smul_eq_mul]
    apply Finset.sum_congr rfl
    intro j _
    exact mul_comm _ _
  have hrange (v : Fin d → ℤ) : v ∈ S ↔ ∃ z : Fin d → ℤ, B *ᵥ z = v := by
    constructor
    · intro hv
      refine ⟨fun j => b.repr ⟨v, hv⟩ j, ?_⟩
      rw [hmul, b.sum_repr]
    · rintro ⟨z, rfl⟩
      rw [hmul]
      exact (∑ j, z j • b j : S).property
  have hex (j : Fin d) : ∃ z : Fin d → ℤ, B *ᵥ z = q • Pi.single j 1 :=
    (hrange _).mp (hS _)
  choose z hz using hex
  let C : Matrix (Fin d) (Fin d) ℤ := fun i j => z j i
  have hBC : B * C = q • 1 := by
    ext i j
    have h := congrFun (hz j) i
    rw [Matrix.mul_apply]
    simpa [Matrix.mulVec, dotProduct, B, C, Pi.single_apply,
      Matrix.one_apply] using h
  have hdet := congrArg Matrix.det hBC
  rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at hdet
  refine ⟨B, ?_, hrange, C, hBC⟩
  intro h
  rw [h, zero_mul] at hdet
  exact pow_ne_zero _ hq hdet.symm



theorem lift_general_linear {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (S : Subring K) (A : Matrix.GeneralLinearGroup n K)
    (hA : ∀ i j, (A : Matrix n n K) i j ∈ S)
    (hAi : ∀ i j, ((A⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j ∈ S) :
    ∃ U : Matrix.GeneralLinearGroup n S, (U : Matrix n n S).map S.subtype = A := by
  let B : Matrix n n S := fun i j => ⟨(A : Matrix n n K) i j, hA i j⟩
  let C : Matrix n n S := fun i j =>
    ⟨((A⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j, hAi i j⟩
  have hB : B.map S.subtype = (A : Matrix n n K) := rfl
  have hC : C.map S.subtype = ((A⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) := rfl
  have hBC : B * C = 1 := by
    apply Matrix.map_injective (f := S.subtype) Subtype.coe_injective
    change (B * C).map S.subtype = (1 : Matrix n n S).map S.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hB, hC]
    exact A.val_inv
  have hCB : C * B = 1 := by
    apply Matrix.map_injective (f := S.subtype) Subtype.coe_injective
    change (C * B).map S.subtype = (1 : Matrix n n S).map S.subtype
    rw [Matrix.map_mul, Matrix.map_one _ (map_zero _) (map_one _), hB, hC]
    exact A.inv_val
  exact ⟨⟨B, C, hBC, hCB⟩, hB⟩



def latticeRange {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (S : Subring K) (A : Matrix.GeneralLinearGroup n K) : Set (n → K) :=
  Set.range fun w : n → S => (A : Matrix n n K) *ᵥ (S.subtype ∘ w)

theorem quotient_of_equal_lattices {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    (S : Subring K) (A B : Matrix.GeneralLinearGroup n K)
    (hab : latticeRange S A = latticeRange S B) :
    ∃ U : Matrix.GeneralLinearGroup n S, (U : Matrix n n S).map S.subtype =
      ((B⁻¹ * A : Matrix.GeneralLinearGroup n K) : Matrix n n K) := by
  have hcols (P Q : Matrix.GeneralLinearGroup n K)
      (hPQ : latticeRange S P ⊆ latticeRange S Q) :
      ∀ i j, ((Q⁻¹ * P : Matrix.GeneralLinearGroup n K) : Matrix n n K) i j ∈ S := by
    intro i j
    have he : S.subtype ∘ (Pi.single j 1 : n → S) = (Pi.single j 1 : n → K) := by
      ext k
      by_cases hj : k = j <;> simp [hj]
    have hp : (P : Matrix n n K) *ᵥ (Pi.single j 1 : n → K) ∈ latticeRange S P := by
      refine ⟨Pi.single j 1, ?_⟩
      change (P : Matrix n n K) *ᵥ (S.subtype ∘ (Pi.single j 1 : n → S)) = _
      rw [he]
    obtain ⟨w, hw⟩ := hPQ hp
    change (Q : Matrix n n K) *ᵥ (S.subtype ∘ w) =
      (P : Matrix n n K) *ᵥ (Pi.single j 1 : n → K) at hw
    have hh := congrArg (fun z => ((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *ᵥ z) hw
    simp only [Matrix.mulVec_mulVec] at hh
    have hIQ : ((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *
        (Q : Matrix n n K) = 1 := Q.inv_val
    rw [hIQ, Matrix.one_mulVec] at hh
    have hi := congrFun hh i
    rw [Matrix.mulVec_single_one] at hi
    change S.subtype (w i) =
      (((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) * (P : Matrix n n K)) i j at hi
    change ((((Q⁻¹ : Matrix.GeneralLinearGroup n K) : Matrix n n K) *
      (P : Matrix n n K)) i j) ∈ S
    rw [← hi]
    exact (w i).property
  apply lift_general_linear S (B⁻¹ * A) (hcols A B hab.le)
  rw [_root_.mul_inv_rev, inv_inv]
  exact hcols B A hab.ge



theorem closed_latticeRange {n K : Type*} [Fintype n] [DecidableEq n] [CommRing K]
    [TopologicalSpace K] [IsTopologicalRing K]
    (S : Subring K) (hS : IsClosed (S : Set K)) (A : Matrix.GeneralLinearGroup n K) :
    IsClosed (latticeRange S A) := by
  let Ai : Matrix n n K := (↑(A⁻¹ : Matrix.GeneralLinearGroup n K))
  have hAiA : Ai * (A : Matrix n n K) = 1 := A.inv_val
  have hAAi : (A : Matrix n n K) * Ai = 1 := A.val_inv
  have he : latticeRange S A = {x | ∀ i, (Ai *ᵥ x) i ∈ S} := by
    ext x
    constructor
    · rintro ⟨w, rfl⟩
      change ∀ i, (Ai *ᵥ ((A : Matrix n n K) *ᵥ (S.subtype ∘ w))) i ∈ S
      rw [Matrix.mulVec_mulVec, hAiA, Matrix.one_mulVec]
      exact fun i => (w i).property
    · intro hx
      refine ⟨fun i => ⟨(Ai *ᵥ x) i, hx i⟩, ?_⟩
      change (A : Matrix n n K) *ᵥ (Ai *ᵥ x) = x
      rw [Matrix.mulVec_mulVec, hAAi, Matrix.one_mulVec]
  rw [he, show {x | ∀ i, (Ai *ᵥ x) i ∈ S} =
    ⋂ i, {x | (Ai *ᵥ x) i ∈ S} by ext x; simp]
  apply isClosed_iInter
  intro i
  apply hS.preimage
  simp only [Matrix.mulVec, dotProduct]
  fun_prop

theorem padic_latticeRange_eq_closure {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) :
    closure (Set.range fun w : n → ℤ =>
      (A : Matrix n n ℚ_[p]) *ᵥ (fun i => (w i : ℚ_[p]))) =
      latticeRange (PadicInt.subring p) A := by
  let f (w : n → ℤ_[p]) := (A : Matrix n n ℚ_[p]) *ᵥ (PadicInt.Coe.ringHom ∘ w)
  let g (w : n → ℤ) : n → ℤ_[p] := fun i => w i
  have hf : Continuous f := by
    apply continuous_pi
    intro i
    simp only [f, Matrix.mulVec, dotProduct, Function.comp_apply]
    have hc : Continuous (PadicInt.Coe.ringHom : ℤ_[p] → ℚ_[p]) := continuous_subtype_val
    fun_prop
  have hg : DenseRange g := DenseRange.piMap (fun _ => PadicInt.denseRange_intCast)
  have hr : Set.range f = latticeRange (PadicInt.subring p) A := rfl
  have hc : IsClosed (Set.range f) := by
    rw [hr]
    apply closed_latticeRange
    exact isClosed_le continuous_norm continuous_const
  change closure (Set.range (f ∘ g)) = latticeRange (PadicInt.subring p) A
  rw [← hr, Set.range_comp]
  exact le_antisymm (closure_minimal (Set.image_subset_range f _) hc)
    (hf.range_subset_closure_image_dense hg)



theorem global_basis_with_local_changes {d : ℕ} (S : Submodule ℤ (Fin d → ℤ))
    (q : ℤ) (hq : q ≠ 0) (hS : ∀ v : Fin d → ℤ, q • v ∈ S)
    (A : (p : ℕ) → [Fact p.Prime] → Matrix.GeneralLinearGroup (Fin d) ℚ_[p])
    (hA : ∀ (p : ℕ) [_hp : Fact p.Prime],
      closure (Set.range fun w : S => fun i => ((w : Fin d → ℤ) i : ℚ_[p])) =
        latticeRange (PadicInt.subring p) (A p)) :
    ∃ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 ∧
      (∀ v, v ∈ S ↔ ∃ z : Fin d → ℤ, B *ᵥ z = v) ∧
      (∀ (p : ℕ) [_hp : Fact p.Prime],
        ∃ U : Matrix.GeneralLinearGroup (Fin d) ℤ_[p],
          B.map (Int.castRingHom ℚ_[p]) = (A p : Matrix (Fin d) (Fin d) ℚ_[p]) *
            (U : Matrix (Fin d) (Fin d) ℤ_[p]).map PadicInt.Coe.ringHom) := by
  obtain ⟨B, hdet, hB, _⟩ := exists_matrix_basis S q hq hS
  refine ⟨B, hdet, hB, ?_⟩
  intro p hp
  let D := B.map (Int.castRingHom ℚ_[p])
  have hD : D.det ≠ 0 := by
    change (B.map fun x : ℤ => (x : ℚ_[p])).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hdet
  let G := Matrix.GeneralLinearGroup.mkOfDetNeZero D hD
  have hr : (Set.range fun w : Fin d → ℤ =>
      (G : Matrix (Fin d) (Fin d) ℚ_[p]) *ᵥ (fun i => (w i : ℚ_[p]))) =
      (Set.range fun w : S => fun i => ((w : Fin d → ℤ) i : ℚ_[p])) := by
    have hm (w : Fin d → ℤ) (i : Fin d) :
        ((G : Matrix (Fin d) (Fin d) ℚ_[p]) *ᵥ (fun j => (w j : ℚ_[p]))) i =
          ((B *ᵥ w) i : ℚ_[p]) := (RingHom.map_mulVec (Int.castRingHom ℚ_[p]) B w i).symm
    ext v
    constructor
    · rintro ⟨z, rfl⟩
      exact ⟨⟨B *ᵥ z, (hB _).mpr ⟨z, rfl⟩⟩, funext fun i => (hm z i).symm⟩
    · rintro ⟨w, rfl⟩
      obtain ⟨z, hz⟩ := (hB _).mp w.property
      exact ⟨z, funext fun i => (hm z i).trans (congrArg (fun v : Fin d → ℤ => (v i : ℚ_[p])) hz)⟩
  have heq : latticeRange (PadicInt.subring p) G = latticeRange (PadicInt.subring p) (A p) := by
    rw [← padic_latticeRange_eq_closure G, hr, hA p]
  obtain ⟨U, hU⟩ := quotient_of_equal_lattices _ G (A p) heq
  refine ⟨U, ?_⟩
  change (G : Matrix (Fin d) (Fin d) ℚ_[p]) = (A p : Matrix _ _ _) *
    (U : Matrix (Fin d) (Fin d) (PadicInt.subring p)).map (PadicInt.subring p).subtype
  rw [hU]
  have hh : A p * ((A p)⁻¹ * G) = G := by group
  exact (congrArg (fun V : Matrix.GeneralLinearGroup (Fin d) ℚ_[p] =>
    (V : Matrix (Fin d) (Fin d) ℚ_[p])) hh).symm


end IntegralLatticeBasis

namespace PrimitiveGenusDescent

open Matrix

theorem rational_integral (x : ℚ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ‖(x : ℚ_[p])‖ ≤ 1) :
    (x.num : ℚ) = x := by
  apply Rat.coe_int_num_of_den_eq_one
  by_contra hden
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hden
  let : Fact p.Prime := ⟨hp⟩
  have hn := (Padic.norm_rat_le_one_iff_padicValuation_le_one p).mp (h p)
  exact (Rat.padicValuation_le_one_iff.mp hn) hdvd

theorem ternary_primitive (x : Fin 3 → ℤ)
    (h : ∀ (p : ℕ) [Fact p.Prime], ∃ i, IsUnit (x i : ℤ_[p])) :
    Int.gcd (x 0) (Int.gcd (x 1) (x 2)) = 1 := by
  by_contra hgcd
  obtain ⟨p, hp, hdvd⟩ := Nat.exists_prime_and_dvd hgcd
  let : Fact p.Prime := ⟨hp⟩
  obtain ⟨i, hu⟩ := h p
  have hg : (p : ℤ) ∣ (Int.gcd (x 0) (Int.gcd (x 1) (x 2)) : ℤ) :=
    Int.natCast_dvd_natCast.mpr hdvd
  have hx : (p : ℤ) ∣ x i := by
    fin_cases i
    · exact hg.trans (Int.gcd_dvd_left _ _)
    · exact hg.trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _))
    · exact hg.trans ((Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _))
  exact (not_lt_of_ge (PadicInt.isUnit_iff.mp hu).ge)
    ((PadicInt.norm_int_lt_one_iff_dvd _).mpr hx)

theorem certify_integral_genus
    (Q : Matrix (Fin 3) (Fin 3) ℤ) (A : Matrix (Fin 3) (Fin 3) ℚ)
    (x : Fin 3 → ℚ) (m : ℤ) (hs : A.IsSymm)
    (T : Matrix.GeneralLinearGroup (Fin 3) ℚ)
    (hT : A = (T : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ) * (T : Matrix _ _ _))
    (hx : x ⬝ᵥ (A *ᵥ x) = (m : ℚ))
    (hloc : ∀ (p : ℕ) [Fact p.Prime],
      ∃ U : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p], ∃ y : Fin 3 → ℤ_[p],
        A.map (Rat.castHom ℚ_[p]) =
          (((U : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)).map
            PadicInt.Coe.ringHom) ∧
        (∀ i, (x i : ℚ_[p]) = (y i : ℚ_[p])) ∧ ∃ i, IsUnit (y i)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∃ v : Fin 3 → ℤ,
      M.IsSymm ∧
      (∃ V : Matrix.GeneralLinearGroup (Fin 3) ℝ,
        M.map (Int.castRingHom ℝ) = (V : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℝ) * (V : Matrix _ _ _)) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ U : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
        M.map (Int.castRingHom ℤ_[p]) = (U : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)) ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  let M : Matrix (Fin 3) (Fin 3) ℤ := fun i j => (A i j).num
  let v : Fin 3 → ℤ := fun i => (x i).num
  have hM : M.map (Int.castRingHom ℚ) = A := by
    ext i j
    apply rational_integral
    intro p hp
    obtain ⟨U, y, hU, hy, hprim⟩ := hloc p
    have hentry := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℚ_[p] => B i j) hU
    change (A i j : ℚ_[p]) = _ at hentry
    rw [hentry]
    exact PadicInt.norm_le_one _
  have hv (i : Fin 3) : (v i : ℚ) = x i := by
    apply rational_integral
    intro p hp
    obtain ⟨U, y, hU, hy, hprim⟩ := hloc p
    rw [hy i]
    exact PadicInt.norm_le_one _
  have hcast {F : Type} [DivisionRing F] [CharZero F] :
      M.map (Int.castRingHom F) = A.map (Rat.castHom F) := by
    ext i j
    have hij : (M i j : ℚ) = A i j :=
      congrArg (fun B : Matrix (Fin 3) (Fin 3) ℚ => B i j) hM
    simpa using congrArg (Rat.castHom F) hij
  refine ⟨M, v, ?_, ?_, ?_, ?_, ?_⟩
  · change Mᵀ = M
    apply Matrix.map_injective (f := Int.castRingHom ℚ) (Int.cast_injective (α := ℚ))
    change Mᵀ.map (Int.castRingHom ℚ) = M.map (Int.castRingHom ℚ)
    rw [Matrix.transpose_map, hM]
    exact hs
  · refine ⟨Matrix.GeneralLinearGroup.map (Rat.castHom ℝ) T, ?_⟩
    rw [hcast (F := ℝ)]
    have h := congrArg (fun B : Matrix (Fin 3) (Fin 3) ℚ =>
      B.map (Rat.castHom ℝ)) hT
    simp only [Matrix.map_mul, Matrix.transpose_map] at h
    rw [h]
    congr 2
  · intro p hp
    obtain ⟨U, y, hU, hy, hprim⟩ := hloc p
    refine ⟨U, Matrix.map_injective (f := PadicInt.Coe.ringHom) Subtype.coe_injective ?_⟩
    change ((M.map (Int.castRingHom ℤ_[p])).map PadicInt.Coe.ringHom) =
      (((U : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℤ_[p]) *
        (U : Matrix _ _ _)).map PadicInt.Coe.ringHom)
    rw [← hU, ← hcast (F := ℚ_[p])]
    rfl
  · apply Int.cast_injective (α := ℚ)
    rw [show ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℚ) = (Int.castRingHom ℚ) (v ⬝ᵥ (M *ᵥ v)) by rfl,
      RingHom.map_dotProduct]
    have hv' : Int.castRingHom ℚ ∘ v = x := funext hv
    have hmul : Int.castRingHom ℚ ∘ (M *ᵥ v) = A *ᵥ x := by
      funext i
      simp only [Function.comp_apply, RingHom.map_mulVec, hM, hv']
    rw [hv', hmul]
    exact hx
  · apply ternary_primitive
    intro p hp
    obtain ⟨U, y, hU, hy, i, hi⟩ := hloc p
    refine ⟨i, ?_⟩
    have hi' : (v i : ℤ_[p]) = y i := by
      apply Subtype.coe_injective (p := fun z : ℚ_[p] => ‖z‖ ≤ 1)
      simpa only [PadicInt.coe_intCast, Rat.cast_intCast] using
        (congrArg (fun z : ℚ => (z : ℚ_[p])) (hv i)).trans (hy i)
    exact hi' ▸ hi


end PrimitiveGenusDescent


namespace PrimitiveGenusReflection

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

private def reflectMap (B : LinearMap.BilinForm K V) (v : V) : V →ₗ[K] V :=
  LinearMap.id - (((2 / B v v) : K) • B v).smulRight v

private theorem reflect_apply (B : LinearMap.BilinForm K V) (v x : V) :
    reflectMap B v x = x - (2 * B v x / B v v) • v := by
  simp [reflectMap, div_mul_eq_mul_div, smul_eq_mul]

private theorem reflect_involutive (B : LinearMap.BilinForm K V) {v : V} (hv : B v v ≠ 0) :
    Function.Involutive (reflectMap B v) := by
  intro x
  have he : B v (reflectMap B v x) = -B v x := by
    rw [reflect_apply, map_sub, map_smul, smul_eq_mul]
    field_simp
    ring
  rw [reflect_apply, he, reflect_apply, mul_neg, neg_div, neg_smul, sub_neg_eq_add, sub_add_cancel]

private theorem reflect_preserves (B : LinearMap.BilinForm K V) (hSymm : ∀ x y, B x y = B y x)
    {v : V} (hv : B v v ≠ 0) (x y : V) :
    B (reflectMap B v x) (reflectMap B v y) = B x y := by
  simp only [reflect_apply, map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, smul_eq_mul]
  rw [hSymm x v]
  field_simp
  ring

theorem exists_isometry_of_equal_nonzero_norm [CharZero K] (B : LinearMap.BilinForm K V)
    (hSymm : ∀ x y, B x y = B y x) (x y : V)
    (h : B x x = B y y) (hn : B x x ≠ 0) :
    ∃ e : V ≃ₗ[K] V, e x = y ∧ ∀ a b, B (e a) (e b) = B a b := by
  by_cases hdiff : B (x-y) (x-y) = 0
  · have hsum : B (x+y) (x+y) ≠ 0 := by
      have hh : B (x+y) (x+y) + B (x-y) (x-y) = 4 * B x x := by
        simp only [map_add, map_sub, LinearMap.add_apply, LinearMap.sub_apply]
        rw [← h]
        ring
      rw [hdiff, add_zero] at hh
      rw [hh]
      exact mul_ne_zero (by norm_num) hn
    let E := LinearEquiv.ofInvolutive (reflectMap B (x+y)) (reflect_involutive B hsum)
    have he : reflectMap B (x+y) x = -y := by
      have heq : 2 * B (x+y) x = B (x+y) (x+y) := by
        simp only [map_add, LinearMap.add_apply]
        rw [hSymm x y, ← h]
        ring
      rw [reflect_apply, heq, div_self hsum, one_smul]
      abel
    refine ⟨E.trans (LinearEquiv.neg K), ?_, ?_⟩
    · change -reflectMap B (x+y) x = y
      rw [he, neg_neg]
    · intro a b
      change B (-reflectMap B (x+y) a) (-reflectMap B (x+y) b) = B a b
      simp only [map_neg, LinearMap.neg_apply, neg_neg]
      exact reflect_preserves B hSymm hsum a b
  · let E := LinearEquiv.ofInvolutive (reflectMap B (x-y)) (reflect_involutive B hdiff)
    refine ⟨E, ?_, reflect_preserves B hSymm hdiff⟩
    change reflectMap B (x-y) x = y
    have heq : 2 * B (x-y) x = B (x-y) (x-y) := by
      simp only [map_sub, LinearMap.sub_apply]
      rw [hSymm x y, ← h]
      ring
    rw [reflect_apply, heq, div_self hdiff, one_smul]
    abel

end PrimitiveGenusReflection


namespace GlobalIntegralPatching

open FiniteLatticePatching PadicLatticeResidues

theorem exists_integral_patch {n : Type*} [Fintype n] (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (k : ℕ → ℕ)
    (S : (p : ℕ) → [Fact p.Prime] → AddSubgroup (n → ℤ_[p]))
    (hS : ∀ (p : ℕ) [Fact p.Prime], ∀ v : n → ℤ_[p], (p : ℤ_[p]) ^ k p • v ∈ S p)
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → S p = ⊤) :
    ∃ T : Submodule ℤ (n → ℤ), ∃ q : ℤ, q ≠ 0 ∧
      (∀ v : n → ℤ, q • v ∈ T) ∧
      (∀ v : n → ℤ, v ∈ T ↔
        ∀ (p : ℕ) [Fact p.Prime], (fun j => (v j : ℤ_[p])) ∈ S p) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℤ_[p])) = (S p : Set _)) := by
  classical
  let I := {p : ℕ // p ∈ F}
  let q (i : I) := i.val ^ k i.val
  let L (i : I) : AddSubgroup (n → ZMod (q i)) :=
    let : Fact (Nat.Prime i.val) := ⟨hF i.val i.property⟩
    (S i.val).map (coordinateReduction (k i.val))
  have hq : Pairwise fun i j : I => (q i).Coprime (q j) := by
    intro i j hij
    have hd : i.val ≠ j.val := fun h => hij (Subtype.ext h)
    exact (((Nat.coprime_primes (hF i.val i.property) (hF j.val j.property)).mpr hd).pow_left _).pow_right _
  let T := patchSubmodule q L
  refine ⟨T, (∏ i, q i : ℕ), ?_, product_smul_mem_patch q L, ?_, ?_⟩
  · have hn : (∏ i, q i : ℕ) ≠ 0 :=
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hF i.val i.property).ne_zero
    exact_mod_cast hn
  · intro v
    have hlocal (i : I) [Fact (Nat.Prime i.val)] :
        (fun j => (v j : ZMod (q i))) ∈ L i ↔ (fun j => (v j : ℤ_[i.val])) ∈ S i.val := by
      have hc : (fun j => (v j : ZMod (q i))) =
          coordinateReduction (k i.val) (fun j => (v j : ℤ_[i.val])) := by
        ext j
        exact (map_intCast (PadicInt.toZModPow (k i.val)) (v j)).symm
      rw [hc]
      exact (mem_iff_residue_mem_image (k i.val) (S i.val) (hS i.val) _).symm
    constructor
    · intro hv p hp
      by_cases hi : p ∈ F
      · let i : I := ⟨p, hi⟩
        exact (hlocal i).mp (hv i)
      · rw [hout p hi]
        simp
    · intro hv i
      let : Fact (Nat.Prime i.val) := ⟨hF i.val i.property⟩
      exact (hlocal i).mpr (hv i.val)
  intro p hp
  by_cases h : p ∈ F
  · let i : I := ⟨p, h⟩
    have hc : ∀ j : I, j ≠ i → (q j).Coprime p := by
      intro j hj
      exact ((Nat.coprime_primes (hF j.val j.property) hp.out).mpr
        (fun hji => hj (Subtype.ext hji))).pow_left _
    have he := closure_patch_at_index q L i (k p) (dvd_refl (p ^ k p)) hc
    change closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℤ_[p])) = _ at he
    rw [he]
    ext v
    have hi : ZMod.castHom (dvd_refl (p ^ k p)) (ZMod (p ^ k p)) = RingHom.id _ :=
      Subsingleton.elim _ _
    change (fun j => ZMod.castHom (dvd_refl (p ^ k p)) (ZMod (p ^ k p))
      (PadicInt.toZModPow (k p) (v j))) ∈ (S p).map (coordinateReduction (k p)) ↔ v ∈ S p
    rw [hi]
    exact (mem_iff_residue_mem_image (k p) (S p) (hS p) v).symm
  · have hc : ∀ j : I, (q j).Coprime p := by
      intro j
      exact ((Nat.coprime_primes (hF j.val j.property) hp.out).mpr
        (fun hj => h (hj ▸ j.property))).pow_left _
    rw [(dense_patch_at_coprime_prime q hq L hc).closure_range, hout p h]
    rfl

theorem closure_padic_field_of_integral_closure {n : Type*} {p : ℕ} [Fact p.Prime]
    (T : Submodule ℤ (n → ℤ)) (W : Set (n → ℤ_[p]))
    (hT : closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℤ_[p])) = W) :
    closure (Set.range fun w : T => fun j => ((w : n → ℤ) j : ℚ_[p])) =
      (fun v : n → ℤ_[p] => fun i => (v i : ℚ_[p])) '' W := by
  let f (v : n → ℤ_[p]) (i : n) : ℚ_[p] := v i
  let g (w : T) (i : n) : ℤ_[p] := (w : n → ℤ) i
  have hc : IsClosed {x : ℚ_[p] | ‖x‖ ≤ 1} := isClosed_le continuous_norm continuous_const
  have he : Topology.IsClosedEmbedding f := Topology.IsClosedEmbedding.piMap fun _ => hc.isClosedEmbedding_subtypeVal
  change closure (Set.range (f ∘ g)) = f '' W
  rw [Set.range_comp, he.closure_image_eq, hT]




open IntegralLatticeBasis Matrix

noncomputable def padicVectorEmbedding {n : Type*} {p : ℕ} [Fact p.Prime] :
    (n → ℤ_[p]) →+ (n → ℚ_[p]) where
  toFun v i := v i
  map_zero' := by ext i; exact map_zero PadicInt.Coe.ringHom
  map_add' x y := by ext i; exact map_add PadicInt.Coe.ringHom (x i) (y i)

noncomputable def integralPart {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) :
    AddSubgroup (n → ℤ_[p]) :=
  (AddMonoidHom.range (((A : Matrix n n ℚ_[p]).mulVecLin.toAddMonoidHom).comp
    padicVectorEmbedding)).comap padicVectorEmbedding

theorem mem_integralPart {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) (v : n → ℤ_[p]) :
    v ∈ integralPart A ↔ padicVectorEmbedding v ∈ latticeRange (PadicInt.subring p) A := by
  rfl

theorem image_integralPart {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p])
    (hA : latticeRange (PadicInt.subring p) A ⊆ Set.range padicVectorEmbedding) :
    padicVectorEmbedding '' (integralPart A : Set (n → ℤ_[p])) =
      latticeRange (PadicInt.subring p) A := by
  ext x
  constructor
  · rintro ⟨v, hv, rfl⟩
    exact (mem_integralPart A v).mp hv
  · intro hx
    obtain ⟨v, rfl⟩ := hA hx
    exact ⟨v, (mem_integralPart A v).mpr hx, rfl⟩

theorem patch_integral_matrix_lattices {d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p) (k : ℕ → ℕ)
    (A : (p : ℕ) → [Fact p.Prime] → Matrix.GeneralLinearGroup (Fin d) ℚ_[p])
    (hin : ∀ (p : ℕ) [Fact p.Prime],
      latticeRange (PadicInt.subring p) (A p) ⊆ Set.range padicVectorEmbedding)
    (hpowers : ∀ (p : ℕ) [Fact p.Prime], ∀ v : Fin d → ℤ_[p],
      padicVectorEmbedding ((p : ℤ_[p]) ^ k p • v) ∈ latticeRange (PadicInt.subring p) (A p))
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F →
      Set.range padicVectorEmbedding ⊆ latticeRange (PadicInt.subring p) (A p)) :
    ∃ B : Matrix (Fin d) (Fin d) ℤ, B.det ≠ 0 ∧
      (∀ v : Fin d → ℤ, (∃ z : Fin d → ℤ, B *ᵥ z = v) ↔
        ∀ (p : ℕ) [Fact p.Prime], (fun i => (v i : ℚ_[p])) ∈ latticeRange (PadicInt.subring p) (A p)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        ∃ U : Matrix.GeneralLinearGroup (Fin d) ℤ_[p],
          B.map (Int.castRingHom ℚ_[p]) = (A p : Matrix (Fin d) (Fin d) ℚ_[p]) *
            (U : Matrix (Fin d) (Fin d) ℤ_[p]).map PadicInt.Coe.ringHom) := by
  let S (p : ℕ) [Fact p.Prime] := integralPart (A p)
  have hS (p : ℕ) [Fact p.Prime] (v : Fin d → ℤ_[p]) :
      (p : ℤ_[p]) ^ k p • v ∈ S p := (mem_integralPart (A p) _).mpr (hpowers p v)
  have he (p : ℕ) [Fact p.Prime] (hp : p ∉ F) : S p = ⊤ := by
    apply eq_top_iff.mpr
    intro v _
    exact (mem_integralPart (A p) v).mpr (hout p hp ⟨v, rfl⟩)
  obtain ⟨T, q, hq, hg, hmem, hcl⟩ := exists_integral_patch F hF k S hS he
  have hc (p : ℕ) [Fact p.Prime] :
      closure (Set.range fun w : T => fun i => ((w : Fin d → ℤ) i : ℚ_[p])) =
        latticeRange (PadicInt.subring p) (A p) := by
    rw [closure_padic_field_of_integral_closure T (S p : Set (Fin d → ℤ_[p])) (hcl p)]
    change padicVectorEmbedding '' (integralPart (A p) : Set (Fin d → ℤ_[p])) = _
    exact image_integralPart (A p) (hin p)
  obtain ⟨B, hB, hspan, hloc⟩ := global_basis_with_local_changes T q hq hg A hc
  refine ⟨B, hB, fun v => (hspan v).symm.trans ((hmem v).trans ?_), hloc⟩
  constructor
  · intro hv p hp
    exact (mem_integralPart (A p) _).mp (hv p)
  · intro hv p hp
    exact (mem_integralPart (A p) _).mpr (hv p)




theorem clear_padic_matrix_denominators {n : Type*} [Fintype n]
    {p : ℕ} [Fact p.Prime] (M : Matrix n n ℚ_[p]) :
    ∃ k : ℕ, ∀ i j, ‖(p : ℚ_[p]) ^ k * M i j‖ ≤ 1 := by
  classical
  have hex (i j : n) : ∃ k : ℕ, (p : ℝ) ^ (-k : ℤ) < (‖M i j‖ + 1)⁻¹ :=
    PadicInt.exists_pow_neg_lt p (by positivity)
  choose k hk using hex
  let K := (Finset.univ : Finset (n × n)).sup fun x => k x.1 x.2
  refine ⟨K, fun i j => ?_⟩
  have hkK : k i j ≤ K := Finset.le_sup (f := fun x : n × n => k x.1 x.2) (Finset.mem_univ (i, j))
  have hp : (1 : ℝ) ≤ p := by exact_mod_cast (Fact.out (p := p.Prime)).one_lt.le
  have hmono : (p : ℝ) ^ (-K : ℤ) ≤ (p : ℝ) ^ (-k i j : ℤ) :=
    zpow_le_zpow_right₀ hp (by exact_mod_cast neg_le_neg (Int.ofNat_le.mpr hkK))
  rw [norm_mul, Padic.norm_p_pow]
  have hlt := hmono.trans_lt (hk i j)
  rw [← one_div] at hlt
  have hbound : (p : ℝ) ^ (-K : ℤ) * (‖M i j‖ + 1) < 1 :=
    (lt_div_iff₀ (by positivity : 0 < ‖M i j‖ + 1)).mp hlt
  exact (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by positivity)).trans hbound.le

theorem integral_matrix_mulVec {n : Type*} [Fintype n]
    {p : ℕ} [Fact p.Prime] (M : Matrix n n ℚ_[p])
    (hM : ∀ i j, ‖M i j‖ ≤ 1) (v : n → ℤ_[p]) :
    M *ᵥ padicVectorEmbedding v ∈ Set.range padicVectorEmbedding := by
  let N : Matrix n n ℤ_[p] := fun i j => ⟨M i j, hM i j⟩
  refine ⟨N *ᵥ v, ?_⟩
  ext i
  exact RingHom.map_mulVec (PadicInt.Coe.ringHom : ℤ_[p] →+* ℚ_[p]) N v i

theorem matrix_lattice_contains_prime_power {n : Type*} [Fintype n] [DecidableEq n]
    {p : ℕ} [Fact p.Prime] (A : Matrix.GeneralLinearGroup n ℚ_[p]) :
    ∃ k : ℕ, ∀ v : n → ℤ_[p],
      padicVectorEmbedding ((p : ℤ_[p]) ^ k • v) ∈ latticeRange (PadicInt.subring p) A := by
  let C : Matrix n n ℚ_[p] := ↑(A⁻¹ : Matrix.GeneralLinearGroup n ℚ_[p])
  obtain ⟨k, hk⟩ := clear_padic_matrix_denominators C
  refine ⟨k, fun v => ?_⟩
  have hM : ∀ i j, ‖(((p : ℚ_[p]) ^ k) • C) i j‖ ≤ 1 := hk
  obtain ⟨w, hw⟩ := integral_matrix_mulVec ((p : ℚ_[p]) ^ k • C) hM v
  refine ⟨w, ?_⟩
  change (A : Matrix n n ℚ_[p]) *ᵥ padicVectorEmbedding w =
    padicVectorEmbedding ((p : ℤ_[p]) ^ k • v)
  rw [hw, Matrix.smul_mulVec, Matrix.mulVec_smul, Matrix.mulVec_mulVec]
  have hh : (A : Matrix n n ℚ_[p]) * C = 1 := A.val_inv
  rw [hh, Matrix.one_mulVec]
  ext i
  change _ = PadicInt.Coe.ringHom (((p : ℤ_[p]) ^ k) * v i)
  rw [map_mul, map_pow, map_natCast]
  rfl




theorem exists_common_padic_denominator {n : Type*} [Fintype n] (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p)
    (M : (p : ℕ) → [Fact p.Prime] → Matrix n n ℚ_[p]) :
    ∃ D : ℕ, D ≠ 0 ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∈ F → ∀ i j, ‖(D : ℚ_[p]) * M p i j‖ ≤ 1) ∧
      (∀ (p : ℕ) [Fact p.Prime], p ∉ F → IsUnit (D : ℤ_[p])) := by
  classical
  let I := {p : ℕ // p ∈ F}
  have hex (i : I) : ∃ k : ℕ,
      let : Fact i.val.Prime := ⟨hF _ i.property⟩
      ∀ a b, ‖(i.val : ℚ_[i.val]) ^ k * M i.val a b‖ ≤ 1 := by
    let : Fact i.val.Prime := ⟨hF _ i.property⟩
    exact clear_padic_matrix_denominators (M i.val)
  choose k hk using hex
  let f (i : I) := i.val ^ k i
  let D := ∏ i, f i
  refine ⟨D, Finset.prod_ne_zero_iff.mpr (fun i _ => pow_ne_zero _ (hF _ i.property).ne_zero), ?_, ?_⟩
  · intro p hp hpF a b
    let i : I := ⟨p, hpF⟩
    have hd : p ^ k i ∣ D := Finset.dvd_prod_of_mem f (Finset.mem_univ i)
    obtain ⟨b', hb'⟩ := hd
    have hscale : ‖(p : ℚ_[p]) ^ k i * M p a b‖ ≤ 1 := hk i a b
    have hnorm : ‖(b' : ℚ_[p])‖ ≤ 1 := PadicInt.norm_le_one (b' : ℤ_[p])
    rw [hb', Nat.cast_mul, Nat.cast_pow, mul_right_comm, norm_mul]
    simpa using mul_le_mul hscale hnorm (norm_nonneg _) zero_le_one
  · intro p hp hpF
    rw [PadicInt.isUnit_iff, PadicInt.norm_natCast_eq_one_iff]
    have hcop (i : I) : (f i).Coprime p :=
      ((Nat.coprime_primes (hF _ i.property) hp.out).mpr
        (fun hi => hpF (hi ▸ i.property))).pow_left _
    have hcopD : D.Coprime p := Nat.Coprime.prod_left (fun i _ => hcop i)
    exact hcopD.symm




theorem patch_matrix_lattices {d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p)
    (A : (p : ℕ) → [Fact p.Prime] → Matrix.GeneralLinearGroup (Fin d) ℚ_[p])
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → A p = 1) :
    ∃ (D : ℕ) (B : Matrix (Fin d) (Fin d) ℤ) (hD : D ≠ 0), B.det ≠ 0 ∧
      (∀ v : Fin d → ℤ, (∃ z : Fin d → ℤ, B *ᵥ z = v) ↔
        ∀ (p : ℕ) [Fact p.Prime], (fun i => (v i : ℚ_[p])) ∈
          latticeRange (PadicInt.subring p)
            (Matrix.GeneralLinearGroup.scalar (Fin d) (Units.mk0 (D : ℚ_[p]) (by exact_mod_cast hD)) * A p)) ∧
      (∀ (p : ℕ) [Fact p.Prime],
        ∃ U : Matrix.GeneralLinearGroup (Fin d) ℤ_[p],
          B.map (Int.castRingHom ℚ_[p]) = (D : ℚ_[p]) •
            ((A p : Matrix (Fin d) (Fin d) ℚ_[p]) *
              (U : Matrix (Fin d) (Fin d) ℤ_[p]).map PadicInt.Coe.ringHom)) := by
  classical
  obtain ⟨D, hD, hin, hunit⟩ := exists_common_padic_denominator (n := Fin d) F hF (fun p _ => (A p : Matrix _ _ _))
  let G (p : ℕ) [Fact p.Prime] :=
    Matrix.GeneralLinearGroup.scalar (Fin d) (Units.mk0 (D : ℚ_[p]) (by exact_mod_cast hD)) * A p
  have hG (p : ℕ) [Fact p.Prime] :
      (G p : Matrix (Fin d) (Fin d) ℚ_[p]) = (D : ℚ_[p]) • (A p : Matrix _ _ _) := by
    change Matrix.scalar (Fin d) (D : ℚ_[p]) * (A p : Matrix _ _ _) = _
    rw [Matrix.scalar_apply]
    ext i j
    rw [Matrix.diagonal_mul]
    rfl
  have hg (p : ℕ) [Fact p.Prime] :
      latticeRange (PadicInt.subring p) (G p) ⊆ Set.range padicVectorEmbedding := by
    rintro _ ⟨v, rfl⟩
    apply integral_matrix_mulVec
    intro i j
    rw [hG]
    by_cases hp : p ∈ F
    · exact hin p hp i j
    · rw [hout p hp]
      change ‖(D : ℚ_[p]) * (1 : Matrix (Fin d) (Fin d) ℚ_[p]) i j‖ ≤ 1
      rw [Matrix.one_apply]
      split
      · rw [mul_one]
        exact PadicInt.norm_le_one (D : ℤ_[p])
      · simp
  have hq (p : ℕ) [Fact p.Prime] (hp : p ∉ F) :
      Set.range padicVectorEmbedding ⊆ latticeRange (PadicInt.subring p) (G p) := by
    rintro _ ⟨v, rfl⟩
    obtain ⟨u, hu⟩ := hunit p hp
    refine ⟨(↑u⁻¹ : ℤ_[p]) • v, ?_⟩
    change (G p : Matrix (Fin d) (Fin d) ℚ_[p]) *ᵥ padicVectorEmbedding ((↑u⁻¹ : ℤ_[p]) • v) =
      padicVectorEmbedding v
    rw [hG, hout p hp]
    change ((D : ℚ_[p]) • 1) *ᵥ _ = _
    rw [Matrix.smul_mulVec, Matrix.one_mulVec]
    ext i
    change (D : ℚ_[p]) * PadicInt.Coe.ringHom ((↑u⁻¹ : ℤ_[p]) * v i) = PadicInt.Coe.ringHom (v i)
    rw [← PadicInt.coe_natCast, ← hu]
    change PadicInt.Coe.ringHom (↑u : ℤ_[p]) * PadicInt.Coe.ringHom ((↑u⁻¹ : ℤ_[p]) * v i) = _
    rw [← map_mul, ← mul_assoc, Units.mul_inv, one_mul]
  have hex (p : ℕ) : ∃ k : ℕ, ∀ [Fact p.Prime], ∀ v : Fin d → ℤ_[p],
      padicVectorEmbedding ((p : ℤ_[p]) ^ k • v) ∈ latticeRange (PadicInt.subring p) (G p) := by
    by_cases hp : p.Prime
    · let : Fact p.Prime := ⟨hp⟩
      obtain ⟨k, hk⟩ := matrix_lattice_contains_prime_power (G p)
      refine ⟨k, ?_⟩
      intro hp' v
      exact hk v
    · refine ⟨0, ?_⟩
      intro hp' v
      exact (hp hp'.out).elim
  choose k hk using hex
  obtain ⟨B, hB, hm, hloc⟩ := patch_integral_matrix_lattices F hF k G hg hk hq
  refine ⟨D, B, hD, hB, hm, ?_⟩
  intro p hp
  obtain ⟨U, hU⟩ := hloc p
  refine ⟨U, ?_⟩
  rw [hU, hG, Matrix.smul_mul]


end GlobalIntegralPatching

namespace PrimitiveGenusAssembly

open Matrix GlobalIntegralPatching PrimitiveGenusDescent

theorem rational_basis_with_padic_changes {d : ℕ} (F : Finset ℕ)
    (hF : ∀ p ∈ F, Nat.Prime p)
    (A : (p : ℕ) → [Fact p.Prime] → GeneralLinearGroup (Fin d) ℚ_[p])
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → A p = 1) :
    ∃ T : GeneralLinearGroup (Fin d) ℚ, ∀ (p : ℕ) [Fact p.Prime],
      ∃ U : GeneralLinearGroup (Fin d) ℤ_[p],
        (T : Matrix (Fin d) (Fin d) ℚ).map (Rat.castHom ℚ_[p]) =
          (A p : Matrix _ _ _) * (U : Matrix _ _ _).map PadicInt.Coe.ringHom := by
  obtain ⟨D, B, hD, hB, _, hloc⟩ := patch_matrix_lattices F hF A hout
  let Tval : Matrix (Fin d) (Fin d) ℚ := (D : ℚ)⁻¹ • B.map (Int.castRingHom ℚ)
  have hDq : (D : ℚ) ≠ 0 := by exact_mod_cast hD
  have hBq : (B.map (Int.castRingHom ℚ)).det ≠ 0 := by
    change (B.map fun z : ℤ => (z : ℚ)).det ≠ 0
    rw [← Int.cast_det]
    exact_mod_cast hB
  have hTval : Tval.det ≠ 0 := by
    change ((D : ℚ)⁻¹ • B.map (Int.castRingHom ℚ)).det ≠ 0
    rw [Matrix.det_smul]
    exact mul_ne_zero (pow_ne_zero _ (inv_ne_zero hDq)) hBq
  refine ⟨GeneralLinearGroup.mkOfDetNeZero Tval hTval, ?_⟩
  intro p hp
  obtain ⟨U, hU⟩ := hloc p
  refine ⟨U, ?_⟩
  have hmap : Tval.map (Rat.castHom ℚ_[p]) =
      (D : ℚ_[p])⁻¹ • B.map (Int.castRingHom ℚ_[p]) := by
    ext i j
    change Rat.castHom ℚ_[p] ((D : ℚ)⁻¹ * (B i j : ℚ)) = (D : ℚ_[p])⁻¹ * (B i j : ℚ_[p])
    rw [map_mul, map_inv₀, map_natCast, map_intCast]
  change Tval.map (Rat.castHom ℚ_[p]) = _
  rw [hmap, hU, smul_smul, inv_mul_cancel₀, one_smul]
  exact_mod_cast hD

theorem some_unit_of_mulVec {n R : Type*} [Fintype n] [CommRing R] [IsLocalRing R]
    (M : Matrix n n R) (v : n → R) (h : ∃ i, IsUnit ((M *ᵥ v) i)) :
    ∃ i, IsUnit (v i) := by
  by_contra hn
  push Not at hn
  have hv (i : n) : v i ∈ IsLocalRing.maximalIdeal R := by
    rw [IsLocalRing.mem_maximalIdeal, mem_nonunits_iff]
    exact hn i
  obtain ⟨i, hi⟩ := h
  apply (IsLocalRing.notMem_maximalIdeal.mpr hi)
  simp only [Matrix.mulVec, dotProduct]
  exact Submodule.sum_mem _ fun j _ => Ideal.mul_mem_left _ _ (hv j)




theorem integral_genus_from_local_isometries
    (Q : Matrix (Fin 3) (Fin 3) ℤ) (hQ : Q.IsSymm) (r : Fin 3 → ℚ) (m : ℤ)
    (hr : r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ))
    (F : Finset ℕ) (hF : ∀ p ∈ F, Nat.Prime p)
    (A : (p : ℕ) → [Fact p.Prime] → GeneralLinearGroup (Fin 3) ℚ_[p])
    (hout : ∀ (p : ℕ) [Fact p.Prime], p ∉ F → A p = 1)
    (hiso : ∀ (p : ℕ) [Fact p.Prime],
      (A p : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ_[p]) * (A p : Matrix _ _ _) =
        Q.map (Int.castRingHom ℚ_[p]))
    (hprim : ∀ (p : ℕ) [Fact p.Prime], ∃ y : Fin 3 → ℤ_[p],
      (A p : Matrix _ _ _) *ᵥ (fun i => (y i : ℚ_[p])) = (fun i => (r i : ℚ_[p])) ∧ ∃ i, IsUnit (y i)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∃ v : Fin 3 → ℤ,
      M.IsSymm ∧
      (∃ V : GeneralLinearGroup (Fin 3) ℝ,
        M.map (Int.castRingHom ℝ) = (V : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℝ) * (V : Matrix _ _ _)) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ U : GeneralLinearGroup (Fin 3) ℤ_[p],
        M.map (Int.castRingHom ℤ_[p]) = (U : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)) ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  obtain ⟨T, hT⟩ := rational_basis_with_padic_changes F hF A hout
  let X := (T : Matrix (Fin 3) (Fin 3) ℚ)
  let Xinv := ((T⁻¹ : GeneralLinearGroup (Fin 3) ℚ) : Matrix (Fin 3) (Fin 3) ℚ)
  let E := Xᵀ * Q.map (Int.castRingHom ℚ) * X
  let x := Xinv *ᵥ r
  have hx : X *ᵥ x = r := by
    change X *ᵥ (Xinv *ᵥ r) = r
    have he : X * Xinv = 1 := T.val_inv
    rw [Matrix.mulVec_mulVec, he, Matrix.one_mulVec]
  have he : E.IsSymm := by
    change (Xᵀ * Q.map (Int.castRingHom ℚ) * X)ᵀ = _
    rw [Matrix.transpose_mul, Matrix.transpose_mul, Matrix.transpose_transpose,
      ← Matrix.transpose_map, show Qᵀ = Q from hQ]
    exact (Matrix.mul_assoc _ _ _).symm
  have hnorm : x ⬝ᵥ (E *ᵥ x) = (m : ℚ) := by
    change x ⬝ᵥ ((Xᵀ * Q.map (Int.castRingHom ℚ) * X) *ᵥ x) = _
    simp only [← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, hx]
    rwa [dotProduct_comm]
  apply certify_integral_genus Q E x m he T rfl hnorm
  intro p hp
  obtain ⟨U, hU⟩ := hT p
  obtain ⟨y, hy, hyp⟩ := hprim p
  let C := (U : Matrix (Fin 3) (Fin 3) ℤ_[p]).map PadicInt.Coe.ringHom
  let V := ((U⁻¹ : GeneralLinearGroup (Fin 3) ℤ_[p]) : Matrix (Fin 3) (Fin 3) ℤ_[p])
  let z := V *ᵥ y
  have hUz : (U : Matrix (Fin 3) (Fin 3) ℤ_[p]) *ᵥ z = y := by
    change (U : Matrix (Fin 3) (Fin 3) ℤ_[p]) *ᵥ (V *ᵥ y) = y
    have hpU : (U : Matrix (Fin 3) (Fin 3) ℤ_[p]) * V = 1 := U.val_inv
    rw [Matrix.mulVec_mulVec, hpU, Matrix.one_mulVec]
  have hzp : ∃ i, IsUnit (z i) := by
    apply some_unit_of_mulVec (U : Matrix (Fin 3) (Fin 3) ℤ_[p])
    simpa only [hUz] using hyp
  refine ⟨U, z, ?_, ?_, hzp⟩
  · have hcastQ : (Q.map (Int.castRingHom ℚ)).map (Rat.castHom ℚ_[p]) =
        Q.map (Int.castRingHom ℚ_[p]) := by
      ext i j
      exact map_intCast (Rat.castHom ℚ_[p]) (Q i j)
    have hcastQ' : (Q.map (Int.castRingHom ℤ_[p])).map PadicInt.Coe.ringHom =
        Q.map (Int.castRingHom ℚ_[p]) := rfl
    change (Xᵀ * Q.map (Int.castRingHom ℚ) * X).map (Rat.castHom ℚ_[p]) = _
    simp only [Matrix.map_mul, Matrix.transpose_map, hcastQ, hcastQ']
    change X.map (Rat.castHom ℚ_[p]) = (A p : Matrix _ _ _) * C at hU
    rw [hU, Matrix.transpose_mul]
    change (Cᵀ * (A p : Matrix _ _ _)ᵀ) * Q.map (Int.castRingHom ℚ_[p]) *
      ((A p : Matrix _ _ _) * C) = Cᵀ * Q.map (Int.castRingHom ℚ_[p]) * C
    calc
      _ = Cᵀ * ((A p : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ_[p]) *
        (A p : Matrix _ _ _)) * C := by simp only [Matrix.mul_assoc]
      _ = _ := by rw [hiso p]
  · let f := Rat.castHom ℚ_[p]
    let g : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
    have h1 : X.map f *ᵥ (f ∘ x) = f ∘ r := by
      funext i
      exact (RingHom.map_mulVec f X x i).symm.trans (congrArg (fun v => f (v i)) hx)
    have h2 : C *ᵥ (g ∘ z) = g ∘ y := by
      funext i
      exact (RingHom.map_mulVec g _ z i).symm.trans (congrArg (fun v => g (v i)) hUz)
    have h3 : X.map f *ᵥ (g ∘ z) = f ∘ r := by
      change X.map f = (A p : Matrix _ _ _) * C at hU
      rw [hU, ← Matrix.mulVec_mulVec, h2]
      exact hy
    have hi : Xinv.map f * X.map f = 1 := by
      rw [← Matrix.map_mul, show Xinv * X = 1 from T.inv_val]
      exact Matrix.map_one _ f.map_zero f.map_one
    have hz := congrArg (fun w => Xinv.map f *ᵥ w) (h1.trans h3.symm)
    change Xinv.map f *ᵥ (X.map f *ᵥ (f ∘ x)) = Xinv.map f *ᵥ (X.map f *ᵥ (g ∘ z)) at hz
    simp only [Matrix.mulVec_mulVec, hi, Matrix.one_mulVec] at hz
    exact fun i => congrFun hz i




theorem rational_vector_primitive_away_finitely_many {n : Type*} [Fintype n]
    (r : n → ℚ) (hn : ∃ i, r i ≠ 0) :
    ∃ F : Finset ℕ, (∀ p ∈ F, p.Prime) ∧
      ∀ (p : ℕ) [Fact p.Prime], p ∉ F → ∃ y : n → ℤ_[p],
        (∀ i, (y i : ℚ_[p]) = (r i : ℚ_[p])) ∧ ∃ i, IsUnit (y i) := by
  classical
  obtain ⟨i, hi⟩ := hn
  let F := (r i).num.natAbs.primeFactors ∪ Finset.univ.biUnion (fun j => (r j).den.primeFactors)
  refine ⟨F, ?_, ?_⟩
  · intro p hp
    rcases Finset.mem_union.mp hp with hh | hh
    · exact Nat.prime_of_mem_primeFactors hh
    · obtain ⟨j, _, hj⟩ := Finset.mem_biUnion.mp hh
      exact Nat.prime_of_mem_primeFactors hj
  intro p hp hpF
  have hd (j : n) : ¬p ∣ (r j).den := by
    intro h
    exact hpF (Finset.mem_union_right _
      (Finset.mem_biUnion.mpr ⟨j, Finset.mem_univ _, hp.out.mem_primeFactors h (r j).den_nz⟩))
  let y (j : n) : ℤ_[p] := ⟨(r j : ℚ_[p]), Padic.norm_rat_le_one (hd j)⟩
  refine ⟨y, fun _ => rfl, i, PadicInt.isUnit_iff.mpr ?_⟩
  have hh : ¬p ∣ (r i).num.natAbs := by
    intro h
    have hz : (r i).num.natAbs ≠ 0 := by simpa using hi
    exact hpF (Finset.mem_union_left _ (hp.out.mem_primeFactors h hz))
  have hnum : ‖((r i).num : ℚ_[p])‖ = 1 := by
    apply le_antisymm (Padic.norm_int_le_one _)
    apply le_of_not_gt
    intro h
    exact hh (Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr (Padic.norm_intCast_lt_one_iff.mp h)))
  have hden : ‖((r i).den : ℚ_[p])‖ = 1 :=
    Padic.norm_natCast_eq_one_iff.mpr ((hp.out.coprime_iff_not_dvd).mpr (hd i))
  change ‖(r i : ℚ_[p])‖ = 1
  rw [Rat.cast_def, norm_div, hnum, hden, div_one]

theorem exists_matrix_isometry_of_equal_value {n K : Type*} [Fintype n] [DecidableEq n]
    [Field K] [CharZero K] (Q : Matrix n n K) (hQ : Q.IsSymm) (x y : n → K)
    (hxy : x ⬝ᵥ (Q *ᵥ x) = y ⬝ᵥ (Q *ᵥ y)) (hn : x ⬝ᵥ (Q *ᵥ x) ≠ 0) :
    ∃ A : GeneralLinearGroup n K, (A : Matrix n n K) *ᵥ x = y ∧
      (A : Matrix n n K)ᵀ * Q * (A : Matrix n n K) = Q := by
  let B := Matrix.toBilin' Q
  have hsymm (u v : n → K) : B u v = B v u := by
    change Matrix.toBilin' Q u v = Matrix.toBilin' Q v u
    rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply']
    conv_lhs => rw [← show Qᵀ = Q from hQ]
    rw [Matrix.dotProduct_transpose_mulVec, dotProduct_comm]
  obtain ⟨e, he, hiso⟩ := PrimitiveGenusReflection.exists_isometry_of_equal_nonzero_norm B
    hsymm x y (by simpa only [B, Matrix.toBilin'_apply'] using hxy)
    (by simpa only [B, Matrix.toBilin'_apply'] using hn)
  let C := LinearMap.toMatrix' e.toLinearMap
  let D := LinearMap.toMatrix' e.symm.toLinearMap
  have hCD : C * D = 1 := by
    change LinearMap.toMatrix' e.toLinearMap * LinearMap.toMatrix' e.symm.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, show e.toLinearMap.comp e.symm.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.apply_symm_apply v, LinearMap.toMatrix'_id]
  have hDC : D * C = 1 := by
    change LinearMap.toMatrix' e.symm.toLinearMap * LinearMap.toMatrix' e.toLinearMap = 1
    rw [← LinearMap.toMatrix'_comp, show e.symm.toLinearMap.comp e.toLinearMap = LinearMap.id from
      LinearMap.ext fun v => e.symm_apply_apply v, LinearMap.toMatrix'_id]
  let A : GeneralLinearGroup n K := ⟨C, D, hCD, hDC⟩
  have hC (v : n → K) : C *ᵥ v = e v := LinearMap.toMatrix'_mulVec e.toLinearMap v
  refine ⟨A, (hC x).trans he, ?_⟩
  change Cᵀ * Q * C = Q
  apply Matrix.toBilin'.injective
  apply LinearMap.ext
  intro u
  apply LinearMap.ext
  intro v
  simp only [Matrix.toBilin'_apply', ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    hC, dotProduct_comm (Q *ᵥ e v)]
  simpa only [B, Matrix.toBilin'_apply'] using hiso u v




theorem map_quadratic_value {n R S : Type*} [Fintype n] [CommRing R] [CommRing S]
    (f : R →+* S) (Q : Matrix n n R) (v : n → R) :
    f (v ⬝ᵥ (Q *ᵥ v)) = (f ∘ v) ⬝ᵥ (Q.map f *ᵥ (f ∘ v)) := by
  rw [RingHom.map_dotProduct]
  congr 1
  funext i
  exact RingHom.map_mulVec f Q v i

theorem integral_genus_from_rational_and_primitive_local
    (Q : Matrix (Fin 3) (Fin 3) ℤ) (hQ : Q.IsSymm) (m : ℤ) (hm : m ≠ 0)
    (hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ))
    (hlocal : ∀ (p : ℕ) [Fact p.Prime], ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i)) :
    ∃ M : Matrix (Fin 3) (Fin 3) ℤ, ∃ v : Fin 3 → ℤ,
      M.IsSymm ∧
      (∃ V : GeneralLinearGroup (Fin 3) ℝ,
        M.map (Int.castRingHom ℝ) = (V : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℝ) * (V : Matrix _ _ _)) ∧
      (∀ (p : ℕ) [Fact p.Prime], ∃ U : GeneralLinearGroup (Fin 3) ℤ_[p],
        M.map (Int.castRingHom ℤ_[p]) = (U : Matrix _ _ _)ᵀ *
          Q.map (Int.castRingHom ℤ_[p]) * (U : Matrix _ _ _)) ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1 := by
  classical
  obtain ⟨r, hr⟩ := hrat
  have hnonzero : ∃ i, r i ≠ 0 := by
    by_contra h
    push Not at h
    have hz : r = 0 := funext h
    rw [hz, Matrix.mulVec_zero, dotProduct_zero] at hr
    exact hm (by exact_mod_cast hr.symm)
  obtain ⟨F, hF, hFr⟩ := rational_vector_primitive_away_finitely_many r hnonzero
  have hchoice (p : ℕ) [Fact p.Prime] :
      ∃ A : GeneralLinearGroup (Fin 3) ℚ_[p],
        (p ∉ F → A = 1) ∧
        ((A : Matrix _ _ _)ᵀ * Q.map (Int.castRingHom ℚ_[p]) * (A : Matrix _ _ _) =
            Q.map (Int.castRingHom ℚ_[p])) ∧
        ∃ y : Fin 3 → ℤ_[p], (A : Matrix _ _ _) *ᵥ (fun i => (y i : ℚ_[p])) =
          (fun i => (r i : ℚ_[p])) ∧ ∃ i, IsUnit (y i) := by
    by_cases hp : p ∈ F
    · obtain ⟨y, hy, hu⟩ := hlocal p
      let Qp := Q.map (Int.castRingHom ℚ_[p])
      let yp (i : Fin 3) : ℚ_[p] := y i
      let rp (i : Fin 3) : ℚ_[p] := r i
      have hy' : yp ⬝ᵥ (Qp *ᵥ yp) = (m : ℚ_[p]) := by
        let f : ℤ_[p] →+* ℚ_[p] := PadicInt.Coe.ringHom
        exact (map_quadratic_value f (Q.map (Int.castRingHom ℤ_[p])) y).symm.trans (congrArg f hy)
      have hr' : rp ⬝ᵥ (Qp *ᵥ rp) = (m : ℚ_[p]) := by
        let f := Rat.castHom ℚ_[p]
        have hcast : (Q.map (Int.castRingHom ℚ)).map f = Qp := by
          ext i j
          exact map_intCast f _
        have hv := (map_quadratic_value f (Q.map (Int.castRingHom ℚ)) r).symm.trans (congrArg f hr)
        rw [hcast, map_intCast] at hv
        exact hv
      have hsym : Qp.IsSymm := by
        change (Q.map (Int.castRingHom ℚ_[p]))ᵀ = Q.map (Int.castRingHom ℚ_[p])
        rw [← Matrix.transpose_map, show Qᵀ = Q from hQ]
      obtain ⟨A, hA, hAQ⟩ := exists_matrix_isometry_of_equal_value Qp hsym yp rp (hy'.trans hr'.symm)
        (by rw [hy']; exact_mod_cast hm)
      exact ⟨A, fun h => (h hp).elim, hAQ, y, hA, hu⟩
    · obtain ⟨y, hy, hu⟩ := hFr p hp
      refine ⟨1, fun _ => rfl, ?_, y, ?_, hu⟩
      · change (1 : Matrix (Fin 3) (Fin 3) ℚ_[p])ᵀ * _ * 1 = _
        rw [Matrix.transpose_one, one_mul, mul_one]
      · change (1 : Matrix (Fin 3) (Fin 3) ℚ_[p]) *ᵥ (fun i => (y i : ℚ_[p])) = _
        rw [Matrix.one_mulVec]
        exact funext hy
  choose a ha using fun p : {p : ℕ // p.Prime} => @hchoice p.val ⟨p.property⟩
  let A (p : ℕ) [hp : Fact p.Prime] : GeneralLinearGroup (Fin 3) ℚ_[p] := a ⟨p, hp.out⟩
  apply integral_genus_from_local_isometries Q hQ r m hr F hF A
  · intro p hp
    exact (ha ⟨p, hp.out⟩).1
  · intro p hp
    exact (ha ⟨p, hp.out⟩).2.1
  · intro p hp
    exact (ha ⟨p, hp.out⟩).2.2


end PrimitiveGenusAssembly

namespace A287616SmallPrimes

open Polynomial

private theorem liftSquare {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (h : ‖a - b‖ < ‖2 * a‖ ^ 2) :
    ∃ z : ℤ_[p], a * z ^ 2 = b ∧ ‖2 * a * z‖ = ‖2 * a‖ := by
  let f : Polynomial ℤ_[p] := C a * X ^ 2 - C b
  have hf (t : ℤ_[p]) : f.aeval t = a * t ^ 2 - b := by simp [f]
  have hg (t : ℤ_[p]) : f.derivative.aeval t = 2 * a * t := by
    simp [f]
    ring
  have hstart : ‖f.aeval (1 : ℤ_[p])‖ < ‖f.derivative.aeval (1 : ℤ_[p])‖ ^ 2 := by
    simpa only [hf, hg, one_pow, mul_one] using h
  obtain ⟨z, hz, -, hnorm, -⟩ := hensels_lemma hstart
  exact ⟨z, sub_eq_zero.mp (by simpa only [hf] using hz),
    by simpa only [hg, mul_one] using hnorm⟩

private theorem liftSquareUnit {p : ℕ} [Fact p.Prime] (a b : ℤ_[p])
    (ha : ‖2 * a‖ = 1) (hab : ‖a - b‖ < 1) :
    ∃ z : ℤ_[p], a * z ^ 2 = b ∧ IsUnit z := by
  obtain ⟨z, hz, hnorm⟩ := liftSquare a b (by simpa [ha] using hab)
  exact ⟨z, hz, PadicInt.isUnit_iff.mpr (by simpa [norm_mul, ha] using hnorm)⟩

private theorem caseTwo (n : ℕ) :
    ∃ a b c : ℤ_[2], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[2]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hdiv : (((2 : ℕ) ^ 3 : ℕ) : ℤ) ∣ -(120 * (n : ℤ)) :=
    ⟨-15 * (n : ℤ), by push_cast; ring⟩
  have hres : ‖((-(120 * (n : ℤ))) : ℤ_[2])‖ ≤ (2 : ℝ) ^ (-3 : ℤ) := by
    simpa using (PadicInt.norm_int_le_pow_iff_dvd (p := 2) (n := 3)).mpr hdiv
  have hthree : ‖(3 : ℤ_[2])‖ = 1 := by
    change ‖((3 : ℕ) : ℤ_[2])‖ = 1
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hsix : ‖2 * (3 : ℤ_[2])‖ = (2 : ℝ)⁻¹ := by
    rw [norm_mul, hthree, mul_one]
    exact PadicInt.norm_p (p := 2)
  have hh : ‖(3 : ℤ_[2]) - (120 * (n : ℤ_[2]) + 3)‖ < ‖2 * (3 : ℤ_[2])‖ ^ 2 := by
    rw [show (3 : ℤ_[2]) - (120 * (n : ℤ_[2]) + 3) = ((-(120 * (n : ℤ))) : ℤ_[2]) by
      push_cast; ring, hsix]
    exact hres.trans_lt (by norm_num)
  obtain ⟨z, hz, -⟩ := liftSquare 3 (120 * (n : ℤ_[2]) + 3) hh
  exact ⟨1, 1, z, by linear_combination hz, Or.inl isUnit_one⟩

private theorem caseThree (n : ℕ) :
    ∃ a b c : ℤ_[3], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[3]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (5 : ℤ_[3])‖ = 1 := by
    rw [show 2 * (5 : ℤ_[3]) = ((10 : ℕ) : ℤ_[3]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(5 : ℤ_[3]) - (120 * (n : ℤ_[3]) + 23)‖ < 1 := by
    rw [show (5 : ℤ_[3]) - (120 * (n : ℤ_[3]) + 23) =
      ((-120 * (n : ℤ) - 18 : ℤ) : ℤ_[3]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-40 * (n : ℤ) - 6, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 5 (120 * (n : ℤ_[3]) + 23) hder hres
  exact ⟨0, z, 0, by linear_combination hz, Or.inr (Or.inl hunit)⟩

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem caseFive (n : ℕ) :
    ∃ a b c : ℤ_[5], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[5]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hder : ‖2 * (3 : ℤ_[5])‖ = 1 := by
    rw [show 2 * (3 : ℤ_[5]) = ((6 : ℕ) : ℤ_[5]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (by decide)
  have hres : ‖(3 : ℤ_[5]) - (120 * (n : ℤ_[5]) + 23)‖ < 1 := by
    rw [show (3 : ℤ_[5]) - (120 * (n : ℤ_[5]) + 23) =
      ((-120 * (n : ℤ) - 20 : ℤ) : ℤ_[5]) by push_cast; ring]
    exact PadicInt.norm_intCast_lt_one_iff.mpr ⟨-24 * (n : ℤ) - 4, by ring⟩
  obtain ⟨z, hz, hunit⟩ := liftSquareUnit 3 (120 * (n : ℤ_[5]) + 23) hder hres
  exact ⟨0, 0, z, by linear_combination hz, Or.inr (Or.inr hunit)⟩

theorem smallPrimes (n p : ℕ) [Fact p.Prime] (hp : p ∣ 30) :
    ∃ a b c : ℤ_[p], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[p]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have prime : p.Prime := Fact.out
  change p ∣ (2 * 3) * 5 at hp
  rcases prime.dvd_mul.mp hp with h | h
  · rcases prime.dvd_mul.mp h with h | h
    · have hp2 := (Nat.dvd_prime (by decide : Nat.Prime 2)).mp h
      rcases hp2 with hp1 | rfl
      · exact (prime.ne_one hp1).elim
      · exact caseTwo n
    · have hp3 := (Nat.dvd_prime (by decide : Nat.Prime 3)).mp h
      rcases hp3 with hp1 | rfl
      · exact (prime.ne_one hp1).elim
      · exact caseThree n
  · have hp5 := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp h
    rcases hp5 with hp1 | rfl
    · exact (prime.ne_one hp1).elim
    · exact caseFive n

theorem otherPrimes (n p : ℕ) [Fact p.Prime] (hp : ¬ p ∣ 30) :
    ∃ a b c : ℤ_[p], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 120 * (n : ℤ_[p]) + 23 ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  have hprime : p.Prime := Fact.out
  have hodd : Fintype.card (ZMod p) % 2 = 1 := by
    rw [ZMod.card]
    rcases hprime.eq_two_or_odd with htwo | ho
    · exact (hp (htwo ▸ (by decide : 2 ∣ 30))).elim
    · exact ho
  have hnonzero (d : ℕ) (hd : d ∣ 30) : (d : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact fun h => hp (h.trans hd)
  have c3 : (3 : ZMod p) ≠ 0 := hnonzero 3 (by decide)
  have c5 : (5 : ZMod p) ≠ 0 := hnonzero 5 (by decide)
  let t : ZMod p := 120 * (n : ZMod p) + 8
  let f : (ZMod p)[X] := C 5 * X ^ 2 - C t
  let g : (ZMod p)[X] := C 3 * X ^ 2
  have hf : f.degree = 2 := by
    dsimp [f]
    rw [degree_sub_eq_left_of_degree_lt]
    · rw [degree_C_mul c5, degree_X_pow]; rfl
    · rw [degree_C_mul c5, degree_X_pow]
      exact degree_C_le.trans_lt (by decide)
  have hg : g.degree = 2 := by
    dsimp [g]
    rw [degree_C_mul c3, degree_X_pow]; rfl
  obtain ⟨y,z,h⟩ := FiniteField.exists_root_sum_quadratic hf hg hodd
  have hsum : 5 * y ^ 2 + 3 * z ^ 2 = t := by
    simp [f,g] at h
    linear_combination h
  let b : ℤ_[p] := y.val
  let c : ℤ_[p] := z.val
  let u := 120 * (n : ℤ_[p]) + 23 - 5 * b ^ 2 - 3 * c ^ 2
  have hmap : PadicInt.toZMod (15 - u) = 0 := by
    simp [u,b,c, map_ofNat]
    dsimp [t] at hsum
    linear_combination hsum
  have hsmall : ‖15 - u‖ < 1 := by
    rw [PadicInt.norm_lt_one_iff_dvd, ← Ideal.mem_span_singleton, ← PadicInt.maximalIdeal_eq_span_p,
      ← PadicInt.ker_toZMod, RingHom.mem_ker]
    exact hmap
  have hder : ‖2 * (15 : ℤ_[p])‖ = 1 := by
    rw [show 2 * (15 : ℤ_[p]) = ((30 : ℕ) : ℤ_[p]) by push_cast; ring]
    exact PadicInt.norm_natCast_eq_one_iff.mpr (hprime.coprime_iff_not_dvd.mpr hp)
  obtain ⟨a, ha, haUnit⟩ := liftSquareUnit 15 u hder hsmall
  dsimp [u] at ha
  exact ⟨a, b, c, by linear_combination ha, Or.inl haUnit⟩

end A287616SmallPrimes



namespace A287616GenusTransport

open Matrix

theorem primitive_mulVec (T : Matrix.GeneralLinearGroup (Fin 3) ℤ) (v : Fin 3 → ℤ)
    (hv : Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1) :
    let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
    Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1 := by
  let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
  change Int.gcd (w 0) (Int.gcd (w 1) (w 2)) = 1
  let d := Int.gcd (w 0) (Int.gcd (w 1) (w 2))
  have hdiv (i : Fin 3) : (d : ℤ) ∣ w i := by
    fin_cases i
    · exact Int.gcd_dvd_left _ _
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_left _ _)
    · exact (Int.gcd_dvd_right _ _).trans (Int.gcd_dvd_right _ _)
  let U := ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℤ) : Matrix (Fin 3) (Fin 3) ℤ)
  have hInv : U *ᵥ w = v := by
    change U *ᵥ ((T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v) = v
    rw [Matrix.mulVec_mulVec]
    have hProd : U * (T : Matrix (Fin 3) (Fin 3) ℤ) = 1 := T.inv_val
    simp [hProd]
  have hback (i : Fin 3) : (d : ℤ) ∣ v i := by
    rw [← hInv]
    simp only [Matrix.mulVec, dotProduct]
    exact Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right (hdiv j) _
  have hfinal := Int.dvd_gcd (hback 0) (Int.dvd_coe_gcd (hback 1) (hback 2))
  rw [hv] at hfinal
  exact Nat.dvd_one.mp hfinal

local instance : Fact (Nat.Prime 5) := ⟨by decide⟩

private theorem finite_nonisotropic : ∀ x y : ZMod 5,
    3 * x ^ 2 + y ^ 2 = 0 → x = 0 ∧ y = 0 := by decide

theorem no_primitive_zero_at_five (a b c : ℤ_[5])
    (h : 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = 0) :
    ¬ (IsUnit a ∨ IsUnit b ∨ IsUnit c) := by
  let red := PadicInt.toZMod (p := 5)
  have hzero (z : ℤ_[5]) : red z = 0 ↔ (5 : ℤ_[5]) ∣ z := by
    rw [← RingHom.mem_ker, PadicInt.ker_toZMod, PadicInt.maximalIdeal_eq_span_p,
      Ideal.mem_span_singleton]
    norm_num
  have hc : red c = 0 := by
    have hz := congrArg red h
    have hc3 : 3 * red c ^ 2 = 0 := by
      simpa [map_ofNat, show (15 : ZMod 5) = 0 by decide, show (5 : ZMod 5) = 0 by decide] using hz
    rcases mul_eq_zero.mp hc3 with hbad | hsq
    · exact ((by decide : (3 : ZMod 5) ≠ 0) hbad).elim
    · rw [pow_two] at hsq
      exact (mul_eq_zero.mp hsq).elim id id
  obtain ⟨d, hd⟩ := (hzero c).mp hc
  have h5 : (5 : ℤ_[5]) ≠ 0 := by exact_mod_cast (by decide : (5 : ℕ) ≠ 0)
  have hdiv : 3 * a ^ 2 + b ^ 2 + 15 * d ^ 2 = 0 := by
    apply (mul_eq_zero.mp ?_).resolve_left h5
    rw [hd] at h
    linear_combination h
  have hab : 3 * red a ^ 2 + red b ^ 2 = 0 := by
    simpa [map_ofNat, show (15 : ZMod 5) = 0 by decide] using congrArg red hdiv
  obtain ⟨ha,hb⟩ := finite_nonisotropic _ _ hab
  have nonunit (z : ℤ_[5]) (hz : red z = 0) (hu : IsUnit z) : False := by
    have hred := hu.map red
    rw [hz] at hred
    exact not_isUnit_zero hred
  exact fun hu => hu.elim (nonunit a ha) (fun hw => hw.elim (nonunit b hb) (nonunit c hc))

theorem positive_of_primitive_local {m : ℤ}
    (hreal : ∃ a b c : ℝ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℝ))
    (hfive : ∃ a b c : ℤ_[5], 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℤ_[5]) ∧
      (IsUnit a ∨ IsUnit b ∨ IsUnit c)) : 0 < m := by
  obtain ⟨a,b,c,he⟩ := hreal
  have hreal' : (0 : ℝ) ≤ m := by rw [← he]; positivity
  have hnonneg : 0 ≤ m := by exact_mod_cast hreal'
  obtain ⟨i,j,k,hijk,hu⟩ := hfive
  refine lt_of_le_of_ne hnonneg ?_
  intro hm
  rw [← hm, Int.cast_zero] at hijk
  exact no_primitive_zero_at_five i j k hijk hu

def baseGram : Matrix (Fin 3) (Fin 3) ℤ := !![15, 0, 0; 0, 5, 0; 0, 0, 3]

def InGenus (M : Matrix (Fin 3) (Fin 3) ℤ) : Prop :=
  M.IsSymm ∧
  (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℝ,
    M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _).transpose *
      baseGram.map (Int.castRingHom ℝ) * (T : Matrix _ _ _)) ∧
  (∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
    M.map (Int.castRingHom ℤ_[p]) = (T : Matrix _ _ _).transpose *
      baseGram.map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _))

theorem genus_det {M : Matrix (Fin 3) (Fin 3) ℤ} (hM : InGenus M) : M.det = 225 := by
  have hbase : baseGram.det = 225 := by
    rw [Matrix.det_fin_three]
    change (15 : ℤ) * 5 * 3 - 15 * 0 * 0 - 0 * 0 * 3 + 0 * 0 * 0 + 0 * 0 * 0 - 0 * 5 * 0 = 225
    norm_num
  obtain ⟨-, ⟨T, hT⟩, hlocal⟩ := hM
  have hr := congrArg Matrix.det hT
  simp only [Int.coe_castRingHom, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, hbase] at hr
  have hTne : ((T : Matrix (Fin 3) (Fin 3) ℝ).det) ≠ 0 := (Matrix.isUnits_det_units T).ne_zero
  have hpos : 0 < M.det := by
    have hp : 0 < (M.det : ℝ) := by
      rw [hr]
      calc
        0 < ((225 : ℤ) : ℝ) * (T : Matrix (Fin 3) (Fin 3) ℝ).det ^ 2 :=
          mul_pos (by norm_num) (sq_pos_of_ne_zero hTne)
        _ = _ := by ring
    exact_mod_cast hp
  let n := M.det.toNat
  have hn : (n : ℤ) = M.det := Int.toNat_of_nonneg hpos.le
  have hn₀ : n ≠ 0 := by omega
  have hpow (p k : ℕ) (hp : p.Prime) : p ^ k ∣ n ↔ p ^ k ∣ 225 := by
    let : Fact p.Prime := ⟨hp⟩
    obtain ⟨U,hU⟩ := hlocal p
    have hu := congrArg Matrix.det hU
    simp only [Int.coe_castRingHom, ← Int.cast_det, Matrix.det_mul, Matrix.det_transpose, hbase] at hu
    have hu₁ : ‖(U : Matrix (Fin 3) (Fin 3) ℤ_[p]).det‖ = 1 :=
      PadicInt.isUnit_iff.mp (Matrix.isUnits_det_units U)
    have hnorm : ‖(M.det : ℤ_[p])‖ = ‖((225 : ℤ) : ℤ_[p])‖ := by
      rw [hu, norm_mul, norm_mul, hu₁, one_mul, mul_one]
    have hInt : (((p ^ k : ℕ) : ℤ) ∣ M.det) ↔ (((p ^ k : ℕ) : ℤ) ∣ (225 : ℤ)) := by
      simp only [Nat.cast_pow]
      rw [← PadicInt.norm_int_le_pow_iff_dvd, hnorm, PadicInt.norm_int_le_pow_iff_dvd]
    rw [← hn] at hInt
    exact_mod_cast hInt
  have hNat : n = 225 := by
    apply Nat.eq_of_factorization_eq hn₀ (by decide)
    intro p
    by_cases hp : p.Prime
    · apply le_antisymm
      · exact (hp.pow_dvd_iff_le_factorization (by decide)).mp
          ((hpow p (n.factorization p) hp).mp ((hp.pow_dvd_iff_le_factorization hn₀).mpr le_rfl))
      · exact (hp.pow_dvd_iff_le_factorization hn₀).mp
          ((hpow p ((225 : ℕ).factorization p) hp).mpr ((hp.pow_dvd_iff_le_factorization (by decide)).mpr le_rfl))
    · simp [Nat.factorization_eq_zero_of_not_prime _ hp]
  omega

def PrimitiveGenusRepresentation : Prop :=
  ∀ m : ℤ, 0 < m →
    (∃ a b c : ℝ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℝ)) →
    (∀ (p : ℕ) [Fact p.Prime], ∃ a b c : ℤ_[p],
      15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℤ_[p]) ∧
        (IsUnit a ∨ IsUnit b ∨ IsUnit c)) →
    ∃ (M : Matrix (Fin 3) (Fin 3) ℤ) (v : Fin 3 → ℤ), InGenus M ∧
      v ⬝ᵥ (M *ᵥ v) = m ∧ Int.gcd (v 0) (Int.gcd (v 1) (v 2)) = 1

def GenusClassification : Prop :=
  ∀ M, InGenus M →
    (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ, ∀ v : Fin 3 → ℤ,
      let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 15 * (w 0) ^ 2 + 5 * (w 1) ^ 2 + 3 * (w 2) ^ 2) ∨
    (∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ, ∀ v : Fin 3 → ℤ,
      let w := (T : Matrix (Fin 3) (Fin 3) ℤ) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 2 * (w 0) ^ 2 - 2 * w 0 * w 1 + 8 * (w 1) ^ 2 + 15 * (w 2) ^ 2)

theorem primitive_genus_reduction : PrimitiveGenusRepresentation → GenusClassification →
    ∀ m : ℤ,
      (∃ a b c : ℝ, 15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℝ)) →
      (∀ (p : ℕ) [Fact p.Prime], ∃ a b c : ℤ_[p],
        15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 = (m : ℤ_[p]) ∧
          (IsUnit a ∨ IsUnit b ∨ IsUnit c)) →
      (∃ u v w : ℤ, 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = m ∧
        Int.gcd u (Int.gcd v w) = 1) ∨
      (∃ x y z : ℤ, 2 * x ^ 2 - 2 * x * y + 8 * y ^ 2 + 15 * z ^ 2 = m ∧
        Int.gcd x (Int.gcd y z) = 1) := by
  intro localGlobal classify m hreal hlocal
  obtain ⟨M,v,hM,hm,hv⟩ := localGlobal m (positive_of_primitive_local hreal (hlocal 5)) hreal hlocal
  rcases classify M hM with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨_,_,_,(hT v).symm.trans hm,primitive_mulVec T v hv⟩
  · exact Or.inr ⟨_,_,_,(hT v).symm.trans hm,primitive_mulVec T v hv⟩

end A287616GenusTransport




namespace TernaryBasisReduction

open Matrix Finset

abbrev Gram := Matrix (Fin 3) (Fin 3) ℤ
abbrev IntegralBasis := Matrix.GeneralLinearGroup (Fin 3) ℤ

def changeBasis (A : Gram) (T : IntegralBasis) : Gram := (T : Gram)ᵀ * A * (T : Gram)

theorem change_one (A : Gram) : changeBasis A 1 = A := by simp [changeBasis]

theorem change_mul (A : Gram) (S T : IntegralBasis) :
    changeBasis (changeBasis A S) T = changeBasis A (S*T) := by
  simp only [changeBasis, Units.val_mul, transpose_mul, Matrix.mul_assoc]

theorem map_change {R : Type*} [CommRing R] (φ : ℤ →+* R) (A : Gram) (T : IntegralBasis) :
    let U := Matrix.GeneralLinearGroup.map φ T
    (changeBasis A T).map φ = (U : Matrix _ _ _)ᵀ * A.map φ * (U : Matrix _ _ _) := by
  change φ.mapMatrix ((T : Gram)ᵀ * A * (T : Gram)) = _
  rw [map_mul, map_mul]
  rfl

def nonnegativeForm (A : Gram) : Prop := ∀ v : Fin 3 → ℤ, 0 ≤ v ⬝ᵥ (A *ᵥ v)

theorem eval_change (A : Gram) (T : IntegralBasis) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (changeBasis A T *ᵥ v) = ((T : Gram) *ᵥ v) ⬝ᵥ (A *ᵥ ((T : Gram) *ᵥ v)) := by
  rw [changeBasis, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct_comm]

theorem exists_trace_minimizer (A : Gram) (hA : nonnegativeForm A) :
    ∃ S : IntegralBasis, ∀ T : IntegralBasis, (changeBasis A S).trace ≤ (changeBasis A T).trace := by
  classical
  have hnonneg (T : IntegralBasis) : 0 ≤ (changeBasis A T).trace := by
    apply sum_nonneg
    intro i _
    have h := hA ((T : Gram) *ᵥ (Pi.single i 1))
    rw [← eval_change A T] at h
    simpa [Pi.single, Function.update, Matrix.mulVec, dotProduct] using h
  have hex : ∃ n : ℕ, ∃ T : IntegralBasis, ((changeBasis A T).trace).toNat = n := ⟨_,1,rfl⟩
  obtain ⟨S,hS⟩ := Nat.find_spec hex
  refine ⟨S, fun T => ?_⟩
  have hmin := Nat.find_min' hex (show ∃ S : IntegralBasis, ((changeBasis A S).trace).toNat =
    ((changeBasis A T).trace).toNat from ⟨T,rfl⟩)
  have hS0 := hnonneg S
  have hT0 := hnonneg T
  omega

private noncomputable def transvectionUnit {i j : Fin 3} (h : i ≠ j) (s : ℤ) : IntegralBasis :=
  Matrix.GeneralLinearGroup.mk'' (Matrix.transvection i j s) (by rw [det_transvection_of_ne i j h]; exact isUnit_one)

private theorem trace_transvection {i j : Fin 3} (h : i ≠ j) (A : Gram) (s : ℤ) :
    (changeBasis A (transvectionUnit h s)).trace = A.trace + s*A i j + s*A j i + s*s*A i i := by
  have ht : (Matrix.transvection i j s)ᵀ = Matrix.transvection j i s := by
    ext a b
    simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  let B := changeBasis A (transvectionUnit h s)
  have hB : B = Matrix.transvection j i s * (A * Matrix.transvection i j s) := by
    change (Matrix.transvection i j s)ᵀ * A * Matrix.transvection i j s = _
    rw [ht, Matrix.mul_assoc]
  have hj : B j j = A j j + s*A i j + s*A j i + s*s*A i i := by
    rw [hB, Matrix.transvection_mul_apply_same, Matrix.mul_transvection_apply_same,
      Matrix.mul_transvection_apply_same]
    ring
  have ho (k : Fin 3) (hk : k ≠ j) : B k k = A k k := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ hk, Matrix.mul_transvection_apply_of_ne _ _ _ _ hk]
  change B.trace = _
  have hs : B.trace - A.trace = B j j - A j j := by
    simp only [Matrix.trace, Matrix.diag_apply, ← sum_sub_distrib]
    exact sum_eq_single j (fun k _ hk => by simp [ho k hk]) (by simp)
  omega

theorem trace_minimal_off_diagonal {A : Gram} (hs : A.IsSymm)
    (hmin : ∀ T : IntegralBasis, A.trace ≤ (changeBasis A T).trace) {i j : Fin 3} (hij : i ≠ j) :
    2 * |A i j| ≤ A i i := by
  have hg := hmin (transvectionUnit hij 1)
  have hl := hmin (transvectionUnit hij (-1))
  rw [trace_transvection hij] at hg hl
  have e : A j i = A i j := congrFun (congrFun hs.eq i) j
  rw [e] at hg hl
  rw [show 2 * |A i j| = |2 * A i j| by rw [abs_mul, abs_of_nonneg (by decide : 0 ≤ (2 : ℤ))], abs_le]
  constructor <;> linarith

private theorem change_transvection {i j : Fin 3} (h : i ≠ j) (A : Gram) (s : ℤ) :
    changeBasis A (transvectionUnit h s) = Matrix.transvection j i s * (A * Matrix.transvection i j s) := by
  have ht : (Matrix.transvection i j s)ᵀ = Matrix.transvection j i s := by
    ext a b
    simp [Matrix.transvection, Matrix.single, Matrix.one_apply, eq_comm, and_comm]
  change (Matrix.transvection i j s)ᵀ * A * Matrix.transvection i j s = _
  rw [ht, Matrix.mul_assoc]

theorem trace_minimal_triple {A : Gram} (hs : A.IsSymm)
    (hmin : ∀ T : IntegralBasis, A.trace ≤ (changeBasis A T).trace) :
    0 ≤ A 0 0 + A 1 1 + 2 * (A 0 1 + A 0 2 + A 1 2) := by
  let S := transvectionUnit (show (0 : Fin 3) ≠ 2 by decide) 1
  let T := transvectionUnit (show (1 : Fin 3) ≠ 2 by decide) 1
  let B := changeBasis A S
  have hB : B = Matrix.transvection 2 0 1 * (A * Matrix.transvection 0 2 1) :=
    change_transvection _ A 1
  have hS : B.trace = A.trace + A 0 2 + A 2 0 + A 0 0 := by
    simpa only [one_mul] using trace_transvection (show (0 : Fin 3) ≠ 2 by decide) A 1
  have hT : (changeBasis B T).trace = B.trace + B 1 2 + B 2 1 + B 1 1 := by
    simpa only [one_mul] using trace_transvection (show (1 : Fin 3) ≠ 2 by decide) B 1
  have h11 : B 1 1 = A 1 1 := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.mul_transvection_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2)]
  have h12 : B 1 2 = A 1 2 + A 1 0 := by
    rw [hB, Matrix.transvection_mul_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2),
      Matrix.mul_transvection_apply_same, one_mul]
  have h21 : B 2 1 = A 2 1 + A 0 1 := by
    rw [hB, Matrix.transvection_mul_apply_same]
    simp only [Matrix.mul_transvection_apply_of_ne _ _ _ _ (by decide : (1 : Fin 3) ≠ 2), one_mul]
  have H := hmin (S*T)
  rw [← change_mul, show changeBasis A S = B from rfl, hT, hS, h11, h12, h21] at H
  have h10 : A 1 0 = A 0 1 := congrFun (congrFun hs.eq 0) 1
  have h20 : A 2 0 = A 0 2 := congrFun (congrFun hs.eq 0) 2
  have h21' : A 2 1 = A 1 2 := congrFun (congrFun hs.eq 1) 2
  rw [h10,h20,h21'] at H
  linarith

def relabel (σ : Equiv.Perm (Fin 3)) : IntegralBasis where
  val := (σ⁻¹).permMatrix ℤ
  inv := σ.permMatrix ℤ
  val_inv := by rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
  inv_val := by rw [← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one]

theorem relabel_entries (A : Gram) (σ : Equiv.Perm (Fin 3)) :
    changeBasis A (relabel σ) = A.submatrix σ σ := by
  change ((σ⁻¹).permMatrix ℤ)ᵀ * A * (σ⁻¹).permMatrix ℤ = _
  rw [Matrix.transpose_permMatrix, inv_inv]
  change σ.toPEquiv.toMatrix * A * (σ⁻¹).toPEquiv.toMatrix = _
  rw [PEquiv.toMatrix_toPEquiv_mul, PEquiv.mul_toMatrix_toPEquiv]
  rfl

private theorem sort_three (u : Fin 3 → ℤ) :
    ∃ σ : Equiv.Perm (Fin 3), u (σ 0) ≤ u (σ 1) ∧ u (σ 1) ≤ u (σ 2) := by
  by_cases h01 : u 0 ≤ u 1
  · by_cases h12 : u 1 ≤ u 2
    · exact ⟨Equiv.refl _,h01,h12⟩
    · by_cases h02 : u 0 ≤ u 2
      · refine ⟨Equiv.swap 1 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro h02 (le_of_not_ge h12)
      · refine ⟨(Equiv.swap 0 1).trans (Equiv.swap 1 2), ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h02) h01
  · by_cases h02 : u 0 ≤ u 2
    · refine ⟨Equiv.swap 0 1, ?_⟩
      simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h01) h02
    · by_cases h12 : u 1 ≤ u 2
      · refine ⟨(Equiv.swap 1 2).trans (Equiv.swap 0 1), ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro h12 (le_of_not_ge h02)
      · refine ⟨Equiv.swap 0 2, ?_⟩
        simpa [Equiv.swap_apply_def] using And.intro (le_of_not_ge h12) (le_of_not_ge h01)

private def signs (s : Fin 3 → ℤ) (hs : ∀ i, s i * s i = 1) : IntegralBasis where
  val := Matrix.diagonal s
  inv := Matrix.diagonal s
  val_inv := by rw [Matrix.diagonal_mul_diagonal]; simp [hs]
  inv_val := by rw [Matrix.diagonal_mul_diagonal]; simp [hs]

private theorem signs_entries (A : Gram) (s : Fin 3 → ℤ) (hs : ∀ i, s i * s i = 1) (i j : Fin 3) :
    changeBasis A (signs s hs) i j = s i * A i j * s j := by
  change ((Matrix.diagonal s)ᵀ * A * Matrix.diagonal s) i j = _
  rw [Matrix.diagonal_transpose, Matrix.mul_diagonal, Matrix.diagonal_mul]

theorem change_symm {A : Gram} (hA : A.IsSymm) (T : IntegralBasis) : (changeBasis A T).IsSymm := by
  change (changeBasis A T)ᵀ = changeBasis A T
  rw [changeBasis, transpose_mul, transpose_mul, transpose_transpose, hA.eq, Matrix.mul_assoc]

theorem reduction_basis (A : Gram) (hA : nonnegativeForm A) :
    ∃ T : IntegralBasis, let B := changeBasis A T
      (∀ U : IntegralBasis, B.trace ≤ (changeBasis B U).trace) ∧
      B 0 0 ≤ B 1 1 ∧ B 1 1 ≤ B 2 2 ∧ B 0 1 ≤ 0 ∧ B 0 2 ≤ 0 := by
  obtain ⟨T,hT⟩ := exists_trace_minimizer A hA
  let B := changeBasis A T
  obtain ⟨σ,hσ1,hσ2⟩ := sort_three fun i => B i i
  let C := changeBasis B (relabel σ)
  have hCl : C = B.submatrix σ σ := relabel_entries B σ
  have htrace : C.trace = B.trace := by
    rw [hCl]
    exact Equiv.sum_comp σ (fun i => B i i)
  let s (i : Fin 3) : ℤ := if i = 0 then 1 else if 0 < C 0 i then -1 else 1
  have hs (i : Fin 3) : s i * s i = 1 := by
    by_cases hi : i = 0 <;> by_cases h : 0 < C 0 i <;> simp [s, hi, h]
  let U := signs s hs
  let D := changeBasis C U
  have hD : ∀ i j, D i j = s i * C i j * s j := signs_entries C s hs
  have hd (i : Fin 3) : D i i = C i i := by rw [hD]; linear_combination C i i * hs i
  have hDtrace : D.trace = C.trace := by
    simp only [Matrix.trace, Matrix.diag_apply, hd]
  have hsign (i : Fin 3) (hi : i ≠ 0) : D 0 i ≤ 0 := by
    rw [hD]
    simp only [s, if_pos rfl, one_mul, if_neg hi]
    split <;> (simp; omega)
  have hDform : D = changeBasis A (T * relabel σ * U) := by
    rw [← change_mul, ← change_mul]
  refine ⟨T * relabel σ * U, ?_⟩
  rw [← hDform]
  refine ⟨?_,?_,?_,hsign 1 (by decide),hsign 2 (by decide)⟩
  · intro V
    rw [hDtrace,htrace,hDform,change_mul]
    exact hT _
  · rw [hd,hd,hCl]
    exact hσ1
  · rw [hd,hd,hCl]
    exact hσ2

end TernaryBasisReduction


namespace TernaryReducedBound

theorem determinant_lower {a b c d e f : ℝ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hd : 2 * |d| ≤ b) (he0 : 0 ≤ e) (hf0 : 0 ≤ f) (he : 2 * e ≤ a) (hf : 2 * f ≤ a)
    (htriple : 2 * (d + e + f) ≤ a + b) :
    a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
  have hb := ha.trans_le hab
  have hc := hb.trans_le hbc
  have he' : e ≤ a / 2 := by linarith
  have hf' : f ≤ a / 2 := by linarith
  have hd' : |d| ≤ b / 2 := by linarith
  obtain ⟨hdlo,hdhi⟩ := abs_le.mp hd'
  have halfa : 0 ≤ a / 2 := by positivity
  have heSq := mul_le_mul he' he' he0 halfa
  have hfSq := mul_le_mul hf' hf' hf0 halfa
  have hAfirst : (3 / 4 : ℝ) * a*b ≤ a*b - f*f := by
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    nlinarith only [hfSq, hAA]
  have hAsecond : (3 / 4 : ℝ) * c ≤ c - e*e/a := by
    have hAA := mul_le_mul_of_nonneg_left (hab.trans hbc) ha.le
    have hE : e*e/a ≤ c / 4 := (div_le_iff₀ ha).mpr (by nlinarith only [heSq, hAA])
    linarith only [hE]
  let u := d + e*f/a
  have hulo : -(9 * b / 16) ≤ u := by
    dsimp [u]
    linarith only [hdlo, div_nonneg (mul_nonneg he0 hf0) ha.le, hb.le]
  have huhi : u ≤ 9 * b / 16 := by
    by_cases hdpos : 0 ≤ d
    · let t := b/2 - d
      let s := e + f
      have ht : 0 ≤ t := sub_nonneg.mpr hdhi
      have hs0 : 0 ≤ s := add_nonneg he0 hf0
      have hsA : s ≤ a := by dsimp [s]; linarith only [he',hf']
      have hst : s - a/2 ≤ t := by dsimp [s,t]; linarith only [htriple]
      have hs₁ := mul_le_mul_of_nonneg_right hst (add_nonneg hs0 halfa)
      have hs₂ := mul_le_mul_of_nonneg_left (show s + a/2 ≤ 3*a/2 by linarith only [hsA]) ht
      have heqs : e*f ≤ a*a/16 + a*t := by
        have hsq : 4*e*f ≤ s*s := by dsimp [s]; nlinarith only [sq_nonneg (e-f)]
        have hst' : 0 ≤ a*t := mul_nonneg ha.le ht
        nlinarith only [hs₁, hs₂, hsq, hst']
      have hediv : e*f/a ≤ a/16 + t := (div_le_iff₀ ha).mpr (by linarith only [heqs])
      dsimp [u,t] at *
      linarith only [hediv,hab]
    · have hef := mul_le_mul he' hf' hf0 halfa
      have hediv : e*f/a ≤ a/4 := (div_le_iff₀ ha).mpr (by nlinarith only [hef])
      dsimp [u]
      linarith only [le_of_not_ge hdpos, hediv, hab, hb.le]
  have hu : |u| ≤ 9*b/16 := abs_le.mpr ⟨hulo,huhi⟩
  have huSq : u*u ≤ (9*b/16)*(9*b/16) := by
    have h := mul_le_mul hu hu (abs_nonneg u) (by positivity : 0 ≤ 9*b/16)
    rwa [← abs_mul, abs_of_nonneg (mul_self_nonneg u)] at h
  have hlin : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f =
      (a*b - f*f) * (c - e*e/a) - a*u*u := by
    dsimp [u]
    field_simp
    ring
  have habc : 0 ≤ a*b*c := by positivity
  have hfst := mul_le_mul hAfirst hAsecond (by positivity : 0 ≤ (3 / 4 : ℝ) * c)
    ((by positivity : 0 ≤ (3 / 4 : ℝ) * a*b).trans hAfirst)
  have hsec := mul_le_mul_of_nonneg_left huSq ha.le
  have hBB := mul_le_mul_of_nonneg_left hbc (show 0 ≤ a*b from mul_nonneg ha.le hb.le)
  rw [hlin]
  nlinarith only [hfst,hsec,hBB,habc]

end TernaryReducedBound


namespace A287616GenusCertificate

open Finset

def value (a b c d e f x y z : ℤ) : ℤ :=
  a*x*x + b*y*y + c*z*z - 2*d*y*z - 2*e*x*z - 2*f*x*y

def residueCount (m : ℕ) (r a b c d e f : ℤ) : ℕ :=
  ((univ : Finset (Fin m × Fin m × Fin m)).filter fun xyz =>
    value a b c d e f xyz.1.val xyz.2.1.val xyz.2.2.val % (m : ℤ) = r).card

def isRepresentative (a b c d e f : ℤ) : Prop :=
  (a = 3 ∧ b = 5 ∧ c = 15 ∧ d = 0 ∧ e = 0 ∧ f = 0) ∨
    (a = 2 ∧ b = 8 ∧ c = 15 ∧ d = 0 ∧ e = 0 ∧ f = 1)

instance (a b c d e f : ℤ) : Decidable (isRepresentative a b c d e f) := by
  unfold isRepresentative
  infer_instance

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 6000 in
private theorem finite_certificate :
    ∀ (aa : Fin 11) (bb : Fin ((1125 / aa.val).sqrt + 1)) (dd : Fin (bb.val + 1))
      (ee ff : Fin (aa.val / 2 + 1)),
      let a : ℤ := aa.val
      let b : ℤ := bb.val
      let d : ℤ := (dd.val : ℤ) - (bb.val : ℤ) / 2
      let e : ℤ := ee.val
      let f : ℤ := ff.val
      let c := (225 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f)
      0 < a → a ≤ b → b ≤ c → a*b*c ≤ 1125 →
      2*|d| ≤ b → 2*e ≤ a → 2*f ≤ a →
      a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 225 →
      residueCount 3 0 a b c d e f = 9 → residueCount 3 1 a b c d e f = 0 →
      residueCount 4 0 a b c d e f = 24 → isRepresentative a b c d e f := by
  intro a
  fin_cases a <;> decide +kernel

theorem classify_reduced {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 1125) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a)
    (hdet : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 225)
    (h30 : residueCount 3 0 a b c d e f = 9)
    (h31 : residueCount 3 1 a b c d e f = 0)
    (h40 : residueCount 4 0 a b c d e f = 24) : isRepresentative a b c d e f := by
  have ha11 : a < 11 := by
    by_contra! h
    have hab121 : 121 ≤ a*b := by
      have hh := mul_le_mul h (h.trans hab) (by norm_num) ha.le
      norm_num at hh
      exact hh
    have hh := mul_le_mul hab121 (h.trans (hab.trans hbc)) (by norm_num) (by positivity : 0 ≤ a*b)
    norm_num at hh
    omega
  have hb0 := ha.le.trans hab
  have hbMax : b.toNat ≤ (1125 / a.toNat).sqrt := by
    rw [Nat.le_sqrt, Nat.le_div_iff_mul_le (by omega : 0 < a.toNat)]
    have h := (mul_le_mul_of_nonneg_left hbc (mul_nonneg ha.le hb0)).trans hprod
    have h' : b*b*a ≤ 1125 := by linarith only [h]
    exact_mod_cast (show ((b.toNat : ℤ) * (b.toNat : ℤ) * (a.toNat : ℤ)) ≤ (1125 : ℤ) by
      simpa only [Int.toNat_of_nonneg hb0, Int.toNat_of_nonneg ha.le] using h')
  have hdL : -(b / 2) ≤ d := by
    have hh := neg_abs_le d
    omega
  have hdU : d ≤ b / 2 := by
    have hh := le_abs_self d
    omega
  have hden : a*b - f*f ≠ 0 := by
    have hff := mul_self_lt_mul_self hf0 (by omega : f < a)
    have hAA := mul_le_mul_of_nonneg_left hab ha.le
    omega
  have hc : (225 + a*d*d + b*e*e + 2*d*e*f) / (a*b - f*f) = c := by
    have h := show 225 + a*d*d + b*e*e + 2*d*e*f = c * (a*b - f*f) by
      linear_combination -hdet
    rw [h, Int.mul_ediv_cancel _ hden]
  let aa : Fin 11 := ⟨a.toNat, by omega⟩
  let bb : Fin ((1125 / aa.val).sqrt + 1) := ⟨b.toNat, Nat.lt_succ_of_le hbMax⟩
  let dd : Fin (bb.val + 1) := ⟨(d+b/2).toNat, by change (d+b/2).toNat < b.toNat + 1; omega⟩
  let ee : Fin (aa.val / 2 + 1) := ⟨e.toNat, by change e.toNat < a.toNat / 2 + 1; omega⟩
  let ff : Fin (aa.val / 2 + 1) := ⟨f.toNat, by change f.toNat < a.toNat / 2 + 1; omega⟩
  have ha' : (aa.val : ℤ) = a := Int.toNat_of_nonneg ha.le
  have hb' : (bb.val : ℤ) = b := Int.toNat_of_nonneg (ha.le.trans hab)
  have hd' : (dd.val : ℤ) - (bb.val : ℤ) / 2 = d := by
    have h : (dd.val : ℤ) = d + b / 2 := Int.toNat_of_nonneg (by omega)
    rw [h,hb']; ring
  have he' : (ee.val : ℤ) = e := Int.toNat_of_nonneg he0
  have hf' : (ff.val : ℤ) = f := Int.toNat_of_nonneg hf0
  have h := finite_certificate aa bb dd ee ff
  dsimp only at h
  rw [hd',ha',hb',he',hf',hc] at h
  exact h ha hab hbc hprod hd he hf hdet h30 h31 h40

open Matrix

def gram (a b c d e f : ℤ) : Matrix (Fin 3) (Fin 3) ℤ :=
  !![a, -f, -e; -f, b, -d; -e, -d, c]

private def tripleEquiv (R : Type*) : R × R × R ≃ (Fin 3 → R) where
  toFun x := ![x.1, x.2.1, x.2.2]
  invFun v := (v 0, v 1, v 2)
  left_inv x := by cases x; rfl
  right_inv v := by funext i; fin_cases i <;> rfl

private def residues (m : ℕ) [NeZero m] : Fin m ≃ ZMod m where
  toFun i := i.val
  invFun x := ⟨x.val, x.val_lt⟩
  left_inv i := Fin.ext (ZMod.val_cast_of_lt i.isLt)
  right_inv x := ZMod.natCast_zmod_val x

private theorem gram_value {m : ℕ} (a b c d e f : ℤ) (x y z : ℕ) :
    let v : Fin 3 → ZMod m := ![(x : ZMod m), (y : ZMod m), (z : ZMod m)]
    v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) =
      (value a b c d e f (x : ℤ) y z : ZMod m) := by
  dsimp only [Matrix.mulVec, dotProduct]
  rw [Fin.sum_univ_three]
  simp only [Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
  change (x : ZMod m) * ((a : ZMod m) * x + (-f : ℤ) * y + (-e : ℤ) * z) +
    (y : ZMod m) * (((-f : ℤ) : ZMod m) * x + (b : ZMod m) * y + (-d : ℤ) * z) +
    (z : ZMod m) * (((-e : ℤ) : ZMod m) * x + ((-d : ℤ) : ZMod m) * y + (c : ZMod m) * z) = _
  push_cast [value]
  ring

theorem residue_count_as_gram {m : ℕ} [NeZero m] {r : ℤ} (hr : 0 ≤ r) (hrm : r < m)
    (a b c d e f : ℤ) : residueCount m r a b c d e f =
      Fintype.card {v : Fin 3 → ZMod m //
        v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ v) = (r : ZMod m)} := by
  let E : Fin m × Fin m × Fin m ≃ (Fin 3 → ZMod m) :=
    ((residues m).prodCongr ((residues m).prodCongr (residues m))).trans (tripleEquiv _)
  unfold residueCount
  rw [← Fintype.card_coe]
  apply Fintype.card_congr (E.subtypeEquiv ?_)
  intro x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  change _ ↔ ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)] ⬝ᵥ
      ((gram a b c d e f).map (Int.castRingHom (ZMod m)) *ᵥ
        ![(x.1.val : ZMod m), (x.2.1.val : ZMod m), (x.2.2.val : ZMod m)]) = (r : ZMod m)
  rw [gram_value, ZMod.intCast_eq_intCast_iff', Int.emod_eq_of_lt hr hrm]

private def matrixEquiv {R : Type*} [CommRing R] (T : Matrix.GeneralLinearGroup (Fin 3) R) :
    (Fin 3 → R) ≃ (Fin 3 → R) where
  toFun v := (T : Matrix _ _ _) *ᵥ v
  invFun v := ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix _ _ _) *ᵥ v
  left_inv v := by
    dsimp only
    have hT : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) *
        (T : Matrix (Fin 3) (Fin 3) R) = 1 := T.inv_val
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]
  right_inv v := by
    dsimp only
    have hT : (T : Matrix (Fin 3) (Fin 3) R) *
        ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) R) : Matrix (Fin 3) (Fin 3) R) = 1 := T.val_inv
    rw [Matrix.mulVec_mulVec, hT, one_mulVec]

theorem card_of_gram_congruence {m : ℕ} [NeZero m] (r : ZMod m)
    (A B : Matrix (Fin 3) (Fin 3) (ZMod m)) (T : Matrix.GeneralLinearGroup (Fin 3) (ZMod m))
    (h : A = (T : Matrix _ _ _)ᵀ * B * (T : Matrix _ _ _)) :
    Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (A *ᵥ v) = r} =
      Fintype.card {v : Fin 3 → ZMod m // v ⬝ᵥ (B *ᵥ v) = r} := by
  apply Fintype.card_congr ((matrixEquiv T).subtypeEquiv ?_)
  intro v
  change v ⬝ᵥ (A *ᵥ v) = r ↔ ((T : Matrix _ _ _) *ᵥ v) ⬝ᵥ (B *ᵥ ((T : Matrix _ _ _) *ᵥ v)) = r
  rw [h, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec, dotProduct_comm]

private theorem descend_congruence {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    {A B : Matrix (Fin 3) (Fin 3) ℤ} (T : Matrix.GeneralLinearGroup (Fin 3) R)
    (h : A.map (Int.castRingHom R) = (T : Matrix _ _ _)ᵀ * B.map (Int.castRingHom R) * (T : Matrix _ _ _)) :
    let U := Matrix.GeneralLinearGroup.map φ T
    A.map (Int.castRingHom S) = (U : Matrix _ _ _)ᵀ * B.map (Int.castRingHom S) * (U : Matrix _ _ _) := by
  dsimp only
  have h' := congrArg φ.mapMatrix h
  rw [map_mul, map_mul] at h'
  have hA : φ.mapMatrix (A.map (Int.castRingHom R)) = A.map (Int.castRingHom S) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  have hB : φ.mapMatrix (B.map (Int.castRingHom R)) = B.map (Int.castRingHom S) := by
    ext i j
    simp [RingHom.mapMatrix_apply, Matrix.map_apply]
  rw [hA, hB] at h'
  exact h'

theorem classify_reduced_padic {a b c d e f : ℤ} (ha : 0 < a) (hab : a ≤ b) (hbc : b ≤ c)
    (hprod : a*b*c ≤ 1125) (hd : 2*|d| ≤ b) (he0 : 0 ≤ e) (he : 2*e ≤ a)
    (hf0 : 0 ≤ f) (hf : 2*f ≤ a) (hdet : (gram a b c d e f).det = 225)
    (hloc : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
      (gram a b c d e f).map (Int.castRingHom ℤ_[p]) =
        (T : Matrix _ _ _)ᵀ * (gram 15 5 3 0 0 0).map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _)) :
    isRepresentative a b c d e f := by
  obtain ⟨T,hT⟩ := hloc 3
  obtain ⟨U,hU⟩ := hloc 2
  let T' := Matrix.GeneralLinearGroup.map (PadicInt.toZMod (p := 3)) T
  let U' := Matrix.GeneralLinearGroup.map (PadicInt.toZModPow (p := 2) 2) U
  have h3 := descend_congruence (PadicInt.toZMod (p := 3)) T hT
  have h4 := descend_congruence (PadicInt.toZModPow (p := 2) 2) U hU
  have hc3 (r : ℤ) (hr : 0 ≤ r) (hlt : r < 3) :
      residueCount 3 r a b c d e f = residueCount 3 r 15 5 3 0 0 0 := by
    rw [residue_count_as_gram hr hlt, residue_count_as_gram hr hlt]
    exact card_of_gram_congruence (r : ZMod 3) _ _ T' h3
  have hc4 : residueCount 4 0 a b c d e f = residueCount 4 0 15 5 3 0 0 0 := by
    rw [residue_count_as_gram (by norm_num) (by norm_num),
      residue_count_as_gram (by norm_num) (by norm_num)]
    exact card_of_gram_congruence ((0 : ℤ) : ZMod 4) _ _ U' h4
  refine classify_reduced ha hab hbc hprod hd he0 he hf0 hf ?_
    ((hc3 0 (by norm_num) (by norm_num)).trans (by decide))
    ((hc3 1 (by norm_num) (by norm_num)).trans (by decide)) (hc4.trans (by decide))
  rw [Matrix.det_fin_three] at hdet
  change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 225 at hdet
  linear_combination hdet

end A287616GenusCertificate


namespace A287616ClassifyGenus

open Matrix Finset
open TernaryBasisReduction
open A287616GenusCertificate (gram)

private theorem gram_eval {R : Type*} [CommRing R] (a b c d e f : ℤ) (v : Fin 3 → R) :
    v ⬝ᵥ ((gram a b c d e f).map (Int.castRingHom R) *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_three, Matrix.map_apply, Int.coe_castRingHom]
  change v 0 * ((a : R) * v 0 + (-f : ℤ) * v 1 + (-e : ℤ) * v 2) +
    v 1 * (((-f : ℤ) : R) * v 0 + (b : R) * v 1 + (-d : ℤ) * v 2) +
    v 2 * (((-e : ℤ) : R) * v 0 + ((-d : ℤ) : R) * v 1 + (c : R) * v 2) = _
  push_cast
  ring

private theorem cast_eval (M : Gram) (v : Fin 3 → ℤ) :
    ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℝ) =
      (fun i => (v i : ℝ)) ⬝ᵥ (M.map (Int.castRingHom ℝ) *ᵥ fun i => (v i : ℝ)) := by
  simp only [Matrix.mulVec, dotProduct, Int.cast_sum, Int.cast_mul, Matrix.map_apply, Int.coe_castRingHom]

private theorem positive_eval {M : Gram} (T : Matrix.GeneralLinearGroup (Fin 3) ℝ)
    (hM : M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _)ᵀ *
      (gram 15 5 3 0 0 0).map (Int.castRingHom ℝ) * (T : Matrix _ _ _))
    (v : Fin 3 → ℤ) (hv : v ≠ 0) : 0 < v ⬝ᵥ (M *ᵥ v) := by
  have h' : 0 < ((v ⬝ᵥ (M *ᵥ v) : ℤ) : ℝ) := by
    rw [cast_eval, hM, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec,
      Matrix.dotProduct_transpose_mulVec, dotProduct_comm, gram_eval]
    let w := (T : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ fun i => (v i : ℝ)
    have hw : w ≠ 0 := by
      intro h
      have he := congrArg (fun x => ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ x) h
      dsimp only [w] at he
      have hmul : ((T⁻¹ : Matrix.GeneralLinearGroup (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ) *
          (T : Matrix (Fin 3) (Fin 3) ℝ) = 1 := T.inv_val
      rw [Matrix.mulVec_mulVec, hmul, Matrix.one_mulVec, Matrix.mulVec_zero] at he
      apply hv
      funext i
      have hi := congrFun he i
      change (v i : ℝ) = 0 at hi
      change v i = 0
      exact_mod_cast hi
    norm_num only [Int.cast_ofNat, Int.cast_zero, mul_zero, zero_mul, sub_zero]
    change 0 < (15 : ℝ) * (w 0)^2 + 5*(w 1)^2 + 3*(w 2)^2
    have hw' : w 0 ≠ 0 ∨ w 1 ≠ 0 ∨ w 2 ≠ 0 := by
      by_contra! h
      apply hw
      funext i
      fin_cases i
      · exact h.1
      · exact h.2.1
      · exact h.2.2
    rcases hw' with h | h | h <;> nlinarith [sq_pos_of_ne_zero h, sq_nonneg (w 0),
      sq_nonneg (w 1), sq_nonneg (w 2)]
  exact_mod_cast h'

private theorem basis_congruence {R : Type*} [CommRing R] {M : Gram} (T : IntegralBasis)
    (S : Matrix.GeneralLinearGroup (Fin 3) R)
    (h : M.map (Int.castRingHom R) = (S : Matrix _ _ _)ᵀ *
      (gram 15 5 3 0 0 0).map (Int.castRingHom R) * (S : Matrix _ _ _)) :
    let U := S * Matrix.GeneralLinearGroup.map (Int.castRingHom R) T
    (changeBasis M T).map (Int.castRingHom R) = (U : Matrix _ _ _)ᵀ *
      (gram 15 5 3 0 0 0).map (Int.castRingHom R) * (U : Matrix _ _ _) := by
  rw [map_change, h]
  simp only [Units.val_mul, transpose_mul, Matrix.mul_assoc]

private theorem eval_gram_int (a b c d e f : ℤ) (v : Fin 3 → ℤ) :
    v ⬝ᵥ (gram a b c d e f *ᵥ v) =
      a*(v 0)^2 + b*(v 1)^2 + c*(v 2)^2 - 2*d*v 1*v 2 - 2*e*v 0*v 2 - 2*f*v 0*v 1 := by
  simpa [Matrix.map_id] using (gram_eval (R := ℤ) a b c d e f v)

theorem classify (M : Gram) (hSymm : M.IsSymm) (hDet : M.det = 225)
    (hReal : ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℝ,
      M.map (Int.castRingHom ℝ) = (T : Matrix _ _ _)ᵀ *
        (gram 15 5 3 0 0 0).map (Int.castRingHom ℝ) * (T : Matrix _ _ _))
    (hLocal : ∀ (p : ℕ) [Fact p.Prime], ∃ T : Matrix.GeneralLinearGroup (Fin 3) ℤ_[p],
      M.map (Int.castRingHom ℤ_[p]) = (T : Matrix _ _ _)ᵀ *
        (gram 15 5 3 0 0 0).map (Int.castRingHom ℤ_[p]) * (T : Matrix _ _ _)) :
    (∃ T : IntegralBasis, ∀ v : Fin 3 → ℤ,
      let w := (T : Gram) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 15*(w 0)^2 + 5*(w 1)^2 + 3*(w 2)^2) ∨
    (∃ T : IntegralBasis, ∀ v : Fin 3 → ℤ,
      let w := (T : Gram) *ᵥ v
      v ⬝ᵥ (M *ᵥ v) = 2*(w 0)^2 - 2*w 0*w 1 + 8*(w 1)^2 + 15*(w 2)^2) := by
  obtain ⟨R,hR⟩ := hReal
  obtain ⟨S,hmin,hab,hbc,hf0,he0⟩ := reduction_basis M (by
    intro v
    by_cases hv : v = 0
    · simp [hv]
    · exact (positive_eval R hR v hv).le)
  let N := changeBasis M S
  have hnSymm := change_symm hSymm S
  have ha : 0 < N 0 0 := by
    have hv : (Pi.single (0 : Fin 3) (1 : ℤ) : Fin 3 → ℤ) ≠ 0 := by
      intro he
      have := congrFun he 0
      simp at this
    have hp := positive_eval (R * Matrix.GeneralLinearGroup.map (Int.castRingHom ℝ) S)
      (basis_congruence S R hR) _ hv
    simpa [dotProduct, Matrix.mulVec, Pi.single, Function.update] using hp
  let a := N 0 0
  let b := N 1 1
  let c := N 2 2
  let d := -N 1 2
  let e := -N 0 2
  let f := -N 0 1
  have hN : N = gram a b c d e f := by
    have h10 : N 1 0 = N 0 1 := congrFun (congrFun hnSymm.eq 0) 1
    have h20 : N 2 0 = N 0 2 := congrFun (congrFun hnSymm.eq 0) 2
    have h21 : N 2 1 = N 1 2 := congrFun (congrFun hnSymm.eq 1) 2
    ext i j
    fin_cases i <;> fin_cases j <;>
      first | rfl | change _ = -(-_) <;> rw [neg_neg] <;> first | rfl | assumption
  have hDetS : (S : Gram).det * (S : Gram).det = 1 := by
    rcases Int.isUnit_iff.mp (Matrix.isUnits_det_units S) with h | h <;> simp [h]
  have hDetN : N.det = 225 := by
    simp only [N, changeBasis, Matrix.det_mul, Matrix.det_transpose, hDet]
    rw [mul_comm ((S : Gram).det) 225, mul_assoc, hDetS, mul_one]
  have hpoly : a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f = 225 := by
    rw [hN, Matrix.det_fin_three] at hDetN
    change a*b*c - a*(-d)*(-d) - (-f)*(-f)*c + (-f)*(-d)*(-e) + (-e)*(-f)*(-d) - (-e)*b*(-e) = 225 at hDetN
    linear_combination hDetN
  have hd : 2*|d| ≤ b := by
    simpa [d,b] using trace_minimal_off_diagonal hnSymm hmin (show (1 : Fin 3) ≠ 2 by decide)
  have he : 2*e ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 2 by decide)
    dsimp [e,a]
    linarith [neg_abs_le (N 0 2)]
  have hf : 2*f ≤ a := by
    have hh := trace_minimal_off_diagonal hnSymm hmin (show (0 : Fin 3) ≠ 1 by decide)
    dsimp [f,a]
    linarith [neg_abs_le (N 0 1)]
  have ht : 2*(d+e+f) ≤ a+b := by
    have hh := trace_minimal_triple hnSymm hmin
    dsimp [a,b,d,e,f]
    linarith
  have hbound : a*b*c ≤ 1125 := by
    have hh : a*b*c ≤ 5 * (a*b*c - a*d*d - b*e*e - c*f*f - 2*d*e*f) := by
      exact_mod_cast TernaryReducedBound.determinant_lower
        (a := (a : ℝ)) (b := (b : ℝ)) (c := (c : ℝ)) (d := (d : ℝ)) (e := (e : ℝ)) (f := (f : ℝ))
        (by exact_mod_cast ha) (by exact_mod_cast hab) (by exact_mod_cast hbc) (by exact_mod_cast hd)
        (by exact_mod_cast neg_nonneg.mpr he0) (by exact_mod_cast neg_nonneg.mpr hf0) (by exact_mod_cast he)
        (by exact_mod_cast hf) (by exact_mod_cast ht)
    rw [hpoly] at hh
    exact hh
  have hrep := A287616GenusCertificate.classify_reduced_padic ha hab hbc hbound hd
    (neg_nonneg.mpr he0) he (neg_nonneg.mpr hf0) hf (by rw [← hN]; exact hDetN) (by
      intro p hp
      obtain ⟨T,hT⟩ := hLocal p
      refine ⟨T * Matrix.GeneralLinearGroup.map (Int.castRingHom ℤ_[p]) S, ?_⟩
      rw [← hN]
      exact basis_congruence S T hT)
  rcases hrep with ⟨h1,h2,h3,h4,h5,h6⟩ | ⟨h1,h2,h3,h4,h5,h6⟩
  · change a = 3 at h1
    change b = 5 at h2
    change c = 15 at h3
    change e = 0 at h5
    change f = 0 at h6
    let P := relabel (Equiv.swap (0 : Fin 3) 2)
    let T := S * P
    have hT : changeBasis M T = gram 15 5 3 0 0 0 := by
      change changeBasis M (S * P) = _
      rw [← change_mul, show changeBasis M S = N from rfl, hN, h1,h2,h3,h4,h5,h6,
        relabel_entries]
      decide
    apply Or.inl
    refine ⟨T⁻¹, fun v => ?_⟩
    have hh : changeBasis (gram 15 5 3 0 0 0) T⁻¹ = M := by
      rw [← hT, change_mul, mul_inv_cancel, change_one]
    rw [← hh, eval_change]
    simpa only [Int.cast_ofNat, Int.cast_zero, mul_zero, zero_mul, sub_zero] using
      eval_gram_int 15 5 3 0 0 0 ((T⁻¹ : IntegralBasis) *ᵥ v)
  · change a = 2 at h1
    change b = 8 at h2
    change c = 15 at h3
    change e = 0 at h5
    change f = 1 at h6
    rw [h1,h2,h3,h4,h5,h6] at hN
    apply Or.inr
    refine ⟨S⁻¹, fun v => ?_⟩
    have hh : changeBasis (gram 2 8 15 0 0 1) S⁻¹ = M := by
      rw [← hN]
      change changeBasis (changeBasis M S) S⁻¹ = M
      rw [change_mul, mul_inv_cancel, change_one]
    rw [← hh, eval_change]
    have hh := eval_gram_int 2 8 15 0 0 1 ((S⁻¹ : IntegralBasis) *ᵥ v)
    linear_combination hh

end A287616ClassifyGenus


open Matrix

private theorem diagonal_progression_value {K : Type*} [CommRing K] (a b c : K) :
    (![a, b, c] : Fin 3 → K) ⬝ᵥ
      (A287616GenusTransport.baseGram.map (Int.castRingHom K) *ᵥ ![a, b, c]) =
      15 * a ^ 2 + 5 * b ^ 2 + 3 * c ^ 2 := by
  simp [A287616GenusTransport.baseGram, Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  ring
theorem subH1 : OMA.R_OeisA287616_conjecture_R1_H1_R1.H1 := by
  intro n
  let Q := A287616GenusTransport.baseGram
  let m := 120 * (n : ℤ) + 23
  have hQ : Q.IsSymm := by
    change Qᵀ = Q
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  have hm : m ≠ 0 := by dsimp [m]; positivity
  obtain ⟨a, b, c, hr⟩ := A287616RationalProgression.rational_rep_120n_add_23 n
  have hrat : ∃ r : Fin 3 → ℚ, r ⬝ᵥ (Q.map (Int.castRingHom ℚ) *ᵥ r) = (m : ℚ) := by
    refine ⟨![a, b, c], (diagonal_progression_value a b c).trans ?_⟩
    simpa [m] using hr
  have hp (p : ℕ) [Fact p.Prime] : ∃ y : Fin 3 → ℤ_[p],
      y ⬝ᵥ (Q.map (Int.castRingHom ℤ_[p]) *ᵥ y) = (m : ℤ_[p]) ∧ ∃ i, IsUnit (y i) := by
    have h := if hd : p ∣ 30 then A287616SmallPrimes.smallPrimes n p hd
      else A287616SmallPrimes.otherPrimes n p hd
    obtain ⟨d, e, f, hd, hu⟩ := h
    refine ⟨![d, e, f], (diagonal_progression_value d e f).trans ?_, ?_⟩
    · simpa [m] using hd
    · rcases hu with h | h | h
      · exact ⟨0, h⟩
      · exact ⟨1, h⟩
      · exact ⟨2, h⟩
  obtain ⟨M, v, hs, hre, hloc, hv, hprim⟩ :=
    PrimitiveGenusAssembly.integral_genus_from_rational_and_primitive_local Q hQ m hm hrat hp
  have hgen : A287616GenusTransport.InGenus M := ⟨hs, hre, hloc⟩
  have hdet := A287616GenusTransport.genus_det hgen
  rcases A287616ClassifyGenus.classify M hs hdet hre hloc with ⟨T, hT⟩ | ⟨T, hT⟩
  · exact Or.inl ⟨_, _, _, (hT v).symm.trans hv, A287616GenusTransport.primitive_mulVec T v hprim⟩
  · exact Or.inr ⟨_, _, _, (hT v).symm.trans hv, A287616GenusTransport.primitive_mulVec T v hprim⟩

-- `H2`, carried verbatim from `proofs/OeisA287616.conjecture.R1.H1.R1.H2.lean`.
-- Step OeisA287616.conjecture.R1.H1.R1.H2: hypothesis H2 of reduction OeisA287616.conjecture.R1.H1.R1


namespace OMA

theorem gcd_one_of (x y z : ℤ)
    (h : ∀ p : ℕ, p.Prime → (p : ℤ) ∣ x → (p : ℤ) ∣ y → (p : ℤ) ∣ z → False) :
    Int.gcd x (Int.gcd y z) = 1 := by
  by_contra hne
  obtain ⟨p, hp, hpd⟩ := Nat.exists_prime_and_dvd hne
  have hpd2 : (p : ℤ) ∣ (Int.gcd x (Int.gcd y z) : ℤ) := Int.natCast_dvd_natCast.2 hpd
  have h1 : (p : ℤ) ∣ x := hpd2.trans (Int.gcd_dvd_left _ _)
  have h2 : (p : ℤ) ∣ (Int.gcd y z : ℤ) := hpd2.trans (Int.gcd_dvd_right _ _)
  exact h p hp h1 (h2.trans (Int.gcd_dvd_left _ _)) (h2.trans (Int.gcd_dvd_right _ _))

theorem step (N x y z x1 y1 z1 a1 b1 a2 b2 b3 c3 : ℤ) (hN3 : ¬ (3 : ℤ) ∣ N)
    (hg1 : 2 * x1 ^ 2 - 2 * x1 * y1 + 8 * y1 ^ 2 + 15 * z1 ^ 2 = N)
    (h1 : 3 * y = a1 * y1 + b1 * z1) (h2 : 3 * z = a2 * y1 + b2 * z1)
    (h3 : 3 * x = 3 * x1 + b3 * y1 + c3 * z1)
    (hgcd : Int.gcd x (Int.gcd y z) = 1) : Int.gcd x1 (Int.gcd y1 z1) = 1 := by
  apply OMA.gcd_one_of
  intro p hp hx1 hy1 hz1
  have hp3 : p ≠ 3 := by
    rintro rfl
    apply hN3
    have hx3 : (3 : ℤ) ∣ x1 := by exact_mod_cast hx1
    have hy3 : (3 : ℤ) ∣ y1 := by exact_mod_cast hy1
    have hz3 : (3 : ℤ) ∣ z1 := by exact_mod_cast hz1
    have e : 2 * x1 ^ 2 - 2 * x1 * y1 + 8 * y1 ^ 2 + 15 * z1 ^ 2 =
        x1 * (2 * x1 - 2 * y1) + y1 * (8 * y1) + z1 * (15 * z1) := by ring
    rw [← hg1, e]
    exact dvd_add (dvd_add (Dvd.dvd.mul_right hx3 _) (Dvd.dvd.mul_right hy3 _))
      (Dvd.dvd.mul_right hz3 _)
  have hpp : Prime (p : ℤ) := Nat.prime_iff_prime_int.1 hp
  have hnot3 : ¬ (p : ℤ) ∣ 3 := by
    intro hd
    have hd2 : p ∣ 3 := by exact_mod_cast hd
    exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).1 hd2)
  have hy : (p : ℤ) ∣ y := by
    have hd : (p : ℤ) ∣ 3 * y := by
      rw [h1]
      exact dvd_add (Dvd.dvd.mul_left hy1 _) (Dvd.dvd.mul_left hz1 _)
    exact (hpp.dvd_or_dvd hd).resolve_left hnot3
  have hz : (p : ℤ) ∣ z := by
    have hd : (p : ℤ) ∣ 3 * z := by
      rw [h2]
      exact dvd_add (Dvd.dvd.mul_left hy1 _) (Dvd.dvd.mul_left hz1 _)
    exact (hpp.dvd_or_dvd hd).resolve_left hnot3
  have hx : (p : ℤ) ∣ x := by
    have hd : (p : ℤ) ∣ 3 * x := by
      rw [h3]
      exact dvd_add (dvd_add (Dvd.dvd.mul_left hx1 _) (Dvd.dvd.mul_left hy1 _))
        (Dvd.dvd.mul_left hz1 _)
    exact (hpp.dvd_or_dvd hd).resolve_left hnot3
  have hd : (p : ℤ) ∣ (Int.gcd x (Int.gcd y z) : ℤ) := Int.dvd_coe_gcd hx (Int.dvd_coe_gcd hy hz)
  rw [hgcd] at hd
  have hd2 : p ∣ 1 := by exact_mod_cast hd
  exact hp.one_lt.ne' (Nat.dvd_one.1 hd2)

theorem main (N : ℤ) (hN3 : ¬ (3 : ℤ) ∣ N) : ∀ (k : ℕ) (x y0 z0 : ℤ),
    2 * x ^ 2 - 2 * x * (3 ^ k * y0) + 8 * (3 ^ k * y0) ^ 2 + 15 * (3 ^ k * z0) ^ 2 = N →
    Int.gcd x (Int.gcd (3 ^ k * y0) (3 ^ k * z0)) = 1 → ¬ ((3 : ℤ) ∣ y0 ∧ (3 : ℤ) ∣ z0) →
    ∃ x' y' z' : ℤ, 2 * x' ^ 2 - 2 * x' * y' + 8 * y' ^ 2 + 15 * z' ^ 2 = N ∧
      Int.gcd x' (Int.gcd y' z') = 1 ∧ ¬ ((3 : ℤ) ∣ y' ∧ (3 : ℤ) ∣ z') := by
  intro k
  induction k with
  | zero =>
    intro x y0 z0 hg hgcd hnd
    refine ⟨x, y0, z0, ?_, ?_, hnd⟩
    · simpa using hg
    · simpa using hgcd
  | succ k ih =>
    intro x y0 z0 hg hgcd hnd
    by_cases hc : (3 : ℤ) ∣ y0 - z0
    · have hg1 : 2 * (x - 3 ^ k * (y0 - 2 * z0)) ^ 2 -
          2 * (x - 3 ^ k * (y0 - 2 * z0)) * (3 ^ k * (y0 + 4 * z0)) +
          8 * (3 ^ k * (y0 + 4 * z0)) ^ 2 + 15 * (3 ^ k * (-2 * y0 + z0)) ^ 2 = N := by
        rw [← hg]
        ring
      refine ih (x - 3 ^ k * (y0 - 2 * z0)) (y0 + 4 * z0) (-2 * y0 + z0) hg1 ?_ ?_
      · exact OMA.step N x (3 ^ (k + 1) * y0) (3 ^ (k + 1) * z0) _ _ _ 1 (-4) 2 1 (-1) (-2)
          hN3 hg1 (by ring) (by ring) (by ring) hgcd
      · rintro ⟨h1, h2⟩
        apply hnd
        constructor <;> omega
    · have hg1 : 2 * (x - 3 ^ k * (y0 + 2 * z0)) ^ 2 -
          2 * (x - 3 ^ k * (y0 + 2 * z0)) * (3 ^ k * (y0 - 4 * z0)) +
          8 * (3 ^ k * (y0 - 4 * z0)) ^ 2 + 15 * (3 ^ k * (2 * y0 + z0)) ^ 2 = N := by
        rw [← hg]
        ring
      refine ih (x - 3 ^ k * (y0 + 2 * z0)) (y0 - 4 * z0) (2 * y0 + z0) hg1 ?_ ?_
      · exact OMA.step N x (3 ^ (k + 1) * y0) (3 ^ (k + 1) * z0) _ _ _ 1 4 (-2) 1 (-1) 2
          hN3 hg1 (by ring) (by ring) (by ring) hgcd
      · rintro ⟨h1, h2⟩
        apply hc
        omega

theorem decomp : ∀ (m : ℕ) (y z : ℤ), y.natAbs + z.natAbs = m → (y ≠ 0 ∨ z ≠ 0) →
    ∃ (k : ℕ) (y0 z0 : ℤ), y = 3 ^ k * y0 ∧ z = 3 ^ k * z0 ∧ ¬ ((3 : ℤ) ∣ y0 ∧ (3 : ℤ) ∣ z0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | _ m ih =>
    intro y z hm hne
    by_cases hd : (3 : ℤ) ∣ y ∧ (3 : ℤ) ∣ z
    · obtain ⟨⟨Y, rfl⟩, ⟨Z, rfl⟩⟩ := hd
      have hne2 : Y ≠ 0 ∨ Z ≠ 0 := by omega
      have hlt : Y.natAbs + Z.natAbs < m := by omega
      obtain ⟨k, y0, z0, hy, hz, hnd⟩ := ih _ hlt Y Z rfl hne2
      refine ⟨k + 1, y0, z0, ?_, ?_, hnd⟩
      · rw [hy]
        ring
      · rw [hz]
        ring
    · exact ⟨0, y, z, by simp, by simp, hd⟩

end OMA
theorem subH2 : OMA.R_OeisA287616_conjecture_R1_H1_R1.H2 := by
  unfold OMA.R_OeisA287616_conjecture_R1_H1_R1.H2
  intro n x y z hg hgcd _ _
  have hN3 : ¬ (3 : ℤ) ∣ 120 * (n : ℤ) + 23 := by omega
  have hne : y ≠ 0 ∨ z ≠ 0 := by
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    obtain ⟨hy0, hz0⟩ := hcon
    rw [hy0, hz0] at hg
    have h2 : 2 * x ^ 2 = 120 * (n : ℤ) + 23 := by
      rw [← hg]
      ring
    generalize x ^ 2 = t at h2
    omega
  obtain ⟨k, y0, z0, hy, hz, hnd⟩ := OMA.decomp _ y z rfl hne
  rw [hy, hz] at hg hgcd
  exact OMA.main (120 * (n : ℤ) + 23) hN3 k x y0 z0 hg hgcd hnd

/-!
The remaining mixed-parity case becomes all odd in at most three moves.
First match divisibility of the first and third coordinates by 3 using
Pvw if necessary. Then Puw changes the first coordinate to even, and
Puv produces three odd coordinates. All moves preserve the quadratic
form and primitive gcd; the all-odd state has strictly smaller rank.

The basic gcd, Puv, and residue helpers are adapted from PR 8167.
The moves originate in Cao et al., arXiv:2606.26035, Lemma 8.
The new three-move parity argument is verified below.
-/

namespace OMA.PolygonalOdd

private theorem q0 {n x y z d : ℕ} {u v w a b c : ℤ}
    (hd : d = 2 ∨ d = 3 ∨ d = 4)
    (hn : 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23)
    (hprim : Int.gcd u (Int.gcd v w) = 1)
    (hx : x = a.natAbs) (hy : y = b.natAbs) (hz : z = c.natAbs)
    (hback : ∀ p : ℤ, p ∣ a → p ∣ b → p ∣ c →
      p ∣ (d : ℤ) * u ∧ p ∣ (d : ℤ) * v ∧ p ∣ (d : ℤ) * w) :
    x.gcd (y.gcd z) = 1 := by
  refine Nat.eq_one_iff_not_exists_prime_dvd.mpr ?_
  intro p hp hpg
  have px := Nat.dvd_trans hpg (Nat.gcd_dvd_left x (y.gcd z))
  have pyz := Nat.dvd_trans hpg (Nat.gcd_dvd_right x (y.gcd z))
  have py := Nat.dvd_trans pyz (Nat.gcd_dvd_left y z)
  have pz := Nat.dvd_trans pyz (Nat.gcd_dvd_right y z)
  have pq : p ∣ 120 * n + 23 := by
    rw [← hn]
    have dx : p ∣ 15 * x ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left px x) 15
    have dy : p ∣ 5 * y ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left py y) 5
    have dz : p ∣ 3 * z ^ 2 := by
      simpa only [pow_two] using dvd_mul_of_dvd_right (dvd_mul_of_dvd_left pz z) 3
    exact Nat.dvd_add (Nat.dvd_add dx dy) dz
  have hp2 : p ≠ 2 := fun he => (by omega : ¬ 2 ∣ 120 * n + 23) (he ▸ pq)
  have hp3 : p ≠ 3 := fun he => (by omega : ¬ 3 ∣ 120 * n + 23) (he ▸ pq)
  have hpd : ¬ (p : ℤ) ∣ (d : ℤ) := by
    intro h
    have hn : p ∣ d := by exact_mod_cast h
    rcases hd with rfl | rfl | rfl
    · exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hn)
    · exact hp3 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_three).mp hn)
    · have htwo : p ∣ 2 := (hp.dvd_mul.1 (show p ∣ 2 * 2 from hn)).elim id id
      exact hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp htwo)
  have pin : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have ha : (p : ℤ) ∣ a := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hx] using px)
  have hb : (p : ℤ) ∣ b := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hy] using py)
  have hc : (p : ℤ) ∣ c := by
    exact Int.ofNat_dvd_left.mpr (by simpa only [hz] using pz)
  obtain ⟨hu, hv, hw⟩ := hback p ha hb hc
  have h := Int.dvd_gcd ((pin.dvd_mul.1 hu).resolve_left hpd)
    (Int.dvd_coe_gcd ((pin.dvd_mul.1 hv).resolve_left hpd) ((pin.dvd_mul.1 hw).resolve_left hpd))
  rw [hprim] at h
  exact hp.not_dvd_one h

private theorem q1 (u v w : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (u : ℤ) % 2 = ((v : ℤ) * s) % 2)
    (n : ℕ) (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := ((u : ℤ) + (v : ℤ) * s) / 2
    let b := (3 * (u : ℤ) - (v : ℤ) * s) / 2
    15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 23 ∧
      a.natAbs.gcd (b.natAbs.gcd w) = 1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (U + V * s) / 2
  let b := (3 * U - V * s) / 2
  have ha : 2 * a = U + V * s := by dsimp [a, U, V]; omega
  have hb : 2 * b = 3 * U - V * s := by dsimp [b, U, V]; omega
  have hn' : 15 * U ^ 2 + 5 * V ^ 2 + 3 * W ^ 2 = 120 * (n : ℤ) + 23 := by
    dsimp [U, V, W]; exact_mod_cast hn
  have hsq : s ^ 2 = 1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hn'' : 15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 = 120 * (n : ℤ) + 23 := by
    have hscaled : 4 * (15 * a ^ 2 + 5 * b ^ 2 + 3 * W ^ 2 - (120 * (n : ℤ) + 23)) = 0 := by
      linear_combination 15 * (2 * a + (U + V * s)) * ha +
        5 * (2 * b + (3 * U - V * s)) * hb + 4 * hn' + 20 * V ^ 2 * hsq
    omega
  have hnat : 15 * a.natAbs ^ 2 + 5 * b.natAbs ^ 2 + 3 * w ^ 2 = 120 * n + 23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ) ^ 2 = x ^ 2 := by simp
    exact_mod_cast (show 15 * (a.natAbs : ℤ) ^ 2 + 5 * (b.natAbs : ℤ) ^ 2 + 3 * (w : ℤ) ^ 2 =
      120 * (n : ℤ) + 23 by simpa only [hcast] using hn'')
  have hprim' : Int.gcd U (Int.gcd V W) = 1 := by simpa [U, V, W] using hprim
  refine ⟨hnat, q0 (d := 2) (a := a) (b := b) (c := W)
    (Or.inl rfl) hnat hprim' rfl rfl rfl ?_⟩
  intro p hpa hpb hpc
  have h1 : 2 * U = a + b := by omega
  have h2 : 2 * (V * s) = 3 * a - b := by omega
  refine ⟨h1 ▸ dvd_add hpa hpb, ?_, dvd_mul_of_dvd_right hpc 2⟩
  have hps : p ∣ 2 * (V * s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpa 3) hpb
  rcases hs with h | h
  · simpa [h] using hps
  · simpa [h] using hps


private theorem q2 {z : ℤ} (hz : z % 2 = 1) : z.natAbs % 2 = 1 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

private theorem q3 (x : ℕ) :
    x ^ 2 % 8 = if x % 2 = 1 then 1 else if x % 4 = 2 then 4 else 0 := by
  rw [Nat.pow_mod, show x % 2 = (x % 8) % 2 by omega,
    show x % 4 = (x % 8) % 4 by omega]
  have he : x % 8 = 0 ∨ x % 8 = 1 ∨ x % 8 = 2 ∨ x % 8 = 3 ∨
      x % 8 = 4 ∨ x % 8 = 5 ∨ x % 8 = 6 ∨ x % 8 = 7 := by omega
  rcases he with he | he | he | he | he | he | he | he <;> rw [he] <;> decide

set_option maxHeartbeats 4000000 in
private theorem q4 {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hu : u % 2 = 0) : v % 2 = 0 ∧ w % 2 = 1 ∧ (u + v) % 4 = 2 := by
  have h8 : (15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2) % 8 = 7 := by rw [hn]; omega
  have U := q3 u
  have V := q3 v
  have W := q3 w
  simp only [hu, Nat.zero_ne_one, if_false] at U
  by_cases hu4 : u % 4 = 2 <;> simp only [hu4, if_true, if_false] at U <;>
    by_cases hv : v % 2 = 1 <;> simp only [hv, if_true, if_false] at V <;>
    by_cases hv4 : v % 4 = 2 <;> (try simp only [hv4, if_true, if_false] at V) <;>
    by_cases hw : w % 2 = 1 <;> simp only [hw, if_true, if_false] at W <;>
    by_cases hw4 : w % 4 = 2 <;> (try simp only [hw4, if_true, if_false] at W) <;> omega

private theorem q5 {n u v w : ℕ}
    (hn : 15 * u ^ 2 + 5 * v ^ 2 + 3 * w ^ 2 = 120 * n + 23)
    (hprim : u.gcd (v.gcd w) = 1) (hu : u % 2 = 0) :
    ∃ x y z : ℕ, 15 * x ^ 2 + 5 * y ^ 2 + 3 * z ^ 2 = 120 * n + 23 ∧
      x.gcd (y.gcd z) = 1 ∧ x % 2 = 1 ∧ y % 2 = 1 ∧ z % 2 = 1 := by
  obtain ⟨hv, hw, hs⟩ := q4 hn hu
  have he : (u : ℤ) % 2 = ((v : ℤ) * 1) % 2 := by omega
  obtain ⟨hq, hp⟩ := q1 u v w 1 (Or.inl rfl) he n hn hprim
  refine ⟨_, _, w, hq, hp, q2 ?_, q2 ?_, hw⟩ <;>
    simp only [mul_one] <;> omega


set_option maxHeartbeats 2000000 in
private theorem q6 (u v w : ℕ) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (he : (u : ℤ) % 3 = ((w : ℤ) * s) % 3)
    (n : ℕ) (hn : 15*u^2 + 5*v^2 + 3*w^2 = 120*n+23)
    (hprim : u.gcd (v.gcd w) = 1) :
    let a := (2*(u : ℤ)+(w : ℤ)*s)/3
    let c := (5*(u : ℤ)-2*((w : ℤ)*s))/3
    15*a.natAbs^2+5*v^2+3*c.natAbs^2=120*n+23 ∧
      a.natAbs.gcd (v.gcd c.natAbs)=1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let a := (2*U+W*s)/3
  let c := (5*U-2*(W*s))/3
  have ha : 3*a=2*U+W*s := by dsimp [a,U,W]; omega
  have hc : 3*c=5*U-2*(W*s) := by dsimp [c,U,W]; omega
  have hn' : 15*U^2+5*V^2+3*W^2=120*(n : ℤ)+23 := by
    dsimp [U,V,W]; exact_mod_cast hn
  have hsq : s^2=1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hq : 15*a^2+5*V^2+3*c^2=120*(n : ℤ)+23 := by
    have hh : 9*(15*a^2+5*V^2+3*c^2-(120*(n : ℤ)+23))=0 := by
      linear_combination 15*(3*a+(2*U+W*s))*ha +
        3*(3*c+(5*U-2*(W*s)))*hc + 9*hn' + 27*W^2*hsq
    omega
  have hnat : 15*a.natAbs^2+5*v^2+3*c.natAbs^2=120*n+23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ)^2=x^2 := by simp
    exact_mod_cast (show 15*(a.natAbs : ℤ)^2+5*(v : ℤ)^2+3*(c.natAbs : ℤ)^2=
      120*(n : ℤ)+23 by simpa only [hcast] using hq)
  have hp : Int.gcd U (Int.gcd V W)=1 := by simpa [U,V,W] using hprim
  refine ⟨hnat, q0 (d:=3) (a:=a) (b:=V) (c:=c)
    (Or.inr (Or.inl rfl)) hnat hp rfl rfl rfl ?_⟩
  intro p hpa hpv hpc
  have h1 : 3*U=2*a+c := by omega
  have h2 : 3*(W*s)=5*a-2*c := by omega
  refine ⟨h1 ▸ dvd_add (dvd_mul_of_dvd_right hpa 2) hpc,
    dvd_mul_of_dvd_right hpv 3, ?_⟩
  have hps : p ∣ 3*(W*s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpa 5)
    (dvd_mul_of_dvd_right hpc 2)
  rcases hs with h | h <;> simpa [h] using hps

set_option maxHeartbeats 2000000 in
private theorem q7 (u v w : ℕ) (s : ℤ) (hs : s=1 ∨ s = -1)
    (he : (v : ℤ)%4=((w : ℤ)*s)%4)
    (n : ℕ) (hn : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hprim : u.gcd (v.gcd w)=1) :
    let b := ((v : ℤ)+3*((w : ℤ)*s))/4
    let c := (5*(v : ℤ)-(w : ℤ)*s)/4
    15*u^2+5*b.natAbs^2+3*c.natAbs^2=120*n+23 ∧
      u.gcd (b.natAbs.gcd c.natAbs)=1 := by
  dsimp
  let U : ℤ := u
  let V : ℤ := v
  let W : ℤ := w
  let b := (V+3*(W*s))/4
  let c := (5*V-W*s)/4
  have hb : 4*b=V+3*(W*s) := by dsimp [b,V,W]; omega
  have hc : 4*c=5*V-W*s := by dsimp [c,V,W]; omega
  have hn' : 15*U^2+5*V^2+3*W^2=120*(n : ℤ)+23 := by
    dsimp [U,V,W]; exact_mod_cast hn
  have hsq : s^2=1 := hs.elim (fun h => by simp [h]) (fun h => by simp [h])
  have hq : 15*U^2+5*b^2+3*c^2=120*(n : ℤ)+23 := by
    have hh : 16*(15*U^2+5*b^2+3*c^2-(120*(n : ℤ)+23))=0 := by
      linear_combination 5*(4*b+(V+3*(W*s)))*hb +
        3*(4*c+(5*V-W*s))*hc + 16*hn' + 48*W^2*hsq
    omega
  have hnat : 15*u^2+5*b.natAbs^2+3*c.natAbs^2=120*n+23 := by
    have hcast (x : ℤ) : (x.natAbs : ℤ)^2=x^2 := by simp
    exact_mod_cast (show 15*(u : ℤ)^2+5*(b.natAbs : ℤ)^2+3*(c.natAbs : ℤ)^2=
      120*(n : ℤ)+23 by simpa only [hcast] using hq)
  have hp : Int.gcd U (Int.gcd V W)=1 := by simpa [U,V,W] using hprim
  refine ⟨hnat, q0 (d:=4) (a:=U) (b:=b) (c:=c)
    (Or.inr (Or.inr rfl)) hnat hp rfl rfl rfl ?_⟩
  intro p hpu hpb hpc
  have h1 : 4*V=b+3*c := by omega
  have h2 : 4*(W*s)=5*b-c := by omega
  refine ⟨dvd_mul_of_dvd_right hpu 4,
    h1 ▸ dvd_add hpb (dvd_mul_of_dvd_right hpc 3), ?_⟩
  have hps : p ∣ 4*(W*s) := h2 ▸ dvd_sub (dvd_mul_of_dvd_right hpb 5) hpc
  rcases hs with h | h <;> simpa [h] using hps

private theorem q8 {z : ℤ} (hz : z % 2 = 0) : z.natAbs % 2 = 0 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

private theorem q9 (z : ℤ) : z.natAbs % 3 = 0 ↔ z % 3 = 0 := by
  rcases le_total 0 z with hp | hn
  · have he := Int.natAbs_of_nonneg hp
    omega
  · have he := Int.ofNat_natAbs_of_nonpos hn
    omega

private theorem q10 (a b : ℕ) (hzero : a%3=0 ↔ b%3=0) :
    ∃ s : ℤ, (s=1 ∨ s = -1) ∧ (a : ℤ)%3=((b : ℤ)*s)%3 := by
  by_cases he : (a : ℤ)%3=(b : ℤ)%3
  · exact ⟨1, Or.inl rfl, by simpa using he⟩
  · refine ⟨-1, Or.inr rfl, ?_⟩
    simp only [mul_neg, mul_one]
    omega

private theorem q11 {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+23) : v%3≠0 := by
  intro hv
  have h := congrArg (fun x : ℕ => x%3) hn
  norm_num [Nat.add_mod, Nat.mul_mod, Nat.pow_mod, hv] at h

set_option maxHeartbeats 4000000 in
private theorem q12 {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hu : u%2=1) (hnot : ¬ (u%2=1 ∧ v%2=1 ∧ w%2=1)) :
    v%2=0 ∧ w%2=0 ∧ v%4=w%4 := by
  have h8 : (15*u^2+5*v^2+3*w^2)%8=7 := by rw [hn]; omega
  have U := q3 u
  have V := q3 v
  have W := q3 w
  simp only [hu, if_true] at U
  by_cases hv : v%2=1 <;> simp only [hv, if_true, if_false] at V <;>
    by_cases hv4 : v%4=2 <;> (try simp only [hv4, if_true, if_false] at V) <;>
    by_cases hw : w%2=1 <;> simp only [hw, if_true, if_false] at W <;>
    by_cases hw4 : w%4=2 <;> (try simp only [hw4, if_true, if_false] at W) <;> omega

private theorem q13 {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hprim : u.gcd (v.gcd w)=1) (hw : w%2=0)
    (hz : u%3=0 ↔ w%3=0) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  obtain ⟨s, hs, he⟩ := q10 u w hz
  obtain ⟨hq, hp⟩ := q6 u v w s hs he n hn hprim
  apply q5 hq hp
  apply q8
  rcases hs with rfl | rfl <;> simp only [mul_one, mul_neg] at * <;> omega

set_option maxHeartbeats 4000000 in
theorem q14 {n u v w : ℕ}
    (hn : 15*u^2+5*v^2+3*w^2=120*n+23)
    (hprim : u.gcd (v.gcd w)=1) (hu : u%2=1) :
    ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
  by_cases hall : u%2=1 ∧ v%2=1 ∧ w%2=1
  · exact ⟨u,v,w,hn,hprim,hall⟩
  obtain ⟨hv, hw, h4⟩ := q12 hn hu hall
  by_cases hzero : u%3=0 ↔ w%3=0
  · exact q13 hn hprim hw hzero
  have hv3 := q11 hn
  obtain ⟨s, hs, hfix⟩ : ∃ s : ℤ, (s=1 ∨ s = -1) ∧
      ((5*(v : ℤ)-(w : ℤ)*s)%3=0 ↔ u%3=0) := by
    by_cases hu3 : u%3=0
    · have hw3 : w%3≠0 := by tauto
      have h53 : (5*v)%3≠0 := by omega
      obtain ⟨s, hs, he⟩ := q10 (5*v) w (by tauto)
      refine ⟨s,hs,?_⟩
      norm_num only [Nat.cast_mul, Nat.cast_ofNat] at he
      omega
    · have hw3 : w%3=0 := by tauto
      refine ⟨1,Or.inl rfl,?_⟩
      simp only [mul_one]
      omega
  have he4 : (v : ℤ)%4=((w : ℤ)*s)%4 := by
    rcases hs with rfl | rfl <;> simp only [mul_one, mul_neg] <;> omega
  obtain ⟨hq,hp⟩ := q7 u v w s hs he4 n hn hprim
  let b : ℤ := ((v : ℤ)+3*((w : ℤ)*s))/4
  let c : ℤ := (5*(v : ℤ)-(w : ℤ)*s)/4
  have hc : 4*c=5*(v : ℤ)-(w : ℤ)*s := by dsimp [c]; omega
  have hc3 : c.natAbs%3=0 ↔ u%3=0 := by
    rw [q9]
    omega
  change 15*u^2+5*b.natAbs^2+3*c.natAbs^2=120*n+23 at hq
  change u.gcd (b.natAbs.gcd c.natAbs)=1 at hp
  by_cases hnew : u%2=1 ∧ b.natAbs%2=1 ∧ c.natAbs%2=1
  · exact ⟨u,b.natAbs,c.natAbs,hq,hp,hnew⟩
  · obtain ⟨_,hw',_⟩ := q12 hq hu hnew
    exact q13 hq hp hw' hc3.symm


end OMA.PolygonalOdd

/-!
# Odd representations for A287616

Step OeisA287616.conjecture.R1.H2.R1.H2 by @jmillertasirio.

The ternary form and the initial search moves come from Cao, Guo, Qiu, Feng and
Gao, arXiv:2606.26035. Here we prove the stronger assertion that any primitive
odd representation of 120n+23 gives a primitive positive one in the desired
residue classes. This suffices for the rank in the merged reduction.

Orient the signs of v and w by their residues modulo 6 and 10. Under the
hypothesis of failure every oriented point has v < 0 or w < 0. The middle
coordinate v is a unit modulo 144 and 432. We track classes (u/v,w/v)
modulo these integers, choosing the sign of u to make u/v equal to 1 mod 4.

The invariant Valid says every marked class is impossible. A certificate may
split a class into two or three sublattices. Its leaves use two arguments.

* Every possible projection of a legal image is already excluded.
* Several legal images give incompatible sign conditions. At an internal
  node of the sign tree, at least one of two linear forms must be strictly
  negative. Every leaf gives a nonnegative linear combination of the chosen
  forms that vanishes, with a positive coefficient on the last choice.

There are also closed paths. A checked matrix identity gives an integral
recurrence for successive points. Each step raises the power of two dividing
the differences on a tail of this bounded sequence. Thus some point is fixed.
A rank-one update identifies the fixed line, and primitivity determines the
norm. For each possible norm a positive representation is checked directly.

All data below are untrusted inputs. Each isometry, congruence, linear
dependency, path and fixed-point argument is checked inside Lean.
-/

namespace OddOrbit

/- ## Vectors, row matrices and the legal image test -/

structure V where
  x : ℤ
  y : ℤ
  z : ℤ
  deriving DecidableEq

structure M where
  u : V
  v : V
  w : V
  deriving DecidableEq

def V.dot (u t : V) : ℤ := u.x*t.x + u.y*t.y + u.z*t.z

def V.sub (r s : V) : V := ⟨r.x-s.x, r.y-s.y, r.z-s.z⟩

def V.scale (r : V) (s : ℤ) : V := ⟨r.x*s, r.y*s, r.z*s⟩

def V.add (r s : V) : V := ⟨r.x+s.x, r.y+s.y, r.z+s.z⟩

def V.zero : V := ⟨0,0,0⟩

def M.ev (A : M) (t : V) : V := ⟨A.u.dot t, A.v.dot t, A.w.dot t⟩

def M.c₁ (A : M) : V := ⟨A.u.x, A.v.x, A.w.x⟩
def M.c₂ (A : M) : V := ⟨A.u.y, A.v.y, A.w.y⟩
def M.c₃ (A : M) : V := ⟨A.u.z, A.v.z, A.w.z⟩
def V.row (r : V) (A : M) : V := ⟨r.dot A.c₁, r.dot A.c₂, r.dot A.c₃⟩
def M.mul (A B : M) : M := ⟨A.u.row B, A.v.row B, A.w.row B⟩
def M.scale (A : M) (k : ℤ) : M := ⟨A.u.scale k, A.v.scale k, A.w.scale k⟩
def M.sub (A B : M) : M := ⟨A.u.sub B.u, A.v.sub B.v, A.w.sub B.w⟩

def ident : M := ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨0,0,1⟩⟩

def V.cross (x y : V) : V :=
  ⟨x.y*y.z - x.z*y.y, x.z*y.x - x.x*y.z, x.x*y.y - x.y*y.x⟩

def M.det (A : M) : ℤ := A.u.dot (A.v.cross A.w)

def pair (u v : V) : ℤ := 15*u.x*v.x + 5*u.y*v.y + 3*u.z*v.z

def Q (u : V) : ℤ := pair u u

def V.matches (r s : V) (m : ℤ) : Bool :=
  decide ((r.x-s.x)%m = 0) && decide ((r.y-s.y)%m = 0) && decide ((r.z-s.z)%m = 0)

def legal (A B : M) : Bool :=
  decide (Q A.c₁ = Q B.c₁) && decide (Q A.c₂ = Q B.c₂) &&
  decide (Q A.c₃ = Q B.c₃) && decide (pair A.c₁ A.c₂ = pair B.c₁ B.c₂) &&
  decide (pair A.c₁ A.c₃ = pair B.c₁ B.c₃) &&
  decide (pair A.c₂ A.c₃ = pair B.c₂ B.c₃) &&
  decide ((6^24 : ℤ) % B.det = 0) &&
  B.u.matches A.u 2 && B.v.matches A.v 6 && B.w.matches A.w 10

def frame (q i j : ℕ) : M :=
  ⟨⟨i,q,0⟩, ⟨1,0,0⟩, ⟨j,0,q⟩⟩

def part (p s j : ℕ) : M :=
  if s = p then ⟨⟨1,0,0⟩,⟨0,1,0⟩,⟨j,0,p⟩⟩
  else ⟨⟨1,0,0⟩,⟨j,p,s⟩,⟨0,0,1⟩⟩

def digit (a : ℕ) : ℤ := (↑(a%8192) : ℤ) - 4096

def readV (a : ℕ) : V := ⟨digit a, digit (a >>> 13), digit (a >>> 26)⟩

def readM (a : ℕ) : M := ⟨readV a, readV (a >>> 39), readV (a >>> 78)⟩

def V.quot (r : V) (d : ℤ) : V := ⟨r.x/d, r.y/d, r.z/d⟩

def getM (book : ℕ) (A : M) (data : ℕ) : M :=
  let key := (book >>> (130*(data%1024))) % (2^130)
  let d : ℤ := ↑(key%8192 : ℕ)
  let B := (readM (key >>> 13)).mul A
  ⟨B.u.quot d,B.v.quot d,B.w.quot d⟩

/-
## The finite checker

Bits 0 to 2591 refer to classes modulo 144. Higher bits are used for
modulus 432. A marked class modulo 144 excludes all nine of its lifts.

The certificate is read from the least significant bits first. The low
15 bits of a record encode the two normalized residues. A 4-bit tag
selects an image, a sign tree or a split of the parameter lattice. Matrix
indices use 10 bits. An image projection uses five 9-bit fields for an
origin, a change of generators and two periods. Sign-tree leaves give
a bit width followed by weights for the path in reverse order.

All recursive checks have explicit fuel or recurse on input lists.
-/

def index (q i j : ℕ) : ℕ :=
  if q = 144 then i/4*72+j/2 else 2592+i/4*216+j/2

def writer (bits q i j : ℕ) : ℕ := bits ||| (1 <<< index q i j)

def blocked (bits q i j : ℕ) : Bool :=
  bits.testBit (index q i j) || bits.testBit (index 144 (i%144) (j%144))

def normal (q i : ℕ) : ℕ := if i%4 = 1 then i else q-i

def permitted (bits q r s : ℕ) (a b : ℤ) : Bool :=
  let i := (a % (q : ℤ)).toNat
  let j := (b % (q : ℤ)).toNat
  blocked bits q (normal q i) j || (decide (i = r) && decide (j = s))

def every (f : ℕ → Bool) : ℕ → Bool
  | 0 => true
  | n+1 => f n && every f n

def project (bits q r s : ℕ) (B : M) (a b k : ℤ) (m n : ℕ) : Bool :=
  let H := B.u.sub (B.v.scale a)
  let K := B.w.sub (B.v.scale b)
  let c := H.z - k*H.y
  let d := K.z - k*K.y
  decide (0 < m) && decide (0 < n) &&
  decide (H.x % (q : ℤ) = 0) && decide (K.x % (q : ℤ) = 0) &&
  decide ((H.y*m) % (q : ℤ) = 0) && decide ((K.y*m) % (q : ℤ) = 0) &&
  decide ((c*n) % (q : ℤ) = 0) && decide ((d*n) % (q : ℤ) = 0) &&
  every (fun i => every (fun j =>
    permitted bits q r s (a+H.y*i+c*j) (b+K.y*i+d*j)) n) m

def jump (bits q r s : ℕ) (B : M) (data : ℕ) : Bool :=
  project bits q r s B (data%512 : ℕ) ((data >>> 9)%512 : ℕ)
    ((data >>> 18)%512 : ℕ) ((data >>> 27)%512) ((data >>> 36)%512)

def combine (w : ℕ) : List V → ℕ → V
  | [], _ => V.zero
  | h::t, a => (h.scale (a%(2^w) : ℕ)).add (combine w t (a >>> w))

-- Frequent sign witnesses use a nine-bit index; uncommon ones are literal.
def weights : ℕ := 0x12e520cd87000000135ce300107e6a1387001db906c5670000001534230019a05ea528000023550244001413237907001368cfd027001b8c5007e8001179054127000000545d840019198b46e900000014670300002e7b2b46000033007a64000000675664000000112743000000106f0300000000e342000002121543000002c05c85000003c8dc0500324c04648600237b5146c8003b1401898600237385a40800006e0a8246000054269f060000000111620000560c89860000000d52a30000709bfa060000467360e60000423a76c600006e8496060000000173820064a95ddda800559c2668080000008445e400000713736500418d51460800000646ca450055d03315680000045693650000008b3ca40000000630c3000005251b65000000b561e4000006db60c5000000a922a5000000aaef44000000a1ce4400000038a98400000026150300000000ea420000f5a1ba060000f7c4b3060000ce4251060000fc8469e600008e31b6060000fe1a62460000b000436500cb6008044500a182024a08008598a581880085e15fc48800828402890600d96a00040500eb48024d6600000a6eda4500000bd5ce0500000f335c0500000dc0290500000a0942a400000c9184e5012722941b08000144f2c46600014014136601b35e38490801ef9a1d460801ea649417a801cbe0140a270001adfbcf06000001924e440001417032a60001e268a42601186d940a2800012849b5c600000010392301130db1850801900d97e40801131431836801402a825b08000001d0da8500012cf006c50001cf5ce3c6000000118be300015e51036600000015270300013e928126000125ac66c6000000014ec20001403ef4e50000016f0de4013976bc208800012c88a6060001490b78c600010074ba260113031197a801bd1b4ca9e80001ae7b6cc60000010a24a4000001a53e64016d1b415f48000000100723000000147303000000011263000116818226000000514a2402ae043f396903136b600fc70000000d58c200001e30560600001a9464e500001626d8c500001b850c850002648102450000196e4c8500001c078e0400001912fc8500000005c124000012131d05000012082f04000287bb1327000014903aa4000000075063000015f93125000000053523000002d12125000002934485000002e953650004722a8487000412872a270004d04603650005b4610d870007f185036700076055b325000700023a860006e48194850006899197a80004643b94470004bf8106c50004018058260000000119820bbae8c00907000020291b050000200cf9240900009dad060000369360e6000000ccbaa40000266783c413628cd6b16911817a489b0919037a24402911592cbf81891cc6ffbdbf09000bf1810367147c6099102900082fdc532712588f80240800000014cb2300000010b303000005bdbb0500000695256500000601134317d3200a0367000ab0c66f0715518d5a6c0a0000054efbc500000013ad03000c19012aa7000064a75d8600004ce3fa060000000d34a3000000002b4200170b77ca270016012ab2070013690e69c7001eb7ac84870010354c8a270000016f3c64000001632123000001207503001001ce0de6000001383d4400000146b12400000111a9840000010dabe400000000ee82000001d34a6400000144b584560076c6050800000ed0112500000c8adc2572c2acc45e8a000008a394850000a4136d870000b20074650000a27cc1260000df7362a60000de7503660000f2d989660000804d5906002664046486df40002468880000003ca244005e013d86c60063a44800a800001ba92125000017e86065000011b74245000011b680c50001d5bd0d860001685a18060000163698c5000013142b650061191803660000120a4d0500001406da85000013f02125000011b620c500011a1d836600001c66a88500417c5799e8000000142703000013de51850000000118620001404c62a6000015123c05000010ee1485000000a052830000008c0f24000000101263000000011a6200001960cb65000011986a45000000082d2400c8a2825b080099c82a9da800b91469f608000361a80505000228e404850000268462a6000005b7118500000003088200003a04ba26000005893c8500002be9b9c60129375715e8000001963aa4000001006123014520921c8800000132998401406000a3650000019648a40004938a05050007f408290702807f29b6090000727a1a060000001354230000001eb9030000701403650000000e53830000001112a30000001552230000000d2b43000000186f03000000130b0300000000458200000d86a50500000c96648500000c00b52300000000aa62000bbae8c907000000980164000000000d8200009eab248600009ef8a486000092aa764608268a1461e900154e6d8367092aa014090700001134c9e500000000e8420014a992320700106a87a48700001893108500001db7148500001913bc850014b10e482700000004c164000017ce51850000101acbc5000011d0326500168e2185a700017da2406616197ad74149000004d92625000001572924116600048c860000000270c300000018e70300012da300a600011c8276c60001069487e60000057d0ee5100e40b189090000010a1524000000112b0300000001418200000146a584003a0229898600003180530500002258f906000000d0da05000000904164000009d06a4500000a1d0c25000000014422000000010723000002d13a0500000046ca64000053a99d8600a80a01412500000154b944000012122d0500000125a9640000000013a2014004955b080000e608a24600000000f063000000da31240000000ad04200103368cfc700012411266600154d8e636700000000e0620001044a218600000012d4a300000000af03001d7b0a01270017214490270001010a178600017d38a4860001740ea487000002173c850000000753030000000312c30b84d2371e69000333618d870003203624450c83718007e7000001018be300000141e5840000000152620000066e5c85000005031b05000000bc2604000000025303000000001d420000108ab3050005120048a5000478140365000000741063000000010b82000000015e82009b9f49c9080000000061820000000070e30000000b9f0300012d40662601135e8188c80000000063820139373010e80001f4dce146000000590a240013740ead8700136084ed87001183614ba702aee00792c7000004c725050000000e1063000050cf5d86000017e441e5000000008b8206237a995e8a000002b7010500000014d2a30000000ad52300000051464400000019ef030000001347030000000161820001202aa5050000001060e30000125048a500140eb36d8700140ea16487000000002982000000fa0864000000d083650000000064a200009364ed87000087728366000006466a4500010541b606000000127503000186f36d8700000120cb430000011ca90400010770836600017d80a366000000015a4200000000b7620000014c8d8400000191a24400000000856200001864cb650000000cb523000140692726000105c8a2460000000129820000001fc92300000054c0c4000000cb41230000000604620000118cd8850014136ead870014016ea48700001be44c85000004c82d051ae009d9e50700002d808505000000010e630000144848a500000e0b2425000001d8564400000000d88200c804d15b080005001320a50000001de923000000599984000002c94125000827f40907000004e5bc850001249026660000019a0d84000105430366000124133246000011c84d05000001a56ea4000104ac89860000ae31ba060000048b4485001d612a1b0700000000c382000010124b85000001340ca300000104816400000001ba62000000082564000a9220a48700000000b0e30000000700e3000000001562001400a48c670041a2921c880000009814c400000010e0a31d612a001b07000000002a620113232f40c8000000010ae300013be8a3660001b851b7e600000ad04a85000000010ea3000001ac7d24000012d04885000000002c22000000001b820001f670a366000012502925000001a9436500000dd01a85000007ca1245000000134ca3000001056fe4000000152ca30000000108a2000000000ca2000000001c620000000021a20000000060a2000014361a8500000001036200000000236200000000c4620000c2f8a366001181436ba7000000002522

def witness (data : ℕ) : ℕ :=
  if data%32 = 0 then data >>> 5 else (weights >>> (48*((data >>> 5)%512))) % (2^48)

def choosePair (pairs : List M) (path : List V) : ℕ → ℕ → Option ℕ
  | 0, _ => none
  | f+1, data =>
    if data%16 = 0 then
      let w := witness data % 32 + 1
      let a := witness data >>> 5
      if path.length > 0 ∧ a%(2^w) > 0 ∧ combine w path a = V.zero then
        some (data >>> (if data%32 = 0 then 10+w*path.length else 14))
      else none
    else
      match pairs[data%16-1]? with
      | none => none
      | some B =>
        match choosePair pairs (B.v::path) f (data >>> 4) with
        | none => none
        | some next => choosePair pairs (B.w::path) f next

def gather (book : ℕ) (A : M) : ℕ → List M → ℕ → Option ℕ
  | 0, P, data => choosePair P [] 9 data
  | n+1, P, data =>
    let B := getM book A data
    if legal A B then gather book A n (B::P) (data >>> 10)
    else none

-- Store the two periods and shear as one index into their 88 possible triples.
def periods : ℕ := 0x8d834040d84c041b020203608009b07c0801808026c05005b0ce0206c14080901002480500836110106c2e020d84c100900808120104030020124040080900804300e0084810010c0581006010100c02008480a010c04c020c0080c040000860140204820021207004180a00830080106024020c028041206008240601030000208018200800020180201048140208000101204008200e01040100208028040c03008180201048000204010200601008180a02018001203000180200008240e010901002040180c02000082408010902808020000410060082004010100402010000406000081002010400402090100408000100400010480402060200418020200c0404018040209040040c020400800080080002030081002000100c0401018080403008040400

def unpackJump (a : ℕ) : ℕ := a%262144 + 262144*((periods >>> (27*((a >>> 18)%128))) % (2^27))

def sweep (book bits q : ℕ) : ℕ → M → ℕ → Option ℕ
  | 0, _, _ => none
  | f+1, A, data =>
    let tag := data%16
    let tail := data >>> 4
    if tag = 0 then
      let B := getM book A tail
      if legal A B && jump bits q q q B (unpackJump (tail >>> 10)) then some (tail >>> 35)
      else none
    else if tag = 1 then gather book A (tail%16) [] (tail >>> 4)
    else
      let p := if tag < 5 then 2 else 3
      let s := if tag < 5 then tag-2 else tag-5
      match sweep book bits q f (A.mul (part p s 0)) tail with
      | none => none
      | some b =>
        match sweep book bits q f (A.mul (part p s 1)) b with
        | none => none
        | some c =>
          if p = 2 then some c else sweep book bits q f (A.mul (part 3 s 2)) c

def batch (book q : ℕ) : ℕ → ℕ → ℕ → Option ℕ
  | 0, bits, _ => some bits
  | n+1, bits, data =>
    let i := data%128*4+1
    let j := (data >>> 7)%256*2+1
    if i < q ∧ j < q then
      match sweep book bits q 4 (frame q i j) (data >>> 15) with
      | some t => batch book q n (writer bits q i j) t
      | none => none
    else none

/- ## The norm, primitivity and residue classes survive legal images -/

def Primitive (x : V) : Prop :=
  ∀ m : ℤ, m ∣ x.x → m ∣ x.y → m ∣ x.z → m ∣ 1

structure Point (n : ℕ) (x : V) : Prop where
  norm : Q x = 120*(n : ℤ)+23
  prim : Primitive x
  odd : x.x%2 = 1
  mid : x.y%6 = 1
  last : x.z%10 = 1

def Failure (n : ℕ) : Prop := ∀ x, Point n x → x.y < 0 ∨ x.z < 0

theorem V.ext {x y : V} (a : x.x = y.x) (b : x.y = y.y) (c : x.z = y.z) : x = y := by
  cases x; cases y; congr

theorem ev_mul (A B : M) (t : V) : (A.mul B).ev t = A.ev (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.mul, V.row, V.dot, M.c₁, M.c₂, M.c₃] <;> ring

theorem ev_scale (A : M) (t : V) (k : ℤ) : (A.scale k).ev t = (A.ev t).scale k := by
  apply V.ext <;> simp only [M.ev, M.scale, V.scale, V.dot] <;> ring

theorem ev_sub (A B : M) (t : V) : (A.sub B).ev t = (A.ev t).sub (B.ev t) := by
  apply V.ext <;> simp only [M.ev, M.sub, V.sub, V.dot] <;> ring

theorem ev_id (t : V) : ident.ev t = t := by
  apply V.ext <;> simp [ident, M.ev, V.dot]

theorem dot_scale (r t : V) (k : ℤ) : (r.scale k).dot t = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_add (r s t : V) : (r.add s).dot t = r.dot t + s.dot t := by
  simp only [V.add, V.dot]; ring

theorem dot_sub (r s t : V) : (r.sub s).dot t = r.dot t - s.dot t := by
  simp only [V.sub, V.dot]; ring

theorem dot_right (r t : V) (k : ℤ) : r.dot (t.scale k) = k * r.dot t := by
  simp only [V.scale, V.dot]; ring

theorem dot_of_dvd {m : ℤ} {t : V} (r : V)
    (x : m ∣ t.x) (y : m ∣ t.y) (z : m ∣ t.z) : m ∣ r.dot t :=
  dvd_add (dvd_add (dvd_mul_of_dvd_right x _) (dvd_mul_of_dvd_right y _))
    (dvd_mul_of_dvd_right z _)

theorem matches_dot {r s : V} {m : ℤ} (t : V) (h : V.matches r s m = true) :
    r.dot t % m = s.dot t % m := by
  simp only [V.matches, Bool.and_eq_true, decide_eq_true_eq, ← Int.dvd_iff_emod_eq_zero] at h
  have e : m ∣ r.dot t - s.dot t := by
    rw [← dot_sub]
    exact dvd_add (dvd_add (dvd_mul_of_dvd_left h.1.1 _) (dvd_mul_of_dvd_left h.1.2 _))
      (dvd_mul_of_dvd_left h.2 _)
  exact (Int.modEq_iff_dvd.mpr e).symm

theorem expand (A : M) (t : V) :
    Q (A.ev t) =
      Q A.c₁ * t.x^2 + Q A.c₂ * t.y^2 + Q A.c₃ * t.z^2 +
      2 * (pair A.c₁ A.c₂ * t.x*t.y + pair A.c₁ A.c₃ * t.x*t.z + pair A.c₂ A.c₃ * t.y*t.z) := by
  simp only [Q, pair, M.ev, V.dot, M.c₁, M.c₂, M.c₃]
  ring

def M.adj (A : M) : M :=
  ⟨A.c₂.cross A.c₃, A.c₃.cross A.c₁, A.c₁.cross A.c₂⟩

theorem adjugate (A : M) (t : V) : A.adj.ev (A.ev t) = t.scale A.det := by
  apply V.ext <;> simp only [V.scale, M.det, M.adj, M.ev, V.dot, V.cross, M.c₁, M.c₂, M.c₃] <;> ring

theorem remove_sixes {m t : ℤ} {n : ℕ} (h : m ∣ 120*(n : ℤ)+23) (k : ℕ) :
    m ∣ t*6^k → m ∣ t := by
  induction k with
  | zero => simp
  | succ k ih =>
    intro e
    apply ih
    rw [show t * 6^k = t * 6^(k+1) * (20*(n : ℤ)+4) - (120*(n : ℤ)+23) * (t*6^k) by ring]
    exact dvd_sub (dvd_mul_of_dvd_left e _) (dvd_mul_of_dvd_left h _)

theorem preserve {A B : M} {t : V} {n : ℕ} (e : legal A B = true)
    (h : Point n (A.ev t)) : Point n (B.ev t) := by
  simp only [legal, Bool.and_eq_true, decide_eq_true_eq] at e
  rcases e with ⟨⟨⟨⟨⟨⟨⟨⟨⟨e1,e2⟩,e3⟩,e4⟩,e5⟩,e6⟩,d⟩,a⟩,b⟩,c⟩
  have hn := h.norm
  rw [expand, e1,e2,e3,e4,e5,e6, ← expand] at hn
  refine ⟨hn, ?_, (matches_dot t a).trans h.odd, (matches_dot t b).trans h.mid,
    (matches_dot t c).trans h.last⟩
  intro m x y z
  have hm : m ∣ 120*(n : ℤ)+23 := by
    rw [← hn]
    exact dot_of_dvd ⟨15*(B.ev t).x,5*(B.ev t).y,3*(B.ev t).z⟩ x y z
  have hd := Int.dvd_iff_emod_eq_zero.mpr d
  have ex : m ∣ (t.scale B.det).x := by
    rw [← adjugate]; exact dot_of_dvd B.adj.u x y z
  have ey : m ∣ (t.scale B.det).y := by
    rw [← adjugate]; exact dot_of_dvd B.adj.v x y z
  have ez : m ∣ (t.scale B.det).z := by
    rw [← adjugate]; exact dot_of_dvd B.adj.w x y z
  have hx := remove_sixes (t := t.x) hm 24 (dvd_trans ex (mul_dvd_mul_left t.x hd))
  have hy := remove_sixes (t := t.y) hm 24 (dvd_trans ey (mul_dvd_mul_left t.y hd))
  have hz := remove_sixes (t := t.z) hm 24 (dvd_trans ez (mul_dvd_mul_left t.z hd))
  exact h.prim m (dot_of_dvd A.u hx hy hz) (dot_of_dvd A.v hx hy hz)
    (dot_of_dvd A.w hx hy hz)

/- ## The invariant and projective coordinates -/

def Level (q : ℕ) : Prop := q = 144 ∨ q = 432

def Cell (q i j : ℕ) : Prop := Level q ∧ i < q ∧ j < q ∧ i%4 = 1 ∧ j%2 = 1

def Above (q i j : ℕ) (x : V) : Prop :=
  x.x ≡ i*x.y [ZMOD (q : ℤ)] ∧ x.z ≡ j*x.y [ZMOD (q : ℤ)]

def Excluded (n q i j : ℕ) : Prop := ∀ x, Point n x → Above q i j x → False

def Valid (n bits : ℕ) : Prop :=
  ∀ q i j, Cell q i j → bits.testBit (index q i j) = true → Excluded n q i j

theorem empty (n : ℕ) : Valid n 0 := by
  intro q i j _ e
  simp at e

theorem index_inj {q i j r a b : ℕ} (c : Cell q i j) (d : Cell r a b)
    (e : index q i j = index r a b) : q = r ∧ i = a ∧ j = b := by
  rcases c with ⟨h,l,t,u,v⟩
  rcases d with ⟨g,f,m,w,z⟩
  rcases h with rfl|rfl <;> rcases g with rfl|rfl <;> simp [index] at e ⊢ <;> omega

theorem record {n bits q i j : ℕ} (h : Valid n bits) (c : Cell q i j)
    (k : Excluded n q i j) : Valid n (writer bits q i j) := by
  intro r a b d t
  simp only [writer, Nat.testBit_or, Nat.shiftLeft_eq, one_mul, Nat.testBit_two_pow,
    Bool.or_eq_true, decide_eq_true_eq] at t
  rcases t with t|t
  · exact h r a b d t
  · obtain ⟨rfl,rfl,rfl⟩ := index_inj c d t
    exact k

theorem asFrame {q i j : ℕ} {x : V} (e : Above q i j x) :
    ∃ t, x = (frame q i j).ev t ∧ t.x = x.y := by
  obtain ⟨a,ha⟩ := Int.modEq_iff_dvd.mp e.1.symm
  obtain ⟨b,hb⟩ := Int.modEq_iff_dvd.mp e.2.symm
  refine ⟨⟨x.y,a,b⟩, ?_, rfl⟩
  apply V.ext <;> simp [frame,M.ev,V.dot] <;> omega

theorem valid_blocked {n bits q i j : ℕ} (h : Valid n bits) (c : Cell q i j)
    (e : blocked bits q i j = true) : Excluded n q i j := by
  simp only [blocked, Bool.or_eq_true] at e
  rcases e with e|e
  · exact h q i j c e
  have g : Cell 144 (i%144) (j%144) := by
    rcases c with ⟨_,_,_,u,v⟩
    exact ⟨Or.inl rfl,by omega,by omega,by omega,by omega⟩
  have k : (144 : ℤ) ∣ q := by
    rcases c.1 with t|t <;> rw [t] <;> decide
  intro x hx a
  apply h _ _ _ g e x hx
  constructor
  · rw [Int.natCast_mod]
    exact (a.1.of_dvd k).trans ((Int.mod_modEq _ _).symm.mul_right _)
  · rw [Int.natCast_mod]
    exact (a.2.of_dvd k).trans ((Int.mod_modEq _ _).symm.mul_right _)

theorem odd_ratios {n q i j : ℕ} {x : V} (g : Level q) (p : Point n x) (a : Above q i j x) :
    i%2 = 1 ∧ j%2 = 1 := by
  have k : (2 : ℤ) ∣ q := by rcases g with t|t <;> rw [t] <;> decide
  have m : x.y ≡ 1 [ZMOD 2] := by
    have h := p.mid
    change x.y % 2 = 1 % 2
    omega
  have r := (a.1.of_dvd k).trans (m.mul_left _)
  have s := (a.2.of_dvd k).trans (m.mul_left _)
  rw [mul_one] at r s
  have f := p.odd
  have u := p.last
  unfold Int.ModEq at r s
  omega

theorem flip {n : ℕ} {x : V} (h : Point n x) : Point n ⟨-x.x,x.y,x.z⟩ := by
  refine ⟨?_,?_,?_,h.mid,h.last⟩
  · simpa [Q,pair] using h.norm
  · intro m ex ey ez
    exact h.prim m (by simpa using ex) ey ez
  · have := h.odd; dsimp; omega

theorem notBlocked {n bits q i j : ℕ} {x : V}
    (h : Valid n bits) (g : Level q) (i0 : i < q) (j0 : j < q)
    (p : Point n x) (a : Above q i j x) :
    Cell q (normal q i) j ∧ blocked bits q (normal q i) j ≠ true := by
  obtain ⟨hi,hj⟩ := odd_ratios g p a
  have c : Cell q (normal q i) j := by
    refine ⟨g,?_,j0,?_,hj⟩ <;> unfold normal <;> split <;> rcases g with h|h <;> omega
  refine ⟨c, fun z => ?_⟩
  have no := valid_blocked h c z
  unfold normal at no
  split at no
  · exact no x p a
  · apply no _ (flip p)
    refine ⟨?_, a.2⟩
    rw [Int.ofNat_sub i0.le]
    apply a.1.neg.trans
    apply Int.modEq_iff_dvd.mpr
    exact ⟨x.y, by ring⟩

theorem unit_six {q : ℕ} {v : ℤ} (d : (q : ℤ) ∣ 1296) (h : v%6 = 1) :
    ∃ r : ℤ, v*r ≡ 1 [ZMOD (q : ℤ)] := by
  let a := v/6
  have e : v = 1 + 6*a := by dsimp [a]; omega
  refine ⟨1 - 6*a + (6*a)^2 - (6*a)^3, Int.modEq_iff_dvd.mpr ?_⟩
  apply dvd_trans d
  exact ⟨a^4, by rw [e]; ring⟩

theorem Level.pos {q : ℕ} (g : Level q) : 0 < (q : ℤ) := by
  rcases g with t|t <;> rw [t] <;> decide

theorem Level.div {q : ℕ} (g : Level q) : (q : ℤ) ∣ 1296 := by
  rcases g with t|t <;> rw [t] <;> decide

theorem reduced (z : ℤ) {q : ℕ} (h : 0 < (q : ℤ)) :
    (z % (q : ℤ)).toNat < q ∧ z ≡ ↑(z % (q : ℤ)).toNat [ZMOD (q : ℤ)] := by
  have r := Int.emod_nonneg z h.ne'
  refine ⟨by have := Int.emod_lt_of_pos z h; omega, ?_⟩
  rw [Int.toNat_of_nonneg r]
  exact (Int.mod_modEq _ _).symm

theorem residue {q : ℕ} (h : 0 < (q : ℤ)) (d : (q : ℤ) ∣ 1296)
    {v : ℤ} (m : v%6 = 1) (x : ℤ) :
    ∃ i : ℕ, i < q ∧ x ≡ i*v [ZMOD (q : ℤ)] := by
  obtain ⟨r,t⟩ := unit_six d m
  obtain ⟨l,e⟩ := reduced (r*x) h
  refine ⟨_,l,?_⟩
  apply Int.ModEq.trans _ (e.mul_right v)
  convert (t.symm.mul_right x) using 1 <;> ring

/-
## Images on a lattice

For rows U, V, W subtract a multiple of V from U and from W to make
the first entries vanish modulo q. The remaining two columns give a
pair of generators for all possible projections relative to the origin.
We may subtract k times the first generator from the second, to shorten
the enumeration. The checker verifies periods for both generators.
-/

theorem every_get {f : ℕ → Bool} {n : ℕ} (e : every f n = true) :
    ∀ i, i < n → f i = true := by
  induction n with
  | zero => intro i hi; omega
  | succ n ih =>
    simp only [every, Bool.and_eq_true] at e
    intro i hi
    rcases eq_or_lt_of_le (Nat.le_of_lt_succ hi) with rfl|h
    · exact e.1
    · exact ih e.2 i h

theorem coeff {q m i : ℕ} {x y v r : ℤ}
    (e : (x*m) % (q : ℤ) = 0)
    (unit : v*r ≡ 1 [ZMOD (q : ℤ)]) (rem : r*y ≡ (i : ℤ) [ZMOD (m : ℤ)]) :
    x*y ≡ x*i*v [ZMOD (q : ℤ)] := by
  have k := Int.dvd_iff_emod_eq_zero.mpr e
  have f : x*(r*y) ≡ x*i [ZMOD (q : ℤ)] :=
    Int.ModEq.of_dvd k (Int.ModEq.mul_left' rem)
  apply Int.ModEq.trans _ (f.mul_right v)
  convert unit.symm.mul_right (x*y) using 1 <;> ring

theorem project_row {q m l i j : ℕ} {k a r : ℤ} {R S t : V}
    (u : S.dot t*r ≡ 1 [ZMOD (q : ℤ)])
    (p : r*(t.y+k*t.z) ≡ i [ZMOD (m : ℤ)])
    (w : r*t.z ≡ j [ZMOD (l : ℤ)])
    (H : V) (eq : H = R.sub (S.scale a))
    (h : H.x % (q : ℤ) = 0)
    (b : (H.y*m) % (q : ℤ) = 0)
    (c : ((H.z-k*H.y)*l) % (q : ℤ) = 0) :
    R.dot t ≡ (a + H.y*i + (H.z-k*H.y)*j)*S.dot t [ZMOD (q : ℤ)] := by
  have u₁ := coeff b u p
  have u₂ := coeff c u w
  have u₀ : H.x*t.x ≡ 0 [ZMOD (q : ℤ)] :=
    Int.modEq_zero_iff_dvd.mpr (dvd_mul_of_dvd_left (Int.dvd_iff_emod_eq_zero.mpr h) _)
  have z := ((u₀.add u₁).add u₂).add_left (a*S.dot t)
  convert z using 1
  · rw [eq]; simp only [V.dot,V.sub,V.scale]; ring
  · ring

theorem permitted_sound {n bits q i j : ℕ} {x : V} {a b : ℤ}
    (h : Valid n bits) (g : Level q) (p : Point n x)
    (z : permitted bits q i j a b = true)
    (e₁ : x.x ≡ a*x.y [ZMOD (q : ℤ)]) (e₂ : x.z ≡ b*x.y [ZMOD (q : ℤ)]) :
    i < q ∧ Above q i j x := by
  obtain ⟨h₁,r₁⟩ := reduced a g.pos
  obtain ⟨h₂,r₂⟩ := reduced b g.pos
  have hx : Above q (a % (q : ℤ)).toNat (b % (q : ℤ)).toNat x :=
    ⟨e₁.trans (r₁.mul_right _), e₂.trans (r₂.mul_right _)⟩
  simp only [permitted, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at z
  rcases z with z|⟨rfl,rfl⟩
  · exact ((notBlocked h g h₁ h₂ p hx).2 z).elim
  · exact ⟨h₁,hx⟩

theorem project_sound {n bits q i j m l : ℕ} {B : M} {t : V} {a b k : ℤ}
    (h : Valid n bits) (g : Level q) (p : Point n (B.ev t))
    (z : project bits q i j B a b k m l = true) :
    i < q ∧ Above q i j (B.ev t) := by
  simp only [project, Bool.and_eq_true, decide_eq_true_eq] at z
  rcases z with ⟨⟨⟨⟨⟨⟨⟨⟨m₀,l₀⟩,x⟩,y⟩,u⟩,v⟩,w⟩,r⟩,f⟩
  obtain ⟨s,hs⟩ := unit_six g.div p.mid
  change B.v.dot t*s ≡ 1 [ZMOD (q : ℤ)] at hs
  obtain ⟨hm,em⟩ := reduced (s*(t.y+k*t.z)) (q := m) (by omega)
  obtain ⟨hl,el⟩ := reduced (s*t.z) (q := l) (by omega)
  have pass := every_get (every_get f _ hm) _ hl
  exact permitted_sound h g p pass
    (project_row (R := B.u) (a := a) hs em el _ rfl x u w)
    (project_row (R := B.w) (a := b) hs em el _ rfl y v r)

theorem jump_sound {n bits q i j data : ℕ} {B : M} {t : V}
    (h : Valid n bits) (g : Level q) (p : Point n (B.ev t))
    (z : jump bits q i j B data = true) :
    i < q ∧ Above q i j (B.ev t) := by
  unfold jump at z
  exact project_sound h g p z

/- ## Positive dependencies refute strict inequalities -/

def Negative (t : V) (P : List V) : Prop := ∀ u ∈ P, u.dot t < 0

theorem nonpos (t : V) (w : ℕ) {P : List V} (h : Negative t P) (a : ℕ) :
    (combine w P a).dot t ≤ 0 := by
  induction P generalizing a with
  | nil => simp [combine,V.zero,V.dot]
  | cons b P ih =>
    have e : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    rw [combine, dot_add, dot_scale]
    exact add_nonpos (mul_nonpos_of_nonneg_of_nonpos (by omega)
      (h b (by simp)).le) (ih e _)

theorem no_zero {t : V} {w a : ℕ} {P : List V} (h : Negative t P)
    (e : P.length > 0 ∧ a % 2^w > 0 ∧ combine w P a = V.zero) : False := by
  cases P with
  | nil => simp at e
  | cons r P =>
    have g : Negative t P := fun u hu => h u (List.mem_cons_of_mem _ hu)
    have neg : (combine w (r::P) a).dot t < 0 := by
      rw [combine,dot_add,dot_scale]
      exact add_neg_of_neg_of_nonpos
        (mul_neg_of_pos_of_neg (by have := e.2.1; omega) (h r (by simp))) (nonpos t w g _)
    rw [e.2.2] at neg
    simp [V.zero,V.dot] at neg

theorem impossible_tree {P : List M} {t : V}
    (h : ∀ B ∈ P, B.v.dot t < 0 ∨ B.w.dot t < 0)
    {f : ℕ} {L : List V} {data output : ℕ}
    (e : choosePair P L f data = some output) (k : Negative t L) : False := by
  induction f generalizing L data output with
  | zero => simp [choosePair] at e
  | succ f ih =>
    rw [choosePair] at e
    split at e
    · dsimp only at e
      split at e
      · exact no_zero k (by assumption)
      · contradiction
    · split at e
      · contradiction
      · rename_i B hB
        split at e
        · contradiction
        · rename_i tail left
          rcases h B (List.mem_of_getElem? hB) with r|r
          · apply ih left
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s
          · apply ih e
            intro u hu
            rcases List.mem_cons.mp hu with rfl|s
            · exact r
            · exact k _ s

theorem gather_false {book data output n m : ℕ} {A : M} {t : V} {P : List M}
    (bad : Failure n) (p : Point n (A.ev t))
    (e : gather book A m P data = some output)
    (h : ∀ B ∈ P, B.v.dot t < 0 ∨ B.w.dot t < 0) : False := by
  induction m generalizing P data with
  | zero =>
    rw [gather] at e
    exact impossible_tree h e (by simp [Negative])
  | succ m ih =>
    rw [gather] at e
    split at e
    · rename_i z
      apply ih e
      intro B hB
      rcases List.mem_cons.mp hB with rfl|u
      · exact bad _ (preserve z p)
      · exact h B u
    · contradiction

/- ## Correctness of subdivisions and of the sequential eliminations -/

theorem subdivide {p : ℕ} (s : ℕ) {t : V} (hp : p=2 ∨ p=3) (h : t.x%6=1) :
    ∃ j : ℕ, j < p ∧ ∃ u : V, u.x%6=1 ∧ t = (part p s j).ev u := by
  have pos : (0 : ℤ) < p := by omega
  have div : (p : ℤ) ∣ 1296 := by rcases hp with rfl|rfl <;> decide
  by_cases g : s = p
  · obtain ⟨j,hj,k⟩ := residue pos div h t.z
    obtain ⟨z,hz⟩ := Int.modEq_iff_dvd.mp k.symm
    refine ⟨j,hj,⟨t.x,t.y,z⟩,h,?_⟩
    apply V.ext <;> simp [part,g,M.ev,V.dot]
    omega
  · obtain ⟨j,hj,k⟩ := residue pos div h (t.y-s*t.z)
    obtain ⟨y,hy⟩ := Int.modEq_iff_dvd.mp k.symm
    refine ⟨j,hj,⟨t.x,y,t.z⟩,h,?_⟩
    apply V.ext <;> simp [part,g,M.ev,V.dot]
    omega

def Clear (n : ℕ) (A : M) : Prop :=
  ∀ t : V, t.x%6 = 1 → Point n (A.ev t) → False

theorem from_parts {n p s : ℕ} {A : M} (hp : p=2 ∨ p=3)
    (h₀ : Clear n (A.mul (part p s 0)))
    (h₁ : Clear n (A.mul (part p s 1)))
    (h₂ : p = 3 → Clear n (A.mul (part 3 s 2))) : Clear n A := by
  intro t ht r
  obtain ⟨j,hj,u,hu,rfl⟩ := subdivide s hp ht
  rw [← ev_mul] at r
  have hj' : j = 0 ∨ j = 1 ∨ (p = 3 ∧ j = 2) := by omega
  rcases hj' with rfl|rfl|⟨rfl,rfl⟩
  · exact h₀ u hu r
  · exact h₁ u hu r
  · exact h₂ rfl u hu r

theorem sweep_sound {book bits q n f data out : ℕ} {A : M}
    (bad : Failure n) (h : Valid n bits) (g : Level q)
    (e : sweep book bits q f A data = some out) : Clear n A := by
  induction f generalizing data out A with
  | zero => simp [sweep] at e
  | succ f ih =>
    rw [sweep] at e
    split at e
    · dsimp only at e
      split at e
      · rename_i u
        simp only [Bool.and_eq_true] at u
        intro t _ p
        exact (lt_irrefl q) (jump_sound h g (preserve u.1 p) u.2).1
      · contradiction
    · split at e
      · intro t _ p
        exact gather_false bad p e (by simp)
      · let p := if data%16 < 5 then 2 else 3
        let s := if data%16 < 5 then data%16-2 else data%16-5
        have hp : p = 2 ∨ p = 3 := by unfold p; split <;> simp
        dsimp only at e
        split at e
        · contradiction
        · rename_i b h₀
          split at e
          · contradiction
          · rename_i c h₁
            apply from_parts hp (ih h₀) (ih h₁)
            intro h₃
            rw [if_neg (show (if data%16 < 5 then 2 else 3) ≠ 2 from by change p ≠ 2; omega)] at e
            exact ih e

theorem batch_sound {book q n k bits data out : ℕ} (bad : Failure n)
    (h : Valid n bits) (g : Level q)
    (e : batch book q k bits data = some out) : Valid n out := by
  induction k generalizing bits data with
  | zero =>
    simp only [batch, Option.some.injEq] at e
    exact e ▸ h
  | succ k ih =>
    rw [batch] at e
    split at e
    · rename_i l
      split at e
      · rename_i t u
        apply ih _ e
        have c : Cell q (data%128*4+1) ((data >>> 7)%256*2+1) :=
          ⟨g,l.1,l.2,by omega,by omega⟩
        apply record h c
        intro x p a
        obtain ⟨v,rfl,r⟩ := asFrame a
        exact sweep_sound bad h g u v (r ▸ p.mid) p
      · contradiction
    · contradiction

/-
## A bounded integral orbit with a nonintegral trace

The identity in oscillates implies D(a(i+3) - a(i)) = C(a(i+2) - a(i+1))
for each coordinate. Here D is even and C is odd. No prior bound on the
number of points of a given norm is required.
-/

theorem right_scale (A : M) (x : V) (d : ℤ) : A.ev (x.scale d) = (A.ev x).scale d := by
  apply V.ext <;> simp only [M.ev,V.scale,V.dot] <;> ring

theorem ev_difference (A : M) (x y : V) : A.ev (x.sub y) = (A.ev x).sub (A.ev y) := by
  apply V.ext <;> simp only [M.ev,V.sub,V.dot] <;> ring

theorem ev_injective {A : M} (h : A.det ≠ 0) {x y : V} (e : A.ev x = A.ev y) : x = y := by
  have p := congrArg A.adj.ev e
  rw [adjugate, adjugate] at p
  exact V.ext (mul_right_cancel₀ h (congrArg V.x p))
    (mul_right_cancel₀ h (congrArg V.y p)) (mul_right_cancel₀ h (congrArg V.z p))

theorem divide_step (D C : ℤ) (even : D%2=0) (odd : C%2=1)
    (a : ℕ → ℤ) (step : ∀ i, D*(a (i+3)-a i) = C*(a (i+2)-a (i+1))) :
    ∀ k i : ℕ, k ≤ i → (2 : ℤ)^k ∣ a (i+1) - a i := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rintro (_ | i) h
    · omega
    have e₁ := ih i (by omega)
    have e₂ := ih (i+1) (by omega)
    have e₃ := ih (i+2) (by omega)
    have f : (2 : ℤ)^k ∣ a (i+3)-a i := by
      rw [show a (i+3)-a i = (a (i+3)-a (i+2))+(a (i+2)-a (i+1))+(a (i+1)-a i) by ring]
      exact dvd_add (dvd_add e₃ e₂) e₁
    have l : (2 : ℤ)^(k+1) ∣ C*(a (i+2)-a (i+1)) := by
      rw [← step i,pow_succ']
      exact mul_dvd_mul (Int.dvd_iff_emod_eq_zero.mpr even) f
    have r : (2 : ℤ)^(k+1) ∣ (C-1)*(a (i+2)-a (i+1)) := by
      rw [pow_succ']
      exact mul_dvd_mul (by omega : (2 : ℤ) ∣ C-1) e₂
    have m := dvd_sub l r
    rw [show C*(a (i+2)-a (i+1)) - (C-1)*(a (i+2)-a (i+1)) =
      a (i+2)-a (i+1) by ring] at m
    exact m

theorem bounded {n : ℕ} {x : V} (h : Point n x) :
    x.x.natAbs ≤ 120*n+23 ∧ x.y.natAbs ≤ 120*n+23 ∧ x.z.natAbs ≤ 120*n+23 := by
  have bound {t : ℤ} (e : t^2 ≤ 120*(n : ℤ)+23) : t.natAbs ≤ 120*n+23 := by
    have pos := Int.le_self_sq t
    have neg := Int.le_self_sq (-t)
    rw [neg_sq] at neg
    omega
  have hn := h.norm
  unfold Q pair at hn
  have hx := sq_nonneg x.x
  have hy := sq_nonneg x.y
  have hz := sq_nonneg x.z
  exact ⟨bound (by linarith),bound (by linarith),bound (by linarith)⟩

def oscillates (P : M) (h D C : ℤ) : Prop :=
  ((P.mul (P.mul P)).scale D).sub (ident.scale (D*h^3)) =
  ((P.mul P).scale (C*h)).sub (P.scale (C*h^2))

instance (P : M) (h D C : ℤ) : Decidable (oscillates P h D C) := by
  unfold oscillates
  infer_instance

theorem recurrence {P : M} {h D C : ℤ} (nonzero : h ≠ 0) (osc : oscillates P h D C)
    {x : ℕ → V} (step : ∀ i, P.ev (x i) = (x (i+1)).scale h) (i : ℕ) :
    ((x (i+3)).sub (x i)).scale D = ((x (i+2)).sub (x (i+1))).scale C := by
  unfold oscillates at osc
  have e := congrArg (fun A => A.ev (x i)) osc
  simp only [ev_sub,ev_scale,ev_mul,ev_id,step,right_scale] at e
  have hn : h^3 ≠ 0 := pow_ne_zero _ nonzero
  apply V.ext
  · apply mul_left_cancel₀ hn
    have u := congrArg V.x e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.y e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u
  · apply mul_left_cancel₀ hn
    have u := congrArg V.z e
    simp only [V.scale,V.sub] at u ⊢
    linear_combination u

theorem fixed_point {P : M} {h D C : ℤ} {n : ℕ}
    (nz : h ≠ 0) (osc : oscillates P h D C) (even : D%2=0) (odd : C%2=1)
    {S : V → Prop} (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) :
    ∃ y, Point n y ∧ P.ev y = y.scale h := by
  let f := fun y => (P.ev y).quot h
  let X := fun i => f^[i] x
  have run (i : ℕ) (a : S (X i)) : S (X (i+1)) ∧ P.ev (X i) = (X (i+1)).scale h := by
    obtain ⟨y,hy,he⟩ := next _ a
    have eq : X (i+1) = y := by
      change f^[i+1] x = y
      rw [Function.iterate_succ_apply']
      change (P.ev (X i)).quot h = y
      rw [he]
      apply V.ext <;> simp [V.quot,V.scale,Int.mul_ediv_cancel _ nz]
    rw [eq]
    exact ⟨hy,he⟩
  have all (i : ℕ) : S (X i) := by
    induction i with
    | zero => exact start
    | succ i ih => exact (run i ih).1
  have act (i : ℕ) := (run i (all i)).2
  have recu := recurrence nz osc act
  let B := 120*n+23
  let m := B+B
  have coord (p : V → ℤ) (b : ∀ i, (p (X i)).natAbs ≤ B)
      (s : ∀ i, D*(p (X (i+3))-p (X i)) = C*(p (X (i+2))-p (X (i+1)))) :
      p (X (m+1)) = p (X m) := by
    apply sub_eq_zero.mp
    apply Int.eq_zero_of_dvd_of_natAbs_lt_natAbs
      (divide_step D C even odd (fun i => p (X i)) s m m le_rfl)
    rw [Int.natAbs_pow]
    exact lt_of_le_of_lt ((Int.natAbs_sub_le _ _).trans (Nat.add_le_add (b _) (b _)))
      (show m < 2^m from Nat.lt_two_pow_self)
  have bounds (i : ℕ) := bounded (points _ (all i))
  have fix : X (m+1) = X m := by
    apply V.ext
    · apply coord V.x (fun i => (bounds i).1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.x (recu i)
    · apply coord V.y (fun i => (bounds i).2.1)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.y (recu i)
    · apply coord V.z (fun i => (bounds i).2.2)
      intro i
      rw [mul_comm D, mul_comm C]
      exact congrArg V.z (recu i)
  exact ⟨X m,points _ (all m),(act m).trans (congrArg (fun y => y.scale h) fix)⟩

/-
## Fixed lines

For the numerator P and denominator h, check that J = P - hI + x rᵀ
is invertible and fixes x. Every fixed point t of P/h then satisfies
Jt = (rᵀt)x, hence t = (rᵀt)x. This supplies the integral multiple
needed to use primitivity.
-/

def M.add (A B : M) : M := ⟨A.u.add B.u,A.v.add B.v,A.w.add B.w⟩

def outer (x r : V) : M := ⟨r.scale x.x,r.scale x.y,r.scale x.z⟩

def adjust (P : M) (h : ℤ) (x r : V) := (P.sub (ident.scale h)).add (outer x r)

theorem adjust_fixed (P : M) (h : ℤ) (x r : V) {t : V} (e : P.ev t = t.scale h) :
    (adjust P h x r).ev t = x.scale (r.dot t) := by
  have z : (P.sub (ident.scale h)).ev t = V.zero := by
    rw [ev_sub,ev_scale,e,ev_id]
    simp [V.sub,V.zero]
  apply V.ext
  · change ((P.sub (ident.scale h)).u.add (r.scale x.x)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).u.dot t = 0 from congrArg V.x z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).v.add (r.scale x.y)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).v.dot t = 0 from congrArg V.y z,zero_add]
    rfl
  · change ((P.sub (ident.scale h)).w.add (r.scale x.z)).dot _ = _
    rw [dot_add,dot_scale,show (P.sub (ident.scale h)).w.dot t = 0 from congrArg V.z z,zero_add]
    rfl

theorem same_norm {n : ℕ} {x t : V} {k : ℤ} (p : Point n t) (e : t = x.scale k) :
    Q x = 120*(n : ℤ)+23 := by
  subst t
  have d := p.prim k (dvd_mul_left _ _) (dvd_mul_left _ _) (dvd_mul_left _ _)
  have k1 := Nat.eq_one_of_dvd_one (show k.natAbs ∣ 1 from Int.natAbs_dvd_natAbs.mpr d)
  have hn := p.norm
  rcases Int.natAbs_eq_iff.mp k1 with rfl|rfl <;> simpa [V.scale,Q,pair] using hn

def represents (x y b : V) : Bool :=
  decide (Q x % 120 ≠ 23) ||
    (decide (Q y = Q x) && decide (b.dot y = 1) &&
     decide (y.x % 2 = 1) && decide (y.y % 6 = 1) && decide (y.z % 10 = 1) &&
     decide (0 < y.y) && decide (0 < y.z))

theorem represents_false {n : ℕ} {x y b : V} (bad : Failure n) (e : represents x y b = true)
    (q : Q x = 120*(n : ℤ)+23) : False := by
  simp only [represents,Bool.or_eq_true,Bool.and_eq_true,decide_eq_true_eq] at e
  rcases e with no|⟨⟨⟨⟨⟨⟨r,z⟩,u⟩,v⟩,w⟩,j⟩,k⟩
  · exact no (by omega)
  · have prim : Primitive y := by
      intro m g h i
      rw [← z]; exact dot_of_dvd b g h i
    have f := bad y ⟨r.trans q,prim,u,v,w⟩
    omega

structure Axis where
  D : ℤ
  C : ℤ
  x : V
  r : V
  y : V
  b : V

def axisTest (P : M) (h : ℤ) (a : Axis) : Bool :=
  let J := adjust P h a.x a.r
  decide (h ≠ 0) && decide (a.D%2=0) && decide (a.C%2=1) &&
  decide (oscillates P h a.D a.C) && decide (J.det ≠ 0) &&
  decide (J.ev a.x = a.x) && represents a.x a.y a.b

theorem no_cycle {n : ℕ} {P : M} {h : ℤ} {a : Axis} {S : V → Prop}
    (bad : Failure n) (check : axisTest P h a = true)
    (points : ∀ t, S t → Point n t)
    (next : ∀ t, S t → ∃ y, S y ∧ P.ev t = y.scale h) (x : V) (start : S x) : False := by
  simp only [axisTest,Bool.and_eq_true,decide_eq_true_eq] at check
  rcases check with ⟨⟨⟨⟨⟨⟨nz,even⟩,odd⟩,osc⟩,det⟩,fix⟩,good⟩
  obtain ⟨t,pt,e⟩ := fixed_point nz osc even odd points next x start
  have eq : t = a.x.scale (a.r.dot t) := by
    apply ev_injective det
    rw [right_scale,fix]
    exact adjust_fixed P h a.x a.r e
  exact represents_false bad good (same_norm pt eq)

/- ## Composition of forced moves and elimination of cycles -/

structure Hop where
  i : ℕ
  j : ℕ
  R : M
  d : ℤ
  B : M
  code : ℕ

def edgeTest (bits i j : ℕ) (e : Hop) : Bool :=
  let A := frame 432 i j
  legal A e.B && jump bits 432 e.i e.j e.B e.code && decide (e.R.mul A = e.B.scale e.d)

def itinerary (bits a b : ℕ) (x : Axis) : List Hop → ℕ → ℕ → M → ℤ → Bool
  | [], i, j, P, k => decide (i = a) && decide (j = b) && axisTest P k x
  | e::L, i, j, P, k =>
    edgeTest bits i j e && itinerary bits a b x L e.i e.j (e.R.mul P) (k*e.d)

def Travel (n a b i j : ℕ) (P : M) (k : ℤ) : Prop :=
  ∀ t : V, Point n t ∧ Above 432 a b t →
    ∃ u, (Point n u ∧ Above 432 i j u) ∧ P.ev t = u.scale k

theorem follow {n bits a b i j : ℕ} {P : M} {k : ℤ} {e : Hop}
    (v : Valid n bits) (h : Travel n a b i j P k) (p : edgeTest bits i j e = true) :
    Travel n a b e.i e.j (e.R.mul P) (k*e.d) := by
  intro t ht
  obtain ⟨u,⟨pt,atU⟩,act⟩ := h t ht
  obtain ⟨r,rfl,_⟩ := asFrame atU
  simp only [edgeTest,Bool.and_eq_true,decide_eq_true_eq] at p
  have step := preserve p.1.1 pt
  have raw := (jump_sound v (Or.inr rfl) step p.1.2).2
  refine ⟨_,⟨step,raw⟩,?_⟩
  rw [ev_mul,act,right_scale,← ev_mul,p.2,ev_scale]
  apply V.ext <;> simp only [V.scale] <;> ring

theorem journey {n bits a b i j : ℕ} {P : M} {k : ℤ} {L : List Hop} {x : Axis}
    (bad : Failure n) (v : Valid n bits) (h : Travel n a b i j P k)
    (p : itinerary bits a b x L i j P k = true) : Excluded n 432 a b := by
  induction L generalizing i j P k with
  | nil =>
    simp only [itinerary,Bool.and_eq_true,decide_eq_true_eq] at p
    rcases p with ⟨⟨rfl,rfl⟩,c⟩
    intro t pt r
    exact no_cycle bad c (fun u hu => hu.1) h t ⟨pt,r⟩
  | cons e L ih =>
    simp only [itinerary,Bool.and_eq_true] at p
    exact ih (follow v h p.1) p.2

structure Route where
  i : ℕ
  j : ℕ
  x : Axis
  L : List Hop

def routes : List Route → ℕ → Option ℕ
  | [], bits => some bits
  | r::L, bits =>
    if (r.i < 432 ∧ r.j < 432 ∧ r.i%4=1 ∧ r.j%2=1) ∧
        itinerary bits r.i r.j r.x r.L r.i r.j ident 1 = true then
      routes L (writer bits 432 r.i r.j)
    else none

theorem routes_sound {n bits out : ℕ} (bad : Failure n)
    {R : List Route} (v : Valid n bits) (c : routes R bits = some out) : Valid n out := by
  induction R generalizing bits with
  | nil => simp only [routes,Option.some.injEq] at c; exact c ▸ v
  | cons r R ih =>
    rw [routes] at c
    split at c
    · rename_i p
      apply ih _ c
      apply record v ⟨Or.inr rfl,p.1⟩
      apply journey bad v _ p.2
      intro t ht
      exact ⟨t,ht,by rw [ev_id]; apply V.ext <;> simp [V.scale]⟩
    · contradiction

/- ## From a full table to the positive representation -/

def full (bits : ℕ) : Bool :=
  every (fun i => every (fun j => blocked bits 432 (4*i+1) (2*j+1)) 216) 108

def Impossible : Prop := ∀ n, Failure n → ∀ x, Point n x → False

theorem finish {bits : ℕ} (complete : full bits = true) {n : ℕ} (h : Valid n bits) :
    ∀ x, Point n x → False := by
  intro x p
  have g : Level 432 := Or.inr rfl
  obtain ⟨i,hi,hx⟩ := residue g.pos g.div p.mid x.x
  obtain ⟨j,hj,hz⟩ := residue g.pos g.div p.mid x.z
  obtain ⟨⟨_,l,r,u,v⟩,ok⟩ := notBlocked h g hi hj p ⟨hx,hz⟩
  unfold full at complete
  have c := every_get (every_get complete (normal 432 i/4) (by omega)) (j/2) (by omega)
  rw [show 4*(normal 432 i/4)+1 = normal 432 i by omega, show 2*(j/2)+1=j by omega] at c
  exact ok c

theorem primitive_abs {x : V} : Primitive x ↔ x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs) = 1 := by
  constructor
  · intro h
    let m := x.x.natAbs.gcd (x.y.natAbs.gcd x.z.natAbs)
    have e : m ∣ x.y.natAbs.gcd x.z.natAbs := Nat.gcd_dvd_right _ _
    have d := h m (Int.ofNat_dvd_left.mpr (Nat.gcd_dvd_left _ _))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_left _ _)))
      (Int.ofNat_dvd_left.mpr (e.trans (Nat.gcd_dvd_right _ _)))
    exact Nat.eq_one_of_dvd_one (Int.ofNat_dvd_left.mp d)
  · intro h m a b c
    have t := Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr a)
      (Nat.dvd_gcd (Int.natAbs_dvd_natAbs.mpr b) (Int.natAbs_dvd_natAbs.mpr c))
    rw [h] at t
    exact Int.natAbs_dvd_natAbs.mp t

def NaturalPoint (n u v w : ℕ) : Prop :=
  15*u^2 + 5*v^2 + 3*w^2 = 120*n+23 ∧ u.gcd (v.gcd w) = 1 ∧
    u%2 = 1 ∧ v%6 = 1 ∧ w%10 = 1

theorem positive (e : Impossible) {n : ℕ} {x : V} (p : Point n x) :
    ∃ u v w, NaturalPoint n u v w := by
  have y : ∃ y : V, Point n y ∧ 0 ≤ y.y ∧ 0 ≤ y.z := by
    by_contra h
    exact e n (fun z hz => by
      by_contra g
      exact h ⟨z,hz,by omega,by omega⟩) x p
  obtain ⟨t,h,f,g⟩ := y
  refine ⟨t.x.natAbs,t.y.natAbs,t.z.natAbs,?_,primitive_abs.mp h.prim,?_,?_,?_⟩
  · have hn := h.norm
    unfold Q pair at hn
    have hn' : 15*(t.x.natAbs : ℤ)^2+5*(t.y.natAbs : ℤ)^2+3*(t.z.natAbs : ℤ)^2 =
        120*(n : ℤ)+23 := by
      simp only [Int.natCast_natAbs, sq_abs]
      convert hn using 1
      ring
    exact_mod_cast hn'
  · have := h.odd; omega
  · have := h.mid; omega
  · have := h.last; omega

theorem orient {n u v w : ℕ} (e : 15*u^2+5*v^2+3*w^2=120*n+23)
    (p : u.gcd (v.gcd w) = 1) (a : u%2=1) (b : v%2=1) (c : w%2=1) :
    ∃ x : V, Point n x := by
  have l : v%3 ≠ 0 := by
    intro h
    have h' : 3 ∣ v^2 := dvd_pow (Nat.dvd_of_mod_eq_zero h) (by decide)
    omega
  have r : w%5 = 1 ∨ w%5 = 4 := by
    have h : (w%5)^2%5 = 1 := by rw [← Nat.pow_mod]; omega
    have f : w%5=0 ∨ w%5=1 ∨ w%5=2 ∨ w%5=3 ∨ w%5=4 := by omega
    rcases f with t|t|t|t|t <;> rw [t] at h ⊢ <;> first | decide | contradiction
  obtain ⟨y,hy,hv⟩ : ∃ y : ℤ, y.natAbs = v ∧ y%6 = 1 := by
    rcases (by omega : v%6=1 ∨ v%6=5) with g|g
    · exact ⟨v,by simp,by omega⟩
    · exact ⟨-(v : ℤ),by simp,by omega⟩
  obtain ⟨z,hz,hw⟩ : ∃ z : ℤ, z.natAbs = w ∧ z%10 = 1 := by
    rcases (by omega : w%10=1 ∨ w%10=9) with g|g
    · exact ⟨w,by simp,by omega⟩
    · exact ⟨-(w : ℤ),by simp,by omega⟩
  refine ⟨⟨u,y,z⟩,?_,primitive_abs.mpr (by simpa [hy,hz] using p),by dsimp; omega,hv,hw⟩
  have he : 15*(u : ℤ)^2+5*(y.natAbs : ℤ)^2+3*(z.natAbs : ℤ)^2=120*(n : ℤ)+23 := by
    rw [hy,hz]
    exact_mod_cast e
  simp only [Int.natCast_natAbs,sq_abs] at he
  simp only [Q,pair]
  convert he using 1
  ring

theorem normalize (proof : Impossible) {n u v w : ℕ}
    (e : 15*u^2+5*v^2+3*w^2=120*n+23) (p : u.gcd (v.gcd w) = 1)
    (a : u%2=1) (b : v%2=1) (c : w%2=1) : ∃ x y z, NaturalPoint n x y z := by
  obtain ⟨x,h⟩ := orient e p a b c
  exact positive proof h

/-
## Kernel-checked data

The dictionary has 130-bit entries consisting of a denominator and
nine biased signed coefficients. It compresses the matrices of legal
images. No property of the dictionary or of integer division is assumed.
The reconstructed matrices themselves pass the legal image test.

The following stages contain 1138 sign trees and 29 closed paths.
Each theorem takes a verified input mask to the next mask, so intermediate
masks serve only to separate the kernel computations.
-/

def book : ℕ := 0x8013fd9fd9009801c001fff0057fc0031ff90008053ff5ffaffa7ffc00dffc0067fe401600b0007fec025ffcffe7ff0019ffcffb807c019fff0038003ff1ff80087ffbfee000ffd800c0020010007fe0011fff005800400e0030008004001ff80047ff400200b000801c001fff0007ff000dfcd0288283f71feefd38024065fc20367f7be0e0c8fb5810c0f1fd8fec7d201b1faefd38053fae036fbe8053fb9fb40367fabf9df250217efc019fe4fea80b00da026ff17c93f65feefe27ff4079fe403685ac2460a0ff182ebac2068fa47d4036204d05f84dc139fd6fc77fe40b1f6806c7d13dbe2c6f9a7d1bc1df8105c80e0361fe101483740860430067f9c05dfd40367d74119f38fdf7d1bf120330057d201b1f8d01e828406dfef06c7fabf66008048816400208cfeb7f2c109ff301b80b00d9faefdd8193f96036fca8013fa9fb4036809bfc60dcfd97fbc07a004fe27f900da128ede87340da1331957cb3f2610a12080d417df07012819c21dfb10148020182044fba8003fadfdefa080ac045fc004080fc015fb1003810c062010ff880e0091eb31137923d6df5312c81641921a01207b63fc6122fe884cbed603501e8470289ec4fd88143fa213f00380440061420a2809c35db290f980ac0f1fe10a0852051204d1ae5943b5e3971b0874c2d61c02887f541f5f4301e7efbd6e05901480e01b204cf7e7f63f1dfd6f7c80fc04df6806c815c03dfb100980ac122010fe880800c205700f814402602afb87fc40620200307ad3a75f42fee81fb76df0905c81a0511fdf0057ce3fadfb300c8083fc1fe003074d44c5f1b0ae891b9de05107c8b606c200f0c38413e2e036fa67f33f8a11c0a28433a25f1b0d2831c3fdf98fc488e0512356bd7940492617ac1086244525a83cc85abf9ddf905782ec452020f9082c0361dc92269273e99d432fd86d417e206240736484a01504e82ecf25e9cf1d84489021170af6de4385f3b0b480842821481447b9412dbbeffa88bc1edf20fe8844048234cff1866c109f16d3f7f83c420e01b08164065f92fe8810bf3600501681300da0b10327c9407a0430a580b3f2601a06c863e5956f0adb8d0d6e23390d4b441e6203ef337603db5f530608163ef21300d87fabf2608d00f7efbefa02d00280b00da038eca751437a02b0217ff3e961e21208203cb9b3cffa774c47611d00f81d8511eb90aa7c940aa10311d7e33efe1060d87de40c989510e786bde60dd0cd7fc86c204afc98323f65f9aff47f8404207004888b3435f931c288bbe2e0410049420a21fe1014837400df9b01e80bc01601c03681640a1fecff1810c10a016fef81300d9f2b00f7f63fddfcb0b480240f203806c803be0ddbd07b7f5c0a9fe4fb682f028a04d037799bfba0c703f816401205806c7a7402a6e0ee9855bb8208f0e582006c1fcd0287d84031fbefbb7f63fbe00e03672336ca230f618a9cde217ef4d8bc0a2234b0ff68440fdbdae988563f12340240800be35f60fe5810bdc1fb0ff88100181f4effb8283f96042f7080240d204006082b4015f42fe27efbdce010fcc80e0181fdef837ce3ed6042fc47f63fb20b806c7ef3c19e7100f7d1c5420beff37f00361add285a3cb92a07eaab79e38821f03cc7e942a9f61003813c3c207b0197f80241fe700a7e73fb9fef0127ff403a01601b5d33a9ea96efea71be5e201078a3c1441fe700f7e2402603b00c8063ff1fe00207ea41b9fed006804c295fb4fe78058181f5cfba7ce405604ef587f1c0c602006c8103e71d94f977d4c07a04afbf8290289fccfec8323fd206700f80a401603a0367f9bfda0650127fbc04a00500e805806dfe10377dfc0320430457f53ffa02c0368433f4e51f04e76bbdcdf08fb88380511e7705f7244265fcae988104282040120806bf2605100980ac1220290047f800c207cf567743e8deff08481ebf860f80c0809bfc60dcfd97fbc079ffd01e80700da34d01e86440cdd1ee8c7f1bdfe2d81b0872c3fe20902783ab7f1f3908481a05120c4ff67ce3f95f5ef94806bf5e09806c8473f1211903c831bd3dff9045836828a1250aa79c41edeff078802c1061700d87f23f61d44f8580ac0a9ff2fa58110289870f928193fba01296d7ed48be0163cc7f24029fc4ffa808c0b5ff4ff1806808209506e8643ea600709c80bbef60880908433d09150e656abc0f2256ed98620d81d4cf92b703845c46dc0868b98e100360789406664b09674dc3fe11108c85e06c1fa4fba88c3e5e006fac7fcc13606809082540ca578f1f7c5c24206ef538040511f8cfe28283ff607f03c809bfc6068048818bd6df38fa37e0c152038ff48400242170f067333f8a192e4d83b417e0b614444240ca5b50f6966f02604cbed9649e62160e849813cadd2aeda7afc1362541e682e3e0de6706080ac2c5fd4fb682b0289fc8ff680f401a02302d8033fc601a0208073d95ea2fca81fbd0df90fe481a0242184cdb587c229bcf46b8b84261ff03607533e49241231741b881ee2e438700d82056ff17923f7df3aff48143fa205806c7b943adcfeffa79bba6df20fc88340481fc0f7e7e7401a02af498173fb600206c814bf39efd03680dc0da004fda8178145feafe77c94085fbf0068074059fd403680b3fc605b012805bf7e001010808008210d0417eebf8a0f706f8083f821000907d23c1a35cf467ecbbd5f8d07984a8481fbcf8d80cbfe9feef5b8143fb1ff80608864209f74fee7f2b84605cf6580884820390328053fba02afc18073fd5fc20307f54156172fbe813be8e03902c7ea01b210d0327d84025f16f7080bbf560e00907f9bfb1fb0ff480abfd1ff0ffc809806e0590287fb3fde012fa67f9c06601c0367713f75d6300675fc12df7901488e0512026fbf7fb3fddfef05a80b402a01c0367e93ee9dd103f7c5c091f9efdb8220241ea0ea28193cba163015805401e2861447ea3d59d1d0127aac3860bcffb7e78361fa50aa7d83e8df8efa07f1c01e10009082e40a224500f7b0c0a9f8afff82f0289fe700a8193fb9feefee8013fca01601b8163f8a0b4fee7e2bfc5fdd0058188101fa4fd3893c16a07f0637f0412201009082b40b5f92fe282bbfae01100c82e0181ff101e7f3bfea01302a805c01a00801b7ebbf76064fe580dbf29ffd01681300d9f36fa17b0409df0b0607ec40220e009079b3d09d80f61849c3c1ffef8d8680481af30057d83ff64f30f07f83ec24f02887b63efe0befe87ecbbd6034faa80d0289f5d0557e4bf29f5f01b7fe40420d006c81a3769f2514a81cbed602cfe78d586c1e6cfbf721c13a1b6eef7d841a21101207f540ca05100f80dbf1202300580e00c2058fd87fb402601305a7f9bf9e01c036a65484a190ebfa65c151fc2fd5a8614420590288053fc6042fbe7fac04604c03682b4079f60fdf819be2200302d81c0181eb30a58dc3e76132e9882c41e20401207cb31797e0ed78e5af21d52fb58bc0d8204d11372bbcba0af04b81441921a81207b340ddd76fbe849c39df90fa882c0361eccf3d80cc1c9ecefbb8083fd21a80d88ec5069bb4f6a7aaa6a5d1d1238278f31fe701e8053fe9fef02a805401a01601b8103e5dd9f06c828bf96044fbe82b028a12efdd7563f4de62fdc8203f821300d87d73eae06f0367d7c06e00901083401b1e6d0418debeca1b6eef82841a21101207ef3e36032ffa7fbbd6dfb10148020181dc91d667f3ada04329d83b44061fa2407f23fda03d0067f0bff600d00180e808198cf7e6fc430dcbeb2c7f9b93e3583606633df9bf0f8b723d3b1f4b1a98ca0d81f44f067ec40b5feee98829bf260700d87e340660aafe2801be5dff0fd88040121b58862355440a7f2505669462606a7987963daa06efca828ba19fab07283403cdff101e80cbfea012fd67fabfea00801b809bfc5f24fd97fbbf8a004fe280700d9c5cf56b20451da370f0884c3d63a036077d386d7fef22903b8ede30fc88bc0a22116f516de3c7df3af4c8083d8214814482e4281f250637cebfba02301384d028a02d01e8003fde017030804bfd60200207ea3d59d1cf6a82ebf6604d0537bb836202d0147fdc031fd700c800bff1fcc01b7a2385a17d0ae7a4b75611cfc988a86c19191363ff3b0966b08174143167225107f9bfd9f9d0127fbbfba00500e7fa806dfccfec7ce3fa1fbf0338083fa5ff2036806c03e0c8fdf80ac0320110187f800c18fab5f742433dfca76c8c837c21a051081ec17dfd900f7f2bd92040fe08100181fdeffb7ce4055fb2ff47f83fc2020030808bf76001015808c002001000810008202700f837409dfeefe27ff3f8a01c0367f840f1f9d027804bf8a00b00f81700da010fec7fb400dffb01e803c015ffc0127f540ca050fdf7f5bfd2002ff581600c1faf18b7923db60731bc83a40d215814480e3f89f7501e80ac086004feb80f80c209906e7333e39f22f3d7e1417e0260d875a4a2a424e56756bea604cf7d92c8a21faf0237e7406e036fca801405a04c0368973b3dc86fa6855b5be1010b881c06c1fd50057d0bfba04f01b8084041fe00307f840b60aafdc7f2c026014fee81300da124fa67604025e870b4823c0b60f80d88254245f1afbe801bcddfb10348220242092fd37b040ce0a303080a3f7209806c8623e99efcfca7f2ba85fccf8b8178361f4ef3377e3ff6102ed47d440a20700d87b33e49dd1021849bbe2082fb37d40361eb2f5b724418e132e9882c3e21fc012080b4051ff700c7f5c031fff00480d006df4f02d7f6400e04309c80840c1fc00607ef417e0e6fd680dbdfdfc0fe08100181f48ea27dd3e0a0a2e7d7cf407e1661207a6c2460c8fc17aac2d205102885c0361fa90327c1c07a08b01e7f3c02a0700517d9bf25ee8fc780ac212010fc881601b2248e8e89b43da1f2ef580541de2f61b08923a3a26cf76768b935f14fbf8a186c1fe6ff181e3fde03b00c80640120200207ef4029e70fe582bc09204b0177f20181fa502d76cbe9a07f0638104122010090800be35f60fe5810bdc20510087f00182026f517ce3e5dffafac7f63f9210009082b3c55ea3042837bb8e0a101483a036203501e7f63fc6037018803bff60400248073fd9d8106f801c062002fad8040241fa8fce83ebf8a08b01e80cc02a07005180b407a000ff7805bf42012ff57f80081fd305581440b60130487f83fc207004887f42a9d590997c5c631fdf09d856051222d1c75f5bcb9d06cf78743c8202028884c40160fb0247cebcc5fe4fb682f0289fe700f81e402603aff48063ff20200207d73c1a37107b79bbc720cb0298520481faf07d86e3f4e0a2f4c7e43f620200907f9bfb2050ff480ac032011004809806df72ffb7743e8dfb30787f841420200907fc3f8a033006804c0aa016ffa7fe006dfe4ffb807bfea00efeb800402201001080e40ca014fee80abf05fe500b80f80c2038fe27dd3fba02afc180740560020307fac065f24fdf7efbfe9fe501680b00d9e58f1a5714769fb2e958053a6616a2887f7c015f38feb7ecc031fe101080800c1ecd03775dbefa1270e781c4161f500d88264119f9d02a7e6c1a5fed0238238181fd50057d0bfba04f01b7f83fc20200308264119f9cffa7f2bd86034fd5808818207d02381bc019f8f04b7f84052068048807402a0510097f5c001ff2ffb80800620b0fba7dd3f59fb2f6d7f93f3e07606c8043fb1fed0037fec079ff2ffb8010049fcd0288283f71feefd37fe3f9e03e03683fc156154fcd849bf89fbcff68470289f44f0681440b5fef1687d6c0de0700d87233bde776e9e8a9b79e0711288bc0a21e891ea7a13e0a0132b584f41de1161b07f541b9ee8fcd813c21204b01f81601b204cfc9866c04a0c703f7ea401205806c7f53eade8f042813be8e038fd481601b1e9b0917ce3f05eaaf4c7ec3f621700d874fbc55d08fbb7a4ca51f310c883806c2056fc979c3fddf3b048816401205806c7f9c05205100c80abfd2010ffc809806df730057744175fb2f888084141fe009080d3e49f60fbb7efc062016fef82c018202cfec7fdbfd1fd6ff47ffbff203401b7f540c9fb100f80dc0f1fdeffb80e00c1fdf0058323fadfb2ff48083fc20200307e94119dd0fc17c5bf72062fdb7de0241fa504677441a6006fac803c1360680907ad3b65d3b04e83db85e0e8f908040511fd4fe27d8400e04efd07f6c02602003084f34ea5510818a9ce41de2fe38700a21ed8fb0819406dfcb10e7f3c15604c0a282c3f3a0dcfee7cebf05fccff582c81b1fa509b6b3bf29daef437ba40720881447d9be86050fdf80abd61fc902c81601b203f0f579241edf52f3482040821300d87e9462e1aef0a7e3c0ce028fcc89a0511ff100a81bbfba012fee7fdbfca00801b814c0c9efcfca80dbf2a0050268178145e6d0828c83f661b6ec882cc16e1101207f1c065e7100f82ec062050ff87f00181f510af7f3bf11fb30ed81940ba0ac0a27f4c08dee8feb81cc0f20390147fc0121ed9028841409dfb3102809c1660340a281332f60331f2813c1edfc10049420a2210d15e77e424de9eeb0832bfe61d01448023d59efd04e7ecc295fa4fe782d82420c2f8d6344116342f8885c3f620e01b07cb40c9e70fb57e3c271ff70498220241f5cfba7ce4085f4703c7f3c0160b806c8133e0df7f04e813c00e008ff083401b1fd502d7e4bfb9fbefd37f840020400307d23a89f750d27d4bed601cfe788d848211d0287b03f1204ef137fe41660620a27db40a1fceff47e3be81fe6fe481d0145e59172a5d38ca042e4d7e13ac61fa2887f4bf7611901581cc0f2038fec8040121ed90508193f95fcaef27f3beae04c0a27db40a2032ff47e3c18201b01c81d0145eb8f9287d3e6a042edd7f541c609a0d87fac065f24fdf7efbfea01cfea7f500da0f904683740a9ffaf1980b3ece02e09087bba75c18f13768c0f20a0fb08b806c1fbd019712bda9f470277ec41c20400d880fc016051003810bfa1ff100880e0091feb00f814403dffb0187fe3fd20100187e93d45fbafd6801c39e070fe481a0241fdefdd828400dfb2fd080a3ff202003088b38e682b0d2741b3de1d10e07f80a22130ffb7c1bf71f3af318073eda0bc0a274135d9d8117177db6720c2f4b9060a21fa2ffb7f6400e042fc47fe40520400307f540ddff6fe27f5bf7dff0ffc81600c1f730057744175fb2f887f83ec20200907f7c08e0a0ffd7ecc0c202900480800c207d2268283afe0670c0817bf8e3401b074d448a1910b7891c5d1fd2f7d8b606c202100a7dd401a0430158073fe601a0247e439e9e350f67e0c055fe4fc78998511fd2fb57d83f360130308043fa20700487f9c079fecffa7fbbf59fecffa805806e0ad0ff811bfba036e8f82c3f41fc00d8899c5dde710e1786c5a1fb10788b806c203901e8233f8a02b0217ff3fae03e030869c03e0c900985ebd31fd903c85c03620391368af41c9edb1597c93f761121207d6c03dd94fd97b3c079f8d01e8290289f72ffb88c3e8dfb2f888083ec202009088dcb7ddd0f19882cde21c0fa08bc0a21fe503c7b7bfd207f054811c031ffc05185c452a154fe283ab7e5f1505d8308511f48fa69274019dd2f8583d3fde0b612088b4079ec0fc780db88200ef5b7f0048204cfdd80cc04a04f01b8044011fa80307e93d59f6105d7e3c181fc6ff98400241fa4f567d83ff604ef107e1c066020090827c26dfd8fb581cbd91fc1020838024202700f7c9409dfef01e801407a01c03681f4835db2eda7fbba6df510548b206c210cff17c6bf89f16f7f8083f420e00907f33f120290187fbc12dfe100f80f80d9fd500f875bf8a0c6fdf816406202006c7f54079f60ffd813c0c1fdaff780800c2034eed7e4bef9fbf15382c40220b00d87b9402a460fd388bbee20db02984404821291367bf42b9ec2f6d817400621a12080d3eadedf0427fbc12dfe0fd881c018204d005820c049fbefd38044051fc80308b54105bfb01e729bf1e0d0ffc8b606c203f005814400e042fe88043fe1fc802482b3e49ce0f8582bbcd1f96f9980e0362158ede6933c29dbb0398353df62321b082641b9cccf8e7c8bcf607cfa17f68361d05136a083a25d06ea482cbbce32828880b403dfa6fee805bf7e0010108080082038fce7fb3f89fcaff17ff3fee05e0307d24169b650ba84cbed5f8d0878358481f4905a6d93fe9dd2f857c33fde0b61207f7be0e0c8fb5810c0f202901482e01b1fa50aa8283e8df8f06080ebfe610009087946563030c676bc4edf210008b006c204d01e86e3f7e0c6ff4814c055fa806c82642fa26cfbe7c8c4760a4fbf80983621a70378144085edaef88043ea21300d88083fda08cffa810c05601d0077f98091fa50aa828400e04ef1081ec06602009082541b9e70fa9801bd91fd30438220241ecd087785bef9e86f977e440021600d87c63e4a0150067fec3e5fb50438038242020ff68233fea0430157f93fe601a0248263c19efcfbe7d4c4d60a50178358361fa90aa8b93fb9eab0e182f40160620d880e40ca01501e7f2bfc6004ffb81780c2010ffb811c031ffaff1801402a0040127cb3f39e7104b7e3bd91ff6fb78220241fd503286e3fde0c6fb8817c02e02006c7f0420a064ffa80abd2605d0137ff81b1fa507d794be99f5efd37f040a20d00907c63e9a0dcfe283ac206044fe58388241f18ff685f3f89f0af918113f560c20907c63e9a0dd0427cec1a600502d83c8241fa2ffb80a400e04303c8023fb20400307f84015f1b00c7e6bfc5fd4ff680700da19cfba8283ff5efeed47f1be860f80d87d73ee9f39015813bd6203afcf7f801b1fe50057f8c01a00efeb80040220100107f7bed6190fd3828c12205101881601b210cfbf811c07a0f706f7f83f82100090807402a28103983dbfa206efd57fc0241ff900a7f1401a01b0097fd400e00e01080742e600affa801bc1e080ff87fc0241fe500a800400e00f0187febfe60100107e33f8a0a0fe57fbbe51feb02780201220350a58c0bef9ecf0db82c3f420400d88133df9fd8fc77f5bdf1fc2fed82601b20b0fba7dd40aa0baff18073fee0ce06c7f53fee0bf012813c06e020ff080800c1fe10377dfc03204304580b4009fd40367fe4029fc5006806c02600cffd7fc8041fdf0237d83ff5fb2fd07f63ff20200307f9bf8a0150067fbbf5a014ffa805806e05900f7dfbfa2012fb57ff407a01c03682b3dbdd26fee855bc7e0b102881c0361fd50327ec403e03703c808c015fc80307f53f39fb0ff180dbf11fdf00580e00c201afc97ec402602afb880a40120200307f53f2600b01e7f5bf7e010ffc81600c200908278d4169f82f9d81340be0a60907e8c155ec0fb57ecc0c1ff902c82601b1fe6ff67e74049feefee7ff3fca01601b7f0420a064fbe7ecc176034fff82d81b1ff100a7e4bfba013012802c03a00801b7fac0660dcfdf7efc01a01cfea80b00da04cfe28143ff5fbefc47f9bfc60380308023da9e84fe2828bcf607d00f7f1824204d07d820beca04f0037fe3fc20d006c7e340ca050ff1801be21fdefdd8040121fe70147ec403202b00c7fc401202601b7f541ba118fcd813bdf1fb6fe181601b1fd4fce8143fc603703c808bfee0380307f53f3a0510217f5c03200300b81600c1f2d0328643ed5f8ef64802bede08809080242aa104fb27ecc29605cfe782d82420930557ce3f960a306c8103fc209806c8133f2619b012831c0fe058ffc7ea01b20030eb77e40cdf22ed482e40520700d883cc296230ffd84cbbe20a0fd07d403620f8fa67e740aa0eaf9180b406e0fe09080242aa104fe281cbc9607d0077ed8241fe4ff68003ff600efe87fec01e0100107dcbfeddd0fa37ecc1e2020fb07f80241ff900a7f14019feaff1803401600201081340160830127efbf4dff0fec80e00c1fd4fd381bc049fbefd380840020400308023da9e84fb27e0c23605cfdf829824201b0377ec3fde02b04880a3ff20200307cdc17e140fd97c2c1820510088380241fa4f567d83ff604ef1081ebf9dfe00908024209e34f9a7ecbed5fcd03782d824206309b7ba418df82fdc80a40721000908493d1e136fca80dc57e08105c80e03620270418054025fef05a7f5402a01c03682641b9ccd0967d4c11603506783583620270417fb4025feefa680b3fda01c0367fac0660290097fec0920110087fc006204d01e7ec400dfbefc4806bfc60380307f93fda000ffd803c062006ff98040041f370418643f1df0afe88103f820e009080b405200b00c7f5bfd2002ffc80d006e12f02375640b5e6302482040821300d87fabf25f7500f7efc10a02d0027f500d9ff8ff680f3fe9feaff17fd40160020107cb412e15f01e7d7c30e05103c816024204afbf7d83f7df9b03080a3ff20700487ebbed5dd104b828be22058fc48080241fc106e7bf40d9fcaf79811408e05e06c8163fc6083018804bed600501e80700d9fe0fc4819406dfcafca808c00e04c036815c03e05100980abee2010fe87f800c2038fce7fb404a02afc1807402e03e0307f53f39fb0ff180dbf12022ffb7f200c210d0327d83f660f6fa0803c0961000907f54156172fbe813be8dfc8fd481601b1fd4fce7923ed5fbf03c809bf2603806c7f83efdfcefdc804c0b6014ff681700d9fe0fec8373f7e042ffa806c05e02c036802402a06500680abfc5fed0058008062004ff68503fc5f76ff47f0c02e0080487fc3f8a033006804c0a9feb006802006dfcd03c7f63fa1fef04b808403e03e03680fbed6398f5b804c0f201107881c03620570197f6403dfcb03c7fe40520400308133f8a051015813bfd1ff700981600c1fa4f6a7b0412df5f0787eabfc60d00908023dfa1ccfa67e0be75fb502f8298241f18fce7ab3f2a0eb0517f53f560e20907c641b9fecfca7cebde5fd4fdd83c824205900f7dfbfa2012fb58013f89fe40367fc3f89fcf006804bf5a016ffa802006dfdefdd7d8400dfb303080a3ff1fe00308133df9fd904b813bf4201b00183401b2058fe781bc062042fcd7ff405a04c0367d142a9d810577d1bbb208f05380e0362008f6a7a13f8a0a2f3d7e13fc603a09080242aa104fe281cbc95f84ff98128241fe500a800400e00efe8801c01e0100107f9402a001003803c0620070077fc004203506e7244295fbf018805c1c60b00d88133f8a050ffd7efbf1201b00f7f200c1fd4fce7ec4085fd6ff47ffbfd60580307de3fd9f9d00681cbed6014fe77e581220b104682340a9fb2f6d8073f3e07606c7ae4119dbd066840bcf5fd505f841836201b00f7fb4025fef0128013fe9fe40127f54079f60ffd813c0c20270097f800c1f7309b7d8400dfb2f1081c40a1fe00907f53f89f6101b7efc00201700f7f000c1fd4fe27d8400e04efd0809bfddfe00307f7c08df60ffd7ecbf420290047f800c201cff6814403e006fe8800c036010018805c03e0010097fac0020010008080041ff8ff680f3fe9feaff18033fedffe0107fe3fda03cffa806c02600d003803804201cf477fdc01a006f0782040220100907f93fda000ffd803bfa2006ff97fc0041f7900a819404a01307580140a5fea048805bfc6000ff77fac002001000808004207d00a7d84055f8f03c805c0660680487e3407a0a101b7fbc1b20170277fe0122068fce8233f89ffb069807408e02e048803c0b61190037e0c0f1fc10008040121f8cfce7ec403e006f88808bf760100487f4c155fb102d804bee202101081c012200500580cc019fef0037fe3ff200800c8014105f1b006819c15dfc10048020122086fe77ec3fc5ffaf8880440a1ff00487e34079f6100381fc0f1fdaff181a0121fbcffb7f3c019fbefeb7fe3fe20400247f7bfedfed003801bf89ffd00a8010049ffcfec7f64001fef01b7fc4006002012803c016029003804bfd1ff90048020031f78fe28053fea012f857fb409e0160487e33fee0befee81fbf4e02101481a0121fbd00a80a3ff5fbf018802c01e0400248014169fb0fd37fbbee1fdb00981c012202101e7e7404a01302d7fb403e01602480d3f8a02900f80dc061ff2ffd8100092086fe77ec3fc5ffaf887fc3f620100487fabfc6050ff17febfa1ff900c804006200effb80a3ff601300c7fe3ff200800c80d3f8a0290037fbbf11feaff18020091f8d01e828400e07efc4809c03e068048800bf4e029003804c0f1fe10008020091f8cfd381bbfb9feef8b7f84092008048821c065fb100f7fec1e2010fd87fc0122068fce8233fe9f9afa97f53fb605204881f3fda0a101b7fbbe51ff6fd780201220030058283f960130007fe3fb20080248024079fecffa7febf65fed0038038061fff00a7fb401a0070067ff400a00e009812c0de0c90277e6c031fe0ff081c01220110147fb3ff5ffafe2803bfedffc0127e34015f4301281fbf4dfe101481a0122004fa67ec3f35fef030806bfde08004881f402a0a0fe57fbc1b1ff70298020122034ffb81bc049feefd37fe3fb20080248013fda028ffd7fbbfd1ff70018020031ffd0007ec3fd1fef0037fe402600201281f402a0a10157e3bf11feafe781a0121f7901e7fb3fb9f8302d801403e0860488014029ec1027819c03202efe37fe01220110147fb3ff5ffafe27fcc0160040127e340c9fb0ff1801c1e2023023804012201d00a7ec3fc6006fe87ffc0360100187f4beae050fd3804bee1fe101081c0121f8d02d7e4c049feef8b80840920080487fac0660290097fec091ff0ff880400620030057fb400e0070067ff400a0040067e33f8a0a0fe57fbbe52016fd97fe012201cfe77fdc01a0070277fc3fe2010018801402a0290037fbc031ff6fff8020032020fe28193fe9fcafd97f93ff60220248013fda140ff17ddbfd203eff57fe012203effb7ec3ff6042fe8804402203802480d407a028ffd7fbc0f1feb00f8020091fdf0057fb3ff600701e7ff3fda0040127f1bf9dfd90097f2c092010ff87f20091f8cfce7ec3f7e067030800bfb60800487e33f89f60fe57fbc1b2016fd9802012200f02d7ba400df82fc481040020100487e340ddff701e819bf1e0110108200122068ff68373fea08b0217f53fd60620487f4beae050fd3804bee2020ff07e401220030058283f960130008024051ff80247e5bf9df38ff1822bfd1fd8ffc81c0121feafe780a3fddffafdc7fc40220100187ffc001fd9000804c001ff90008008025fc6fe780a4025fcafdc8043fe20380247e340ca050ff1801be220230237fc0121fbd00a80a4026037024800bfce038024803bfee140fe57e0c002038fec7fc0122068ff68373fea08b02180b402df9e04881f402a0a0fe57fbc1b200afd77fe012204afc98323f65f9aff48083fc1f900487ffbfd9fecffa801bfea0050027fc8026034ffb81bc049feefd38024051ff80247ef4029fd8ffd7efbfa1ff6ff9810009201d00f811c019fd700f7fc40020200187ef3fd9fd90037efc061ff70078100091ffeff67fb3fea006ffa7ff3ffa00e0098013ed5f430367fbc06dff0fe881c0122020ff68233fb9fcb0097fb40360220247ff3fda0010037ffc031ffb001802002201cff68143fddfd70007fcc016020018803bfedec0fe57e0c002038fec8040121f78ff67e7401a072fb57fb406606a0487ef403dff700680dc09dff8ff480e009200901e7fb4049ffb0097ff400e02e0187ff402a000ffd7ffbfd1ffafff8020022002ffb7fb3ff6006ffa7ff3ffa0040067de402a065012804c1d5ffcfd78058121fc6fe77f64025fcb0247fc40220380248044015fbaff47febfc5ffd00a801004a01cff68143fddfd7000803bfedfe0018807406600affa801c09e010ff8804006200f02d846400df8303c8104001ff00488043fc603300c804bff5ffd006807004a004fa68143f35feefd07f9c026080048809bfc5fd8ff77febf71ff8ff48040061f7901e7fb401a012f85805409e0160487ef3fd9fd8ff780dc091ffeff380e0091f97019832403e08aff480a3ff20700487ef4029fd8ffd7efbfa200b0077f00091fc70197f63fddfcafdc8044021fc802480d407a028ff180dbfa1ff3003810009200effb80a3ff601300c8024011ff800c7fac03e05100f7fec06200900c7fc0061fc6ff1814403dfcb01880240320380248014105f1b006819c15e040ffc7fe0121fc70197f63fddfcafdc7fc3fe20380248014169fb10337fbbf4201b00982001220110148053fde012fee7fdc00601c01280d407a028ffd7fbc0f2016ff17fe0091f78fe28054049f8302d7ff403e086048812befe0a0fdf7e6bf41fd900481c0121ff90007fb3ff5ffb0067ffc00e004006800bf4e029003804c0f20210007fe0092004fa681440b5feefb8809c0260700487e33f4e06efee7fbbe2e020fdc7fe012200f0057f6400e01300c8023ff200800c7ff400205100c7fbc00e009009800804a07cff67d83fadf8efc4805bf9e0680488073fd9fb0ff77f5c00200effb8080061ffeff68053fea007006801400a00e0097e34015f4301281fbf4e020fec7e60121feb00f7ec403dffafe88024032010018821c06605100f7febe22010fd88040121fff00a7fb401a0070068013ff9ff2009802402a00b0067febfea002ffe804002601b00f7fb4025fef0127ff401a01c0128013fda028ffd7fbbfd200afff7fe003203501e7f63ff5feefc4805bfc60080247e340c9fb1021819bf4200301382001220110148053fde012fee802bffdfe4012800c015fed003801c01a004ffe7ff0019ffcfec80a403200700f8023fedfe60128023fd9ff6ffa7febfe9ffeffe8040026034fe7811c04a036ff77fe4022040024809bfc5fd8ff77febf7200900c7fc006202101e7e7404a01302d8053fc5fea0247ff3fb202900c801c03dff9005806804a01cfe77fdc01a0070278044021ff00187e5bf9e0c8ff1822c03202900481c012206900a7c94079f9b039807407605204881a3fda0dcfe27e6c0e5fe501d81481220350197eebfba036ff78024022040024801412e0befca7fbc06e010fe881c0121fc6ff17ec403dfcafe87fe3fd20380248024029ff70067fec019fff0028040025f8d03281440860670307ffbfb60800487fabfc5fb0ff17fec062008ff4804006201cff67ec403e0070187ffbfce0100187ff4001fb0ff47fbc00e008ff77ff804a004fa68143f35feefd0806bfddf8004880d3f9e04701280dbfde008ff87f0009204afbf8283f7df9afd080a3ff1f900487de402a064ffa81cbed601501981a8122008ff6802bfe9ffb006800c00a0100097f4c08e118feb81cbf12039014804012207cff6828406dfeef94802c0a5ff80488013fda029009801c001fff00580400320110147fb3fde013012802bffe01c01281a3f3a08cffa7e6bea602d0137eb8121fbd00580cbfe9fbefeb8023fe2040024806bfc5fecff77fbbfb9ffcffa8070049ff100a8053fe9ffaff17ff3fee00e00c8084029f750127f2c02601500d8088091fbcff680a400dfbefe8802bfe60400247ffc02a015006801bfea004ffe803802607cfdd7e4bfe9f8f04b80840520680488013fc600b006801c03dff9000804003201cff17eebfe9fd700f80440020200188023fd9f9d0127fec025ffcff3803806201d00a8143fc6007018800bfce0100187ef4029fd900980dbf71fff00d80e0091fdf0057fb3ff600701e8014029ffc012801402a028ff7801c001ffeffb804003200500a7f63fde007000800c01601000c8043fb2015009804c049ff6fff8070049ff8ffb7fdc001ffb0097ff400a0040068014065ecb0067ddbf7e0410048020121f8cfce8143f7e066fd07ffc04e0800488023fd9f9d0127fec02600500d7fc8061f8d01e7d8406dfeef94805c09e0080487fabfc6050ff17febfa2008ff47fc006201d00f811c019fd700f8044001fe00188013fda029009801c002002ffb7fc003207d00a7d83f95feef94802bf5e0080488024029ff70067fec01a002ffe7fc0025ff0ff67fb3fea012ffd8014005fea00c81a40c9f750067e6bea602cfed8148122010fec805400dffafe2803c01600401280d3f8a0290037fbbf1201700f7fe0091ff100a805401a012ffd8013ffe01600c7ef3fda028ff780dbf7200300d80e0091ff0ff67fb3fea012ffd7ff3ffe01600c803c016029003804bfd2008ffc7fe003200f0057b0406df8300080e40520100487fe4001fed0037febfea0030037ff001a004ff67f63ff5fef00c802bffe00800c801403dff6ffa801c03e0090008040032020fe28193fba01302d805403e0160248024079fecffa7febf66014ffd7fc806201aff18053fddfef012801401a01c012804403dfceff4804bff6005006807004a02101e7e74019fcafd98073ff60220248044052014ffd7fec07a00effb8010049ffd0007fdc0020070007ffc0020040037fe4001fed0037febfe9ffeffd801001a008fe28053fb9ffb009801400e02e018800bfedfecffd801bfea0050027ff001a020ff68233fb9fcb0098053fcdfde0247f7c016014ffd801bf8a00500a801004a010ff180cc032012ffd8013fe9fe40127f1c03dfb0ff17f2c062008ff47f20092020fe28193fe9fcafd9807400dfde0247e34079f6100381fc0f202700f7e60121fd2fdd7ba4056072fc480e3fb1ff00487fcc016000ffd7fcc0020010008040021ffd00a8003ff5ffeff4801c005ff80087f1bfc5fb100f7f2bfa200900c7f20092004ff67b03f66066ff480bc075ff80487fcbfee0010037fcc002001000804002201d00a7ec4025fd7000803c0160200188023fd9f9cffa80abfc60150058008061fc701980a3fddfcb02480440220380247ff4051fd8ff4801c03e009005806804a068ff68373f89f9b0398073f8dfae0487de3f8a014ffa804be16014fd97fa8121fdeffb805400e00701e8013fda0040127fe4002014ffd7febfea002ffd8010019ff100a8053fe9ffaff18014015ff200c803bfedfd8ffd804bfd20090048020032034fe27f6400dfef03c805c03e0080248073fd9fb100f801c06200300d7fc006206900a7c9401a08b02180b3fd6062048800c016015003801bfea004ffe801001a00500580cc019fef0038024011ff800c801402a0290037fbc03200b0017fe003200900a819401a02aff18053fedffe0187de3fd9f9cfee804c1d6004fd78058121fbcffb7f3c019fbefeb8024021fc00247f7bfedfed003801bf8a004ff67ff0049ff9000805400dffb006800c00e004006800bfee014ffd801c01a005002801001a002ffb7d8406e0130008023fb20080248013fd9ec0ff17ddc03203eff58020121f8cfe77d5c07a006f978043f620100487fc3fd9fed0067febfc6004ffb8038031feafe780a3fddffafdc8043fe1ff0018806c03e0150097fbbfba004ffa807004a03501e80a3fc6036fe8803bff5fc00247ef3fc600affa80dc09e008ff480e009200900a8193fb9ffb0098013fce00e018800c015f60fe5804c0020090148020092004fab7dfbf29fef01b8043fc20800488014029ec100f7ddbfd203f00b8020121fff005800400e00300080040020080047ff3fee01f0067ffc00e0010048020021ffd00a8003ff5fff00c801c0060080088013fd9fd9009801c002002ffb8040031feafe77f63fddffb0248043fe20100188013fedfceffa7fbc00e008ffc8020032004ff68503f6606700c80bc076008048806bfc5fecff77fbbfba0050067f9004a0350057e4bfb9feefd38023fb200802480d3f89fd900f80dbfa200f0038100091fbd00f7fdc01a0370278024031fc80247ff40520290007fbc06e011001800804a002fd37f6400e012fc480840020080247f4beadfb0fd3804c122020ff081c0121ffd0057f8bfe9fff00380040120080087ff3fda0010037ffc032006fff7fe002200500a80a3fde007000800c015ff000c8043fb1fed009804bfba00b001807004a008ff67fdbfe9ffaffa800c009ff00098044015fbaff47febfc6004ff67ff0049ffd0007fdc002007000800c001ffc0037fe3fedff70007fec026004ffe7ff0019ff90007fb3ff5ffb006800bff5ffc0067ffc002029000804c0020090008008026004ff1802c01a00700f8024001ff000c8023f8a0150067febf66015003803806200500a7f6400dfeeff4802c00600800c800c002001000800c00200100080080060050008004001fff00380040060020027ff400200b000801c002003000801000dffeffb8003ff600300080040020080047fe401600b0007fec0260050028010019fff0007f640020130008024001ffe0097ff3fda0010037ffbfd2006fff8020021ffcfec7f64001fef01b8043ffdffe012809c03e0290097febf72008ff48040061feb0197f64025ffafdc8044022010018

-- Sparse mask increments encode gaps between consecutive marked positions.
def mark (w : ℕ) : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, b, _ => b
  | n+1, i, b, x =>
    let j := i + x % (2^w)
    mark w n j (b ||| (1 <<< j)) (x >>> w)

def mask1 : ℕ := 0x7180120347901b5080a020319c0a8

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage1 {n : ℕ} (bad : Failure n) : Valid n mask1 :=
  batch_sound (book := book) (q := 144) (k := 35)
    (data := 0x8ffc18152181240000f93bc461c13018818720bf8188f6c054301ebf052151a6a2930202d48a4c01b38095c1b94807c2d883d50098d0b100a0d4609d38a920294209634024080404717c5302c3611244a809d2094812001be5214120075030329ab61024815204f83c247230c9418d82a361ee81307a15ae4303c5024900cc1049408120400e2e87e2e0b60f8272252040b003c1415042d40eb0830c2ef083604c019041f41810727ec3990687c27107851024080900503c160c01c81280204802e12088405a0198184a02183a281200b84822103a81360ea47826a0c3b821e0ae4204810120200b0422f8502a48920104c017070440c01008c01f09210ac3315208056a091828c20c606585b42a684083240df091240240801c0608c3f01003096448c0a3a030830221216806606128086108b0e81160c08848ea04d84291e09a838ee08782c10812040480802c110422f8a922300750706030011d0a26000c006651302501503004005014c061c2b009c07902600c01b070bc0af02185024080384b168651645815e4454081218f81b060d083a0560de83e3a1ef80c1012106d5c403c4609585e2126c43820d48c0e48410a8120400a078963205a050c7221a0409005c2411080b4033030940430745024017090442075026c1d48f04d41877043c15c840902024040160845f0a054910c020380c0d0c0bdeac304f04102038096068481381200c81c88ebdb902011084248bb6759020150e4c05040eda9e4180c2703040930120400a0787c310c23040850185310115250242809c007de230e098054040100e802578a064c6000271920135fc9a48602ba4892b60f1c1cd3a464604832c8f1410d38c64604a2fe141104076400568a074a8331824644063520241017c0c1785302c36112441809d2094812001be5214120075030329ab61024815204f83c247230c9418d82a361ee81307a15ae4303c5024900cc1049408120400e2e87e2e0b60f827220a040b003c1415042d40eb0830c2ef083604c019041f41810727ec3990687c27107851024080900503c160c01c810402b584c19f1880f83be5100d00a8100200280a60a872f8125a603ed279011c3f078ea70451cf139810e01803606469fb650220949010a82048ac030062d0b22c0af0206051d01841811090b403303094043084587408b060442475026c2148f04d41c77043c160840902024158160882115454910002fbcc304626a10108f523040e0d03040765c641f7807a4c098f22c203cf0407638ca5582829d0549c2cb02867c26f02bb41728c60647102408088210805307c521464500046508044a201bfea7100b1b5dc918803a62ca0c00e81ae2318182a0043207ae604c349e746d5120006b436c604c08a97110a372c0072153ef4804b2fe0ee600843cc0fe06c0d0a064a8331824644052710240801c151404f1384d13244fc062a0e04440602a20406badf641c08b0a5190ea7071a82c619c100ffa8c800199a40c0544092c8f05b3014dd5561c8006410ef0fdb80a2808e8d0edc112502e41018a04090204b0dc3604c3504811913d007482520090000173366c200006dd4e901042ad84892054813e0f28bf00d83a702f8636489c0499867a26040c074051301693e00098562482a602acc4396bd1401446e42826af466036180a01406036503700f8075b46054aa3c0c0eac60481003848028462506024891427802f26448a0794a1818a4fed1f8e022fca463018d1b0acf520280955c80a03571340e1035410943121221d00ca8924b3018cca306cc06eb0f20194c409020471184511043713a0116ac30627ba1010bb87b60e2207cb9060439c0c0f0a6524028ca7e11812c8500efd86073196b1b4200c93859604e3200b1746e9069aa5f940f4056624a2805c1ac99b1c12c6a040480801e1105a1588420c89c00cf51021b04565a0c28073c1080768c19483f383126e41a4e08a7f09200e4d603cc087304c055051441258369ca08d8836413804609460735100dd88090203f00c010001a10204cc062e000e219685a701a6f0788094054140100140530721674257088c7b281b381485024a08600c01b010bc0af0872302408018160502804c1204644ac00160078282a0200800a02981bb05610a84261080180360cf186307b2086e4048200781c0681805815025200b88403d58a201b80608f3ce064e827e6b248253914ac0a07e0e3203026432e464901200578faf180482617970a64196509b408ced05f40aca336ca055c722021d44070143f0f81d0f43c0ec3a912100b5841848c1000126304100054a40186807522e61c15310c840152a0800dbe7500c8381538159d8a0d6375f00d83803403a91730e0a986c54280073a44180bedf2000c8702a0af6cba9806fe2a001d470341aac880a98ca91120017d288a07ca80889000be0251140f6d458026436401a0d5644054c10812040721c06e1b0261a86819d08c80c8911831254604c459181991c80241819093e00051cc241530050d8899418128a3020266cd85ca0033283628921415047180b0b6c94094d87961501484e248052503b965469180dff767db07005213880012014940ee590001469180c5bce0071b8704d41a8120400e12064110621805e17508c001dc4180b810800363252020aeb085c12400f112e418070c0e303a1bed23180b5a2924034398c1043cb853212b284da0e27682fa0e8c852e0ca86040480801e168581585414c88a0001c00f060541001008c01f0821f15cf0d30282a06d04e0541a8a01b3824b91048c0871ac069083240df0812302408018140a02709825811300f9c904042b802480280870e4a09498c14a8011849814c8b20168c0a8711f0991e3803d07e28c08a6cad113006a944803a5cc241201ed02ef89b2028f8067f280ace03640543674b5c597187ac032982f60a804b345a2898161f00ea6cc04f100d90150e820481012046110421003e0f023422002526060506a918350403060c080f5182a141503004005014c1d902b009c07909200c01b040bc0af097610240801c06058150741c06c1aa10f002d801e060a80e2614a81337799f41b24086cae0c6042381200c832b212a83978a7d4da1b2417e5d0e0c70444fd679b1c05dd68c5043a2812040200781a0c8300bc087004d41c40032d0b4e0af425011060040370274214c2b02cc3e4c40720d4065032041330785102408018160541404c12046441c00160078282a0200800a02981bb05610a84261080180360cf186307b2086e4048200781c0681805815020a0007003c181503004097075042047220ae81580160a8851621240480aa10288124a0d21022b88120400e0300a020060100200508180)
    bad (empty n) (Or.inl rfl) (by decide +kernel)

def mask2 : ℕ := mask1 ||| (0x3c04409116b26408302b2400e845 <<< 118)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage2 {n : ℕ} (bad : Failure n) : Valid n mask2 :=
  batch_sound (book := book) (q := 144) (k := 35)
    (data := 0x8760918004da860703c1811030040bb048c20841302141cd1033c21493024420c504dc2049009020560180f1d0191c6042c191cb7314070bf7b7c70240997d6980e824d3d2c804380202781ba0c254669bc5078430f218114527885045a08a238106052e822341900ac26048100b08e2988c2212102140c13074c2e33320241807688051e0c0a7601c01d069fb20810060704047ac100c9769069c154608314c006006e290600e96a0045302a619a1780a055e63f00a2380897c03c2f4e0a7b942ccc40354102407014230fc0423c3d2382ea1090685840205c82902a0200800a029824bada07e831ea13983cafe0f870304cee06ec204321812120ac078442a8f63101722100cb88401dc04182cd065bac2170a8ad1e4201010490b100e1c18606803718194df69069c1e2b0f841ef0a06704091a882c331058308182a2e50b33100dd080902007090320c4801e83007284001c7f0809f74304e7ac0c17b80967e1391401318a2c8702b150813074300b9d1a195806cd5014103090641176f6a000231054b0c500dd40a02e9aba1ce09b8cf200e51809020051ac4a14c8420c8291440403801e040a80cda024c180582604042d41e19406c07845042b33856c1416e03d05022b212a832e47c01941f9f6045042d6c04941ce84339812038200b07e0603a32c09e820a407f0068820240b8608085302c32f039fe34a43027f87230c074604c0190348422907150af1b6c38281f3690c0727ce812d840279a1320c076420240801c100c88d0608c813a0404844a04c83c0578c130c05803a0c3881b608421e809206c80ccce00385420233216302a3121cd84c398120401e3785a0c83e3e887226c0a2661480eead9928045ede93891002fdef70c381d6aa6448010929f921401670b0bca022fa360eb4009d907019c0541621d5ce0fd40fa28210fa121ca0ef4046f07272d1006e5e73c301d94c09020051905322c8a22604c81151881e4a2039a38156050694510272d0641588e4d20400678fcde7812091e68c2019904056311c9857204023f37867781209cc8ac202328a0804196c2c1056341ed018620240803c2207c452206621e44c0132a080ad635050454ea61010de550504289215500ec2021280be82820c7036458341823c39a0a08e842fb0640f40d906dd869b28138c407152024080143e070361fc7e812f0403801e080a8152fa604980ba0981e60390a8503a9c0868044e60329da5e604981e5e1e403cdb6503a9c136d8084e7032d25f20d980b85c85a6038592503a9c05c824e5032988100782c0c8143e8f8e25a0809005c0c110232c01d066fc22705710f410d0a941593f0a8c04ff0e7c195d00901c100180c07401712b047481ca50504d08c0c134a301089c85c861c003218628702a5aae48d0da001150da50440a03ca9806c0a0e5022ba84c09941bf825500be90350242fbd9c002a6f44a4803c4607b4009c10433002603700c00d29c0bb7a7dc603c29812040463783e210ee3b40950202401706044140100dc09d08430ac0b30f93101c83501940c8104cc1e1040902006054141d01304a049c10b60078182a048680540604fd80da01c0886819186039e0b4418082d360a40d870162c12140da1f036500f5416940e9363218d87016c992140d465a10d870276912140c82a04810078940c8e221b892020a413d0657417301802c1c50569404c090154205103be41ff062c1d18808014030f8020003621a048c147f0809f74304e7ac0c17b80967e13914195ebe6012c7000018cdadc534904a3150813074300b9d1a195806cd50141034001436fcc00046063054b201050053b55cc0a0054674a039c638fb6303ad2d690c082560240801422214532108320a4480100e0078102a03368093060160981010b50786501b01e11410acce15b0505b80f41408ac84aa0cb91f006507e7d811410b5b0125073a10ce60480e0802c1f818408cb02320809074408d06370c05f05e43930546204c085084ec1a30573e4139053dc1fd05461024070403f030030046e81130404844a04c83c0578c130c05803a0c3881b608421e809206c80ccce00385420233216302a3121cd84c398120401e3785a0c83e3e887222408a59ba48c0a4eb42018a7f860ca409d31bd94909007376ca281e485fa508500948e10b301d856f061c1c51018443270eec14c900801480000361fc7e710b0403801e080a8152fa604980ba0981e60390a8503a9c0868044e60329da5e604981e5e1e403cdb6503a9c136d8084e7032d25f20d980b85c85a6038592503a9c05c824e5032988100782c0c8143e8f8e2120807003c0815017d107201166c1918e058db32212382beba4f0c087613432502e1a33f30196521224a07412f202361a4601406f20211cc0901c560183f1ec7a06e041c15d84100ea303953a8a9414783b429a0c1847cd05030e206d8210a3901a1981918089b643049c002d9241e702a5ac31b169c00473696604418321940dc3c44022b98120401e3c83e3c0ee3b40830202401706044100107d00219002b83f2206a41e84b2059a63043df14c0d981d6620424a0d2101298812030e43a8063a0e609c0818216c00f0305408cb0ebe1305301e7d4460664682005583d01240d9017f519181d2c406a0321b2810e24606154024081c8191147110dc400105203f83a217a83908b60108130a1dc842305605084ea10cb4823e0379864210ae6048100281e3205a050e1027a0409005c2411080b4033030940430745024017090442075026c1d48f04d41877043c15c840902024040160845f0a054913c028584283100d70a60540c0102dc099044c1d6102b08cc6522829f05442a496d0a9a100a3e3e080e0c041a0c60754810240801c0608c5d0fc031bc6ea13b028582405a40800000017630a0237481371c000b4a09540540801001405301875b40fd063d42730785fc1f0e06088cda982816da06056130240e1686d1b0651645815e44e408160078202a069a80536603c090c0e4a81936601c290c0e4b040a36b070261f46c180b042c409a1e80b4a0883851819f9866a06ce089582201c66786ca0362101d484080900503c161ac6a1a604d00a3a030830221216806606128086108b0e81160c08848ea04d84291e09a838ee08782c10812040480802c110422f8a9226004070181a18162c29880df3342020407012c0d09027a2711201c30a7af4c000aa2012c798e303513223180301630760604d418100f94e836504476910102a8048100281e1f0d0308ce33489701)
    bad (stage1 bad) (Or.inl rfl) (by decide +kernel)

def mask3 : ℕ := mask2 ||| (0x70892b436c9c953c3e5 <<< 228)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage3 {n : ℕ} (bad : Failure n) : Valid n mask3 :=
  batch_sound (book := book) (q := 144) (k := 36)
    (data := 0x11d07d427b084044197107812181f3b086640928210ccd05c4246081ecf0c04210df30f0c0e4f0e8c15c48070c8a816cb12c0af2ba0438200e0078102a0200804600f823aa8602e807e04483ab07604a830de07d82ba18100281e4013e55814e21a100908940990780af1826140b00741471036c10483d01240d902999c0070a84086642c606462439b0987302408158210345514cad2aa4430201200b820220600806e04e84095a7630498119a8c0a603eebaa0d9815f06303b06a0328110209983c0a8120400a3902c3a0384b40838402c00f040540401064e7fad444019bac40a36120765b461789302ac098807a52179b303b90148a073a3dd66e544482bd029a736120721f592744402242a3760e07562024560180d1ec542b1c40c24a4c0c1a8218302835048c0720000ace5054ac670b2140b8cc81214072002b3941530ec8782073d02c8502b003d948300b4e22c0240e0a846a974182a5c10600965a1818da90ce41c6ff0c5c1d5c1ccd8c05e4d2202a108090202415823088211542920a840023f0104941574381e6042588516980d151e40215a8a4f289c09f18350e7047ce08b88357a7043b09a12f85fa081603fe501a90e007914a2605fdcd9010ce2028462e87e321561e8a1028a0c07003c141504004023007c1c85421c6040c1d4108c41d86b01a41cc9037c1c48c0902006050271482571430605801e0c0a8080200280a6050e15804e03c82280600d8385e057821418100801e0705a0c93e0540a0833a4116208001b600477db0703b44200005f23080421ab60e24815204f8138d3ca0c167a504021e632d21800484b8da08080f5b0f8d98135d2304a930120404811042299545482522800c09005c14110132c01d036fc22707420f410d0a941cd3f0a8c08ff0e7c0dd18090400f0580d03018713e071942032a751013a5a2905079f8e41412afa548403860806e0a1030004a29445048723b414102e5d0305200a606324021455ded51c134afa640787a99002e0a3ea4202cb03a240dd2805f070c809861181095808014231743f1901d22c3d91390685840205c82902a0200800a029824bada07e831ea13983cafe0f870304cee06ec20432181212020078442f8183401722700d0b098254190146c44069054105b07ba01b14380e3a00303281b80d00c28250c01660c0875c5411049c80a2ac4428e84023d8ff3a0e0587d1a061019d00d5201b70e0604e142569860a2910240801c0505832010a828ca7a1360758248401609a100948152401b032f1410a0380960c8481bd384a0c03200907f187025302c8c0680c4751410ae7030399a0c7849b1d4c1416ad0303c10812040201181e0689616815226a0c773488081b3deb438215d05cc0a40b07141da50262daa2200f27888093c84f202f4aa64a0361b4101058b30e98302ac6a08091840240801805174030085b00644cc18c648c007830220600815352916c2006e838955348e881c1ea64af4a0803f6d8192248240e7d60403ad00122361d5a801c48b627280145e04b06302b8a0120401e0b128498c0e2640e1d824600136a181c0f060440c0102ec123082104c085073440cf08524c0910831413708124024080400603c7406471812f0604802e0a088080201b813a0e85ba09b10606e426d4181195e790507ca1061a80ca0440826606e8c04820078be068183413702580e7cc40ef65181dac98cd8c09e2d95a30204377c004e9b680002f5ee44b9c14d5a3010c74904187e96d6320161c204316bb1b1451c075d22e53989050a2880624c9c0019f41785a704e17f9a818070a0f03023e045cf74850558ac8c1806ac8030ea0183e2294c21930528af42560ea44c080a441415038ea0b1b301d03a4809a0c60dcbd400d02a48095413421908601f1b9c6038a90011bf3028c70810c49f0636503c678c063b94365066e108a2048100282c239485194450c8950342c20102e41d41503004005014c2190cd0a4410200fab640398460c10c9f451b9c60555bd1009548ce6c601bb0813042048100380c2e82a2d9024e4893832e21007701060b34196eb085c2a2b4790804041242c4038706181a00dc606537da41a7078ac3e107bc2819c10246a20b0cc4160c2060a8b942ccc4037420240801c240c8310f87a0c01ca1240603801e0e0a8200202781ba0c2542a71e5050900cc981143a28c5045a0ca238106052e822341900ac26048100b0502988c1314102440d0b08040b90520540401001405304975b40fd063d42730795fc1f0e06099dc0dd8408643024240400f0885f0306202e448018160078302a0200800a029814385601380f208a0180360e17815e08506040200781c168324f815023a0f1501d2f2d280f203c80652685a72817a00c9b2828540b0030ce0845f1a803301d59c004c0527a342b0840398a1810cf23c080ac703cf8a073009968543811cbb2d10a01e4b48280e184091282114c362783527604701a3a030830220a16806606128086042e662187e604d9a18349c114491925024db0c0c6ab723024a10f884e20e428048102e87e018b60088102360c09005c14110132c01d036fc22707420f410d0a941cd3f0a8c08ff0e7c0dd18090400f0580d03018711a071942032a751013a5a2905079f8e41412afa548403860806e0a1030004a29445048723b414102e5d0305200a606324021455ded51c134afa640787a99002e0a3ea4202cb03a240dd2805f070c809861181095808014231743f190812703d91150609807a0260d43043ae04c03803a0db5f8300d3c0c086a1e81f7e441406750303c50988065343043594490171c2029208100801e2f8c40c9364d408a037c0662027909cd43e30820e40a5012c1953c12a624c09094c6281ce36a66cc081b4d2281c68a4ac8087b6b2006c00926cb18118580bbf8c0859f6e22811d8c090187507c4504c99260979113064aa604077e0e088200201b813a1224148503d8d8a1c07b9f8a366054918c10c1a80ca044082661122a048100380a0b008238384b48890304c0c2ad860a83d3a1012eb82309204b80ae0c6381c2d59b0c1e9d68404b860ea84119a0c7842a619982ba0812040200781c0685a0512b22220c63246003c1c11030040a70304204b28c624a0f74c5201a244424a0eb4518194a2e688fce0689151543814a3059c0a050090200f0585f2509319a04381be4004c050000038eb4d64090384ecfe1412ad84092054813e0b05944924013ce0c12288cb606054c870140d036820205fe8ba4507b2062a80384802864251003d12448c88603)
    bad (stage2 bad) (Or.inl rfl) (by decide +kernel)

def mask4 : ℕ := mask3 ||| (0x1184d01941385b98355a481a1064a6d9 <<< 303)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage4 {n : ℕ} (bad : Failure n) : Valid n mask4 :=
  batch_sound (book := book) (q := 144) (k := 49)
    (data := 0x9028100861401840a0401f8500530281007c1400340a0401c8500730281006c14090104183105be51faa302c02414f281580908d9180842291aa50463b8c1126a182b8040c06805252941011c20403b7de04604d650313634ac001450020072dfca09690820d04080144b190c82ac9c0f4c191350a0092050200cc28160078182a0400816e04c82260cae80480f61208838e607282c08a031841560c8822b081203820030461f806008dd22561413052407140306064c24c060810eb35440126056f402940bf68135403940a682681c206a8313c218c18824a40293c50494070c2302a188120408e31032230fa5718f22541400c40a040138500150281004a1401440a0400f8501c00f03054040102942fc803c8280e80e06082760005baa59038158540024181208838e607284288a031829560c8834120120400e0802c060a84d98d22381400640a0400d85000b028100341401540a0400a8502c00f03054080102dc099044c195d334e6c80dda12d2823e29c608e3c72011f52640057036805540fc06c3020521b80a07ca07220060d8604651024071580608c3f00c5881130a0056050200482a3a03083022100581a6061280860e8b0e81160c08840ea04d83aa5a0372123053ba123b821e0ae4204810038ac0b0442a8a85218b42201400040a04007853a41290400ac40205904084256c184902a409f0563df0f64282ab00ef0c06e842fb084155324e5a405011a3ef700e092b64c20225920805871020050c48028c530703629e4438285209e83aba0b98140160e28334a04a0480aa1028828f06d3940df106c82700dd9f5a109c1bbd216501cba0120400c0280601000431132216142901fc01a2080902e1820254c0b0cbc0e8107c7218191c1300640dc30754204cd063c22c6466ca07ec9181d9080902007158321548d02cc4910a0a09802e12088381606981bd21b6842282603d848220e3981ca10a2280c60a5583220d04204810038ac0b0f62a18649c882050079028100061401740a0400085d41c1819129a0a080540c01001405306540ac02701e41c803006c102f02bc1d9440902007018150741b30a051c21ca20c0840265114c04c90518216eb085c1198460807c824a202185440931dc6451381fa1c6ca0953e5c29906500ab85d4448201d465b0e0933319213301d8dcc8026f3932d30326d3c809741024080385a0d8bc1fcc1046451420160078202a07348406880f1984c128c0eca15800e0a8849621040980aa0828817d20b0e83029b08120400a0782c018e80010d2286101301041431030e42d300c5e33f301884090843718065095c6cc068988f281d5c40366cc02346cf281f87096ca04412f201d8d0090201011c0d060447142080583b60710b2303f008c548300ea5402d282e100b03c2ba201c58672264e0938c64009938043901a73181750a0481c6075482a04712450521a0048505c26d613f84d4e0cac7124507b960c17042048100281e1110a3205a489805fd8a00401c00f020540401008c01f047550c05d00fc08907560ec095061bc0fb057430200503c3e27cab029c4f4200e06483da5021925a3940096c4c48c800963e5ec14162791ef070443e3c894026446226010b85211a815a211c226c503a114663e3186033011458bb18804a03c9e1d18341a8120400a078c85c8e25f409d0494fc181e0150640048f05080640540beb06601832821eca2306ce085050928214c3d09640b34c6076e1c2319b40a034941010782102010018281509a1fc118133081480fe00d1040ddc2c30a84346c1b302f4195c3d06c43d30971b4101056bc373e06091620240801c321745b234b1118afa132080483384c0c0ce1210304b002d0c0a6f15e30548160d4a12302a0748c1524ef9485017a0c42048532848c00f15e3054ee4e521407350303150d0816d2830416840b92830153a0120404808044108be2995a5550980402c00f0305409da0908a09f824428157a22480ba5101d914706b419ab080c192d28284a01a2b181bb9e0944c05f89b20195c4080140f0580327c1c712b0803801e040a80802011803e08eaa180ba01f81120eac1d812a0c3781f60ae860400a0787c4f9560538928485b61831b9d0807885918002b1eca418071790169412c70cc8240333229004c0f036502b4d8073319c0551658010e704b28d4ab0c1048a1678703d0c1e594155b1ac5031f82b6e140242df050366cc0c0a37fd0501cc201204020118422f97a1490522481228bb080af8a68281836a10640e0ad85f02824d68506007e6b7783819126a480a50811d58627d65e9008d81147e3826318ef944e0a3ff9b281d4cc6484cc0763732009bce4cb4c0c9b4f202610409020101686d0d8bc1fc119121082d801e060a80d4aa70198186e60a5044fa88c0cc8d04012b971839017f1a48c60114a76ab98142a33a50437a8c8c0e96203d0190d940871230392a01204020068bc5d83022408f04ee0817eed08075dc3db09602c1904ac8040e8c9b281c4c409380240e303aa43a304304029c040c10e9b584fe155382a3214b843908120400a0790a2505a1610848d08e0401c00f0205407130a540d166d1818e04d5c4201d96d0307dd4e060c7e72822336be54c08cda1873014609870156b89403b70abf63822ef0bed8c02bc2f9230219d008014801889f0708e2220464214e0819e839613e8310b5440a16c06a686087a04918002b9c09698147e82014b87a02481b20b533800e150828cc858c108c48736152e60481012020110422f8a60f1754230100703241ed2810c92d1ca004b6262464004b1f2f60a0b13c8f7838221f1e44a0132231130085c2908d40ad108e1136281d08a331f18c3019808a2c5d8c402501e4f0e8c1a0d4090200503c642e4712e204582151880a8a0a4038090503a9c00c024e502b00e02581a120485372a40653f11940e0146c460666a0015b01c88a00acd462059a82900ea69140ea705390113980ac820482006896568165bb88a8402c00f040540e69080d101e3309825181d942b04542e1288125884102602a820a205f482c3a0c0a6c2048100281e0b0063a00048c8898437821816d99828c0251b5149e3823700c8cc592097c9b9b8b084025283a0a092af20a2302190588a01562b8b0200ae282040442e01f1b3025d7e0cc950e0fad5b38301db7288c2bf3214042a32bf984022c2840f640508c09020530acb62d4b42cc299112093f88302399941408f15064028a0cae180be12986b8560c106841e84b2059a6303b6ea369141376f0401a4a08083c108102b1640a8504d0fe08c08784)
    bad (stage3 bad) (Or.inl rfl) (by decide +kernel)

def mask5 : ℕ := mask4 ||| (0x1b8e061c892860ed5ad1 <<< 429)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage5 {n : ℕ} (bad : Failure n) : Valid n mask5 :=
  batch_sound (book := book) (q := 144) (k := 34)
    (data := 0x1480fe0e885ea0e428d838d866b1920280fc0a280604230560508461b6500014500a041918261969047c06ad09249120255cc090200508c640b40a3886391010e5382067a0e584fa0c42d5102a158460b239052820b42055a100a5c3d01240d905a8c091864a08438202a36101274304216840aaec44014b9812040482b044108aa661545d5080077769d22829a9150a07cf58182f7054c5f818248c9a0a05981a52d0540087e474a098691eba28a382c6c91b3990068c6a13283b234c8027bf918113032c944802dea21b2805a24605341024081bc5e14c44148e138245183026038b830183c0c0ca2b983036e06e01030421bc0c0c67a3867e605a939b498087782c2050aa832a0ef838131025c98409020070fc042ac3d37c9191450de2874a0f1d836a0e6c18840b488c0a8a0991cce6930210901654c91833f04454f22020c586067a4c1b44b0807c0c3b7054320241003c5f0b06c368de1da451030260ed844c610384500ca88076533a0583338185440983438906730f40490364066fe46044c0cb25120077a886ca0168918191c809020220842007c453744391400c098796080260102d060704b8076a4281c0c8f0a863067c28c12e8813823414086a15804e03c8414150fc61814d0db05028bf88666d8240415c45c00a2400bc006f42a0e0867410240801c150f87a36c1b33e44fc378a1d282c760da8290160258221202ca26898060460363fa0200ef562c0504420e28cbf7b38700a926da180c5c830290707ca0e4860402016832158c20bb89f06313101c1801a569815e8430220a0081b63a002d1f900c68204901358aa44042199a1488201b401a30043af4803520102440491420144830210e32336c0c01a36d0280dc904441e08409020060547510c7f044dc91370c04823613ca05021413aa050a140b3580a048f940095c801b1364004066450928003a7aa503ce09bd369f05438118f070a0a82a5c3182d259c14c0905098818030c08207ae0eca0603741406a2244250543ee184421c0000fb5623136a40fa098304dba698c439c1a2385a50540a0120400e028462e8c8541466d9ab626c1813005c181104aa9e42019c61250c059dcd18c302552908089304c017060441234a86ca02ca092020f8708c66d0280d2504041e08409020160a03909813274d091310d91824e201fdbc028a30e01193368b4382691a884a05eaf37280623e6d4288e001c557021c4824996048a06c781e280e1c290a019a1818b80f8809509e23cf34007d5003e550095960252280781b78a031e079b282303248062840200709032088312905b0be44c030160078282a0200800a029823b462aa04981aeae883c70465fd0d9417582910b4804180600d835d8d6100f9a8301a390120800c0781a0601633c0978616c2384d08043ba6182b3f50809601c3c1066a591807d0430401ac040c0ea860480320cb284da1047682fa108c852e0ea82048100801e16832160565ec896066e2ac20001962251e1208bcc3e4282193de0a08708da258994023c64480783438905640398183f102af67d29838156f59a60e04867c26f0286603200d88406351024080842007c45280cb81280ca9db90120c0870af18223257f40c0405414010014053071267425709c8f4a093029504607600c01b020bc0af09713024080584b0a0391fcca0464494346888164b8a402b2aa390147829c321aa272402ca43bc3a9c00aed79c603c309a136315efc705f191803f3013900e1528150a62c4082351819da2a480a508194c409020471e453110901460488378a1d283c760da839c53c71f9804cce0e5039900ea9411485b8c6020b2a648c19f82a2a79101062c3033d260da258403d1666d941750e44042990480801e110be361b46cc0900602430b21b4a0957417302802c1c50769409813015420510602895530a006263210146824a400a558814a1021ca8120400e0300a018040080067d08d86f143a5068ec1b506202c04b0542405d532460cfc11153c8808316181da9306d12c201a8b336ca0ba872202108c080400f0b4190ac61106046833c118c04c8c94504437028d98106f8fab470418160258221202e1e81319d2141ea58303c46524d940fe44c85046061db832990122b01e068aa161b033408a062e2102034404a8144790173e1e304a913414180a7478d840222b2bd3c2012048433c92b641806036e0504bc4f91000484370e118cda0501a4a08083c090120400c3a870218fe089af222618130d458181b723a0a068509881818604103d70750d46e8280e552d20a09dcfc8281a104d08de0614caf4502801311b280bb001c1f981124f08630260429011790a36503604490108c2048100380a2e88e321ac6ac889067de61823135080847a91820706818203b2e320fbc03d2604c7916101e78203b1c652ac1414e82a4e16581433e137815da0b94630323881204044108402983e6a0a322201807003c1415030041c708e41e42186097640ac23c0a6ca0e40d17c0a0fcc260b164624445003f1a45b3012b58b4857d00220590753825d8409020070180434c7a2444c910f0c09808210188363205e0ad4504d128011d43022882bc00fce09844e1528150c0908437180e5095c6cc068988f281e1550fe029b281c4c4072610240812c280e4d204cd13424434300e0078282a040083f40018c503c0190c0dc88239d05361941908bf1460425498c108d5440435791ce1b1c1bba64850424a0d2101ba08122b00c3901a3d80633c0858601c00f050540e3e0860fce046e6152825ac82c24c078211819d02900340e355410a0fed70828208df5cda70e0dc7db42812389548a072fc18219440902005058022043d238cf91090c0383b60f3087aa10aec878206fd44190604a2155842a301200c83a4211484125e0e68412c984361c1286448504328812040482b0e41103238c0840604c24f13c80189b6442825bcd0803205249183628ae0119815368fb56230903c4c80d88504b20dd080351afa4ae3826151d01841c110a3ebf0c281e7e2080987e50c2007cd7020c09b6b224282d1f860a09846024070143201031338a8234b0a1060d8c83ea06310008d86704c35d41900d422033c32188505344680389c13c009c03d602401c201cc0c1f881142e39055a01a13072504c33e137815da0b9463032b881204048668426603e6590522081b3d44086c102c55090c0239fb818381d9c3017c2d41646048562041a102602a828a208154516c6011c428921c0e681524069588064c20400e1f806008001d08102061953b7320c02b50c1818020104c9810e0a8200200280a60c24ce84ae1391e94126052a08c0ca0180360417815e12c26048100b0501c8fe6518264c8808604c1c3057c1c4cd08dc1e65f40800e57a02824c82b0284275093a059092820549880919000086367f380800d024b4a06958c204bad0b21410ae80401e168324f8720508a3848a285)
    bad (stage4 bad) (Or.inl rfl) (by decide +kernel)

def mask6 : ℕ := mask5 ||| (0x2020409c5843005a00d300334a28200115 <<< 506)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage6 {n : ℕ} (bad : Failure n) : Valid n mask6 :=
  batch_sound (book := book) (q := 144) (k := 36)
    (data := 0x2401706044140100dc09d08430ac0b30f93101c83501940c8104cc1e1040902006054751d01327604fc40160078182a04eed0c1260358c302980cbd112405d2880ca8a3835a0ad584060a9402ab6012804b94b6031c0e82ac812600f4c83140eac20480e0800c061020db89b8801c1db0888591815801eca418059d90169412e93549a40283548c0efb80c01867049b09e464c9c0ef8266504ba81200c8435219c8315fe18b832b8399b180bc9a4404ba081204048078443c85a0c8a32260201305242c5052820865124097015c14c703740a400d0352c23d0826e430508e9c1dd086510240801480008d60d87f812911bb98306ee060c0003b08278c0a862a1025968601746c1b302f4084c3d0a83100cb04043a0f4872827116c1cc0190503ad3024de978a09625024080c4a314c9c2104420ce1a1261003801e040a80802011803e08ea5e1aa4065c4f19410e2620590d29010c5f82ea0aa686220a8e60480e0807e060960596f024a23e820eafd4201809a72e40001fc606399c12df8aafad08043c3320900ccc8a400b03c0d9412a14c303b06101d9483d0f8098181780560403432880923d9405260158c6149813da2d00f6705bb21494130e604810120943c85a1612a3b4892080243e1706001b344900dca1e304c3bc207880c8204ee0292141a084c317ee00c80d120b3940003858cc0c010a4918254cad044406ae224806a31025a100902024014220840214c1191201102d818527041c85a669c0717383c46706b3611d57a008b40a642502b1f9b7180d8cd2a40073c47140c6e5666440170ba100c9084520a51db10c507220e4501b650421c8c0a862048100788a389c028b88f08024041070c41bfd00742370754804286205ae126a81480b2087782c204caa832a0ef83813102a09c4090200512c80348ab0f43624684744613c8c129b544047f612ab868504a611832141220bf506040e206d82908a33d74c9c17c8a2b547040b0650941383964039d5e1fc80f5208e05472603ca30120401e110f21683e6e9d322302009005c0c110232c01d066fc22705710f410d0a941593f0a8c04ff0e7c195d00901c560187b20401711310969630745c9b940f332a84260655b05940ec1c814a0258210949ab4e1817c7398e30803516f2101710a1506030ede11f830086f2f6c200bb8b990602c398120408e2303e740ee3b40890873e103d2e8609fc581809923a0a01281574e030058061ba8981090018224bd402560f5248073fea1281e1bf70064042a5b538c0dd10b42828c2da4b38c0dc2474282ac2f906cc0723b522821d90090202401423084cc0bc822268420415348101667ed9407032360eb821a360d9817a0a8e1e809206c80bcb61608231a0f680c29012040e40f88a3c086334083080a407f02a401b20810a62d804206d954e6367037626314124226807a144304087dc0574924607d2a1826d5c85144e04e109228251d8090200512c800083d0d87f91051009802e0c08818020195e82d8703ca7264180e25186589c24807d15e9b61e240f41508236700873249180eb40082ee8d8902092264180e08833ed87014920e4180e428048103902c3a03212b8818804c1490b1414a08219449025c0570531c0dd02900340d4b08f4205b90c1423a707742194809020070fc042343704e05043812112832790608055000b82603829d00b0074127ecc0805d14049003d007199412a6c098032063e830210507854e10b7420cd8702dd08300361c05031b2202a1d04090200503c220f8620c07d0be85003c19b0c0c4b3a850328344901f000f3dbcc01c009cb946033880214181f248c1049446606505a2664e02a00df5cea0c6707643410980e6d4fe599820902aeed290820074884bc500a4d0c0904a0400e0b0645409c571cf027c1d0b08040b90750540c0102b7e336302194230a09640ac164090605ec1cb1082899186cc94003c66d0cc04948c15282619c6029610240801c061740316c0114a44ec38121128162bd280481c04803d501410c805803a083881b60e6a09803206a03cb60606125810104a2587606060a9810109f68e906018b40c10c82048100281e1f0c4420c102741c07003c14150300402309df450036605d0308c10ec81581661f26204117e0ba82596402f4e5a402b9b665043b08120400e030080a91a09c0978702c00f030540a0f84824c0536849e301a9a1424a07e16181952bdf8405ce0d4cc9207340170ea7478060d4086d6c060814819c7a905ca011669073381621c9d2d012256050db091834019d04080140f0581c1f4a7712e0e09802e1208838021006c407504202f2208c615800e0a8851621040980aa0a288124a0d2101a308120400c0281e018e8001cc4350958702c00f07054180102ec123081204c085053440cf08324c091083141370821402408040160342815018812a0e048302027bc122023100286200a002bb8201d88c0b00740d7f04ebe0c10109a358403a2ee663b1411c4584033860ea842a2e487941f24b24045c80145eec1c01764601ecc067de62928149c4080900503c622106719a04a0381218f81b060d083a0560de83e3a1ef80c1012106d5c403c4609585e2126c43820d48c0e48410a8120400a078963205a050c7224a1d1d01842011060b40330409404302193342e70b540e42a060756016a2b101e68454d081253412405d1880ac4604810038ba1f8062e0b600c89187b9e1003023c8c280ed00a4404a0220c0082ae1ca83a985608a8580cc8c113614c40397ea1f486cc660460e0359a301ba88120400c0282a3a05a489cb223e1c1305242c5052820865124097015c14c703740a400d0352c23d0816e430508e9c1dd086520240801c3f0108d0dc13811d0e85840205c83a82a0600800a029843205601380f21240180360817815e130c2048100380c2e82a2d9020dc88b87024017040440c0100dc09d0812f105209302d291278c07a295092839c5860760d4065022041330681502408014720581c1f496810a0e05801e0e0a8300205d8246102409810a0a68819e1064981221062826e10428048102b02c068502a031020c1c09060404f7824404620050c4014005770404c1a01600e8218c8102a50268d0308096de960281d5813006412b7f060a1781824abf7060a7181824a001ece01805b16006cd0703ea70812ca2048101200a390c47210833c88207c56ec2008bd9a0a0840179ec30009c5a10280095e20402c180202781ba0e24148503d8d8a1c074251b650424549012c23810604a26b03660217e049412e28048100382c191c6231884ec88107)
    bad (stage5 bad) (Or.inl rfl) (by decide +kernel)

def mask7 : ℕ := mask6 ||| (0x3012545c2a43a919c17c6d <<< 640)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage7 {n : ℕ} (bad : Failure n) : Valid n mask7 :=
  batch_sound (book := book) (q := 144) (k := 37)
    (data := 0x160d39650587369b98085b1691e60085ef80c9c10f8a3d64034500a9b9c02d1406e2a7022cf390084ca202af203980193919812a063f82600ee001f4ed824020de4720703c6e1d3806d82402046df20703c2918c112c2300b298120382c1f872799e4099a1220a2809089411d701698180c4ac10202192162460583b4f100c90410db7136403616969412a6098032063e83020e507854e0e8c852e10c8204810028e46685a181c87748820a0240170504404cb00740dfea0606e3088281d083d0eb41e65c08073ca911200fec44802a516801b381e280c8037460241003c160340c26dc510480028940804112538205632b4141070a830738474141062484d06c0c1b701f02020c704760ac02701e4195420d0608c0c39a0a08d613f20082f02bc191c4090201003c5f1880b1e204f84800f8940803c13793224503ca50c0a527f68fc70117e523180a4b464300ef42f140dcbccb8505d608046f18d8266604b2572a980fccc615567007b571c980ede4708450690b611405a421365027f48c0c8620408e2988c2215c21b89d09a91302029107054163a1b70a0d0c1e89df0320415405b5081d3021184d097c2fd040b01ff280c93e0c6ca078cf181477286ca0cdc119c4070c831200a42a07a21204d84c200e007e1d50034de0f101328bc9a060402a0e00875611c8021c48c12c25432e36504264490130e423041928c06b4469365040b2490124cce4402118c0365001a448c12c428048101202c25042141e24ec89a0942c30b035c25415020040b702641130647304c07b090441c73039412045018c20ab06440d1840901c0608c5d0fc030040091331200a6250200c848ea60c078ee505043c60a28238ae60c04ee06521412615030329bc0c1068e40686606460a16402400f25429404caa80aa000dbf301f00866e7180e702c3049408120400e2e87e2e0b655939225a252801f6b61809b4a0025a47044ccff10120882d621b72105a603db609a412403a199a17c0283144c0662010b4a07540e286ca0181104900e877c51b60607d5b8100771820294c0c0ce4204810030463a8f24e92e08c8958904c097060a951821d7046124097015c18c703950240190870c1d509233418f0954c33305741024080400f0380d0b41902a44a4494e08158cad05041c2a0c1ce11d050418921341b0306dc07c080831c11d82b009c079065508341823030e682823584fc8020bc0af06471024080400f17c6202c788126131942032a75100da5a2905079f8e4140c7a0a45a505829ae5980ee5b922500c7f188980d0a2684be17e818580ff940484384c0b1011e82460547a9180e184051743f190810f43c23a04844981c30c0e1f14303f1e0c0a8205a019813338c00146c280eb40a6907041ad3c7eee0c201c931105041adef7241c11b7130504381702546c2014db8c90604016221c6c2014d384906042a0812120ac0782c110f67540900931310020c0f2d2813d83c608704410010704357d00a04981da10630431907a0168391ab60905eae02c81c10f9b635360c96a00220e3610ca40f700b20ae70059721d180b0c20400c0a8ea3c83e219e1023e241066de403874d0c11f267c40482a0200800a029813b05601380f208a0180360c17815e084e6040ac079641693e051d014c88e8942c30b035c25415020040b702641130647304c07b090441c73039412045018c20ab06440d1840901c0608c5d0fc0300400911b13101985202d906f1c2415042d40eb0830c2ef0835a1b4c42800d01d24081bbf80c053d1c32890c80816a211b300618c6085720240809005058320c01c24a44604e9a00b8402a0816806604f486da0e6bccdc610606960f068c630600b37094180ec2280c60a5583220ce82048482b01e0b0f66192702282407003c141504004023007c1c85421c6040c1d4108c41d86b01a41cc9037c1c48c09020061d42735025711313b881dd90008c14500af425c1106ac436e420b4c08b6c13482480834d2bfc303017e652280e0606400c8252145203bd009101245fa89060438abe6d8180afee04026a60804b30302c10812040480b042140406493b22202620330a405b20de38482a065a81d60e6185de0ea94369885001a05a4810377f01808ba3865121900e2d44236600c318c0e902048100380c118c8409aa1748878902c00f0405405dda1230c05e924201dac60a30c0bac101cd54706b41dab080c1d745041544c8301fff01e91a4281d8c809158720347b18818710e126070c30387c50c11c78302a08168066041280860e6a1e86ca29100eac2044c6524d940fe44c85048ee08782ba0812120ac3902c110aa3d8cd221026a14d4600e0262458de80481e017a0803ea00416c601e600550cd9e89048c47436e141a183e01404182a0142eb07795c904ab1758290053632402488d8a361c00b6a4850338a0830882a01adde075c704be0e190130c23021298100386418900540f453875220c2413025c182a5460775c11849025c0570631c0e540900641dc30754248cd063c25530ccc1610409020561c8b2034190b40a9105125c4203ca50c0d1dd3440168ad000341c0604b030291a36011bb87a4080614ffb01810ce1e805a0e46ad82417ab80b207043e6d8d4d8325a8008838d8432903dc02c82b9c0165c8746024308121219a10850661543e40820942c30b035c25415020040b702641130647304c07b090441c73039412045018c20ab06440d1840901c0608c5d0fc030040091031208336f201c3a68608f933e20241501004005014c0dd42b009c07906400c01b050bc0af06372024561c8551ec6202cef3ba44084852003392bb140f63628014070439e0e22d804203c68716126a14801a032284860c51d0da450468363140c7b9d5720700f204488031086181a54d00901c100c85f2c42b2c0af914610887040418000025bd87de480d27c00001f90e09241d10215b051243156060477818055320c05782800041e25a2226481fe3569f8b7d20aa468320253e1c804621c106a4607241484c090204b0dc0a250c73b4673b2851440120e8811a0c6e180be0bc87260a8c409810a109d83460ae7c82720a7b83fa0a8c20480e0807e06006008dd0286209123c80b2d99201e67750b4c0ad3d419301d839029404b052129a6b9c30263f5ae0c0690f744283897a080616e916360382f193700c0656cd456c3809ff06038740240803c47118453805181421009829200131d12140f583a980e00e81e120154e04040905200680d0a11b6e18504220a0cb82b8954900a3620439b0120400e080642f9d67540a008)
    bad (stage6 bad) (Or.inl rfl) (by decide +kernel)

def mask8 : ℕ := mask7 ||| (0x482426c354045809b7380c8459 <<< 729)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage8 {n : ℕ} (bad : Failure n) : Valid n mask8 :=
  batch_sound (book := book) (q := 144) (k := 37)
    (data := 0x24017060441401055c39507430ac0b30f931020aad5017a4a5208f4da128230701acd180dd040902006054751d02d04e049c58121130a3021e0ef3b6c201504a5b68704b8b606e01b5860190f031dc79a417a65a532a8048b052100d9b58603407e8d9410543da504bc1a1ed94100f55a504bd84152180593584041228101201e25032160d4639ff22482d05e0607941411030040a703041c4b550c646e201b530858ab20196b3011568b03018a3059c09c50090200f058783e866711e1605801e0c0a8280205d8246104209810a0e68819e1084981221062826e10246048100301e3a8e80c8e302362c13074408d06370c05f05e439308261dcf3a4281ffb06074ec1a30853e4139083dc1fd082640240801c56058542c4188116168e80c210088300e0698204a021810c81200c8235219c839dfe18b83be21388490a8120400e2b07e018b82d80322262c13005c18110300404f03741c48130a242a20237470a60c073eb0201d447020c094ef824a025831815c50090207205862064461f604485e2a0e75430376aa1008c3f9fbc50068951006fa91885052e724140b0e1586a20e805484941f20c408755a411f02ab42492448074610240801c321540b3f85981101604802e0c08828020ab872a0e86668522081bc8086d60c0e868ca2825b0800a18bac81c10f884e206e4204810031a63a8e8169fb021e2c13005c24110702c0d303094043064504c07b090441c75026c1952d01b9091829dd081dc10f056210240801c5605855150a424cc5a10a1604844a04c83c0578c130a05803a0a3881b608421e809206c80ccce0038542023321630323121cd84c39812040e43c8321683e3e88722122c0b003c101503004005014c1d942b009c07908200c01b050bc0af087610240801c56018d32041b8107160480820a188202501f9f9c01263f2a6047e3f0c01261500fcc01402ba8ba6041b905202c8175e1d352303aa6043901ba30e40397e0f0d9805e63c12604320812258c8691564e1f82bc0828b02401706044100107d00219002b83f2206a41e84b2059a63043df14c0d981d6620424a0d2101298812030e43a8063a0e609c0818bcf51021b0146323200286d28a052b99bea280b550718c072d56303300ae846025604c055031440611009dcf513008bf6c8065240200503c032009f071c50c50120e182be0ca66846e0c929bb6504ec60c0e42bf80b2134140ca25bb6506cc60c0e46632426603b1b99004aa3556b4707f4d0c10e86048100801c0682a3f9f1027e2807003c081501004023007c11d543017403f02241d583b0254186f03ec15d0c080140f2009f2ac0a713d14640f030580e3c07830242767f0a0856c184902a409f0261ca2492009e7060814465b030009fb6102801240f38281d186d040407fd1748a0f6410c94090202126c532a8982f429913c140480e65a048502f080c78503b12b8100a80b3640d8700a5c12140e1e543650351880ca6098032069084520e497839a0f6e85a9912140ea82048100281e2510838b89a0a02c00f0305409dda1824c06b1860530197a22480ba51019514706b415ab080c1503b09ce6c4281cbc67e18c03e94181d584080140f0589f0708e7131145382067a0e584fa0c42d51021ea50607d928200ab7aeacc81008b0e696038261c3d01240d9058a1a100e268607a140049db04a920ac0406c966038e055876501ef8121c502cc218120404808044108be5d1052260280908940f40245ba40e07ac195282d9084c03d91906e381792eba075100d941b80ea60052005775c5dc904bb187a0038548328c070ca20145098804f841edcd7361c1169984032a08120400a0785a5c1d2331f7225c2813070c15f0653342370626663243035eb0608435fc05909a0a06324e324301f6b06084dcc1d3de080472411107821024080400e034541fc11812d15abc206160002c465140e60a830021846500d941a894409e442084130154105102844008ca05828120e880d1ad2300b9a8120400a078063a10000123225629521a4808b0cf202431020179bf10083e807f18c0640356a282107d8cfcc0d2b8ea282107257fb8a0d3c068704e4cda281e742c402835181f4e2a480a5081d48c090404717c530ac4426490912a1560d39650587369b98085b1691e60085ef80c9c10f8a3d64034500a9b9c02d1406e2a7022cf390084ca202af203980193919812a063f82600ee001f4ed824020de4720703c6e1d3806d82402046df20703c2918c112c2300b298120382c1f8721b89c099a1225228467c480b025855301878ca080a3c18f1a2730a0183818158301883180d1d07019c0a352b0a5571203d0c8d74381d24e288d19d007880636738180b489018d003489212811d4409020070c8793e8f971261403801e040a80802011803e08eaa180ba01f81120eac1d812a0c3781f60ae860400a079004f9560538928adc87e428256e045e0e09aec652282131950a0410286fecca03200151ca04fa2bc20090905816c2300492d281c02550f4860e0008f39962838224c8c407485181c66e924800ea4f2009cd26544c000776abd903800118c6d818112a6c0404825042068aa299b078c8920a04c1d300015b3406c380015470121810a624812e02b8198e052214801a05b894abc608078a31c8180e94b2c303d7b6b140e34e1a583cc9034c2d8511c10a6c048100281e2505a1617233488e0a01c00f060540c0704d02a201efca348a09be003724606fcd02080985402401906dd251b282277060819a6208d830f5006a66d5cc086dd8c2035f1060493202408158062c80d2b47f3e2446c568a60c039ee50504fee14781a87a0c2a20449322a418014aa0404ba07a02481b20514262009214430402801920f6c381a27e080976102408090560882114caa2d24460505209e842ba0b981480e0e28234a04a0982d200408095a4102021698100b1940b05014cf8100ccfd0c8506b4c0c122e604810028e4018e8400004348898ad5e10253c30609ac1d81502004297d00604980ba080303cc081e75820150d05521da8e0da2631c6c24501c506e0974e0a6cdf200c8d50b08095148a83014baac15b0e0d4fc8c83014e04081580634c0b3dc363c2043c500e0078102a0200804600f823aa8602e807e04483ab07604a830de07d82ba1810028e4401ec55814e21a28b34c60562a5200d582d480886b63280846a212ca060c863373806adbe89e2949403f82ec2818e28d0ac2100e62860539d9b8c50b4008600764c080eb03200fb046027640240815821154f53d0cb810c140983860af83299a11b831333192181af5830421afe02c84d05031927192180fb5830426e60e9ef040239208883c10812040ac5901a2a0fe64c0848a)
    bad (stage7 bad) (Or.inl rfl) (by decide +kernel)

def mask9 : ℕ := mask8 ||| (0x8057d6b0ec0d04229075b <<< 834)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage9 {n : ℕ} (bad : Failure n) : Valid n mask9 :=
  batch_sound (book := book) (q := 144) (k := 35)
    (data := 0x5801e0a0a8080200280a606ec15842a10984200600d833c618c1ec821b90120801e0701a0601605409a8c04c06731fb0c0c73c1820460fe7b0c0c37c1820134564361009588181d8e8ed860f56742024e108c101460a053808181d929306d12c2023030edc1d894090205603c0d1542c36895912c190e283044431003320814a1881872100126300086f8dce302240a008df9802e3840a721f07e9b4538370a2569cd00902265b10a004b3ba100748752b5e6804a0695a42700a412d17e2b56aea048b957901a3a200d2b0120400e028ba23948519ac5150950c7ce4820215c0124014043872504a4c60a54008c24c0a645900b46054388f84c8f1c01e83f146045365688980354a2401d2e6120900f68177c4d90147c033f94056701b202a1b3a5ae2cb8c3d60194c17b0540259a2d144c0b0f80753660278806c80a87410240809023088210801f07811a12818b586a0860c0fc04db450c0980540c01001405306540ac02701e41c803006c102f02bc1d9440902007018152041b418cf912718bc84985007a5aa140b9e158403599a100a4058096088480b737f522181fcda488603037e7221813cd8c886032c396ae041c1fa7f681070392c3ae0c1c06ffe10503a918102b01e0c8e23082ee24c331507022203015102435d6fb20e0458528c8753838d41630ce09dda9928333480b23c16cc07385558720019043bc3f6e028a023a343b7044940b904062910240812c370d81341435276449460120cf0809050c06644048c86026868be14150050d8899418128a3020266cd85ca0033283628921415247180b0b6c94094d8796152032d8911413f8393ce0c0b3f98bd944807fdd801f6c1c1051f4a00d87054c1b0120400e1200a19062468601750920c9d2d4860382973bfc781003ea5fb2001e674ad0e07846c2b3d480a0255720280d584d03840d50427100d893017d83678c059900c95302922738a078310240811c461144332c82812219e2849e8810bb87b60e2207cb9060439c0c0f0a6524028ca7e11812c8500efd86073196b1b4200c93859604e3200b1746e9069aa5f940f4056624a2805c1ac99b1c12c6a040482b01e1105a1591020c8900c5ac02ff6080710c00b42d382d9800f25980e7000861194036504ee6006233022b1548807459b2d0c58381c61c9160e039142430151f2d718300a99408054940b9040617202408058d31d47f044d7811f1805801e0a0a8080200280a6050d991444066bf138a1c0f97ec98507b6d4100e80180360c17815e08506040ac079640c93e05815023a3013074408d06570c05f0b505918121588128c61580160a8841620e48d46cae602d886dd18042321b7e60221ba90092c2048100387e020060080020488d8c16c00f030540401008c01f0275833941b303df4820fce0880cea460514839da106cc0862fc1750553431105274024081580d060d841076811a191a220403a8c024240572606b3060f5f201068b9230451aaf14034832307620944a1b0b050462d93bc1c0e9432307621493146126c707c7bbaad1c0fa0594a260212b8d9412c2a0480a1f9003d1021e8784899f422a30130347db201e21c880822112e2129402940c8318e081b72620f34021cc48288e0864a340e7293748100e5b2a02818e30df9e40e09055502819c9066410061d409020561c819390591620450662e0003a1f168c02b8104901280a8280200280a60e42ce84ae1118f6503670290a049410c0180360217815e10e46048100302c3a8500993a7848898c02c00f050540401001405303760ac215084c21003006c19e30c60f6410dc809158722c80d1ec0b02a044460121130a3042ee1ed849a9f10803f301a0927c405341b8c131e4584079e080ecbb9703a26020d645439c14938596032568222030dfa624602cd30c0e8c40481011042101980fa065b08742203142c4040853182033d460a47851809eca2b104e091df1994540131f283a2e65201fd0025334021e41309191015153c88083161828d07ac88081361829d5cb080f942485809020070fc042007a0708e102842465c2b0c13c6e8404000a07c0bf1c0864550140c07387818186c65b60a04c874550382092e6098ce09554b200d483e0451f8e0be85a46301e892324a049b618148ed05f41eca336ca055c7220258d008090561c82215502254d99108180483661298074202478204a5ac1931300513208048947832180fa6d3e0a870231e0e141502b5848c3000acb1c12f1732403b3100d88506640dd0802c599a914d402a16b03d860099ae3824cb346076900f054d33806426c606562e1b282a14c0801c050c85d190a42a10135a841860120cf0809050c06644048c86026868be14150050d8899418128a3020266cd85ca0033283628921415247180b0b6c94094d8796152032d8911413f8393ce0c0b3f98bd944807fdd801f6c1c1051f4a00d87054c1b0120400e1200a19062800601750800c02c00f030540801008c01f085459241835f3d38a0e0682c141b3024b30448c0871ac069083240df08451024070400600c5b004ad81431605801e0e0a8300205d82461042158142140ea0136d870503a8005921c108a4981221062826e10246048100301e0a8ea3a0e3027e2d184a48054125201d502a480c855181d80b012c110903504c019031f4181081465fbd9c38054936d0c0587c271086420240801c1012c81168d5813d160983a2046831b8602f82f21c984130ee79d2140ffd8303a760d18429f209c841ee0fe841320120400e0802c2a1620c409d0b0a407f00688200279f020400009b40c130428d836605e832387a0d887a614e36820208d786e7c0c146ca0481003848190942f8184d9fd42682c0b003c141504004023007c1c85421c6040c1d4108c41d86b01a41cc9037c1c48c09020061d4741482571331602e88b20707a8264f81c120a81b340c494083a20395212d0684502b246312a141996e84022361ee80b918ad2000afc1450230001eded0e0936082281b74fcc056c5520215880902005058a314c84244b391321656b830541b3414060a8200200280a6050e15804e03c80b00600d8385e057809428120404431128339103340980b04c017090441c0b034c0c25010c19141301ec2411071d409b0654b406e42460a7742077043c1588409020070401617c542909331684b8581211281320f015e304c381600e838e206d829082600c814243aac6902417b185c06021bea4e7540200a2b1ca500802468418b28300cbb0120401e258f2168323e887225a2c0b003c101503004005014c25942b0590241817b072c420803006c15e30c60f640a58409020071580600c5b0045a912b1625a7c850088cf4140e088180202781ba0a254463125041430900d18be8517a8071094a940ca2381060450ff28367045f18c0ca28048100782c230ee7038950b)
    bad (stage8 bad) (Or.inl rfl) (by decide +kernel)

def mask10 : ℕ := mask9 ||| (0x4202b6012300510c2c400510c2de0446a0b <<< 918)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage10 {n : ℕ} (bad : Failure n) : Valid n mask10 :=
  batch_sound (book := book) (q := 144) (k := 42)
    (data := 0x7a2212d30239c0d2cc08ae6714993805516faa8e076d9c50c3fc64801d03718c06a20c8c940042d20483d0c90136c911d5ac8902c107a15062018e1305073db2008a87e0271811490da40354198c12322021a881e1105a0f88a6d1ba8408722603809074408d06370c05f05e43930546204c085084ec1a30573e4139053dc1fd05461024071583f1ec030046e812b1c00162902008c7001b8a4080211c00c62902007c7003c8a40801e1c1480fe054812046848504908b601080f920dcea085042305200680d0a11b6e185039a0a0cb8338954900a36203c228120400e2b0642a98c7a8b122383809005c14110432c01d06610541b3019c90448c07320f43cf0c6aa64281d94a036ca09423d2281d0a016ca0888b2201c8c409018721d4741cc25711b1c00c229020048700098a40800f1c14827a0cae82e603005838a0ad280981202a840a2077c83fe0c583a3101002806400040006c85c0858e0a407f0068820240b8608085302c32f03a041f1c8606470ac2448a0b93cd2082d2c0d4a24825d69047c143d0a218204ef2659940c50204810038ac190aa469882c48850e756092024e2860734702ac0a0d28a204e5a0c82b11c9a40800cf1f9bcf024123cd1840332080ac623930ae408047e6f0cef02413991584046514100832d85820ac683da030c404810390440f88a6a0cc43c8800e9606112808501354c03235771230078e218a07501c04b0242405abc405df8e01d05ea2823529039cc90011907366382172a07825b10540541e25b6b4021dd7abf9150044da89730185d008014801881c184a72220518682602082862061c85a6018bc67e603108121086e300ca12b8d980d1311e503ab8806cd980468d9e503f0e12d9408825e403b1a012040202381a0c088e28434090c7c0d8306841d02b06f41f1d0f7c0608090836ae201e2304ac2f1093621c106a46072420854090200503c4b1902d02863913d1a04802e12088405a0198184a02183a281200b84822103a81360ea47826a0c3b821e0ae4204810120200b0422f8502a489e0d04c017070441401055c39506430ac1150b019918226c2988062fd43e90d98cc08c1c06b3460364102408018151d02d3989181371b0c849092900e24852840edc14dca5030235edc9c0310c8bec67023195900d0542b06405a17511980f0183aa50108b6e3180a643841f94d9410b8410a012040ba258b64086e09c09a8d02c00f0505410b503ac20c30bbc20d8130064107d06041c9fb0e641a1f09c41e14409020240140f0583007204d06a3a030830221216806606128086108b0e81160c08848ea04d84291e09a838ee08782c10812040482b02c110422a8a922603409005c2411080b4033030940430745024017090442075026c1d48f04d41877043c15c84090202415816084550a05491241a0380c0d0c0bdeac304f04102038096068481381200c81c88ebdb902011084248bb6759020150e4c05040eda9e4180c2703040930120400a07900310c23040910d02c00f03054043a2578a064c604e32401ec3c03c9ce05203cd28195245b09478e0e6913b2301e8101e9cc0e41ed20194192578a086313b2301ec040b5d4e0510b672819508091580d1ec5e06044711e1b8a839d50c0ddaa840230fe7ef1401a254401bea4621414b9c90502c38561a883a015212507c831021d569047c06ad092491201d18809020051902d0286322204646a3a030830221216806606128086108b0e81160c08848ea04d84291e09a838ee08782c10812040482b02c110422a8a922303413005c241107004200d880ea08405e44118c2b0590ec182f041860a2c42081301541451024941a420346102408018051c8031d0004289ca1131a7482520801588040b20810a6ad83892054813e0ce94f283059e94100a6532e69070293381012e36820208f984336604587310122c404810038ba1fa120f9e609c8888d02c00f0505410b503ac20c30bbc20d8130064107d06041c9fb0e641a1f09c41e1440902024014720583007204406ad600027b5bb0c0b47e280b4604382a0c00850607c92304893d18c494128986403d120a49410494c40299f52ebcc04a40899b3cc18802d2212f140293430148a00e190085411a5815c841f3221c342901fc1d10bd41c845b008409850ee421182b02842750865a411f01bcc3210857302408014721902d02870810d1a04802e12088405a0198184a02183a281200b84822103a81360ea47826a0c3b821e0ae4204810120ac0b0422a8502a48860d42c21418806b85302a0600816e04c82260eb081584663291414f82a21524b6854d08051f1f040706020d06303aa408120400e030462e87e018f23750858d617b8201524cede0e072403e62d040360b54f40e0431b8205583828a61f60c041be619a8381b199e0a0412a340e7293748100e5b2a0280d4cc12480c096daa028097334080100b1610085304042176090051c8162146a41dc4106a3a030830221216806606128086108b0e81160c08848ea04d84291e09a838ee08782c10812040482b02c110422a8a92200347710602e042000d8c948082bac217049003c44b90601c3038c0e86fb48c602d68a4900d0e630410f2e14c84aca1368389da0be83a3214b832a1810120200785a160565e85322883007003c181504004023007c1c8555790806574da830174cc3c24c0e680cc281e06b01a41cc9037c1c48c09020061d42809c2535e050c60160078282a0200800a0298143664511019afc4e28703e5fb26141edb50403a00600d8305e057821418100801e070324f8160540a08c01c00f050540c01008c2a3400029424803e2a0308087640a400d038fd5f46036482d61dd090e09137d7369c38371f6d0a04a31a9200eb84098520240801c06010152341c25a44fc6465080ca9d440364aa0c1b3a99286009e8291694160a6b96603a51a88940373a22500c289a0a0b723021531025f701421c26058808f412302a3d48c070c40480a1f9004087a1e11c67c89c8c4d4038043e2d180e282092025011060040370274214c2b02cc3e4c40720d4065032041330785102408018160547504c9d3c244dc60260a487b8540c0d80ce04140f0cc31040509808182818e10254351ba0a04728e808301b67020a07830a400d03a287114c90d858230874792100a10093818133f004a1981340705ac6705484a2169809741e4043b10120400e02864021504694653d09b0c)
    bad (stage9 bad) (Or.inl rfl) (by decide +kernel)

def mask11 : ℕ := mask10 ||| (0x10118c4555864bf551e42f0da5165269d58009 <<< 1059)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage11 {n : ℕ} (bad : Failure n) : Valid n mask11 :=
  batch_sound (book := book) (q := 144) (k := 63)
    (data := 0x6f1081006e4007003c14150300402309df450036605d0308c10ec81581661f26204117e0ba82596402f4e5a402b9b665043b08120400e030080a91a09c0979002c00f040540e69080d101e3309825181d942b001c151092c4208130154105102fa4161d0605361024080140f058031d00021a44ac800428840802a208e83ea13d8420220cb883c090c0f9d84332049410866682e2123040f6786021086f98786072787460ae2403864540b6589605795d024c4007003c081501004023007c11d543017403f02241d583b0254186f03ec15d0c080140f2009f2ac0a71252005801e060a8080205b8132089832ba2ca010c1ee114304c72125140a66a50a26067670700da0151f4f030461364140b1f1f040706020d063032a390122b01a3da26568168b9f052d09090000b1081003a4253f060780541900123c14201d41502004206e42890e0952818190c3d02f7c0310010744086efc82011c5209746ce03000ec52460012112e484c8406842040ac03006140a88b22a78488d9001c00f0205406552dc0a0dfc1f7d06e4c4201d142d8bdb04212084a8f61b8401bac254220e0a11bf0883815eb508c65c4281f7b06caec201d50c0801472200f635914711921a6802e0e0a8180200280a60ca815804e03c84100600d8205e057843288120400e031a64084e0dc08b9039441810804ca229809920a3042a62c8c112b1bc5023308c100f9049440430a881263b8c8a2703f438d9412a6a398307a20fa1583049b9c0c09b983a7bc1006e482220f24204810591a41b2243f98264c88a9000271081002641521a4808b0cf202431030e403d0c3422bf0521c95fee2834f01a1c1393368a079d0b100a0d4607d38a9202942076340240815847154cc110582424448800e0078102a0200804600f823aa8602e807e04483ab07604a830de07d82ba1810028e4401ec55814e21a4080de060031e9d00b43824c9e2b4a08848b5200492d8ca056c5e8e42813b86838f100960444400c414c0ce0a4040bcc800d241d0081dd0012c83a00d26e296d998600e7e0e6181304732c6a70756a5a940305682220304b924044a18c0a8c404810120422a9987897a14c8861082911810a54603124106000001dc7f1de85002d581860b50762048d581e01c69c10393de5054e280eb1fa00c58faa5010b528a0c1cc0f6ef0703c90d49014a102c5007aca11c101e9d58603e896b69402935e40489201204164898b40586c892222ca0b62124000f4420400310ee0817eed08075dc3db09602c1904ac8040e8c9b281c4c409380240e303aa43a304304029c040c10e9b584fe155382a3214b843908120400a3910a6685a7210848d08210a9dfe42827075af0c071e7cc20274ad6b20e048fac198060ca077b288c1b382141424a0753d2a84ac3022df86cb0e03ba42c32820931480670a8c1b5d38150dfc802c6be92032ec40765102408018281507f325108103201480fe00d1040ddc2c30a84346c1b302f4195c3d06c43d30971b4101056bc373e06091620240801c32175094010f1190ea102200383c028c06f0a300ba709715a2a4135306ba6040fe81180da0038402401b3a8610981803c0d84017e540181e0e0808e102019c3b09ce6c4281cbc67e18c03e94181d5080801472200f60708e38a0404814e0819e839613e8310b5440a8561182c8e414a082d081568402970f4049036416a302461928210e080a8d84049d0c1085a102abb110052e604810120ac110422a9985517542004001f41a040238f04c07170603078181d85730609e41e04080204704047468201a9bc0c0e45a358402e760001469d001406f4a8a054472053f30234a254a053a623072827ba48ca094f8b4628160c860487102407014230fc042ac9c0f645147be0331013c8466a1f183907205280960ca944246404442a0941310663034388c123f4141d672803e0f15f9ca0031bf0bba601494af9408ce60480c3a83e228264c12e2bc8a18f0029068100823c01b41a0401f8f0065068100763c07003c1c150400404f0374184a854e3ca0a1201993022874518a08b419447020c0a5d044683201584c09020160a053118262da04e87be4004c05000800c43d01c0e13b3f85042b61224843ee0009c41c044bb5e01807034df8b81409262682f804b34149c16c04290a4c01172e37e301940fe82465500934b07e2a34822f73c6ca0ef49e0930125c807014230fc6423c3d3142e91391e01060d0200e078008834080351e00e60d0200c07f98f492181bd2728504e6a1f18390720528096108be0abd24605a0dec70f200dd1fbd6c604729ac72d200c3f4141d672803e0f15f9ca0031bf0bba601494af940b0e60402c140bc29a1a570fe7cc8970f00010681005a3c01ac1a040160f01c00f050541001008c01f0721508718103075042310761ac069073240df07123024080187509cd4095c4ac7800b834080261e01020d0200947801a834080231e472dcc501c2fdedf1c090265f5a603a0934f4b2010e00809e06e8309519a6f141e10c3c86045149e21411682288e041814ba088d06402b098120402c238a6230884840910f42c20102e41481501004005014c125d6d03f418f509cc1e57f07c381826770376102190c090905603c221547b1880b91201e00e20d020074780128340801b1e003a0d02005c7bf0104941574381e6042588516980d151e40215a8a4f289c09f18350e7047ce08b88357a7043b09a12f85fa081603fe501a90e007914a2605fdcd9010ce2028462e87e321561e98b022a3c00ec1a0400a0f0059068100223c07003c14150300402308e431a407862829d902b08700692e68383f30abc1618208bf05d4115e91c6c001cb480a1002fd6da98482a4b760bd9912097610240801c06010d32349c4304ca10f1e00560d02003078024834080091e00460d0200207ad9ed9009670fb4605022120581a60212808610aedc00450236705c802657169c1408848ea04d843a5a0372123033ba063b821e0f0840480e02864718625420058123420c3d1d01842011060b40330409404302193342e70b540e42a060756016a2b101e68454d081253412405d1880ac4604810038ba1f8062e21200c8818f005f068100043c00e41a040008f00531481008e3801fc52040228e001b148100863800c452040210e00191481006c38016c52040198e)
    bad (stage10 bad) (Or.inl rfl) (by decide +kernel)

def mask12 : ℕ := mask11 ||| (0x3dc09e51871828e5483a61 <<< 1208)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage12 {n : ℕ} (bad : Failure n) : Valid n mask12 :=
  batch_sound (book := book) (q := 144) (k := 37)
    (data := 0x13e62077b28c0cc1834208415837a084a819726048999900ae342aa905028a226818020dd21323e900b01316cdc01c12c0a49322bb490431fe4b4f2013a13660967075be0c940f0a60401e2585a4f86e0508a8cc8a29101c00f060540dfa0a24a05f8c08001b3826810460877821180e09460254fca31823aa128a08e63193f3015af86087dd449b28236df8808888ac200ab040425102024014161280214c7f81442205801e060a8100205b8132089832ba01203d848220e3981ca0b02280c61055832208ac20480e2b00c1187e018023748a19104c14901c500c181930930182043acd510049815bd00a502fda04d500e5029a09a07081aa0c4f0863062092900a4f1412501c308c0a86204810238c40c88c3e95c63c8a11104c1d1023418dc3017c038501198180198150201c984bca9880f641f2e239ca0b20ad201d402c606663614053a07548381c0a1c88b6100a6113c8301c990090200715822150ea71402204802e0e088305a0198204a02184a9856003822e0c5881cdd205824c404eae0615123058c6102605c8090200608c0f1d4741e42d913f227482520801588040b2081084ad83092054813e0ac7be1ec85055601de180dd085f61082aa649cb480a02347dee01c1256c984044b24100b0e20400a18900518a60e06c53c89f1102c00f040540cb503ac1cc30bbc1d9686d310a00340b490206efe03015b470ca243201c5a8846cc01863181d60409020071580608c8135604dc882600b848220e0581a606f486da108a0980f61208838e607284288a031829560c8834108120400e2b02c3d8a86192722684409005c1c11060b40330409404309530ac007045c18b1039ba40b0498809d5c0c2a2460b18c204c0b90120400c1181e3a8e83c85b226647e8c408998520191a9454a05eaf2328190490ea80f8100f702b02010c703751342f8c8cfcc08260f500bd3811a08218a3c924805f448f2819608c60b865180d504090200511c8014c361fe04c888260a483c4f048802f41d4c49025c0570331c064a89c448070c29ebd30002a8804b1e638c0d44c88c601411e09a83e53a0d94111da440412a0120400e2b07e590b8328b12262442901fc0120098919b080090046348301c845b008405b8e848a06e3406281d182908d406d108e1136281d156e3b8dc6314011ca544584022ad14d7a631204745b583021cd4090200715832154183fa04b88e9a00b8402a085a81d60e6185de0e6a53204f21400b8402a0829fee366014d18c0eafd87320bdc9a4404e20ce42048101200a0b0420e04d0258451d018418110802c0d303094043074587408b060442075026c1d52d01b9091829dd091dc10f057210240801c560582215454290c5a1282204802e0e088305a0198204a02184a9856003822e0c5881cdd205824c404eae0615123058c6102605c8090200608c0f1d4741e42d9127220980820618808720bf8188f6c0543026bf074204c20d1c602c4438202403a6a0c081c063820245306a0c08b0c75a09381c8d20ca0753602407158321547a2342b31244888c298808a928121404e003ef118704b02a02008074012bc5057f2680243026bf93490c08740ac212e45c80144805019c0c13ac0524029c3d2e4fcca22818b47c8504820492bc503ad0a048504bad0b214108e4040e4169ec0f86e0508a8cc8909104c017060440d455106cc0b650f2022a3d4a06ce07a520328208630206d7ce050628df300519fa6c9ce029294d281e37398fc6ce08d28489301711ba1c94500e280156ca0a4420867240202401416200023307f8120228e83ea13d8420220cb883c090c0f9d84332049410866682e2123040f6786021086f98786072787460ae24048100b19a3d8a86199f02384409005c1c11060b40330409404309530ac007045c18b1039ba40b0498809d5c0c2a2460b18c204c0b90120400c118e43a8e83c85b22364413070c15f07133423707997d0200395e80a09420ac0a109d4252816424a081526202464000218d9fce020034092d281a5630812eb42c85042b981039032169ec1c814228e1222a4409005c0c110232c01d067fa8181b8c220a05710f43ad0799702015b2a444803fb112006945a006ce078a0320195d00901c56018232040171132204802e0e088305a0198204a02184a9856003822e0c5881cdd205824c404eae0615123058c6102605c8090200608c721d4741e42d910f2209847ae0c0606689200b130810ca24812e02b8298e06e814801a06a5847a1054472125077323100828a12402d0410ca20481002900011981b0ff021c441305241e278244017a0ea624812e02b8198e032544e224038614f5e980015440258f31c606a26446300a08f04d41f29d06ca088ed2202095009020071583f2c85c19458910d220480820818818721698062f19f980e421480b203d7874d48c0e902e60250547a902980a3a19836603bf84900f06c04810038ac1908e0c1fd0214474d005c2015042d40eb0730c2ef073529902790a005c20150414ff71b300a68c60757ec39905ee4d220271067210240809005058210702681082330b1040759f528180acc8e49060159ef28180ce2484281a0c18460734140a638140a310fe0181d98397cd93667a012e6cac8a704237398c0974a302873048c39c1d191da5040b1812040e4310f07d18e3340831102401707044182d00cc1025010c254c2b001c117062c40e6e902c126202757030a89182c63081302e40481003046390ea3a0f216c881912a3101514148070120a07538018049ca05601c04b03424090a6e5480ca7e23281c028d88c0ccd4002b60391140159a8c40b3505201d4d2281d4e0a7202273015904090400d12cad02cb77145207482520480047448500001b2ab3e860390ab61024815204f83427ee00c81054b6a7181ba2168504a9d3f943e72b0ac1440db6504b02ac5351ba40148413001fa2301a61cc090200709023128792491891442005801e080a81cd2101a203c661304a303b285608a85c251024b108204c055041440be9058741814d84090200503c1600c740009191432000a62102010481d209481080104d803c1c0200710304992b61024815204f83c26cdd8812d200d289272c7040020d962301288c7afc9f3a4134be78de704e921299980381a24023b0810038642e948540b60f9f3227c4007003c081501004023007c11d543017403f02241d583b0254186f03ec15d0c080140f2009f2ac0a713d201480fe00811a8c14093628141410862d8042070f6524056398c12af41c9036605006d16980992d11542529046aca90063240f0bfcc305b04094e8202c940c0c5220481003864020f2468404ec89c10)
    bad (stage11 bad) (Or.inl rfl) (by decide +kernel)

def mask13 : ℕ := mask12 ||| (0x1f09060ced420250d4d47027 <<< 1298)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage13 {n : ℕ} (bad : Failure n) : Valid n mask13 :=
  batch_sound (book := book) (q := 144) (k := 37)
    (data := 0x2c00f0305408d658fc60e08fa2482818b2a360a0766148281952bdf8405ce0d4cc920734016ad770d22052093441e2b3819c7a905ca0116690733814977727660d20a9445a813819d0408014720581c46ca7711627a8383018008e85130006003328981280a8180200280a6030e15804e03c81300600d8385e057810c281204164258b4328b22c0af222a4ce9002909180f308156c1c4902a409f057341c067046ec1990816f40621302fb2c60473e092027a77018c056720200709032334fe248ff81142614827a0eae82e603203838a08d280a81202a848a20bf451bd860387678c0007427e405f401a31548b5b0e06b496a430209cc08018051c8031d0002e50b91132605801e0e0a8300205d8246102409810a0a68819e1064981221062826e10428048102b02c068502a03102244c090c7c0d8306841d02b06f41f1d0f7c0608090836ae201e2304ac2f1093621c106a4607242085409020051c84b1902d02863910d2604802e080881802054d4a45b0801ba0e2554d23a20707a992bd28200fdb606489209039f58100ed400488d8756a007122d89ca00517812c18c0ce2a04810028e40b1283038851302411cc0c362825942860862570201d0880670921813cc01e202198207db89b201b0b4b4a095304c019031f4181062e9c5594ba8481567cd9a0e0787c271068410240801472334303901c3ba44109ad613067c6203e0ef94403402a0400800a02982a1cbe0496980fb49e40470fc1e3a9c11473c4e604380600d8191a7ed940882524042a08122b00c018b42c8b02bc0819300672481008a4807076c1e610f542113a1b10a0d0c0c97060a95181ce16060465024019074842290824bc1cd08b742d4c890a08541024080900f1280d06471814425a6802e0c0a81bf4063140f06430289e80736c200ffa00ac90803925a16b8861c1904bd28603ac43b8921c1c37ef8503ac3d0e6361922800d39b621880250a28c1478a302b908102b01e0b13e49a40e28249fb586089a342025770f6c20c236896265008f19120220d0e2419d6329560a0a7415270b2c0a59f09bc0a1980c80362101d18409020220842007c452d8529140250a6204042c8c069bc1e2026015030041c708e41e42186096540ac25d0004429b5b0281f984eb014900e58b2312222801f8d22d98095ac5a42be801102c83a9c12ca2048100380c0a8f462a3e26489f9200572481007a48c6840749a18184bf0604c40286ca000378d56d23829653a1b10a0d0c04aa882d8c04a81406ca06ee006f786054c107a02481b20f3434201c4d0c0c3856c85000a01406d94001bf57c02d1814a5040eb26804810038480286425060490914278480024920401d120005248100704b3d44086c102c55090c0239fb818381d9c3017c2d41646048562041a102602a828a208154516c6011c428921c0e681524069588064c20400e1f806008001d0810266480251f6b61814a9a0025a47041a6ff10120a8200200280a60c42ce84ae0f91e94126052a08c0ca0180360217815e0ec4604810030ea1c0264e92e08c8959204c1db0898c20708a0195100eca6740b0667030a88130687120ce61e809206c80cdfc8c08981964a2400ef510d9402d1230323901204044108400f88a6e887225048b5040ad51a8281cf553080be12a8281d0d61060e63c28281da96460840191803429024282150d60d0608f0e68281d6509b4188ed05f41aca336ca055c722021504090205603c2d0ac7846a049893e4419015156201e7024ec38a131c13f7a384c7031e8291694160a6b96603a51a88940373a22500c2c161fad98165cc8bd38e900e3305631804643f8c601c90e1302c4047a0918151ea4604862024050583f2043d0f08e33e4484900e0ed83cc21ea842bb21e081bf5106418128855610a8c0480320e90845210497839a104b2610d8704a19121410ca204810120ac390440c8e302404813093c4f200626d910a096f34200c81492460d8a2b80466054da3ed588c240f13203621412c8374200d46be92b8e09854740610704428fafc30a079f8820261f9430801f35c083026dac890a0b47e1828261180901c050c8040c4ce2a08d2c2847896320e1758301aa806480986ba83201a844067864310a0a688d007138278013807ac04803840398183f10211bc61c7240289d0d30c09867c26f02bb41728c60657102408090cd084cc07ccb46244709592e0c0fa80e970064619c12e088238da06169c16de18966043dc85049813e2064042999a000e368185a700f5c00c4b302003dc850498009f10320214ef8a36c0c0fab70200d4ad26ca0d29c181a04809020160a03904cc13251e9119258be248500b2373c18153cb408504ead0a1409180b23e5002572d89b200580a048f940095c801b1364008025b445218001a3d492307044d0cdc7a8511c02a80ee04389054a4c091403b703c50240521388048052503b964028d23018887a9b0c0a1de81b282268248078350240801c240c8220c5090c02fa1182453230285190c0380f42f140bac8232360d9849c50c086e1e83c8f8100ba2e0402b598224439c12c012ab70c00e02d39b8602b42191900654201a108103c8bc6615c21954e22c487710602e042000d8c948082bac217049003c44b90601c3038c0e86fb48c602d68a4900d0e630410f2e14c84aca1368389da0be83a3214b832a1810120ac3905a720565e85322284809001a81181b2011e400d390b7501c10ebbd6c05066b4301411848055381012474c452400a0074405033670cb00281008779c289093c3c2edb84a64e0916219b2826a20cfcc0965402024088210801f078f4326444093e4419015156201e702cec38a131c13f7a384c7031f0118c679c0c9bf341564904ebe29c9400d5a72500c385601380f210340304000d7485d46381217248ca01d6891804383c80863202007018d32007a0701b0ea443c90b60078182a0389852a04cdde67d06c9021b2b8318108e0480320cac84aa0e5e29f53686c905f9743831c1113f59e6c701775a31410e8a048102b0e4068320c02f021c4ac970607d4074b803230ce097044140100dc09d08430ac0b30f93101883501940c8104cc1a104090200634c7504c352751d910724748014848c0798312b60e24811ef810145ae040438a0e033823760cc8312590b9325b2404aef440455598994191f2265022b9812668426603e219547a40821201c00f060540c01025c1d410811c882ba05600582a2145884901202a840a204928348408ae2048100380c029c601a380080142064bc50e94163b06d4149831081691181514112399cd2603a1202ca9923067e088a9e440418b0c0cb49836896100b4599b6505d4391012846040ac3905a15a36778528d488112)
    bad (stage12 bad) (Or.inl rfl) (by decide +kernel)

def mask14 : ℕ := mask13 ||| (0x3866921a02ec8219206ed84152025cb10a3001 <<< 1391)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage14 {n : ℕ} (bad : Failure n) : Valid n mask14 :=
  batch_sound (book := book) (q := 144) (k := 53)
    (data := 0x626203830034ad302bd0980441d9a1c6ca09c0892025e084603825180d503d01240d90286a728b0301d600a1b2822b1b02d28252b22dd8a00a40e025060298610240809016334210a0aa2764470aa1618581ae12a0a8100205b81320898323982603d848220e3981ca0902280c610558322068c20480e030462e87e0180200488d9502c00f0405405dda1230c05e924201dac60a30c0bac101cd54706b41dab080c1d745041544c8301fff01e91a4281d8c809158720347b18818711a2a292c3027636514048b15e4044d1ec940d09682a2a6013d03f119c046403aa5045216e3180a682ff528506772a1008bf7a8d3870493629a180847682fa05edf299a8880034bd2140f0c20480a2e896849024e079022a5407003c1c15040b4033027a436d0835e66e3083034b08834631830059b84a0c086114063052ac1910684102424158720587b064c381142a098141c1008ce0810eb82309204b80ae0c6381caaaa761019982043860ea84919a0c784aa619982ba0812040ac391640685a6c015222257710d6c13d83c6096044155a0e3ca09140199302357d5024c0ed831825cf738f90a07efc180d270b2c060ad0444062b4d311b10016d8a428251c8090201608428080cc2d87c91102a538205632b4141070a830738474141062484d06c0c1b701f02020c704760ac02701e4195420d0608c0c39a0a08d613f20082f02bc191c409020561c8551880b1e20438ac3b048c0026d430401e0e08818020538182124215800e08b841620acce5b2a503dab6e140c5182ce03248048102b00c390063a0322c48859530386181c3e28607e3c1815040b403302667180028d8501d6814d20e0835a78fddc18403926220a0835bdee4838236e260a08702e04a8d84029b71920c0802c4438d84029a70920c085410242415872058221ecea81082a85861606b84a82a0400816e04c82260c8e60980f61208838e607282408a031841560c881a308120380c118ba1f806008012206541300f404c1a860875c09849025c0570631c0dd43d00041ee8407833418f0754c33305421020561c8551881902d1681022a09806059101578284200b12080950c31040509808183d70760d46e8281585429448e0b8f2182a0c7f0e0406402e4607651b0e82815cc6f21b0e04dba0428249ebe0124fd0061025b13f40091fefc20d900e742a6040902007090050c831400300728400a801c844080402800ca110200f8a00198440803d280002110200f0a00168440803a280116110200e4a004284408036288c6204f28813fd84aae1a141082484b70804e406f214134070302948f8a024f4409a1210d53008583284a09c1cb201ceaf0fe407a904702a39301e118090200f088790b41f3a488913028001e110200aca25a58c1d1726e503cccaa10981956c16503b07205280960842526ad38605f1ce638c200d45bc8405c42854180c3b7847e0c021bcbdb0802ee2e64180b0e6048102388c0f9d03b8ed025450019c220401394006108810048500901041c3106ff401d08dc1d52010a18816b849aa05202c821de0b08132aa0ca85be137006c202a09c4090200512c80348ab0f4361fe8474a00408440801c28003a11020068a003d8440801928009211020060a003a8440801628008611020054a0120e8811a0c6e180be0bc87260a8c409810a109d83460ae7c82720a7b83fa0a8c20480e2b07e3d806008dd02265000f422040091401c00f020540401008c01f04752f0d52032e278ca08713102c869480862fc1750553431105473024071583f1ec4b02cb7810d2800ae1102001ca012020838620dfe803a11b83aa402143102d7093540a4059043bc161026554195077c1c09881504e20481002896401a45587a1b123420a50007c2204001940019088100005013074c1a8901427180d2a14303a989204b80ae06638148ef856c1403f03ba0602b860ea84b19a0c784aa619980c3a0120400a0784431128338cd22804c2901fc1d10bd41c845b008409850ee421182b02842750865a411f01bcc32108573024080140f1902d02870813d268e80c210088305a0198204a021810c99a17385aa072150303ab00b515880f3422a6840929a09202e8c4056230240801c5d0fc031705b00644ec981200b820220600806e04e84094b1a9f8c1c1d46490503945c6c14133a290503b06a032811020998340a8120400a0782c0e0c24b409d1300983181371c02d2827e4cf88050540c01001405301870ac02701e409803006c1c2f02bc0861009020b2168bc194591605791392605801e0e0a8300205d8246102409810a0a68819e1064981221062826e10428048102b02c068502a031026c4c290c4534201ece98609d7d4202a5747b8800280f26ca085c20eb4524806873182858090064256509b42181300412c590094c2664010b568d9417462041ba8120400a0790a25058420d448d09a132b768d6c381cbd207da10080c41a3a8d202a180080057f40c0772a316930150901435fdb78af4481ca158f7e1008a0da77894448352098f3610084944178930360586088b0bdb282360148a0836202456018d82a8b4440ac81332685840205c83a82a0600800a029843205601380f21240180360817815e130c2048100380c2e9a62d9020dc89793024017070441b6720e490e0936a832478482825010c14d009005c1c11061d409b0542839ed9002b212304f6e103b821e08a42048102b02c2a8502a0564c92142544c1305240049462a41800014878011d75200088d080f2a603803a060964515b0803a60e42048032077cb7eb2070412a85b01c1097deb20b6700350b62d9c0321c0b70e70483191010e4c048100281e400c41805e3b4894131ec3180eb146098109c18030c41004000923b4a097316f1496382a13a1b10a0d0c0ce6808db0e01100af7830380880dfe0818114c80480320cd486720a30c62043a28c130b804054cb65044a1031a390120404866842068aa3d99878d0921342c20102e41d415030040adf8cd8c086508c2825902b0590241817b072c420a26461b325000f19b433012523054a09867180a58409020070185d00c5b004d491232685840205c83a82a0600827aac802430100e8810fceb0403b205605987c988125226448c6701b949094093620a8a2702a648c130c2048100380c2e9a68483e09c88b93)
    bad (stage13 bad) (Or.inl rfl) (by decide +kernel)

def mask15 : ℕ := mask14 ||| (0x2901084792987784f9da13c4a68f <<< 1541)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage15 {n : ℕ} (bad : Failure n) : Valid n mask15 :=
  batch_sound (book := book) (q := 144) (k := 49)
    (data := 0x209020108b0160ed81c42c8c0fc0231520c03a9500b4a0b8402c0f0ae88071619c8993824e31900264e010e4069cc605d4281207181d520a811c491414868012141709b584fe1353832b1c49141ee58305c108120400a07844428c816922601b3628058003c120401e96005f0481006a5801b4120401816007b0481005658004c12040139600890481004c5807003c081501004023007c11d543017403f02241d583b0254186f03ec15d0c0801472200f62ac0a71252c00aa09020090b0003824080212c009209020078b77040bf768403aee1ed84b0160c825640207464d940e262049c01207181d521d182182014e02060874dac27f0aa9c15190a5c21c8409020051c8853342d390842468470b002b824080192c5382067a0e584fa0c42d510285b01a9a1821e81246000ae7025a6051fa08052e1e809206c82d4ce00385420a3321630423121cd854b9812040482b044108aa6603c5d508c16d5e1030b000162328a07305418010c232806ca0d44a204f2210420980aa0828814220046502c14090744068d691805cd409020051c8031d0800009191132cca82023672008236100889340154b420112e574125043d28c0cf8a3830234013982361005793400c09c20112fd18a90602b1ec8048300a500567282a50e8aaa480a73a181aa9000ac7b290601c7404880a431967e9a00d8200624280253d4402357040557073363017934880a41202408158550acb62d4b30a482a1122c002e09020044b67a8810d8206fd031404e7428502b38602f84a61ae1583041a107a12c816698c0ebba8da4504ddbc10069282020f042040ac591a68b1ee3f993021e582901fc0c92aa02418020710304a18b601081b9a08c4180de0c90503ac2fe40c11932505010b3d121407404c8a60c02a4068100f0dfbbe8c1d109025b826418123b821e0f0820481003864020f25411a7cc8871601c00f020540401008c01f047550c05d00fc08907560ec095061bc0fb05743020051c8803d8ab029c434b00128240800c2c00660902001cb01203996812140bc2031e140ec4ae0402a02cd90361c02970485038ad9a0361c0551c0486032982600c81a4211483925e0e683dba16a6448503aa08120400a3919a908e2e20858016c1204001960041048100045807003c081501954b702837f08df41b931080857e391521604005b70016280bc024199cce064eb095088382846fc220e078ad42319710a08dec1b2bb0808753020051c816200623d91481012c001a09020000b0160f00a3033c28c03d4f23038428c03f3822e20d5e9c130ea182b840c004014e544c0b839ed90130e28121d1940e78070201021f0fca03807318198207852020051743f190022ac3d3164514ae9a00b8402a0816806604f486da0e6bccdc610606960f068c630600b37094180ec2280c60a5583220ce82048482b01e0b0f66192702885407003c141504004023007c1c85421c6040c1d4108c41d86b01a41cc9037c1c48c09020061d4273502571432a05801e0c0a8080200280a6050e15804e03c82280600d8385e057821418102b01e5905a0c93e0540a095dc40eec800460a28057a10e088341646c41810e4dd0501cee68c61812a9484044a695fe18180bf3291407034a60046136a109046900dd05021de891010fc384633681409bd84c8501a4c0c0b042048101202c108501013a6848a01502c00f0405405dda1230c05e924201dac60a30c0bac101cd54706b41dab080c1d745041544c8301fff01e91a4281d8c8091580f0347b18818713e2b1942032a75100fa5a2905079f8e4140e799ef445022ad51140f08208a20a8001f7eb571c10ca2684be17e818580ff94049332205309090068c44a450494d0c0cae2028ba1f8c8409381e8790272540908940001c453268a0361602d003d6e90382885d6060a40a38fca0000001904ef5f0d15402d3d00006e90382883014a1b281ec74028090e0789504c0190101b66210a0781c38100f72323031941ac14801c2030fca06f708c180101b52428225ee80c8096811819d5009020070c8040c4802a07a29e84d8ac16b04941030de4043060d083a0560de83e3a1ef80c902606a82c1b8c0643820d48c0e48490b012040ac0781a2585a56815226a56bd8407e948a282287a0c80e46852005039053c0002a6a454a28003f5342005e9009857a097ca282825f00a28200d486043a048cb930092ccc8021a09b24093820411218c048ab505451400bcf6c80975602408090cd0842814c261f244d0aa1618581ae12a0a8100205b81320898323982603d848220e3981ca0902280c610558322068c20480e030462e87e01802004899958760918004da860803c1811030040a70304248413021422890524a0824a6201d4a2e688fce068915154381ca3059c0649009020560180f1d02d06458912f2a04802e0a088099600e81bfd40c0dc6110503a107a1d683ccb8100e795222401fd8890054a2d0036703c5019006e8c048ac0782c068f661b896150a42d41a0601acc042a060486da9414047dfb03062d26d4180cf0408e2685a03d3a0505200cda0501a098625e9c0e9a7c0b4a27010ee0fc43a00eb046305c328c0b0c20480e02864520f46b14450c8951542c01b0052d2828730812c0a8196a0758398617783aa19a1040463144c0ccc10f100e2c042506cc010683181d53e8a3738c0aab7a2012a919cd8c03761021c84090200701823174812710691272a09807a0260d43043ae04c24812e02b8318e06ea1e80020f74203c19a0c783aa619982a108102b0e42a8c40c8168b40931504c0302c880abc1421005890404a8618820284c040c1eb83b06a374140ac2a14a24705c790c15063f87020320172303b28d874140ae63790d87026dd0214124f5f00927e8030812d89fa0048ff7e106c8073a153020481003848028641891a18039424854c0e186070f8a18238f06054102d00cc0825010c1cd43d0d9452201d5840898ca49b281fc8990a091dc10f057410242415872058221547b19a4480a82600b840220a00838216b90008c1270562a0488097435b42348c64a0291243263380d93284a0342b411102b1d5f1b302a7a460967102408018d31d47907c27326447cac3990c132cad14602409a84940d003181e7043872120a01d1940073c7020130087fca0321d72610047848230565720e0598fc70330324846014dc00051ec9bd5815852e94cfd208707d21280f4fa82cc0457601c320c4802a07a21091811e2a05801e0a0a8080200280a6050e15804e03c82300600d8385e057821418102b0e459032169ec05408e95)
    bad (stage14 bad) (Or.inl rfl) (by decide +kernel)

def mask16 : ℕ := mask15 ||| (0x398310716398300e778542296b507606821180dc9961381940225 <<< 1651)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage16 {n : ℕ} (bad : Failure n) : Valid n mask16 :=
  batch_sound (book := book) (q := 144) (k := 80)
    (data := 0x4f228100786400448a0401d990063228100746400e48a0401b99008b2281006c6400dc8a040181900892281005e6413005c241107004200d880ea08405e44118c2b001c1510a2c42081301541451024941a420346102408018051c8031d00042886a12b3200ba45020094c800f91408024328584283100d70a60540c0102dc099044c1d6102b08cc6522829f05442a496d0a9a100a3e3e080e0c041a0c60754810240801c0608c5d0fc031e46ea1233373c2006047918501da014880940441801055c39507530ac1150b019918226c2988072fd43e90d98cc08c1c06b34603751024080180534c740b491396447cc800e9140801d3200de45020070c8003914080183200b24502005cc800d914080163201024502004cc8021914080123200fe45020030c80209140800b321480fe045104002570c1010862d804206bda02444880374364140e2414801a07e86524065398c12be1b8c92603f4d2249804b57700367024b74049812e2c048100386471a00231884ec8811900152281000264019c8a040001904c07170603078181945730606dc0dc02060843781818cf470cfcc0b5273693010ef05840a15506541df07026204b9308120400e1f8085587a6f923228a60022462040221800871881008660020c62040209801c1db0898c142901184980469b20168c09767643c1017f902c8301a3340192ace01aa2091012ea404803210f385121298785db7094c9c122c4336504d4419f9812ec60481012044108400f9ba08c8a018007f1881007e63c50e94163b06d41480b012c110901651344c0302301b1fd010077ab16028221071465fbd9c38054936d0c062e418148383e507243020560b4190ac6105dc4f8c00398c4080393000de310200dcc00358c408035318213030000fe2467d01001135fe2024005ae5f95ce039220013bf2a00f6b0b17fc0805462ca0c1b1737a50700ab0e9c8553d82c11b93e23520905498521403343031701f1012a13c479e6800faa007caa012a00f29ca76884002a800462d82ad2806105c2a2605543f2a89801484e0080480525033900c8051a46029680739c6e1c1344e80400e1206411062671481785d4260600164620401618005518810054622524600540c010517a006ca0015fc9a486043200201b813a12254b2c306e7e6c51807cdd20a90705553a9981c14e1a80ca044082660f22a048100380c0b1a60e1e44b23f424e620c48c80c4951814d8a348a0be665e2821c5f3fa8a05d12a201560c24cfce002c210df2598802ca2a20154f1b092ec3d40d36c0bae3818907d5fa18e0b5693686380ee788684c0eb2b6201a1c4090204b10d121fcca3260494c00248c408024311a220592e29008caa8e4051e0870c86a89c9009290ef0ea7002bb5e7180f0c2681c206a8294c5881046a3033b4549014a1032188120408e6608c2212028c091180041188100406000fc620400f98003b1881003a6000dc620400d98002b1881002a60130347db201e21c8809137a3b201e314880904d1590d84025620607630f42cb840a80620422c1024a232926ca07f22642827030edc1d91409020561c80d154e422066911430004e3102004cc00118c40801130fbcc304626a10108f523040e0d03040765c641f7807a4c098f22c203cf0407638ca5582829d0549c2cb02867c26f02bb41728c6064710240808821080cc07cd41464440c1684100a4268608b36a181e114c60c8f518294070919101aa83c88038161828d04d0505b91810a98814fb80a90e1302c4047a09181d1ea4604982024080143f200022043d238cfa10930002231020020c00068c40800630000231020000c003a934080432e04802e0c08828020ab872a0e86668522081bc8086d60c0e868ca2825b0800a18bac81c10f884e206e42048100302a3a8e8169fb027e5c01dc9a0401f174178181e5050440c01029c0c10712d543191b8806d4c2162ac8065acc0455a2c0c0628c167027140240803c161e0fa199c4d8b812020830620b7ca3f54605804829e502b01211b230108452354a08c7718224d43057008180d00a4a52820238408076fbc08c09aca0626c69580028a00400e5bf9412d21041a081002896321a4559381e983226a5c00949a040199725530203bf050440c0100dc09d0712a334de283c218790c08a293c42822d0560d40650277e2ab6c38013ad90a06714024080141611c532589081322e00124d0200c4b80e0078102a020082b40071e50219b4804830250cda520c0765dcf3a4281ffb0608dff330c8d84823d8d4920e074dfc32cccd84823d498d20e0770cef1805d24202418122e92190603ab1812038ac0b0f62a15058961225c5d1d018420110601c0d3040940430219024019046a4339073bfc317077c4271092150240801c560fc031705b00644acb82600b830220600809e06e83890261448544046e8e14c180e7d60403a88e0418129df049404b06302b8a012040e40b0c40c88c3ec09517024017060441401055c3950743334291040de40436b060743280a6a6ca05190918275704087c42710372102408018d31d4740b502422449cba85881086a30399a106f8820078704b6a10a058096088481b2aa761019982033860ea84a99a0c784aa6199814388120400e2b164258b4328b1224a5c00ac9a0401217002d2681003e5c1309a10a182a686860878c1450460243650ea01b9815b28756e603482d139400ca072200060d860728104c286065240430398c135436524043398c13036820208ea9124027188126ca04810038481919a3d986631eb42385c09005c14110432c01d06610541b3019c90448c07320f43cf0c6aa64281d94a036ca09423d2281d0a016ca0888b2201c8c409018721d4741cc25711b2e005e4d020068b8160078202a0600800a02984b28560b2048302f60e5884100600d82bc618c1ec814b08120400e2b00c01a12008b522265c4b4f90a01119e8281c110300404f0374144a09346024e0dd1cc05301b5d073e152019447020c0a2f025831819450090207205846250e071122e00da4d02003cb80289340800d2e1480fe00d104004f3e0408000136818260851b06cc0bd06470f41b10f4c29c6d040411af0dcf81828d94090200709032334551ecc33fa8410b8039934080002e009e09020114b05209e842ba0b981480e0e28234a04a0982d200408095a4102021698100b1940b05014cf8100ccfd0c8506b4c0c122e6048100281e018e8400004348a196)
    bad (stage15 bad) (Or.inl rfl) (by decide +kernel)

def mask17 : ℕ := mask16 ||| (0x23715a0f727640025067001200d <<< 1862)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage17 {n : ℕ} (bad : Failure n) : Valid n mask17 :=
  batch_sound (book := book) (q := 144) (k := 38)
    (data := 0x2600b830220600817609184108560508503a804db61c140ea0016487042b9260488418a09b84092012040ac030e4069a638c08b9b01c00f050541001008c01f0721508718103075042310761ac069073240df07123024080187509cd4095c44cdd4898101488282a07ad0dd0500ce30bd64200b1d0036e1401d0036a140bdf0ebc504c209a10c84300f8dce301c548008df9814638409624f831b281e33c6031dca1b2833709451024080141611ca44048428a4448dcb030894042809aa601016195e0da0127d465a60420b602581a1202eaa8e0404626568180af562c0504420a34fe160d00806abb28c01c0b32742ed87009ac7e4181086c12044108409103c6493b02206d0b08040b90750540c01001405308640ac02701e424803006c102f02bc2618409020070185d34d092041b910f3604802e0a088099600e81b7e11383a107a086854a0e69f8546047f873e06e8c048ac3902c068f60c38871b01c00f070541001013c0dd0612a1538f2828480664c08a1d1462822d06511c08302974111a0c805613024080582833046098b6810a3685840205c82902a0200800a029824bada07e831ea13983cafe0f870304cee06ec204321812120ac390442a8f63101722106ce0d8609589d428182aa24800fe00ff0a0130600c3c8381a123a0c0ca099da09c05401b9fe9418ce043da82130214c24e060a0237534c8481a82043ce0e0a02d63383805df683195ce063885a1d3806665010b790017410ca300e14809020160c8a8404a733e0418d813a994b2005363b9a44040d9ef5a1c10ae82e605205838a0ed281316d51100793c44049e4279017a5532501b0da08082c59874c181563504048c20120400c028ba01a388480322066cdc1ba8a072207c630089ac40a32aabc301602b06c76d026e402665096c4c0650672005d3ed23024c082b8c0f302334d5141d500f6d0d201972aa9080cb1a898301014baadb0e023a9fc8301604c0903c160dc0a250431f0ec9145342d801e040a80d1f06909815ca01d46e80234fc1a1f9c127d09c467021bcb42692180dc2d18503f4c7e34a22008dfb4d86039d00208f6d82408082f720703d5c44900d462042328100299a108042997208c0a21a0241d1023418dc3017c1790e4c15188130214213b068c15cf904e414f707f4151840901c560fc7b00c011ba050cd01208996440426080ecc2e644060aba100e3881b60842549192503290ac79806ca40f5660666d0559802455108e502090cc39805ecacb732700cb5f994106ea04810078f2168fa700a302846813052400263a24281eb075301c01d03c2402a9c0808120a400d01a14236dc30a08441419705712a920146c4087360240801c560c8553acea81403404802e0c088280201b813a10861581661f26203906a0328190209983c208120400c698ea3a0264ec09f9a000b77422280014c6f4046301c0164754281a4bf31b8c012e1a06280b26878a03846c1b302f408506679e8b4e0fa2f0767394820e109882701d97dd5821c57a3a7a717140c4406406e84822861f14a07ca2a200859409020050c45e29c2e22604f8d05209e81a202149294a410067bc5040aa578b319c1c968bdc6041b37a6e94a00d898b846041281202a828a20308864e1dd83a1b0100300a400040006c3fc09d9a3a42774052a2830d9c000193f0e0cc2007d01a4c095356c1c4902a409f0271a3432b00d9aa02820688e424a0ee646200ef2162ed11000052bb05e606ea050e8c048101110a320a65521860489c1a01c00f0205405f441c80459b0646381636cc8848e0afae93c3021d84d0c940b868cfcc065948489281d04bc808d869180501bc80847302407158060fc7b1e81b8137357610403a8c0e54ea2a5051e0ed0a6830611f34140c3881b608428e40686606460226d90c127000b649079c0a96b0c6c5a70011cda59811060c8650370f11008ae604810078f20f8f03b8ed026c68090c15c1800de060930bd6641084035d94f606e1205e2c8500ea6006a0012d5b01bd50243725504e100874ac85e410840253d77606e120565c4500ea6035007ac85e9c13250da82708043d2a839c144022c0d98f921c88038b568d9417462032908120400e2b1861595e6316922686809005c1811040041f40086400ae0fc881a907a05ef8c402df20c10f5e47386c706ee9921410928348404a620480c390ea018e8398cf0266681305240004a8d8280068e06082101c01d023074791aa885018d7bd760e09479b20056c380b80590a089b0c196c380b31990a0810cee1b0bd400dd5a1df8e07a0b90928116586059360240809072088190b47114644c0d42db0c088bd4403222a7900150c4006582039a802139ae6e6c70408248c0c4620049410c42b7830e12288142219387760ea680481002806400381b14a3f48919a0243e1706001b344900dca1e304c3bc207880c8204ee0292141a084c317ee00c80d120b3940003858cc0c010a4918254cad044406ae224806a31025a1009020240142208402330c991203404822659101098203b30b9910182ae84038e206d8210952464940ca42b1e601b2903d598199b41566009154423940824330e6017b2b2dcc9c032d7e65041ba812040e43c85a3e9c028c08f1a2c79182726a8807a184a0007538180a88119683207a0c2a2040f346100cc8202b187a02481b20312d85820ac683da032c404810390440f88a8188633488c1a04c1490b1414a08219449025c0570531c0dd02900340d4b08f4209b90c1423a7077421944090200520002358361fe045cd4381e0c122015430001b60654140a698a2043544071240a9027c0a068d0cac0366a80a091a7cda0a364026e498803bc858bb44400014aec17981ba814c230120400a4299a661085521922286809005c0c110232c01d066fc22705710f410d0a941593f0a8c04ff0e7c195d00901c560187b204017113347481ca50504d08c0c134a301089c85c861c003218628702a5aae48d0da001150da50440a03ca9806c0a0e5022ba84c09941bf825500be90350242fbd9c002a6f44a4803c4607b4009c10433002603700c00d29c0bb7a7dc603c29812040463c83e4a8ee7740891a01534810001667ed94070320e8806ad84092054813e030590aaea6070487ab50180cf43bc0501ac7160180f0368202057c2b18505cf40c0e82a04810390f20f8f07d087020c680b003c181505004023007c20841302141e0b0506cc092cc112302106b01a420c9037c2048c09020061c8751d019096040cd00329140804132004e45020100cd4898101488302a09794da05064a35ea81c0dad8203d49221402ea2686baa0407ac6e2c07f0c47df88041a7c18d940f19e30243b028d9812a82912603ab101203864521503d1f47cc09f19)
    bad (stage16 bad) (Or.inl rfl) (by decide +kernel)

def mask18 : ℕ := mask17 ||| (0x40de019ec20cc88261030dd4f260309 <<< 1968)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage18 {n : ℕ} (bad : Failure n) : Valid n mask18 :=
  batch_sound (book := book) (q := 144) (k := 46)
    (data := 0x358d4080023a05801e060a813b41211413f0488502af44490174a203b228e0d6833561018325a50509403456303773c128980bf1364032b88100281e0b0064f838e286708ccf90a02179e8281c31030e403d0c341abf0521141a64afc400511130c61007b00b64a6c40201d585e0e071b0494d82d402b2b5b12ce058130c953008a6738a0783402408158471545832c828142381483e91f21400df91800d21b01404f54dc3000f012097302c32f03a041f1c8605460f40070a9065180e1944028a131009f08b1919b281fb24606541024080140f0b4d63a46621e4500e0260e8811a0cae180be12986b8560c108c66685ce1e883e8560c108db983a7bc1008e482220f042048102b164069a63f823027e711d07d427b084044197107812181f3b086640928210ccd05c4246081ecf0c04210df30f0c0e4f0e8c15c48070c8a816cb12c0af2ba04f8e00e0078102a0200804600f823aa8602e807e04483ab07604a830de07d82ba18100281e4013e55814e27a7009034c41eb204020440b680e079963c448300de206084dae26a836050289d2180c071502420c4ac804a03c9b28217083a320db28226c408d116ab630224586071260240801472334e4270841aa44d0e42988129e18304d60ea0a808020c9cff5a8880337588146c2410c968c2f12605581310114a42f36607720291410747bacdca889057a0534e6c241043eb24e8880448546ec1c108c4048ac030f6140a888159026670a7040cf41cb09f41885aa2043d4a0c0fb25040156f5d5990201161cd2c0704c387a02481b20b1434201c4d0c0f4280093b609524158080d92cc071c0ab0eca03df02438a059843024080905608821154ba20a44c0e6a0e0c0c894d050402a0600800a029832a05601380f20e40180360817815e0eca2048100380c699020d985025e702901fc02a188048084721412422d804205c68716108c14801a052284860e75b81ee748559c0d2787460f08a04810028e43205a5c9703348971c01c060686076d48d22822061e4407e6840c13080380960a8481b01200c82ee928d94113b83040cd31046c187a8035336ae60463c18c0dc4202499012040ac5901a2595a3f9f1225a700b003c1015039a420344078cc26094607650ac1150b84a2049621040980aa0828817d20b0e83029b08120400a3902c018e800123225671521a4808b0cf202431020179bf10083e807f18c0640356a282107d8cfcc0d2b8ea282107257fb8a0d3c068704e4cda281e742c402835181f4e2a480a5081d48c0915847154cc0ac4426490912a3803801e040a80802011803e08eaa180ba01f81120eac1d812a0c3781f60ae860400a391007b1560538929c024017040440c0100dc09d0812b4ec6093023351814c07dd7541b302be0c60760d4065022041330781502408014720587407096811f38de10928600c9b55e41c09ed9504062eb2d41806b40a642502b1f9b7180d8cd2a40073c47140c6e5562a405b10d19404de946426059358c0ec1f68a3e70fca02aea43951c0ec683da04a82048102b0bc2c19641388f1c01c00f050540feb06601832821eca2306ce085050928219348954b0c08b1b7e2c3810286e3174e056e1f2009bd51a7024e0ba98320212c66824c07a4318211c409020560180d1507f326046ce05203f80344103770b0c2a10d1b06cc0bd06570f41b10f4c25c6d040415af0dcf8182458809020070c85d4248d2c4462be8468e15ae0c1506cd050482a0c00800a029841099a0008401f56c8014c2087e8a3738c0aab7a20055ee60057f788004072de850261dd5e4180f0a6048100302c698ea7902668488b9c02c00f040540e69080d101e3309825181d942b001c151092c4208130154105102fa4161d06053610240801472058031d00042e444ce00e0078102a0200804600f823aa8602e807e04483ab07604a830de07d82ba1810028e4401ec55814e21a700902c57a50090381ee057c4044938b4140e8bfc34158c8037a35eb71c1120b44e500372e940003a8900901a09da30195cc1300640d40796c0c0c24b020208eee5582f58796094a6fa2821dde2ad8c0a9a1021d0409020051c8642e4b81820428e0160078202a037a2504040c310003213004980ed3a837366066918c104a8351201a7020a412920a0048c44b54606709d10131f5409c0600b43602450008025909301d57983be1ce0fe17e202098c09020560347b44cad1fcf891093804844a08eb80b4c0c06256081010c90b12302c1da78806482086db89b201b0b4b4a095304c019031f418107283c2a7074642970864102408014723342d0c0e43ba4410e003c9b4080453600a66d020110d80129b40803f3682f0303ca0e08820020538182102544aa9850289a854180f4482925041253100c65173447e703448a8aa1c0c5182ce0502a048102b01e0b0aa3c0cd027c6cb88401dc04182cd065bac2170a8ad1e4201010490b100e1c18606803718194df69069c1e2b0f841ef0a06704091a882c331058308182a2e50b33100dd080902007090320c4801e83007284f0d800e9b40803b36a7a60401c2f805f5e9c13227814140e60a822482401980c9902404a729ea05ea00e4808a07e804b0d020cc198102242404b21119012322048c60500005eafa901a50005ebf9c03a0f2f76604c00b76d59c04253372602c310100b08e140a6230885721122746c287c462b01c1b42c26095064051b11011c15028e8303282676827015007556a83206348178a2c808635ac3c219bd2ce07645724e1b40118c8c8085fdcc8a9063482951c2ca0855658a9129480bf1c84a083610200505832290a828c84813636001a6d0200ccd851389c56032372052300d947900ac54204e0fa10064008686082879a00d388a0a2702bb07a15062018e0423ccc588a279d1cd0795e893cf20111de2e12604d8e1900ce68048103c886551949224702626c20c44a120181b06852b87e05a6c954c080efc14110300403702741c4a880924a0e392320229a2a480885318218350194088104cc19c500902005058470709633e04a8d82604b83054a8c0eeb82309204b80ae0c6381ca81200c83b860ea84919a0c784aa619982c20812040ac39164068321681522526c1224be038109b42c20102e41481501004005014c125d6d03f418f509cc1e57f07c381826770376102190c09090561c8221547b1880b91203608025b01c06cd9710803b8083059a0cb75842e1515a3c84020209216201c3830c0d006e30329bed20d383c561f083de140ce08123510586620b061030545ca1666201ba10120400e12064189003d0600e508c1b)
    bad (stage17 bad) (Or.inl rfl) (by decide +kernel)

def mask19 : ℕ := mask18 ||| (0x1a20c09861af0b0348fa86be159f686868358385be8b419057 <<< 2091)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage19 {n : ℕ} (bad : Failure n) : Valid n mask19 :=
  batch_sound (book := book) (q := 144) (k := 87)
    (data := 0xba2d0200dcf80338b4080363e10b2830900d0f80098b4080303e009e2d0200a8f82611eb8304a6320485013de0147830219449025c0570531c0dd17f20608c9928280a1e863b914414004efd6e360482183d03641f26ec880edc1890409020070fc041e4f349204a4f80078b4080223e005a2d02007cf801b8b40801e3e00d22d020064f8736824220183e002a2d02004cf800f8b4080123e0983a60d4480a138c06950a18214c0700740c12c8a2b610074c1c8733c30808c16142806a900da5401106c20010465220225f3e9c080004251d404ca01d00217030edc1c59009020051c822200302502f91103eb580009ed6ec302d1f8a02d180ec0a8280214181f248c102765cbc500129052c510029c11f5cea0c6707643410980c4d4fe599820902aeed290820054884bc500a4d0c070280382c191505815c841f3021c7c2901fc1d10bd41c845b008409850ee421182b02842750865a411f01bcc3210857302408014721902d02870810d3e00b62d020030f821896c0700b3e000e2d020018f84148ec240043e03801e0a0a8100e09a054403432a4901ae94c40421e1a92301fa00d8ec545044a5e404981a30c30438780363a469c070034303417bf1008d43fe9060460a4c140f062048ac031640695a6c15902067c2a2c462b0221e001b0c81008678005c32040209e00590c81007c780144320401d1e047d3b80e0727807076c1e610f54215d90f040dfa88320c09442ab08546024019074842290824bc1cd082593086c38250c890a0865102408090561c8220647181383c0006190200dcf02409d4070363c008a190200d0f0020864080323c00fe190200b4f001a8640802c3d0e283044431003320814a1881872100126300086f8dce30201b108003b3c82140f443e0fd368a706e144ad39a012044cb62140096774200e90ea56bcd00940d2b484e014825a2fc56ad5d409172af203474401a560240801c051744733901358a2a12a3dafcc304626a10113182852023093008d36402d1812ecec878202ff205906034668032559c03544122025d4a3e2d60a0aa619d03021e70a242530f0bb6e1299382458866ca09a8833f3025d8c0902024088210801f350c991283d8c8268860c001fcdb450c0980440c0100dc09d07210ac35d751920e0bec050036602cc083c807650d406501966858280e2de08067240240801c0634c7a06d0633e449cf44c880ad8095ae0c0f0a5c85033a05bbf31810164c45032b0d4efec6240476ed8504126e20b9fac201810e46132d70b0439faf214044c584032a848d41c9c05c93b6072802d2022c05ea00433e7e5024118102b0462a8328d8b00bc0931e006f0c81004a78009432040121e00630c81003e78017c320400e9e04c1d10234195c3017c2d4164604856204a3185600582a210588392351b2b980b621b7460108c86df980886ea4024b08120400e1f80801802000812236780044320400d1e310620004f1d080803c181103004272bc8cd8e0337764282485988c24a082e490a30228320054498140ea3a0048704c0a9a6140eb181f500a52903e2a2bd63200f403a48ea7008ec939403248048102b00c390e805a4e33c88b9e00090c81002c7bc508d45181f4205b4a0b1aca4b301d3947ec8004aa8d2d381f1d0f7c1a160b0fd6cc0b2e645e9c748071982b18c02321fc6300e487041a9181c908562024050583f2ac3d0f09133e4454f0b60078202a048680540604fd80da01c0a86819186039e0b44180a2e1e85970814004800aad840100901564180e31363218d87016c992140f465a10d870276912140ea6c048102b0e466832388b3022878012c32040099e0240170504404cb00740c7576f3ea2120bf7d31b8d8481d083d01cefee4c904815ae96c0c073a46cf9443bd50027cfa884fd202b732802938204ba40a4e03746024561c8160347b451c444f0046864080103c011219020038f001b864080093c00fa19020020f2d60c404b8c40c0a8802d78628200700a8362e42e289c13f80436604bff000aae301802cb2402bfe050d98128eb583d5f00067d790081948e4f5381b937411884d2034b4220b14025c7d4626dab120a106203c1ac748097323103531c60283101c0508c5d190a42a10135a4418f0013864080013c00da19020000f00198d4080463a00de35020100e80308d40803f3a008a350200f4eeeec8f141543ec64602cdb0f259803e8168fa701c002093a7918d880275f1a4180e84b39c304bad08d823240ab946305e308c06d2e88c363429018a336459c04398c4581e80074542940ce820480c0280600138931130276742901fc01a2080902e1820214c0b0cbc0e7f8d290c09fe1c8c301d181300640d2108a41c542bc6db0e0a07cda4301c9f3a04b61009e684c8301d9080902007158322341831204e8e823e9c4070343a0092350200ccebb522614019568404e7ac0c17b809491b0c94036b6c15f48023150813074300b9ee71f2140fdf8304ec1040048bfcb091c00fd8409d27a180cdbaa0fcc0d895520209580902005200a333084244b391323a010a350200b4e80348d40802b3bc872303d1d0c0f34f0a7e601d20b1940ed5a8e1250798880eba51240079e3900e682681c206a8295fc848d9817b49e403a6ca1e0d9c03d86303a188120408e3108c3b9c0e2547413074408d06370c05f00e14046606006605408072612f2a6203d907cb88e7282c82b4807500b181998d85014e81d520e070287222d84029844f20c072640240801c56088543a9c4a0e80188d4080273a004635020098e8612a1c4b0253a03801e0a0a81a6a014d980f02430312a064d98070a43031241028dac1c0987d1b0602407e8d9410543da503b730cd40d9c112b044030ccf0d9406c4203210810120e40b032351fee2487401ec6a040111d98588203acfa940c056647248300acf7940c0671242140d060c23039a0a0531c0a051887f00c0ecc1cbe6c9b33d009736564538211b9cc604ba518143982461ce0e8c8ed282058c0902072188783e8c719a0478e80138d40801c3a00323502006ce80468d4080193a08325b01c04ce8260a480e28060c0c984980c1021d66a88024c0ade8052817ed026a8072814d04d03840d5062784318310494805278a09280e1846054310240811c62064461f4ae31e4448e80008d40800f3a007a35020024e80108d4080073a0480820a188202501f9f9c01263f2a6047e3f0c01261500fcc01402ba8ba6041b905202c8175e1d352303aa6043901ba30e40397e0f0d9805e63c12604320812258c8691564e1f82bc0829d01c00f03054040102942fc803c8280e80e06082760005baa59038158540024181208838e607284288a031829560c8834120120400e2b02c3d8a861a4b22087401e46a040019d)
    bad (stage18 bad) (Or.inl rfl) (by decide +kernel)

def mask20 : ℕ := mask19 ||| (0x204704508a841024057804c4f01bc6180bd3e4d48da6765d29fe16103524a16c024a02e61 <<< 2293)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage20 {n : ℕ} (bad : Failure n) : Valid n mask20 :=
  batch_sound (book := book) (q := 144) (k := 112)
    (data := 0x2f0e81007c8c00543a0401ba308870780c0668c954c080efc141103004005014c18494472c6cc0838e9201e3141372f500818a9201d403006c08594f3db0e0ac1dfc8301d8500902005058471fca171324600a21d0200c5182109ec0702b4600aa1d02009d182149dc070254600761d020081180018740801c4600ee1d0200691891f8bc880184600ba1d02004d180048740800d4682f0303ca0a088180205381820e25aa863237100da9842c55900cb59808ab458180c5182ce04e28048103902c3c1f433388323000d0e8100068c219cd603021a2002f3481008289ed440c20792011f0e818a0cc9a142819c4908291033e840561b461789303d85bc808a52179b30174816b4c0835b42ec634801aa60d3f30038d5480345202056018d302d163dcf0813f4400e2690200f910343a0cf603d44007a690200f110443a0c0603344004a690200c1104179040602f44100e470180ad101009e431028459ea204360a8e7418500addb1814200ece180be12986b8560c128a66685ce1e883e8560c128bb983a7bc1008e4822211242048102b164699ee1b0fe64c893a200413481004c88009cd204012a200773481003a880a04ca1880e220029348100348807003c081501954b702837f08df41b931080857e391521604005b70016280bc024199cce064eb095088382846fc220e078ad42319710a08dec1b2bb0808753020051c816200623d914811944010a6902006110c648c007838220600806e04e84108561aeba8c90705f602801b30166041e4043286a03280cb342c140716f04034120120400e031a63d04e0dc08ba2cf51021b0146323200286d28a052b99bea280b550718c072d56303300ae846025604c055031440611009dcf513008bf6c806524020051c803200f6071c44d12a4349011619e404862061c807a1868457e0a4392bfdc5069e0343827266d140f3a1620141a8c0fa71524052840ec68048102b08e2a998220b0484889220647219ec01a8801b4d2040062202611e862008880224d20400122006f3481000288a7040cf41cb09f41885aa20542b08c164720a50416840ab42014b87a02481b20b5181230c941087040546c2024e860842d08155d88802973024080905608821154cc2a8baa1004400b25502011d08ea60c078ee50503bc60a28230ae60c0db81b8040c12a6f030399e8e19f9816a4e6d26029de0b0814aaa02a80036fcc07c0219b9c6031c0b0c104e204810038ba1f8b6559386fc8a2a100732a810084840014aa04020a1dc435b04f60f1825c1106ac436e420b4c08b6c134824808343342b10662010b4a08b6c009a4124041a5f146d8181f56e04025c6080a530302c09012040480b04214040648f92280840124aa0401fa1006b2a81007c840104aa0401da100172a8100708400e4aa0401ba1007d2a81006a841024f603819a100072a81006084281c762b0162100212a81005684407c8e39014a100872a8100508400ecaa040132100112a8100468634440b25c520119551c80a3c10e190d5139201076968ea71001a38181a1c4d03840d505298b10208d4607768a9202942074310240811ccc1183611051812242103e2501807d080159540801e42009a55020075080009540801b420046550200690804495408017420c7a570fc0550802f954080144201025502004d0801a9540801142145e4f158039080279540800c4208825f01c02509c318c01848a40412057900bc441646028a8cb06179c1bfcd1b1d6801e1d09019813bb01b00a8044bada07e83176a91015de944043b37ad1700361006804c390a09edc2077043c118c82415872058221547b0ad2891084200d25502001d08120e0b03000090ec4289c13547816941302eb030002006403846e90296001918876290486029436503d8e8050121c0cf085d60a4014d8c900b223628d87002da92140f004808e11012890374a017c1c32026184605263024070c8e30c4802a07a24644190882797c7200542007e550200110822496c07003420106550200090802d9c40804540010e7102010d023e834dd1c1251854e6c8042c14bc0804d008c2150380dbc8816cc0194700d069ba381ea0012f3181070dc7063938a04a523742e4524147d7db86033a28c30c16a243c5041bc5bc211c10aa42c5043c9d18666aa00a30038e6023f5019009b4024029b10100788e2303e2295c8c9d122848007003c081501004023007c11d4bc35480cb89e32821c4c40b21a520218bf05d4154d0c44151cc0901c560fc7b12c0b2de04f50001e9c408036400480820e18837fa00e846e0ea900850c40b5c24d5029016410ef05840995506542df09b8036101504e20481002896401a45587a1b0ff426a8000dce204019a006290b87e062800174e20401720040d3980e056802901fc01023518280256206072116c021015ed015e244021ee16460e09460a400d01826d41230276d410a083f104649301fe29124c068aac946c29a5024d076250e089450240801c560c855354eb46a44a10003e9c408026400026710200850001f9c40801f405a2604059b61fd01c0ec54205b4a0c0b21e830a88123cd18403320808a41e85418806384c141cf6c8022a1f809c60452436900d50663048c88086a2040e41683e22a043c21021c88f200a407f02a4090234242824845b008407c906e7504282118290034068508db70c281cd05065c19c4aa48051b101e114090200715832154c63d458911c4004802e0a088219600e833082a0d980ce482246039907a1e78635532140eca501b6504a11e9140e8500b65044459100e4620480c390ea3a0e612b88da00085388100248001fce204007a0fa083abf508060269cb900007f1818e6704b7e2abeb42010f0cc8240333229002c0f036504a8530c0ec184076520f43e0260605e0158100d0ca20248f650149805631852604f68b403d9c16ec852504c3981204048668f2169c84a9dd2218800054e2040052000353881000482ae82480398a1823fb0955c3428252b4524803a7a182071036c148410ab9240041cd0c1142421aa6010b0650941383964039d5e1fc80f5208e05472603ca3012040e4110f21683e6a1d322008011c506038239f00571681008c7c01d45a040219f007f168100847c00845a0401e9f)
    bad (stage19 bad) (Or.inl rfl) (by decide +kernel)

def mask21 : ℕ := mark 7 181 0 mask20 0x102040820214c0c29e84a348a49b1b055913022010d081840122246951e54785021010e0414298140d205120849a2e949826a2c2851e2dd8a2a30d88020822e040808340109952c3011716301063c545010c08603041c30f1e9c1060a2470202985a85c305c50218113042c098202c3840c0450f081c502021882c261c7010e1cb24700980502085030e283890c70289122818e0ab848304785010634b0a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage21 {n : ℕ} (bad : Failure n) : Valid n mask21 :=
  batch_sound (book := book) (q := 144) (k := 181)
    (data := 0xa6460c0cd99b4380c8e6d78a0c2dfe201531907d801a7301f294c6060a252005480a646060f84d7301078100f7b49b91805014584cc44820d42443520e0816382012a5f5c24c07a3583281c85809020432a8ed4c5302a606091b0803469e9a3c4023945341eb1d2074fe54f3020fa00fb42ad008b02de363a48120030e5d4e046ccbdc338219426486041468963007205464907120e15b4428214c09cd8c9d520860804a2275500618dd7212d0085352193021cc8094bc43278aa3b4a9492050c40120f1b1406e9a8b4604bc528c0181428d940bc1400c9410aeec87820646000bc1b0700d510488094ea18c0301d1817808f60e0a6802c830241552bf60e0a630cc830248142bf5dd8120a6064f7204024266a6ca0990821d440902024158230892e064ea918994182264106075c1cf808c1760e040169c83025380148f60e0414c2c830255016bf60e0194ccc8302486d8241ca09b30754638238cbec80164019d8a000329999060523641cd291fa010d6ea4018000f0bbee2b0de8180678240d8a0a20a675130251d409020240402303c224b4ea4b2848800041d9544705191031f048e70ca4303f3606087a3326c3b3829d57af449d203f914049fab48003881599c9208951340e103541888706fca4646c401bf2919000d8805240074e504c2988120408e29a562314095105228140000d4c20401f0c006d2c810078080094b20400c020261098620048c100cf21c8051c99c3f04113844fe67144078846a1202041c04192d862011166911c1008d123ea24f40080320a24010667f2f01914c8f3d92439020853f83e03c96790e41ca4c831e94ccc02830044a211840104cbe2a820d180a6d3f8a60083e7715410d8b001284408006283c6a7b33009a2c4e9100f3286ccc061826000a210200688053f9b4320048123862083c3c017452040200e0a850f8a6008fe0117c10d86923e94cf4008030ea2401066132f018b4682318643900a090387e08222820ec3a238013a9cd1b040a14441e4714407884fa1202040a047945862011162111c1008402368cc0e00a073a93e086a1830742294802279e45f043608410a5b07c0792c621c80f3d8043907110208124b01c0ec68e0b8e4d60233a00ce850200f0a800fa14080182a388e093580ec8802b9940801022007e650200108844396c0603318010e3d0200e81803a8f40801f06007e3d020058180438740803a4600ae1d0200891801f8740801646085a6901c061087168f4d300f4200d2710200d1000109c40801040003a2d0200bcf844485c2401c3e110e130180ccf00418d40800e3a109217090090e0d188640501038010a81020018e00389b4080413618aa0d12c0f4d800a9b408037360cae593d80bcd891597ca502e3600526d020074d85278ec5601436109e7901801cd8004a240803a340066890200acd0028a24080163400f68902001cd020e91c070013410ce8f01810cc80269140803532110e170180ccc81409dc3102e32000a45020044c832b904f6007320492550c4010c89058947d0233010c23d090060c0731864d300f3008926701c0f4b8342964cc0262e00724d020004b842c85c240342c00228502011ca843f864060372a0016850200c8a802ca14080232a184a1b12c094a0413a1c0601b28006e5d0201089801297408027260d0e293d807c9803f9740801e2620a66d1c80709804492408032241062010900c0900409240802e242896070f40b49003c9240802a2400724902002890018924080062434623701409888d3087c0500222110e3b0180cc80028884080282004a2050c40708004488408014202d0a271840f878044834080291e103e6d01807c78430864240181e25162f294058780378340800a1e011a0d02001c78020834080051e00d2290201187020e91c070311c004229020088700049d4080431a08024f01c104680289d40801f1a08623701c0746844497c2401c1a24d6851f402c6020c8dc070251600427d02006458342844cc00e160462010c40405062a9544b03d120082250200ec484189b424030120d0e0727c0bc48044894080171200d22502001c4841c95c240441000f6410200f4400219040803910110e7b0180cc4000290408032103002311740a0400199040801910011641020054400269040800e1030c28517401040001904080011010ce4701810c3844397c060330e0d0e713d801c3802a9e40803c0c00e67902009c300149e4080260c103e4901807c300069e4080180c00e2790200083031281c530260a10b25f0900d02041485c24004080c4e1f27c11c189058fca504606143e250401101843f984060370600563d0200c018b4280c61026061022850900401802596408037040102590200b81061298c4b02504104e3f01806c1001c9640800a0418ea1b12c014103138dc9f01f0204428f0c40580841b9dc060130224b6751f40ec00418924240300028f6370f40b4000e0078102a020082b40071e50219b4804830250cda520c0765dcf3a4281ffb0608dff330c8d84823d8d4920e074dfc32cccd84823d498d20e0770cef1805d24202418122e92190603ab1812038ac0b0f62a15058961228c8fccc40fe65181e902a48036065e2818cfa1538a000427dd50232829eb80390a07be831fa440261171d8608d82d4281da90ce414aff0c5c14d8ea60a0b56818118c4090207212c790b43710ce93b2851518041874080444608028b01c10d182600b830220600809e06e83890261448544046e8e14c180e7d60403a88e0418129df049404b06302b8a012040e40b0c40c88c3ec0a123004b0e8100808c21bd1a0301fa3)
    bad (stage20 bad) (Or.inl rfl) (by decide +kernel)

def mask22 : ℕ := mark 6 23 0 mask21 0x1546a3572094168435ed1013d680439d1f2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage22 {n : ℕ} (bad : Failure n) : Valid n mask22 :=
  batch_sound (book := book) (q := 144) (k := 23)
    (data := 0x144a6f0fc3e820567294281731446090fd18a300851724608a355e280a906460ec4124d601c60569a18160dc60321c1d5524801c0404b6c60414102480872160240801c3f4f8ab0f4c510245054303cb40c00b30103000a813a94140e683a2012b6102480007c3b8041c136d1e000a954240f37e2e0504c0d377a1014f05ec4d7d0a03d37904880027b5078a0511b9d428108cda0ee8c0c75a7b743824b239880576a4428256180901c24014322145b36d3b915889183e5030609da02d50a0b96038200854d0c0fd701ec2027680b54282e585b0d0c13d4230609c0b5a50a0b4e08164c2908d4117c230609c025ae0a0b1e08166e5904204e04071fa0a000912a04168016c8302e629420b4c0822800072e8c02003180b57cc0a82d002d90605cc108120400e028642e8c8a61aca5925628001802040a0401b850a1d2387e0e9d60404f5d96a81c0c72b9e5a604d7bcc940ae0580960684812287581013c127ee070325b48c130b546502bc8f58101a1a60403649a48d98162c9e402ba0812038ac259026c294e281a1478047212002a31007928810d1e9ba06028220600814e060848944c9b9561824114625a40703d562af981c1326cc0503b502fa44c9c00051e9006494a404682722024a323d61014520993c092819c500902072058222513a22066914000a03801e040a80802011803e08cb6c860e504c5b009232009b9fa32c601bcf1680421c15658048e0c09872fc1750553431105463020051c8803d80a3588e52644a86ca20401188404751380e052107884221901528a040702a811080e0c401013052400263a24281eb095301c01d0304b228ad8401d307210a400d02f16ea98303c556640c0844141970582e46d8d84027677aa24100893602408014721902d0c02f522442901fc2c7074c20845b00840bc906e750428251c2900340a8395a20c0c0fd1903014d05065c1e2bb9860c08477102816518090200503c221902d0c147912100854fa6501c0a8740a0382161304a832028d8880ce0a8226824901ba21e404a06080a28a015f208366049a979819007e980a5041a960df9352a800f006d09404d002214505402255f46818406740354806dc3818113072480984318209c40902007014160c8a31a546916420654324f01c0a924fe0380120e0b03000090ec4289c135478169410e2eb0300605033e503194003f4d9c10468404c6048214092eca180e06033e501431803f4d9c1106841192048214092e1568a6ea704384133f686405d888048a60400e0287e320041e98aa2c8b1083a81d04900e150a30220ba22d01c0e0a81377040de03240f18c11414803aab5419031a40bc51640329c107e9f3b200322be8bc9c903d7b612701a015b64b0260347ee6454831a414a8e165032ab2c54894a405f8e425031a88100282c191504228834c0821881c31041e061cfa773dc0c41880c0544084663e8281c11050041c104f5590048604c0290c0ec861587ab905289c162588366049489912319c06e5242501cf10088116ca80af07571e6804b208120400c698ea0f88a21a872262620210b00365008801fcb5a1c12e08828020e0861316005006d0063a5c06ca096435b42348c64a0291243263380d93284a03457d2adf34402c6ce63a29a140952224d28118db480286102408018d31d41f10d425064581c181202082062061c81ce006237a99000bd140b434c01c73f2010e421480b203027ab050406a6814109708715cfb14114586c610c6a04810038ac23a5a6aa810254d259020088813fb912140232b70f0704c86e2507e2016343dc150804c052024604805a5038ca0015082c4c90208805c3c4a9c03b8003069174a40725f9be024702397c0618130d56b8cac602684b6561c081ec190da7059b4636980505682220504b924044a18c0cae2048103925c3c85a0f8f09fc8951896408021e040480820e18828720a78102c1016308d003400c8033824c990090a1ce63282750a46072da182a249066c24f46248091c24d84080141612cc84f8ab0f4bc1fe840901041c31060e426839c6015c2108b8d50c04530a4059033bc1610265541950b7c26e00d8404c138812040961f27a641561e8ff2283a0942c4041d101a59e810a0567a14280d6173c6080105a9000f4a00190c0742a41eb4860562b9041b9038075921d80e0850588757383f503e8a0748d4146c03f4837a6b870a900439f642d301f2e5f83ce058610200508c64404cc2253c811e3d089980509e172941838101200b828220800814e060838948a325104201227c94450801ec21af83c0aa4d0ce7a372c1aebd457a7041460b38138b01204048028e40b0cc9bc0801c80c05002c00f040540c0708878004b093825ed09c00f0e097bf23c8280e8e0602650a400a0067e7de68043ac92005a1c12f2def83060256720418050dee402440290671ec8559c105583220a4c2040480281e0b07c6da703348ba0011e812c8481f9643049b62a8a1c038482be50025b0b99b2004b2042e203669003fee3482d52813b026494095aa026d0474818f28128f2780030ea803e8442619c050202706601e1151012e0480017c093780208804d398004cca1c10427ca31c701c094f071c20115af6ee0704d23010038480b0649b0409da749cd0a100102c00f040540e3d0406cc08878004b0938257206800b4e0977821180e094602655b228213024640f5b8e08028033ecf79a0189903015cc09b96c3dae3821df6806144e0b79e9db0e4022222b0802ac101498408090051c816334d64e06691024017050441001029c0c1071291464a20840244f9288a1003d8435f0781549a19cf46e5835d7a8af4e0828c1670271602408090051c816199378100390180a0e3806a44c080a4414150300420580c00288b048228f8540011b8dc1605c3445b281d921e210c80e051b8954038237a8a372c500d18a6e3b381257f06ed31201b935626b7b12049e611f4840205c8070c9362a07a4d5340d412910a071e864081c0429001c2090773c10c5b00840e53b8578c100a3e23903020482900341317296e0c10083513c103820918a7f20c005160f74800806ed0342828201bb742822455a160a0d69818215d809020070143f010024bc3d4ce8429001c2090773c10c5b00840d7b40578910087b8591838284829003412355410a0fed70828289421c60cd58e2016d85a890c099c021b4a00e02c1ba4604d43b0120400e0287e020043d2641dd0a1c8001c1e014605785180c5b01ee8006e6c48107f408c06d001c20120159d43001c29825460608e102011e2646032f5002f1833f302273846ca03e491821c84090201003c0d0652b06204112c822f821900)
    bad (stage21 bad) (Or.inl rfl) (by decide +kernel)

def mask23 : ℕ := mark 10 22 0 mask22 0x80c0640500801044160240607c240140f0940601c180080403a04

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage23 {n : ℕ} (bad : Failure n) : Valid n mask23 :=
  batch_sound (book := book) (q := 144) (k := 22)
    (data := 0x20bc0c0f28282206008397a85289c12ec0836603896aa18c8dc4036a610b1564032e6814518ba0098551ba601566428140be997ac070338a012040e40b0f07d2d2e2103a132b8021f4e65703830b04451080e0082cb20c9e390161199c72004c1d3070062054e086880653124097015c0cc70281af4a74ee640089b66f30e3f1605234532b854022c384d86152087bea56a09383157640cc07b7c0109ca001a7e075860334a28c02b28048100281e110c86b0ccb448b200a1e0f0880c0f6a206103c9008f8740c50664d0a140ce2484148819f4202b085605084ea102dc420446c2101140304006703d1008e99a300a990102b00c0a8164d2ceb340a138a041915862004844a06802bd0140cfda015540703a18174a3f025a408baa630fa803346a53c127a40b80014dd05012800672004148ea40e6b2890018a7041d29612a90168924650482c7fe4b4201b8a9ab64b09052a83c0c08f83a60e490130863049308120400a3205a51aca42122b250a110afcb21824db15450e01c2415f28012d85ccd900243346022ab402a207e4a082da4883f3818d7251a4e01675f806c1d3817c31b244e0244cf4513020603a0289804d4a0196a0704c3cb01291403c0dbc501b38452b61c0f0a830393281003848191482d8400fa75223d0259090108055cf08173184004062328a074044180b034c10ad06ed8c07c0a620214c130064116d646049424b5cdcda70e01f7db4280c5d921144e0a5c61b28261440902006014721d0800716391b9e102e63080080c465140e808830160698215a0ddb180f814c4042982600c826e4bf5c81c14286040496b9b9b4e1c03efb68501b47b36e29442815489e90604c288120400c028e43a1000e2c52203801e060a80e2614a82aefaf049805b863043b33856c1416e03d05012b212a832c3878bf04a01518f86504175a5f8d9c0148f9250433a0100300a079004f838b0c0b0f8a94341827331a0a08fc581809923a0a021d941f90738811824b0185f3327228230254590e0446c3dd0262b41110286f58c2826fa06085730240801d601e45c07cfa8193441827c4ca0a0984b524281160c51e0e0977840f10290400856bcc280c605a400240804bb0a0e03381417229d18080e44c7e00105140216805fc66042a15a08881437ac614137d0304b398120400e1925a3c83eaf9f52241c28009c4a040200928570694a01cfa2f3dc013005c1c11050041c108462c140028a00e4602049410c861587ab905289c162588366041489912319c06e5242501cf10088116ca80af07571e68043208120400c0a8ea0f84ea1c0b1b89299181428c8601c07a178a07d640991b06cc0bd03248c6d982303998eac28e07964aadc3003da7370c0760a010b2906041cb80031af1008d9a8639838241375a1354120a376637038214840907c4510c9e2a8984c53091299181428c8601c07a178a08d6409d1b06cc0bd0425a15087bc104822736195041203964aadc3003da7370c0870f00f8c663380480698e1180c2fb92c42704e89700498117c0c4021908120fa5e228864c9544c24922862242a2d0a1901f5819003d520a501d7654cd63200171f53e948043dd1b0c13f5684018e206d831247814d9404739345a701a981f29411a90e694702111951ba631240390e1ec47044dc94ba6ab240450e0ae47042b88120286440148422bcaec0a09092c2b3b8e4058b68f1c81288f34a07e866941380e4208254c09001c82338268f2319c6ce054be650f382583203db4e0b462ced30085d4a4a9ca0a020dc13025352460e4e592025c09011c22047b8989009614207b204c2a048100785a0f9b43c2b83b8ed42c6c2007003c081501004023007c11966c15b080e0489be8940401e09b50c0c005ba102815a6c65b030e093256c08381cb66430a00e5908281d50c0901c100fc0c02d327104291d81c086220aa2c5e2b005203f805aac8c012ac4092116c02101e3438b08460a400d01914243073adc0f73a42ace0693c3a3078450240801c560c8552c4af56e4429001c2090973c1c45b0084078d0e2c20d42900340645090c18ab703dce90ab38164f0e8c1a0d00901c100c85f2c42b2bd5a9172210100a8912c046646009844f83014310801c04b03424091551c0808c4cad03019eac580a088418e851b0ca0a1c6c728103d024a204900f2c1034108100801a2595aac96e68c0a2287cf51021b040dfa06280de086075138c0c63381320c84a071b8c283f381be2854a0763a340bfa7e6121004a6902018cbe6348022fe4343006658108048e08200d9c809020b234cf756059712a0d46810047e1c79449a12001202082062021c81ce006237a99000bd140b434c01c73f2010c641480b205027ab050406a6814109708715cfb14114586c610e2a0480e190083d040a5aaf028701e0d48880a124d943019c0d60a1ce0412592d3020839039c00c46f5320017a28168698038e7e401d4c409080adfca301e805bb9205008002692b381da8d0c0f7638c381d0467eccc0c2931200609007090321e82052d57146047a049a12021007041f308be004802e0a088230e40aa41c1717341111e0a0391901d218149e416cf08039969901c818197a7088940903e4b2f04648241f675bc0603b30ea6c1f9c02328d82a701e3cd0a088a0054d60b66033908100b0be140a83faace283c1d45fded8c058ad27b4382403732da1180005008e8e01800068500fa41810a8298dd8604980202781ba0c2590ee12547046a0d1e4f86a5061eb05855983082a410e2381060540ee3650289f484980ec28048100382c1908c512aaaa48fd040ace528500c6bda3081c109c4a7d0a0901ae5ee3dc81c00f196fe0701d20c8c1d8843b09a07081aa0c2a601836606cc001c5f4a5009783006ca0941dca1b2833707352020070583211c46288ae54e4627e060e3fa68281140e330a05038c030a0f00f5a54a0751a08704513820fc86ca08c4134c1e345501414b3c45d00843a14549282303e5b83d008650e92024fbd3ca081a0052760382016780a01b001565a0148203b622ace06572020160c847118a22b9528171a0f0338300fe02012476940ca95172c36701f7d504981307486301b5cc4119c104d617118642a00088646040004b1ac03f36004332704c39ae3b0c11b05a8503b5219c820c318810e8a303053491014c4b4786039a90120419a108aa662a2a829f22858041848c1439840a305407f51f90a0a6f3022784026bee3248c0965418149ccd017001f90a0de00811f0604daa07215030293c6560036503e6e00dc8302b41c24808690000a8ce51381f370000dc8302849c0929282349139b0c097640240809056084551eccc3c54ea102c279083d2832023ca1480138036204403710a50411ea3018ffb9cb0062e871563da902bfd422524d0ac052e584aa405a2491940b10441750e801c6813f09c1303682020298392404c218c0a84c04810668422a9981b1e2a6c8b8607)
    bad (stage22 bad) (Or.inl rfl) (by decide +kernel)

def mask24 : ℕ := mask23 ||| (0x3162208000032200000008211c00000001009406000040000801001 <<< 804)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage24 {n : ℕ} (bad : Failure n) : Valid n mask24 :=
  batch_sound (book := book) (q := 144) (k := 28)
    (data := 0x7e2902003477d041d5fa8403c42c8c0be829e2016208150b9e8003407ce09f80307ca086803e174040265698606ef7962809cca0e7b6400515060808ab210d03019669860bdb79628152c3c079c3900d8a01e6964018da2530a0bf89d428260c40803c4a0b42c3698042119912146d49301f043843e5b54037c10e0b6a1f5029801bbebc4940950ad3e62836ca5c6df10031d6507c4c0481a79c17b50120827b6d8761e0402db61d8003c080018a0286030255f11d650301205eda79c1404821cd0e419661115609166195c445501d4000a53ef5a8003b7002ec21c131e76cce600c320e46685a72204bfa108c9d122818381004c2188052004ea3b5140018600cec9f870015cc204a9b7ea28180268d81196298180c875405040bd1a1584201cd40c0421f0ee010700fb36c20082413f8b84c50740602c2500129420000493ba21408430ec048101110a3206266218bf48a040e02432024460c409518040076083dd0e00032c9d65742010f3348e3055212504811940652050faa2704cd2579b1c0e280c80adc2c9403bbdbda267b0a029e79e4d482410b3ec62884700eb1ba6e1c134bb0aa19084cb0197d89d16224130ec040463925a3c83e3e9f4bec895248a40802061c0480820e18830721341ce300ae10845c6a86022985202c819de0b08132aa0ca86fd0dc036301ee04f0404c138812040964027a641561e92d220480820e18828720a78102c1016308d003400c8033824c9932e0354a0b4e13a33026548824a07260f202a02903b009a100cb9c75d2604eb448c021c1e4054188100282c259a49f1561ea244b50a028e04c01702044071940c8086d08a281599c8d064361408bbc49490401d0cb67c88076299d43022a968c0cc0b2a118096350c8d836d20888c9b049400c51d4eab126d40e0d6849894021d180901c100583f031321960428e40e1f82008e04c1324146094c951822eb085c1142b037f670a3019bc1f0601c3f00f8a091c3f3e2821ce8d000427f906063d68db6d434007667817b93d408073a807300b261c801972024082c85a44865160c15f244210c028900109ab54504980262bd01c13f267c40402a0600800a02980bb05601380f204a0180360c17815e042e804810070b4328b22c182bdc8b228d0e1d2c9ee0ae96ac500dae55b71c023496d650480995940919d1ac8504c37c1063c240f83e6579e680416740a28a0102a52bac8505f13c1bc1c0e7315579e6804e998a511c10223aa121e6801a306e992372810c7f8e15097ea0421172661952810c46048ac591a67ba3444a870250ae0d29418fc685203f8202b1008b20810a68d836605e832387a16ac02519402e2470100c0a17123c03025c6d0404123e10acc0e09e48d0282458809020071743f16c8d0dd2f4ce842884fe1f82148d02c00f040540c07053b40f0048382be4001bc60e087bf23c8280e8e060265dfd7b959851503d4edd8a21d208ece156d7fa71580a496d8aded208798c39a62c402e3caa790b1205e243634eac4811c83801c980210c630329488101200a3902c401ac942f52200724b01400024c60283940d060f4293e04a34a9ac7a2b0151d9b4560bc284048a00072fd7b4604e24a8c112552303898808a248475eaa41801c9b0404b905601380f204c0c800cd44a6c241e50e3cc017440243f07f8a080bc0af02173024082c85a2f065160c15e645c84680e0078202a0400804600f8329cdb602901c091a21be80803cdb60c861c126d84a10703b0d60348319206f831a88122b00c0680656af0e2549275020080c683369bc3f045185502610200e90ba1403c9060175ba00de541009356c204902a409f0281a35c3202344407007fa0d0873800366807384e08939f5094380d46d04040785095a6181d09809020220852e14c1f2a97791240185cc23d08c0f06053f81c1003b180c9a3d2b816b041d1021122a480a50820c39029404b0521011db487e6000012dc5c22769043fe2424bba00e713e98ea70313469010d917c7e36706991219410e4c1925052840a2480481029aec230a4ba9c10287430b8649e1180c0c2a1f308101309230112880705220525d00245036062520504b200214ed32051b09001afd3481c14ea1580160a8849621034c851b05529070f436719c036d53242228000d3482d9c0b4e4048100380c0b1a6ba2e6b923f4241e30e90020307301b0c000002f437a3fd1008418a2030ab61224815204f83c9c172ba41810408000d9e18037a3800017afa20113004c17941357e2e44860477c61010e9b380a2c0c00aa000e5af4988a02843c969412eed01b20244017c3001b0e0980009be0282a568207462024070900508c853349c24971a12a6130810041831e08c60b351018b37290a0cbd932783815c39029404b04210f402397b2524120b73bee0301586f5e7e00d002729012806098fa6002f540b66b01530195cc09020471184511170710a4d3a998081431790930a00f4b54281b3c2b0806b334201880b012c1109017e6fea44303f9b4910c0706fce4430279b1910c07687a49c0c2f45009b270c3f1006ab29106c381ba5090a065230201003c194ac71185c40a141e8d82010c44628202c2bc740c0812430b051e4018e0a53c9fe780e70332122411a0021a4a6ff222904e364632da01086a083c999680783b83489c0390093dbd40b52c04006cbd50a010f0903fcc52222b058319b2d9c100d2fd629666a068c64ad981068c048101b86c09a628286a4ec89cc0c072103001195448001205f88a05216cf9162812b3b30371001280e7ade50cc0600048438d1101408675c76182360b50a01aca87c2d47fa8807003d018f7df601608486b55037334058049dc021d012086aec8dcf00480070805c01008763024084895104d054796f81401180cda3f2b8007003c18150301c1340a8807fae6a4e90402d7c61498100a5404c0e306d9c0a40e8240e0a36409bc6ca0ed91001b067a0127f0784053ed791007c383054108120401e0b0c40c8fa30a10b750a1b0bc56ec2008bd9a0a0940179ec3008bc0a19280095e204034a00202781ba104215800e0a88396208a238106027b9006502cc10c0b046048100300a018c8012b0b6c8950e9f40802231656b830541b3414020a8280200280a6070f044c92430804b156132820086482db52080471561330200840180360e17815e0470c04048110c49d2d88c0a3023cc20909010605aec40bb61c13b12a85053a61a1f58300063acc850409026120502c4007d402a40a0589f50099cb9503b380b63e11d8e047364c815282c70b6811900894702f2307ce5800b1a128c0a66e531e0300fd1b80a069dc0dd840182502408090cd188e431c670d56ba1021356a8a093004c57a03827e4cf880805413191a0805453cea2840161370a60c093da820145c42d0802801b9df4c0450546f91381e4c609c921d20845e174b382440082f472f8a8005a8a4f24001d550241ae71957552079cb751280b5d27e20e03826020243346239067220355aa442a04aa4e83860b)
    bad (stage23 bad) (Or.inl rfl) (by decide +kernel)

def mask25 : ℕ := mark 10 37 0 mask24 0xe04c2a0240a0280901819008120781701c06018050300e0102000802018090440201004054270380501c08063fe

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage25 {n : ℕ} (bad : Failure n) : Valid n mask25 :=
  batch_sound (book := book) (q := 144) (k := 37)
    (data := 0xd844080312803801e0a0a81534245940c20091660230802c49809ec2f3c603b181202a840a2090884e978f361c06def48501bb08100282c018040032043408f2398c0604232800d211020040a0160078202a0707c09486053412a140f10f096127061c09c31812ca1e800e1520ca301c3288053e7d864063b90c10281424d940cd8481214133cf83043208120400a3902c6b1289c0cd2204802e08088180205381820e25e341b126064c46c2980db086be0f02a934339e8dcb06baf515e9c105182ce04e2a04810028e40b1283326f020102030141cb89800aa0405000750480a010d6330f41c9499525944560107d3095a054f6211581c6c995049bc0702a390780e03cd27f0fc184498f108d4240024041040c40439039c00c46f5320017a28168698038e7e40218c82901640a04f560a080d4d028212e10e2b9f628228b0d8c21c540901c3238c7a0814b63e050209aaaa49016d1e30444da849412e6ca09670410a34cc519c15fb0c6065e9042dae0794035b79832701ba28005ec8db702c14000a27cedc0b00b07223a762419b0162abd1e979066c0432089d8a2df8a815810e1177e2a00d60438fc48ba80d3635ba6021ba8120400e1908c612aaaa40a261610043f4d0503862061c814a0258310a80f16a180288fa6630803c00ae6141014b3506038b42f2a216a001c80a88968024c36849b1c13438eb8968903c1a8120400e1908e23184a9c0a261610043f4d0503862061c814a0258310a80f16a180288fa6630803c00ae6141014b3506038df8450828a522c0da11ab9f3ef0b03f63e43849c1428d8650241a8120400e1908e23184a940b8113c5424079640c0a8636720380d476a8e4093d20ae0730c53814616874a093c9d2004de81881e94e00540e830584a0086cb13738106c440004fed68045042042504450430940e11506ec6701126f0940284c0402c14072652629824703194201128806b0949cce080241e70138200a38b283003a068b363909828a0645acfa1810ec0f13e8f1e73eb005a30a4c3b04ac0c41e0cf9e70440b12e6aca4130e60dd90896046c040512d9415604215a60441a8c028a40482c14072979325519492247428624800ec920401792d34017060540dfa0318a078321815934066a41005b00090301c92306d7c20e08c1b3f28381d451be60c0e1b568281d626cd4e24100f8590201d0f34d240e078490201d084080400f0589f24d8e71040d46964083a4ba58460acfd2053013ce38cf0c070b26ceb0c850197c2de034c0b08700d3015fa3cdc6ad000cfb181ab400d9d07019c11126804e94c96980beda8c535c3c58204cbc90acc075cc90e56400771159498100b819bd403819d4809020051902e1f88950e04a09cda5286832be9405c840266280291f9310084a6e0428803b4329202c1810f26500507e1333009d05a2130a0ce2b420187abdd98c09c33a22818c5f3044a0b38c922300d448226cc0d2d5d228109440601415190a562889716472210628d0900c088120e182be1025e00fd216e70404510216ca50240e07905a09281258188065404c01901a3c60d74a88501aa648e40e092a3cba4c1a88501a88e6640e097c4271056430200519002634d64c18c30644a814ca040114910af28e83023d37129821205cf8b5c2813b8b48cc018394861283e2a1dca0669404c33986e4a500f2ce269ef40205103be4294a361a4b6540779adef3381d1480801403190001f98b50a074195f4a02e420133140148fc98804253702144021e194900aa0029202b00f04e5980ca0fc266600c2290c2714064a6b3d18802400b4901cddfc4020f3a9f6165d42805f462e1ce090439b06615120024ce4403931810030063214a2031444c0df04125ad44028cb6ed940c7b45a50409ca430941f150ee50334a048a92d6400500397aa89c02004bb06cc0811441078369ca06f883641380612d1519504a5609f8ca88634019d4c090200500c001f88950e0588c88120208286209fe803a0e36832366002014fab0303bd4803f364e0783213426e0519f8e00b6001f24701e6a00147833a0046e9041190e06ca524502d040cae204096321a4559381eb13024b83f4850c0afd34301862021c8032da8279a0138ca8d7a704a1154a4f9408c4efd36704502b18498101c02400bd08c544981080c24008e1756979a01a39073660492301002896321a4559381eb11220480820e18831f41ca941f9ce304c0a01d18000036c67014800000462bf15a4123403e0b20c0a3540a405904ebc3a6a460975541df0a8326d1012702c3041308120400a258c8691564e20cc3d0b0e9102c79181a3d360281810d1e9ba06028220600814e060848944c9b9561824114625a40703d562af981c1326cc0503b502fa44c9c00051e9006494a404682722024a323d61014520993c092819c50090200f058222513a37466911e6110848083044c0fc0a0b00611008d1081008c400094420402110004510810044402204e21201010006d1081003c4018f5066600c10083f1480c01e40015c1a040230f84c1003d027f2007880a4916080a060490220200806e04e83a9ee826c4181b909b506046579e4141f284206a03281902099823ab01212020078be060c44db003b508f1ca2c2404441e10826d090100780458340803c1e007a0d02009c78f0098424007968180360410010e4101cd07440256c2049027c032cca06a774090a0a9bf170282607ccc9c8a08c095164381e9bc82440013da83c50288dcea1408466d07746063ad3dba1c12591cc402bb5221412b0c0480e1200a1910a401acc3125428003ca8245204001202082062061c81ce006237a99000bd140b434c01c73f2010e421480b203027ab050406a6814109708715cfb14114586c610c6a048100382023a5a6ab0b024743819ec9e1e8012020838620a1c829e040b04058c23400d003200ce093264024287398ca09d429181cb6860a892419b093d1892024709361020050584b3493e2ac3d2f07fa14351c0072290200b8778a0ad834f2d021413ab4285022bc20788087f1a828d824000e7d90b4c0007cb97e0f381698a08f764a8900823dd9200512001c003ceb6664025d270b2c0637376c54c0a435b073004e7d90b4c07cb97e0f381698c090200508d01330b82d8fb4f28478f4b2660143f91ca506261c748023ba688000002184b3eba100280047c08062156c1c4901a0323f6c6043736000f5f089044528f0140ae87dcb14401844020806c2f2180e191098d4b2f2b02bd6831b0592ca300eca70e88704c7293ff91b24b3bb4114431a708efab042b541024ca01cf41e66600cb18120400a11a025385cc1b0923ff448350700358cb38c2011ebadf20603aeb7e81808b090a2a7f480a0459bff1be02411a79ba55c70460086c8002c71e00082a01472ecb3c58507beb16140c1b47f144705be62361813105e170080c030382026e1c0c07c284ad30c0c4a204810028468094e2205cc1b0542a162020e880f2cf408502b3d0a1408d0b9e3002144680439c07eee00152070529520f5a430339a0e03380b760cc852c4dc3b4b62014fc4a422d8904d5598994191f226500c390120400a118c8809985385cc0d0b870e)
    bad (stage24 bad) (Or.inl rfl) (by decide +kernel)

def mask26 : ℕ := mark 11 44 0 mask25 0x40100f80e00801006008010014030050020200381c00200807805002054010070100141200100e0240102103e01c1202401005c0500300a06c015d2

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage26 {n : ℕ} (bad : Failure n) : Valid n mask26 :=
  batch_sound (book := book) (q := 144) (k := 44)
    (data := 0x1e192a8620009237014000649e0283921b53d30200009f115748e0717c001fc604182a08a90e460c703cca5c21813828cb6505d3be733f2012c3e11c50c60682efc21812e46b8c5052f52101234039cd16280403488bb1c13002ddb56701094cdc980aec40402c238502988c572eacfc8beaa21017b2950503359319b1813c5b2b460490b410d940a912300af4412428a010e80590e704c2331b861407d225050264746100ae62705021afb20c0fec8840143a04d941e9d2304b8a8100b08e14198b288cb815d228446ca81cda04000e0078282a0600855e40017019c086f9600c0c08437cb30301d902b000b3e448a02b009b6c483826dbc1660c08120c61ed1740370826574e08d7163099380b5b0cca0476202408014160099e2a0b067644878dac5b0c1143d4403450a7900850c4022582039a80214181f248c1284eb8c18c48800c4a0c0cb1f83046c122140707d014250522004bc500a04d0c0534884bc500a4d0c050820480c029a6400381b14ac548b2a080ad6350503d4ea61010de550503a89215500ec2021280be8281cc7036458341823c39a0a07e842fb0640f40d906399ca32a2402765935b0e081520240801480070361f943816541015ac6a0a07a9d4c2021bcaa0a0751242aa01d840425017d050398e06c8b06830478734140fd085f60c81e81b20c6f08c4a2704ac10d94102a404810029000e06c3f28502c8e68c0fc0a0b01c9a024041070c4183909a0e71805708422e35430114c2901640cef058409955065437e86e01b180f70278202609c4090204b2019c320ab0f49691024041070c41439053c0816080b1846801a0064019c1264c99701aa505a709d198132a44125039307901501481d804d08065ce3ae930275a246010e0f202a0c4080141612cd24f8ab0f4bc25a850d4d0144894b20313408fa5f01c094d012020838620a1c829e040b04058c23400d003200ce093264024287398ca095009ebd8380aa808d728104e88114f248336127a3124048e126c20400a0b0966927c5587a5e123420c961f0f41074d1843a0c160153404860ae0c006f03051d05b2109807b2320dc70371642807530010032c209814fcce0d0602c205200683e56b37bf21442c150b969a0909043231521f9811c492a5014d321ea89c041ab0302b7e00c4430162a440902007158221542b4395a2d284aa2c162b0026038b830183c0c1062b98305a82c8c090ac4092378182055324608e255e2819286460ec40a55509a3d6451380b4160605601f9888602bb420120400e2b0442a95e5a2b722e2068a8ccde2b00820894ad02a631f8ac0e146807003c1815037d0e8201ca03009281b2020a404c7791e81410ad6c0503aa09a0c80f5701402c05a4300c077dc05768424807825182716086ca06e04f20252080902005058800099c0f47f9102c23b3788011a6882013be20803446c32cb1500c04fa47403018e0090a1ce63281f50a46072da1821a49066c1cf46248091c1cd4808014164713e0f5121fe05014d15249e40702a790c80e004867c28c119eb0305ee06b3a0e440202023a658403860806ce148505225e180f478bbdb3609060ee2ccc48241303682020719de07db08050ce4ba41c124a80400e120646694861b36cd48b021a008f2281008864183c7a4f81e99241d119e8130630401b10330054604db815928066420c609197542824d8adcfa72d202c0a9ba8a00b102de0a05a8678bd079038006f5f0a0adcfe31b302122ada802520a804c28259460476c08ca38af00000f340000d5102b48b836404d0a48c102e6048ac5901a56a248ba6052b334248fa2f3d01884c80239140802032149e2f158078c800c9140800f32509a791f40a0f4d23e8012151aa040132b1a81806bd53e0403dd581007848055381010480413230032004f01fe909020f9e03c243019af0180c180d2e7030470a9f8340200edaaa300701ac9e25b1805004fa2c0c0762f009990381a5d440801447200624041c46d989160a3204220d2c8024c803c8c40803c3014da4314c146440c7c1239c3290c0fcd81821e8cc9b0ece0a755ebd127480fe450127ead2000e20566724822544d03840d506221c1bf29191b1006fca464003620149001d394130a6204810238a6bb08c5b1964148a1d1800671881006660201cfe0301598004d1881004c60001462040011800031881000260a99c9a04043739101058d4403a08d0d94108912402287205280960c42a10afc7a706872d9e9803e501fe22ac2a06d34e32e5a010ea50a92501a6446819c11461d2406865e194108a604810238c4ca88ccb8ed024845c9864aa1680f378bcf6073c81801000b41f980893100f1410a8d83ae0848d85db4d5361c0e4103a34da8b2161c05e88cb0602faa2596980828d2966021d0d0816d2830255886db180240d92504338810078f20f86e21ab8cb40b1c97005d2681006e5ca8dcbe2b01503a3c5601e1f2f8aa0e2c5f5784094f0c1826b0870540c0109262c00600da00c74b80d94123ceb04032a2e3b0c11b05a85043860ea8308aba6a89a7241d1a32a2468903174d9b2b9c174fb3a502499012040ac031a6059ee1b283221c3a8f3dc0998c921c031f96001d04810070580194120400a169d1c609302bf9788086e028128267011814e04790521f28132d78d4d90051fcc8d28092826c009ce0129420392087a01995654908012c134981c10742620194d0c0733158403d608048ec120ac3902c110f6ba2510260c70301b6801ed03010627d08016a880d0de1818132904d70e0c07fa40ca3dc4619e80383340e822a40b0e158442ba0323624106a25906040dd9b344cca522c051ed1a2e3090460e0359a301ab90120782c110aa3db2a944091c15044d2c80e06054c26060b300da830064d85a60c03b8887283822a92927ca027467e9b380ca9e40be01454013c42301b402a104d05ac281700a80233026728d31001f8803b999db541c0ac4381b2949140b41042190100f8721ba5e22a608ca484150a4fe0c0fa800fce45450388220a00827226cd48200cf86040411d1ed2914143a0945047d29aa00da013937250012903a5019ac948201000ad206041a66a1c81c040be04041930101c9e622994ca2608cc0a0c952e611e84601e542007e7628291ea028282556c2a0a0846c1d704546c08cb14c0c0101f9e1015d8148200c91e8d093c15549040080f7060aa6c00670601920d315810e72404612f134701329404941044c0186031b88480282c1910a6692448b2723101985202d905f1c1c15034d0492037443c809a3d00aa6c4010c04690c0724f5caf30096380103887628274ec2df4c0846c3dd0563e8487283bd054692dbc302390b50a0437102407014160c8852489164a44a9f482038306152818f910077f4b01e0c093bfa5f8302011050041c104178392da0002885837e006462825d0d6d08d2319280a4490c98ce0364ca1280d0ad04440a61325094500449a920259c4090200634c751e41f225919128871e94a01cfa0b3dc181ca8010844080342808922b0c4189f08003742e514068b56c91870167d397ea03c2806b7450504aa360d9817a042f40a1b7e6014b344f1810529daae6050a8ce9407341e90e504e22d83980320a075a6049bd2f1410c4804810028a6b2938422184148a1914)
    bad (stage25 bad) (Or.inl rfl) (by decide +kernel)

def mask27 : ℕ := mask26 ||| (0x1000c00100040b0041064020200101020000100202200008000500c0044110000156100100004200400000000009483800c20001020000022000040008240000188000001 <<< 1987)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage27 {n : ℕ} (bad : Failure n) : Valid n mask27 :=
  batch_sound (book := book) (q := 144) (k := 63)
    (data := 0x7d0e8100168c0084d204023220c050589608a88012cd20401ba2008f348100528801a4d204011220881148480408b57840c2c000588ca281d01506004272bc8cd8e033776428208409021412beacc8d8e0dafcd2430254fb6658a08eed52c3026807491d4e011d927280608c09020060140f1d08019dad911e1f2c80c083e8905e0607941811010041cabdb944e072af6e005138019369e4043a1d15924141c72da0503462e850d9c14a912404180600d8105e0578438a812040ac590a8ce0fe08c08160078282a0800800a02984094635880d9c0c90a405a704d0aa84941911a6806703b00600d8105e05784c098120402c140a89f2243f9932282a8800acd204007a22a8f428ac054be25158079050a590384a204493080e01088011cd204002a208392184808884007caa0401e2100292a81005e840064aa04013a108812a8480408401c4aa04005a1044d2c80e000840204e2040202004c230244604c095180b469401e220e0074009e6a03a120498858918160ed3c40324103b1b5900d9805d5fc00006c4001d000e89e6a0482610e341e24a084a91740f402076206ca0590a6182b83080ecb3a410f447023806d2180b4373f0ae6798b003a74523442413082040463919a3c85a720fabec895249c408023c4004846031018c00dd8320e092e61dc0301d78aba480b6080d1e0c604e2052014632339ca4c081216a9300704e860b392f22818b161f64002520ca2390033823c7154804b1b872819d500803c195944607c45184ae91025519a3608548000cce20400ca0281f1495409a383008cd34140e088180201b813a0c25812cea68d8907145968c1c103d1372d8707eda64c1810a1a80ca044082660ac28048100282c0e12c3f359029a383008cd341410088180201b813a0e25726b06cc6804b4a0d9b9c0dbd627220702e13468180b21a80ca044082660ce28048100282c7b8384b0fcd5c8b0ba02a0538810074825204200413600f0700801c40c1486ad83892054813e0cea8380ce031a95852ab8901e8646ba1c148bf9030505cde6316c281155662650647c8994032e404810028c818a026631a53b554241c80006ce204006a004452b80e0028001845a040229f000d1681007e7d3e52e0a04dc5da6a304812cc5ee4a040ab3201e08583c805f044323015666fc1f8e0230580c30210cb6a88803c9e2201a6ebdf843900a1bd10b4382106d04040e2cc3a60c0ab1a82018548090205d00d09005a96a2050b08040b90750540c01090e531b8d8481cfaf23241009640ac164090605ec1cb108294db8d8213482e7a1b2c4e028e44624171481351a41ece049610240801c061740316c0169e448ecf80368b4080273e0cde6b3d8094f93408ec5d02a711d80e054226b01c188cf800c8b4080213e082a6901c080f802a8b40801b3e14764915803cf82369fc070453c85812002bc802e408415032b18b903016f422e88100833aa7390382d75a4d98100856af177e10382ea5d750810081d7a90281edd9c80c086d49cd213240045ce4198e0667b9145302a275c8078540240809021081a607c45811e410c848088078289c1a4f802229f4b204353d1c62d54602e65af1406275f8e4604a303480559c046c00609ae0d69409872be4c2025bd270a058a5b9331684809b354e3c10098613426c62bdf8e0be323007e6027201c2a502a14c5881046a303bb4549014a103a988120408e3c9980f8889f921225502190200828f0f2798406032612a9a6080e7810351a59069a00b8302a06fd018c503c190c0ac9a033520802d80048180e491836be1070460d9f941c0ea28df306070dab4140eb1366a7120807c2c8100e879a6920703c248100e842040ac3902c7b126c738a029e7823180991928a0886e051b3020df1f568e08202c04b0542405c3d02633a4283d4b06078a131009f08766ac203e5064230205603c55065761845881022537a3608047863246003c2011040043ab001cd520a260311b8036504b89732f62828a00c892e10e704c3908c1064a301b730657128a014e27640493339100015734144c047060d9012e42a048101200a0b19a1084cd2c885205b6a4050120151c8500120b40139400531080c8648d829d285241c189ff605048bd000b4dba200503c60dcd8901a08bb3151201ca02bc49b0904c4dd012049c1060090c60311e00ba79a0150d200a944904ba28121200a0b10a66998133492231923001e1008820021d580064e695130153644401b0e09712c8e33e51382306381121d20987211820c946036c826f4ea240380119d9b100926672200039654a8980708e901b0c0972150240809005058cd0842668e45d10e80048d4080433a011635020108e831e83cae004c14901c500c181930930182043280e00e82b072719a902405aa5c7807059a02607182ece0520741207059b204de365076c8800d833d00a3f83c202df6bc8803e1c182dc840902072188191f51b2b8c74216eb14363a543a3502001301041431030e40a5012c2448090843718081d6060c03f8550381d5c4f546cc080e0a8f301c8503282f500841e83f30210d8090200512c02688ab2e558912353a10622d0900c0e80288d40801f3a56b830541b3414020a8280200280a6070f044c92430804b156132820086482db52080471561330200840180360e17815e0470c04048110c49d2d88c0a3023cc2510901060e8f0082424004c017060440c0105d2210646c482a414b20c0a1204c2890a8807aac55f3038264d980a085a05f4899383e1900c406c3002540e460a03e045901251c66d4036804c9e04940b028048103902c310323ea74842514280074a8043203815189240703089181bd3c60a78c1450467840f10230089183410a7e674603019c5d9038c0a89c590a0e6300327e60287104880a878c780c9d53074600d2000e5a28e8011e800245e9c153523924038988150a604810038481199a3c83ed093b42c887068d4be028189c0449458620098292001a2bd0141dace015540703a980e00e8182546c1403470304908520068148a12184a642f88409c06a5056502c60b01b19c00025018dfb5f241c46a00319e704539b0120400a390c816aca420e2b250a111c1023458e40387007003c081501004023007c11968462a24c059204182acb0091c1812f0582836604966089180905f82ea0aa686220a8c60400a391007b014471c4a4c8953da040802193810ae2301800ce0336884ae03a41c01606070050818006007e0006f5e401d4d5b091240a9027c1a504d03840d508221c01272024281d0025e404c7bac100cea204810038ba23a12b288c0fc8a011c000f3681008c6ca914da0403e0331013c84e6a1f183907205280960ca9e0eda0506e37b1a81c1183a604058de86818103c489881b9fca05bc63cdad52411185feba60152a4f9408ec60480c3a83e228267a3404bc89159b)
    bad (stage26 bad) (Or.inl rfl) (by decide +kernel)

def mask28 : ℕ := mark 7 119 0 mask27 0x10081083008c0208120224f981183481a65ffd1b1211215f878286283090b02840983a9068e025971c40142b218b839d4dfc381185c1161c1090e5c6822304908873214703106c6133a200843858e060428202143c6880c94a0c9ae920726504a71818ea81a40384

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage28 {n : ℕ} (bad : Failure n) : Valid n mask28 :=
  batch_sound (book := book) (q := 144) (k := 119)
    (data := 0x1e43078720083e2910c079ccde1c8315339c40802034008ba5701c0a4b0046824080102c5496331580a824262a81c069e432040a852295a0548a2902009cd0717088a42304604044e771440a85c2a04002438f5ae021e213e848008ee2714411c20084408e4240201c11021509008028001934080402e1c964d088080b8d3a824050012600367d0200a058034a34080190e10d2270900b0282229a40701046011a690200d1100229a4080104413006304f203788087bca181e4a728c0c07717e60301149ed041a4e09e8423281c6e9041d4e06c8427281d8e8d08377220300b6665080e063cd130200591540a06bcd320280325c80a06271024081893e31d8e221b7810a77099ec085a8021a4961201620068d3490a03d0281090108100d0aa04050313e009a6d02002cd844596c470048b238aa08046c290c5e2b0111a0043188100426021a4de1201617046112862014da1914c1110a2fc403a41c14b3426de08053c28c02e002344901293400000d9a82014104a19200433550bd8c120976534b8300744c0809871340130a3310406a3382023ee04b488db05011886e81812ee62d30601f89810130e6048100380a1f8043d18a9936d420cd6390f410846100e95c1f09291819110812e09430207f61e18f02402e8d8366127143021187a150620196080a7426206d390c0a155ce7ebcc904e6a1db181084c0400e12064669247faa702748014848c079840ab60e24815204f82b9a0e03380bd6383c82a002945dae604a2a8287abf3a411e38031a9a903cfa061098119cc16500c31010038481919a0f9247faa522e282801444a04021891e71068481b886b609ec1e304b8220cb6a8c9200eaa020d06a4061a412ffc105a062903fd0918980709888903e30eaa062c9041e61a4136d6c1f1abe9020db041f24a41290568f2627050441000247ec74180873115ba503520ae940a304048101202c108501036a3e48a14092a213480e0098556602448300eca8304044938b4140c982d7efe0630a0377372084201120b44e505ca02ccc4072610a400d01ae4281bcf20c083f1b86a45e987860114663c1b20a1608b98f4a8d8401adb1920c086450240801c560c8c30adb4812a811c80e0c682261246022510120a440a4ba0048a06c0c4a40a087500429da640a36120035fa69038298c2b04542e12881258841532146c154a41c3d0d9c67015b54c9088a00034d20b6701d308120400c0282c01b3c00122d9d0952390408020b103c7e353d800b003c141504004023007c1887ac4c92f41d540a056bdc3381f86ee8b40e7d409b56dd04826a581a06b01a418c9037c1848c09020061d474095b26c604b1fcb6078319822a51008100748014848c079841ab61224815204f8148d1ae19011a22038104c8c03b4c001bcc0951cdc6f302146d04040785095a6181d098090204a0852e14c1f10caa9120400100e530180ac980279840800318001e390200645023684c0701b0004fe5f154098d82289d40704634081a4301c00cc0016824080282c085a6301c10ca00279740800626150e2115805c91b3e8340d0071c151e0b0400e45060a8c44b01d0c00de0502010029b068740d01f040cde050c8058108238140f0370224f6711f40ac083268b45302800108e0b01808d1021698c07013406cda4d03411cf00078d4080103a010e89020034d021e9b4070462e002e4d020038b814595c390032e011e4d020008b8044a140803b2a00828502005ca831a854cc00a2a18ca7512c0b4a1a3d99dae0472608e23b01c02c980419240800b2400ba65020094880459940801e22002a650200048842394c0602320009e290200b4700328a40802c1c000e29020024700369d4080391a20ee3503c0ac680009d4080271a004a750200546880b9cc720071a109e3d01801c600479f40802616008e7d020008582008f4070321400c2390200185042b9ac060031400de250200704801289408009120112410200b04050f81c1002b10003e4102009c4031f8349f03d0e00328d0200843802aa340801b0e007a8d02003c38032a340800b0e14a60d158024380119e4080470c009a790200e0304038dc0602b0c00d67902008c3052781c1001b0800823d0200a4180448f408005062816630f40940853f81c1000b00082a8101c0d1184189142403046006a1d0200bd1841848c00046fc1a4c087a0da5a0381c15050040bb048c184bc670660c0d195090301cd1033c18c93024418c504dc188500902056058540613533e04121cfe2a821723086d0495c10184b6500e14b17e1200e4b46302b8880ac00809e06e820941268c049c1ba3980a602eba0e7c2a402a08e0418145e04b06302a098120402c23128442a4e253d080d940016343414109ede3038220600809e06e828941268c049c1ba3980a6036ba0e7c2a403288e0418145e04b0630328a012040e40b08c4a086d840b9523303f3882c03c8c9707e90a1815fa686030c404390065b504f340271951af4e09422a949f281189dfa6ce08a056309302038048017a118a89302101848011c2ead2f34034720e6cc092460200512c64348ab2703d622440901041c31063e8395283f39c60981403a3000006d8ce0290000008c57e2b48246807c16418146a81480b209d7874d48c12eaa83be15064da2024e058608261024080144b190d22ac9c3f187a1024041050c413fd00741c6d0646cc004029f5606077a9007e6c9c0f0642684dc0a33f1c016c003e48e03cd40028f0674008dd2082321c0d94a48a05a08195c40812c64348ab2703d6260587519d20d600b4201ac01414200000900c6e2301d855b091240a9027c164c4d03840d508421c01272024281d0025e404c7bac100aec40480a118c8b007a470c617489520874080211460c2a31330039195458740800240008748727ce0e5ac004e660535b480d3402412e05803a0f128a0c0c809016e874e01c1084098060e28c0b0120376601c10b190181c5b0a6050d006e536020102d87806053d47cf229c134a52e5014c3010120e466832720d463b5ed75090623)
    bad (stage27 bad) (Or.inl rfl) (by decide +kernel)

def mask29 : ℕ := mark 7 15 0 mask28 0x1b0a05a606051a185820caca89

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage29 {n : ℕ} (bad : Failure n) : Valid n mask29 :=
  batch_sound (book := book) (q := 144) (k := 15)
    (data := 0x3a41290240023a24280000d9559f4301c855b091240a9027c1651d9038c0a89c590a05509980c006c120f25803ba8604c3f040ce89810501b6505727c8c14a1039318120400e1219ab00f20f924e7d09d2094801802e64400001b2ab3e860390ab61224815204f82c9bf5bb1019b0e8403420b4901553201419e702dbc005a504bc4c98d436121a8043b336182801da2fa4263324126390e8870352a012040481919a970f20f924e7509520a2407073089181bd3c60a78c1450467840f10230089183410a7e67460301a05d9038c0a89c590a0e6300327e60287104880a98a059272805002a212806812460a7a91c9201c4c40a9530240801c2408c4a4b46f07c9da122c08140e850c80281c7a288440661480b6407c7050540c01072f50a513825d8106cc08645a961808200a48013968401c1000005a7a8d21206a7d20f1013093859602e7d090e5077a028d25b786047216a14086a40400e521500fb9a6a0a2e6489d06a2c1f064260808862f2f03319d60a0af7e59503825f4aa46a0e0807726f6304825a2b2d52cc0246425e7d401f88a0121b9815f23003f1134018071ecae5100932134311840468dd200061e4b02604874d0c0308e9521290706c0efe818137cac3054d08042ca04846258de0f87264022e5c8a164f6101968008c24c0b7000321e604a8620e1c83900a05493018fe801fbd4e08962e37e30258ccd4d358c0da916d6300cef0dc9192009cad04440ac757c6cc0a9e91825144090204b1e41f670d2304119140d0603801e0a0a818020e3859219f0014a9410ec814801a07401f3b251b0a04f061e9d44828124472248a870470c8e14083b20ca1b0804cc62e8482012ea2048100282c0133c5587ae54880e0078282a0600838e164867c0052a5043b205200681d04eb4818120c68220704911c8922a1c11c3238502554e490123489a00090401502a66028261d44090200505802678ab0f5c991304c1d10234195c3017c2b6407a028108b016a0180e8c614801a0741ca3106060db241412571849a0ab0840983160920358c404651024080143e009744f4ab7224407003c1015020043b95408056801424a08dc8003403382594e5c54850c089af448644009bdd7880c00994658e040226e3093415610810ee484c8406a820480a0b004ba27c55b905e48a11a822a1d2c81000980820a188187210fe2c4646e90078d625e9c102409841a38c04b0a312c070560a229a020086b112a2c0705605251a020088b852d0a2806efecfc0da010eac04810028448e3446b38f023c3a0333007934ba2983904029e608bc3022c636720e089e32c200162350a043d941f90738811824b038541c0670482e453a3031a00915d03680387648c12c56af925e605206d9798090deb18504df40c10ae204810038641027624984e348cf3045e1811631b3907044f1961000b11a85021eca0fc839c408c12581c2e71361011b00a8502411562831a008dfae846031502c93940280151094034092304b42b5e61413d703043a88120400e19040a59246132723dd0c72504c18cb08004062350a0420e5fa051381eb2e821ce0754d0492037443c80840c101451402be4106cc08238adc8501714821481859899d40408c9b608243501eaf4c304e03570ed3661381d183f379500388bf26ac840016e6d177df4160687102407058320814b1f192812a4d1480e0e87004a85c2a04005203f83520548801d2dc0f0a074316c021035eb2c14786c502739857921009560a400d03f1601640a2483d1a8e141b120818484c9144489582f5e1a8860d206cb84530f64016c7f2290e089520240801c3238d004616971644115c1ad700233875ae0622c025402150203578400c07e818a030782181d81503004105e0e4b68000a216081fc2e00000ab38430132fc9a486042a05610a84261058e25b451109eb02bb6d51162a4082cdbb5180c4932d0407d0108dc619b0112a2048102b00c699ee2c8b0e248821b9f4a5004273694a0e44e0479344a57002602082062061c814a02584108121086e300d82e28fa2201000eb179b0904a2aa0e0f4365061c6fc80039a8512c12a2b78004921b140967350240801c0411c8d5944670e4479f4aa5703050d81432041a032523032221025c1286040fec3c31e04805d1b06cc24e28604230f42a0c4032c1014e84c40da7218142ab9cfd799209cd43b630210980801c240c8cd248ff54e04e9002909180f307156c184902a409f05627678c0036489583375806c60d20878598005a52b583aaa05a6e50086002991823dc3440378e076502eef301b49094ccc01c0d120094d008090160c8cd248ff54a04e9002909180f308156c1c4902a409f067341c067056ec19908169a0185b380f50b70c8600001ccb682508004319ae522812a8d240426047228594028e40400e1202c1919a491fee14895349550802a093594c0ee2806460569cc0a04809a41400e81202093500064808381400842801d6c10ce0394001fccb029ea01d80688800746a912c0800d200572db241128ca810695c9039f3810ec912806ec2a8afe0604a248628d56af034131e59f292ec60b05873a391ca102c1271a80ad096e902dc5e97a1c1158e42085349029134251806ae82b16406a266c38298380dfc8852153002bfb1804001b1ee6c002804825b485a0a053a9abfb18040058da52914014096c5a12280b3e80182808da880eca80981c609b381481d0481c1271e4deb3cbd0a00f78b6091f82813ccd01a28870a01bb92831682413024048102b01a8995a89260df489952a85408020902347a0101401c0826060f6c85058d21680481c121a96004d850240ec4e1809fcee46288280004ae54093e40028be10005c230280eca2b683c135e803d9c1ea011b654470421bb543821c0959f654088032c920cd841e8c49012384339810028e4168145cb6cdec0963a8b40502c452280a0c1480fe0031946f80c001bd0f80a072116c02102a041f1c8608460a400d02cd1225b0890502084a4d11812093dbc23f09b1919b281fb2460684502408014721902d4bcd66f245004095049140700241c3057c244680d5f7018059b0018141501a204c82d0494092c0c4043ac1010bcb0300d2e0030282811091d409b0874b406e4246067740c77043c1e1080901c050c8e30c4a8400b06ee84a8e4ea03838120e182be10266846e100fba2004206c2408c6e0181412929a04043a99a02934012141c080c805c8c0c89568890601c52584dd5e1e62c1c769b31b080494d049017462024390120380a190081891a583192243c000154ce02800129fc0502a251b80e054aa6701c0260c60240f918088a100f28260d85460a05b278c783815943015c0c180d340814281949df290a010215d90117537c01207053a189a17c6467e6005002e76f99c137342460011ba414e933cb0091c690179c90afa37a80daed80b40f29050d08d83ca0056a2048100387e3d07a2720cdd372dc58c38480)
    bad (stage28 bad) (Or.inl rfl) (by decide +kernel)

def mask30 : ℕ := mark 9 21 0 mask29 0xa250481209030b818060380c040105030021109808194d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage30 {n : ℕ} (bad : Failure n) : Valid n mask30 :=
  batch_sound (book := book) (q := 144) (k := 21)
    (data := 0x3035ba8a010e47c630149ac409546abc3011d4f3375cc0170f7591381d205402814dc960b380b762380d19064214c0e0a5907950381d47d7cbff879409ce1b1b8c1450208a2a9bc24e0459e3201e85a524a08253181d944090209410ced4c5e919e064d1060aa9404900002e94a3159402d24aa4607131019c49096e100816080780f0302950a9552894140a2f8aa7025f482ae99c0002be5ff51f8794022ec2048950f26a940cf4ce40542990c112ec300ac1812040c4798144a18e650ce442ab623ce67f3cc0063b6234e08dbb1b0eb4022439b7b4046940d769ced01d6501647413c8061510209b046ca0984918210e0a41a90c08e4c5e282147d7cbff879409ce1b1b8c14501cb3e72c8089530b2810a0a12a401e0538c10d30e3021b0812040c405128650ce443d122c842200174f6028152f9040802a2d0180a0484025747401305242c505282076501c01d059c70b938b60500abcf969901208340a400d0352c23d0726e430507e9c1dd076510240801480008d61fde7814717114240136600920b6940f624231e604cc6b5918063491c530602e5b8e818068566240045e7800646f6902fc0074b217629040b2a8d6b761815403f12cb09021402d5979a014e8530ca2802bb9d31d8dd14b1b004405936e4290397782ccf9c1918bea50329901211964693cc64a9cf2c0863e8bde400a4f14bc60df4102b394a140bfb9b212604a6819010361186a260131bb3439c09acd3cca270147ccd9410e6b00e302b4d0c0b06e30190e104d1b6504cc7b805130003233d761810e42c048102b164ce1a464ba50280e61944812ec2080751814a9d454a0a3c15081f1c438f5540b033617a663501afa5870a052d9f91184011cd186b144c037662687380cef099b8232809427bc94474d20700831813200514cc64801286300ba07e240ef0f6028703c3081204164ce1a464bc4f0c0a00985cbc047150e5456411580a96c222b054724101ddb750501032b69c1804ff7705010bb31d2d0cba4005e3cfc32e900ca9759940d94682c9fe901bb09a0c4677d32bd0a0746ac100ea3c703026a040b5dd59b08052ca4c140ec282b00c019b0f0380efb8b1325915a20313101f15da4000240e00029900250d753848258f682840438220600809e06e8290d118c4941050c2403462fa145ea01c4252a503288e04180943fca0d9c117c6303292012040ac032b05a22014bbd2264061c7924fe5200f0c93ca403a40080c1cc06c3000000bd0de8ff44021062880e2ad84892018e9e00072cafd406ca0051be602e1a8534ce882815291821f5a600a68365981437a3fd2f480553a4d805e9c058dcd8001d505140a98a3420e68606087b642821953000425e648163001d4e6f2a4828a5cc0801c0508c32190ce2902e776858aa2c7a19041e6190103290a501c44a51698026d1e403a072005af4e020500342820380e6aa8a03018c10712f4e08216fbd3e14acc4560125216c85551cd808c95a2e5b3821da69e671d203919221b9302a7c1b7cc08172af203474401745024080145d11cce28945772450a9847a038321062a0d3380e0775178e788061dea56d9e2c2c0220dd082604b846e5f32ca804cc5a6905031844e8968282c03a276356b0090564c724544028084e8ec06a2601b9333439c0c197d48501b2cca1408509b69f86c801d7291005a0594a260212b8d940a8260411e1e83862880edb88b4c84140293250501e8b340d981009b185a7042cf4662418075e3040390c1fb89020149b440502993c1239010b890bd04690321729ec4e9f12c021a8cbb17c4a01c5b6127e1b200b3ca44018bd05289812a0e365032a08100391e1e83862880ed40d8731db180687cc5568804189e8e418183af0403998473e4181859f0403c190b0941074d640310e1801df881725a3403c0530b7d68c8c02da045c74dca4087c8e400c5001688ecf241013a55c602dc03488f0e240825a5786029320120400e4783862880ecc0b15368dc0706390c3416211e8007003c18150300421fd0e4e001b0481d3820001ecf0482b9105740ac00b054424b1082181ed83e70009485820801ed37c0e0a144092506908115c4090200701805010030040076284caa2cf204011986047d1181c07d16471940c98cf69f02202862a35028100ae96ac500dae55b71c063496d6504809959404f2f759b890804467a5218200b83e6579e680416740a28a00e62ebdc7ee40804f6908d60200a1482e0700806520a81802010c2d2dc6cdc39500d0204b39b370e38034108d2a3d25acc0b056486f496a202c10e680400ac6972983184136d020584fc1e1698053f02df0600bf80020f41c09014d0201e140b05940ab73021905a4803201cf28205813006409ead980a0b4845c03024f6f08fc25f109c41e1500902005190024bd8d36dbc9142410a0052050200ec2802b814080340a0ca24723c00908942614020602800252602826594286076402c01d04c2402a9c080835a6229202a5c106064fc06380604b3ce144842858c1d8181350604045b743666c20026015fc098705f012f04c302289c409020070403f0381d1b13275e850a844be0381520a3c0702a292f87e0e8621400440a040178500030281005c14001c0a040120501c00f040540801008c01f06539b6c0520381234437d010079b6c190c3824db09420e0761ac069063240df0635102072058195d07d4a1c407003c1815030040a50c5aa005f30381398066028255d02b028403800f6241815b08320060704c091df0ac81c1a51954cc080483df03c81c021680000240fe540260136096602ca390120401e0b0d00cb2aeb2752209802e0a08818020ba4420c8d8905482964181024668522081f001963b0c001512c19060410c6a191b06da41111936092801062c680fe4da8059a9db4e24903c320120401e0b032caaae9440a10c0500710281002e14b12c5a3900b22b8141dacc89abc0904b964069182011b9019c40804a33c846418055e4fa06033ede1688ba00004b0f6f758401d309245001f0482605d1887f00c0ecc1c640e0970e0b9641814d4c04230c02b01694301e0f841cc655206409eee0a02d75180b4604c0b1012390c40ca527d18ecc3ab2204829209c023a040c06c0df080a098102c01d019229180906026400559c501007cc0b8201914130064124e60ccd48120522de3c03824b217e0440e0910d6a03024d4ab80a013287c0302604c081c8620647d2b8c7661d49142c1b2e8e40c0c1413074408d06570c05f07283c01726c200efe065814108c66685ce00f72802e4d8403f740cb028211ae42bb401b0e0a00f6778a09a9a101ca682480ba3101188409020070fc0400c016c1d3912a132b87208083e2910c0a91ca2040115398fc3901e172380c08e7610f0dcea5681c84a8b04bf300cb09b4a014b24b21dd4480ae007906c3140a98bc2070805181b23f460380f20a9300c54b6a4c0125b6816849aeec46008210a54e1e27180ae1a0c50004d7bd05800007dca3d3e205960aac6dc233021c870998f751302110c00ecc0e00074ae2d0605490a01204164258166906c893a4e8d0951b9f45602a67268ac0d5e100cba0039c81c122bc8001ae782410618834751a6a1804281500fcc07c09c8a8a097424094cd04c6b9002d00c1207d6500905038233802fe12181d815b1e1410c83ee4bf84c8907db9c8661c0b28462a5049638c090620482007018259901b3a02bc891684)
    bad (stage29 bad) (Or.inl rfl) (by decide +kernel)

def mask31 : ℕ := mark 10 19 0 mask30 0x10441a00c1301c0501401064450183504002118140fe6d

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage31 {n : ℕ} (bad : Failure n) : Valid n mask31 :=
  batch_sound (book := book) (q := 144) (k := 19)
    (data := 0xd2180a8e4c0c10c51808302b79d0100756c18490c5581811de060164f00b8d5ac86500814728e090023c0dfc6dce48251257ca69006752160ce13e7500b80dfb1da05407ef00f51301a6b40aa4c3d40863502472058f36700a1f204812a732e872054262d0e418110c8a1c820a8e04c23d70608d501460a02c066020a0a971aa91816da4028060e02d902020a0a96908092808e4280398d01e2820d502900341209b5048c09db504281896a5860fe94181642c4085000f62903817ff03040534b8812040480299a10804f6198c6d08260208206206d33ff050469723f8c2004848308121086e300ba005b28cd8281a004a5e40803a5236a0f51201306e06d8703b8c665b1814122c850391a8101200a01344ac406e243c1227090105070a2193c750031c588a8d0140130307b64282c690b40240e090d4b0026c2812076270c04fe7723144140002572a049f200145f08002e11814076515b41e09af401ece0f5008db2a238210ddaa1c10e04acfb2a044019649066c20f46248091c219cc080140f0b40a2e5b66f604b1d45a028305203f800c651be030006f43e0281c845b00840a8107c721821182900340b344896c22414082129344604824f6f08fc26c6466ca07ec9181a114090200503c640b52f359bc914311a0980e2e0c060f0303180e00e81938c652181b4f830410a3b01a89806e4ccd0e7009c877c7079a401be48ca2654a03c2aa16f82a1000255bcc59bac1000ec0a2603ab20120400a390c43bc0500c080458747202049168c41000c237014000c49e0283970d2a313a8100b584283102009d48404c02a0400816e11ca808200e0148606453b40b1b60a08380108512c200f5e89590e7057c538c11c78e401ad24d10a89c05cacdf0e70544456100558201a308122b00c11806b04002ba20a150820b854a505ac2141881004ea42025c15020040b708e5404100700a4303229ae518c19c18a4054db416881c17e4092060247d3c0c1184d9050247c7c1011f1c18200895080c86a2048ac0304601a5c2b94a8831542e43634121c7ad700203935ae08390875a382184843b850062bfa4d8ca32a580dd897de871207814f3df5302b6129ca065027ec4bd402624d5d68e0715a3f163618f481388656c14c940865d5e53302da8057a14d20152e6a9201b1330808dc9b24280e52060246302007090cd3c9185a5c58162a773a810042834b1e47e1186af080180fd0314060f04303b02a06008358c2b8230d82c033ba8ca40804aa05610a8426105812acb180c1f6ed07aca9c46e29eac1135419120726a0044652098a0092a2048102b00c699ee2c8b0ffc8995309d408020f1a8826173b80b22c3a39013369d462060a1a50fe592942c1a72ca0b0e6d37301d282d3ca0113b23a1940063dd034ccc0aea31553006737c3715d000bbdd201cd05a0c84a01eaf36e301738a54809c388e28148b482480881318163111080a3151083010c5809158f44c0cb209997fa04c28bc80c0d19201c4d8aac0c0965a181c73a0c44a090803182de0005828186103adc0e74180da006e303ba014821501309e1e1824490b5342428160a015d6428082560607e6cd7200612b584d8e0c5329202498c09158b23d130294cb665fd912a8f3494a0a48fa413d018246851986c7202a293081004703000f41a02800068940500a6d22017b178806574173015001406525b0fd2070e9a181e5906f08c0869404c2d64308c0569a18185103be42216061bcd000294800023797ea068b84980511c1308a40400a018c80013886104fe488649b1016c7430233dde31981161146e604142a18c19f0a302e8cd1f9404fc2a4028b6545eb49020055b7f5280801382c163004798300dfad001b0c009800230bcc71aa04bc5b7fe5e2cdc382fd4c01d78ede671690449f200007d1cf3f214d023c82a000d830f5016860074f28026000798e3630a8112ec604806320007a218fdbf4fcc89520a1c910773b1654827d02002901fc10158800131a121412862d804206d16442350d8a02f680d92420144226807a13630b600fc704bee1084383aaa49000052e08dad84026807166418142cea04810028c8011561e9acfc3ed4208266135800b078051815e14602fcf5a899140051f36a371f55607ca37c1a457b500201cc603f00900a7738086584d0c940b868cfcc08421c1d55248000297046d6c20134038b320c0916730240801464008ab0f5f77da4588d458f0094424032630a84000982920ad41230438578c10ca03803a0a483874e7ed80b04af1b053202416685c364405f90854180b92c5d0900094a412a0723053e045901245be1a9aa70503031a39c0b40c08ec67024100137ee551050354f08031981686e204810390c40c8fa9d08684250fad88260a480e2860c100f0001f6898004000138630e705c3280e00e82c5df2ab01c086c95e00d87050dae001055900b7342e1b2202fc842a0c05c962e848004a520950391829f022c80922df0d4d538281818d1ce056d64437dca4502c79009e3100b371024081c8620647d4e8c7421287d2c590005952c8440702a892080e05482810c81ce901fc0006340050208265200a80001346e53500a8156c24490ea8007b4a0580a213ca078a51e028164d07019c06bc11a5d0e0abb19f430193fcf36ac4e0f350b3b30263d020a4c0c6802e9220da00e19d23050c3901003848190b61003e9d924f9d0a1c0a16c00f03054040704d02a2009a4980483bb1441a01cdc997b040259f3840c80b6108a280b7be6c93bb3cc180af7c5e432c51060260b92014a02e4319280afc6000458ccc81b0c05e600183290909040c8070485e9c000a504f84b3401a51d4090205608c0d154187c9f1910a57148be02d801e060a80a2c618069c09fb6891048014a6b2640420135eb79bc020a02c3eb9806c81c0be06e0503d3212104e5a406a490532703923a0c08981061094460166db08ac1c02774af60702b420120402006a5a5d830f840a11b0a2c43088e406bc86400ab6290104482be5046932d79b200a2248598a3c289c0e65108367049b8319c0c0000852b5b9a00288280f7d00000000e627aa812f002564030a4779015257b2503c412a81b1fa00ca24e401c0f0e19410c6230130a0482b0e40b0442a8f615bdf225230304636ae8180c27d064051e0822485d847e028a014755240423d1292214142a4a85017d1264679a017259c366041fe55e3736ca401aa7384a28047e4381276ca406914ba260438a812120ac3902c110f6f7409af219002ad8a4039120af9411a4cb5e6c80288920b9a378c3510a04fc4ddee4824106c550cf7d38874ec00551af2fd4c921b405ae9a8ca4016a0749c34402a00d023c9e40557a4c940d00ef065041b08c042e8120ac3902c110f615bdb02a58264f03c18e048f248dc2402a794286205432550c410b006c014b4a0a1cc204882a050d4240e604f449194061d0a36505a3f507283aa8108eb585a0031d51e9c0010cde97e0702c14545c8d9c050e52a127041c88a360d9c138b94360ea90402a48d941e1e5090ea8043a30121200a0b06442bd82734922c84827c500d51026ce2a48095310253829b94a06046bdb938067282e58ce018ea0a13025c84d0a0240462a603999db00541c10e6676d50703290e107e5365042e0e426048102586e9f18e0986a4ec8cf9881deca302b59319b1813c5b2b460490006e58b4438a90187e800635b50086ad180863a4824c3f4b6b1900b0e102505045e760f25208c03db12064f5820dfac022a88e00316ff8c00006c6582680d530485008750781811f019caef549120501ae4e3980e076430207212c393cd9c7ac137aa44a8ac82040121688)
    bad (stage30 bad) (Or.inl rfl) (by decide +kernel)

def mask32 : ℕ := mark 11 29 0 mask31 0x2004020050070e00240901100201c008250040140700f00c0400d00e02c0400080902a01000c08

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage32 {n : ℕ} (bad : Failure n) : Valid n mask32 :=
  batch_sound (book := book) (q := 144) (k := 29)
    (data := 0x10371881e0864cc224606f4f1819e30514160c2246007e1f69301e4a2324a094b618214a8d075410002642d32d0e05c09cca0a0831a1a1035704017241990402764020071bc8123c390dd3281045b1087208824c89d422568152a97408023f2654ba5d0200282cd2168140d8d4640323726546645158079746a590153185456072d26909e4d3e809899522a34070280b1391a054ea2d01c1ca9ecca04012311020d0a96407a4410e496038159100712f80a00082770140295c8ec10598e41b1814551c40b4804fbfe250bd20018e3ad504eca04a0921d501f0201ee056040218e06ea26801e00001879d97a24053c9c475000002372812880b378140d0581c7e604152e4239b1c043d146b4704ac118c170ca301aa08120400a239008086c52c2f22148e576081dc688851c93c3f001c060686056d48d2283971978a09201c04b0342405c2900a003c660604c01540807564bdf524381c6e330a0724ee940d9a54819caba269500269d9a804d44804da3a376a12089640240801c560fd003621674a44a8045a590154587456064192214420127420960c80834c52010f2b4a1d4e0ad15441301d839029404b052104c28129901550095039951760482803912c8100484b118ccedb483c41e15fb6d2015b3f2667b4036493a4a047630240811c62118c71dc355ae460960c80834c52010f2b4a1d4e0ad15441301d839029404b05215f5baaa99402cb8d2ae3fd2095039951760482803912c8100484b118ccedb483c41e15fb6d2015b3f2667b4036493a4a047630240811c62118c71dc3585644a984a24e8530e9b1402e7628504627a92140b70318f0703b34b0310156c044036dc8a289802f18e82a7041a09a07081aa0a5aade02d1e69052e24494117dfc0961e6901798f04981086204810238c42318e3bc2902ee244702e148a0c52af201d213695f8e00241cee1ba1c2ce0f09abd0b380e133b85d6d12001b3be8558845811d44d03840d50626332d22801307a174b1b302055024a07531014640f4f44c063665c5016c88022565e281c31010e40a5012c18c80909084413d382603f709cc0c250d2009c8aa39ca0818ad200a509460a9aea201461008014640f53018c8284e12912a0f3c94a0547e1929414a13c5252830891066b409dc08c4a6d40801a2c227703953488408023420444e891440e9070058181c014206001801f8001bd790075356c244902a409f06941340e10354208870049c8090a074009790131eeb04033a88120400e2e88e2daca2303f2286440022c420401690081f0880c03e4002050202805200384120ee78308b601080c53a42ee242413fc51306041a8520068352c174a6b5903cc381d6f0aacf8510b042aefa44522424147c4f3060404c1fc52d824154129f20704239010028e43205a812b908c081612e467b4603075b10e07a00133610183290328160cc1ea402331539001321428c7029b82600c81adac8c0928412adc8c0928445298b9ca22409f4e84d8703b208120400a390c816c22b1c0852005acc1814120a68181410e78308b601080c53a42ee242413fc51306039a85200680d72140de79060394604897a6c2414339b90603c521307ed82409f541320703a9a010028e43205a814230840c052000240a5d84144140c0b00020d5e8ff05821cf07116c02101a041f1c8606454bb206884205029ae5437981b81807ab421b4250480ecf96b00065e1e60c001003b7f23024a192dc730c0d972d7b304019f29ed295c120050ff2b70400a54c08090051c82d359025ea0f9128851ec1c014816da901400c5e0140ea7041212a605865e074083e390c0c8f90c6ff20700a3068ff0200ba6ca4b90a2905257ab81b200ce9740042090344140049c0b97e0004f85828e6c7ed4c067c27183a71c60189202408014720882d359028357aa17710201480fe0090011a62d84004808c464180e422d804204dc742450371a03140e8c14846a0568847089b140e92c11586063ea0012434818fa40c21fd8ac07d4a010f3cd80a7240f06a048100281e3205a38c19021480fe0090011a62d84004808c4641810422d804204dc742450371a0314108d2e02432600a01af405065b2a032503acc7c24050561e300b3c90505828a040d209e0096b902c060f8096cc09041010257ca20a8067cf27ad68053498120400a078c816aca38c16b250a01613c832e0a19006c0f0a501a81604940133670212504d849c0260410c6029ba860058047004080408e10200dca8c160a0a3181822b8ea60a02d4d0201d88409020051c8640b5761c60502880d0894c050421e10e2010900a0781399dc5501a1f1d08125026aa5100f05a8640406bc2940461c84218888d1ba406003c9604c009e9a18061172981019c9522848090072d4ca060241253dde3074a880b3d13262600f8529898046ec0404866842662441a93b054895309d49d02a310a93a0e14422527401309067309b382b01bbe80c09018fd0d40481227a0958a09e824058a0061e1d100873a8370e604991390042e04813fb03880a27f6e201f25e86ca05b182d282606d040407ad87c6cc09ae91825498090202433421330c70d49d5ae85c10796319bc7202a493a8fa05432451f42d31a6ca07f0ab2d301e610f5414ed678949190094b21e646400c3a253ec510540493b3af96b4819d0f6aa6ca0a5ac5d5a381d2108a41492f073416dd0b5322428150c4090207233471826087152c334081e0c7838a95cc255015138c4aa0a0eb0f32af4801843a2d935ad60151affb2a555500c200a2312228054ec000dec26f4e3580738bc5b5c1bd89d760063912229c4c4cda0130b128911402a764de6f64e35807855496b2001e51560000c4ce9c46800003dacd73050e160811440ef907fc18b064520240500c80000361fa078152a47289540542e212a83d319d44c03540a88738211153c800a8620032c1018d4010c94c504f340127001c145008215bc187071440a110c9c3bb065340240801403200361fa068152837209540c763801c452040190e01c00f0405408010ee5502015a00509282372000d00ce09653971521430226bd121910026f75e203002651963810089b8c24d055842043b92132101aa08120282c012e89f156b9979220983a2046832b8602f856c80f4050211602d40301d18c2900340e8394620c0c1b6482824ae3093415610813062c12406b18808ca20481002900012e8ce156b9c8a00e0078282a0600838e164867c0052a5043b205200681e40daab61c1002be66890904911c8922a1c11c3238502554e49014e821000d87000803152c81c130ea2048100282c0133c5587b02c890e8e04092d81c01402870fc1064702188547d02a63378e4054660f1c81ca9b45204010c0e)
    bad (stage31 bad) (Or.inl rfl) (by decide +kernel)

def mask33 : ℕ := mask32 ||| (0x3a00460004c00000000000140000000010000080250220100010000104a005 <<< 1436)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage33 {n : ℕ} (bad : Failure n) : Valid n mask33 :=
  batch_sound (book := book) (q := 144) (k := 27)
    (data := 0x631a052f02a193f80e054921f01c0a984de1f83a0c972a5b268100148068020d4481c11490182029b485a0a0530d41a890382b5d8c0a0a6c5a12280b3e80182808da8810ca85c364405f908541808cf0cd8506cbc2aac1c1245be1a9aa70503031a39c08410020a41294023814021282a5af050c210053710240803c197ac7d4e8c76bc9da101c26214604c0f21eb804013288b6802008021291021cc5b06e8485280dba0548a02e83c060a0386a204b22826071825f42a24180aa67900120703a8150c10e6cb3c58506caabc2c1c14aba40066f870693401ffc302112aab4a0b721024081c8197ac7d63e3331daf4a2c50860b8026934080172e54b62d0e40aa2d1a1c842a9210102a68401b060d083a40ca4c940315efcfa700a7d132451200ed458b21c804b109a104c1eb7a70382dd231c600046e18000066c00460ca8efd40601c000b534c07a9821c11bcc8800a3891822d41860762150240808c0f12c790b59c87a32a160a0f1d9ec082a5c01bc9a040051700372681000c5ca8a49a040012020830620bfe803a0f02858e02683f0070c0824313426e0519f8e0a1006f106c380207c084041a10e1dffb040066681012ce20400a258c8691561ec6118c8812020830620a2682370604536e116518281102858e02683f0070c072430a405903788b6ec90403917769678120866aed831887481da1224a098ddc68294597583fe38967750098510240512c64348ab8c22f8ba44c814b953881407094341827331a0a07fc581809923a0a021d941f90638811824b0175a018873d382a8ea28cc5002db3272282b09a390c0482b41110286f58c2826fa06075630240801d2e1e41f3e9cf812c21208ba0654826501c18f8b04149ac0301e174780c0854d60902008ecb16259ec720286d3a8fa0d246302fa880f05a8640406bc2940492d3662fc700c2e3e141084830c3839600055c908ac0a42be000c068454031040145b2f2c060211af6e580e029bfe028058a558b08c0793c4ac30108e5c6ca04e310185d4090140f191658b4b88b2040b09e4157050c80360785280900b024a0099b380c92826c24e0130208630109e998248029f9e2021c26024a0c26052009b343d637841202e60ca360401c9d040bac5b38301a0c4090140f1902d8b5768b20518e8b0f1090424050b101074407967a0428159e850a0359e70c20018d850a043355c8009038100e880efcce8c0602b15020e4d98141a035a602622449018dc20452a901932d824140b381214134b0048fcc09792554251382216a6ca0a86102407090324242007d8624a2ba14082c730301c840c1323741907021dd638c0f1871c84680189fa92a8afa404fbf550ea8042b971839017f1a48c60112e607882a00b8fe74503acb61608231a0f681318812040bc663e42c45514c0a139b2898162d042f4b9aa032bbb425a32a2805b0062254914008f569e760002a31608597e8013f444d2002b003ce888c400ededa1001e60332810b2201b044702cfe9e490137792401b251a07679abf4f30a077ec1ad94424127434206ae0806e483320802ec4048102a8bcf90b22c45113c8943388e1f0581d6d21184000041eea8c35d4833ac02302829fddf0480d7110124490c0f500af6c3830105f040518e030466800062bea208b025038e1740060f0248242b40c2b2838093006c1ae800d38b9410941374164030002fc68b1999036180002f330652121207ccc349a01818980d286a048102b0462a998f90b0f8c4d4254c2090200ca984120400eb241016f7750505150769c181f937705054b7d24901678a9e501d9e1ea941134dc4010c54c18c19740a402ee6e03639302762200360be802a30ea00c0d7100148d8409668000c13cc05a94a341f749c805a1f193280d194c8017260240815823154cc16225891f1a136062c1c9a790880a0a9540a140800a41033c603618010024aefcc0974e5c842821c9b4a0c0483a43180dae6208ce087281180ca1460345fdc01902a24167280d00f9922808aa0808a6568222051c82b10a28051fa8d9412ce204810118eab00f20fa7f11c8bc542d94048ac40f460f1826015040043ab05d8214001b382dc804092825c86089f882f500dc3958693821195fc809d0089d7c0d300995944480f1f1120051488c802dd21818d1409020231d40358079620f0918549b34144481942f42d0e0872fb733301b746f54c0571b8c5f083806e30fca0e02a2a2f98301be15a0a0213c95f0438db482f376068b11d404b18f974841d501aac1b078af940786f40c3330349a8a88c0337022128066bd8803256024231d4034b8134fe228172132a3c424f0fc0a9441e03815408fc0706092a090a3d01c018aa733995ae027e1c6ece4480d951379be120431310e2206b37601c66c07c8900613e61c2ed084838aceca0edc14060cec0b074ead4601032d1ad9a120657c6de5b717a482ee796616900727811808e14602453749b282d1df880698d3d22811b040421302024334283307f885c508d130a0c398d4282287a0c80e46852005039000258d33082a0061c542017a704bc5dfafe1c10af412f9450504be01450401a90c0874091972601259990043413648127040822431809302218061e6a041bbcd9412eac04810120941085029c351048b260d99e1f04a6b06a440542a4f3301d010a952d8440801500d8ae313802300264b88f5480ce42a0606ac210023a46120192228e12819700088ea3c12280d5842002311d24123024816329101f99bc4049af8c6ad8181c371a050423619c832c8f304bf1c155618019ce04000c4001bfdb1a30160799a1494d4c0480c473700c0743203c4b27c390dd3d7adae87a448e5106009803181f9c022a282124a728c0c07717e603015834c3c8030d50d8af4012bedcaf09d0094a1181e4caa527ca046277e9b380680926c24e080260863025e9ea0d3ec10093e807e90401a9140c80dd221824d4809020620dd3e31d8e6de1d911e05318960888a50702c730e0043686c8e02c052f80a0c1826094bc1104a0f1992c2101e5116848083cba4333001214ea648152c84408036382855028101c079a48219005203f8000e163303002402851a40e072116c02101bdf56424381b8dc30a07460a400d01ae4281bcf20c0838c0912f4d84828673720c088a4260fdb04813ea82640e086450240801c560c8553a9b4816282854b211020010948a6480f2e99ccc01e8d039980e42850a934220401f1b9e48202813068c80641c5079dc360306a0e0c0c894d050382a04ddcd8180c6902f8cc1b980ac200b126027b0bcf180c870918160c6805b82db940bbb48162528017c80b529c0a70884e978f361c06def48501b208100282c000ff0d8fce28165000ac2204004941205188fa08c4ca9acba04048754101aceb66a070200d14e9aa82400d020b407042b99b406bd172804be3038b4d8a0435b9026cc3a414d3057b0e8012389a03add40008a478d409ec784b4007e12089ec784b5f84818c17b9ec0c00e1581a038227f2f4f12100b34b56503821d4407090321287a869af86604d078c804a064528169be460a6f09182900266b49812e655b2c033c9c6b02e2c83cd5ba40b1270751425ea06de93e329c130db90ed674704d17a391d200d09360488ba9056d92cf980279042f4d22e90700bf322ea00c267138d2705f1f0c092e40384819094520f41ac308f48a12213)
    bad (stage32 bad) (Or.inl rfl) (by decide +kernel)

def mask34 : ℕ := mark 11 55 0 mask33 0x1c00803004018010150020101b0020100300500f00801c0d80201c0140200c0260480481001e0300780c01203c0a00800e004070030100080201002001c010140160280d0190240040ee95

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage34 {n : ℕ} (bad : Failure n) : Valid n mask34 :=
  batch_sound (book := book) (q := 144) (k := 55)
    (data := 0x921f014000646e02801211284467a4060301f80031a01810c805803a083881b60e6a09803207478c1a35510a02f31faec1c1255bfda6ec182b08d018ff73b183962c131e91b8a0411b8c029320c217a241308204810028e4400c44246723c8812112822500076e71240503385d43803c08043201600e820e206d839a82600c81d1e3068d544280bcc7ebb07049424262d8055a815ea4ed80e4902c15d42aa60c162638007becac61d88b04c208120400a07900311092448f228e807c01245a0401c9f5b22c06ca000435a2deb42013868e8403862021c81ce07740e6001810d4ab0043284600046e904b193726d75e9c00068c36d0de4000042f2430e172280f3485ba36603510490125d1ac79085b2a017e90c079a01389a124047c28c0902a0480e191483d0412330ce1c8852ba3c5100a07278a20c3ca28909010e0f8d0a8a41f010092c8ba040816050e410d4f95359845601e37328b4074123b1600781c0a2d030f3ba145a01e172a8b4074521b16019cccf84329ac4b0bb08201d46062a75152828f06515cc181b703700818210de060633c1a3bf302d6693a4c043bc1c6c7a0a0265541c1e86ca0b7fd0c003de120a047400a9484a1007928102408158b2670d2800d191644a8c45a04012169f0e85298060567c49d4223e80b1f00011681002a7c10ed121c8081c9c45d01a454483e048227cb13c9a3900f37814f602c1f3e8e40c4678019c32040109e04c01707044140108123bed8381538444a2412094304c289d014a03506e0b030286c140a02500398182ba8006ee180caadf151e9c90485806109805a6164014388120402ccf0509784c9824922a9db9906000039e7ff21c0c40f4a0140703b02a0a0085800233af69c0f2d850060c08c75c181848260c602063a8673818f61041e4e04a218e164ba5011d6d0e2c198a30120180a84c0a60ab200860c090201667828329944c2050a95c3204010c9e26232aa44058927b32407865028e80f3c9451d05446920a3a0c1a7800ac32040019e00371a8100787409a4821881c1d04813780e06274018c6a0400b1d06753f99802874004c6a040031d005d1a81000274281c3a2b0229c0271129640727121fcfa7d0131c04112c80e02872265060211b6828151153c8000396e40f6c20003b97f81412680081005b8a450055a101d972a0805125bc1870814406110e50fb61ad9481d773d44c094360240801c3f00d74004c26c24411dc722180f2189c39062a2f40810041670a9d4da040022aa349900417469540088a0d2641c90cd80199b4080343600366d0200a0d96308b4c909381802bb880d8001901313400e0106cc8a0120214e60401539c8a120240d487328180904122aaa4901dfd230266097b6b12400031fed00700000445a4f03ac10f09d69e602924425938ea2a808b2be01ba8aa03870044703da4ac008230201786a02c1b012118f21c93a6099322409618974c905061fff1013ac481414153ac4d05043c60a2810812045e032c700093940a22f01963a4e5019732580037a3748001946206f1e80593acf27980f0604813fb03880a27f6e201b25e86ca05b182d282606d040409d5224804e3101d05409020231e41f4489d304c95f22ab150511e9920c326c99c4aa11815049b408020d36545267090011040e10820f14a2c24040436143e1d1580f4d05358243d002c23b3788011a6882013be20803446c32cb1500c04fa47403014db346c7230e03751548c380f065c54a0800ea233021f68424807825181b16086ca06e04f2018d4808014160083d1fe4390a05013005c101102549b3b2a381f9311091900746d092009e1460651c83b2a81381ceeaaca01a03a1ae5d4020095d4f8e087882188930248694806218c5b280586bc80615302005058020f47f909b68142934744e170580a9fd120401109aa8f1bb33017b0949eabf5407298e525fb9f501c5805c25fc86d8036c655276d1402d62e41e70554030cb4af35383cd1bd4a0325a5641202495e04a033c110fe87115025801c5896d206232a6979d96cc96008702265b10d40787056874094821c228781d00761402005330b322582905c721bb689b1005860606b440220b50c8080d78528091a68bf546c9bb51a0058803c0ff9c5821017c9ca0833a1811865e43c493ab29049c081b0a6ae6d5bc1e702050aec5aad0041a6c393011ac151a42ce0b09051373804492324a03a44c928149cc08014471905e2948990206345030a0e63c14281faf7a150c00f1c1c281d1e103c4155997920c007a406440601a0000397d0100687341c0670534cc12d05401f22474a09132f242b301d73243959001f0276a030343ff700c0687202408014471905e0b8898fe45ca8a4520281520a2408021e391d8620e3468a95d1204002048dc3f00a013a964084326879dc660301764e3140fe6d440214ff0c19482badf9798ca524134792c860468ec74a212019d6c258604212de0c3838a2057c817ce8f361c179af485031a880a019001c0011f1231ec0953b95c060440b341cf61d088020d143d9b4ee097470263025bd136c05f14069c0004c0804408006c828090827c60a52aac57302603e1fbb00e02ed145540402079a308066410158d902d830282bc17030282eac84340c07ca0161281d09ac80545c8667cfc402f9f2550c08dc8a9b28061a4605621020241c82d07c4540a3c8ae3b842c50999c3216816398bc7206003400f645020118c953f91c5602a4f3b8ac10a62005000a83f303d183c608605405c770ffa8e0070599c338184da204c0e09748ed50380e15ccb5d8151e88180012e83061989705408018ec548a3285cd600b6e5a5b173500e2350a2c08c5208eba058bb400864a4089a0330d80d01fa8aa844158219d009158471540b0da3a8e604aa2cee2a823a11902c1e0146097851822005488cc0605919280954f706cc02ae200f3025c68797ee0c0a0e5fa830162304ac2f10a3421c1c590a90c08778181c49809020070c8478e0468de363fa84a88c8a0401191900332281004464209d060300d990045228100326401f48a04002992a8b1e8641079864040ca42940703829e501077059180e81c8016bd3a0500148cda05031820e25e9c1042df7a7c295988ac024a42d90aaa39b01192b45cb67043b4d3cce3a4073018c34860409e35e181042dc6726061aa99002e8a04810028ba2394884a8aee48a150c8f40702a493680e0c846001c4620401c1804792a80e03c6011347a5901f1da1c6500481428140880a6000149a0401d97003f268100745c29cc026b00f3598c3d008150a8960854c611358009033087b6302261c8806103b37652396501fa8d364c900626741c281b17070a05749ba076523965011afd364c90069c941c28056f070a057c8f803283f3ec08a075ad8092839d07532020051911c8d4a58d1c4a8cc826b03b8e97)
    bad (stage33 bad) (Or.inl rfl) (by decide +kernel)

def mask35 : ℕ := mark 9 106 0 mask34 0x280302820040505030040906844140301804060c0784c0a060a83812020580c10050082c68592605048030a008480908824440b410b41120060800e1c2808804152a948161b1206c1c1905864160a1204c242510858303407810040b0984026010e8a8424b120240c0f050240a202c8340e38008601811

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage35 {n : ℕ} (bad : Failure n) : Valid n mask35 :=
  batch_sound (book := book) (q := 144) (k := 106)
    (data := 0x53b82c10011000096710200950050689c3f0081532896083a7c21e486120061e00391980a03c52810c4001a4c60283841d006140810078700065020400c1c00134081002a706854de028009c00353681008e6c01f4da040119b106b008e40346c0004da040049b00190380a040c281200001246e0283801b00114481004c6801cd120400d9a0053188100526010e49a1880f1c92c2404442e00b64d0200f0b80399740803c2614be131580c09803d974080102614062d1580249830b9949f03524007a650200b48843b9ec0600b22010a650200248800c8840803c2014f6091580bc780378a4080251c283e4b28c068700389d4080471a00527502008c682268a4070081a007a61020108605238947202a0b308100452300214c20400f0c0a370e8ac00a30019cfa040210b006b3e8100702c008cfa0400a0b00813e8100022ca80c720402b128563802371400f239020048502408fc07039123cee0d3d8098a4ea168163b8740f06231200e22502002c4801f9040801f100042410200404131c9f42d00e63079c8058c6031c818304150d8fc5602a7b378ac0a84a573601c2840026a34080470e00f68d0200d038045a34080240e14626f0fc0122d021c8208870033468100201c79bc9a7b0160f8d47202c4f2181e0c7618011cf2040088600391980a03c52810c4001a4c602839c0500832881006a1000eca20400884002928810010100074a20400104025b0781c0760c01447a04018830871308480500c01f47a0401183003d1e8100060c018c2a0401d01000d0a81005a045034c6570130104491280e06c00b1dc7a390160b95472008293a8140c6a00299c260800e800a731a8ac07a8c0901041031010e41029c70200237480008daa6640e08afc18c82901640b74946ca0a49b92281c7d82613cc097cfc909e401ed813bb43810bd809a6df6165401a51408014640083d35930305ff91024041040c4043907503ac004523c6a00f13da5a003f09040f13da5afc240e641480b205c09f429070205776818109ec14f60600a8740d01c112f9fa78908025d9ab281c10c2a0400a320041ea6129ca502654e21d02008a51840ca0501000312d80a00002730141c9918145884390214614d21f0fc010c4ba59020ca32a5d4680a007303010962681804873bc05050d29e01806ce180be00028f00194ef31405e00439db4382149f48c00ecce00c8d8ccf7f480a55800a1fdbb5609970f9cb360006ed30000dd0a2b8c0985a005842138214c860352488f633829481684c052140180534d8d484f46311d94644a8b4ba02831502874080217470dce44041635100e82343650422449008a1c814a0258310a842bf1e9c1a1cb67a600f9407f88ab0a81b4d38cb968043a942a494069911a0670451874901a197865042298120408e3133c2332e77409503874080212460472710c40211803e9a4080444414e62f15810911341835220084309a240a46a550a018e5115029a40802a792480e0a322020e8802c11a51568803aca16bc1c153b6548a506d92ac9402244afbd0a1acb8d00912bef42860002cb8d031c8000384ac9d12c150681e852e0a6c80002a6309c16a0132c43c05023d0d08071343010e15b214024e028d940020c868b4c09571602408090cd2905c07d19515a8a126851ca120e45888010cd20400da22a173481000862270fc231420808b3745030166b900914180f10a803a99040173d0a612422a03d04022c10019a81c0a6381ba19a011b377c001b024029880dfe0c0a449a30281140055f7f118c801b494d8004150091e9751743821b8c640b4e0c9f90f281284809020070fd9e23cf34bcc549285084510f3b85451000770db5c03832459401ca844d204000068c41f021a8739b5c0e1c88014cd204005a2004b198e40501a151f42341130a0e708d4281d7050c80360785280930e833004e0a93182c700550112f5eb44350014c00d21efdc92001568eb800064ea049bacdcb18bf1c028d8f850441b8c0c4383c3129546c2405399802d17a4020a0812404ba988120288e322cb1685d162c922e08d26b0c410291003d9a4080074400a25502010d08f3283ccc004034293205856814881ca83caa04011a2100552a8100428401bcaa0400e210a610493a014a2192740090cc1518238f856848e0fedc4201157f5a00033e1c480700a2b6d180e88256402220b4900f915bc5011b7446db6a1a014f33c0bdc9ea0353ccf193c5ea80c3d356d8fc904c4b6593c8a9144301696db2cd360a04b0e895c7442400bfd3bf608049908122f1985b18e1ac9eb5c9d22593d8406bac0321b303955b004605a8049862080484814fc023302240a7e8cc05125015ebd402449c4fcc097233a6a563036ad4958c024107fb41a7481c6f73646900936474f887237500f835b21ce09bee4892817693c805641022383323731ca50d56b936449c5908f218ad120382b108720810e61f4480118412648150a954080360142002e710200ed000029c408032403c625d09022650607ce4041000010ca6a940402522164608072091010700b9202a16199048066645200581e06ca06250806ca083813590150e56af220505f5320020300580c7d3418129548057f90048301d40a860a858e3216282f9d90b0c0b7f741e28156dc011240e070130a901570c60481012046078443c85b2603f25d895188e424044304054920d01c0275da376e1207a66780dcb0501a9f3243c99004cf522a5f5be580e30fc1511ce05ed03196340117a5002c681d4079841235a40195e49fb2d95a920911f22d09f78712701e1a2a442d005bd80da32903616f500a0bf05d4154d0c44149840902007158184124a66a04a9e47a038395229c40802224010563911c011e51618820d2000373e8e40550e233d80a95c1a4f83823985439041540542271020078f48e6600520d96a4050004ddc365004f278c10862d804207e48373a82140a43498e4402220893859603056822203a1ddbb8d88039bfda41812aec048100299a10a386616ce2488f0685ccc07214400876690280e5106009803181f9c022a28256eb085c19e2aab0805718da83015a5d496360120331e85803828d3970a641e968ecdad4b60180f22640b80402929695a9766b60180f201533804029530ccc06188090200f18837250c719db7926850291c9e7b0204a0)
    bad (stage34 bad) (Or.inl rfl) (by decide +kernel)

def mask36 : ℕ := mark 8 58 0 mask35 0xc115722d3f091b680c13055e06421439191c081633200f1e2412180b0c3c7153181c655d150c0c011a1bc02d0a290c160f146b0110132b032453

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage36 {n : ℕ} (bad : Failure n) : Valid n mask36 :=
  batch_sound (book := book) (q := 144) (k := 58)
    (data := 0x24041070c4184d046e0c08a6dc22ca305022050b1c04d07e00e180a468a18053f4201814555940014440200c0a1b28261fef023026b281e85bc41b0e00be0420150c40901c328e0208de3661a66912a8316810043c42410901020f800e8d4080113a54528102002901fc1a902a4400e96e078504218b601081af5960a3c3628139cc2bc90804aba0e03381282c43ab9c1fa81f450420b44939408200c75ea2707100b4e6c30212ccef53e4cf3160287391aba885025d8409020070c8e31e500461c5915c470bcaa0089e836b8188b0e00069140802d326262028a1020000eab68180d1003e9b000a2a01236e00138939ef3cb0401ea64439c14a0081b40091250562a0488099fe93a48381d0ef921310c01ad8dc4300db09048096ab42282257f0a08820359000aba3010fda98c80da910189c4090200634c642710c3f0c991284b1e5026480f3ca1d1d05742a9202c87bc8093c01581013c8005b40c09b200f790097040d480081b40091250562a0488099fe93a4838214c2b08f029b2823304600d980a0332304b97aa3001b649c0340363710c03682120900d4800d98cc079893a483f381aba9054c03851024080180534c642450c3262aa189910307c148028da91810f03ec40200f644801a89f19509301e608d83ce0a85aa14393809c6584cc04760ac28340489283f30ae99f3a483825688d26ca081649202908c66ca0001b20c080039e01c0809015991822848c0902006014d3192652450c04684a0a4b21982323970059268100825c094d061c82396002b4281008454b0bc9e3900f1787cf602a834291005446252200a8c4038451812b100212c3e88483b2f504be0003b1160a5627a32825c490a662c00ab51201642f8022f0e4028c70385554ec20333040770c1d508233418f0854c3330564102408158722c82d3600a0a664a156292a50c2394740784cda8902132ea2cf402a2d428100610e60d4481834a81429d4b20052a004e110200dca0028844080042854765d0201c52060ae4d006ebd38187654a002d0804b3c60a281abac0c0ea103026202b86a00501442412ec22683210838f1ba4079800d334c0e099a1816108704c4101da144c0976202407090323347a98d1898a448818c92638151d97408021e6911848008ce1314411cb09801a994080412258d63d1c80aa3cb6440504e2551812076ea8c703c1a531010ab44403b07205280960a434044c5ce480500a9b2f9c088c0067560633ac014044f454aefac0f1f905b5e46e176ad0500676f7f3a41142d8e26607138c99402ec604810238c42312863cc30254be2b22014b0ec46078315114a15159b00541a2102008a82cce2b0150b89c550384d2b8a608e6c41f052480975c00641b382c108812cbce505a6053d928259c0e8d0c888c222900dfd63f0e3a41230dce41a423eec030d3a9a42fea81506ec81c60544e2c850150179db6301582f8609651e0252282cc012f0c07e4f9182942052410240812d601e41f3cd3f98057a100152083e110499654480106726d1812717d05a605953a8259c0c9032932500c57bf3e9c03981a2f9bcc900c1e283872012a4008ded69418132d009cc0a9b04355fd38e582739030d34847dd803a8c37485fd5021c87046f322025c6c937a001442800144b22025484c090204b580793cd3f15e5f226858a9441a0401068f0011148100043810548a038190d0a411386200c4a4546c10a98cea04010b0d1e732da2401826754bc10204c9e8901d20d600b4201ac01414200000900c6e2301d855b091240a9027c164c4d03840d508421c01272024281d0025e404c7bac100aec40480a118c89707a470c61748a9098165e036411659127b1741a48c605f510160b50c8080d7852808c30476d0a6d209904ab2bed07580d3f21b307752036133e9b0003baa00003ff89a8845f50261c5e19d7e03d0050bf901938075ce56405500b26758073815ed282aecc00f521e79d401684914ca061a85328098d00901c326890e9765c96e5a91a9c9181ded180b4e01c3fcb202095148043d7a102a8e128a0319ee12344402ea82fb0c08171b90bf163e7500f2ac8ae4e071043e79a66a5580245a940036b132160ce0092ff0602a1f94f6e1220ea80a08bf9c603b8594cd746c281a754f690702c3101203b445798c6a4b2d740b95268e408022c143c46230e40c4c40005c22cdbd3815be9602d18130088180200280a60e421586baea3241c1f670a006cc0934082900eca018036037b2e3486039bb6100ce48048100380c698f409a3f2c488f4194c3907171410ee1701802c505188e49d00a212493a0048660a8c119e6f10507ffac414068cde132e6703f285eb99c061add0c6366900c24460d6aa404edd11b6da868053ccf02f727a80cab339054702cc10c070caaa412602686901980732196e01e6901fdd96511c0ea42048bc5718e3f86b2bad702e8c2715088b42a0302cfc780a05602c120dc60355ec0c35204802c04e80c08471343b600029829c80164000f90539006168635430209c403624c05900d83301a5155d081b1209970c2021d44090200704047030fe95a04782c2a238215029940702a350280e054d6750c81d0e82800e814080110a549a050200090104203107f341fb8301cd07ea0c0681406d923000fce04a80ea90146a81480b20950b9040499fd9281c130aa85970152180f0f03049388120400a258c8d11a455ab031d0902851e7f3880c0541e893d8001fce2390151f99c9f07437083442690140a021544944080047f11b5c1f29830798b06c8069fb0074d8382e5e30514119e103c40a410f938755c8000f30580039ed7e41817302fb6b6400f706f80799c1690004ca19e402e320a0d840111c101229898ecc03680677e3f3808275f9a4e0a6201d528141950af0017a48273098002bef4482e25d40902007090323352d1e41f57dc5b15c072bcaa0c42810007cb20401c8208513a8480700809061df020166f6f40c074c16bf7f0318501bb9b90421006905a272815c00e1e640e00a802505b78200e8a6f2f6c0502d9c30140f18385606028338100c3e370d48bd30f0c0228cc78364142c0d731e951b08035b6324180ca640481008064579d52a38953894424041e7116848085008019cb20400a82ad60c2026cfdc0a0e0513935054380dbfa0a0c05485431833e14607d19a3f2809f8548071654c9182389578a024a19183b10675543020027140a3748000e005417728043c3c0c084a60400e190f4959445706b021486250c810c8080448540802f0200821502002c08a158743d039420016190200ecf002c9b4080353620a63d1c80b0d8c1aa342d01136004a450200e4c86159dc4701a3200da45020054c81359e4b20332c01125d02007498035924080472400464902008c905478945601124b4268331c02804d24e805288649d07362200b22502011c481208545f02c12b0128b1940444ac36a0c650290c08127d0c4078e40612022205)
    bad (stage35 bad) (Or.inl rfl) (by decide +kernel)

def mask37 : ℕ := mark 8 61 0 mask36 0x524404330f303c122130691b69352f22321c0e47a4032209081a09030f0b072e5da63f5e2336610405370f1d1925393cba35080b0e020f013203062608

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage37 {n : ℕ} (bad : Failure n) : Valid n mask37 :=
  batch_sound (book := book) (q := 144) (k := 61)
    (data := 0x1e7943848054f21b0900119cfb15831019066b0623347cd60e881808a9d4b204015319d40d02a450295a05406450341ca92c662b0153d80c56062040408822f01c1040832d9f43d004c14903dd01e90a034708181d0c0700740f1946f80c06f43e0281887752df6c011d40cb9056c0474805cda26d8c00e56065a2b7e05f481e3c371924c07e9a44930126d7fc19b1003ab9e1483821cd409020051902d4bc639e204a8ccf20502153a8540802a7f2f8e404547e7927c1d0c40801893c050004b228e4014da091f40090c1f164282f7744380288800a940004c5cf07b3180a9402c01d041c40db07350240e3039b7b64a23826c189802001e628054a00016bf39bd8b054a0260970130201a7124a4a08b5465e4dba229c4700a942d7e737b160a9210240801472201012109180a77a10240a4a5d95a2120b227c5b68402d0a465697a2120b20b53f68402c9df290a02f41d4d9b45c579900f57500be8a380300462038000d807525051c80004c14439c1136646203a428c10a0486e1840c09b870301a60e490130863041308120400a391008090848b31014ed62048546a81004cac6a06023754f8100f75604020e206d841a89a0c800000799c7f3e90345310011b8015aa412ce800ef1e714240f9b081d7a70513901249409f04bc50362054900702c3031a08120400a2390031202424053ad0bc00309fc0507220254b67d1580a8ac3a2b015308cc0e06048304978054a66f4480aa0c7e89057840dd340082a270672f006bc39c1241883e45840006a8809254dc3db00118140881785b8c381909015281118de80483201d4f3a012053245c5aec4009929e5bb10029dfb2389c2d95037ec8e2700016ca8086603959415387eed2081e6a04a34b2b028a4128e604810080da361785a4e911ce742c884204a89c020401619875220042b0294a014b6356b8078cc561c862e1472103004e3000a0000a280000bb801caae4d82414e80a8300210889828a280000346e227ad105015e6cb800d8e0a8215fc22744738a10025acd8300012e016cb01678a23d700114d40ad425de49520502570d69d86ce0c00cf71c484828e30e3b145007926d71cd8482860c090200605815051959ca71506861c8dc0150a80408004271b94a0542e272940e60603908182646f2280e021513afaa44915560115c221447b540567ec7c09005df60052b328750272580796c5429a4e480452e667282249348067dcddb15301aadf08027e81932822694c80481302408178cc350e01453c9c244a91cae52830a6b4b4981418b2403c14880de79e7ebc801b49e72024f01c806c99231c380851930df874e080caef6780915812122d90245b5560d40b657ec8e500da030246bbd9e1609d0ff4a570480cb6d842a9fd20d689f6d538225d40902052294e06ba6f1466e91722e0054a62b1580a88cb62b0150e9ec550002b438b203c0a452e80cb84480f10d85530092e8e8030e03d780c280d4c2246007e1f69301b49d9ba786c140559ce38904014c43d05740f8100e782b020161944016ec4fa9038348159e60c6c1c19606681d9b2821e1cd7a33d2078240241008c0f9b45821e6c81747080000b281020080e14419d4ee02a131a8e4054e62b03c1878c42a120215219340802302e3cf23f090188ccd7358021b90e66004150693a0e54f21b09011030a021e954070322604d6590e40a49b0099d66a02817109540500e112a81c799d16030221922a833a81005506750c809a2c2e3d01532994070622a4938c5605432418ac0a984a24e8385408c49d01e8d2095c0c8343401144a0400c8902413786208c1cb1e4961182b0e98e53032c312e8460a002758b80cca21c4a55014239d4aa0633025482213580a9c5026b00f108b4b8062a71078620800426f01402804c26b039b212a8938810059025908c078b426660144186de601e5d219980e641080a9dc5a0401506894070283118a8a054226f3140a9c41e6282951e95407072023e00ee190200a4f02399f4bc00c6d28cd20818262d4bc1104e954287c0702a252780e0503a679a00a0f50f340001682cc5077045302872080a7001e48a0401f99003b048100465801bd120b015279047201e6f209ec0540e811881cca8dc2204010794561d04ca60ac9a3394c0a0ed1a5503963c80c23032c310a8460a002758b80a0841a4c81405974aa07322126546e650201391cf231011e110077148100223820bcee3a8051ca2c9d01e23238720e76282a04624e80f2e8a4ae02a4938c56054324f9980a984a24e83b050a94c5304221214a26d4200a8849a12016198e420042a3b46810014165d10c0d87884e2120204072a0b3c810014c2751880a85c622b0150b81c7b0003b048160a642e18796cca1e806099452f0400473582c054be3d20008a8d4460283154796408024104000e4102006c40007934080222e341a8501401c98b3f9c40a029247ce2590cc179b476b38213902a7107862054226f0c4029851e6d8305139f432041e1238724724408c2800ea240802c3410227d090040c84209050101e891f86203c520f0c41cd8c00048c408004300042490201189042c99c24034245cb28b08c08891738804230041800e27d0200a4580129040802a1000628d0200b43842c87c240340020a60d1c80f1195089a408060c20980b6d28090781e404c062061c80c4dd7bf1c120320190a2704e32a3005e9c10c43411bf186040a921002e03cec5026e48c13110159e1e6804040dec807236006ca098310dc1b30188c43ca075340240801c47580793526714644a9043a03815089f407072324400a6550200c90951e90c05004052b9220541a1301418a8bce2040123a000113881007081c52060ae4d006ebd38187654a002d0804b3c60a281abac0c0ea103026202b86a00501442412ec22683210838f1ba4079800d334c0e099a1816108704c4101da144c0976202407090323347a98d1898a44a82c5a040115058b408020631298e04086e4314407824a6120238a1f)
    bad (stage36 bad) (Or.inl rfl) (by decide +kernel)

def mask38 : ℕ := mark 8 20 0 mask37 0xd092a03084c651703220e5d01141115050d04a0

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage38 {n : ℕ} (bad : Failure n) : Valid n mask38 :=
  batch_sound (book := book) (q := 144) (k := 20)
    (data := 0x5512750c40a9e4fe120151d9f48504400093d80a000d2030141c3048c648c007830220600806e04e840949caa956182418b3e21f940903e971af981c104b60e40703a86a0328110209982c0a0120400a0b038135264b4096268ec0502a053e880014ba45a48063246003c18110300403702741c4a9e3b4b324120fba553ec60482264908cdfd44160fc2f1b4e736058214350194088104cc15c5009020050581c09896a4605cb1f4d60283223881e0d38998050ee87294078f4fe29831f0802310686202820002506a88151988d220ae596c2300a29a9dd29005041e9200091aa2b7092078c16e6e1b382006411b0b520875f02898bd481088c11b0fd2085413403d0a2182033ee026438262080ed0a26043a9012029009107aa891cccc0bc3bc0c0e3ca1a0604062041c807a06c83d7e0286a27f45a6028b330c980ca10d072606010a8429c070e27bf48605e2ce633c201171536403329491412c4a04810029001e8381b50298489b32580c1c00a033c8700642220b19c0a39040380d6980d36d496604e4aa0c0a280b62ca0c00e80b1802847139c0a32e3c00e8703a8cb8f3a1c0a861a3040c9c125100e1aa2046e18b2289c143ee3650425a0b5d318139bad4c601ce6e9969806ce9e404309010310727998e0986a4ed2122586e351c8182440f3a8144b004c279c2860a9e7a18259cda0a8c0dd60e20061dc9b60a0dbab0202922a36ca02727e4281d0c3d050078181564001bd40e08865100de84c4027c1cd9ec880d5c101485809020070fc79204f3a3e8ea36850a88cb24082a09814d502a53449020e855127701c0a8a42e038302872a67028100546239090018ccf610020f1897424042300a548a050200a9ecba2b005228a4ad02a4b018200c43214018c0a0400b050061288100781029e41e5180232a2c61040689138f00141a5728c110b82428c7e559c0b4d0ab400156240745808d90c0960678434b053458272eda86f100970a8037054caa00d794820000fd356b04635e23b18129f04f002703f5809004a71d9512505fb9387980d7c10f6f6080251fe0590200e97ced88760802500aff90200ef42c2486015b26100a64204846b00f28914a925174648c28c007e559c0a60181698670406761e6f2582812dc54125042b507940af1a6f4400e00e0618140bb180e0001047053f400e080626c86c20375b950a07538eca89282fdc9c3cc08be087b7b040128ff02c810094be76c43b040128057fc810097a16124300ad930806321024235807910d1294ca54928ba1200053a83e043c56690e40796c721c838c833e343200792a14a0104f71a5ef4013600e7ec1ec806440035d8669003858991c7262ee076020f06cfcc067279e45e34483a31ab8deb1203878f029b2808e7268b4e0107d312d4d4030d8ab9bce08534a1c64c934808f61e8c4e06d406c64e014827761eaace064720200709005290d6a2a89812a612ad100546285a20141302c28206201a4da83021382069ad1e420101049086204fc0ad08067a51014dd41e060a56091812e041e404c5a03d3a05050180da85028d8412c291c87e60451a4a940f249680a2704c52004b63005028a9b2826a0840902007090050c8801e8d6a1e8479841a120153c8c4a40462a553c80e0550a1901c18601950d8f408004c071706030781828c5730606814000cd44c025c02601b2825d1a0810a6f0305201cc0c101fad706028f3a6d2a6a01e3801fc9400057ffe001f870009ce020a140e735e34bb486061c966141296ca304a222900842c0481012042662a063d0c8c455421480fe00007f2e9b8d824049203901410a843a545dc0805aaf03310a302c135552640374089940827bd34630532900a7f0b66067eac071811fb83ba907e0d5a718da40f3a46724789090543a95981c0e96ca304a222900842c0481066842662a0d950b42488f0a93ccc070a407f0828029e64c020024c61a010070432d2e926891c0eba4a678704c9b4292980c14b23002428948051270a429f0500193008006893180401c10cc0c8fa40909029a6d4181c12e3ee05a7ae0903678cc6b5702814b56d8090762a02f89b209da00f286048101219a10998a8506d950542082e390d808c8101900a996380519100f8c1480129fe183290585b426d830229a302d6dc140769404d6f061c205103be41ff062c191480801403200000da81246048a8346e02817d040b5c94403c50a7900850c4022582041a80210d882001390e240706c38009a9c2140a56508c2819096f061c245104be41ff062c215c4080180500c80488000d891a0285464403e3052004a7f860ca41a01a0087c809c802a40143902090055b4ec42dc4025a50135bc187081440ef907fc18b074620200500c80488000d8919fe450785c7e0302053684469073b045452290140c224606f4f1825e30514118c022460099cea000e12012d2847386409032b8340618057c08400b903781535de62801720005119a15c6b0145d100000986ceac135090009ded1ba7980f0020097eceec02c1510682b18603e0521003ea1be80695a94c00e7980cb7a2414ae604810028463225c53cfc64c4d4255128901420c26060d08e1e600c02000350002a9d7212c0601d793dc600ec25c6300e0490c31c7483009e595e0c075441c067033ec3096e8402623c5bba100618af84f56484801afbc8a7241405b7825a283ecde88038720240819031178a70ba2a812991800000165508da42807cc004562465a1406d6405d1b06cc0bd02139478865805cd5805c38291e4026ada07e25e8658dc046c5701c1e234f205e5d80768de078e0345500ef143445d007a187c5281f28a8802154024080c45e29c2e895c5ca844b20401130200271782c0c906059f40789cee7b015158e4620732a7f2c81004420820250e1200a022a3b158ac0141e3b9e8007000a8530fea382b227028282157a586544e020381b2824807012c0d090170a400d01f2853f65ee3cc602d223dd144a216094414197059539a39543cc58251157fca212098360240801c560c855360eb9f244a97d173d00260a48004c7448503d60ea624812e02b8198e030414801a03db229c4c1e6a04c6c8c49812882832e0b8ccc0f61e690597849012e6c04810038ac190aa758b13dc8b853f86e7a060240cc21ed8c08987220251e103c4146691dc51100ba5d46c3025cd7f20608c992828152233dc511002f7546c3025c3d0364239e2aed8c0628804ca260766848c12ec420481003820190be758b13cc8b8802)
    bad (stage37 bad) (Or.inl rfl) (by decide +kernel)

def mask39 : ℕ := mark 10 24 0 mask38 0x14011200b034280b40305c0b0680b018040140c08409014130700700aad

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage39 {n : ℕ} (bad : Failure n) : Valid n mask39 :=
  batch_sound (book := book) (q := 144) (k := 24)
    (data := 0x28a4080441c00e6290200fc700448a40803e1c3d1e692a00e1744657021502934070288938b26050325164c111643f5b03b851685cae00a77439500082a013e81110f86973c86c230331a541675020010dc1a19042608009ca832005d88802c0881c0009cd9813c16cd4b4803f0aad900a3767ea603b1004f00d9800b66a4692d0a0389c6f6c683d976f83c0062c685d1be9ea0e0428551b309804e335c32b3b4b02f833bad51c0289ad7d548013b2010191485439a793655ac0a152a9b40702a850680e00096311e81cc8986edc17641809bc1caa07043150814701df86022c32835e1809bb87f907043a748c17cc6bc5029b87a02481b202a3d54061ee22a05ea7306d2da413cf88ac501be4f61406c84048102f08a2194a7c9975a48951aa250808224c483013794014380e04d003fc8dc3819d6e906079e41818d1b0d7c01b2801e4cf0a08450f404903640578cf610289d1d609957c8de2848279f1158a037c9ec280e108090205e114433e4cb62ab3912a0514a100a14ee8729402a1c0e52841b2eda429c02166ef3532900db26bc4b9c0f376ad25e69023892176e03701401546a00402a024088cf23013183c91657e2e280d70aba379b0a03c74e3292706281221425eab0903b37398c0974a302073048c39c1d191da50318a8102995c219f359196e2e8c3206db10a09c1175ce81450100106ddc050fe6030054205ac000561140d97000d9aa761f84008001a7f002ace00007e4807282a5094780a0b5800021f7bad1202400022ead9568a02486e8af41c162ea0005291ad14001703a0e587330080107099700050afd20070080009b6e38234010001a5b8e06cb8461055083275022047490435202901cc4346948242e5bd18e0b875024083cd2fac4c710ccaac0a5492afc1287334872083ce6690e40784c721c800032d7070e009025c0dbe0004d5d001807691c5db0e40181508e4ff3c0738199091208d001b1f3cd728009996804e3bf9e0ccd406235041e4ccb403c1dc1a44e01f04633f302042ef75478d4064a78280092a999602fc13c2334ccd606ed4a001879995801a4f05deccd406325020f30d8caab955492ad81532a1340872054e6210e416b0c018a62739482b02ad1ca0829118060a25525f7d520812795ea74028a6d00baec614070c00470840159142c61748e0a024ac6301e60b7054c0b30999a0002f520000d98527538254f400aac6ce080923201f9f80c807a74052816048088e0374bc36ab0ed4c2ab49285c29ccd21c8210c8c04271bb5c03c9a4f2b800e606082d5e82804886eaa04e0893a40163042011264802c6284016621ca143038d2028943da746f500d7a85cc815d20a2a398573805d315044127201101be144c081b11b2826288d318a08552181324e906b61001bb7f0281c858090205e331f0352aa382a9914047743b5c0c54ea6102008586150e9f4080048d3a80a048e2d68cc926382d018acc70142b289b203c06193b824e060f6c009b3e701120ecd000974f15028580c1b624c8a0120a67aaec202199d20a09c6b1880b46000894d080a971b920205cad5590a0be8327783825be38344c095209b282c8019a2a1b1819de188f30001e2ab0594aa12b663c280a623a4250322859011428040e4668c47218ed935c8c55153d88f19924ee0700432181e10e782c285c0e2b0110b2c0d1280a01512414180b0f4aa0283143a83457028252e8ae0145a15a981fa05720c069f4062cf04826fd458d76c120be6da58f6e5a06025d258a4809283181d0acc48049f0622820ca9390c80d7110042a5b538c0dd10b4280d496849cdccd2002f49be0a0c120fd000561d58580e71d0de50c0b1509928380dd1809018d31909c3f057a96a4912a053e8ae0ae82e2c182cba1e8141da34aa0687332b1001480fe071b06fa001202404600e76580705218b601081b874a2c61b240fe0698504ab85200681e2e52dc1820106a27820703157dcd1181c186c56f31609036d1f63694a01210c4043008a99d43825e1440902005190024bcd688ea3a8a85d044585198545600d161042510900205853384e6602a8706c56054ae239981a20c9b5083c4cc2901dd5b325008b0d0114049a3da028802bc36c581407da201214046800aecb14a2410e3cd18403320806ac8380ce02699825a0a803e448e941287d090e5077a02cd5e4bd68804de20abc1c10ce40400e12064251480fc315048b150c9e40702a6d3c864054f24901c1d1105151d8e408004c017050440c01008c01f0621c338805138223ae7040439406e22f13b01b48221a4b03ce0871ac069063240df061240240801c0638c25a7e9e81046b048f4043476451e80c88c50615a0c4701a1404802e0a08822dbbae690482805dc0bf0a0803db7d391848241758d4a0603b1c8a8d230c8482c10cc7e30f0a0a03adb9d9864d82801f7e414a08039f4f184803ba419c4a84384a6a00f27e2204a68feb0010ee8546bfea03c310120402c140a94e9a322c0963785416022a371c81004106a1712c105451505974320286b16cce050420da700a0c51b4e03a15089f40702a410e80e0c042879850e2f0151299c5302a85038a60e2d801e080a8175f0b04981cf488450332499244c30280791e6a407018bbed0d9000417db20348170608637a650633816ea2c8063dc113181cb482191330265007880d440bd4014d60fca07315020534a4b6a6ce050a9a812a6d378bc10c8659213b07a0068df8a4038c7b8c9808a94a23032cb190086ad4bb2607284dec98086d68ba98d8c80287b8f7180ac7d96401abb09b9806d7c85643cd9401c0521ad8c06a20036ca0732410240814d29382994f1c5829f46e57022170900191281004e24a88caed70488b01941636c0a502f08229f980e15b04d2704307205280960e25da85760a0eb030402a3dc1804d4f00227f1c7d1712f028045f93b352ac130d5524050d2aa94050680481025b440f9a4ac2254c48857ab4140e4efdb90701443a8e9412fbba400b9d392ef01442813f7575e000870c04024ab406c20026aa090603a2cab01d3293ac7fb40a3c4fddca8d352d0414001fc76af42c14007e86bf0903a1f5e32691136109f7c0041c67f13908d4ad047d7848396f2c00013ef700001ed18560e08ad608e5d28dc8bd4819c8c0912da23495896c57a5e0582bd5a0a07277edc8380a21d474a097ddd20066a5570060e0a387c02838101255a036100135504830255bb50aec10a000fe3b57a160a003f435f84825509f3d9a01a968ca5e084f87370352b663702573a0fef4e0002d42e571cf120e5d28003722f520897230244b6881f34958a5a5b15e44786caa1c83004281c1f02c194388a03e44eaa605a0c013d4a00b96b2baf4e0390c05388b7f9417c2c0e544529d14a8046e68da3b3c2ac10f32c7b2c3dea01e655ba3b19cac10e6d3811892706bd90089223a8085e8527bfb8ea070b5c6bf6a01031df44c298c278c06f77c2de9e2404ca8b922764cbac0288af55750fa8106ec048960f872690af4a52b025207ceaa60182d013d4a00a575cb5f4e0390c00b7d38f9417c2c105a49d982568011244e9502ebac08a638efa260278c02dfbddf09e24050cfad30404f2a51c181140a924000044911f5ec805027f2d4004b2b848219320698888100d02d75203821269b680c0d2d9e02821c4c0912c1f0e4d215e55a5204a894ce0f81311289)
    bad (stage38 bad) (Or.inl rfl) (by decide +kernel)

def mask40 : ℕ := mask39 ||| (0x10000008000011000008004020c2100086000400011d01031002000000008200000000000002003400c00000418810408000010030000012100404030300c0400000000000000000000280048000009000000034800000035 <<< 1094)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage40 {n : ℕ} (bad : Failure n) : Valid n mask40 :=
  batch_sound (book := book) (q := 144) (k := 69)
    (data := 0x468c4080463014462d358001144e0280f3e96cab01e6503896083c76870f411cb4c00168c4080163004826ac0c0e371d0502bbc20788396e1050f56ca8055dc0be6704c0afe40c11932505038822dd0f56ca81dc540be6704c25a00cc9852011dd02c9bb2203b708763020070145d11c6435accb3644a1e51b4e00261a8b03036e474140d0a13103030c08207ae0ea1a8dd0501caa5a41413b9f905034209a156a32a26075e00359aa1e6900147833a0046e905493c218c09810a4045e428d940d81124042308120400e028ba238c86b59965d0b95449340702a293e80e1054b24b0c40792cf22381505875010442a890d86203c967911c0a8ecfa80822389182a492681007c8e07388078147225821050f9149f04452e5512690c40a8a4721880f32964850604891086208705c01f49a04017970029268100525c018c9a04014170065268100465c019c9a0400f1752130fc60055124d0200c772ee80288e0640491f0a0ab86f18238300b64036027d60065500b92491821ac1643ca0568e4323010d0b7a7580020ea80ce0f83053c5a139410e79b112405556d1e1809ff1740fc7057a65151814ebfcc305b04080c12292005a6603028266f54080518202408014644c126304c9b2ac9b22c4a9e48f0f8152485e1f051e5102a3a058227d32414204c0e89030897008b268100185c00d49a04005972a591f8ba054526f174011ec060203940e83c1f03001d3d83e054828110c0a844a2218152c9050806004d2583e0c48858198c9a190191604490f8620086a37184028f50e51822171616031597805a5829f4d21900f3494c24042c2c00c2090200a8b05048ec31001c15e40b294e045790a52c3803f6c25d371201215f07ffc383f439e0a0809f87f6c381389a0808170a400d02a09d190303c2ad9c80e06332b374ad3105017116652c41207f6d5a3030229b9880c06845024080147219165181478142a2104810044458209c5e0300d96007104810034580024120400b1608772380c01658910447638162e99cf40285130992050324f7981cca8b50a040118951c531aa1005654081422830054287c9100a75179220e765069f446028179404492a80e05c502901fc0a902408d090a095346c1b302f4085c13030dbc844006c12076004e4c0605409214c8204ad1a0a4ed8850156eb8600244912500e693c00655124812209db80c0a8760240809023128210c453b1aa3a10243e17060b7d64d3400d81205169d10004d3870582a1de103c406410b5bfb96f4000f305800152160d20e0a862fdc01901a24167282000ae5b28100cd64404a995a08880dd286c136200a9070a9070534201204048028941080429d8d62d0952c99c21062a691f848083cd21b09010b0a0101984390212824de13294080a04109d424008280412230c4008a382b94c7b001281486051581149952696cae00a407f06ce306e00d82005c0558180c094316c021037341188301bc1920a06570a400d03f1601640a2483d1a8e141b12081ebf07d5586f6583698e3e11291408909442d3012e83c8076520240801c32010a823569b124441fcfad703833f8d4a8042a5d4680e054ae7d0c80a8b4ba0383a1f130671048640704ca824ba040150f94c7202c251e85a18a839d50c0ddaa840235cf043f0fba400565510093a6b02826bfc4ec14bac005c40b41ba901c38561a8815804da4361c0ac00b9090c08755a411f01ab424924480746202408014640b40a18ec38172312608ba4501c0689822fa34aa004151e9320084a2d2641caa14ba04010793046d1e80e01c4c0044920401f126e37359f0054ae091580aa1cd22b03152992408023b240002490200d89053584c5602c24544a4902002864ce2e8361f8358d032242400264902006c915089240800a0b398e404344878dc3e03015348f45702a09068ae062b996c60421b62f5a200e18818721698062f19f9802a87857deb4280580c9b459c08fa003331a828b6d0700d2ad921a410f57eca45041a0006678437b500c51980169810e2184c290c0246c048103a84e12b5d6158302a50925d15c0a08d1a5283a099204611e80e02448a834ce03815368dc0702c752f9e40551a5f3140a9751e6282b953f924080209243c42610900d9cc2b600150795422032a211e84808810482864ce2e83637a158d0304611e80a0400481074a60381d9000131081007240a9a42e1203537a16bf042a850c8640854021901c0a8c492038316101c5b1e90200866490e410a48151d88408004012b87e01426210e4108448270488c5d02a7d10810041c4040e41a218153c90c7502a190e8280e54fe6d0181079fc0203021b8f1e2f16864054fa1d01c170e4d75b01c028dca3042a8f2e86408c6c3ca8cc1a04034963dd1801479d1e4480264946d9410cfdeb0e7034554a4901fdd23034e5016a79c05b810b3c7010b89a0012033059270711850805e9c15c461437a7049dc56d9f9810da66cd27045e90812be914500bb2848668431c1989118e5523110509012b9ac5101e672d8a2074822c410000306c000104b6ad9160564c47b0000000ab93f4868250d5b071240a9027c09c507019c1a13ef1b3cca366529522038f490be63494dc38802503d0ad7218091f8003cb691c381600f800836c77012088a8b7017ad950299d4090202433421330aaafabdaf284418c8f5d815099be55072a33068100544e016b809dcd078004834080311e38e65d42004c782268d4070121e150e5f6c80308c92100001999cc7051e0531998009808210188387207ed88d327e0a03fc755680019281a94d031fe8028511c12ac809841a38c0877838d8f41402eaa86d199101e6c3cc014470002f22b365e900931820240808638082ba8deb9ae24478d4066603995198340802101e5916111c80b0ac52390268e0c02334d05030220265803a070fd6be086fe1e60e0256dc4ce75102c0e841e8415585285b028043b425752480b039fd298b48016dac187e5854405b6b01db0d39ca207f3b0031f39d440a9ab013a28122b0e40b0f63c56ee254ca6546c107994828d823070f)
    bad (stage39 bad) (Or.inl rfl) (by decide +kernel)

def mask41 : ℕ := mark 11 119 0 mask40 0x18040090020100200600c0840280300200c030060580400c00202401c028010040500580d01e048020080040280880201a0440080103a01c0700700e05c018060160040680b00205c010210460180180604403c0480801a0042400b9200180900900801c078040040300200c02000c0081700404c0080900c0501001004001806015030004008080140080780901c0680c82a02a060010090320480580101800400815

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage41 {n : ℕ} (bad : Failure n) : Valid n mask41 :=
  batch_sound (book := book) (q := 144) (k := 119)
    (data := 0x40b95c0603b10188a5712c0d44003b904080231000ca410200684020c894070161014be1727c0c98d12698207881c650293a0002001ad1a0402207007f468100841c019d1a0401b07047d1a80e0641c01dd1a040130700874681002c1c20dd1e0300987001f468100241c006cf2040218600173c81008218aa04f20402935a352e022e0c00aa854700a9cc4a6b01509a14d60700751980a0008a4b0141cb4300129e4080240c0032790200783052e94c5302e8f25ac00550279020090283001d814080320a541e27158081fcae3d8151f8241007220a00d6050200082800894408044080112510200e02002f944080230810ee8f01802c208099842d02a5d288100408322b0c41028200459440800908009651020004200128f40803f0600d23d0200f4180378f40802e0655023d02002094c2258051d8d439042250614b60704005c1801b9640804504003a590200b01002c9640800204ecda3f1140d40823885c0701d0214c60f04006c081259645f01202146e2b040104004179240602f001092370900900052f85c100230014de0f04005c0153a8040800c5d36a52008fa5714c108580163a83c0502c451380a03c763f0f418a974fe1f815229bc0702a750780e0e82a00205cf60301da32a772894a0542e81294079dc822b828419a2512028073894a0c6a8c183d067b016a32c43268e408886593b80b04cfa3903122308472b80c0468c09dc925900fa310672f8e40368c193cf67b00aa306470c9ec01e8c00c4d20401b221e47339ec058ee491c81a02c336e0318a200813481005c88019cd204016a20a031f8ac05488283d073d015458cc59089985203bab664a062cf118077a108a017c932885d38271b87ca070182781338210028de29807010a3020c2cd440e8e7d45518381d39f0334fc20b04a361ee83199b4e8398015b20e50181db13a050041a1e0808f9ea18055c80809056084c3330aa3d2db9172a59198aa0709a2733010a8ec262b0315069a408022444000269020079100319540803a422d06318080aa349a488152e9f4910700313380a000027f0141ca9085358543202a711986205422030c40a8ec2651838f259e447044124200ae55020041080469c40804640601e110580fd00529a3432004432f8aa087480010ce20401ca02a2738810054fe390181803c6f6d0210f3f8540604374000ee7102008d000009c40801840140e6d358081ec6a400002e8cc05070b4000d62d020110f80478b4080323e0c6a3546c048cc26770215138b408022e3e00ee2d020098fba0895cbd01e493584808487c1074ca0380d1f0079168100127cb1dcfe39022479247302c470f8e40c0e7ca8443a0380f119743202a713e80e0c8478c19cfe0b0189e04893880e06078a8ec3204015378547202a09328c405c5e75b640ca83cea39039179e1a290880a0247821dcce030059e063f1293e08a747044a26b01f1d2a391a810058827108c0008cba9681520814230332373a31923001e1008820021d580064e695130153644401b0e0961253f7e4283994d089e1009caf3c8283e5037c826f4ea240380119d9b100926672200039654a8980708e901b0c09621502408090050582120026b62440124560280520d96a40501024b8c02404a1318c076346c1b302f40854a5a96ca0472918195400ac86ddc8007d3600005dac2bac0bdc0602cbd4aa04c736e1f8d9c12a3091260371b77001096cac19040175e6804c3a012040481086240050665af22544a492440b08cbb6b015389f6d502a110edaa0cee407400d46a0400e9d2a291a810094ee1f2240a85cba528153b8b4a50604373e94a008ae0d2941c85ce80338d40800c3a10ee1b01802ce820c8940502a4540810048c70785d0603039429bcf202a8f408100487670b22cee3901d229bd0201e3b439dc0a0a603b501499fc3216831d1c2a2d0180e054ba3301c0a9f49a71800e0078202a0400815bf19b18000e55d1e000f31406eb0008dbd3821d4ecb144238d26d6085fc1443b8cf5a681a53a3cc28f37d580002f328f4a7500d6792762506069d809abd588d381e65762650613d5801ba37161a7481ce040901c0638c03095b2b4e04a8742602033119c0a371a8ac04270298c962b0001c2c9ec202baf500370488049bd80320a1c12a1883872138a7e04017a402b46403f230e0935677579f848218ccd4d358c0da916d6300cef0dc9192009cad044409fbaaece48120a3855203025144090204b1bc1f4f4c8226d29146293fda20584a61670110a21c622b81211a3e3001e3338a240c54726d02009094d803a9b40801f36584e496b80a99cb628815038ac51072a77258a2058ee096b80a91cf62883852b9ac51061e893384808386c6a3c5a218050a8f50800a852ea100e2c6dc1f44e0f81e1a0627299ec05a68410c2e390121a0a4b198ac0386809005c1811050040a70304210c2b0af9c2336383731d90a0721ea58b383823b05bdc0e0728c1670384102408018151d47419dad812a1b449a6005801e0c0a828021395e466c7019bbb2140e4215848aa1180121c0caa4200319182411d3267490703a59eeaef3324a430079490e1ec60a04500e923a9c023b24e500b918120400c0a8ea3a0cf68409951f884060440f345452714040e1448e2f02154495c31041e2913862014e25d3581c38d143ca05930448903d6c050524164c1c21dcc65402253e834cf0446f12d9e0011e216480797c2b678002f945920562a052680e0c1c64795c76030330d10967a0102dc2eeb28037e3794539cccac001a214f4929048a1c8ac25d35a8007eb6349bd82ec031d1e934f33a41a45fd25043a293af31412c408a57c800a813414981e0dcc5260192714218c1a1b2c00cb303347023144c0369c1bc9ee0da701bb28122b00c11cd4880526bd9d225486512c80a9cc822b0320199)
    bad (stage40 bad) (Or.inl rfl) (by decide +kernel)

def mask42 : ℕ := mark 8 99 0 mask41 0x7672375010f117c0b3d0202190e0c0c13050c045e470d0804200a353226091202101018161a05090f1a0b03031b0e082706080711040f0c08092d0315020102020807050504010f01070f030f030f12070518070f060406152009015b402f7c69b326

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage42 {n : ℕ} (bad : Failure n) : Valid n mask42 :=
  batch_sound (book := book) (q := 144) (k := 99)
    (data := 0xf1192d12008051aa6003d06152f01c28ed021b8244a017c63002628813929e302c502b6815a0121340a500c1f2581b40a00f313f5660226658555b201b23f4403ab78e9cd941815d2404838c402e9c187919026c801c399a6b4e24240b2abf306032f184914112b8c403a090120f88a09954891e93a54522880254a9bcea0301545a247402a5b148e8058de8703c19079bca203021f9400691c80a055121b0c401174ff76015248f4d60043d2fdd80c80012690141d0890027924080392454ea7b01c148ec123d0152292c070627245406256b80a89c920401023b826eb02a03128720800660d6b81ca89c920402a268dd97021e632a8720e4a48a924ce18815358748402a3b3e908054b25d2441ca8640e1883022487c3104162008c23101c020835169c4cf02a050880e0546a4101c1890780258340801c1e0046290200bc700418a4080171c00ea290200107022a894070021a54b62f1580a8acbe2b01521a3c5501e5b1888e024d659ba8111cc8615209c40702a710880e05452210c8009f45a49023180c1e051099803cca813300b1ac3a4c81544974aa02a59169540ac7c2ca874ca2000f179d406041e4d3e88008c3e656100a8d4fa04013852291d8201e5d368800f072793241e124d26483d1e8241806bfee1e0703669fd0241c116b4f181e09032e9e7610131f7d050377ab0c0f41021bbfa9d901a40f33687011c2c17825442807e4adddb0802c1690490110263016c7a88028a015a425126039b08120400a321923f45574c0c3802681405072f163cd263090011741a55015448dc2102a59338420c54d23f090110b0595089f40801c0d43880004b6770f41087458f32854cc02a412e954054222d2a80b1ac3a4c828f0292c53061a1608fa4701c104500179741600a4505b64043c66250e411a14ab7401541855ae02a2322b5c0cc542e3902008d45152697c0704c5b2ab240a0ea8333c1ca9dc7204010e8a00593880a00980e2e0c060f0303980e00e81cb6dc15ed82405b1173207031090611b072a01253aef1b91e4b02b4b063cb0a016d10f322c2900b2aa0b5161600036097eb020061000e5d46904556a61012ae804810028e41694e3bcfd73c8950497c3104008b298e403cd64b3b801300c84e44d8403e986e62b41209438916f6c382504c5e35a12098228072a260133380365043d6080a421b801a3e54d0240e75498001b1541407cc13e20157bd8609e08060c9ce4144e0b31909281622424800aaf174684000b64300378e00018cb800017f7ca39ef01400005479b59c0f30c8604810390c88105d3f5cd72c88f059ecee07800890880a0e2c2800344a04022892a2141862054a2530c40a92c465183953d8644708cf0a2011a9d9c19100117f86c3c6785006aa1a1a14564180780e4277b11a657a1401f558202049b46304720d91601ae5bc6364481a6775242b90013cefba244481e0402b9045d00d62392afa2481e094c6086b5180c9500801c0511c3e1e83ab920510282cea1902150900031281001424a9744a040001290c1f022a7b0c8720730305936a201806f5ec62808018f18cc18980e633046601a9fb018140049fb40253130d0062ab04c309a0532001f05182d50b014066005ec610079ca34c4fc40151e260604b60da8300616ed18c0e089777e5038218c80807c391153032ee3b8882912a332f9e60883c36310e41c0448f228a44b02a31099e6054b68d0e40aa2cba1c83a051ea1c3f04350e000e2b0580a04ca24c815218252201a6261720400698985802408052000af0e91c1300881bcd25c618032aab28602a4be29398125651a5010a50817900088252f96100115c5286029e40513c69c06153de502603706c39c1832775a60390b0120402c1407370b5d705bf22e6541e7902008f4315118dc5602c432b8b2054ae5f9e80a89c5f3d072c0d1191c0892bf9be88021530de55dc2415c485b2aaa0a033cedaea29a2000a83af34d0902152c0e54a8241bdd37ef6c40a0339b5e76a29a2000e82af34d090230254e54a82409bf7bef6c40a0339da0be8287211d24f3241f3772544703a09012040e42aa043c5bce2e58e68716418a94c0e2b038706140341946044100b09e41cf4a0c808f285200480b067a0edaa380805cd348894940135a39718c4821d5430556f5090380489cbcd000288280346e320005c1680b043ad5138a0ac02405042eb0070375cf6492f5102c0d52e3347cd80b0439a010970f20f86e98aef6ec08235884370df1c072bc600bd896001f53ac500d5b098a056d02b402426814a0174d049203fba46059ca02d4f380b7021678e0326ffad1290381298ed9ea81209db0724a0382af53ba501007865cc63f302d5b860575489200b105214024235801f04d129d13fa8a4510aa047a04010083000b2281004c64b1145a0280f1d83c3d02c752e80a0c10ea0f12c10148852d86410026004c666b4880200c9a890041987512061d40005a71020059000098640803f3c002a19020070f0013a0408037381436271580d8e001ba04080273821162f1c8058e0024a240802a3400368902007cd013181c5502a32010e450200a0c8e389ec9100d32011e3102011cc003b8c40803b3000be310200bcc001c8c40801c30005e3102005cc000b8c40800b30001e3102001cc06119652f0045102964087258302c9e2381d1500254281005a5430940e2581295000d42810042540174220400514006b2e8100404cfa047f070003a9ec05000450180a0e2a4801dc920400292001d3281006a442a0c322b00f9144232e9dc058e6891c8110ccda77030011001f1081007e4000044204018100077108100164001ac420400290002f068100643c003c520401e8e00031481006e3810a482038140e004b148100263801bcea040200d002f3a810070340104ea040178d0a6f0782008e3020bcf2030178c00133081005a3048ac9a528158c08472180c046302224e61200e0c02072896402e3001b4c2040090c0a2b0b8ac01c3032147a258068c000f3e81008c2c19bd0a4f8228b08773180c0162c782c3a23819239a56504046935862087428a8cc720402d3693e8102855409000640e28c1fc720b0008a00491281007e2410f4320380009)
    bad (stage41 bad) (Or.inl rfl) (by decide +kernel)

def mask43 : ℕ := mark 7 89 0 mask42 0x10283414f123c51a220c7b90838a923e59b9f16481a43a904e418dc482480a207748011b6a4c8ea562eb852275b385a69f3816681b5846c209281410262a028e8160226062819541641098420cbe

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage43 {n : ℕ} (bad : Failure n) : Valid n mask43 :=
  batch_sound (book := book) (q := 144) (k := 89)
    (data := 0x1b1281002c24a9d44a04002329bc1f07a431ab8004110a3112c10834485398454f00023468520544a8d0200caf871a2d1b9407b3cadafe762581ce110690693e05805c415daaa89d58190949784834857d80362e4574c34819bd84e8834907580a23385764948188eb69c60a0c08a3300f9e4e1d69a1585804e7d6499381908db19b64e2140b71f8c69c51a86012f44ea890e0002381c0557bd20d144ac0037bc14a01c38a812591a67b993805ff7f4095119454f02a8310a9e0ec54b6591580a8ac0e0803938704592680e0445001d4420401d10003b1081006a40191476298150d2a453f93a0542a1f274078b4de098386118b52f02a3b1487208008a2907c0a8c4fa040139c8b04553f80a054464102009044023c8f40703a1000168d0200503821d8845f0047b058bc03cf62f11c110a8200119440800508380671358015195229540802c6d349e8050e6352a80a0550a4c83944281c1f0323d420046710201050150a83c070526b318f4008322301018d4e00309b4080393654566d0200f8ac028001061b1e510284801516139980292ca73301639a3c2007e1b3fdfa08c87064a8f46203815369840702a8926948000d2173140a8a4fa5203b8f3485c24042c3258f62f48807a143a6600f12934cc072c9ec2033003c84047b800348a1c0481883fae93af5882402ba4ebd46090133341900ccf0e4034199a9a6b181b522dac60198e1598b325033f91c21141a42d8450128e16bc001b1000e0283fd8603db2080ca820408f1c198232a31bdf903222c065058db02940b185ea02af4905b0d5b93e762810e1c814a0258310f6a15d8283ac0c100a8f70600be400a75bd200d0a1825f880459002a22bd240e8a1855f88040a18120408f1c1982346f7dc09050e8d508000533198e000467b31c14c888a8429885120082328a240541e792640a98c925501537864990672a5308810046a50a94c2204015378649902a0f3c9320038321970084002885008480030ed0e0972a4294208401c04b054240d82900340ebdeea97b20f3180fd6a37306c48248303793d4a3421800378553cc458581bf57306ca8d200114d8e1381e54409020052011c8e0d6546fa9163280b1c954080d62d0f40e0ecd21e8152995d1204461128541651020001ecc23d0258c91798103393f1d6802c8a384b64a0099a5d86604389214a640116c07067f00ec050418e06c826807a144304067dc0911c6837cf1b940fe8c29345762581eebd224a0b2e4f200a54409020070fc7a3ceb5be6f89132a252780e0550a1f01c1c8742001aa040800e3800d2310200d0c0000a140803f2a0096490200dc9001e9240800c24544e49020188947acf01009200791081004840003c4204003902a21068100010a6107c079ec321c800128c41f062191e002e290200a47041c94c240441a38f2694200d06041c86c240441600ea7d02007c581188ec5501c16080a3b01c0bc5003e894080351224fe4b2200684840c8cc2403c100022410200e0405278445600710001e8d0200883800a9e40801c0c00ce0502003028017814080080a006e5102009c202448740701a0800923d0200b41832a9e43201c040c3a7b14c0681001796408011043c163b0e4078ec161c82a3489c6f07170254c2150201f1341f298163c92c230320f021476290400f8000358740803846151e431580a118011874080144608a26301c01d1803d95408046420096550200b90831aa0432024420006550200290851691c53004191b862087c80023ce204017a000171681007c7c6944c60281d1f003b168100587c01f45a0400b9f00111681000a7c80b4e20f80f1682cae02a2d1795c0105a8b4a4110b2344b7b81337a0ef6033f552d9053500cfc08b6467d4052b8021c234a20067801cb7dfbc240319f8720b134c36d034092058ca4407e66f100c2f1d2b28836805af496a202d28095f2ec486022cdb6241c031401aea9bcc9009a4f11512010de19660602e1cd014048c6040f22f1982215c555eb02c542a312740a9d4c24e83b971e04193080e0307801346a040149d0a4f238ac01474c1dc4e0b0239c04793680e064711954f2800153489c0702a092b80e0c2a6ca8cc620400f3183439004c041070c4183901f0002802f597ea06e200026de9c1297ba0401aa0261068e3021de0e363d0500b2aa0e0f436506b27c74e0051090000a18c7975d0904c0b9012040971c5751bd73795e9220980820e18830721c6800980289803e00010909c270435280386930112f740802538843f3494c48143f002bfcce04825371012e26dce627548a068ec65475224050d35ed048701ac9a40e1c0f1ed06ad80d8a046ab02140e482048971c2455d46f5cde77948a902a8ae380323d3000ca310200c8c000e8c40800e30003231020030c15129e40700a4240c82012000029795b8a08602a203bf36a28180628d836605e829a51a10cdc6ac6480a0017e8a018127902c70089090408b6414127a355720700008c00c82cebe80002800000a0bdf980003c8017ca400002be80586c050408a00647c888602ca1301003848190442a948791f0d0de362098292114400ad9400270bb2025905b0000a00b4537538081c2090792c181c9dcaaac86d00441e920258429003407cb5f8c0d900a5b4062820ed7a740a0a466d02822ac436d8c01206c9281a514090200715832154a4685dd911e49249480c550a4901c1840b90428c41f01e4b0c87216ce938501f4ed4140d1222d4e604c1843a09c0f38aec3031196a140c3881b608431c8c3250636028d87ba0a8ff4c428a42905d8c0f390a00aaac6484368021ff0494130e604810390f2169e674d2d7848b84972a6b04810003801e0c0a8180203a0190d3b070272001a05048a60ae815848aa11921c05b001118cccaa416de050060c0982024630083a0beb6813ee5c510fe5405c50a308738112b0b4a049710240801c060fc0434e63bbe44ca92cc2840192a9ceee004c017050440c010684cad0373cc582594f069b1008210ac140e86ca08e6d74901b80001e61a040d02790a087691000dc798bf76022c0dfccff5201730b398dc6db58050036889252078240240801c06010d3236ed8172a43258720c3cbe7d018105cb042a93c4b07a0b22b800080a3f07c090a9150a04011e95)
    bad (stage42 bad) (Or.inl rfl) (by decide +kernel)

def mask44 : ℕ := mark 9 51 0 mask43 0xb47602278b0ce431582c1840860609a1602848340b29878242a2f0487ed8238143a4e1d0741424169d002181f8f068120c19c020b05a5c101a

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage44 {n : ℕ} (bad : Failure n) : Valid n mask44 :=
  batch_sound (book := book) (q := 144) (k := 51)
    (data := 0x268d0200c0387369a4220180e147e4927c0291c121b8061688669044094600a6090200bcb003b8440804728151e1f1580588874486c150170814f6190f40283cf29800f21a1d2f044227b42a0c085208002ca2040208404534487200c16510dc10c4c00198c408019301496790f4028fc929800f218fd2f044223b1aa0c085250006c920400f92284338954054c6012a80b0cc624c815018c4aa052823289540c1a48a18c325284f6a6601820129d1a101409024f7ba39e01292c07f79bc294803cb829dc20452401bfee1cc7018a7c02420244ac042704077b0003f06013ab4f744fe1de798300070f1d77db32a0d047e226b2a558f30341de860dadf6c1440e042790121dbe2001fcb32a155db0c04a16581b70200675e66038c0a0133881025a441b1958531584e112254de194200a83cf28403153d984080283b348860650565910c0a9ecc20401c153d9840806482920332fc6080c40c5f3fa8a05d12a20162f9018f5e920440852281d0bc1ff78a0a052a2008d2826df2412067a17b0460481a2eef12144e00e30498c08750238de6024c09b1980f30158c40912cc810cbc6bf07c1a04d8f46000a9f4080371614460715807850039894080421208422701c05448905954880310e00ce7902008431421a348802c2f0f8e403c5e7d27c18b42803b9440802f08002a59020100100159640803f04011a590200d0106359e4470220014d61104006800027874080364624168b2200591032ea24320144404d64d0e4035084158d43d000052f80a010b6650f41ca50082d8a47200a3e084a5b01c03cf003b8d40802c3a00da35020084e8f1796cf6028132e9100585e671c81854e853ea3c3f0805b26e0a03c2a5912c11074e0035934080142e544209020029ac9a078123161e031887205406256b80a8ccaad70020590655061e33008720c54ee090200904b02469cc0e00241d10234152aa1c0802718ad0301ab78580a026a1e02819044d00002ab13f72fc2feb010af0005d4d6c9404601e7bd86055e3716082720249283104948044f8789280e184604163020562c80d153042df03812a232895405506212a8147a0ca28900f1a88c4b02a2310a2408e82a58a9ccc6518150c9cc3102a49218620e3c764d11c1011251618820516260314a44054f655294119ac0aa101525894a505285b1a94a0c2e50914cfa670150489c0702a392b80e0c6a4c0024520400b0e1e5f1a80c055164b0e40a844ea040001a8241f0332252dddc054f6554200a86c4a8403b20b8d74593c96a009167715410486853f84c100451454e2650140a8440a02805203f858e0e983908b6010813975437a30240bd8c1ec4080423456e4280b8a410a40c2cc4cea009dcea2050f0a2db41b1f2a278d92a033ccda6406ea6a2c0edfc16f3880452c5cb04515df30049ef41c77d4a042c98120400a07844168618160322e3ce21d09010a9d4720401140a)
    bad (stage43 bad) (Or.inl rfl) (by decide +kernel)

def mask45 : ℕ := mark 12 255 0 mask44 0x1700900e00300301401e01a01b01300e00c01a00100400f00e00c01a00100401b08d00304501000c01d00f01000100b01d00f01100b01600100400400b01202100100100400400b03300100100400401d0210f201200f02600102102600101200f01900300200b00300d00e00101900300200b00300d00e00101900300200b00300d00e00102100200801100300a00501500600200801400a00501500800801100300a00500900900101300100a00100900b00200800500500101300100700300100900b00200800100400500101300100700300100900b00201000101f01900800700101f01900800702003302500900400e00802500900400e00802500900400301601a00800200c00600100400d01a00800200c00200400100400d01a00800201f01800500900e00300100100100100100300100802600e00300100100100100100300100801800503500200300201300c00400100100100100100100101700200300200600300a00c00400100100100200100100102300300f001a2c

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage45 {n : ℕ} (bad : Failure n) : Valid n mask45 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0x6b4520402c0e00d714810082380674520401c0e00011481005438010c52040138e00851481004838047452040080e1b71d380a19434147532038580d05414380e12a3449b5323e8410d056d3880e0e834714716530340d0aef0882009c341684ae038268d101f7881e092346c444e0281d0d041d2080e0583410b472038100d0b4f0f8ac00c340c6d4a1c8028d119fbf8e40023418771e2985f0c18b34a870062301c353e298170c04f94f80e1822c467dfa078588b117f1a81e14a2c1514f2038440b0ac3198200f22c437eba078348b0881b88480d02c42fd2a0782e8b05a52480e0802c10247e038188b1b690380a0402c0b2d2a1c80a8b04d55580e1ae286c27020286b0a06fd518a61a429c6350a0f8670a1357689541862829fcb6080588a0aab228201202814d4f6038478a1ad96080a11c282acc82080450a05413a80e10c282b1c6e0803d8a074d9e8a609028080da61c8238a110b6a81e08c282c4c22080210a05a12280e07c282cfc0a2b0108a0b6b0d8ac0002813a52a0385f080a932e820158201454fe0384e881afd5d80a0ee202b6c720803b0805752780e0aa20487c52550178805a91a80e05c201044520380e080b67068ac01a2029bcea080660717631a9781921c45dc42078638784b34398e1781c092e121c85c871b790b80a1581c1434fa0384f07105f5681e13a1c2b3c8a08042070ad3218201021c69355a0283f8705453080e0e81c1524be03838871b498380a0c81c15b49a0382b07102fce81e0aa1c1c54f22981e070b33098200721c68773a0281b8705a51880e0581c16a45e03814871329508fa0381c53758e57007071ab53c80a01a1c19f4d22986206114b2a81e1841813851a0385d06125bb09541521818f52e29853061a41b680a1381a08b496b384b861d5563824104181877422983e060ae3208200f4181504ba0383906066d9f8a60bc1815a4920382a060353a587209e181d75762981d060b4308820064186da40202815061773a6978032187196024e80b061b018680a01818098ec61c8038604b54e80e1ac1413052e038668511537f81e198146d561a0285c8504dd4480e1701442ece60785705137f8894a15a1469a5560285205117f0881e132142b0cae0804b85088f7680c11e14416ef607845050adb2582010a147625f60904205127b8a9540e21414f4b20383805118f7081e0d21471d71653033051b059a80a0ca146d66160282e0510bf3881e0a21415a48603827851a6d5480a08e142cbc420802305114b1581e0841416046e0381e8511830781e078146e143a02814850b570682005014433e82078108510eb9981e03c1469172a0280e850655a88a602814092e721c8048504190980e00e1449ecaa528678404b94a80e19c1041bc4e0785784065db38a612c106ea4fa02847040adf2782010e101464ca03843041aed0180a0ce102cac5208027041b79b680a08c104eacca5281f841abd7980a03e10189462298620304f13980e13e0c13f4da0384b030ad72c8201240c1454c203842031cd93194c0f80c1544860382b83055d1e80e09c0c2cdc52080250305751880e0780c1a17022981a031a2d2280a01e0c09047e1880303116b888e40040c68b4de0286b8204bd4380e182086d755e0285382119f9981e13e082b3cc60804e8204fd3380e122081414c6038458210fb5681e1140808a5fe1884302051d2b80e0f20849ce4a5282f820263998720ae0815347e0382a82055d1b80e0920869765e028238205651980e0860840ee1a07821021b89b880a07c082d7c3608018821b8db780a02e08407c86078078205ad0780e01a081856ce29863010abf3882015c04463d9207854811ad94580a1400413d4ca038490104f93180e11e0469858e02847010aeb2d82011a0413f4c203846011add4480a116042bbcb208045010af32b82010e041414ba03843010aff288200fc046aa6f60282c0105551a80e0940415646603823811a310380a08c042d2c560802281055d1880e088046ab6f202821810b4f14820084042d4c4e0801f8105651680e07c042d7c420801b010b7f0882003c0444bdf20780c810ab33e8201780012e4fa0385d0004bd3d80e16e000e0eea1c85a8004d93680e1440013a4ca0384b000aeb30820124004d0d62528488004f13080e120002bbcbe0804780062dbf8a611c0013d4be03846800af32e82011800714d8e53045800b13268200e80014649a0383900051d2580e0de00498e7252836800393198720ce001b3432298320005391e80e0b40015246a03827000b4b18820094004c0f22528248005511880e090002d3c5e080238005551780e08a002d4c5a08022000363678720860015645a03821000333b587203e001bf5822980e001c9f0b94c01a001684120380600)
    bad (stage44 bad) (Or.inr rfl) (by decide +kernel)

def mask46 : ℕ := mark 13 255 0 mask45 0x3000a03b000801c00a014013800400e01901380040040090008044012002001006800c0090008044012002001008003600b001007c01c00a000805001a00e00700280020140068098002014006805001200f000805800c013004803c002016003004c01200f00080580060030028034004019013001c036026004811c01e0030008018002016002800c02000f001800400c017002800c02000f001800400c00100f007400600a00f800800e013001802802600c001001c02600300e8030004020010800c048021001812003c007006006400201b003803003200100d801c018019000804c00a006008800c028004008801400c01200100500080110028018022001001005000800700c006000801400c0060008014018006000800f006801c0420040078034050004007803400e001022005800e005013002401a0070028098012014075800400200900c004002a00100080240160100068054002001004802c01a003006802000e00f00180d801e00301b003c006039005004802c016009802402c020004802402c012004000401c003001805002e008000803800d65c

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage46 {n : ℕ} (bad : Failure n) : Valid n mask46 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0x6816fe02802a005696f80e1a27c2dfc6a080661f110f7281e1227c2246aa120481f02dbcc8721127c28bc0a080421f1a091f80a0e07c689462028249f0a7f118ac0907c11e4fe038209f1b899780a0507c42bd36390009f0adf298ac0007c18f64e2986b1e30dfa282c19a7815a5b2038661e12d30e94a17678703682840591e0bab128201607816458a038571e074da48a61287819b43e298471e316f6c82c10a786885da028421e02d31f8720e6781d7696298351e1173d481e0d07811052a038331e1d4570a1008c78764f42840159e0abb1d8ac0407809e64e1880f1e1abd6480a1ae7445fd42078649d082f3a80c17e742e7c620805f1d1ab1d380a1547416856e0384e9d12af9295411e7442fe02078409d08bf0480c0ee7410953a0383b1d1ba12b80a0c47411450e0382a9d094fa680c05e742abc5e2b0171d06650a998034742b6c8a2b0069d05556b80e1a2701585a2038641c05756380e172706845720285c1c06bd298a614470288c3a0804e1c04055380e11270104542038401c04254b80e0e270404c1a078381c0a7b078ac0b4701bf5b22982a1c02732887208270386c5a1101c1c0283d487205270464d66390141c0adb1f8ac024702b7c822b0079c0ae3218ac018706b3666028039c0097368101a46c05acda040681b05716180e16e6c0204da040489b0007368101146c108526038379b033b3c8720926c1dd71a298201b1b757580a1a2681c76e6298611a1a6db780a17e68280c720805f1a05696080e17068433ea60785b9a1a654d80a1426843ccd20784e1a10c73f81e132686ad696028449a1b890480a0f4686d743e0283b9a04114a80e0ec6829ac0a080381a1b557d80a0b26840cd920782a1a02b3b08720a2685d0dc25e0209a0289a98620646a08b6467b8179a04713280e05c6811e4c2038141a10ffa68e404e680dcef21c8049a012f228101886401d48a040609900d92281016e6404dc8a0404c19014b2281012c6402e48a0404799009f228100f86406548a0403c990049228100de6400bc8a0402e1900a7228100a06402ec8a040271900292281008e64003c8a0401a1901052281006264053c8a0400a190017228100106400ac8a0400319074d778a617c604b0f325284e9807ad7d8a6134607316328403b1802b34a8720aa6070f4728402918077d42998014601515820386217117f3e81e17a5c40fc8a078589708b11c8481305c1605460384b970a6f0a8200f85c42fdba0783a97035b148720d25c25054a120281704313980e09e5c1154c20381a1702ab3687205a5c41bd5639010970821888480105c2c2c722b0039706bd688a61985869b70e02863961ad5a980a1825870047e5305816055d5780e15a5848ae025284c96057d4f80e12a5829ac3a08042161a3d6380a0fe5845ddce0783c961a2dd380a0ce580a4eea1c832960aaf028ac0a25810b4de03826960acb098ac07858437cb60781b961a75c180a0625811a4a203810161bad7380a03e5811b49e0380e960b0f1a8ac01258084daa1c802960775638a61ac5418159e2985f15144d8195c14c5415954a038511507a5b78a611c541d54ae2983b1506d58f8a60bc541054ea0382d1514fd4995c08c541e54f26600b1505196280e1ac504b0e86440691403236f872186501eb72e2985b14054d5580e15e5015e52a0384714109ba481e11450437c9e0783d941ab9b680a0dc502b2c0e2b023141c9d1c93a084501b3cb64f819941ba90e80a04c501174960380f94112b578e403c50436f1e07859130a5f1a8201384c15a52e0384a930a6f168201204c6984b602835131a253c80a0c24c2afc0a0802a1304193380e09a4c2b3c062b024131a31a580a0444c40ff063900c93023bc287200a4c14556a038651102db9c8721924418154a2986411082f2280c17e461be716088539105594980e12e4415d50a0384111106f0481e102446b64560284011130fc29540ee447326ea4e836110339368620b8441024c603827910aef038ac07444457cd20781c910665228a60704469b4c2028179111034b81e048446af6220280b911b69c980a028442ccc522b0039104fd5d80e1ae406cc4e202868101ba51b80a18240466f120785f101033b281e110406dd64e0283c901a896280a0ec40400d4a078201010773581e0624069640a028171002ab0687219a3c144556038618f1b751880a1623c29ec7e0804d8f036b1287210a3c6bc4e6028390f05893780e0d23c2b6c1e080298f04212580e0663c10b48a038150f04391f80e0423c405dee390058f0047148101a238061c52040648e010d14810190380484520405d0e01631481016e380694520405a0e008d1481014038059c52040448e00f7148101023801f452040400e0091148100e438045452040360e)
    bad (stage45 bad) (Or.inr rfl) (by decide +kernel)

def mask47 : ℕ := mask46 ||| (0x10501000090002031080000c0980400a0310c0000c0980400a0310c0000c0180400a0103000000020000000103000000000000000103000000020000010000400000000002011000404000000002001000404000000002011231000800000202800a31000000000202800a31000800000202000bf30100000100040013f10000000108040013b30100000108040013f0000052824010c11ef0000052824010c116e0000052024010011e08080040000000104e08080040000000104e08080040000000104e0434800008000001220034800008000001020430000008000001200000088000080000000000080080080000000000088080080000004000000040000001c04000000240000803c04000000240000803 <<< 9510)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage47 {n : ℕ} (bad : Failure n) : Valid n mask47 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0xbae4e61181d2a070d13998068a8294c9e2b0192a04e14680e054a84a2f225500caa06cdd499802ca80d4ce61c803aa01a94a8101aea4066d2a0406b2901634a8101a4a404752a04066a900054a810172a4069d2a0405c2901454a810162a4046d2a0405729010d4a81015aa4023d2a040522901a54a810132a406252a0404ba901194a81011ea4042d2a040472900d34a810114a402352a04042a9007f4a810108a404952a04038a901174a8100e0a402d52a04034a9008b4a8100cca401f52a04032a901af4a8100b8a404552a04028a900f94a81009ea439de0269823a904b54e80e08ca4010d2a040212901ad4a81007aa4067d2a0401e2900954a810052a4021d2a040142901ab4a81003ca406752a0400ea9011f4a810028a402152a04004a900694a81000ea40474a20406b28013f2881019ea00134a20406728015f2881015ea00234a2040472800af2881010ea005b4a2040432801ad2881008ca0007ca20401fa800dd2881007ca000fca20400fa8003d2881000ca0046c7a0406627012d1e81013e9c061c7a0404b27005f1e8101249c022c7a0404227019b1e8100f89c38fd226982ba7017f1e8100949c06ac7a0401e27010b1e8100689c00347a04007a700671e81000c9c03bc7a040012700532c8101ae9804ecb204069a600312c8101a4980464b2040672601172c81018298044cb204053a601332c81013e98033cb20404ea600272c8101229805ccb204047a600ab2c810116980544b2040452600892c81010c98020cb20402fa600a32c8100ae9800fcb20402aa601472c81009298038cb204023a6001b2c810086980304b2040212602291386207c98069cb204018a601a32c81002e98004cb204007a600b72c810002981625e60386ba51ac1b780a1ac942d2c560806aa5058d7880e1a8946cf66202869a50b4f148201a4942d4c4e08067a505957680e19c942d7c4208063250b7f0882015c942284ca120502504356280e1249410e58603847a51395bc8fa11c9449cd8a55046a5043d6080e11894449c4a07845a50655a58a61149411157a03843250a2f0f8ac0cc9444bc4207830a50931688480b094322f462382525024b4587208e9469873e02823250a5b1a8ac08a946b76c202821a50a5f1b8ac08494298c722b01fa514dd3f95c07c9429bc7e2b01b2507752099803c9443fd3e3900ca508119e8480209413d4ca03801250b4f178201ae9018b54e2986b2405857780e1aa902d4c5a0806a2408f78d80c1a69068e72a02869240869398481789016a5ba0385d2405ad6d80e16e904bcc325285aa4093f3c80c15e901b35e2298562404196680e14490763d528404ea41a81b880a1389010a58a0384b24114b8481e124904e4ce252848a404316080e12090223ed203047a404355f80e11a9020e576120462409875780c1169010e57a03845240a23098ac0e8906ae6aa0283924092f0c80c0de900e0d3a1c836a4081f0680c0ce901bf73229832241ad9a280a0b490594c7e5e02aa404814c80e0a8900be66e18827240a5b178ac094906bc67202824240a5f188ac08e906bd66e02822a40a63198ac0889075cef284021a40a83218ac0589012e4fa038152404bd3d80e04e9022bea20300fa40eb36199a038901364da038092404e93280e00c902aecbe2b001241283d094a0029013c4c2038002401850e8101ae8c04c43a04068a300310e8101928c038c3a0405e2301470e8101348c03cc3a0404a2301a10e8101228c052c3a040482300f50e81011e8c02843a04044a301510e8101028c014c3a0403a2300b70e8100a48c018c3a040262301110e8100928c02ec3a040242300650e81008e8c00443a04020a300c10e8100728c05cc3a040162300270e8100148c060c3a040022300810e8100028c00ac3a040002305757580e1ae8869c67a028682205857180e196886924f2028652205897080e190881635be03862a20b8f0d8201628819b6ae2984b221853088701268810957603847a204355980e10688432d5a07841221c0d0a93a1008810f55e0383ea20a3f0a8ac0d288298c4e2b0272203639187208e886846da028202209371780c076886e65520281d22309f2282c042882b0cae2b003220ac72c8ac0068801d4aa04060a1018d2a81017a840114aa04054a101952a8100f28405f4aa04036a101652a8100c2840414aa04018a1006d2a81005a8403b4aa04012a100d52a810032846846f20286a20700d0c83e16880442eb20784b200c757f89612a801045720384a20073da08a6118801e3c9e4f837a010e3b681e0d8806956ae0282ca00a6f108ac09e80412c1207827201ac58f80a09a8029cc462b026201a414480a08880437c8239013a01023c98e4048806d140e02808a004cd2d80e00e81c1748e0f80320)
    bad (stage46 bad) (Or.inr rfl) (by decide +kernel)

def mask48 : ℕ := mark 14 255 0 mask47 0x600040160014013003c003001c0010058005000c020007400c0008007004c02c0008007004c003002801f01180240090024008400300780070094001006c0130064001006c00700300190004013002c01100040020050004005800600440010008014005400500600020050004001c018006000400500180060004005001800600040050004003c00d001c00100cc0140004020001000f0034007011400900340070014026002400d001c0050098009003400700140e600040010024018000c00d00540010004014004000d00540010004009002c00d000c00d0020007004802f001c00f00c8007003c00300e400a0024009005801600280090024016005800a002401f0048008000400e000c003005001700200010038003000c014007c0010038003005c01e003800c0068001001000f003800c0068005007400c006800101900030120036007c001002c01d003c010000400b007400f004000c0058005001000b00480210004001002001d00840010004004003c0120448013003c026000401200d4001004800f0070002002c003006c0010064010000c00d00a0003000800e003400e000401b00180020020011000c00a0014015001801b0036de4

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage48 {n : ℕ} (bad : Failure n) : Valid n mask48 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0x325120403b3e014d448100e0f8058d1204037be0197448100b2f80155120402a3e004744810082f8064512040193e00234481005ef802f512040143e00d34481004ef8041d1204008be017544810018f8001d1204004be102f9881e182f412f622038523d0ef940844130f42bfc7e2b04b3d04d98180e11ef423a75e1203e3d052d6c80e0a0f42d7cde2b0273d03ab6d87208ef425e4d61201a3d117f278e4062f42e4d122b013bd058d5480e010f40175820404d3c0015608100ecf01df6ba660293c01356081005cf003cd8204006bc00ed60810014f000cc9a040623b00a92681017aec04ac9a0404c3b00452681012eec1395e20383e3b0121268100d2ec026c9a040283b01652681009eec030c9a0401a3b01392681005aec02449a04010bb000b26810010ec03549a04003bb015d04810198e800fc1204060ba003504810160e8006c1204057ba01970481015ae804fc120404cba00d70481012ae8012c120403fba015f048100f2e8055412040343a013b048100cee8041c1204032ba00af048100a2e800f4120401e3a016b0481006ee802ac120400fba00770481003ae8007c1204004ba01670481000ae81e952e2986b390755978a617ce41b548e298533904a58280e144e474d74a84047391d213493a0ece41e56a26602f391b311780a0b4e41956f266023390695b899805ce45077565700b3905655280e024e40234220406b380175088101a4e000dc2204061b8010d0881016ce0057c2204057b8012d0881015ce0055c220403db800cf088100cee00274220403338011d0881008ce0015422040213800c708810066e00674220401338003f0881003ee0027cba040593700f92e810152dc016cba0404e3701312e81012adc034cba0404837000f2e8100d4dc01a4ba04030b7017b2e8100a8dc0284ba04026b700432e810090dc04bcba040113701892e810032dc03acba040063700112e81000adc058cba040003704558a80e194d441bdc207864b50e7544844190d420bdaa0305fb51b4d6480a14ed424a586120523504997980e12ed42d3c6e2b04135115fa081e102d419963a29840351103b781e0d8d41d562e6602e350b932c8ac09ed414556a0381d3570554b83e072d46b66060281c35123fa295405ed470e4aa4e8123587594e99202ed42267361200a3505594980e00ed4029d620406bb40159588101a0d004d5620405f3400175881011ed00325620404434001b588100f2d004dd6204023b4003958810080d004ed6204018b400155881005cd003e41a04066b3012d06810186cc061c1a0405d33003106810162cc01341a0404db300690681010acc02741a0403db300f7068100e4cc05441a04034b3016d068100a6cc06241a0401eb3000d06810066cc019c1a040153300dd06810016cc6d967602868b21157cf81e192c82386fa12064320d9b6d88e174c80ccde61c85bb2084913848168c811e5e203850321aa5cd80a112c8084ee21c840b209711c848100c8412e9a0783932113f6981e0dec8236526120363204d96080e0b0c8090cd21c81cb2085152848070c844ec063901532107f3e8e404ec8292cf62b008321ba1c780a194c41136020385e311c6152a10160c42d3c3e2b04b3104817380e12ac4407c3207848b11b716780a104c412b5a20383a3104bd6480e0d0c41cd6426602731119f538e4092c4c2fe0a0b01631051d4c80e040c4297cfe2b0033105414380e00ac462cc521c03cb0070dbb8a60ecc01ab562660173004258480e1a0bc437d0a07858af1a49b780a160bc42feda07852af04856c80e110bc12659e0383caf71151883e0d2bc2204a2120342f02fb9e8720babc287ca62b0202f04f94f80e062bc443cd639010af10ef998e402abc1056160386bae0b13088201a4b810860a038672e09173580c186b82cfc0a2b058ae0b6b0d8ac120b80d4cb61c847ae1b095480a11cb81205aa038432e0b9f1a8ac0d2b8286c962b0242e04d55580e08eb86b6732028232e0a23278ac084b828dcb22b019ae16e3c7a24042b820bd620305fac0b53018ac158b01155be0384eac12af5c9540eeb012258a0383b2c04a15c80e0c8b0253f1203017ac04e94a80e05cb02465861200e2c05153f80e01ab02ccc2608064ab1aadaa80a18eac1095e20385e2b04297780e172ac1135ba0384f2b1b451880a13aac2e3c362b0422b04856080e0e8ac12257e03838ab0889358480c8ac28fc962b01e2b0a43268ac072ac69370a0281bab027b6c872052ac2465ae1200e2b050d3e80e01cac45fd7639006ab154db095c194a8187592298622a0b4308820184a81085da0385d2a304f4282c152a819b4ce298532a04496c80e138a80e0c861c84baa075dc98a6104a83a9cea2503e2a30df0c82c0c2a869052a0282a2a)
    bad (stage47 bad) (Or.inr rfl) (by decide +kernel)

def mask49 : ℕ := mask48 ||| (0x1004005f98080000084020009f98080000084020009b98000000080020009f8000029012008608b78000029412008608ff0000029412008408f040400000000000827040400200000000827040400200000000827021a40000000000091020a40000400000091021a400004000000900000044040040000000000004040040000000000044040000000002000000120000400c02000000120000401200000000100000401e0042000020000000006042000020000000006042000020000000006804000100a80000000802000100a000000208060001008800000210004018000000040010004018000080000010004010000080040000402000600000921000000000600000121000402000400000900000200000100000000040a00000100000000040a0000010000000004040008830000042400040001 <<< 16103)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage49 {n : ℕ} (bad : Failure n) : Valid n mask49 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0x6d755e0280bca042d6780e01b2810f58e03800ca00b90a8101af2401ec2a0406b49003d0a8101ab241336a20386a4901710a8101a72404cc2a040694900790a81019f2400ec2a040674901ab0a81018d2403ac2a040574901650a81015324039c2a040504900e30a8101252400a42a04047c9019b0a81011d2405742a04046c9011f0a8101192403842a04045c900a30a8101152406642a04043c9015b0a81010d24046c2a0403f49005b0a8100cd2403542a04030c900570a8100b124014c2a040254901490a81008f24042c2a0402349008f0a8100892401442a04021c900130a8100852404242a0401fc900cb0a81007d2405ec2a0400f4901770a8100212405cc2a040014901af488101af2006b5220406b4801ab488101ab2006a5220406a4801a7488101a72006952204069480179488101792005d5220405d48016f4881016f20057d2204057c8015948810159200515220405148013b4881013b2004e5220404e48012d4881012d20049522040494801214881012120047d2204047c8011b4881011b20046522040464801174881011720045522040454800e9488100e920039522040394800df488100df20036d2204036c800cf488100cf20032522040324800b5488100b52002ad220402ac800a9488100a9200275220402748009548810095204c4d0252824c800914881009120023d2204023c806bdcc99808d20022d2204022c800894881008920021d2204021c8005948810059200155220401548004f4881004f200e0eea1c812c8003f4881003f2000e5220400e480025488100252034541a25806c8000d4881000d2000152204001480003488100032000052204000481b0d3e80a1af1c6ad70202868c7036b548721931c2adcae2b04d470abf2d8ac1291c2b0cba2b048c70891228481211c223c8a03047c71ba51880a1131c43fd5639040c71b499b80a0e91c15b5ea038294705757880e0991c15e5de03824c71043268e40911c4abc3a52823c72ef9658460831c40fc963901cc71a89cb80a0591c10758a038054704256080e0091c10a57e03800c71133ce8e40011c044cd20406bc600ed348101a118062cd204065c60051348101951804f4d2040644600ef3481018b1802a4d20404b46005b3481012718020cd204047c6005d348101111805c4d2040414600ad3481010118017cd20403ec60127348100d3181d74e26602746017b3481009718068cd204023c6017d348100811801acd20401dc600e134810075180074d20401c46017f3481006b18025cd204010c601393481000d1803acd204001c6029b20872183146d954a0285ec5034bb287216b140e6e721c854c505318380e0eb143516d225836c502aba88720c3140bef221c818c505916b80e05b140a2cea1c812c50071808101a91003de020405bc400618081016910026e0204050c401458081012d10068e020404ac401918081011910019e0204037c40181808100d910002e020402cc400578081009f1005c602040264401878081004f1004ae0204008c401778081000f10009602040034400838081000b10038602040024400d15e8101a30c064d7a0406643013b5e8101710c04457a04048c3008b5e8101210c14261e03844c301035e8101090c39dc2a110384300815e8100930c06ad7a040244301615e8100830c01cd7a0401e43001b5e8100510c06857a04000c3011b5e8100010c0505520406b4200575481019b0800cd520405dc200f95481016508019552040584201815481015d0802c5520404742012d5481010908054d5204039c20069548100d5080615520403442002d5481009908008552040234200e75481007b080275520401e4200c35481005708062552040114200615481003d0805355204002420089628101af0401558a04064c100e96281017f04012d8a0405f41002d6281013b0406a58a04047c10175628101030401658a0403bc1016b628100ed04038d8a040314101196281008f0403958a0401cc101796281005f04014d8a0400d4100bd6281001b0412566e03868c004a19880e1910012d64e0385cc009010e848171002b6c7e2b051400adf208ac13f002b8c862b04e401b5d7580a12f000d0c221c838c00991448480e10020feaa0302bc00b43398ac0a90043fe8239027c005556b80e083001585a20381c4005756380e053002e6d3e2b0094008cf7480c01f003c1d0a110683f04b19180e16efcbea70e11848bf0271cd862114fc1dd56a298443f092f4280c0defc09ee721c824bf054d6a80e084fc1e94a6660203f05716180e04efc0ceea21c800bf0167448101a2f8040512040613e01594481017cf800b5120405c3e00434481016ef801dd1204050be00e544810138f8049d120404cbe00d744810112f802cd120403bbe)
    bad (stage48 bad) (Or.inr rfl) (by decide +kernel)

def mask50 : ℕ := mark 15 255 0 mask49 0x1c0228009001a00300130016000e0014017800d000e001407380010012002c00680030044000800480180006003400a80010014002c008000d001e003c001802f002c000c0178007001e000c01c800a0012002400b001600140024004802c0014004800b00120010000400700030006005000b8017000600b800400010022000c00a001e001c003000d00010008003c007000c00340004002000f001c009c0020018000601200228003006c003c00800010050003c00800010016007400f80010016005c002000400160048010800100020010002000b0024008400080010010002c009002101e20004009000f004e00480078026000200480078019000600080058003001a00380008019000600080058010001c000400c80030004002c001800d001c000400d800600040064001800a000a0054003000200100044001800a000a006c00100080022000c005000e00080014000801b00060004004800d0010000400200050002004c00080070006000400a000a0002001000c8001000e003400580020012001c000801f003200200038001003e00640040008003e00ac004002e0008003800400250012004800400250012001000380010008003401100020018000800200010008003400d000800040030001000400020010006c8c1

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage50 {n : ℕ} (bad : Failure n) : Valid n mask50 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0x31662040135c01179881003f706bc5d6028595b1ab58480a1536c28bd162b04e5b0a3f498ac1216c6b0456028355b0909898480a96c11264e03826db0675a59980916c6956720280cdb0aef758ac0196c12a5ee03802db0aff798ac0016c05d5ea04064d900477a8101916405e5ea0405fd9004f7a81016964217c4203053d902a91286214964018dea040415901677a8101016403a5ea0403bd901497a8100bf64047dea0402e5900f97a81009f64060dea0401d5900557a810073640165ea04017d909696184804964023dea0400a5900697a81000f640204420406858018310810183600174420405f5800ef1081011f6003cc420403cd8017d108100ed60017c4204023d801111081008160018c4204018d800ed1081005d6000865a04066d70055968101875c02be5a0405d570109968101635c04965a0404dd701419681010b5c05d65a0403dd7001f968100e55c01e65a04034d700b19681007b5c03965a04019d70199968100435c00165a04005d700475c8101a358061d7204064d6010d5c810191580485720405d5601635c81016f580695720405a56008d5c81014158059d7204044d600915c8100e558034d7204037d600d75c81008358019d720401cd6019d5c81007158010d7204013d600855c810049580475720400856001b3a8101955404dcea0405e5501af3a81016154064cea0404b5500353a81012b5405f4ea04048d5013b3a81010554029cea0403a55011f3a8100d154040cea040275501553a81009b5403b4ea04024d500ab3a81007554005cea040165500c53a81000b540174ea04000d500ab30810183500294c20405f540015308100ed5004ecc204018d44821249f405d50036cfa040685300e13e8101834c0484fa04058d3015b3e8101614c012cfa040445300513e8100f34c0244fa04034d300cb3e8100d14c0664fa0402ed3016b3e8100814c0004fa04010d3003b3e8100414c0424fa0400ad300b1648101ad4805a592040695200716481019d48064d9204061d2016f648101634805d592040485200cb6481011f48008592040475200d9648101154806459204043520103648100f748037d9204034d200e5648100914800ed9204023d201416481008d480405920401f5200736481006748013d9204010d20055648100014806bc820405fd000ed2081017d400324820405650013b2081013b400174820403b500039208100c94002ac820402ad0094f3480c05f4005f482040175001592081003940006c8204006d0014b8e8101993c05a63a04064cf017d8e81018f3c00ee3a0405e4f00598e8101733c036e3a040564f01678e81013d3c05c63a0404ecf00bb8e8101093c03663a04040cf00ed8e8100ff3c056e3a0403a4f004b8e8100c93c035e3a0402b4f00e18e8100ab3c00ae3a0401e4f00498e8100733c01763a0401bcf00cb8e8100593c03a63a04014cf016b8e8100393c011e3a040074f00518e81001b3c0144f2040654e08593f848189380344f2040614e00e73c810153387655e24e8534e01153c81013938030cf20404bce154d0e95c105380594f20403e4e00413c8100f5380304f2040394e00573c8100c33804a4f20402f4e00853c8100a93800ccf204027ce00d53c810069380584f2040194e00313c8100553805dcf20400cce06fd1499802d380694f2040064e061f968641ad34022c0a040694d00450281019b3400dc0a040664d006d0281016334010c0a040574d00350281015b34059c0a040524d00b10281012f3401040a04047cd00330281011d3471f4ca840454d01650281010b34055c0a040424d004d028100e33400fc0a040384d018d028100d334058c0a040334d0155028100cb3400f40a04028cd01610281008f34054c0a040234d011b028100853405b40a04014cd015f028100513403f40a04010cd0047028100293405740a04004cd01410281000f346a261a0286b4c0a4f208ac19f31c2f4d60f8674c1b7d4980a15f302a6cce2b04b4c1a592680a11d3021bd5a03043cc05499280e10d30207dba03033cc06ed0099809d3041ad5e390234c05a97a80e07d301cfca27b00fcc04e5a880e1992c216576120624b1b414980a12d2c2a9cce2b0494b08a9d58481092c23a64e1203e4b05818180e0af2c1635fa038274b05a57880e0792c25e7261201a4b04316980e01f2c10f59a038034b0b67638ac0052c1356a603869ca103b8681e1a5280d256e188674a0a6f228ac18328257e520304fca051d9780e13b282abcca2b048ca1aed0780a11f282adcd22b045ca2f397d8461152869a4a2028434a054d8b80e0f32869b49e0282fca083f5e80c0af282bfd1a2b02aca058d7b80e0932868b4de02823ca05957980e0872841af26390214a061d8899807d2816b5ce03818ca)
    bad (stage49 bad) (Or.inr rfl) (by decide +kernel)

def mask51 : ℕ := mask50 ||| (0x827040400200000000827040000200000000000021200000400000091021a40000400000091021a400004000000000000044040040000000000044040040000000000044040040000002000000120000401e02000000020000400e02000000120000401e0042000020000000006042000020000000006002000020000000000006000100a80000000806000100280000020806000000a800000210000018000080040010004018000080040010004008000080040000402000200000921000402000600000921000402000600000820000a00000000000000040a00000100000000040a000001000000000404000983000004040000000883000004240004000981000004200100002401000000028100002401000020028100002400000020008000000080000000480000000080000000480000000080000000000000002040040000000000002040040000030000000040040000030000210400034000040000210400034000044000210400030000004000000080000088000080000080000008000080000080000088000088001000818000000088000000818000000088001 <<< 22515)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage51 {n : ℕ} (bad : Failure n) : Valid n mask51 :=
  batch_sound (book := book) (q := 432) (k := 255)
    (data := 0x51d5a0404d6b00f356810129ac06855a04048eb014b56810121ac03d55a04047eb00a156810113ac05455a04040eb0053568100e9ac02dd5a040296b006356810099ac04455a04024eb00bb56810091ac01955a04023eb001156810083ac05cd5a040166b0015c48101a1a802cf1204065ea0065c4810191a8037f1204058ea0181c481012da804cf1204049ea015bc481011fa804d712040446a0023c4810107a8026712040416a0185c4810101a804df120403eea004fc48100d3a803c712040276a00a3c4810097a8032f1204023ea00a5c4810081a8050f120401dea0009c4810075a803d7120401c6a00a7c481006ba805bf1204010ea007572810183a40635ca0405ee9005d7281016ba40115ca04054e90195728100f3a403f5ca0403ae9017d728100dba40595ca04030e9010572810063a401b5ca04016e900ed7281004ba40355ca0400ce90149388101a9a0007ce20405be8013938810169a005cce204050e8000f3881012fa001b4e20404b6800cb3881012ba004a4e20404a6800b938810119a002a4e2040366800e3388100b3a00634e20402768003b3881009ba00264e20402668002938810089a0203efa03013e8001938810049a0014ce204008e8084f7680c00fa003f4e20400368015b3881000ba00024e2040026801a9168101a39c02ec5a04066670063168101719c00e45a04048e70163168101219c04645a04044e7002b168101099c060c5a04038670159168100939c034c5a0402467014b168100799c03cc5a0401467012f0c81019b980394320406666010b0c810177980084320405966013d0c8101619802a432040576601890c81011d98027c3204042e600550c8101099801ec3204039e600ad0c8100d198006432040336601050c8100999803e4320402366000f0c81007b9805d4320401e6600b10c81004598007432040106601390c81003d9801d432040026601611a8101af9400446a0405fe588abc08f417d94026c6a040556501051a81013b9403446a04047e5009d1a8101039404c46a0403be500931a8100ed94002c6a040316500751a8100ab9401046a04023e5000d1a81007394000c6a0401765012b1a8100359406546a04006e5012b408101a39004650204064640099408101719004b502040516400074081013f900245020404e6401774081012f90026d0204044e400894081010190062d0204038e409918c8480e1900275020402d640127408100af900005020402a6400e74081009f90002d0204020e401a9408100719003ed0204014e401294081005190003502040096401214081001990025dfa0406963016b7e8101a18c0205fa04048e300077e8101158c036dfa040446301157e8100df8c0685fa04024e301277e8100858c012dfa040206300857e81004f8c0445fa04000e31b451580a1a38869a5320286162082fc480c17f8816470a0385f620599c080e17188227f5a0305be21a35c580a143881e9d1e7b04ce21b597c80a0f58828cd6e2b03b620449a880e0e18824be8203037e230ef8c82c0b3882425ce1202a621037088e40a3886dd5d602820e2074d3699806588253d6203017e204a19280e05d88203daa03013e21a654d80a023882666a6120066201496a8101af8404bdaa040626100756a810183840365aa0405be101376a81013184052daa0404b6100b96a81011f84027daa0403e6101956a8100f3840125aa04037e1002f6a8100b984029daa040286100bb6a81009d8400a5aa04023e1000f6a810069840415aa04018e1014f6a8100298400adaa0400361017d1881017d8004ec620404ee00135188101358018b4f26603b6013232494a0ab800294620402960005d1881005d80042eda040625f0181b681017b7c0366da04058df007bb68100f97c03c6da0403adf0049b68100d37c05ceda040285f008db681009f7c0186da04016df0169b68100437c038eda040045f01adb681000f7c021652040665e00039481018f78045e5204060de010d948101617803ce5204057de00bf9481015b78019e520404cde01a59481010978048e520403fde0087948100f37801f652040345e0063948100cf7800be5204032de0187948100a378047e5204026de01159481007978024e520401bde01a79481006378067652040105e01839481003f78023e5204002de00038a81017d74060e2a040535d005b8a81014574054e2a040475d01238a8100ed7405ee2a0402d5d00c38a81008d74024e2a040175d00638a81002d7403ae2a040095d0165988101ad70027662040695c010f988101877000d6620405b5c00879881015f70015662040575c00d59881011d704a4e26440455c0155988100dd70069e6204033dc0175988100cd70011662040235c012d9881008570067e6204019dc)
    bad (stage50 bad) (Or.inr rfl) (by decide +kernel)

def mask52 : ℕ := mark 12 131 0 mask51 0xd0832720e604004502a0791920301c307d01f0d31b43d52881243e116d1432c80b101d06000304c0362d500307010804701f1ee01c00500d0eb04502902304f04805b02e0210480b81001df1f203d0181ee1e800308d0480a106e2461320230430180ab06302f0191850a802200903a08e04800401d01800113403d0130030580d60b316801001a0b30880400080e501b0f300d18117611205804700109509d1180ed04806515907b0050a80480810201552c90cb0260231721151010050510a2034a32

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage52 {n : ℕ} (bad : Failure n) : Valid n mask52 :=
  batch_sound (book := book) (q := 432) (k := 131)
    (data := 0x19e5102019d40021a940807e4a003f910202dd00020d54080473a0b5a7b01c19ca006de74080d01602b79d0202c058028e64080ca0c0067250202382804dba40808f0402ef3502004008060ab408039d609533f01c10738d2abc405001ce129297090253318bb89c1600fc8034afd0202df1805fb54080a4c202d2d502009f0800bb5408008c201ef29020026f022ebe407020aa0b330301c13e68307c04f600f94362b4501406648073c04080978801e30102009220006aa4080cc8402eea902021610078aa408066845ed2db08c0320077eeb4d300780613f15058349f801ca240802e7c0306c1020155e0121df43904d75202eab9982d1a845f9a4060776a3dde6901823b34c332822fb58c0d83e20016277b4880cae0de2040160b0081917848198ac6aa672028392a284f08954061e2dfc3c0a9cdb691019519c240803290f689540c9eaa280d6e180062a085daccd201db6f5c38102b5d321b82052795cf60421520e23270fc1e531531e9c7202b83438e408a62d1c34180b0c0c079a5380f030295e4e007f2031dcba50153b4169015399121a03fab1d00b86bc787023047ec0a9cd2b18011984034b4ec58215c1300640c7d060418a0f0a9c182ba9a7481008a67760301d504090200503c2d0c30cc0604a904fa12022159abe40802884400a30102025220438bd4240288000e2890201e9f000c934080757601820d02008598e5ee949d0384400ba550202d5080a4914080d7322692452a80b8a84cc97c2400c2604f2550c42908825aa44070cc0654f29d01c0ac265a038163ca740502d092a80a1c278a370700ced246fcc24082d490ec6703bc0010ee3cc8900b2001df642bfc5021e588e464a082db46cfa401a4b1870ba10013e2276e84011cc4d0b407a740a0a4019b40a054130c4bd381ca20a40513cd20d46ac814407e96025b5840913f1209c2fb405460006a5300b2016431e6704c3a0812040ba23a6c2da8b85bf3230c240004b46a04064e501434481017ef87535e24e80f38015d2881012ca00334a20402728015d90810084903355de2581aa21765bf8c215c5070b4c24e8331406d50b8a612c3401b64a04058850b1f208200cc0404bce204027e81d4d90a100d598006c6204006e0016f7a8100d9640455720403656011f208100ef400544f20405d4e06d58499806d24048d2204048c8011d4881011d2034ef02238214800194881001920025d1204028be089fa480c16ef40486ca04037bd0077b2810028f40295820405f3c00636081013af055345e5705f30035378872062c000261a04060af011386810040bc306e3e238452e010f4a810198a402354a04054a5086f5080c10e94059d4a040222506ed5f8a611c9005964204023240cb5d589604a9003ce4204006a409997584801890299c522b025a20009c881000880041672040261e0939458480787802c672040111e0e492582a12e70049f420402b9c00e7d081009e70049cda040211b1a5d3a80a04e6c027632040061a005da881005c6001f53204034160021768101524c223e320304790005fa081008e4002bd3a0405d0f0067148100723805f72a040488d00abc0810182300d4c321c83c8c08875980c0662803464a0406b8500d59a8100c2045d642e2f02300003156810193ac038d5a0405e6b)
    bad (stage51 bad) (Or.inr rfl) (by decide +kernel)

def loops : List Route := [
  ⟨1,1,⟨6,-5,⟨1,1,1⟩,⟨0,0,1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,[
      ⟨1,1,⟨⟨2,2,2⟩,⟨9,-3,0⟩,⟨5,5,-4⟩⟩,6,⟨⟨1,144,144⟩,⟨1,648,0⟩,⟨1,360,-288⟩⟩,69525832193⟩]⟩,
  ⟨1,431,⟨6,-5,⟨1,1,-1⟩,⟨0,0,-1⟩,⟨1,1,1⟩,⟨0,0,1⟩⟩,[
      ⟨1,431,⟨⟨2,2,-2⟩,⟨9,-3,0⟩,⟨-5,-5,-4⟩⟩,6,⟨⟨-143,144,-144⟩,⟨1,648,0⟩,⟨-289,-360,-288⟩⟩,69525380897⟩]⟩,
  ⟨1,429,⟨12,-11,⟨1,1,-3⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨1,429,⟨⟨-4,1,-5⟩,⟨12,-9,-3⟩,⟨-20,-10,2⟩⟩,12,⟨⟨-179,-144,-180⟩,⟨-107,432,-108⟩,⟨69,-720,72⟩⟩,275281175401⟩]⟩,
  ⟨1,5,⟨24,-23,⟨1,1,5⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨1,5,⟨⟨-16,5,7⟩,⟨0,-21,9⟩,⟨40,10,14⟩⟩,24,⟨⟨1,-288,126⟩,⟨1,0,162⟩,⟨5,720,252⟩⟩,550158993921⟩]⟩,
  ⟨173,173,⟨36,-35,⟨1,5,1⟩,⟨0,0,1⟩,⟨3,1,1⟩,⟨0,0,1⟩⟩,[
      ⟨173,173,⟨⟨-28,12,4⟩,⟨39,27,6⟩,⟨-5,15,-34⟩⟩,36,⟨⟨-115,-336,48⟩,⟨217,468,72⟩,⟨-187,-60,-408⟩⟩,73554999909⟩]⟩,
  ⟨173,259,⟨36,-35,⟨1,5,-1⟩,⟨0,0,-1⟩,⟨3,1,1⟩,⟨0,0,1⟩⟩,[
      ⟨173,259,⟨⟨-28,13,1⟩,⟨36,27,-9⟩,⟨-20,-10,-34⟩⟩,36,⟨⟨-127,-336,12⟩,⟨109,432,-108⟩,⟨-341,-240,-408⟩⟩,276088065733⟩]⟩,
  ⟨173,345,⟨54,-5,⟨1,5,-3⟩,⟨1,0,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨173,345,⟨⟨-22,2,-22⟩,⟨69,33,-12⟩,⟨65,-55,-16⟩⟩,54,⟨⟨-211,-176,-176⟩,⟨145,552,-96⟩,⟨105,520,-128⟩⟩,75974628205⟩]⟩,
  ⟨1,423,⟨72,-47,⟨1,1,-9⟩,⟨0,1,0⟩,⟨1,7,1⟩,⟨0,0,1⟩⟩,[
      ⟨1,423,⟨⟨-52,-20,-16⟩,⟨75,-57,-6⟩,⟨-55,-35,62⟩⟩,72,⟨⟨-95,-312,-96⟩,⟨-35,450,-36⟩,⟨363,-330,372⟩⟩,78395232117⟩]⟩,
  ⟨1,421,⟨108,-59,⟨1,1,-11⟩,⟨0,1,0⟩,⟨5,1,1⟩,⟨0,0,1⟩⟩,[
      ⟨1,421,⟨⟨-76,-36,-20⟩,⟨123,-81,-6⟩,⟨-65,-45,98⟩⟩,108,⟨⟨-79,-304,-80⟩,⟨-23,492,-24⟩,⟨381,-260,392⟩⟩,83228109353⟩]⟩,
  ⟨5,429,⟨108,-83,⟨5,1,-3⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨5,429,⟨⟨92,5,-25⟩,⟨60,-93,33⟩,⟨-100,-70,-82⟩⟩,108,⟨⟨-95,368,-100⟩,⟨133,240,132⟩,⟨-331,-400,-328⟩⟩,278504415805⟩]⟩,
  ⟨1,3,⟨12,-11,⟨1,1,3⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨1,3,⟨⟨1,1,0⟩,⟨3,-1,0⟩,⟨0,0,2⟩⟩,2,⟨⟨1,216,0⟩,⟨1,648,0⟩,⟨3,0,432⟩⟩,68987913729⟩,
      ⟨1,3,⟨⟨2,-2,2⟩,⟨-6,3,3⟩,⟨10,5,1⟩⟩,6,⟨⟨1,144,144⟩,⟨1,-432,216⟩,⟨3,720,72⟩⟩,137841870337⟩]⟩,
  ⟨1,13,⟨144,-95,⟨1,1,13⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨1,13,⟨⟨1,1,0⟩,⟨3,-1,0⟩,⟨0,0,2⟩⟩,2,⟨⟨1,216,0⟩,⟨1,648,0⟩,⟨13,0,432⟩⟩,68987918849⟩,
      ⟨1,13,⟨⟨8,-40,8⟩,⟨-120,-3,15⟩,⟨40,25,67⟩⟩,72,⟨⟨1,48,48⟩,⟨1,-720,90⟩,⟨13,240,402⟩⟩,550964042241⟩]⟩,
  ⟨5,427,⟨144,-23,⟨5,1,-5⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨5,5,⟨⟨8,0,0⟩,⟨0,-7,-3⟩,⟨0,5,-7⟩⟩,8,⟨⟨5,432,0⟩,⟨-161,0,-162⟩,⟨-373,0,-378⟩⟩,549890034235⟩,
      ⟨5,427,⟨⟨13,5,4⟩,⟨15,3,-12⟩,⟨-20,20,-2⟩⟩,18,⟨⟨5,312,96⟩,⟨1,360,-288⟩,⟨-5,-480,-48⟩⟩,71138235909⟩]⟩,
  ⟨1,85,⟨162,-161,⟨5,5,-7⟩,⟨0,3,2⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨173,89,⟨⟨2,0,1⟩,⟨0,3,0⟩,⟨5,0,-2⟩⟩,3,⟨⟨29,288,144⟩,⟨1,0,0⟩,⟨-55,720,-288⟩⟩,69122847261⟩,
      ⟨1,85,⟨⟨-22,22,14⟩,⟨6,-33,33⟩,⟨-110,-25,-11⟩⟩,54,⟨⟨-47,-176,112⟩,⟨73,48,264⟩,⟨-371,-880,-88⟩⟩,141068028729⟩]⟩,
  ⟨61,247,⟨162,-137,⟨5,-7,-1⟩,⟨0,0,-1⟩,⟨5,7,1⟩,⟨0,0,1⟩⟩,[
      ⟨309,369,⟨⟨-2,0,-1⟩,⟨0,3,0⟩,⟨5,0,-2⟩⟩,3,⟨⟨-123,-288,-144⟩,⟨1,0,0⟩,⟨-63,720,-288⟩⟩,69122843445⟩,
      ⟨61,247,⟨⟨-14,-30,2⟩,⟨30,-9,-39⟩,⟨110,-15,19⟩⟩,54,⟨⟨-67,-112,16⟩,⟨-95,240,-312⟩,⟨759,880,152⟩⟩,141068955405⟩]⟩,
  ⟨1,171,⟨192,-167,⟨5,5,-9⟩,⟨0,2,1⟩,⟨7,1,1⟩,⟨0,0,1⟩⟩,[
      ⟨5,421,⟨⟨-8,0,0⟩,⟨0,-7,-3⟩,⟨0,5,-7⟩⟩,8,⟨⟨-1,-432,0⟩,⟨-65,0,-162⟩,⟨-149,0,-378⟩⟩,549890247281⟩,
      ⟨1,171,⟨⟨-1,-5,10⟩,⟨-15,21,6⟩,⟨50,10,4⟩⟩,24,⟨⟨175,-18,180⟩,⟨103,-270,108⟩,⟨81,900,72⟩⟩,71944441417⟩]⟩,
  ⟨5,415,⟨324,-275,⟨5,1,-17⟩,⟨0,1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨425,13,⟨⟨-8,8,8⟩,⟨36,-3,9⟩,⟨20,25,-11⟩⟩,24,⟨⟨137,-144,144⟩,⟨163,648,162⟩,⟨-185,360,-198⟩⟩,550561798739⟩,
      ⟨5,415,⟨⟨-38,-22,2⟩,⟨-54,27,-27⟩,⟨50,-35,-41⟩⟩,54,⟨⟨-299,-304,16⟩,⟨-431,-432,-216⟩,⟨383,400,-328⟩⟩,141067484805⟩]⟩,
  ⟨197,117,⟨486,-125,⟨7,11,-9⟩,⟨-3,2,0⟩,⟨7,13,1⟩,⟨0,0,1⟩⟩,[
      ⟨1,169,⟨⟨7,-2,-2⟩,⟨-6,3,-6⟩,⟨-10,-10,-1⟩⟩,9,⟨⟨127,336,-96⟩,⟨-209,-288,-288⟩,⟨-233,-480,-48⟩⟩,69927760433⟩,
      ⟨197,117,⟨⟨22,27,-7⟩,⟨66,-27,-21⟩,⟨70,0,44⟩⟩,54,⟨⟨-21,176,-56⟩,⟨-65,528,-168⟩,⟨139,560,352⟩⟩,141069003477⟩]⟩,
  ⟨9,413,⟨576,-575,⟨9,1,-19⟩,⟨0,1,0⟩,⟨3,19,11⟩,⟨-6,1,0⟩⟩,[
      ⟨353,273,⟨⟨4,4,0⟩,⟨3,-1,6⟩,⟨15,-5,-2⟩⟩,8,⟨⟨5,216,0⟩,⟨313,162,324⟩,⟨-87,810,-108⟩⟩,69793882653⟩,
      ⟨9,413,⟨⟨8,-40,8⟩,⟨-105,3,30⟩,⟨-85,-25,-58⟩⟩,72,⟨⟨69,48,48⟩,⟨-401,-630,180⟩,⟨-637,-510,-348⟩⟩,78385814283⟩]⟩,
  ⟨9,423,⟨576,265,⟨9,1,-9⟩,⟨0,1,0⟩,⟨9,7,1⟩,⟨0,0,1⟩⟩,[
      ⟨305,127,⟨⟨-4,1,-3⟩,⟨-12,-1,3⟩,⟨0,-10,-2⟩⟩,8,⟨⟨-163,-216,-162⟩,⟨145,-648,162⟩,⟨-107,0,-108⟩⟩,550024342429⟩,
      ⟨9,423,⟨⟨4,-39,-11⟩,⟨108,-9,27⟩,⟨80,30,-58⟩⟩,72,⟨⟨-3,24,-66⟩,⟨505,648,162⟩,⟨237,480,-348⟩⟩,552172792533⟩]⟩,
  ⟨1,313,⟨864,-335,⟨11,11,-13⟩,⟨0,6,5⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨333,331,⟨⟨-4,1,3⟩,⟨-12,-1,-3⟩,⟨0,10,-2⟩⟩,8,⟨⟨117,-216,162⟩,⟨-119,-648,-162⟩,⟨-77,0,-108⟩⟩,550024419149⟩,
      ⟨1,313,⟨⟨-92,5,25⟩,⟨-60,-93,-33⟩,⟨-100,70,-82⟩⟩,108,⟨⟨-207,-368,100⟩,⟨-287,-240,-132⟩,⟨-559,-400,-328⟩⟩,278504415969⟩]⟩,
  ⟨197,3,⟨1458,-233,⟨7,11,33⟩,⟨-3,2,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨301,319,⟨⟨11,14,2⟩,⟨18,-9,18⟩,⟨50,-10,-13⟩⟩,27,⟨⟨81,176,32⟩,⟨133,288,288⟩,⟨363,800,-208⟩⟩,72346181309⟩,
      ⟨197,3,⟨⟨-22,23,-13⟩,⟨6,33,33⟩,⟨110,20,-16⟩⟩,54,⟨⟨-199,-176,-104⟩,⟨229,48,264⟩,⟨519,880,-128⟩⟩,141067875941⟩]⟩,
  ⟨1,89,⟨3888,337,⟨19,19,-37⟩,⟨0,2,1⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨97,27,⟨⟨-14,-6,-2⟩,⟨-3,9,-12⟩,⟨-25,15,8⟩⟩,18,⟨⟨-11,-336,-48⟩,⟨-59,-72,-288⟩,⟨39,-600,192⟩⟩,71136556881⟩,
      ⟨1,89,⟨⟨28,92,-64⟩,⟨-249,-93,-102⟩,⟨355,-145,-94⟩⟩,216,⟨⟨5,56,-128⟩,⟨-125,-498,-204⟩,⟨147,710,-188⟩⟩,97764721463⟩]⟩,
  ⟨17,429,⟨5184,-5183,⟨7,-25,75⟩,⟨-7,-2,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨225,285,⟨⟨1,1,0⟩,⟨3,-1,0⟩,⟨0,0,2⟩⟩,2,⟨⟨9,216,0⟩,⟨25,648,0⟩,⟨429,0,432⟩⟩,68987947745⟩,
      ⟨33,383,⟨⟨8,12,4⟩,⟨-24,-3,15⟩,⟨-40,15,-11⟩⟩,24,⟨⟨123,144,72⟩,⟨-47,-432,270⟩,⟨-505,-720,-198⟩⟩,550159077275⟩,
      ⟨17,429,⟨⟨-76,44,-4⟩,⟨-57,-21,78⟩,⟨155,95,38⟩⟩,108,⟨⟨-37,-304,-16⟩,⟨259,-228,312⟩,⟨183,620,152⟩⟩,83217808057⟩]⟩,
  ⟨69,191,⟨6912,15889,⟨3,-25,-23⟩,⟨-8,-1,0⟩,⟨0,0,0⟩,⟨0,0,0⟩⟩,[
      ⟨425,395,⟨⟨4,1,-3⟩,⟨12,-1,3⟩,⟨0,-10,-2⟩⟩,8,⟨⟨-37,216,-162⟩,⟨175,648,162⟩,⟨-49,0,-108⟩⟩,550024258149⟩,
      ⟨365,69,⟨⟨8,0,0⟩,⟨0,-7,-3⟩,⟨0,5,-7⟩⟩,8,⟨⟨425,432,0⟩,⟨-149,0,-162⟩,⟨-345,0,-378⟩⟩,549890067147⟩,
      ⟨69,191,⟨⟨103,-5,14⟩,⟨-15,93,42⟩,⟨-70,-70,88⟩⟩,108,⟨⟨357,412,56⟩,⟨-23,-60,168⟩,⟨-181,-280,352⟩⟩,83231287069⟩]⟩,
  ⟨201,73,⟨6912,-6887,⟨33,41,-31⟩,⟨5,-4,0⟩,⟨39,31,1⟩,⟨0,0,1⟩⟩,[
      ⟨129,323,⟨⟨7,-5,2⟩,⟨-15,-3,6⟩,⟨-10,-10,-8⟩⟩,12,⟨⟨129,252,72⟩,⟨-215,-540,216⟩,⟨-217,-360,-288⟩⟩,70330834777⟩,
      ⟨1,315,⟨⟨-8,13,1⟩,⟨24,3,15⟩,⟨-40,-10,14⟩⟩,24,⟨⟨-29,-144,18⟩,⟨331,432,270⟩,⟨-27,-720,252⟩⟩,550158909001⟩,
      ⟨201,73,⟨⟨-88,-92,52⟩,⟨-336,93,-15⟩,⟨80,145,181⟩⟩,216,⟨⟨75,-176,104⟩,⟨-23,-672,-30⟩,⟨265,160,362⟩⟩,553381937811⟩]⟩,
  ⟨277,243,⟨8748,-8219,⟨7,-53,81⟩,⟨-15,-2,0⟩,⟨41,43,1⟩,⟨0,0,1⟩⟩,[
      ⟨385,21,⟨⟨-4,4,-4⟩,⟨3,-9,-6⟩,⟨-25,-5,2⟩⟩,12,⟨⟨-173,-144,-144⟩,⟨-53,108,-216⟩,⟨-537,-900,72⟩⟩,70332795705⟩,
      ⟨305,13,⟨⟨22,-22,-14⟩,⟨6,-33,33⟩,⟨-110,-25,-11⟩⟩,54,⟨⟨151,176,-112⟩,⟨55,48,264⟩,⟨-789,-880,-88⟩⟩,141067934305⟩,
      ⟨277,243,⟨⟨-14,30,-2⟩,⟨-30,-9,-39⟩,⟨-110,-15,19⟩⟩,54,⟨⟨-79,-112,-16⟩,⟨-179,-240,-312⟩,⟨-617,-880,152⟩⟩,141063989125⟩]⟩,
  ⟨105,35,⟨15552,39673,⟨3,-37,1⟩,⟨0,0,1⟩,⟨3,37,1⟩,⟨0,0,1⟩⟩,[
      ⟨349,167,⟨⟨7,-5,-2⟩,⟨-15,-3,-6⟩,⟨10,10,-8⟩⟩,12,⟨⟨55,252,-72⟩,⟨-149,-540,-216⟩,⟨65,360,-288⟩⟩,70332851845⟩,
      ⟨373,429,⟨⟨-38,-18,10⟩,⟨-66,27,-21⟩,⟨10,-45,-41⟩⟩,54,⟨⟨-215,-304,80⟩,⟨-491,-528,-168⟩,⟨-63,80,-328⟩⟩,141063904165⟩,
      ⟨105,35,⟨⟨8,-8,8⟩,⟨39,3,-6⟩,⟨5,25,14⟩⟩,24,⟨⟨267,144,144⟩,⟨499,702,-108⟩,⟨329,90,252⟩⟩,71946561273⟩]⟩,
  ⟨25,195,⟨46656,-14615,⟨5,173,39⟩,⟨-69,2,0⟩,⟨101,7,21⟩,⟨-2,29,0⟩⟩,[
      ⟨425,7,⟨⟨-4,-4,0⟩,⟨3,-1,-6⟩,⟨-15,5,-2⟩⟩,8,⟨⟨-13,-216,0⟩,⟨-137,162,-324⟩,⟨-95,-810,-108⟩⟩,69794795109⟩,
      ⟨133,235,⟨⟨-31,25,4⟩,⟨-45,-9,-36⟩,⟨80,40,-26⟩⟩,54,⟨⟨-243,-248,32⟩,⟨-359,-360,-288⟩,⟨627,640,-208⟩⟩,75974260629⟩,
      ⟨25,195,⟨⟨-92,-20,-20⟩,⟨60,33,-75⟩,⟨100,-125,-17⟩⟩,108,⟨⟨-157,-368,-80⟩,⟨-89,240,-300⟩,⟨85,400,-68⟩⟩,278506800933⟩]⟩]


def mask53 : ℕ := mark 13 29 0 mask52 0x105d06100e48ca02b015ba74e941943d904ec366005068000400c0d0000800c00203602380a40040240020004002a20

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage53 {n : ℕ} (bad : Failure n) : Valid n mask53 :=
  routes_sound (R := loops) bad (stage52 bad) (by decide +kernel)

def mask54 : ℕ := mark 12 170 0 mask53 0x60c700600300100100d0050bf0031441470020ab0d404e0b211b01301204f01f1af04a00106307707801f0780bb05d06103403f10803301604902101804f10d02908100102802e0fc0650ac07403209525910f03300801e00101f03d01f00101e0010b603903f05504b03013a0680d10e302e1420a300100916007404e05502707d00902620b01304b01d0561050c204305301114200401c30d04b1e50cc1ff05b03d03e0f20690ae02a02908a01c22207611917425c0ac00a0b707c0d70390a30720ef08706a0a307d0f210e1751c20fc2270a608b11e12d09015a05b1e003a16c0380e40d10020030010010040cc00500102500300f01303602d002a45

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem stage54 {n : ℕ} (bad : Failure n) : Valid n mask54 :=
  batch_sound (book := book) (q := 432) (k := 172)
    (data := 0x19b0c81005798037f5204004e200f37a81019564056d920406bd2016b4881016b20044e0204026c400f5548100410813d5538f844c01b454e80a0f2f4716e2a6b020b2105b6681e0f4a808cd521c824a400db368101106dc2d53a0f8009b00eb4281002454029eba040254b00cd0a81008b2403ecd204041c601adba8100331402d60204027440b3ba08200b50002ad6204060b40a171e8ac0aab073b50a840690514457286e04a0001a4320406b6600a11a81005f94053e520400ede00f38a8100bd740396620400f5c1b2d08e4614f2801f4220403738050d5080e178340057020403b0c1779bce4a0681a40b5831581f04006b4081017390015d0204003e400e57a8101036401259204021520a0f8882000cf4237d4a0304ba001692281004e6421266b9005a1100d3148100de384dac62550348a013f388100dfa0062f520403be2011db681012f7c02f5520404a42000126810162ec039422040453800a5588100ecd010a5ea0385f2c069d509980bca8057cb204006a6095f9880c13e7002fc8a04052191daf829ac15e580916da2f800130b8bd482000c1006be520404ade00b97a81002f6405fc420406bd800733a81000d540384f20401d4e1bad28e461af281475c20382e3d071dbc8a60087873b6020901c9d019bb68100697c6a149202830db01897a81012f64006cc20403cd401798e8100e33c6965b39185e47000734810163182164db900623d350b3cb5c0de68306d2e23845000043168100019c04fe5a040155701533c81000f38036d8a040174103635e87207a78407c1a078108b093fcc80c15e00192c6b92013800129c4810195a812a642038146200d77a8100716405cd8a040554104793ee3e1aef40d2e9a1c826b1014ba68100787c009d5a040056b007f988100f77003140a0400ecd00cf04810062e821ff3a0303fab5d777c9c619c0405c4fa04018d30101808100891025c422120404000c504810040e868e5639185c1f0039b08100c820014eda0404c5f05992ce3e12b6c06b5720402c56014d628100ab04033412040423a1b39b480a1acb8baa68b9106902000dd481013988031c0a0401e4d00db0481018ee81037538f80082003bc48101afa86a164b91844e200cd028101333401f572040405604e15280e07cb803dc7a040272701719a8101a60404c55a04068eb007b1e8101889cbcc4179101e8f00dd0281017334034c0a0400f4d00d1028101af341275220386a01069d908a615800000572040155600d50281007b340eb40a2f8002e018356810009ac035c0a0402e4d1b159080a0aaad75d5e27186b8100f75c81010358269c039083dae008156810003ac2564839006a00002b56810001ac06155a0406beb049590e3e1aa02be6f2b8f001eaac4392e3a0ea86a8b74b8e029d784b37c98e1ad7653b4c38d80560aad3c2e3400d31257c921d850a0a92149e3213a0031159625862eaa6538eb300456e929f365404738a37d5ce3017e2286866f8b80698947b32e2c13f2e7845c38a852d39c156ae2807f32693616170445897156ae260a80265fd0b890036a88872486c1a4065ade1b8885c4d95a59cd64058acd6ac0a2180101920d0094e00c00080c021c80080)
    bad (stage53 bad) (Or.inr rfl) (by decide +kernel)

set_option maxRecDepth 16384 in
set_option maxHeartbeats 12000000 in
theorem certified : Impossible := by
  intro n bad
  exact finish (bits := mask54) (by decide +kernel) (stage54 bad)

end OddOrbit

namespace OMA.PolygonalOdd

theorem positiveSeed (n : ℕ) : ∃ u v w, OddOrbit.NaturalPoint n u v w := by
  obtain ⟨u,v,w,e,g⟩ := R_OeisA287616_conjecture_R1_H1_R1.main subH1 subH2 n
  obtain ⟨x,y,z,h,p,a,b,c⟩ : ∃ x y z : ℕ, 15*x^2+5*y^2+3*z^2=120*n+23 ∧
      x.gcd (y.gcd z)=1 ∧ x%2=1 ∧ y%2=1 ∧ z%2=1 := by
    by_cases hu : u%2 = 0
    · exact q5 e g hu
    · exact q14 e g (by omega)
  exact OddOrbit.normalize OddOrbit.certified h p a b c

-- Choose the sign of u so that both coordinates of the inverse rotation are integral.
theorem binary (n : ℕ) : ∃ a b z : ℕ, a^2 + 3*b^2 + 3*z*(5*z+1) = 6*n+1 ∧
    (a%3 = 1 ∨ a ≤ 3*b) := by
  obtain ⟨u,v,w,e,_,hu,hv,hw⟩ := positiveSeed n
  obtain ⟨z,rfl⟩ : ∃ z, w = 10*z+1 := ⟨w/10,by omega⟩
  obtain ⟨t,ht,htv⟩ : ∃ t : ℤ, t^2 = (u:ℤ)^2 ∧ (v:ℤ)%4=t%4 := by
    by_cases h : (v:ℤ)%4=(u:ℤ)%4
    · exact ⟨u,rfl,h⟩
    · exact ⟨-(u:ℤ),neg_sq _,by omega⟩
  let a : ℤ := (v+3*t)/4
  let b : ℤ := (v-t)/4
  have ha : 4*a = v+3*t := by dsimp [a]; omega
  have hb : 4*b = v-t := by dsimp [b]; omega
  refine ⟨a.natAbs,b.natAbs,z,?_,by omega⟩
  have eq : 15*(u:ℤ)^2+5*(v:ℤ)^2+3*(10*(z:ℤ)+1)^2=120*(n:ℤ)+23 := by exact_mod_cast e
  have he : (a.natAbs:ℤ)^2+3*(b.natAbs:ℤ)^2+3*(z:ℤ)*(5*z+1)=6*(n:ℤ)+1 := by
    simp only [Int.natCast_natAbs,sq_abs]
    have h1 := congrArg (fun x : ℤ => x^2) ha
    have h2 := congrArg (fun x : ℤ => x^2) hb
    linarith only [h1,h2,ht,eq]
  exact_mod_cast he

end OMA.PolygonalOdd

theorem OMA.solution : OMA.R_OeisA287616_conjecture_R3.H2 := by
  intro n a b z _ _ gap
  obtain ⟨c,d,w,h,exit⟩ := OMA.PolygonalOdd.binary n
  exact ⟨c,d,w,h,by omega⟩
