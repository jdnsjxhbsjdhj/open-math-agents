import OMAReductions.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1
import Mathlib

-- Credit: @Cylonyx

/-!
The ramified branch with one exponent equal to five has two different
constraints. For repeated exponent five, cancelling the factor five from
the quintic cofactor gives a congruence modulo the full sum of the bases.
For output exponent five, the two powered summands give a strict bound
on the product of their bases. Both cases retain the second-order
ramified congruence and cofactor square witness.
-/

namespace OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H1_R1

private theorem sum_dvd_pow_add_pow {u v p : ℕ} (hp : Odd p) :
    u + v ∣ u ^ p + v ^ p := by
  have hz : ((u + v : ℕ) : ℤ) ∣ (u : ℤ) ^ p - (-(v : ℤ)) ^ p := by
    simpa [Int.natCast_add, sub_neg_eq_add] using
      sub_dvd_pow_sub_pow (u : ℤ) (-(v : ℤ)) p
  rw [hp.neg_pow, sub_neg_eq_add] at hz
  exact_mod_cast hz

private theorem quintic_congruence {u v r t : ℕ} (hpos : 0 < u + v)
    (h5 : 5 ∣ u + v) (he : (u ^ 5 + v ^ 5) / (u + v) = 5 * t ^ r) :
    (u * v) ^ 2 ≡ t ^ r [MOD u + v] := by
  let L := u + v
  have hprod : u ^ 5 + v ^ 5 = L * (5 * t ^ r) := by
    rw [← he]
    exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow (by decide))).symm
  have hpol : L * (5 * t ^ r + 5 * (u * v) * L ^ 2) =
      L * (L ^ 4 + 5 * (u * v) ^ 2) := by
    rw [Nat.mul_add, ← hprod]
    dsimp [L]
    ring
  have hpol' : (5 : ℤ) * (t : ℤ) ^ r + 5 * ((u : ℤ) * v) * (L : ℤ) ^ 2 =
      (L : ℤ) ^ 4 + 5 * ((u : ℤ) * v) ^ 2 := by
    exact_mod_cast Nat.eq_of_mul_eq_mul_left hpos hpol
  obtain ⟨j, hj⟩ := h5
  have hj' : (L : ℤ) = 5 * (j : ℤ) := by exact_mod_cast hj
  apply Nat.modEq_iff_dvd.mpr
  have hdiv : (L : ℤ) ∣ (t : ℤ) ^ r - ((u : ℤ) * v) ^ 2 := by
    refine ⟨(j : ℤ) * (L : ℤ) ^ 2 - (u : ℤ) * v * L, ?_⟩
    apply mul_left_cancel₀ (a := (5 : ℤ)) (by decide)
    linear_combination hpol' + (L : ℤ) ^ 3 * hj'
  exact_mod_cast hdiv

private theorem bound_with_fifth_power {u v C p : ℕ}
    (hu : 0 < u) (hv : 0 < v) (hC : 0 < C) (hp : 7 ≤ p)
    (he : u ^ p + v ^ p = C ^ 5) : (u * v) ^ 2 < C ^ 3 := by
  have hu' : u ^ p < C ^ 5 := by have := pow_pos hv p; omega
  have hv' : v ^ p < C ^ 5 := by have := pow_pos hu p; omega
  have hprod : (u * v) ^ p < C ^ 10 := by
    rw [mul_pow, show (10 : ℕ) = 5 + 5 by decide, pow_add]
    exact Nat.mul_lt_mul_of_lt_of_lt hu' hv'
  apply (Nat.pow_lt_pow_iff_left (by omega : p ≠ 0)).mp
  calc
    ((u * v) ^ 2) ^ p = ((u * v) ^ p) ^ 2 := pow_right_comm _ _ _
    _ < (C ^ 10) ^ 2 := Nat.pow_lt_pow_left hprod (by decide)
    _ = C ^ 20 := (pow_mul _ _ _).symm
    _ ≤ C ^ (3 * p) := Nat.pow_le_pow_right hC (by omega)
    _ = (C ^ 3) ^ p := pow_mul _ _ _

private theorem second_order (x d : ℤ) (n : ℕ) :
    ∃ R : ℤ, (x + d) ^ (n + 2) = x ^ (n + 2) + (n + 2 : ℕ) * x ^ (n + 1) * d +
      ((n + 2).choose 2 : ℤ) * x ^ n * d ^ 2 + d ^ 3 * R := by
  induction n with
  | zero => exact ⟨0, by norm_num; ring⟩
  | succ n ih =>
      obtain ⟨R, hR⟩ := ih
      have hchoose : (n.succ + 2).choose 2 = (n + 2) + (n + 2).choose 2 := by
        change ((n + 2) + 1).choose (1 + 1) = _
        rw [Nat.choose_succ_succ', Nat.choose_one_right]
      refine ⟨((n + 2).choose 2 : ℤ) * x ^ n + (x + d) * R, ?_⟩
      change (x + d) ^ ((n + 2) + 1) = x ^ ((n + 2) + 1) +
        (n.succ + 2 : ℕ) * x ^ ((n + 1) + 1) * d +
        ((n.succ + 2).choose 2 : ℤ) * x ^ (n + 1) * d ^ 2 + d ^ 3 * _
      rw [pow_succ (x + d) (n + 2), hR, pow_succ x (n + 2), hchoose]
      simp only [Nat.succ_eq_add_one, Nat.cast_add, Nat.cast_one]
      rw [show n + 2 = (n + 1) + 1 by omega, pow_succ x (n + 1), pow_succ x n]
      ring

private theorem cofactor_mod_sum {u v p r t : ℕ} (hp : Odd p) (hp2 : 2 ≤ p)
    (hd : 0 < u + v) (hpd : p ∣ u + v)
    (he : (u ^ p + v ^ p) / (u + v) = p * t ^ r) :
    (t ^ r ≡ v ^ (p - 1) [MOD u + v]) ∧
    (t ^ r + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)]) := by
  let d : ℤ := (u : ℤ) + v
  have hd0 : d ≠ 0 := by dsimp [d]; exact_mod_cast hd.ne'
  have hprod : d * ((p : ℤ) * (t : ℤ) ^ r) = (u : ℤ) ^ p + (v : ℤ) ^ p := by
    dsimp [d]
    exact_mod_cast (show (u + v) * (p * t ^ r) = u ^ p + v ^ p by
      rw [← he]
      exact Nat.mul_div_cancel' (sum_dvd_pow_add_pow hp))
  obtain ⟨j, hj⟩ := hpd
  have hjZ : d = (p : ℤ) * (j : ℤ) := by dsimp [d]; exact_mod_cast hj
  obtain ⟨k, hk⟩ := hp
  have hpOdd : Odd p := ⟨k, hk⟩
  have hchoose : p.choose 2 = p * k := by
    rw [Nat.choose_two_right, show p - 1 = 2 * k by omega]
    rw [show p * (2 * k) = p * k * 2 by ring]
    simp
  have hn : p = (p - 2) + 2 := by omega
  have hpred : p - 1 = (p - 2) + 1 := by omega
  have hEven : Even (p - 1) := ⟨k, by omega⟩
  obtain ⟨R, hR⟩ := second_order (-(v : ℤ)) d (p - 2)
  have hu : -(v : ℤ) + d = u := by dsimp [d]; ring
  rw [hu, ← hn, ← hpred, hpOdd.neg_pow, hEven.neg_pow, hchoose] at hR
  push_cast at hR
  have hcoef : (p : ℤ) * (t : ℤ) ^ r = (p : ℤ) * (v : ℤ) ^ (p - 1) +
      (p : ℤ) * (d * ((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R)) := by
    apply mul_left_cancel₀ hd0
    linear_combination hprod + hR + d ^ 2 * R * hjZ
  have hcancel : (t : ℤ) ^ r = (v : ℤ) ^ (p - 1) +
      d * ((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R) := by
    apply mul_left_cancel₀ (a := (p : ℤ)) (by exact_mod_cast hpOdd.pos.ne')
    linear_combination hcoef
  constructor
  · apply Nat.modEq_iff_dvd.mpr
    refine ⟨-((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R), ?_⟩
    push_cast
    change (v : ℤ) ^ (p - 1) - (t : ℤ) ^ r =
      d * -((k : ℤ) * (-(v : ℤ)) ^ (p - 2) + (j : ℤ) * R)
    linear_combination -hcancel
  · have hOddPred : Odd (p - 2) := ⟨k - 1, by omega⟩
    have hkDiv : (p - 1) / 2 = k := by omega
    have hjDiv : (u + v) / p = j := by rw [hj, Nat.mul_div_cancel_left _ hpOdd.pos]
    rw [hkDiv, hjDiv]
    rw [hOddPred.neg_pow] at hcancel
    apply Nat.modEq_iff_dvd.mpr
    refine ⟨-R, ?_⟩
    push_cast
    change (v : ℤ) ^ (p - 1) - ((t : ℤ) ^ r + (k : ℤ) * (v : ℤ) ^ (p - 2) * d) =
      d * (j : ℤ) * -R
    linear_combination -hcancel

private theorem square_from_cofactor {m v p r t : ℕ} (hp : Odd p) (hr : Odd r)
    (ht : t.Coprime m) (hmod : t ^ r ≡ v ^ (p - 1) [MOD m]) :
    ∃ z : ZMod m, z ^ 2 = (t : ZMod m) := by
  let V : ZMod m := v
  let T : ZMod m := t
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hi' : p - 1 = i * 2 := by omega
  have hj' : r = j * 2 + 1 := by omega
  have hcast : T ^ r = V ^ (p - 1) := by
    simpa only [V, T, Nat.cast_pow] using
      (ZMod.natCast_eq_natCast_iff _ _ _).mpr hmod
  let D := T ^ j
  have hD : IsUnit D := ((ZMod.isUnit_iff_coprime t m).mpr ht).pow _
  have hrel : (V ^ i) ^ 2 = T * D ^ 2 := by
    rw [← pow_mul V i 2, ← hi', ← hcast, hj', pow_succ, pow_mul T j 2, mul_comm]
  refine ⟨V ^ i * D⁻¹, ?_⟩
  calc
    (V ^ i * D⁻¹) ^ 2 = (V ^ i) ^ 2 * (D⁻¹) ^ 2 := mul_pow _ _ _
    _ = T * (D * D⁻¹) ^ 2 := by rw [hrel, mul_pow]; ring
    _ = T := by rw [ZMod.mul_inv_of_unit D hD, one_pow, mul_one]

private theorem odd_square_mod_eight :
    ∀ z : ZMod 8, z.val % 2 = 1 → z ^ 2 = 1 := by decide

private theorem cofactor_mod_eight {p r v t : ℕ} (hp : Odd p) (hr : Odd r)
    (hv : v % 2 = 1) (ht : t % 2 = 1) (hc : t ^ r ≡ v ^ (p - 1) [MOD 8]) :
    t % 8 = 1 := by
  have odd_cast {a : ℕ} (ha : a % 2 = 1) : (a : ZMod 8).val % 2 = 1 := by
    simpa only [ZMod.val_natCast, Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 8)] using ha
  obtain ⟨i, hi⟩ := hp
  obtain ⟨j, hj⟩ := hr
  have hcast : (t : ZMod 8) ^ r = (v : ZMod 8) ^ (p - 1) := by
    simpa only [Nat.cast_mul, Nat.cast_pow] using (ZMod.natCast_eq_natCast_iff _ _ _).mpr hc
  have hvPow : (v : ZMod 8) ^ (p - 1) = 1 := by
    rw [show p - 1 = 2 * i by omega, pow_mul, odd_square_mod_eight _ (odd_cast hv), one_pow]
  have htPow : (t : ZMod 8) ^ r = (t : ZMod 8) := by
    rw [show r = 2 * j + 1 by omega, pow_succ, pow_mul, odd_square_mod_eight _ (odd_cast ht),
      one_pow, one_mul]
  rw [hvPow, htPow] at hcast
  change t % 8 = 1 % 8
  exact (ZMod.natCast_eq_natCast_iff t 1 8).mp (by simpa using hcast)

/-- The repeated exponent is five, with the divided cofactor congruence. -/
def H1 : Prop :=
  ∀ u v r s t : ℕ, 0 < u → 0 < v → u.Coprime v →
    r.Prime → 5 ≤ r → r ≠ 5 →
    5 ∣ u + v → 5 ∣ s → 5 ^ (r - 1) ∣ u + v → (u + v) * 5 = s ^ r →
    5 ≤ s → ¬ 5 ∣ t → 11 ≤ t → t % 10 = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 10 ∣ q - 1) →
    5 ^ 5 * t ^ r < (s ^ 4) ^ r → t < s ^ 4 →
    (s ^ 4) ^ r ≤ 2 ^ 4 * 5 ^ 5 * t ^ r →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ r ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u * v) ^ 2 ≡ t ^ r [MOD u + v] →
    t ^ r + 2 * v ^ 3 * (u + v) ≡ v ^ 4 [MOD (u + v) * ((u + v) / 5)] →
    (∃ z : ZMod (u + v), z ^ 2 = (t : ZMod (u + v))) →
    (v % 2 = 1 → 32 ∣ u + v → t % 8 = 1) →
    (u ^ 5 + v ^ 5) / (u + v) ≠ 5 * t ^ r

/-- The output exponent is five, with a strict product bound. -/
def H2 : Prop :=
  ∀ u v p s t : ℕ, 0 < u → 0 < v → u.Coprime v → p.Prime → 7 ≤ p →
    p ∣ u + v → p ∣ s → p ^ 4 ∣ u + v → (u + v) * p = s ^ 5 →
    p ≤ s → ¬ p ∣ t → 2 * p + 1 ≤ t → t % (2 * p) = 1 → t % 2 = 1 →
    u.Coprime s → v.Coprime s → s.Coprime t →
    (∀ q : ℕ, q.Prime → q ∣ t → 2 * p ∣ q - 1) →
    p ^ p * t ^ 5 < (s ^ (p - 1)) ^ 5 → t < s ^ (p - 1) →
    (s ^ (p - 1)) ^ 5 ≤ 2 ^ (p - 1) * p ^ p * t ^ 5 →
    ((u % 2 = 1 ∧ v % 2 = 1 ∧ 2 ∣ s ∧ 2 ^ 5 ∣ u + v ∧ 32 ∣ u + v) ∨
      (u % 2 ≠ v % 2 ∧ s % 2 = 1)) →
    (u * v) ^ 2 < (s * t) ^ 3 →
    t ^ 5 ≡ v ^ (p - 1) [MOD u + v] →
    t ^ 5 + ((p - 1) / 2) * v ^ (p - 2) * (u + v) ≡
      v ^ (p - 1) [MOD (u + v) * ((u + v) / p)] →
    (∃ z : ZMod (u + v), z ^ 2 = (t : ZMod (u + v))) →
    (v % 2 = 1 → 32 ∣ u + v → t % 8 = 1) →
    (u ^ p + v ^ p) / (u + v) ≠ p * t ^ 5

theorem main : H1 → H2 → OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1.H1 := by
  intro h1 h2 u v p r s t hu hv huv hp hp5 hr hr5 hne hf hsum hsp hdp hlin hs htp ht htmod hto
    hus hvs hst hts hlower htlt hupper hpar he
  have hpOdd := hp.odd_of_ne_two (by omega)
  have hrOdd := hr.odd_of_ne_two (by omega)
  obtain ⟨hc, hc2⟩ := cofactor_mod_sum hpOdd (by omega) (by omega) hsum he
  have hdvd : u + v ∣ s ^ r := ⟨p, hlin.symm⟩
  have htUnit := (hst.symm.pow_right r).coprime_dvd_right hdvd
  have hsquare := square_from_cofactor hpOdd hrOdd htUnit hc
  have hmod8 (hvOdd : v % 2 = 1) (h32 : 32 ∣ u + v) : t % 8 = 1 :=
    cofactor_mod_eight hpOdd hrOdd hvOdd hto (hc.of_dvd ((by decide : 8 ∣ 32).trans h32))
  rcases hf with h | h
  · subst p
    exact h1 u v r s t hu hv huv hr hr5 hne hsum hsp hdp hlin hs htp ht htmod hto hus hvs hst
      hts hlower htlt hupper hpar (quintic_congruence (by omega) hsum he)
      hc2 hsquare hmod8 he
  · subst r
    have hp7 : 7 ≤ p := by
      have := Nat.odd_iff.mp hpOdd
      omega
    have hprod : u ^ p + v ^ p = (s * t) ^ 5 := by
      calc
        u ^ p + v ^ p = (u + v) * (p * t ^ 5) := by
          rw [← he]
          exact (Nat.mul_div_cancel' (sum_dvd_pow_add_pow hpOdd)).symm
        _ = (s * t) ^ 5 := by rw [← mul_assoc, hlin, mul_pow]
    have hbound := bound_with_fifth_power hu hv (Nat.mul_pos (by omega) (by omega)) hp7 hprod
    exact h2 u v p s t hu hv huv hp hp7 hsum hsp hdp hlin hs htp ht htmod hto hus hvs hst
      hts hlower htlt hupper hpar hbound hc hc2 hsquare hmod8 he

end OMA.R_BealConjecture_beal_conjecture_R3_H4_R1_H4_R1_H1_R1
