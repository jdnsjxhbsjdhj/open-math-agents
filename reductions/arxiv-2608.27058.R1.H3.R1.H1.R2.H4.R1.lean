import OMAReductions.R_arxiv_2608_27058_R1_H3_R1_H1_R2
import Mathlib

-- Credit: @bigdegenenergy

/-! The determinant test reduces to a finite prime range, a finite exponent range,
 and the remaining simultaneous lifts of alternating half-range sums. -/

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1

open Finset

private def shortMoment (p b n : ℕ) : ZMod (p ^ 2) :=
  ∑ j ∈ range p, (-1) ^ j * (2 * (j : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) - p) ^ n

private def halfMoment (p n : ℕ) : ZMod (p ^ 2) :=
  ∑ i ∈ range (p / 2), (-1) ^ (i + 1) * ((i + 1 : ℕ) : ZMod (p ^ 2)) ^ n

private theorem sum_split_middle {R : Type*} [AddCommMonoid R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ range (2 * m + 1), f i) =
      f m + ∑ i ∈ range m, (f (m - 1 - i) + f (m + (i + 1))) := by
  rw [show 2 * m + 1 = m + (m + 1) by omega, sum_range_add, sum_range_succ',
    sum_add_distrib, sum_range_reflect]
  simp [add_comm, add_left_comm]

private theorem sum_split_first {R : Type*} [AddCommGroup R] (f : ℕ → R) (m : ℕ) :
    (∑ i ∈ range (2 * m + 1), f i) =
      f 0 + ∑ i ∈ range m, (f (i + 1) + f (2 * m - i)) := by
  rw [sum_range_succ', show 2 * m = m + m by omega, sum_range_add, sum_add_distrib]
  rw [add_comm _ (f 0), add_left_cancel_iff, add_left_cancel_iff]
  rw [← sum_range_reflect (fun i => f (m + i + 1)) m]
  apply sum_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  congr 1
  omega

private theorem short_even {p n : ℕ} (hp : Odd p) (hn : n ≠ 0) (he : Even n) :
    shortMoment p 1 n = (2 * (-1) ^ (p / 2) * 2 ^ n) * halfMoment p n := by
  obtain ⟨m, rfl⟩ := hp
  let R := ZMod ((2 * m + 1) ^ 2)
  let f : ℕ → R := fun i => (-1) ^ i * (2 * (i : R) + 1 - (2 * m + 1 : ℕ)) ^ n
  change (∑ i ∈ range (2 * m + 1), f i) = _
  have hm : (2 * m + 1) / 2 = m := by omega
  rw [sum_split_middle, halfMoment, hm]
  have hpR : ((2 * m + 1 : ℕ) : R) = 2 * (m : R) + 1 := by
    rw [Nat.cast_add (2 * m) 1, Nat.cast_mul 2 m, Nat.cast_two, Nat.cast_one]
  have mid : f m = 0 := by
    dsimp [f]
    rw [hpR]
    rw [show (2 * (m : R) + 1 - (2 * (m : R) + 1)) = 0 by ring, zero_pow hn, mul_zero]
  rw [mid, zero_add, mul_sum]
  apply sum_congr rfl
  intro i hi
  have hi := mem_range.mp hi
  have eq : ((m - 1 - i : ℕ) : R) + ((i + 1 : ℕ) : R) = (m : R) := by
    rw [← Nat.cast_add, show m - 1 - i + (i + 1) = m by omega]
  have sign : (-1 : R) ^ (m - 1 - i) = (-1) ^ (m + (i + 1)) := by
    rw [show m + (i + 1) = (m - 1 - i) + 2 * (i + 1) by omega, pow_add, pow_mul]
    simp
  have leftBase : 2 * ((m - 1 - i : ℕ) : R) + 1 - ((2 * m + 1 : ℕ) : R) =
      -(2 * ((i + 1 : ℕ) : R)) := by
    rw [hpR]
    linear_combination 2 * eq
  have rightBase : 2 * ((m + (i + 1) : ℕ) : R) + 1 - ((2 * m + 1 : ℕ) : R) =
      2 * ((i + 1 : ℕ) : R) := by
    rw [hpR, Nat.cast_add]
    ring
  change f (m - 1 - i) + f (m + (i + 1)) =
    (2 * (-1 : R) ^ m * 2 ^ n) * ((-1) ^ (i + 1) * ((i + 1 : ℕ) : R) ^ n)
  dsimp only [f]
  rw [sign, leftBase, rightBase, he.neg_pow, pow_add (-1 : R) m (i + 1), mul_pow]
  ring

private theorem add_square_zero {R : Type*} [CommRing R] (c e : R) (h : e ^ 2 = 0)
    (n : ℕ) : (c + e) ^ (n + 1) = c ^ (n + 1) + ((n + 1 : ℕ) : R) * c ^ n * e := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ (c + e), ih, pow_succ c (n+1), pow_succ c n]
    simp only [Nat.cast_succ]
    calc
      _ = c ^ n * c * c + ((n : R) + 1 + 1) * (c ^ n * c) * e +
          ((n : R) + 1) * c ^ n * e ^ 2 := by ring
      _ = _ := by rw [h, mul_zero, add_zero]

private theorem short_odd {p n : ℕ} (hp : Odd p) (hn : 2 ≤ n) (he : Odd (n + 1))
    (hz : halfMoment p n = 0) :
    shortMoment p 0 (n + 1) = 2 * 2 ^ (n + 1) * halfMoment p (n + 1) := by
  obtain ⟨m, rfl⟩ := hp
  let p := 2 * m + 1
  let R := ZMod (p ^ 2)
  let f : ℕ → R := fun i => (-1) ^ i * (2 * (i : R) - (p : R)) ^ (n + 1)
  simp only [shortMoment, Nat.cast_zero, add_zero]
  change (∑ i ∈ range (2 * m + 1), f i) = 2 * 2 ^ (n + 1) * halfMoment p (n + 1)
  have hpSq : (p : R) ^ 2 = 0 := by rw [← Nat.cast_pow, ZMod.natCast_self]
  rw [sum_split_first]
  have first : f 0 = 0 := by
    simp only [f, pow_zero, Nat.cast_zero, mul_zero, zero_sub, one_mul]
    rw [he.neg_pow, show n + 1 = 2 + (n - 1) by omega, pow_add, hpSq, zero_mul, neg_zero]
  rw [first, zero_add]
  have hm : p / 2 = m := by dsimp [p]; omega
  have split : ∀ i ∈ range m, f (i + 1) + f (2 * m - i) =
      (2 * 2 ^ (n + 1) : R) * ((-1) ^ (i + 1) * ((i + 1 : ℕ) : R) ^ (n + 1)) +
      (2 * 2 ^ n * ((n + 1 : ℕ) : R) * (-(p : R))) *
        ((-1) ^ (i + 1) * ((i + 1 : ℕ) : R) ^ n) := by
    intro i hi
    have hi := mem_range.mp hi
    have eq : ((2 * m - i : ℕ) : R) + ((i + 1 : ℕ) : R) = (p : R) := by
      rw [← Nat.cast_add, show 2 * m - i + (i + 1) = p by dsimp [p]; omega]
    have sign : (-1 : R) ^ (2 * m - i) = -((-1) ^ (i + 1)) := by
      rw [show 2 * m - i = (i + 1) + 2 * (m - i - 1) + 1 by omega,
        pow_add _ _ 1, pow_add _ (i + 1), pow_mul]
      simp
      ring
    have rightBase : 2 * ((2 * m - i : ℕ) : R) - (p : R) =
        -(2 * ((i + 1 : ℕ) : R) - (p : R)) := by linear_combination 2 * eq
    dsimp only [f]
    rw [rightBase, he.neg_pow, sign, neg_mul_neg]
    rw [sub_eq_add_neg, add_square_zero _ _ (by rw [neg_sq, hpSq])]
    rw [mul_pow, mul_pow]
    ring
  rw [sum_congr rfl split, sum_add_distrib, ← mul_sum, ← mul_sum]
  rw [halfMoment, hm] at hz ⊢
  rw [hz, mul_zero, add_zero]
private theorem cast_prime_sq (p : ℕ) (z : ℤ) (hd : (p : ℤ) ∣ z) :
    (z : ZMod (p ^ 2)) ^ 2 = 0 := by
  obtain ⟨w, rfl⟩ := hd
  push_cast
  rw [mul_pow, ← Nat.cast_pow, ZMod.natCast_self, zero_mul]

private theorem linear_power {R : Type*} [CommRing R] (z : R) (hz : z ^ 2 = 0)
    (j : ℕ) : (1 + z) ^ j = 1 + (j : R) * z := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, ih, Nat.cast_succ]
    calc
      _ = 1 + ((j : R) + 1) * z + (j : R) * z ^ 2 := by ring
      _ = _ := by rw [hz, mul_zero, add_zero]

private theorem power_lift {p : ℕ} (hp : p.Prime) {a : ℕ} (ha : 2 ≤ a)
    (x j : ℕ) :
    (x : ZMod (p ^ 2)) ^ (a + j * (p - 1)) =
      (x : ZMod (p ^ 2)) ^ a + (j : ZMod (p ^ 2)) *
        ((x : ZMod (p ^ 2)) ^ (a + (p - 1)) - (x : ZMod (p ^ 2)) ^ a) := by
  let y : ZMod (p ^ 2) := x
  change y ^ (a + j * (p - 1)) = y ^ a + (j : ZMod (p ^ 2)) * (y ^ (a + (p - 1)) - y ^ a)
  by_cases hd : p ∣ x
  · have hy : y ^ 2 = 0 := by
      simpa only [y, Int.cast_natCast] using
        cast_prime_sq p (x : ℤ) (Int.natCast_dvd_natCast.mpr hd)
    have hz : y ^ a = 0 := by
      rw [show a = 2 + (a - 2) by omega, pow_add, hy, zero_mul]
    simp [pow_add, hz]
  · have cp : Nat.Coprime x p := ((hp.coprime_iff_not_dvd).mpr hd).symm
    have hmod : (1 : ℕ) ≡ x ^ (p - 1) [MOD p] :=
      (Nat.ModEq.pow_card_sub_one_eq_one hp cp).symm
    have hd' : (p : ℤ) ∣ (x : ℤ) ^ (p - 1) - 1 := by
      simpa only [Int.natCast_pow, Int.natCast_one] using hmod.dvd
    have hz : (y ^ (p - 1) - 1) ^ 2 = 0 := by
      simpa only [y, Int.cast_sub, Int.cast_pow, Int.cast_natCast, Int.cast_one]
        using cast_prime_sq p ((x : ℤ) ^ (p - 1) - 1) hd'
    have lift := linear_power (y ^ (p - 1) - 1) hz j
    rw [show 1 + (y ^ (p - 1) - 1) = y ^ (p - 1) by ring] at lift
    rw [pow_add, mul_comm j, pow_mul, lift, pow_add]
    ring

private def reducePrime (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private theorem prime_dvd_val {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2)) :
    p ∣ x.val ↔ reducePrime p x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [show reducePrime p x = (x.val : ZMod p) from
    (congrArg (reducePrime p) (ZMod.natCast_zmod_val x).symm).trans (map_natCast _ _),
    ZMod.natCast_eq_zero_iff]

/-- Division by the prime on residue representatives divisible by it. -/
private def quotient (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p :=
  ((x.val / p : ℕ) : ZMod p)

private def obstruction (p a : ℕ) : Prop :=
  let d := p - 1
  let x := shortMoment p 1 a
  let y := shortMoment p 0 (a + 1)
  let u := shortMoment p 1 (a + d) - x
  let v := shortMoment p 0 (a + 1 + d) - y
  p ∣ x.val → p ∣ y.val →
    quotient p x * quotient p v ≠ quotient p y * quotient p u ∨
      (quotient p u = 0 ∧ quotient p v = 0 ∧ (quotient p x ≠ 0 ∨ quotient p y ≠ 0))


private theorem short_delta {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (b : ℕ) :
    reducePrime p (shortMoment p b (a + (p - 1)) - shortMoment p b a) = 0 := by
  rw [map_sub, sub_eq_zero]
  simp only [shortMoment, map_sum, map_mul, map_pow, map_neg, map_one]
  apply sum_congr rfl
  intro i _
  have : Fact p.Prime := ⟨hp⟩
  let x : ZMod p := reducePrime p (2 * (i : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) - p)
  change (-1 : ZMod p) ^ i * x ^ (a + (p - 1)) = (-1 : ZMod p) ^ i * x ^ a
  rw [pow_add]
  by_cases hx : x = 0
  · simp [hx, zero_pow (by omega : a ≠ 0)]
  · rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

private theorem short_lift {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (b j : ℕ) :
    shortMoment p b (a + j * (p - 1)) =
      shortMoment p b a + (j : ZMod (p ^ 2)) *
        (shortMoment p b (a + (p - 1)) - shortMoment p b a) := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  simp only [shortMoment, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro i _
  let x : ZMod (p ^ 2) := 2 * (i : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) - p
  change (-1) ^ i * x ^ (a + j * (p - 1)) =
    (-1) ^ i * x ^ a + (j : ZMod (p ^ 2)) * ((-1) ^ i * x ^ (a + (p - 1)) - (-1) ^ i * x ^ a)
  have lift := power_lift hp ha x.val j
  rw [ZMod.natCast_zmod_val] at lift
  rw [lift]
  ring

private theorem linear_restore {p : ℕ} (hp : p.Prime) {x u : ZMod (p ^ 2)} {j : ℕ}
    (hx : p ∣ x.val) (hu : p ∣ u.val)
    (hz : quotient p x + (j : ZMod p) * quotient p u = 0) :
    x + (j : ZMod (p ^ 2)) * u = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have restore (z : ZMod (p ^ 2)) (h : p ∣ z.val) :
      (p : ZMod (p ^ 2)) * ((z.val / p : ℕ) : ZMod (p ^ 2)) = z := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]
  have hz' : ((x.val / p + j * (u.val / p) : ℕ) : ZMod p) = 0 := by
    simp only [Nat.cast_add, Nat.cast_mul]
    exact hz
  have hd := (ZMod.natCast_eq_zero_iff _ _).mp hz'
  have hdiv : p ^ 2 ∣ p * (x.val / p + j * (u.val / p)) := by
    nth_rewrite 1 [pow_two]
    exact Nat.mul_dvd_mul_left p hd
  have z := (ZMod.natCast_eq_zero_iff _ _).mpr hdiv
  push_cast at z
  calc
    x + (j : ZMod (p ^ 2)) * u =
      (p : ZMod (p ^ 2)) * ((x.val / p : ℕ) : ZMod (p ^ 2)) +
        (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((u.val / p : ℕ) : ZMod (p ^ 2))) := by
      rw [restore x hx, restore u hu]
    _ = 0 := by linear_combination z

private theorem common_root {F : Type*} [Field F] (x y u v : F)
    (h : ¬ (x * v ≠ y * u ∨ (u = 0 ∧ v = 0 ∧ (x ≠ 0 ∨ y ≠ 0)))) :
    ∃ t : F, x + t * u = 0 ∧ y + t * v = 0 := by
  have det : x * v = y * u := by by_contra hd; exact h (Or.inl hd)
  by_cases hu : u = 0
  · by_cases hv : v = 0
    · have hx : x = 0 := by by_contra hx; exact h (Or.inr ⟨hu, hv, Or.inl hx⟩)
      have hy : y = 0 := by by_contra hy; exact h (Or.inr ⟨hu, hv, Or.inr hy⟩)
      exact ⟨0, by simp [hx], by simp [hy]⟩
    · have hx : x = 0 := by
        rw [hu, mul_zero] at det
        exact (mul_eq_zero.mp det).resolve_right hv
      exact ⟨-y / v, by simp [hx, hu], by rw [div_mul_cancel₀ _ hv, add_neg_cancel]⟩
  · refine ⟨-x / u, by rw [div_mul_cancel₀ _ hu, add_neg_cancel], ?_⟩
    field_simp [hu]
    linear_combination -det

private theorem lift_of_failure {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a)
    (h : ¬ obstruction p a) :
    ∃ j : Fin p, shortMoment p 1 (a + j.val * (p - 1)) = 0 ∧
      shortMoment p 0 (a + j.val * (p - 1) + 1) = 0 := by
  let x := shortMoment p 1 a
  let y := shortMoment p 0 (a + 1)
  let u := shortMoment p 1 (a + (p - 1)) - x
  let v := shortMoment p 0 (a + 1 + (p - 1)) - y
  change ¬ (p ∣ x.val → p ∣ y.val →
    quotient p x * quotient p v ≠ quotient p y * quotient p u ∨
      (quotient p u = 0 ∧ quotient p v = 0 ∧ (quotient p x ≠ 0 ∨ quotient p y ≠ 0))) at h
  push Not at h
  obtain ⟨dx, dy, bad⟩ := h
  have du : p ∣ u.val := (prime_dvd_val hp u).2 (short_delta hp ha 1)
  have dv : p ∣ v.val := (prime_dvd_val hp v).2 (short_delta hp (by omega : 2 ≤ a + 1) 0)
  have : Fact p.Prime := ⟨hp⟩
  have : NeZero p := ⟨hp.ne_zero⟩
  have bad' : ¬ (quotient p x * quotient p v ≠ quotient p y * quotient p u ∨
      (quotient p u = 0 ∧ quotient p v = 0 ∧ (quotient p x ≠ 0 ∨ quotient p y ≠ 0))) := by
    push Not
    exact bad
  obtain ⟨t, ht, ht'⟩ := common_root _ _ _ _ bad'
  refine ⟨⟨t.val, ZMod.val_lt t⟩, ?_, ?_⟩
  · rw [short_lift hp ha]
    apply linear_restore hp dx du
    rw [ZMod.natCast_zmod_val]
    exact ht
  · rw [show a + t.val * (p - 1) + 1 = a + 1 + t.val * (p - 1) by omega,
      short_lift hp (by omega : 2 ≤ a + 1)]
    apply linear_restore hp dy dv
    rw [ZMod.natCast_zmod_val]
    exact ht'

private def alternatingPower {R : Type*} [CommRing R] (m n : ℕ) : R :=
  ∑ i ∈ range m, (-1) ^ (i + 1) * ((i + 1 : ℕ) : R) ^ n

private theorem paired_power_sums {R : Type*} [CommRing R] (k : ℕ) :
    alternatingPower (2 * k) 1 = (k : R) ∧
      alternatingPower (2 * k) 2 = (k : R) * (2 * (k : R) + 1) := by
  induction k with
  | zero => simp [alternatingPower]
  | succ k ih =>
    have term (n : ℕ) : (alternatingPower (2 * (k + 1)) n : R) =
        alternatingPower (2 * k) n - ((2 * k + 1 : ℕ) : R) ^ n + ((2 * k + 2 : ℕ) : R) ^ n := by
      unfold alternatingPower
      rw [show 2 * (k + 1) = 2 * k + 1 + 1 by omega, sum_range_succ, sum_range_succ]
      rw [show (-1 : R) ^ (2 * k + 1) = -1 by rw [pow_add, pow_mul]; simp,
        show (-1 : R) ^ (2 * k + 1 + 1) = 1 by
          rw [show 2 * k + 1 + 1 = 2 * (k + 1) by omega, pow_mul]
          simp]
      ring
    constructor
    · rw [term, ih.1, pow_one, pow_one]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      ring
    · rw [term, ih.2]
      simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
      ring

private theorem unpaired_power_sums {R : Type*} [CommRing R] (k : ℕ) :
    alternatingPower (2 * k + 1) 1 = -((k : R) + 1) ∧
      alternatingPower (2 * k + 1) 2 = -((k : R) + 1) * (2 * (k : R) + 1) := by
  have term (n : ℕ) : (alternatingPower (2 * k + 1) n : R) =
      alternatingPower (2 * k) n - ((2 * k + 1 : ℕ) : R) ^ n := by
    unfold alternatingPower
    rw [sum_range_succ, pow_add (-1 : R) (2 * k), pow_mul]
    simp [sub_eq_add_neg, neg_mul]
  have pairs := paired_power_sums (R := R) k
  constructor
  · rw [term, pairs.1, pow_one]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring
  · rw [term, pairs.2]
    simp only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat]
    ring

private theorem half_prime_lift {p a : ℕ} (hp : p.Prime) (ha : 0 < a) (j : ℕ) :
    reducePrime p (halfMoment p (a + j * (p - 1))) = alternatingPower (p / 2) a := by
  have : Fact p.Prime := ⟨hp⟩
  simp only [halfMoment, alternatingPower, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
  apply sum_congr rfl
  intro i _
  let x := ((i + 1 : ℕ) : ZMod p)
  change (-1 : ZMod p) ^ (i + 1) * x ^ (a + j * (p - 1)) = (-1) ^ (i + 1) * x ^ a
  by_cases hx : x = 0
  · rw [hx, zero_pow (by omega : a + j * (p - 1) ≠ 0), zero_pow ha.ne']
  · rw [pow_add x a (j * (p - 1)), mul_comm j, pow_mul,
      ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one]

private theorem half_small_power {p : ℕ} (hp : p.Prime) (ho : Odd p) :
    (alternatingPower (p / 2) 1 : ZMod p) ≠ 0 ∧ (alternatingPower (p / 2) 2 : ZMod p) ≠ 0 := by
  have : Fact p.Prime := ⟨hp⟩
  have p3 : 3 ≤ p := by
    obtain ⟨m, hm⟩ := ho
    have := hp.two_le
    omega
  have nz (x : ℕ) (hpos : 0 < x) (hlt : x < p) : (x : ZMod p) ≠ 0 := by
    rw [ne_eq, ZMod.natCast_eq_zero_iff]
    exact Nat.not_dvd_of_pos_of_lt hpos hlt
  rcases Nat.even_or_odd (p / 2) with ⟨k, hk⟩ | ⟨k, hk⟩
  · rw [show p / 2 = 2 * k by omega]
    have h1 := paired_power_sums (R := ZMod p) k
    have u := nz k (by omega) (by omega)
    have v : (2 * (k : ZMod p) + 1) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
        nz (2 * k + 1) (by omega) (by omega)
    rw [h1.1, h1.2]
    exact ⟨u, mul_ne_zero u v⟩
  · rw [hk]
    have h1 := unpaired_power_sums (R := ZMod p) k
    have u : ((k : ZMod p) + 1) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one] using nz (k + 1) (by omega) (by omega)
    have v : (2 * (k : ZMod p) + 1) ≠ 0 := by
      simpa only [Nat.cast_add, Nat.cast_one, Nat.cast_mul, Nat.cast_ofNat] using
        nz (2 * k + 1) (by omega) (by omega)
    rw [h1.1, h1.2]
    exact ⟨neg_ne_zero.mpr u, mul_ne_zero (neg_ne_zero.mpr u) v⟩
/-- The original determinant test for the finite prime range. -/
def H1 : Prop :=
  ∀ p : ℕ, p.Prime → 47 ≤ p → p < 101 →
    ∀ a : ℕ, 2 ≤ a → a ≤ p - 1 → Even a → obstruction p a

/-- The finite exponent range can be checked over the prime field. -/
def H2 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → ∀ a : ℕ, 4 ≤ a → a ≤ 40 → Even a →
    ¬ ((alternatingPower (p / 2) a : ZMod p) = 0 ∧
      (alternatingPower (p / 2) (a + 1) : ZMod p) = 0)

/-- Base pairs that vanish modulo the prime have no common lift modulo its square. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → 101 ≤ p → ∀ a : ℕ, 42 ≤ a → a < p - 1 → Even a →
    (alternatingPower (p / 2) a : ZMod p) = 0 →
    (alternatingPower (p / 2) (a + 1) : ZMod p) = 0 →
    ∀ j : Fin p, let n := a + j.val * (p - 1)
    ¬ (halfMoment p n = 0 ∧ halfMoment p (n + 1) = 0)

theorem main : H1 → H2 → H3 → OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2.H4 := by
  intro finite baseRange half p hp h2 hp47 a ha hab he
  change obstruction p a
  rcases lt_or_ge p 101 with small | large
  · exact finite p hp hp47 small a ha hab he
  · by_contra bad
    obtain ⟨j, hx, hy⟩ := lift_of_failure hp ha bad
    let n := a + j.val * (p - 1)
    have ho := hp.odd_of_ne_two h2
    have hd : Even (p - 1) := by
      obtain ⟨m, hm⟩ := ho
      exact ⟨m, by omega⟩
    have hn : Even n := he.add (Even.mul_left hd _)
    have hn' : 2 ≤ n := by dsimp [n]; omega
    let R := ZMod (p ^ 2)
    have unit : IsUnit (2 : R) := by
      have hodd := ho.pow (n := 2)
      change IsUnit ((2 : ℕ) : ZMod (p ^ 2))
      refine (ZMod.isUnit_iff_coprime 2 (p ^ 2)).2 ?_
      rw [Nat.prime_two.coprime_iff_not_dvd]
      simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using hodd
    have hsign : IsUnit ((-1 : R) ^ (p / 2)) := (isUnit_one.neg).pow _
    change shortMoment p 1 n = 0 at hx
    change shortMoment p 0 (n + 1) = 0 at hy
    rw [short_even ho (by omega) hn] at hx
    have hx' : halfMoment p n = 0 :=
      ((unit.mul hsign).mul (unit.pow n)).mul_left_cancel (by simpa only [mul_zero] using hx)
    rw [short_odd ho hn' (hn.add_one) hx'] at hy
    have hy' : halfMoment p (n + 1) = 0 :=
      (unit.mul (unit.pow (n + 1))).mul_left_cancel (by simpa only [mul_zero] using hy)
    have hbase := half_small_power hp ho
    have lower : 4 ≤ a := by
      by_contra! h
      have eq : a = 2 := by obtain ⟨k, hk⟩ := he; omega
      have modZero := congrArg (reducePrime p) hx'
      rw [show n = 2 + j.val * (p - 1) by simp [n, eq],
        half_prime_lift hp (by decide : 0 < 2), map_zero] at modZero
      exact hbase.2 modZero
    have upper : a < p - 1 := by
      by_contra! h
      have eq : a = p - 1 := by omega
      have last : n + 1 = 1 + (j.val + 1) * (p - 1) := by
        simp only [n, eq, Nat.add_mul, one_mul]
        omega
      have modZero := congrArg (reducePrime p) hy'
      rw [last, half_prime_lift hp (by decide : 0 < 1), map_zero] at modZero
      exact hbase.1 modZero
    have hxBase : (alternatingPower (p / 2) a : ZMod p) = 0 := by
      have modZero := congrArg (reducePrime p) hx'
      dsimp only [n] at modZero
      rwa [half_prime_lift hp (by omega : 0 < a), map_zero] at modZero
    have hyBase : (alternatingPower (p / 2) (a + 1) : ZMod p) = 0 := by
      have modZero := congrArg (reducePrime p) hy'
      rw [show n + 1 = (a + 1) + j.val * (p - 1) by dsimp [n]; omega,
        half_prime_lift hp (by omega : 0 < a + 1), map_zero] at modZero
      exact modZero
    by_cases low : a ≤ 40
    · exact baseRange p hp large a lower low he ⟨hxBase, hyBase⟩
    · have bound : 42 ≤ a := by obtain ⟨k, hk⟩ := he; omega
      exact half p hp large a bound upper he hxBase hyBase j ⟨hx', hy'⟩

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2_H4_R1
