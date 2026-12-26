import OMAReductions.R_arxiv_2608_27058_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2

open Finset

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

private def alternatingMoment (q : ℕ) (b n : ℕ) : ZMod q :=
  ∑ j ∈ range q, (-1) ^ j * ((2 * j + b : ℕ) : ZMod q) ^ n

private theorem moment_lift {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (b j : ℕ) :
    alternatingMoment (p ^ 2) b (a + j * (p - 1)) =
      alternatingMoment (p ^ 2) b a + (j : ZMod (p ^ 2)) *
        (alternatingMoment (p ^ 2) b (a + (p - 1)) - alternatingMoment (p ^ 2) b a) := by
  simp only [alternatingMoment, ← sum_sub_distrib, mul_sum, ← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  rw [power_lift hp ha]
  ring

private def reducePrime (p : ℕ) : ZMod (p ^ 2) →+* ZMod p :=
  ZMod.castHom (dvd_pow_self p (by decide : 2 ≠ 0)) (ZMod p)

private theorem moment_delta {p a : ℕ} (hp : p.Prime) (ha : 2 ≤ a) (b : ℕ) :
    reducePrime p (alternatingMoment (p ^ 2) b (a + (p - 1)) -
      alternatingMoment (p ^ 2) b a) = 0 := by
  rw [map_sub, sub_eq_zero]
  simp only [alternatingMoment, map_sum, map_mul, map_pow, map_neg, map_one, map_natCast]
  apply sum_congr rfl
  intro k _
  have : Fact p.Prime := ⟨hp⟩
  let x := ((2 * k + b : ℕ) : ZMod p)
  change (-1 : ZMod p) ^ k * x ^ (a + (p - 1)) = (-1 : ZMod p) ^ k * x ^ a
  rw [pow_add]
  by_cases hx : x = 0
  · simp [hx, zero_pow (by omega : a ≠ 0)]
  · rw [ZMod.pow_card_sub_one_eq_one hx, mul_one]

private theorem prime_dvd_val {p : ℕ} (hp : p.Prime) (x : ZMod (p ^ 2)) :
    p ∣ x.val ↔ reducePrime p x = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  rw [show reducePrime p x = (x.val : ZMod p) from
    (congrArg (reducePrime p) (ZMod.natCast_zmod_val x).symm).trans (map_natCast _ _),
    ZMod.natCast_eq_zero_iff]

/-- Division by the prime on residue representatives divisible by it. -/
private def quotient (p : ℕ) (x : ZMod (p ^ 2)) : ZMod p :=
  ((x.val / p : ℕ) : ZMod p)

private theorem linear_divide {p : ℕ} (hp : p.Prime) {x u : ZMod (p ^ 2)}
    {j : ℕ} (hx : p ∣ x.val) (hu : p ∣ u.val) (hz : x + (j : ZMod (p ^ 2)) * u = 0) :
    quotient p x + (j : ZMod p) * quotient p u = 0 := by
  have : NeZero (p ^ 2) := ⟨pow_ne_zero _ hp.ne_zero⟩
  have restore (z : ZMod (p ^ 2)) (h : p ∣ z.val) :
      (p : ZMod (p ^ 2)) * ((z.val / p : ℕ) : ZMod (p ^ 2)) = z := by
    rw [← Nat.cast_mul, Nat.mul_div_cancel' h, ZMod.natCast_zmod_val]
  have hz' : ((p * (x.val / p + j * (u.val / p)) : ℕ) : ZMod (p ^ 2)) = 0 := by
    push_cast
    calc
      _ = (p : ZMod (p ^ 2)) * ((x.val / p : ℕ) : ZMod (p ^ 2)) +
          (j : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) * ((u.val / p : ℕ) : ZMod (p ^ 2))) := by ring
      _ = 0 := by rw [restore x hx, restore u hu, hz]
  have hdiv := (ZMod.natCast_eq_zero_iff _ _).mp hz'
  nth_rewrite 1 [pow_two] at hdiv
  have hh := (ZMod.natCast_eq_zero_iff _ p).mpr (Nat.dvd_of_mul_dvd_mul_left hp.pos hdiv)
  simpa only [quotient, Nat.cast_add, Nat.cast_mul] using hh

private theorem a_base {p k : ℕ} (hp : p.Prime) (ho : p ≠ 2) (hk : 1 ≤ k) :
    ∃ a j : ℕ, 2 ≤ a ∧ a ≤ p - 1 ∧ Even a ∧ 2 * k = a + j * (p - 1) := by
  obtain ⟨d, hd⟩ := hp.odd_of_ne_two ho
  have pd : p - 1 = 2 * d := by omega
  have dl : 0 < d := by have := hp.two_le; omega
  let i := (k - 1) % d
  let j := (k - 1) / d
  have hi : i < d := Nat.mod_lt _ dl
  have eq : i + d * j = k - 1 := Nat.mod_add_div _ _
  refine ⟨2 * (i + 1), j, by omega, by omega, ⟨i + 1, by omega⟩, ?_⟩
  rw [pd, ← mul_assoc, mul_comm j 2, mul_assoc, mul_comm j d, ← mul_add]
  omega
private def shortMoment (p b n : ℕ) : ZMod (p ^ 2) :=
  ∑ j ∈ range p, (-1) ^ j * (2 * (j : ZMod (p ^ 2)) + (b : ZMod (p ^ 2)) - p) ^ n

private theorem sum_blocks {A : Type*} [AddCommMonoid A] (f : ℕ → A) (p n : ℕ) :
    (∑ x ∈ range (n * p), f x) =
      ∑ j ∈ range n, ∑ a ∈ range p, f (a + p * j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.succ_mul, sum_range_add, ih, sum_range_succ]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [add_comm j, mul_comm p n]

private theorem alternating_weights {R : Type*} [CommRing R] (t : ℕ) :
    (∑ j ∈ range (2 * t + 1), (-1 : R) ^ j) = 1 ∧
    (∑ j ∈ range (2 * t + 1), (-1 : R) ^ j * (2 * (j : R) + 1)) =
      ((2 * t + 1 : ℕ) : R) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have index : 2 * (t + 1) + 1 = (2 * t + 1) + 1 + 1 := by omega
    have hOdd : (-1 : R) ^ (2 * t + 1) = -1 := (show Odd (2 * t + 1) from ⟨t, rfl⟩).neg_one_pow
    have hEven : (-1 : R) ^ ((2 * t + 1) + 1) = 1 := (show Even ((2 * t + 1) + 1) from ⟨t + 1, by omega⟩).neg_one_pow
    rw [index]
    constructor
    · rw [sum_range_succ, sum_range_succ, ih.1, hEven, hOdd]
      ring
    · rw [sum_range_succ, sum_range_succ, ih.2, hEven, hOdd]
      push_cast
      ring

private theorem odd_weights {R : Type*} [CommRing R] {p : ℕ} (hp : Odd p) :
    (∑ l ∈ range p, (-1 : R) ^ l) = 1 ∧
      (∑ l ∈ range p, (-1 : R) ^ l * (2 * (l : R) + 1)) = (p : R) := by
  obtain ⟨t, rfl⟩ := hp
  exact alternating_weights t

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

private theorem cast_base {R : Type*} [CommRing R] (p a b l : ℕ) :
    ((2 * (a + p * l) + b : ℕ) : R) =
      (2 * (a : R) + (b : R) - p) + (p : R) * (2 * (l : R) + 1) := by
  push_cast
  ring

private theorem moment_compress {p : ℕ} (hp : Odd p) (b n : ℕ) (hn : 0 < n) :
    alternatingMoment (p ^ 2) b n = shortMoment p b n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  let R := ZMod (p ^ 2)
  have hpSquare : (p : R) ^ 2 = 0 := by
    change (p : ZMod (p ^ 2)) ^ 2 = 0
    rw [← Nat.cast_pow, ZMod.natCast_self]
  have weights : (∑ l ∈ range p, (-1 : R) ^ l) = 1 ∧
      (∑ l ∈ range p, (-1 : R) ^ l * (2 * (l : R) + 1)) = (p : R) := by
    exact odd_weights hp
  have blocks := sum_blocks
    (fun x : ℕ => (-1 : R) ^ x * ((2 * x + b : ℕ) : R) ^ (n + 1)) p p
  rw [congrArg range (pow_two p).symm, sum_comm] at blocks
  unfold alternatingMoment shortMoment
  rw [blocks]
  apply sum_congr rfl
  intro a _
  let c : R := 2 * (a : R) + (b : R) - p
  change (∑ l ∈ range p, (-1 : R) ^ (a + p * l) *
    ((2 * (a + p * l) + b : ℕ) : R) ^ (n + 1)) = (-1 : R) ^ a * c ^ (n + 1)
  trans ∑ l ∈ range p, ((-1 : R) ^ a * ((-1 : R) ^ l * c ^ (n + 1)) +
    ((-1 : R) ^ a * ((n + 1 : ℕ) : R) * c ^ n * (p : R)) *
      ((-1 : R) ^ l * (2 * (l : R) + 1)))
  · apply sum_congr rfl
    intro l _
    have signs : (-1 : R) ^ (a + p * l) = (-1 : R) ^ a * (-1 : R) ^ l := by
      rw [pow_add, pow_mul, hp.neg_one_pow]
    have base : ((2 * (a + p * l) + b : ℕ) : R) = c + (p : R) * (2 * (l : R) + 1) :=
      cast_base p a b l
    rw [signs, base, add_square_zero _ _ (by rw [mul_pow, hpSquare, zero_mul])]
    ring
  · rw [sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, weights.1, weights.2, one_mul]
    calc
      _ = (-1 : R) ^ a * c ^ (n + 1) +
        ((-1 : R) ^ a * ((n + 1 : ℕ) : R) * c ^ n) * (p : R) ^ 2 := by ring
      _ = _ := by rw [hpSquare, mul_zero, add_zero]
private def obstruction (p a : ℕ) : Prop :=
  let d := p - 1
  let x := shortMoment p 1 a
  let y := shortMoment p 0 (a + 1)
  let u := shortMoment p 1 (a + d) - x
  let v := shortMoment p 0 (a + 1 + d) - y
  p ∣ x.val → p ∣ y.val →
    quotient p x * quotient p v ≠ quotient p y * quotient p u ∨
      (quotient p u = 0 ∧ quotient p v = 0 ∧ (quotient p x ≠ 0 ∨ quotient p y ≠ 0))


private theorem short_lift {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 2 ≤ a) (b j : ℕ) :
    alternatingMoment (p ^ 2) b (a + j * (p - 1)) =
      shortMoment p b a + (j : ZMod (p ^ 2)) *
        (shortMoment p b (a + (p - 1)) - shortMoment p b a) := by
  rw [moment_lift hp ha, moment_compress ho b a (by omega),
    moment_compress ho b (a + (p - 1)) (by omega)]

private theorem short_delta {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 2 ≤ a) (b : ℕ) :
    reducePrime p (shortMoment p b (a + (p - 1)) - shortMoment p b a) = 0 := by
  rw [← moment_compress ho b a (by omega), ← moment_compress ho b (a + (p - 1)) (by omega)]
  exact moment_delta hp ha b

private theorem lift_obstruction {p a : ℕ} (hp : p.Prime) (ho : Odd p) (ha : 2 ≤ a)
    (h : obstruction p a) (j : ℕ) :
    ¬ (alternatingMoment (p ^ 2) 1 (a + j * (p - 1)) = 0 ∧
      alternatingMoment (p ^ 2) 0 (a + 1 + j * (p - 1)) = 0) := by
  rintro ⟨h0, h1⟩
  rw [short_lift hp ho ha] at h0
  rw [short_lift hp ho (by omega : 2 ≤ a + 1)] at h1
  let x := shortMoment p 1 a
  let y := shortMoment p 0 (a + 1)
  let u := shortMoment p 1 (a + (p - 1)) - x
  let v := shortMoment p 0 (a + 1 + (p - 1)) - y
  change x + (j : ZMod (p ^ 2)) * u = 0 at h0
  change y + (j : ZMod (p ^ 2)) * v = 0 at h1
  have du : reducePrime p u = 0 := short_delta hp ho ha 1
  have dv : reducePrime p v = 0 := short_delta hp ho (by omega : 2 ≤ a + 1) 0
  have dx : p ∣ x.val := (prime_dvd_val hp x).2 (by
    simpa only [map_add, map_mul, du, mul_zero, add_zero, map_zero] using
      congrArg (reducePrime p) h0)
  have dy : p ∣ y.val := (prime_dvd_val hp y).2 (by
    simpa only [map_add, map_mul, dv, mul_zero, add_zero, map_zero] using
      congrArg (reducePrime p) h1)
  have lx := linear_divide hp dx ((prime_dvd_val hp u).2 du) h0
  have ly := linear_divide hp dy ((prime_dvd_val hp v).2 dv) h1
  have hd :
      quotient p x * quotient p v ≠ quotient p y * quotient p u ∨
        (quotient p u = 0 ∧ quotient p v = 0 ∧ (quotient p x ≠ 0 ∨ quotient p y ≠ 0)) :=
    h dx dy
  rcases hd with hd | ⟨hu, hv, hxy⟩
  · apply hd
    linear_combination quotient p v * lx - quotient p u * ly
  · rw [hu, mul_zero, add_zero] at lx
    rw [hv, mul_zero, add_zero] at ly
    exact hxy.elim (fun h => h lx) (fun h => h ly)

open OMA.S_arxiv_2608_27058

private def signedZigzag (q n : ℕ) : ZMod q :=
  (-1) ^ (n / 2) * (zigzag n : ZMod q)

private def rawMoment (q : ℕ) (b : ZMod q) (n : ℕ) : ZMod q :=
  ∑ j ∈ range q, (-1) ^ j * (2 * (j : ZMod q) + b) ^ n

private def moment (q n : ℕ) : ZMod q :=
  if Even n then rawMoment q 1 n else -rawMoment q 0 n

private def convolution {q : ℕ} (f : ℕ → ZMod q) (n : ℕ) : ZMod q :=
  ∑ k ∈ range (n + 1), (1 + (-1) ^ k) * (n.choose k : ZMod q) * f (n - k)

private def initial (q n : ℕ) : ZMod q :=
  if Even n then 2 * (0 : ZMod q) ^ n else 2

private theorem raw_eq (q b n : ℕ) :
    rawMoment q (b : ZMod q) n = alternatingMoment q b n := by
  simp only [rawMoment, alternatingMoment, Nat.cast_add, Nat.cast_mul, Nat.cast_ofNat]
private theorem convolution_unique {q : ℕ} (hq : Odd q)
    {f g : ℕ → ZMod q}
    (hf : ∀ n, convolution f n = initial q n)
    (hg : ∀ n, convolution g n = initial q n) :
    ∀ n, f n = g n := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    have same := (hf n).trans (hg n).symm
    simp only [convolution, sum_range_succ', pow_zero, Nat.choose_zero_right,
      Nat.cast_one, Nat.sub_zero, mul_one, one_add_one_eq_two] at same
    have tail :
        (∑ k ∈ range n, (1 + (-1) ^ (k + 1)) * (n.choose (k + 1) : ZMod q) *
          f (n - (k + 1))) =
        ∑ k ∈ range n, (1 + (-1) ^ (k + 1)) * (n.choose (k + 1) : ZMod q) *
          g (n - (k + 1)) := by
      apply sum_congr rfl
      intro k hk
      have hk' := mem_range.mp hk
      rw [ih _ (by omega)]
    rw [tail] at same
    have unit : IsUnit (2 : ZMod q) := by
      rw [← Nat.cast_two, ZMod.isUnit_iff_coprime, Nat.prime_two.coprime_iff_not_dvd]
      simpa only [← even_iff_two_dvd, Nat.not_even_iff_odd] using hq
    exact unit.mul_left_cancel (add_left_cancel same)

private theorem moment_zero_iff {q : ℕ} (hq : Odd q)
    (recurrence : ∀ n, convolution (signedZigzag q) n = initial q n)
    (moments : ∀ n, convolution (moment q) n = initial q n) (n : ℕ) :
    moment q n = 0 ↔ q ∣ zigzag n := by
  rw [← convolution_unique hq recurrence moments n, signedZigzag,
    mul_comm, mul_neg_one_pow_eq_zero_iff, ZMod.natCast_eq_zero_iff]

/-- The signed counts of alternating permutations satisfy the binomial recurrence. -/
def H1 : Prop := ∀ q, Odd q → ∀ n, convolution (signedZigzag q) n = initial q n

/-- The alternating power sums satisfy that binomial recurrence. -/
def H2 : Prop := ∀ q, Odd q → ∀ n, convolution (moment q) n = initial q n

/-- The determinant test for primes below 47. -/
def H3 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p < 47 →
    ∀ a : ℕ, 2 ≤ a → a ≤ p - 1 → Even a → obstruction p a

/-- The determinant test for all primes from 47 onward. -/
def H4 : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → 47 ≤ p →
    ∀ a : ℕ, 2 ≤ a → a ≤ p - 1 → Even a → obstruction p a

theorem main : H1 → H2 → H3 → H4 → OMA.R_arxiv_2608_27058_R1_H3_R1.H1 := by
  intro recurrence moments small large p hp hn2 k hk _ bad
  have oddp : Odd p := hp.odd_of_ne_two hn2
  obtain ⟨a, j, ha, bd, ea, split⟩ := a_base hp hn2 hk
  have obs : obstruction p a := by
    rcases lt_or_ge p 47 with lt | ge
    · exact small p hp hn2 lt a ha bd ea
    · exact large p hp hn2 ge a ha bd ea
  apply lift_obstruction hp oddp ha obs j
  have em : Even (2 * k) := ⟨k, by omega⟩
  have en : ¬ Even (2 * k + 1) := by
    rw [Nat.even_iff]
    omega
  have qOdd := oddp.pow (n := 2)
  have zero := moment_zero_iff qOdd (recurrence (p ^ 2) qOdd) (moments (p ^ 2) qOdd)
  have m0 := (zero (2 * k)).2 bad.1
  have m1 := (zero (2 * k + 1)).2 bad.2
  have m0' : alternatingMoment (p ^ 2) 1 (2 * k) = 0 := by
    have eq := raw_eq (p ^ 2) 1 (2 * k)
    rw [Nat.cast_one] at eq
    rw [moment, if_pos em] at m0
    exact eq.symm.trans m0
  have m1' : alternatingMoment (p ^ 2) 0 (2 * k + 1) = 0 := by
    have eq := raw_eq (p ^ 2) 0 (2 * k + 1)
    rw [Nat.cast_zero] at eq
    rw [moment, if_neg en, neg_eq_zero] at m1
    exact eq.symm.trans m1
  rw [split] at m0' m1'
  rw [show a + j * (p - 1) + 1 = a + 1 + j * (p - 1) by omega] at m1'
  exact ⟨m0', m1'⟩

end OMA.R_arxiv_2608_27058_R1_H3_R1_H1_R2
