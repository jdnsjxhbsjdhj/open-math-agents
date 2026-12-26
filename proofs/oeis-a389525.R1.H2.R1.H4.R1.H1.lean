import OMAReductions.R_oeis_a389525_R1_H2_R1_H4_R1

-- Step oeis-a389525.R1.H2.R1.H4.R1.H1: hypothesis H1 of reduction oeis-a389525.R1.H2.R1.H4.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 7700000 < n → n ≤ 7701000 → n % 4 = 3 →     ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧       2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

-- Source: Zhi-Wei Sun, https://oeis.org/A389525
-- Source: https://lefttosolve.com/r/146391
-- The rank computation uses my A257856 sieve, receipt 145900.
-- The negative certificate uses the descending pass inspired by
-- @grp06's A389525Pilot, as in my earlier two A389525 bounds.

/-!
# Spacing the four square indices

Let q(i) be the prime at rank i², numbered from 1. For every integer
n in (7700000,7701000], we can write

    2n+1 = q(i) + q(j) + q(k) + 2q(m)

with i-j, j-k, k-m all at least 241. Exactly two inputs exclude 242.
Witnesses for the exceptional cases are

    n = 7700739    (i,j,k,m) = (817,563,258,17)
    n = 7700898    (i,j,k,m) = (834,524,283,28).

A table of 1000 tuples is checked against the ranked primes and
the requested gap, raised to 242 outside those two cases. We
certify ranks by sieving 22 blocks of 262144 odd numbers with
cumulative counts at every quarter of a block.

For the converse at either input, gaps ≥ 242 would force

    i-726 ≥ j-484 ≥ k-242 ≥ m ≥ 1.

Monotonicity and the exact values at indices 1, 243, 485 and 867
force i < 867. Thus the four new indices are all between 1 and 140.
The respective least primes for these four positions are 7821643,
3274753, 733561 and 2, the last counted twice. Subtract their
contribution 11829961. A complete descending pass over the four
shifted costs excludes the remaining target for each input.

The residue-three step follows from Optimum.best. The unbounded
conjecture remains open.
-/

namespace Rays

def tally (n : ℕ) : ℕ := Nat.count Nat.Prime (n+1)
def rough (a n : ℕ) : ℕ := Nat.count (fun k => (k+1).Coprime a.factorial) n
def score (a n : ℕ) : ℕ := rough a n + tally a - 1

lemma tally_mono : Monotone tally := by
  intro i j h
  exact Nat.count_monotone _ (Nat.succ_le_succ h)

lemma tally_succ (a : ℕ) : tally (a+1) = tally a + if (a+1).Prime then 1 else 0 :=
  Nat.count_succ _ _

lemma rough_succ (a n : ℕ) :
    rough a (n+1) = rough a n + if (n+1).Coprime a.factorial then 1 else 0 :=
  Nat.count_succ _ _

lemma rough_pos {a n : ℕ} (hn : 0 < n) : 1 ≤ rough a n := by
  have h : rough a 1 = 1 := by simp [rough, Nat.count_one]
  rw [← h]
  exact Nat.count_monotone _ hn

lemma rough_diagonal {a : ℕ} (ha : 0 < a) : rough a a = 1 := by
  have h : ∀ n : ℕ, 0 < n → n ≤ a → rough a n = 1 := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base => simp [rough, Nat.count_one]
    | succ n hn ih =>
      intro h
      have hd := Nat.dvd_factorial (by omega : 0 < n+1) h
      have hh : ¬ (n+1).Coprime a.factorial := by
        intro hc
        have := Nat.dvd_gcd (dvd_refl _) hd
        rw [hc.gcd_eq_one, Nat.dvd_one] at this
        omega
      rw [rough_succ, if_neg hh, Nat.add_zero, ih (by omega)]
  exact h a ha le_rfl

lemma prime_test {a m : ℕ} (hl : a < m) (hm : 1 < m) (hu : m < (a+1)^2) :
    m.Coprime a.factorial ↔ m.Prime := by
  constructor
  · intro h
    have hf := (Nat.coprime_factorial_iff (by omega : m ≠ 1)).mp h
    by_contra hnp
    have hb := Nat.minFac_sq_le_self (by omega : 0 < m) hnp
    exact (not_le.mpr hu) ((Nat.pow_le_pow_left hf 2).trans hb)
  · intro h
    exact h.coprime_iff_not_dvd.mpr fun hd => (not_le.mpr hl) (h.dvd_factorial.mp hd)

lemma finish {a n : ℕ} (ha : 0 < a) (hn : a ≤ n) (hu : n < (a+1)^2) :
    score a n = tally n := by
  have h : rough a n + tally a = tally n + 1 := by
    induction n, hn using Nat.le_induction with
    | base => rw [rough_diagonal ha, Nat.add_comm]
    | succ n hn ih =>
      rw [rough_succ, tally_succ]
      specialize ih (by omega)
      by_cases hp : (n+1).Prime
      · rw [if_pos hp, if_pos ((prime_test (by omega : a < n+1) (by omega) hu).mpr hp)]
        omega
      · rw [if_neg hp, if_neg (mt (prime_test (by omega : a < n+1) (by omega) hu).mp hp)]
        exact ih
  rw [score, h, Nat.add_sub_cancel]

/-- Sifting by a new prime removes its multiples with unsieved cofactor. -/
lemma remove_prime {a : ℕ} (hp : (a+1).Prime) (n : ℕ) :
    rough (a+1) n + rough a (n/(a+1)) = rough a n := by
  induction n with
  | zero => simp [rough]
  | succ n ih =>
    rw [rough_succ, rough_succ a n, Nat.factorial_succ]
    have hl : 0 < a+1 := by omega
    by_cases hd : a+1 ∣ n+1
    · have hh : ¬ (n+1).Coprime ((a+1)*a.factorial) := by
        intro h
        exact (hp.coprime_iff_not_dvd.mp (Nat.coprime_mul_iff_right.mp h).1.symm) hd
      have ha := hp.coprime_iff_not_dvd.mpr
        (fun h => (not_le.mpr (Nat.lt_succ_self a)) (hp.dvd_factorial.mp h))
      have hc : (n+1).Coprime a.factorial ↔ (n/(a+1)+1).Coprime a.factorial := by
        have he := Nat.mul_div_cancel' hd
        rw [Nat.succ_div_of_dvd hd] at he
        exact (congrArg (fun x => Nat.Coprime x a.factorial) he.symm).to_iff.trans
          (Nat.coprime_mul_iff_left.trans (and_iff_right ha))
      rw [if_neg hh, Nat.succ_div_of_dvd hd, rough_succ]
      by_cases h : (n+1).Coprime a.factorial
      · rw [if_pos h, if_pos (hc.mp h)]
        omega
      · rw [if_neg h, if_neg (mt hc.mpr h)]
        exact ih
    · rw [Nat.succ_div_of_not_dvd hd]
      have hh := (hp.coprime_iff_not_dvd.mpr hd).symm
      by_cases hc : (n+1).Coprime a.factorial
      · rw [if_pos (Nat.coprime_mul_iff_right.mpr ⟨hh,hc⟩), if_pos hc]
        omega
      · have hx : ¬ (n+1).Coprime ((a+1)*a.factorial) :=
          fun h => hc (Nat.coprime_mul_iff_right.mp h).2
        rw [if_neg hx, if_neg hc]
        exact ih

lemma score_step {a n : ℕ} (hp : (a+1).Prime) (hn : a+1 ≤ n) :
    score (a+1) n + (score a (n/(a+1)) - tally a) = score a n := by
  have h := remove_prime hp n
  have hu := rough_pos (a := a) (Nat.div_pos hn (by omega))
  unfold score
  rw [tally_succ, if_pos hp]
  omega

/-- The sieve does not change between successive primes. -/
lemma across {a b : ℕ} (h : a ≤ b) (he : tally a = tally b) (m : ℕ) :
    m.Coprime a.factorial ↔ m.Coprime b.factorial := by
  constructor
  · intro hc
    apply Nat.coprime_of_dvd
    intro p hp hpm hpb
    have h₁ := hp.dvd_factorial.mp hpb
    have h₂ : a < p := by
      by_contra! h
      have hd := Nat.dvd_gcd hpm (hp.dvd_factorial.mpr h)
      rw [hc.gcd_eq_one] at hd
      exact hp.not_dvd_one hd
    have h₃ := Nat.count_strict_mono hp (show p < b+1 by omega)
    exact (ne_of_lt (lt_of_le_of_lt (Nat.count_monotone _ h₂) h₃)) he
  · exact fun hc => hc.of_dvd_right (Nat.factorial_dvd_factorial h)

lemma gap {a b : ℕ} (h : a ≤ b) (he : tally a = tally b) (n : ℕ) :
    score a n = score b n := by
  unfold score
  rw [he]
  have hr : rough a n = rough b n := by
    induction n with
    | zero => simp [rough]
    | succ n ih =>
      rw [rough_succ, rough_succ, ih]
      by_cases hc : (n+1).Coprime a.factorial
      · rw [if_pos hc, if_pos ((across h he _).mp hc)]
      · rw [if_neg hc, if_neg (mt (across h he _).mpr hc)]
  rw [hr]

/-! A mask with a one at every w-th bit. The mask shifted by the
least residue of z+(p+1)/2 tests divisibility of 2*(z+i)+1 by p. -/

def ones (n : Nat) : Nat := Nat.sub (Nat.shiftLeft 1 n) 1
def spanMask (w s : Nat) : Nat := Nat.div (ones (Nat.mul w s)) (ones w)

def killAt (w b p : Nat) : Nat :=
  spanMask (Nat.mul w p) (Nat.add (Nat.div b p) 2)

def stripe (w b p z : Nat) : Nat :=
  let i := Nat.mod (Nat.add z (Nat.div (Nat.add p 1) 2)) p
  Nat.shiftRight (killAt w b p) (Nat.mul w i)

lemma ones_eq (n : ℕ) : ones n = 2^n - 1 := by
  change (1 <<< n) - 1 = _
  rw [Nat.shiftLeft_eq, one_mul]

lemma span_zero (w : ℕ) : spanMask w 0 = 0 := by
  change ones (w*0) / ones w = _
  simp [ones_eq]

lemma mul_span {w : ℕ} (_hw : 0 < w) (b : ℕ) :
    spanMask w b * (2^w-1) + 1 = 2^(w*b) := by
  change ones (w*b) / ones w * _ + 1 = _
  rw [ones_eq,ones_eq, Nat.div_mul_cancel, Nat.sub_add_cancel (show 1 ≤ 2^(w*b) from Nat.pow_pos (by decide))]
  simpa only [pow_mul,one_pow] using Nat.sub_dvd_pow_sub_pow (2^w) 1 b

lemma span_succ {w : ℕ} (hw : 0 < w) (b : ℕ) :
    spanMask w (b+1) = 2^w * spanMask w b + 1 := by
  have ht : 1 < 2^w := one_lt_pow₀ (by decide) (by omega)
  apply Nat.eq_of_mul_eq_mul_right (show 0 < 2^w - 1 by omega)
  apply Nat.add_right_cancel (m := 1)
  rw [mul_span hw, Nat.mul_succ, pow_add, Nat.mul_comm (2^(w*b)), ← mul_span hw b]
  rw [Nat.add_mul, Nat.one_mul, Nat.mul_assoc, Nat.mul_add, Nat.mul_one]
  omega

lemma span_bit {w : ℕ} (hw : 0 < w) (b i : ℕ) :
    (spanMask w b).testBit i = true ↔ i < w*b ∧ w ∣ i := by
  induction b generalizing i with
  | zero => simp [span_zero]
  | succ b ih =>
    have ht : 1 < 2^w := one_lt_pow₀ (by decide) (by omega)
    rw [span_succ hw,Nat.testBit_two_pow_mul_add _ ht, Nat.mul_succ]
    split
    · rename_i hi
      rw [show (1 : ℕ).testBit i = decide (0 = i) by
        simpa using (Nat.testBit_two_pow (n := 0) (m := i)), decide_eq_true_eq]
      constructor
      · rintro rfl
        exact ⟨by omega, dvd_zero _⟩
      · intro h
        by_contra hh
        exact (not_le_of_gt hi) (Nat.le_of_dvd (by omega) h.2)
    · rename_i hi
      rw [ih, Nat.dvd_sub_iff_left (by omega : w ≤ i) (dvd_refl w)]
      omega

lemma stripe_bit {w b p i : ℕ} (hw : 0 < w) (hp : 0 < p) (hi : i < b) (z : ℕ) :
    (stripe w b p z).testBit (w*i) = true ↔ p ∣ z + (p+1)/2 + i := by
  let s := (z+(p+1)/2)%p
  have hs : s < p := Nat.mod_lt _ hp
  change (spanMask (w*p) (b/p+2) >>> (w*s)).testBit (w*i) = true ↔ _
  have hb : b < p*(b/p+1) := by
    rw [Nat.mul_succ]
    have := Nat.div_add_mod b p
    have := Nat.mod_lt b hp
    omega
  have hu : s+i < p*(b/p+2) := by rw [Nat.mul_succ]; omega
  rw [Nat.testBit_shiftRight, span_bit (Nat.mul_pos hw hp), ← Nat.mul_add, Nat.mul_assoc,
      and_iff_right (Nat.mul_lt_mul_of_pos_left hu hw), Nat.mul_dvd_mul_iff_left hw]
  simp only [s, Nat.dvd_iff_mod_eq_zero, Nat.mod_add_mod]

lemma stripe_dvd {p : ℕ} (hp : p.Prime) (hl : 2 < p) (z i : ℕ) :
    p ∣ z + (p+1)/2 + i ↔ p ∣ 2*(z+i)+1 := by
  have ho := hp.odd_of_ne_two (by omega)
  have he : 2 * (z + (p+1)/2 + i) = p + (2*(z+i)+1) := by
    rcases ho with ⟨k,hk⟩
    omega
  have hn : ¬ p ∣ 2 := fun h => (not_le_of_gt hl) (Nat.le_of_dvd (by decide) h)
  rw [Nat.dvd_add_iff_right (n := 2*(z+i)+1) (dvd_refl p), ← he, hp.dvd_mul, or_iff_right hn]

/-! Counting a packed vector of bits. With one bit per base 65536 digit,
the sum is obtained by reducing modulo 65535 as long as it cannot wrap. -/

def Spaced (v : ℕ) := ∀ i, v.testBit i = true → 16 ∣ i

lemma digit_one {v : ℕ} (hv : Spaced v) (n : ℕ) :
    v / 2^(16*n) % 2^16 = (v.testBit (16*n)).toNat := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_mod_two_pow, ← Nat.testBit_add]
  by_cases h : i = 0
  · subst i
    rw [zero_add]
    cases v.testBit (16*n) <;> decide
  have ht : (v.testBit (16*n)).toNat < 2^i := by
    have hm : 1 < 2^i := one_lt_pow₀ (by decide) h
    cases v.testBit (16*n) <;> simp
    omega
  rw [Nat.testBit_lt_two_pow ht]
  by_cases hi : i < 16
  · have hh : v.testBit (i+16*n) = false := by
      apply Bool.eq_false_iff.mpr
      intro hx
      have := hv _ hx
      omega
    simp [hh]
  · simp [hi]

lemma pop_sparse {v : ℕ} (hv : Spaced v) (n : ℕ) (hn : n < 65535) :
    (v &&& ones (16*n)) % 65535 = Nat.count (fun i => v.testBit (16*i) = true) n := by
  rw [ones_eq,Nat.and_two_pow_sub_one_eq_mod]
  induction n with
  | zero => simp [Nat.mod_one]
  | succ n ih =>
    have hp : 2^(16*n) % 65535 = 1 := by
      rw [pow_mul, Nat.pow_mod, show 2^16 % 65535 = 1 by decide, one_pow]
      decide
    have hb : Nat.count (fun i => v.testBit (16*i) = true) n ≤ n := Nat.count_le _
    rw [Nat.mul_succ, pow_add, Nat.mod_mul, digit_one hv, Nat.add_mod, Nat.mul_mod, hp,
      ih (by omega), Nat.count_succ]
    cases v.testBit (16*n)
    · simp [Nat.mod_eq_of_lt (by omega : Nat.count (fun i => v.testBit (16*i) = true) n < 65535)]
    · simp only [Bool.toNat_true, if_true, one_mul, Nat.mod_eq_of_lt (by decide : 1 < 65535)]
      exact Nat.mod_eq_of_lt (by omega)

def laneCount (v m : Nat) : Nat → Nat
 | 0 => 0
 | r+1 => Nat.add (laneCount v m r) (Nat.mod (Nat.land (Nat.shiftRight v r) m) 65535)

lemma countBy {f g : ℕ → Prop} [DecidablePred f] [DecidablePred g]
    {n : ℕ} (h : ∀ i < n, f i ↔ g i) : Nat.count f n = Nat.count g n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.count_succ,Nat.count_succ, ih (fun i hi => h i (by omega))]
    simp only [h n (by omega)]

lemma residue_count (v t r : ℕ) (ht : t < 65535) :
    ((v >>> r) &&& spanMask 16 t) % 65535 =
      Nat.count (fun i => v.testBit (16*i+r) = true) t := by
  let x := (v >>> r) &&& spanMask 16 t
  have hs (i : ℕ) : x.testBit i = true ↔ v.testBit (r+i) = true ∧ i < 16*t ∧ 16 ∣ i := by
    rw [show x = _ from rfl, Nat.testBit_and, Nat.testBit_shiftRight, Bool.and_eq_true,
        span_bit (by decide : 0 < 16)]
  have hsp : Spaced x := fun i hi => ((hs i).mp hi).2.2
  have hlim : x &&& ones (16*t) = x := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, ones_eq, Nat.testBit_two_pow_sub_one]
    by_cases h : x.testBit i = true
    · simp [h,((hs i).mp h).2.1]
    · simp [Bool.eq_false_iff.mpr h]
  have hh := pop_sparse hsp t ht
  rw [hlim] at hh
  refine hh.trans ?_
  apply countBy
  intro i hi
  rw [hs, Nat.add_comm r, and_iff_left (show 16*i < 16*t ∧ 16 ∣ 16*i from
    ⟨by omega, dvd_mul_right _ _⟩)]


lemma count_sum (P : ℕ → Prop) [DecidablePred P] (n : ℕ) :
    Nat.count P n = ∑ i ∈ Finset.range n, if P i then 1 else 0 := by
  induction n with
  | zero => simp
  | succ n ih => rw [Nat.count_succ,ih,Finset.sum_range_succ]

lemma lanes (v t r : ℕ) (ht : t < 65535) :
    laneCount v (spanMask 16 t) r =
      ∑ a ∈ Finset.range r, Nat.count (fun i => v.testBit (16*i+a) = true) t := by
  induction r with
  | zero => simp [laneCount]
  | succ r ih =>
    rw [laneCount,Finset.sum_range_succ]
    exact congrArg₂ Nat.add ih (residue_count v t r ht)

lemma pop_dense (v t : ℕ) (ht : t < 65535) :
    laneCount v (spanMask 16 t) 16 = Nat.count (fun i => v.testBit i = true) (16*t) := by
  rw [lanes _ _ _ ht]
  induction t with
  | zero => simp
  | succ t ih =>
    simp only [Nat.count_succ, Finset.sum_add_distrib]
    rw [ih (by omega), Nat.mul_succ, Nat.count_add, count_sum (fun i => v.testBit (16*t+i) = true)]

/-! Store the primes with a 20-bit initial value and 12-bit offsets
in each block of 256 entries. We verify the indices against prime
counts below, first through 1021 and then through 38873. -/

def force (n : Nat) (f : Nat → Nat) : Nat := match n with
  | 0 => f 0
  | k+1 => f (Nat.succ k)

def basep (j : Nat) : Nat := (cond (Nat.ble j 7) (cond (Nat.ble j 3) (cond (Nat.ble j 1) (cond (Nat.ble j 0) 0x65164b64764563f63b62d62962161d61560f60b6055f95f15e55d95d35cf5cd5c95c75bd5b15ab5a95a559d59759359158d57f57556355b55554f52d52752551951551350f5095075014fd4fb4e94df4d34cd4cb4c54bf4bb4af4a74a149b49148947f47d46746145b45344d44744344143d42b42542341941740d4074053fb3f93f33ef3e33dd3d53cf3c93c53b73b13ab3a739f39538d38937537136f36b35d35935735334533b33933533332932731b3113032ff2f72f32ed2e52e12db2d52cd2c32bb2b12a92a329f29329128b28528127f27526926726325d25725524f24923f23923723122b22121b2092071fb1f51f11e91e51dd1d11cd1cb1c71bf1b91b51af1ad1a31a119718f18b18317d17917316d16515f15b15914f14913b13713513112311911711310d10b1050ff0f90ef0ed0e70e30e10dd0d10c50c30bf0bd0b30b10ab0a50a109b09509308908708107d06f06b06906506305f05705104d04704504103b03903302d02902702301d01b01501100f00b00900500300100000002 0x8027f67e67e07da7d27cc7c87c27b47aa7a879e79279078678077e77877477276876275674e73873673273072c7247147006fa6ea6e86d86d66cc6ca6be6ba6ae6ac6a66a269c69669068e67266666466065e64864063c63462e62261e61860c60a6065ec5dc5da5d05bc5b65b25a65a059458c58857a57656e56456254654453e53853452651a5105085024fc4f24ea4d84d44ce4c64c04bc4ae49e49c49849249048447a46c46846045645444a44444243e43643042c42a42642041a41240e40c4023f43e83e43dc3cc3ca3be3a83a23a039a39638e38437235835434e34633a33433032231c31630a3043002fa2f82f42ee2e02da2d62d02ce2c82b22b02a42a029a29428c28828627626e26a26825825024a24622e21c21420a2082041fe1fc1ec1ea1de1d41d21ce1cc1c01ba1b01a219819618c18617e17a17817416e16616014a14813813612411e11810c1021000fc0fa0f60f00e20d20ca0be0b40a80a60a209c08a08407e07807006606405804e04c04803002e02a02401000600000655) (cond (Nat.ble j 2) 0x88087a87686a86485c85685084683e83a81c8168148107fc7f67ec7e47e07da7cc7c27c07bc7ba7b67b07ae79e77e77476c76876275c74273e73873672a72672471270e70c7066f06ea6e86e46de6d26d06cc6c66be6b86b26ac68e68a67c67266465e65864864664063461c6186166126005f45ec5e25da5d65c85c25a65a059a59459258658057c56a56255654654453a53853252e52852251451050e5044fe4f64f04ec4ea4de4d44ce4c04b44ae4a448647847446846646045c45a45643e43642442041a4184063fa3ee3e83de3d83d23d03ca3c63c43b43a239c39638e37e37836c36a35234e34c34834233432a32831631030a3063002ee2ec2e02d42ce2bc2b22ac2a429a29828e27026826225825624c24a24423a23822e22c22222021a2101f81e61e41e01d21cc1c81c61b61aa1a41a219619018017a17816215c15a15414e14a14813c12611210e1021000fa0f60f40ee0ea0d80d00cc0be0b40b20ae0a009609408207c07806a06005e05804203c03602e02401c01801200400000e59 0x9068f88e08da8d48ca8c28be8bc8b68aa8a089a88c87687086e85e84083483282682281c8148088027f07ec7ea7e67e07d27c67ba7b47ae79679277477276e76275475074a73c73873072c72671e71a7067006fc6ea6dc6d86cc6ca6c46be6ba6ae6ac6a26a069a69668e68868267867066666465e65a64864664062e61e6186065ee5dc5da5ca5c85be5b25b05a659857a57457056a56255855255054c53e53852e51c5144fe4fc4f64ea4e44cc4c24b64a84a449849048a47e47a47446c46646045c45645444a44842a4244204184083fc3fa3f43ee3de3d63d23d03cc3b83ae3ac3a23a039038e37637236435a35435234834633c33632a3283223123002f42ec2da2d62d02ce2c82be2bc2b82a629e28027626e26a25825624023a22221a21020a2041fe1fc1f61ec1e61de1d81d21cc1c21c01b41aa1a41a219c19618c17a17216e16816015c15a14213812c12411a11810e1060fa0f00ee0e40de0d80ca0c40c00ba0b20a009c08808206605804c04803402e01e01c01201000a006000016db)) (cond (Nat.ble j 5) (cond (Nat.ble j 4) 0x8f48f28ee8da8d68d48b88b089a88e88087a87687486a86285885684a83a83883482c82682081c8087fc7ea7de7da7d27cc7c87c07b67b47ae79879078c78678477876e76c76675074e73273070e7086f66ee6e46e26dc6cc6c66b86b46a869c69a69468868267e67266c66465865464e64264062e62862461e6126105fa5f25e85e65d65ca5c45b85b65b05ac5a659a58c56856455c55654a54053252c52051a51451050e4f84f64f24f04e64e44de4d44ce4c84ba4b449e49849649248448047846645c45a45644243243042441e41240c4083fc3f63ee3e23de3d83ca3c63c03ae3a839c38437c37236c36a35e34e34c34834234032432231c3103062fe2fa2f42d62d02bc2b82b62aa2a029e29828e28c28027c26826425224a24423e23a23422822221c21420e20a2021fe1f61f01e01da1ce1cc1c81ba1b01ae19e19618c17817417216816215a14e12c1261181141081061000fc0de0dc0d20ca0c40ba0a209609008207e07c07806a06606004c04604204003603402a01800c00400001fe7 0x98c98497e97a95694a93e93893692a92091890e8fc8f68e88e48d28ca8c08ba8b28a089488e88888287e86c86686485a84e84884283a82a82481e81c8108068007f87f27ec7e87e07da7ca7c47b67b27a679e79a79278877c77a77675c75874a74472e72271a71670e7086fe6fc6f26f06e46d46cc6c66a46a269e69669067867266e66c66666264a64863262c62a62660c6085f45ee5e45e25d85d25c65c45be5b85b45a65a059a59057c57856055a55855454e54654053a52e5285245225004f44e84e64d64d44ca4c24be4aa49248648246e46a46445c44043e42842041040a4044023fc3f03ec3d83d43ce3c03b43a83a239838a37a37836235a35635034433833032a31e31a31430c3082ee2de2ca2c62c42ba2b82ae29c29028e28a27627026c26025e25425224823421c21220c2041fe1ee1e61dc1da1be1b81ac1aa1a419418e18c18618017617015014613e13412211410e10a1040f80f60e40e00cc0c80c20bc0b00a80a409609008a08607e06806004404203202602401800e000028df) (cond (Nat.ble j 6) 0x97497296896295c95494a94893e93893693092c91a91290c9028f08ea8e48d68ca8be8b48b28ac8a289488e88487c87687286685e84883a83681880a7fe7f87f47ec7e27dc7c27bc7b87b07a67a479478c78077c77676e75e75074c74474073873272c72672271c71470e70a6fc6ec6de6d26ce6c06ba6b66b46ae69269067467266e66866666065a65664863862a62060e6026005f65f05e85e45dc5d85d25c65c45b259c59658858458257056655a53c53a53451e5105064f24ee4e04da4d64d04ac49849449248847a47446245e44c44a44043e42041c3fe3fc3f23ea3e43e03de3cc3c83c63c23b43a239839638037836e36635435034e34833232c32a32031e31230e30c3083023002f62e22d22cc2c42be2ae2a829a29028227226425a24c24023622e22822221c2121fe1fa1f41e81e61d61c81ac1aa1a41a019218e18217c16415c15214a13e13413211411010a1040fc0f80f00ec0d80d20c60c00bc0b609808a08407e07a06206005c05a04804403e03803002a01e00c0080060000326f 0x9d29c69ba9b89ae99a98a98898296c96095e95494c93c93691e91c9109069048e68e28d48ca8c88b88b68b08ac89a88e87a87086485e85c85685084a84683482e8228168148047fc7f87f67f27ec7da7d27c87c07ba7b47b079e79879677476275a74474273e73273072a71a7126fc6ee6e86de6d66d06c06a86a269c69469068e68867e66c66666065e64e63a63462e62a6246126106045fe5fa5f25d65ca5c85c25b659e58658257657056454a54654053e52c52051c5165145045024f64ea4e64c84c24bc4b44ae49c49247847246c46845044e44a43c43643042c4264083fc3f63f43e83de3d83ca3b839c39638838437237036a36434c34834634231831630a2fa2f22ec2e62e22d42d02ce2ca2c82c42ac29228c28227026e26224c23e23a23422e22821c21a2142101fe1da1d41cc1c61c01ba1b61a81a219c19018618418017e17a14e14a14213e13812c12a12612411810e1020fc0ea0e80dc0d20ca0c00b20a209409007c07607006605e05a04e04003402a02201c01800c00a00003bf5))) (cond (Nat.ble j 11) (cond (Nat.ble j 9) (cond (Nat.ble j 8) 0x9d09cc9b89ae9ac9a89a299c99498e98a97096695494c94093092e9229108fe8f88f48e88dc8da8d68c88c28bc8b88b28ac8a088e88687a87686485e85c85284484083e83282c8228208148087fe7f67f07da7d87c27bc7b47aa7a879278c78077876875a75675074e74273672c72471a71870e7086f46c06ba6b46a66a069a68e68867e67c67265a65464864263c63663462e62861e61861060c60a6066046005f25e65e25dc5da5d45ac59e59458c58057056a56255854c54653a53453252e5165145024fc4ec4ea4d84b64b04ae4a84a449248447e46c46846044a44443642a40e40c4084063fa3dc3d23be39a39439038a37c36c36435e35234634033432a31e31630c2f42e02c82c22be2a029429228228027c26e26425824424023a23222e2282222142082041f21ea1e61d81cc1c01b01ae1aa1a419819618417817417216015c15615014a13e13612c12010c1060fc0fa0f60f00ee0d80d00c40b40b20a80a60a20a008406c06a06406005a04e04c03a03002a02801e01c01600a000045d9 0x9f09ea9da9cc9c69ae9a899e99c99697296c96895495094a94293092692491891290e9068fc8fa8f48e88de8cc8c48c08be8ae8ac8a687e87c87886686085e8548408368248228168068007fa7f27da7ce7c87be7b27b079e79877477076475c7587567527507447387267026fe6ec6e06de6da6d46c66c26bc6b06ae69e69c69068a68468067466866666065c64e64463e63862a61a6086025fa5e85d65ca5c05b85b45ac5a25a058e58a57c57856c55e55854e54853c53a5305225165044fa4ee4e24e04c24be4bc4b24b04a64a449a49248c48848646a46446245e45044c44644444043a42c40a3fc3f03ea3e63e03d83d43d23b43ae39c39839639237436e36635033c33632c31a31831430c3022fc2f62ee2e82e42d22c42be2b229c29629427827026c26a26626425a24824623423022421c21220a1f81f41f21e81e01da1ca1c219a19818617617416816215e15c15814c14013e13412611a1080f20f00e40d40c80c20a409809609008607a06e06c05405004e02c02a02000c00800004faf) (cond (Nat.ble j 10) 0xa3aa38a28a14a10a029ce9cc9c69c09bc9b69ae99e99299097e96c96695c95494e94a93892c92a9269248fc8f48ee8ea8e48dc8d28b48ae8a28a089a89088a87687086c86685884e84083081c8188168047ec7e27e07da7d67c87be7aa7a67a479a78877c76a76275e75874473872e72871c70e70a6fc6ec6d46c86c26ba6b46ae6a268667e67266064a63663262461e61460c6025f05e85e45ca5c65b45b25ac5a659658a58458257656055854c52850a5064fe4f44ee4da4d44c44c24b84a649849448848047c47a47647046a46245c45644c44043a42c4264224164104083fc3f83f23e43c83bc3b63b43aa3a439e39639038c38036836636235a35434833c32c32632031831230e30c2f62d82d62cc2c62c42be2a029c29a29628828227e27826c25e25a25825424c24224023a2242182001f21e61d61c81b619a19818c17a17416e16815e15014c14a13e13412210a0f80f20f00ec0e40d40ce0c60b60aa09c08a07e07806e06606206005c05004e04404203c03803202a02000c002000059b1 0xa26a14a089ec9e09de9d49d29c89c29b69aa9a499098c98497296e96095094a94293c93893692091e90e9068fc8dc8d88c48c08ba8b28ac8a88a28a089488e88888487887687086c86a86684684283c83a82a8168108007f27ec7d07ce7b07a67a479a79878677076a76875274a73e7387347227207166f86f26da6d26b46a46a269e69868c68667a67865c64e64863c6186085f65f45f05e45d65d25cc5c65c45b45a859a59458257c57656055a55855454053a52851e51c5125105004fe4f24e84e24d64ce4c24b04aa49848247c47a47446e46a46845e45c45645044c44a43e42842241a4143f63f03de3d23ce3bc3a239639238a38036c36235635034834233833032a3243143062fc2f42e22de2d62ca2c62ac2a82a629c29a28e28427226c25e25825224c24223a22e21821221020c2041f41d61ca1be1b61b21a41a019e18e18217016816415e15c15014a14013212211c10a1081020ec0da0d80d20bc0b40b00a409e09608607806e06005a05404a03c03803202601a014012006000063ef)) (cond (Nat.ble j 13) (cond (Nat.ble j 12) 0xa74a6ea6ca62a60a56a4aa42a3ca26a1ea14a0e9f09e29dc9d89d29ca9be9b89ae9a299c99699096a95a94894694293492a91e91690a9069048ee8ec8da8c88c48ac8a089e88887486e85c85885284c83e82882681c81680a7f87ec7e47de7d47ce7c27ba7a47a279e79078a78678077a77477276075474873672672470e7086f06e46d06ca6c66a26a069a69469068467667266465464662a6286226166045fe5dc5d05ce5c85b25aa5a659458857c57656e56a56854a54454052651450a4f64ec4e64de4d84cc4c24c04b64b44b049c48c48447e47846846045a45043e42c42441840e4024003fa3f03e43de3d83ca3c43ba3b43b23ac39637e37036c35234c34834634233a31c30a2fe2ee2e82e22d62ce2b82b02ac2a429428e27a27627026225e24c24023a23822221c2102082021f81e61e01de1da1d21cc1c01bc1b61b41a81a419e19818c18618417816e16c16616214e14a13c1361261181081000fa0f60e40e20dc0d20cc0a80a608807e07c07206a06406005e02e02401c01200006e17 0xa32a28a20a1c9fe9f09ec9e69da9cc9ba9b49b09ae9aa99e99c99098a98097497294a93292691e91a9129089068f48ea8e88ca8c48be8ae8a689c89a88888487887086a86085284c8468428368348288188168108007fa7f87e27d07b67b27ac7aa78e78c78878077a77676e75873a73873472e72071a6f86f26e46d86ce6cc6c66b66ae6a86a469e69c68468067e66666265c65664a63e6266246186126086065fc5e85e45de5dc5d65d25cc5c05b25ae5ac5a059a59659457056c56655855454053652a52852251850a4fa4f84e24e04ce4c44be4b84b04aa4a64a449e48848647446e46245845044644040e3fe3f63ec3de3d43d23b43a239c38638437236835c35a35635433e33231e31a31430c3062f62e22dc2ca2c02ba2a62a22a029628828428226c26426025821020c20a2061fe1e81d41d01ca1c41c21b619819218e18618017c17a17016a16215e14414013a13813412211c11a11610e0fe0fc0de0d40d20c80c20b60aa0a409609007206c06605004804403e02a01800c00200007895) (cond (Nat.ble j 14) 0xa72a68a5aa54a3ea3ca32a24a1aa14a0e9f69e29de9dc9d89d09ca9c09ba9b29ac9a098e98497896c96a95894e94893c93092e92891290c90a9068ec8e08da8d48c48c288e88885284483e83a8388268228088027fe7fc7f87f27e67e47d47b67aa7a879e79078c78077a77276675474a73c73072c72672070c7027006f46ea6e46cc6c66b269468868267e67666a65e65865464c64263c63a62e62461e61c6046005d65c45c25b65ac59859258257456e56855255054c54a53452850e4fc4f84f64ec4e44da4d24c04b64b04a84a249c48c48a47846646045c45044e44842642041a4084024003f63f43e83e43d83d63ca3b83ae3a639437e37237036a36035234834033a33032e32a31c31230c3063042fe2e82da2d62d42b82ac2a029e29428e28228027c23e23a2282222202141fe1e01da1c61c21bc1b41a819619218017817216c15615414414213613011e11a11810e1081060fc0ea0e20d80c00a009a09608e08808408207e07207006606405e05a05204c03c02e02a022010006000082cf 0xa7ea78a72a68a5ca56a4aa38a2ca24a14a02a009f69ee9e89de9dc9d89d09ca9ba9b49b29a29a099498a97897697096694e94c94694293490a8e28e08da8d68d48c489e88e88887486285e85c85685284484083482e82681a8048027fc7f07de7da7d27cc7c67bc7ae7aa78c78676875a74a74473c72071270e70c7086f46f06ea6e46b86ae6a669c69468a68267c66c65a65864c63c63a6185fa5e85e25e05c45be5b65b05a659858c57c57a57056a56856455e55255054653e53252c52852251a5165104fc4ec4e64d44c64ba4a849e49849649248047e46e46646246044243e42a42040c4063f63f43ea3e23d83cc3b83a83a238e38436a36635e35434234033a33032a3183122f82f42e82e62e02dc2d62ca2c82bc2b22ac29e29428627a26e25e25c25825225024423e23222821620e20a1fe1f81f01ea1e41d21c81c21ba1a419c19018c18017817416c16215615415013613212411e11a11810e1080f60ca0c40ba0a609c09a08407e07807006a05a05204c04003602a01e01600400008d5b))))
def primeAt (i : Nat) : Nat :=
  force (Nat.div i 256) (fun j => Nat.add (Nat.mod (basep j) 1048576)
    (Nat.mod (Nat.shiftRight (basep j) (Nat.add 20 (Nat.mul 12 (Nat.mod i 256)))) 4096))

lemma force_eq (n : ℕ) (f : ℕ → ℕ) : force n f = f n := by cases n <;> rfl

lemma first : primeAt 0 = 2 := by decide +kernel

def Valid (k : ℕ) : Prop :=
  ∀ i, i ≤ k → (primeAt i).Prime ∧ tally (primeAt i) = i+1 ∧
    tally (primeAt i - 1) = i ∧ primeAt i ≤ 38873

lemma Valid.restrict {i k : ℕ} (h : Valid k) (hi : i ≤ k) : Valid i :=
  fun j hj => h j (le_trans hj hi)

lemma gapless {k : ℕ} (h : Valid (k+1)) :
    primeAt k < primeAt (k+1) ∧ 2 < primeAt (k+1) ∧
    tally (primeAt k) = tally (primeAt (k+1)-1) := by
  obtain ⟨hp,he,_⟩ := h k (by omega)
  obtain ⟨_,hs,ht,_⟩ := h (k+1) le_rfl
  have hl : primeAt k < primeAt (k+1) := by
    by_contra! hn
    have := tally_mono hn
    omega
  exact ⟨hl,lt_of_le_of_lt hp.two_le hl,he.trans ht.symm⟩

def sieveAt (w b z : Nat) : Nat → Nat
 | 0 => spanMask w b
 | k+1 =>
   let m := sieveAt w b z k
   let p := primeAt (k+1)
   Nat.land m (Nat.xor (ones (Nat.mul w b)) (stripe w b p z))

lemma survive_step {k : ℕ} (h : Valid (k+1)) (u : ℕ) :
    u.Coprime (primeAt (k+1)).factorial ↔
      u.Coprime (primeAt k).factorial ∧ ¬ primeAt (k+1) ∣ u := by
  obtain ⟨hl,hu,he⟩ := gapless h
  have hp := (h (k+1) le_rfl).1
  have hd : (primeAt (k+1)).factorial = primeAt (k+1) * (primeAt (k+1) - 1).factorial := by
    simpa only [show primeAt (k+1)-1+1 = primeAt (k+1) by omega] using
      Nat.factorial_succ (primeAt (k+1)-1)
  rw [hd, Nat.coprime_mul_iff_right, and_comm,
    across (show primeAt k ≤ primeAt (k+1)-1 by omega) he, Nat.coprime_comm (n := u) (m := primeAt (k+1)),
    hp.coprime_iff_not_dvd]

lemma mask_bit {w b k i : ℕ} (hw : 0 < w) (h : Valid k) (hi : i < b) (z : ℕ) :
    (sieveAt w b z k).testBit (w*i) = true ↔ (2*(z+i)+1).Coprime (primeAt k).factorial := by
  induction k with
  | zero =>
    rw [sieveAt, span_bit hw, first, show Nat.factorial 2 = 2 by decide]
    have hodd : (2*(z+i)+1).Coprime 2 := by
      rw [Nat.coprime_comm, Nat.prime_two.coprime_iff_not_dvd]
      omega
    exact iff_of_true ⟨Nat.mul_lt_mul_of_pos_left hi hw, dvd_mul_right _ _⟩ hodd
  | succ k ih =>
    have hp := (h (k+1) le_rfl).1
    have hd := (gapless h).2.1
    have hu : w*i < w*b := Nat.mul_lt_mul_of_pos_left hi hw
    have ho : (ones (w*b)).testBit (w*i) = true := by
      rw [ones_eq, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
      exact hu
    change (sieveAt w b z k &&& (ones (w*b) ^^^ stripe w b (primeAt (k+1)) z)).testBit _ = _ ↔ _
    rw [Nat.testBit_and, Bool.and_eq_true, Nat.testBit_xor, ho,
      ih (h.restrict (by omega)), survive_step h, ← stripe_dvd hp hd z i,
      ← stripe_bit hw hp.pos hi z]
    cases (stripe w b (primeAt (k+1)) z).testBit (w*i) <;> simp

lemma mask_in_span {w b z k i : ℕ} (hw : 0 < w)
    (h : (sieveAt w b z k).testBit i = true) : i < w*b ∧ w ∣ i := by
  induction k with
  | zero => rw [sieveAt,span_bit hw] at h; exact h
  | succ k ih =>
    simp only [sieveAt,Nat.land_eq,Nat.testBit_and,Bool.and_eq_true] at h
    exact ih h.1

/-! The short partial-sieve queries. The only candidates left after
removing multiples of 2 are indexed in increasing order by i ↦ 2*i+1. -/

def localBits (k j : Nat) : Nat := sieveAt 16 8192 (Nat.mul j 8192) k
def totals (k : Nat) : Nat → Nat
 | 0 => 0
 | j+1 => Nat.add (totals k j) (Nat.mod (localBits k j) 65535)
def readPhi (k x : Nat) : Nat := force k (fun k =>
  force (Nat.div x 8192) (fun j => Nat.add (totals k j)
    (Nat.mod (Nat.land (localBits k j) (ones (Nat.mul 16 (Nat.mod x 8192)))) 65535)))

def passed (k i : ℕ) : Prop := (2*i+1).Coprime (primeAt k).factorial

instance passedDec (k : ℕ) : DecidablePred (passed k) :=
  fun i => inferInstanceAs (Decidable ((2*i+1).Coprime (primeAt k).factorial))

lemma even_fails {k : ℕ} (h : Valid k) (i : ℕ) :
    ¬ (2*i+1+1).Coprime (primeAt k).factorial := by
  intro hc
  have hf : 2 ∣ (primeAt k).factorial :=
    Nat.prime_two.dvd_factorial.mpr (h k le_rfl).1.two_le
  have hd := Nat.dvd_gcd (by omega : 2 ∣ 2*i+1+1) hf
  rw [hc.gcd_eq_one] at hd
  omega

lemma paired {k : ℕ} (h : Valid k) (i : ℕ) :
    rough (primeAt k) (2*i) = Nat.count (passed k) i := by
  induction i with
  | zero => simp [rough]
  | succ i ih =>
    rw [show 2*(i+1)=2*i+1+1 by omega, rough_succ, if_neg (even_fails h i),
      rough_succ, ih, Nat.count_succ, Nat.add_zero]
    by_cases hc : (2*i+1).Coprime (primeAt k).factorial
    · rw [if_pos hc, if_pos (show passed k i from hc)]
    · rw [if_neg hc, if_neg (show ¬ passed k i from hc)]

lemma rough_odds {k : ℕ} (h : Valid k) (n : ℕ) :
    rough (primeAt k) n = Nat.count (passed k) ((n+1)/2) := by
  rw [← paired h]
  rcases show 2*((n+1)/2) = n ∨ 2*((n+1)/2) = n+1 by omega with he|he
  · rw [he]
  rw [he,rough_succ, if_neg, Nat.add_zero]
  simpa only [show 2*(n/2)+1+1 = n+1 by omega] using even_fails h (n/2)

lemma small_part {k : ℕ} (h : Valid k) (j t : ℕ) (ht : t ≤ 8192) :
    (localBits k j &&& ones (16*t)) % 65535 =
      Nat.count (fun i => passed k (j*8192+i)) t := by
  have hs : Spaced (localBits k j) := fun i hi =>
    (mask_in_span (w := 16) (b := 8192) (z := j*8192) (k := k) (by decide) hi).2
  rw [pop_sparse hs _ (by omega)]
  apply countBy
  intro i hi
  exact mask_bit (w := 16) (b := 8192) (by decide) h (by omega : i < 8192) (j*8192)

lemma small_full {k : ℕ} (h : Valid k) (j : ℕ) :
    localBits k j % 65535 = Nat.count (fun i => passed k (j*8192+i)) 8192 := by
  have he : localBits k j &&& ones (16*8192) = localBits k j := by
    apply Nat.eq_of_testBit_eq
    intro i
    rw [Nat.testBit_and, ones_eq, Nat.testBit_two_pow_sub_one]
    by_cases hx : (localBits k j).testBit i = true
    · have hi := (mask_in_span (w := 16) (b := 8192) (z := j*8192) (k := k) (by decide) hx).1
      simp [hx,hi]
    · simp [Bool.eq_false_iff.mpr hx]
  exact he ▸ small_part h j 8192 le_rfl

lemma totals_ok {k : ℕ} (h : Valid k) (j : ℕ) :
    totals k j = Nat.count (passed k) (j*8192) := by
  induction j with
  | zero => simp [totals]
  | succ j ih =>
    rw [Nat.succ_mul,Nat.count_add]
    exact congrArg₂ Nat.add ih (small_full h j)

lemma read_ok {k : ℕ} (h : Valid k) (x : ℕ) :
    readPhi k x = Nat.count (passed k) x := by
  unfold readPhi
  rw [force_eq, force_eq]
  change totals k (x/8192) + (localBits k (x/8192) &&& ones (16*(x%8192))) % 65535 = _
  rw [totals_ok h, small_part h _ _ (by omega), ← Nat.count_add,
    Nat.mul_comm (x/8192), Nat.div_add_mod]

lemma read_rough {k : ℕ} (h : Valid k) (n : ℕ) :
    readPhi k ((n+1)/2) = rough (primeAt k) n :=
  (read_ok h _).trans (rough_odds h n).symm

def lite (m : ℕ) : Bool :=
  if m ≤ 32 then decide m.Prime else Nat.gcd m (Nat.factorial 32) == 1

lemma lite_ok (m : ℕ) (hm : m ≤ 1023) : lite m = true ↔ m.Prime := by
  unfold lite
  split
  · simp
  · rw [beq_iff_eq, ← Nat.coprime_iff_gcd_eq_one]
    exact prime_test (by omega) (by omega) (by omega)

def steps (f : ℕ → ℕ) (b : ℕ → Bool) (a : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 => steps f b a m && (f (a+m+1) == f (a+m) + (b (a+m+1)).toNat)

def ExactTo (f g : ℕ → ℕ) (n : ℕ) : Prop := ∀ x ≤ n, f x = g x

lemma base {f g : ℕ → ℕ} (h : f 0 = g 0) : ExactTo f g 0 := by
  intro x hx
  rwa [Nat.eq_zero_of_le_zero hx]

lemma advance {f g : ℕ → ℕ} {b : ℕ → Bool} {u : ℕ}
    (h : ∀ i, i+1 ≤ u → g (i+1) = g i + (b (i+1)).toNat)
    {a : ℕ} (m : ℕ) (ha : ExactTo f g a) (hu : a+m ≤ u)
    (hc : steps f b a m = true) : ExactTo f g (a+m) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [steps, Bool.and_eq_true, beq_iff_eq] at hc
    have hr := ih (by omega) hc.1
    intro x hx
    by_cases hl : x ≤ a+m
    · exact hr x hl
    rw [show x = a+m+1 by omega, hc.2, hr _ le_rfl, h (a+m) hu]

def tiny (n : ℕ) := Nat.mod (Nat.shiftRight 735720310829509383039090552836930404950793597200304822152052124142943382021959168085412629346636308690185713255597405070188767399296810233328456802862277277870677675801510325630374104218252375439745848997714246449515206799336556744009399666763430645462276082434519340879800579580573503457678578632410006309236112058421423366538703005537713652299092508044591317118562499255212119818294500409384865194734541266708087658217419844580558029284220432868076554459232617426660447937526954197776832557511893214303960803801254861992611103442520984055174916459696427241463547527703433179013776919437865313235326561398912175839509479666368471051122663790101117319431458046059398391084772266800764316125291575005921578432515325071299515700009663582954903472894289729024929619912730496409688390024093742353725161675824585370723108754427167852916172117791703460200428734127918009278334009342734742738181067636674226418341343205034287556486917071656042927620916019046561616243812445804874558101212751478607684294043202257136729295517571537140279901417681437415235584151448315433464603911405872988948252713047550309273699962349806218087947611317013785291230291614857937388812826977073186069971569912265769583954148788327231604466016201731379689168489477789298206040724261188695253215230129726655157617879125080890194920098537574017271852459794697464923809910349801714324284516932197587516871588089495388604020987117347625497469324523637604395451304395597154583135757486447126202535357446517491668347767211169263185780460107386134576671925860795440381351170881967148588187162635939612504861731514909345353051704316365146305941222793834148444141343690029370301879506324854900183346718980065303322731823219427960606384581057346714454984367609373488031910214388467744212953444224269407160404740692461037550544242157787956653861630858812263074137870304304509379863890455842995494789820566502145312917027227890985189705994854071789770380348903714427992960307864542995572940747886391845039113484984002158031007304682808543999271364590239574319251016135350246402944021725026195314233294772453952046318786712421861148874378804094717501448296235423646638293769584916621581107512278829013984390047416034556596896531044238601546142545485762939906167270434135362440889596154528213540277957119358974654176789598694879549506429135023999283172644248370027080746890509811239045407422408765449142767022184555607411971124445925577361458284583179421528251333914993489904760062478880281615619176852946944 (Nat.mul 8 n)) 256

set_option maxRecDepth 6000 in
lemma tiny_ok : ExactTo tiny tally 1023 := by
  have h (i : ℕ) (hi : i+1 ≤ 1023) : tally (i+1) = tally i + (lite (i+1)).toNat := by
    rw [tally_succ]
    have he := lite_ok _ hi
    by_cases hp : (i+1).Prime
    · rw [if_pos hp, he.mpr hp]; rfl
    · rw [if_neg hp, Bool.eq_false_iff.mpr (mt he.mp hp)]; rfl
  exact advance h (a := 0) 1023 (base (by decide +kernel)) (by decide) (by decide +kernel)

def shortTable (n : ℕ) := if n ≤ 1023 then tiny n else tally n

lemma short_ok (n : ℕ) : shortTable n = tally n := by
  unfold shortTable
  split
  · exact tiny_ok _ (by omega)
  · rfl

def row (f : ℕ → ℕ) (i : ℕ) : Bool :=
  let p := primeAt i
  decide (0 < p) && decide (p ≤ 38873) && (f p == i+1) && (f (p-1) == i)

def rows (f : ℕ → ℕ) (a : ℕ) : ℕ → Bool
 | 0 => true
 | k+1 => rows f a k && row f (a+k)

lemma row_spec {f : ℕ → ℕ} (hf : ∀ n ≤ 38873, f n = tally n) {i : ℕ}
    (h : row f i = true) :
    (primeAt i).Prime ∧ tally (primeAt i) = i+1 ∧
    tally (primeAt i-1) = i ∧ primeAt i ≤ 38873 := by
  simp only [row, Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  obtain ⟨⟨⟨hp,hb⟩,hn⟩,hh⟩ := h
  rw [hf _ hb] at hn
  rw [hf _ (by omega)] at hh
  refine ⟨?_,hn,hh,hb⟩
  have hs := tally_succ (primeAt i-1)
  rw [show primeAt i-1+1=primeAt i by omega,hn,hh] at hs
  by_contra hh
  rw [if_neg hh] at hs
  omega

lemma member_row {f : ℕ → ℕ} {a m : ℕ} (hv : rows f a m = true) :
    ∀ i, a ≤ i → i < a+m → row f i = true := by
  induction m with
  | zero => omega
  | succ m ih =>
    rw [rows, Bool.and_eq_true] at hv
    intro i h₁ h₂
    by_cases h : i < a+m
    · exact ih hv.1 i h₁ h
    · rw [show i=a+m by omega]
      exact hv.2

set_option maxRecDepth 5000 in
lemma seed : Valid 171 := by
  have h : rows shortTable 0 172 = true := by decide +kernel
  intro i hi
  exact row_spec (fun n _ => short_ok n) (member_row h i (by omega) (by omega))

lemma at171 : primeAt 171 = 1021 := by decide +kernel

set_option maxRecDepth 5000 in
lemma count1023 : tally 1023 = 172 := by
  rw [← tiny_ok 1023 le_rfl]
  decide +kernel

lemma smallFinish {n : ℕ} (hl : 1023 ≤ n) (hu : n < 1048576) :
    score (primeAt 171) n = tally n := by
  have hh : tally (primeAt 171) = tally 1023 := by
    rw [count1023]
    exact (seed 171 le_rfl).2.1
  rw [gap (by rw [at171]; decide : primeAt 171 ≤ 1023) hh]
  exact finish (by decide) hl (by omega)

def low (n : Nat) := cond (Nat.ble n 1023) (tiny n)
  (Nat.add (readPhi 171 (Nat.div (Nat.add n 1) 2)) 171)

lemma low_ok {n : ℕ} (hn : n < 1048576) : low n = tally n := by
  change cond (Nat.ble n 1023) (tiny n) (readPhi 171 ((n+1)/2)+171) = _
  by_cases h : n ≤ 1023
  · rw [Nat.ble_eq.mpr h, cond_true, tiny_ok n h]
  rw [Bool.eq_false_iff.mpr (mt Nat.ble_eq.mp h), cond_false, read_rough seed,
    ← smallFinish (by omega) hn, score, (seed 171 le_rfl).2.1]
  omega

lemma addRows {k : ℕ} (h : Valid k) (m : ℕ) (hv : rows low (k+1) m = true) :
    Valid (k+m) := by
  intro i hi
  by_cases hl : i ≤ k
  · exact h i hl
  exact row_spec (fun _ h => low_ok (by omega)) (member_row hv i (by omega) (by omega))

/-! Verify successive prime counts at both sides of each proposed prime. -/

set_option maxRecDepth 16000 in
def index1027 : {v : ℕ // Valid v} :=
  ⟨1027, addRows seed 856 (by decide +kernel)⟩

set_option maxRecDepth 16000 in
def index4095 : {v : ℕ // Valid v} :=
  ⟨4095, addRows index1027.property 3068 (by decide +kernel)⟩


lemma primes_ok : Valid 4095 := index4095.property
lemma at1027 : primeAt 1027 = 8191 := by decide +kernel

end Rays

namespace Rays
def ink : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,m => m
  | f+1,b,p,m =>
    bif Nat.ble b p then m else
    ink f b (Nat.add p p) (Nat.lor (Nat.shiftLeft m p) m)

def brush (b p z : Nat) :=
  Nat.shiftRight (ink 22 (Nat.add b p) p 1) (Nat.mod (Nat.add z (Nat.div (Nat.add p 1) 2)) p)

def color (b z : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.lor (color b z k) (brush b (primeAt (k+1)) z)

def sharp (b z k : Nat) :=
  Nat.xor (ones b) (Nat.land (ones b) (color b z k))


def width : Nat := 262144
def key : Nat := 1900
def slab (j : Nat) := sharp width (Nat.mul j width) key

structure Slab where
  j : Nat
  v : Nat
  ok : v = slab j

end Rays

namespace Rays

/- Instead of a large division for each prime in each block, double
the length of a periodic bit pattern until it covers the block and
one additional period for the shift. -/
def Pattern (p w m : ℕ) : Prop := ∀ i, m.testBit i = true ↔ i < w ∧ p ∣ i

lemma start_pattern {p : ℕ} (hp : 0 < p) : Pattern p p 1 := by
  intro i
  rw [show (1 : ℕ).testBit i = decide (0 = i) by
    simpa using (Nat.testBit_two_pow (n := 0) (m := i)),decide_eq_true_eq]
  constructor
  · rintro rfl;exact ⟨hp,dvd_zero _⟩
  · rintro ⟨h,hd⟩
    by_contra he
    exact (not_le.mpr h) (Nat.le_of_dvd (by omega) hd)

lemma Pattern.twice {p w m : ℕ} (h : Pattern p w m) (hd : p ∣ w) :
    Pattern p (w+w) ((m <<< w) ||| m) := by
  intro i
  rw [Nat.testBit_or,Nat.testBit_shiftLeft,Bool.or_eq_true,Bool.and_eq_true,
    decide_eq_true_eq,h,h]
  by_cases hl : w ≤ i
  · rw [Nat.dvd_sub_iff_left hl hd]
    omega
  · omega

lemma ink_spec {p w m b : ℕ} (h : Pattern p w m) (hd : p ∣ w) (f : ℕ)
    (hf : b ≤ w * 2^f) {i : ℕ} (hi : i < b) :
    (ink f b w m).testBit i = true ↔ p ∣ i := by
  induction f generalizing w m with
  | zero =>
    rw [ink,h,and_iff_right]
    simpa only [pow_zero,mul_one] using hi.trans_le hf
  | succ f ih =>
    rw [ink]
    cases e : Nat.ble b w with
    | true =>
      rw [cond_true,h,and_iff_right (hi.trans_le (Nat.ble_eq.mp e))]
    | false =>
      rw [cond_false]
      apply ih (h.twice hd) (Nat.dvd_add hd hd)
      rw [Nat.add_mul]
      rw [pow_succ,← Nat.mul_assoc,mul_two] at hf
      exact hf

lemma brush_ok {p i : ℕ} (hp : 0 < p) (hi : i < width) (z : ℕ) :
    (brush width p z).testBit i = true ↔ p ∣ z+(p+1)/2+i := by
  let s := (z+(p+1)/2)%p
  have hu : s+i < width+p := by have hs : s < p := Nat.mod_lt _ hp;omega
  have hf : width+p ≤ p*2^22 := by unfold width;omega
  change (ink 22 (width+p) p 1 >>> s).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight,ink_spec (start_pattern hp) (dvd_refl _) 22 hf hu]
  simp only [s,Nat.dvd_iff_mod_eq_zero,Nat.mod_add_mod]

lemma color_spec {i k : ℕ} (h : Valid k) (hi : i < width) (z : ℕ) :
    (color width z k).testBit i = false ↔ passed k (z+i) := by
  induction k with
  | zero =>
    rw [color,Nat.zero_testBit,passed,first,show Nat.factorial 2 = 2 by decide,
      Nat.coprime_comm,Nat.prime_two.coprime_iff_not_dvd]
    exact iff_of_true rfl (by omega)
  | succ k ih =>
    obtain ⟨hp,_⟩ := h (k+1) le_rfl
    change (color width z k ||| brush width (primeAt (k+1)) z).testBit i = false ↔
      (2*(z+i)+1).Coprime (primeAt (k+1)).factorial
    rw [Nat.testBit_or,Bool.or_eq_false_iff,ih (h.restrict (by omega)),passed,
      Bool.eq_false_iff,ne_eq,brush_ok hp.pos hi,stripe_dvd hp (gapless h).2.1,survive_step h]

lemma slab_bit {i : ℕ} (hi : i < width) (j : ℕ) :
    (slab j).testBit i = true ↔ passed key (j*width+i) := by
  have hu : (ones width).testBit i = true := by
    rw [ones_eq,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
    exact hi
  change (ones width ^^^ (ones width &&& color width (j*width) key)).testBit i = true ↔ _
  rw [Nat.testBit_xor,Nat.testBit_and,hu,
    ← color_spec (primes_ok.restrict (by decide : key ≤ 4095)) hi (j*width)]
  cases (color width (j*width) key).testBit i <;> decide

lemma key_prime : primeAt key = 16411 := by decide +kernel

end Rays

namespace Rays

/- Each slab covers 262144 consecutive odd numbers. We count it in
four pieces, saving the running total after each 65536 odd numbers.
This limits the width of the intermediate masks in rank queries. -/
def piece : ℕ := 65536
def portion (m j : Nat) :=
  Nat.shiftRight m (Nat.mul (Nat.mod j 4) piece)

lemma portion_bit {i : ℕ} (hi : i < piece) (j : ℕ) :
    (portion (slab (j/4)) j).testBit i = true ↔ passed key (j*piece+i) := by
  have hl : j%4*piece+i < width := by unfold piece width at *;omega
  have he : j/4*width + (j%4*piece+i) = j*piece+i := by unfold width piece;omega
  change (slab (j/4) >>> (j%4*piece)).testBit i = true ↔ _
  rw [Nat.testBit_shiftRight,slab_bit hl,he]

def pop (v : Nat) := laneCount v (spanMask 16 4096) 16

lemma popSlab_ok (v : ℕ) : pop v = Nat.count (fun i => v.testBit i = true) piece :=
  pop_dense v 4096 (by decide)

lemma part_count (j t : ℕ) (ht : t ≤ piece) :
    pop (portion (slab (j/4)) j &&& ones t) =
      Nat.count (fun i => passed key (j*piece+i)) t := by
  rw [popSlab_ok]
  let P := fun i => (portion (slab (j/4)) j &&& ones t).testBit i = true
  have h : Nat.count P piece = Nat.count P t := by
    have he : Nat.count (fun i => P (t+i)) (piece-t) = 0 := by
      rw [Nat.count_iff_forall_not]
      intro i _
      simp [P,ones_eq]
    have ha := Nat.count_add P t (piece-t)
    rwa [Nat.add_sub_of_le ht, he, Nat.add_zero] at ha
  refine h.trans (countBy ?_)
  intro i hi
  simp only [P, Nat.testBit_and, ones_eq, Nat.testBit_two_pow_sub_one,
    Bool.and_eq_true, decide_eq_true_eq, and_iff_left hi, portion_bit (lt_of_lt_of_le hi ht)]

def boundary (j : ℕ) := Nat.count (passed key) (j*piece)

def ValidShelf (s : ℕ → Slab) (o : ℕ → ℕ) (a : ℕ) :=
  ExactTo o boundary a ∧ ∀ j < a, (s (j/4)).j = j/4

def increase (s : ℕ → Slab) (o : ℕ → ℕ) (a : ℕ) : ℕ → Bool
  | 0 => true
  | m+1 =>
    increase s o a m && Nat.beq (s ((a+m)/4)).j ((a+m)/4) &&
    Nat.beq (o (a+m+1)) (Nat.add (o (a+m)) (pop (Nat.land (portion (s ((a+m)/4)).v (a+m)) (ones piece))))

lemma shelf_succ {s : ℕ → Slab} {o : ℕ → ℕ} {a : ℕ} (ha : ValidShelf s o a) (m : ℕ)
    (h : increase s o a m = true) : ValidShelf s o (a+m) := by
  induction m with
  | zero => exact ha
  | succ m ih =>
    rw [increase,Bool.and_eq_true,Bool.and_eq_true,Nat.beq_eq,Nat.beq_eq] at h
    obtain ⟨ho,hs⟩ := ih h.1.1
    constructor
    · intro j hj
      rcases Nat.lt_or_eq_of_le hj with hlt|rfl
      · exact ho j (by omega)
      · have hc := h.2
        change o (a+m+1) = o (a+m) + pop (portion (s ((a+m)/4)).v (a+m) &&& ones piece) at hc
        rw [(s ((a+m)/4)).ok,h.1.2,part_count _ _ le_rfl,ho _ le_rfl] at hc
        change o (a+m+1) = _
        rw [hc,boundary,boundary,show a+m.succ = (a+m)+1 by omega,Nat.succ_mul,Nat.count_add]
    · intro j hj
      rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hj) with hlt|rfl
      · exact hs j hlt
      · exact h.1.2

def midway (s : Nat → Slab) (o : Nat → Nat) (n : Nat) : Nat :=
  let x := Nat.div (Nat.add n 1) 2
  force (Nat.div x piece) (fun j =>
    Nat.add (Nat.add (o j) (pop (Nat.land (portion (s (j/4)).v j) (ones (Nat.mod x piece))))) key)

lemma midway_ok {s : ℕ → Slab} {o : ℕ → ℕ} (h : ValidShelf s o 88)
    {n : ℕ} (hl : 16411 ≤ n) (hu : n < 11534335) : midway s o n = tally n := by
  let x := (n+1)/2
  have ht : x/piece < 88 := by unfold piece x;omega
  have hm : x%piece ≤ piece := le_of_lt (Nat.mod_lt _ (by decide))
  have hv : Valid key := primes_ok.restrict (by decide)
  unfold midway
  rw [force_eq]
  change o (x/piece) + pop (portion (s (x/piece/4)).v (x/piece) &&& ones (x%piece)) + key = _
  rw [h.1 _ ht.le,(s (x/piece/4)).ok,h.2 _ ht,boundary,
    part_count _ _ hm,← Nat.count_add,Nat.mul_comm (x/piece),Nat.div_add_mod]
  change Nat.count (passed key) ((n+1)/2) + key = _
  rw [← rough_odds hv, ← finish (a := primeAt key)
    (by rw [key_prime];decide) (by rw [key_prime];exact hl) (by rw [key_prime];omega),
    score,(hv _ le_rfl).2.1]
  omega

end Rays

namespace Rays

set_option maxRecDepth 8000 in
def m0 : Slab := by
  refine ⟨0,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m1 : Slab := by
  refine ⟨1,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m2 : Slab := by
  refine ⟨2,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m3 : Slab := by
  refine ⟨3,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m4 : Slab := by
  refine ⟨4,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m5 : Slab := by
  refine ⟨5,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m6 : Slab := by
  refine ⟨6,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m7 : Slab := by
  refine ⟨7,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m8 : Slab := by
  refine ⟨8,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m9 : Slab := by
  refine ⟨9,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m10 : Slab := by
  refine ⟨10,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m11 : Slab := by
  refine ⟨11,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m12 : Slab := by
  refine ⟨12,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m13 : Slab := by
  refine ⟨13,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m14 : Slab := by
  refine ⟨14,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m15 : Slab := by
  refine ⟨15,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m16 : Slab := by
  refine ⟨16,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m17 : Slab := by
  refine ⟨17,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m18 : Slab := by
  refine ⟨18,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m19 : Slab := by
  refine ⟨19,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m20 : Slab := by
  refine ⟨20,?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
def m21 : Slab := by
  refine ⟨21,?_,?_⟩
  case refine_2 => conv_rhs => whnf

def shelf (j : Nat) : Slab := (cond (Nat.ble j 10) (cond (Nat.ble j 4) (cond (Nat.ble j 1) (cond (Nat.ble j 0) m0 m1) (cond (Nat.ble j 2) m2 (cond (Nat.ble j 3) m3 m4))) (cond (Nat.ble j 7) (cond (Nat.ble j 5) m5 (cond (Nat.ble j 6) m6 m7)) (cond (Nat.ble j 8) m8 (cond (Nat.ble j 9) m9 m10)))) (cond (Nat.ble j 15) (cond (Nat.ble j 12) (cond (Nat.ble j 11) m11 m12) (cond (Nat.ble j 13) m13 (cond (Nat.ble j 14) m14 m15))) (cond (Nat.ble j 18) (cond (Nat.ble j 16) m16 (cond (Nat.ble j 17) m17 m18)) (cond (Nat.ble j 19) m19 (cond (Nat.ble j 20) m20 m21)))))

def startAt (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0xb8efd0b6f790b500b0b30770b10ec0af14f0ad1d40ab1fe0a92500a72670a52ae0a33240a136609f3ee09d40909b41009944a09748b09546a0934860914ac08f4d708d49f08b4610894570874390854140833f90813c807f38007d32507b2db0792950772330751e307313307108506efd906cf4a06aeb3068e22066d63064cc7062bbf060ae605ea1d05c94d05a84b05873705661c05450f05238905025504e0f604bf91049ded047c9f045b0604396504177b03f59603d3a303b1f9038ffe036d89034b6303290a03067b02e3e002c128029e5e027b8a02586f0235410211c801ee3101ca7801a67c018246015ddd0138fd0113f700ee7600c88000a212007acb00526c00286f000000 (Nat.mul i 24)) 16777216

lemma startShelf : ValidShelf shelf startAt 0 := by
  exact ⟨base (by decide +kernel),fun j hj => (Nat.not_lt_zero j hj).elim⟩

set_option maxRecDepth 6000 in
lemma stop : ValidShelf shelf startAt 88 :=
  shelf_succ startShelf 88 (by decide +kernel)

open OMA.S_oeis_a389525

lemma at_rank {p i : ℕ} (hp : p.Prime) (hi : tally p = i) : prime i = p := by
  rw [tally,Nat.count_succ,if_pos hp] at hi
  rw [prime,← hi,Nat.add_sub_cancel]
  exact Nat.nth_count hp

lemma at_table {p i : ℕ} (hi : 1 ≤ i) (hu : i ≤ 4096) (hp : primeAt (i-1) = p) :
    prime i = p := by
  obtain ⟨ha,hb,_⟩ := primes_ok (i-1) (by omega)
  rw [← hp]
  exact at_rank ha (by omega)

lemma covers {p : ℕ} (hp : p.Prime) (hu : p ≤ 38873) :
    ∃ i < 4096, primeAt i = p := by
  have hm : tally 38873 = 4096 := by
    have h := (primes_ok 4095 le_rfl).2.1
    rwa [show primeAt 4095 = 38873 by decide +kernel] at h
  have ht := tally_mono hu
  rw [hm,tally,Nat.count_succ,if_pos hp] at ht
  let i := Nat.count Nat.Prime p
  have hi : i ≤ 4095 := by unfold i;omega
  obtain ⟨ha,hb,_⟩ := primes_ok i hi
  rw [tally,Nat.count_succ,if_pos ha] at hb
  exact ⟨i,by omega,Nat.count_injective ha hp (Nat.add_right_cancel hb)⟩

def initialProduct : Nat → Nat
  | 0 => 1
  | n+1 => Nat.mul (initialProduct n) (primeAt n)

set_option maxRecDepth 20000 in
set_option maxHeartbeats 8000000 in
def primorialCache : {v : ℕ // v = initialProduct 4096} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

lemma in_product {i j : ℕ} (hi : i < j) : primeAt i ∣ initialProduct j := by
  induction j with
  | zero => omega
  | succ j ih =>
    change primeAt i ∣ initialProduct j * primeAt j
    rcases Nat.lt_or_eq_of_le (Nat.le_of_lt_succ hi) with hh|rfl
    · exact dvd_mul_of_dvd_left (ih hh) _
    · exact dvd_mul_left _ _

lemma prime_large {p : ℕ} (hl : 38873 ≤ p) (hu : p ≤ 11534334)
    (hg : Nat.gcd p primorialCache.val = 1) : p.Prime := by
  by_contra hn
  have hs := Nat.minFac_sq_le_self (by omega : 0 < p) hn
  have hb : p.minFac ≤ 38873 := by
    by_contra! ht
    have := Nat.pow_le_pow_left (by omega : 38874 ≤ p.minFac) 2
    omega
  have hm := Nat.minFac_prime (by omega : p ≠ 1)
  obtain ⟨i,hi,he⟩ := covers hm hb
  have hd : p.minFac ∣ primorialCache.val := by
    rw [primorialCache.property,← he]
    exact in_product hi
  have := Nat.dvd_gcd (Nat.minFac_dvd p) hd
  rw [hg] at this
  exact hm.not_dvd_one this


def checkAt (i p : Nat) : Bool :=
  bif Nat.ble i 4096 then Nat.ble 1 i && Nat.beq (primeAt (Nat.sub i 1)) p else
    Nat.ble 38873 p && Nat.ble p 11534334 && Nat.beq (Nat.gcd p primorialCache.val) 1 &&
      Nat.beq (midway shelf startAt p) i

lemma checkAt_ok {i p : ℕ} (h : checkAt i p = true) : prime i = p := by
  unfold checkAt at h
  cases e : Nat.ble i 4096 with
  | true =>
    rw [e,cond_true,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
    exact at_table h.1 (Nat.ble_eq.mp e) h.2
  | false =>
    rw [e,cond_false,Bool.and_eq_true,Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,
      Nat.ble_eq,Nat.beq_eq,Nat.beq_eq] at h
    obtain ⟨⟨⟨hl,hu⟩,hg⟩,hr⟩ := h
    apply at_rank (prime_large hl hu hg)
    exact (midway_ok stop (by omega) (Nat.lt_succ_of_le hu)).symm.trans hr

/-- Proposed primes at square ranks, 64 entries of 24 bits per row. -/
def packedRow (j : Nat) : Nat := (cond (Nat.ble j 6) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 
  0x927d008d7900882100834d007ead0079f700755f007079006c5b0067cd00637d005f27005b1f00572300538f004fa9004c0f00481d0044c900416b003e05003afd0037f70034bb0031c7002f11002c390029830026cb00247d002221001fe1001d95001b5500195100177700158f0013bb00121d001073000edb000d85000c0b000ab500098500085f0007570006530005930004a90003f100033b00029500021d0001a30001370000e3000097000061000035000017000007000002000000 (cond (Nat.ble j 1) 
  0x2b5b502a997029e0902924b028651027abd026f210263b102580b024d750242e1023821022cc90222550217b7020dbb02035701f90101eeff01e51501db1f01d1c501c83701be7b01b4f701ab8101a22d019919018fb9018749017e57017573016d270164f5015cd701546f014c2d0143cb013c21013481012cd9012509011d6501165f010f190107a501009700f94100f28100eb8100e4d300de7700d85500d1e300cb9900c56f00bf8d00b9a700b3a500add100a7bf00a2a9009d270097d9 
  0x69f3d068d310679330666650653d50640df062e25061a4506078b05f63305e3cd05d1bd05bf6f05adff059aad0589c905779305660f0554db0543bb0532f30521bd0510a705000904efef04df9f04d01104bfc504af05049fcd049009047f99046f63045f91044fdd0440ad04319f0421f90413d104050d03f5db03e6dd03d84103c9eb03bbd303ae1903a0270391970382eb0375d903681b035ab5034da1033ff50332a10325df0318eb030bf902ff4d02f24502e5d902d98502cd9102c117)) (cond (Nat.ble j 4) (cond (Nat.ble j 3) 
  0xc6e270c53090c37970c1d650c03110be8b50bcde90bb3990b9a5b0b80390b66690b4ad50b31790b17db0aff2b0ae4c70acc570ab3d70a9a530a813f0a68a30a50590a38250a1fdd0a077509ef5f09d72f09becd09a6a3098e9d0976a9095f4b09487109312b091a5909034308ed1508d67f08c00b08aa3f0893b7087d3f0866e7085097083a650824bd080eab07f97f07e49d07cf8107ba5d07a4dd07903f077c0307678f0752a5073e9b072af907171707024d06ee4506da6b06c5bd06b2c3 
  0x14358d14132b13ef9713cc4f13a95d13874b1364711342e71321c712ff3d12ddd712ba3b1298171277931254591232e112122311f24911d14911b16311911311706b114f6b112fff110eab10ef3510d02f10b06b1091171071cb1052231032f11013330ff2f90fd4110fb5070f96010f783b0f5a9d0f3ca10f1ead0f004f0ee0c90ec3f30ea64d0e87d50e69a70e4ca10e2f190e12ab0df5c70dd8cd0dbc490d9f550d83050d66d30d4a130d2f350d135f0cf74f0cdb230cbf830ca3df0c8989) (cond (Nat.ble j 5) 
  0x1e04f31dd8ab1dadd31d83251d58cd1d2e6d1d03c31cd8b71caeed1c83b31c5ad51c31891c079f1bdd951bb4071b8b5b1b62571b38631b10791ae79f1abcaf1a95151a6c4b1a43371a1a1519f1f319ca8d19a14d197a11195313192c0719042318dc1b18b5d9188e5518685f1840cd18198717f2c117cb9917a5f9177f971758b517324b170c1116e7d316c27f169d4116786f16529b162e711609d515e50315c1c7159c6515779f1552f3152f5d150b2314e7f314c42f14a0ad147c4314596d 
  0x29eb2b29b6b5298193294f53291c4928e9b328b5cf288347285103281f6b27eb9127b96927868d27552127241326f2bb26bfa5268de9265d2d262c8125fa4d25c9c925985925680b2537dd25061324d5e524a5012474fb24456d2414e723e60123b5a323854f23554d23257f22f69722c64322987f226b65223c8b220db921e00921b0c321821521545b21264b20f7a920cb33209e4f20716f20444320171b1fea431fbd1b1f90211f64571f37231f0a231ede951eb36b1e882b1e5dc11e3271))) (cond (Nat.ble j 9) (cond (Nat.ble j 7) 
  0x37f0c737b3e53775cd373b1d37013536c63d368a25364eb936136f35d749359a4d355f853522e534e68b34aa193471113437b333fdaf33c4d3338ad133532d33165d32dd0732a347326b2d32308d31f80131bee9318679314e3731158b30ddd730a819306fc130388130019d2fc86f2f92152f5b372f23572eed0d2eb6d32e7f8d2e48512e11912dda412da53d2d6f532d38e32d02ff2cccd72c96952c61432c2bdd2bf68b2bbf9b2b8b0f2b55952b22292aee272abbd92a872f2a52c32a1fa9 (cond (Nat.ble j 8) 
  0x481aff47d62f4790cb474e0547097146c3d9467f05463bb345f75b45b3634570df452c3344e82944a3b5446135441ecb43dc11439a8f4359df43170142d495429269424f33420d0741cb0f41893d4146bf4103fb40c2d74080e3403fa93fff773fc0133f7f333f3f553efdc73ebba73e7be93e3c473dfd453dbd073d7fb93d40c53d01ef3cc05b3c817d3c41093c02f93bc53f3b86af3b49953b0a1d3acbf53a8e393a50713a13a739d6d33999313959ab391d2338e01b38a4fd3867ad382b6b 
  0x5a77cf5a2c0559df1159935359451758f83558a969585db1580fff57c1a357748f57297156ddbb5691b956452f55f7f555abfd55602b5513c554c9b3547c8754311f53e62d539bd3534fbf53054f52bbd55271615225cb51dd3b519295514a3b50ff5950b769506d255023d94fdc774f93e74f4c034f02c14eb9d14e70b14e29594de0f74d98c74d518f4d0a0b4cc1534c7a4f4c31994becbf4ba5df4b5ff94b19494ad2094a8e734a485d4a02d349bde549777d49323748ebb548a5b5485f41)) (cond (Nat.ble j 11) (cond (Nat.ble j 10) 
  0x6f09bb6eb3c16e5e176e07076db0856d59d16d038b6cac576c56d16c015d6bab276b57176b03c56aae996a58f36a051169b13d695cef69082168b51f686303680e3d67bc1167672367133966c049666df1661c9365c85b65743365214d64ce89647c57642ba163d97b6387fd6335bf62e54162928b6241e561ef6b619e71614bed60f90d60a8116057f16009435fb8f75f6b095f1ac35ec9635e7a7f5e28ed5dda8d5d8b1b5d3b815ced7d5c9eb55c4ff55bfd9b5bb1275b62b35b14555ac509 
  0x85dbd3857d83851db584bf4b8460378401ab83a1ed83438f82e44b82868f82296b81cc91816fa381116980b24d8054057ff5237f97e97f3b477edd477e80e37e24b37dc5f77d69cf7d0ed97cb2577c580b7bf97d7b9f137b41277ae5af7a89cd7a2db179d201797707791c3f78c0c57865a7780c9b77b27377594b77001b76a425764a9775ef877595e7753ceb74e387748ad77431e373db2b73813173288972d1177277f9721df371c59f716dd971173f70be4d70674d7010dd6fb75f6f6025) (cond (Nat.ble j 12) 
  0x9efa8b9e93e99e2b439dc1a19d5b059cf0fd9c8a179c21559bb97b9b506f9ae7039a807f9a19cf99b333994bad98e6c3987fc19816df97af4d974a1f96e2d5967b3b96143995ae83954a7394e3e3947deb9419f593b2f9934f3392ea0992858b92235791bfdd915b8790f8059092e7902ea98fca4d8f66598f01d18e9f4b8e3cf98dda178d770b8d15378cb2ef8c51718bf00d8b8d018b2c1f8ac9778a68b18a06ad89a49789412788e199887f5d881f6f87bed3875f4d86fdbb869d0b863b5d 
  0xae16ebada8c5ad3975accbc1ac5cebabef3bab827bab13e7aaa68faa3bd9a9cf85a960f3a8f68ba88b13a81f91a7b1e3a7452fa6da59a66eeba604d1a597cda52f1ba4c3cba45843a3ea73a37ff9a316ada2aea7a244d5a1db47a170dfa1080da09db9a034399fcb6b9f634f))))

def value (i : Nat) : Nat :=
  force (Nat.div i 64) (fun j =>
    Nat.mod (Nat.shiftRight (packedRow j) (Nat.mul 24 (Nat.mod i 64))) 16777216)

def validEntry (i : Nat) : Bool := checkAt (Nat.mul i i) (value i)

def inspectFrom (a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => inspectFrom a k && validEntry (Nat.add a k)

def Verified (b : ℕ) : Prop :=
  ∀ i, 1 ≤ i → i < b → prime (i^2) = value i

lemma add_weights {a b : ℕ} (ha : Verified a) (hab : a ≤ b)
    (h : inspectFrom a (b-a) = true) : Verified b := by
  have aux : ∀ k, inspectFrom a k = true → Verified (a+k) := by
    intro k
    induction k with
    | zero => exact fun _ => ha
    | succ k ih =>
      intro hk i hi hu
      rw [inspectFrom,Bool.and_eq_true] at hk
      rcases Nat.lt_or_eq_of_le (by omega : i ≤ a+k) with hl|rfl
      · exact ih hk.1 i hi hl
      · rw [pow_two]
        exact checkAt_ok hk.2
  simpa only [Nat.add_sub_of_le hab] using aux (b-a) h


lemma verified1 : Verified 1 := by
  intro i hi hu
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified129 : Verified 129 :=
  add_weights verified1 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified257 : Verified 257 :=
  add_weights verified129 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified385 : Verified 385 :=
  add_weights verified257 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified513 : Verified 513 :=
  add_weights verified385 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified641 : Verified 641 :=
  add_weights verified513 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified769 : Verified 769 :=
  add_weights verified641 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma verified868 : Verified 868 :=
  add_weights verified769 (by decide) (by decide +kernel)

end Rays

namespace Optimum
open Rays OMA.S_oeis_a389525

noncomputable def q (i : ℕ) := prime (i^2)

theorem mono : Monotone q := by
  intro i j h
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1)

def limit : ℕ := 867

lemma ranked {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ limit) : q i = value i :=
  verified868 i hl (Nat.lt_succ_of_le hu)

def SumAt (n i j k m : ℕ) : Prop :=
  1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2*n+1 = q i + q j + q k + 2*q m

end Optimum

namespace Optimum
open Rays

/-- A bounded representation. The parameter g controls the required
minimum gap between consecutive indices, before squaring. -/
def Fits (l u g n : ℕ) : Prop :=
  ∃ i j k m, SumAt n i j k m ∧ l ≤ m ∧ i ≤ u ∧
    m+g ≤ k ∧ k+g ≤ j ∧ j+g ≤ i

def test (l u g n i j k m : Nat) : Bool :=
  Nat.ble 1 m && Nat.ble l m && Nat.ble i u && Nat.ble i limit &&
    Nat.ble (Nat.add m g) k && Nat.ble (Nat.add k g) j && Nat.ble (Nat.add j g) i &&
    Nat.beq (Nat.add (Nat.mul 2 n) 1)
      (Nat.add (Nat.add (Nat.add (value i) (value j)) (value k)) (Nat.mul 2 (value m)))

lemma test_ok {l u g n i j k m : ℕ} (h : test l u g n i j k m = true) :
    Fits l u g n := by
  simp only [test,Bool.and_eq_true,Nat.ble_eq,Nat.beq_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hm,hl⟩,hu⟩,hi⟩,hmk⟩,hkj⟩,hji⟩,he⟩ := h
  change m+g ≤ k at hmk
  change k+g ≤ j at hkj
  change j+g ≤ i at hji
  refine ⟨i,j,k,m,⟨hm,by omega,by omega,by omega,?_⟩,hl,hu,hmk,hkj,hji⟩
  rw [ranked (i:=i) (by omega) hi,ranked (i:=j) (by omega) (by omega),
    ranked (i:=k) (by omega) (by omega),ranked hm (by omega)]
  exact he

def gapAt (g n : Nat) := if n = 7700739 ∨ n = 7700898 then g else g+1

/- Each witness consists of four ten-bit fields, with m first
from the low end. No assumption about the encoding is needed. -/
def validate (l u g n data : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    validate l u g n data k &&
    (let v := Nat.shiftRight data (Nat.mul 40 k)
     test l u (gapAt g (Nat.add n k)) (Nat.add n k) (Nat.mod (Nat.shiftRight v 30) 1024)
        (Nat.mod (Nat.shiftRight v 20) 1024) (Nat.mod (Nat.shiftRight v 10) 1024)
        (Nat.mod v 1024))

def Through (l u g b : ℕ) : Prop :=
  ∀ n, 7700000 < n → n < b → Fits l u (gapAt g n) n

lemma start (l u g : ℕ) : Through l u g 7700001 := by
  intro n hn hn'
  omega

lemma more {l u g b : ℕ} (h : Through l u g b) (data cnt : ℕ)
    (hc : validate l u g b data cnt = true) : Through l u g (b+cnt) := by
  induction cnt with
  | zero => exact h
  | succ cnt ih =>
    rw [validate,Bool.and_eq_true] at hc
    intro n hl hu
    rcases Nat.lt_or_eq_of_le (show n ≤ b+cnt by omega) with hn|rfl
    · exact ih hc.1 n hl hn
    · exact test_ok hc.2
end Optimum

namespace Optimum

set_option maxRecDepth 3000 in
lemma spacing50 : Through 1 867 241 7700051 :=
  more (start 1 867 241)
    0xcda2245c10caa2a4b417cbe2848417cd62a42403cca264700fcfa1844407cba2a48406cd2234700acca2b4440fcca2c43c09cce224801ccb62d47804cc22a4680fce61b47007d320342c0dce6204440ecbe2c4640fcd62147407d061443c02cd62a42402cda2444c07cb62a48822ca62a4b827d061443c01cd62a42401d120f43c02cbe3243003d220a42c09cbe264980acd2214800ecbe2749006cfa1744c0bd161141c04cb62949811caa2a4a430c9e2d4ac35cbe2748820d3e0240802cc22d44c14cd2284440bc962c4d42dcba2948c0bd3e0240801cd6264480acfa164540dcc62b45015cf21846005cbe2e45406cde2b3fc02cc22c45417
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing100 : Through 1 867 241 7700101 :=
  more spacing50
    0xcca2846003d021345014cce2546c0ccca2447c1dcce244740fcfa1744819cae2f4800fcfe1046c28cda2842803cfe1445803cbe254a00ccca274680ccc62a45c03cde1f4680fca62c4b404ce21e46407cca2846002cb62d47805d42023f802cd22446803d2a0842008cca2846001d061443c04cd6254500fcda2842802cfe1445802cc22648816cae2b4a014cc62a45c02cda2842801cbe2748c18c9e304a027cb6244b02fcc62a45c01cba3144416cd22446802ce21f45816cae2b49c1ed161141c05c922e4d822cde2145809ca62b4ac2ccf21846006cfe1146c1bcaa2c4a416d260c40c05cfa1545c0ed46023e802cda1f47415cca2a44c12
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing150 : Through 1 867 241 7700151 :=
  more spacing100
    0xd0e1342801cc63141c0cca62a4c408cba284940ecaa2c4a01fcc62846c11cda234540ecc6294640dd02174300ad021544010cf2174680cce22940009cea1947016cc62d4400fcc6224a005d06134440dcc2264841fcf21e42c03c9e2b4d404cb62a4900fcca2846004cfa1844408cb62e4681fcd6264480bcde1c48013cb2274b01ecf61845012cea1a46815cda2842804cd62a42405cbe2947c16cea1e4480bcc62a45c04cf21e42c02cca2448013d120f43c05cda2444c08cc22b4600bcf21e42c01cd22446804ce61f44c10cc23043407cca2746419cee2042809cda2643812cce2a4400acb6284a012cee194640fd0a0f45809cb22e47c0b
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing200 : Through 1 867 241 7700201 :=
  more spacing150
    0xd021444812cf61b4380acfe1345c19c9e2c4c028d3a0142003d320541c07cda1e4781fcc23043408cea1c45811cea1f44002cfa164540ecb62c47c19d2a0842009cce2646402cea1f44001cfa1744c0cca62c4b406d220b42402cce2646401cbe2649021cca2547812d260a41c11d220b42401cd2284440cd061443c06cba2948c0ccca2846005c9e2e4bc0ccce2148c13d0e1342803d02164380dce21e46408cd22346c19cb62b4880dcda2842805cfe1445805cb62c47821cc62647c14cc62a45c05ce61d45c14d0a1144804cf21746419cee1a45c0dcb62b4841acb62c4800acd22446805cde204600dd220f40001cbe3243006cc22548826
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing250 : Through 1 867 241 7700251 :=
  more spacing200
    0xcba264a411d0a1641c03d22094340ecc23341802cc22449819ce22443002cbe2d45819cb2294a414cc23341801cb62d47418ce22443001d2e0443405cca2647010cea1f44004cda2d3f805cc22c45801cd62246c03cce2646404cc62e4380bce21e46018cc22a46810d220b42404cca2846006cc22947013cbe2c46410cce2a4400bcd22545c15d1e0e41809cda2444c09d061145412cda2842806cba2848c22cd62246c02cea1b45c1dcc62a45c06cce244701bd1e123f401cd62246c01cbe3441c0dcd62047c0acce214881dcd22446806c922e4e00ccea1f44003cae2d49012cbe2a4701ecba2a48408cce2646403c9e2d4c40bd0e1342804
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing300 : Through 1 867 241 7700301 :=
  more spacing250
    0xcaa2b4ac17cbe2848801cce2d4240dcb62d47808cd62346015cb62849824cce234781ccd6264480ccc62a45c07ce22443004cc2284741ed0e1541410cce2447410cde2245003cc22c45804cd22446807cd22147c1bcca2c43c0bcce2e41c01cea1f44005cce2546c0dcc22b4600ccfa1246c24cce2646405cb62c4800bcd22048810cf21945803d220b42405cd22c42002cde2245002d45fe40c04cd62545010ca62b4b421cd22c42001cde2245001ce21c4740fcd62246c04cc23341803d02174300bce22443003ca62c4b407ca6284b839cf21945802cf2164700dcc22c45803cd2214800fcb22a49c13cf21945801d061443c07cd62a42407
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing350 : Through 1 867 241 7700351 :=
  more spacing300
    0xcbe2848804cee204280bcd22943c03cd6214740aca62e4a405cf61a4400fcda2444c0acb23046c01cee1a45c0eca22d4a431cb63443812cb62e47001cde204600ecf21e42c07cd62744003cea1f44006cb22c48c10cce2e41c04cd22943c02cce2646406cc22c45805cd2234700ccf21646c1acd22943c01cba2e46012cda204681ecaa2a4b020cb62a49010cf2174680dcf61f41402cd62744002cf61b4380bcd22c42004cde2245004cf61f41401cd62744001cba2b47c02cb2274ac25cba2a48409cea1b46014cda2245c11cba2b47c01cd62246c05caa294b02ccda1c49001d0e1740401cca2846007cce2e41c03cde214580bcc23043409
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing400 : Through 1 867 241 7700401 :=
  more spacing350
    0xcae284b026ce21e4640acc62e4380ccda214601dca62d4ac03cfa1943c02cbe2848805cba294881acfe1545002cce2a4400ccfa1943c01ce22443006cca2846008cee1c44c03caa294b427d021b40c0bcc22c45806cc62b45016cf6223f802cba284940fcda2842808cfe1445808cd22943c04cce2e41c05cc62a45c08cde2642c03c9e2d4b42dca62b4bc0acbe2e45018cee1c44c02ce61f44c11cd22446808d45fe40c06cfa1744c0dcd62744004d1e0944403cb23046c03cba3243c14cd62246c06cde2245005cba2b47c04cde2642c02d160f42c10cba2948c0dcaa2c49c26c9e2e4bc0dcde2642c01cb2284a425cb62749c2acb62b4880e
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing450 : Through 1 867 241 7700451 :=
  more spacing400
    0xcb63244c0ccde2642c05cbe2848806cd22148010cb22a49424ca2304a008d061443c09cd62a42409cb62c4800ccfa1943c04c862f4ec2ecd61f4840ccd62246c07d120f43c09ce61c4601fc9e2e4ac2dcba2a4840ad2a0941801cb22b49412cce2e41c06cda1f47416cba284842dcc62548416ce22244012ca62d4ac04cb6314501bcfa164540fcc2304340acd22943c05cf21e42c08cca2448014cae314700ccce2944811cee1c44c04cc22648817cde2245006ce61e45414cbe2848020caa2d4981fcfa1943c03cd62744005cc62846c12cfe1545003cce2646407ce21f45817cde2642c04cba2b47c05d220b42407cf21945806d021544011
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing500 : Through 1 867 241 7700501 :=
  more spacing450
    0xce2234380ece61c46802cca2647011ce21f45c02cca2846009cea1f44008ce61c46801d0e1143811ce21f45c01cce2646408cc22a46811cba304500ccba274981cce62541801cbe2c46411cfa1943c05cc62a45c09cc62249821cfe1545005d1a0a44811cde2941001cfa184440bcf21945807cd22446809cd22943c06d021842802cca2547813cd21f48823ce22741403cd22645414d021842801cca2348815cde214580ccea1e4480dcba2f45810ce22443007cce2546c0ecce2248413cbe2947c17cee1c44c05cc22c45807d0e1342808cba2b47c06cae2a4a41fcbe2848418cca274680ecc22748016d0a1641c07ce22045016ce22741401
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing550 : Through 1 867 241 7700551 :=
  more spacing500
    0xc9e2d4c40dce22443008cce2447411cc6254801fce22741405ce61c46804cc22c45808ce21f45c04cc62449004cba2948c0ecd62744007cfa1943c06ce62541804cba2a48019cfe1545006cb22949c25cba2b47c07d2e0542c01cd62d40801cc22947014cbe274900bcd62545011d2a0941805cb62d4780ad0a1144809ce21d4681acbe2848807cca2248c1fcd62246c08d021842804d021e3f004ce21e4640bcc62249427cca2845820cfe1b41c01cee1c44c06cce224801dce21f45c03cc62449003cd2234700dd0a0f4580cd320541c0ace62541803cc62747414cda2b40c02cc62647c15ce61c46417cde2642c06ce22741404cda2b40c01
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing600 : Through 1 867 241 7700601 :=
  more spacing550
    0xcda2046c16cce2646409ce21b47c12cea1d45010cd6204781ad220b42409cb22c48c11cda2544402d3a0142009cee1c44c07cbe2748821d121043402cda2544401ce21f45c05cc62449005cb62b4880fd121043401ce62243402cd22346c1acaa294bc19cc62e4380dcee1b4540ece62243401cb62e46c18cee1a45c0fcde2245008cda2245c12cba2849410cde204600fcd62445814cda2345410cae2a4a816cf2184600bcfe1b41c04d061443c0ad021842805cb62e47007d1a1240401cf21945808cc6294640fca62e4a408d120f43c0acb22a49c14cc22f43c11cc62f43002cce2347c12cba2a4840bd06134440fcd22943c07cfa1744c0e
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing650 : Through 1 867 241 7700651 :=
  more spacing600
    0xcde214580dcca2a44c14cb6294941dd1a0e42801cc62f43005cc22b4600ecbe224a82ece61c46806cbe2a47416ce21f45c06cca3041802cda2544404cce2b43803ce61b4700ccd22943c08d121043404cc62448820cd6214740ccd22f40405cca2c43c0dcd62246c09ce62243404d2a0d3f401cde254340fcc22648c02cb62b4841bcd62744008cde1c47c1ecce2b43802cc22648c01cc62b45402d021842806cca284600acce2b43801cfa1645410cfa1943c07d1a1240404cca2447c1ecfe1545007cd62246818cda284280acda2544403cbe2848808cc62349809cc62a45c0ad121043403caa294b821cea1f44009cc62f43004cae314700d
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing700 : Through 1 867 241 7700701 :=
  more spacing650
    0xcc62f43006cfa1943c08cce2546c0fcee204280dcbe274900ccd2234700eca62c4b40bcf21a45003cb62849c1ec9a304b023cc62448c18cca274680fcfe1644417cbe2d45c0ed061443c0bce21e4640cce22045401cda2544405cce2944812cd62d40806d1e0f41003cee2142002cf21a44c17cf21a45002ce22741407cee1c44c08cee2142001ce62243405cf21a45001cba304500dcf21945809caa2d49c17cce2b43804cf61b4380dcc62b45404cfe1b41c06d1e0f41002cde2642c08cbe324300bcea1847026cc2244981acd6264480ed2a0941807ce22443009cca3041803cca2646c1ccbe2f44817cea1b46015cc22c45809cea1e4480e
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing750 : Through 1 867 241 7700751 :=
  more spacing700
    0xcfe1644801cc63141c0fcca204a401cea1947405cf22240802cbe2948003cd22943c09cd21d49824d1a0e42805cf22240801cfa1545c11cc63340811cca284600bcda2544406d51f94080cce22045404cf2184600cd061543401cd62744009cde1b48816cba2c47401cbe2948002cb62949024ce62243406cc62a45c0bcea1f4400acbe2948001cf21a45004cf61c43002cce264640acba2a4840ccd2244680bd41fd4240acf61c43001cbe2848809d51fa40003cfa1c4200ecc63440004cce2b43805cf6154641fcc22847816cc2304340ccaa2b4ac18cd22148011ca62d4a421ce22045403cb22b4901dcc62846c13cb6284a014cb62a48c1c
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing800 : Through 1 867 241 7700801 :=
  more spacing750
    0xcfa1d41802cd22048812d021444814cf61a44011cc22748017cfa1d41801d02174300ecd62545012cf2194580acde1b4841fcbe2b46c15cde2941008cf61944813cb22a4981ed0a1244002cfa1744c0fd061543404cee1c44c09cda1e47820cba2c47404d021643810ce22045405cca2547814cb62b48810cc62f43007cbe2948004cc22c4580ace61a4780ecd22147c1ccfe1644803cc62548417cee2142005cf61c43004cf21a45005cce2b43806ca62f49c09cde2046010cca2249017cca2647012d3e0340005ce22741408cb63045c14cbe2f44c02cce2a4400ece61e45415cfe1644802d061543403cc62946410cd62246c0acba2c47403
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing850 : Through 1 867 241 7700851 :=
  more spacing800
    0xd220c41c02cca2945803cba2b47c0acb62a49012cca2d43401cea1f4400bd0e174040acea1a46817cce2b43807cce264640bcc62b45407cc63241402cbe284880acda2146415caa2b4a427cb22d48410cde214580ece22045406d0a1244004ca22d4b022cda2345411cb2284a81fcca2945801cfa184440dcaa2c4a802cba2c47405cc22648818cee2142006cb22f4701acf21a45006cb6244ac34cbe2948005cce2148c15ca22e4a02dcfa1d41803cd6214740dce21f45818cda2544407cce2447412cda1e48001cae2f48012d121043407cb62c4800ecfa1943c09caa2c4a418cde224500acfe1545009ce62243407d0a1244003ce21f45c08
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing900 : Through 1 867 241 7700901 :=
  more spacing850
    0xcb22a49c15cfe1644806d0a0c46c1ccda2544408d220c41c04cba284901ccc22c4580bcd6264480fcc62a45c0ccc2304340dcce2546c10caa2a4b809cc62349021ce62243408cea2043802cd2244680ccd6214701acc62647c16cbe2848419cea2043801cca2845c19cca2945804cbe274900dcea1947407d0a1244005cd22b42811cea1a46c03cc22947015cd62246c0bcc22e44415cbe2947c18cae284b818cd22247811cca2d43403cf61c43006c8e2e4d833ca62e4a019cd62047c0ecda1e48004cba294881bcc62f43008cca2149818cb22c48c12cea1d45011ca63048826cc63241403cd6274400acea1a46c01d061443c0ccca2d43402
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing950 : Through 1 867 241 7700951 :=
  more spacing900
    0xd2e0542c09cbe2948007cda1f47803ca62b4b028c9a304b811cba2749c13cd22545c17d45ff40402cf61c43007cca2d43405cce2745c02cba254a02ad45ff40401cf21e42c0ccc6284681dcce2745c01d0a114480ccde1d4741ecea2043804d021245c02cc22648c08cd2234700fce61f44c13cda1f47801cce2b43808cde224500bcc62b45408cca2945805cfe1e40003cbe2d45c0fd260743809d51fa40007caa2f48c16caa2d49426cf2184600dd121242013ca62d4ac0acd62445815cf2194580bce61c46809cbe2748c1ace22045407cbe264980fcca234841fcda1e48005cee1c44c0acca284600cd260843003cea2043803cbe2549823
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma spacing1000 : Through 1 867 241 7701001 :=
  more spacing950
    0xcaa2d49820cee1d44402cd22546003c9e2d4bc23cda2444c0ecca2d43406cee1d44401ce22045408ce61a47022cce2a4400fcba2f45812cb62849825cc22748401d41fe41c06cce2745c04ce62044412cbe2a47417cee2142008cd22546002cf21a45008d1a1240409cc22449422cda1f47804cd22546001cea2043805cfe1644807cd6274400bcaa284bc28d2a094180acd22148012caa2c4a806cd22844410cba2b47c0bcba2948c10cba2c47018c9e2e4bc10d0e174040bcb2294a416cba274981dcea1947408cda1e48006d45ff40403cbe284880bcda1e47c18cce2745c03cba2c47407cee1846c14c9e2e4a832cb62f46417cba2a4801a
    50 (by decide +kernel)

end Optimum

namespace Optimum
/- A descending union of shifts, inspired by @grp06's positive
certificate in A389525Pilot (https://github.com/lefttosolve2/open-math-agents/pull/27364).
Here the needed implication goes in the other direction. We permit
four different cost functions, and the last stage records only
whether its target bit has been seen. -/
structure Stage where
  one : ℕ
  two : ℕ
  three : ℕ
  hit : Bool

def addIndex (x y z w t : Nat) (s : Stage) : Stage :=
  let r := Nat.lor s.one (Nat.shiftLeft 1 x)
  let p := Nat.lor s.two (Nat.shiftLeft r y)
  let q := Nat.lor s.three (Nat.shiftLeft p z)
  ⟨r,p,q,s.hit || (Nat.shiftLeft q w).testBit t⟩

def sweep (x y z w : Nat → Nat) (t a : Nat) : Nat → Stage
  | 0 => ⟨0,0,0,false⟩
  | k+1 => addIndex (x a) (y a) (z a) (w a) t (sweep x y z w t (a+1) k)

structure Includes (x y z w : ℕ → ℕ) (t a b : ℕ) (s : Stage) : Prop where
  one : ∀ i, a ≤ i → i < b → s.one.testBit (x i) = true
  two : ∀ i j, a ≤ j → j ≤ i → i < b → s.two.testBit (x i + y j) = true
  three : ∀ i j k, a ≤ k → k ≤ j → j ≤ i → i < b →
    s.three.testBit (x i + y j + z k) = true
  hit : ∀ i j k m, a ≤ m → m ≤ k → k ≤ j → j ≤ i → i < b →
    x i + y j + z k + w m = t → s.hit = true

lemma lifted {v u : ℕ} (h : v.testBit u = true) (d : ℕ) :
    (v <<< d).testBit (u+d) = true := by
  rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq,Nat.add_sub_cancel]
  exact ⟨by omega,h⟩

lemma include_step {x y z w : ℕ → ℕ} {t a b : ℕ} {s : Stage}
    (h : Includes x y z w t (a+1) b s) :
    Includes x y z w t a b (addIndex (x a) (y a) (z a) (w a) t s) := by
  let s' := addIndex (x a) (y a) (z a) (w a) t s
  have h1 : ∀ i, a ≤ i → i < b → s'.one.testBit (x i) = true := by
    intro i ha hb
    change (s.one ||| (1 <<< x a)).testBit (x i) = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le ha with rfl|hi
    · exact .inr (by simpa only [zero_add] using lifted (v := 1) (u := 0) (by decide) (x a))
    · exact .inl (h.one _ hi hb)
  have h2 : ∀ i j, a ≤ j → j ≤ i → i < b → s'.two.testBit (x i + y j) = true := by
    intro i j ha hj hb
    change (s.two ||| (s'.one <<< y a)).testBit (x i + y j) = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le ha with rfl|hj'
    · exact .inr (lifted (h1 i hj hb) _)
    · exact .inl (h.two _ _ hj' hj hb)
  have h3 : ∀ i j k, a ≤ k → k ≤ j → j ≤ i → i < b →
      s'.three.testBit (x i + y j + z k) = true := by
    intro i j k ha hk hj hb
    change (s.three ||| (s'.two <<< z a)).testBit (x i + y j + z k) = true
    rw [Nat.testBit_or,Bool.or_eq_true]
    rcases Nat.eq_or_lt_of_le ha with rfl|hk'
    · exact .inr (lifted (h2 i j hk hj hb) _)
    · exact .inl (h.three _ _ _ hk' hk hj hb)
  refine ⟨h1,h2,h3,?_⟩
  intro i j k m ha hm hk hj hb he
  change (s.hit || (s'.three <<< w a).testBit t) = true
  rw [Bool.or_eq_true]
  rcases Nat.eq_or_lt_of_le ha with rfl|hm'
  · right
    rw [← he]
    exact lifted (h3 i j k hm hk hj hb) _
  · exact .inl (h.hit _ _ _ _ hm' hm hk hj hb he)

theorem includes_sweep (x y z w : ℕ → ℕ) (t a cnt : ℕ) :
    Includes x y z w t a (a+cnt) (sweep x y z w t a cnt) := by
  induction cnt generalizing a with
  | zero => constructor <;> intros <;> omega
  | succ cnt ih =>
    rw [sweep,show a+cnt.succ = a+1+cnt by omega]
    exact include_step (ih (a+1))

lemma avoids {x y z w : ℕ → ℕ} {t a cnt : ℕ}
    (h : (sweep x y z w t a cnt).hit = false)
    {i j k m : ℕ} (hm : a ≤ m) (hk : m ≤ k) (hj : k ≤ j) (hi : j ≤ i) (hu : i < a+cnt) :
    x i + y j + z k + w m ≠ t := by
  intro e
  have he := (includes_sweep x y z w t a cnt).hit i j k m hm hk hj hi hu e
  rw [h] at he
  contradiction

end Optimum

namespace Optimum
open Rays

def Far (n g : ℕ) : Prop :=
  ∃ i j k m, SumAt n i j k m ∧ m+g ≤ k ∧ k+g ≤ j ∧ j+g ≤ i

/- Offset the stronger gap to leave a weakly decreasing chain,
then normalize each of the four costs at the least possible index. -/
def firstCost (i : Nat) := Nat.sub (value (Nat.add i 726)) 7821643
def secondCost (j : Nat) := Nat.sub (value (Nat.add j 484)) 3274753
def thirdCost (k : Nat) := Nat.sub (value (Nat.add k 242)) 733561
def lastCost (m : Nat) := Nat.mul 2 (Nat.sub (value m) 2)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma absent {n : ℕ} (h : n = 7700739 ∨ n = 7700898) :
    (sweep firstCost secondCost thirdCost lastCost
      (2*n+1-11829961) 1 140).hit = false := by
  rcases h with rfl|rfl <;> decide +kernel

theorem obstruction {n : ℕ} (h : n = 7700739 ∨ n = 7700898) : ¬Far n 242 := by
  rintro ⟨i,j,k,m,⟨hm,_,_,_,he⟩,hmk,hkj,hji⟩
  have h1 : q 1 = 2 := by rw [ranked (by decide) (by decide)];decide +kernel
  have h2 : q 243 = 733561 := by rw [ranked (by decide) (by decide)];decide +kernel
  have h3 : q 485 = 3274753 := by rw [ranked (by decide) (by decide)];decide +kernel
  have h4 : q 727 = 7821643 := by rw [ranked (by decide) (by decide)];decide +kernel
  have h5 : q 867 = 11409131 := by rw [ranked (by decide) (by decide)];decide +kernel
  have ha := mono hm
  have hb := mono (by omega : 243 ≤ k)
  have hc := mono (by omega : 485 ≤ j)
  have hd := mono (by omega : 727 ≤ i)
  have hi : i < 867 := by
    by_contra! hl
    have hx := mono hl
    omega
  have hu : i ≤ limit := by unfold limit;omega
  apply avoids (absent h) (i:=i-726) (j:=j-484) (k:=k-242) (m:=m)
    hm (by omega) (by omega) (by omega) (by omega)
  change value (i-726+726) - 7821643 + (value (j-484+484) - 3274753) +
    (value (k-242+242) - 733561) + 2*(value m - 2) = _
  rw [Nat.sub_add_cancel (by omega : 726 ≤ i),Nat.sub_add_cancel (by omega : 484 ≤ j),
      Nat.sub_add_cancel (by omega : 242 ≤ k),
      ← ranked (i:=i) (by omega) hu,← ranked (i:=j) (by omega) (by omega),
      ← ranked (i:=k) (by omega) (by omega),← ranked hm (by omega)]
  omega

lemma down {n g d : ℕ} (h : Far n g) (hd : d ≤ g) : Far n d := by
  obtain ⟨i,j,k,m,hw,h₁,h₂,h₃⟩ := h
  exact ⟨i,j,k,m,hw,by omega,by omega,by omega⟩

lemma available {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 7701000) :
    Far n (gapAt 241 n) := by
  obtain ⟨i,j,k,m,hw,_,_,hg⟩ := spacing1000 n hl (by omega)
  exact ⟨i,j,k,m,hw,hg⟩

theorem best : IsGreatest {g : ℕ | ∀ n, 7700000 < n → n ≤ 7701000 → Far n g} 241 := by
  constructor
  · intro n hl hu
    apply down (available hl hu)
    unfold gapAt
    split <;> omega
  · intro g hg
    by_contra! h
    exact obstruction (.inl rfl) (down (hg 7700739 (by decide) (by decide)) h)

theorem only {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 7701000) :
    (¬Far n 242) ↔ n = 7700739 ∨ n = 7700898 := by
  constructor
  · intro hn
    by_contra e
    have ha := available hl hu
    rw [gapAt,if_neg e] at ha
    exact hn ha
  · exact obstruction

end Optimum

theorem OMA.solution : OMA.R_oeis_a389525_R1_H2_R1_H4_R1.H1 := by
  intro n hl hu _
  obtain ⟨i,j,k,m,h,_⟩ := Optimum.best.1 n hl hu
  exact ⟨i,j,k,m,h⟩
