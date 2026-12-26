import OMAReductions.R_oeis_a389525_R1_H2_R1_H1_R1

-- Step oeis-a389525.R1.H2.R1.H1.R1.H1: hypothesis H1 of reduction oeis-a389525.R1.H2.R1.H1.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 7700000 < n → n ≤ 7701000 → n % 4 = 0 →     ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧       2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

-- Source: Zhi-Wei Sun, https://oeis.org/A389525
-- Source: https://lefttosolve.com/r/145900
-- The prime rank sieve adapts my proof for A257856, which builds on
-- https://lefttosolve.com/r/145033, https://lefttosolve.com/r/144448,
-- https://lefttosolve.com/r/144073 and https://lefttosolve.com/r/144253.
-- The initial interval uses @grp06's earlier proof, credited below.

/-!
# Ordered prime sums at square indices

We prove the original assertion for 3200 < n ≤ 135000000
(Spectrum.through135Million). In the new interval 7700000 < n ≤ 135000000
we certify four tuples with different doubled indices (Spectrum.four).
This is finite evidence for the stronger question of Chai Wah Wu on
multiplicity. The OEIS entry reports Wu's computation to 7700000.
See also @AlAntonov's numerical work to 50000000 in the problem notes.

* Establish the first 4096 primes and sieve 512 blocks of 262144 odd
  numbers by primes through 16411. For a prime above 16411, count
  survivors up to it, subtract 1 for the unit and restore the sieving
  primes. Each cumulative count is checked at the block or quarter-block
  boundary. For i = 2,...,3825 this verifies q(i) = 2w(i)+1,
  where q(i) is the prime of one-based rank i².
* For 3200 < n ≤ 1016421 use a descending pass over the first 400
  square ranks. Adding an index to the pass allows it to be the
  smallest index of a single, pair, triple, or final tuple.
* With all indices at least two the equation becomes
  n = 2 + w(i) + w(j) + w(k) + 2w(m).
  Given a ≤ m ≤ b ≤ k ≤ j ≤ c ≤ i, first take the union of shifts
  by 2w(m). Shift twice by weights with indices between b and c.
  The two middle indices may be sorted because both have coefficient 1.
* In each window we give a short interval of choices of i. Shift the
  triple support to the window coordinates and check every bit. Each
  choice of (a,b,c) gives a separate proof, with disjoint m ranges
  [2,90], [91,175], [176,260], [261,340]. The first begins at
  n = 1016422, and the others at n = 7700001.

All prime tables and window checks reduce in the Lean kernel.
Neither the numerical search nor an external prime count is assumed.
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

lemma midway_ok {s : ℕ → Slab} {o : ℕ → ℕ} (h : ValidShelf s o 2048)
    {n : ℕ} (hl : 16411 ≤ n) (hu : n < 268435455) : midway s o n = tally n := by
  let x := (n+1)/2
  have ht : x/piece < 2048 := by unfold piece x;omega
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
end Rays

namespace Rays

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
set_option maxRecDepth 8000 in
def m22 : Slab := by
  refine ⟨22,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m23 : Slab := by
  refine ⟨23,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m24 : Slab := by
  refine ⟨24,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m25 : Slab := by
  refine ⟨25,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m26 : Slab := by
  refine ⟨26,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m27 : Slab := by
  refine ⟨27,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m28 : Slab := by
  refine ⟨28,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m29 : Slab := by
  refine ⟨29,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m30 : Slab := by
  refine ⟨30,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m31 : Slab := by
  refine ⟨31,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m32 : Slab := by
  refine ⟨32,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m33 : Slab := by
  refine ⟨33,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m34 : Slab := by
  refine ⟨34,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m35 : Slab := by
  refine ⟨35,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m36 : Slab := by
  refine ⟨36,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m37 : Slab := by
  refine ⟨37,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m38 : Slab := by
  refine ⟨38,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m39 : Slab := by
  refine ⟨39,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m40 : Slab := by
  refine ⟨40,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m41 : Slab := by
  refine ⟨41,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m42 : Slab := by
  refine ⟨42,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m43 : Slab := by
  refine ⟨43,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m44 : Slab := by
  refine ⟨44,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m45 : Slab := by
  refine ⟨45,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m46 : Slab := by
  refine ⟨46,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m47 : Slab := by
  refine ⟨47,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m48 : Slab := by
  refine ⟨48,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m49 : Slab := by
  refine ⟨49,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m50 : Slab := by
  refine ⟨50,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m51 : Slab := by
  refine ⟨51,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m52 : Slab := by
  refine ⟨52,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m53 : Slab := by
  refine ⟨53,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m54 : Slab := by
  refine ⟨54,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m55 : Slab := by
  refine ⟨55,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m56 : Slab := by
  refine ⟨56,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m57 : Slab := by
  refine ⟨57,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m58 : Slab := by
  refine ⟨58,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m59 : Slab := by
  refine ⟨59,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m60 : Slab := by
  refine ⟨60,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m61 : Slab := by
  refine ⟨61,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m62 : Slab := by
  refine ⟨62,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m63 : Slab := by
  refine ⟨63,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m64 : Slab := by
  refine ⟨64,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m65 : Slab := by
  refine ⟨65,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m66 : Slab := by
  refine ⟨66,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m67 : Slab := by
  refine ⟨67,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m68 : Slab := by
  refine ⟨68,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m69 : Slab := by
  refine ⟨69,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m70 : Slab := by
  refine ⟨70,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m71 : Slab := by
  refine ⟨71,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m72 : Slab := by
  refine ⟨72,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m73 : Slab := by
  refine ⟨73,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m74 : Slab := by
  refine ⟨74,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m75 : Slab := by
  refine ⟨75,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m76 : Slab := by
  refine ⟨76,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m77 : Slab := by
  refine ⟨77,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m78 : Slab := by
  refine ⟨78,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m79 : Slab := by
  refine ⟨79,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m80 : Slab := by
  refine ⟨80,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m81 : Slab := by
  refine ⟨81,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m82 : Slab := by
  refine ⟨82,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m83 : Slab := by
  refine ⟨83,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m84 : Slab := by
  refine ⟨84,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m85 : Slab := by
  refine ⟨85,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m86 : Slab := by
  refine ⟨86,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m87 : Slab := by
  refine ⟨87,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m88 : Slab := by
  refine ⟨88,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m89 : Slab := by
  refine ⟨89,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m90 : Slab := by
  refine ⟨90,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m91 : Slab := by
  refine ⟨91,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m92 : Slab := by
  refine ⟨92,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m93 : Slab := by
  refine ⟨93,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m94 : Slab := by
  refine ⟨94,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m95 : Slab := by
  refine ⟨95,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m96 : Slab := by
  refine ⟨96,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m97 : Slab := by
  refine ⟨97,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m98 : Slab := by
  refine ⟨98,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m99 : Slab := by
  refine ⟨99,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m100 : Slab := by
  refine ⟨100,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m101 : Slab := by
  refine ⟨101,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m102 : Slab := by
  refine ⟨102,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m103 : Slab := by
  refine ⟨103,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m104 : Slab := by
  refine ⟨104,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m105 : Slab := by
  refine ⟨105,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m106 : Slab := by
  refine ⟨106,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m107 : Slab := by
  refine ⟨107,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m108 : Slab := by
  refine ⟨108,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m109 : Slab := by
  refine ⟨109,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m110 : Slab := by
  refine ⟨110,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m111 : Slab := by
  refine ⟨111,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m112 : Slab := by
  refine ⟨112,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m113 : Slab := by
  refine ⟨113,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m114 : Slab := by
  refine ⟨114,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m115 : Slab := by
  refine ⟨115,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m116 : Slab := by
  refine ⟨116,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m117 : Slab := by
  refine ⟨117,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m118 : Slab := by
  refine ⟨118,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m119 : Slab := by
  refine ⟨119,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m120 : Slab := by
  refine ⟨120,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m121 : Slab := by
  refine ⟨121,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m122 : Slab := by
  refine ⟨122,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m123 : Slab := by
  refine ⟨123,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m124 : Slab := by
  refine ⟨124,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m125 : Slab := by
  refine ⟨125,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m126 : Slab := by
  refine ⟨126,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m127 : Slab := by
  refine ⟨127,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m128 : Slab := by
  refine ⟨128,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m129 : Slab := by
  refine ⟨129,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m130 : Slab := by
  refine ⟨130,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m131 : Slab := by
  refine ⟨131,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m132 : Slab := by
  refine ⟨132,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m133 : Slab := by
  refine ⟨133,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m134 : Slab := by
  refine ⟨134,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m135 : Slab := by
  refine ⟨135,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m136 : Slab := by
  refine ⟨136,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m137 : Slab := by
  refine ⟨137,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m138 : Slab := by
  refine ⟨138,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m139 : Slab := by
  refine ⟨139,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m140 : Slab := by
  refine ⟨140,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m141 : Slab := by
  refine ⟨141,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m142 : Slab := by
  refine ⟨142,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m143 : Slab := by
  refine ⟨143,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m144 : Slab := by
  refine ⟨144,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m145 : Slab := by
  refine ⟨145,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m146 : Slab := by
  refine ⟨146,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m147 : Slab := by
  refine ⟨147,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m148 : Slab := by
  refine ⟨148,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m149 : Slab := by
  refine ⟨149,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m150 : Slab := by
  refine ⟨150,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m151 : Slab := by
  refine ⟨151,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m152 : Slab := by
  refine ⟨152,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m153 : Slab := by
  refine ⟨153,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m154 : Slab := by
  refine ⟨154,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m155 : Slab := by
  refine ⟨155,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m156 : Slab := by
  refine ⟨156,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m157 : Slab := by
  refine ⟨157,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m158 : Slab := by
  refine ⟨158,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m159 : Slab := by
  refine ⟨159,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m160 : Slab := by
  refine ⟨160,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m161 : Slab := by
  refine ⟨161,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m162 : Slab := by
  refine ⟨162,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m163 : Slab := by
  refine ⟨163,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m164 : Slab := by
  refine ⟨164,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m165 : Slab := by
  refine ⟨165,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m166 : Slab := by
  refine ⟨166,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m167 : Slab := by
  refine ⟨167,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m168 : Slab := by
  refine ⟨168,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m169 : Slab := by
  refine ⟨169,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m170 : Slab := by
  refine ⟨170,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m171 : Slab := by
  refine ⟨171,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m172 : Slab := by
  refine ⟨172,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m173 : Slab := by
  refine ⟨173,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m174 : Slab := by
  refine ⟨174,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m175 : Slab := by
  refine ⟨175,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m176 : Slab := by
  refine ⟨176,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m177 : Slab := by
  refine ⟨177,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m178 : Slab := by
  refine ⟨178,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m179 : Slab := by
  refine ⟨179,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m180 : Slab := by
  refine ⟨180,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m181 : Slab := by
  refine ⟨181,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m182 : Slab := by
  refine ⟨182,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m183 : Slab := by
  refine ⟨183,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m184 : Slab := by
  refine ⟨184,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m185 : Slab := by
  refine ⟨185,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m186 : Slab := by
  refine ⟨186,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m187 : Slab := by
  refine ⟨187,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m188 : Slab := by
  refine ⟨188,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m189 : Slab := by
  refine ⟨189,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m190 : Slab := by
  refine ⟨190,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m191 : Slab := by
  refine ⟨191,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m192 : Slab := by
  refine ⟨192,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m193 : Slab := by
  refine ⟨193,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m194 : Slab := by
  refine ⟨194,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m195 : Slab := by
  refine ⟨195,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m196 : Slab := by
  refine ⟨196,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m197 : Slab := by
  refine ⟨197,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m198 : Slab := by
  refine ⟨198,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m199 : Slab := by
  refine ⟨199,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m200 : Slab := by
  refine ⟨200,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m201 : Slab := by
  refine ⟨201,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m202 : Slab := by
  refine ⟨202,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m203 : Slab := by
  refine ⟨203,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m204 : Slab := by
  refine ⟨204,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m205 : Slab := by
  refine ⟨205,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m206 : Slab := by
  refine ⟨206,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m207 : Slab := by
  refine ⟨207,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m208 : Slab := by
  refine ⟨208,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m209 : Slab := by
  refine ⟨209,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m210 : Slab := by
  refine ⟨210,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m211 : Slab := by
  refine ⟨211,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m212 : Slab := by
  refine ⟨212,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m213 : Slab := by
  refine ⟨213,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m214 : Slab := by
  refine ⟨214,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m215 : Slab := by
  refine ⟨215,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m216 : Slab := by
  refine ⟨216,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m217 : Slab := by
  refine ⟨217,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m218 : Slab := by
  refine ⟨218,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m219 : Slab := by
  refine ⟨219,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m220 : Slab := by
  refine ⟨220,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m221 : Slab := by
  refine ⟨221,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m222 : Slab := by
  refine ⟨222,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m223 : Slab := by
  refine ⟨223,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m224 : Slab := by
  refine ⟨224,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m225 : Slab := by
  refine ⟨225,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m226 : Slab := by
  refine ⟨226,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m227 : Slab := by
  refine ⟨227,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m228 : Slab := by
  refine ⟨228,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m229 : Slab := by
  refine ⟨229,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m230 : Slab := by
  refine ⟨230,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m231 : Slab := by
  refine ⟨231,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m232 : Slab := by
  refine ⟨232,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m233 : Slab := by
  refine ⟨233,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m234 : Slab := by
  refine ⟨234,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m235 : Slab := by
  refine ⟨235,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m236 : Slab := by
  refine ⟨236,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m237 : Slab := by
  refine ⟨237,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m238 : Slab := by
  refine ⟨238,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m239 : Slab := by
  refine ⟨239,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m240 : Slab := by
  refine ⟨240,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m241 : Slab := by
  refine ⟨241,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m242 : Slab := by
  refine ⟨242,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m243 : Slab := by
  refine ⟨243,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m244 : Slab := by
  refine ⟨244,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m245 : Slab := by
  refine ⟨245,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m246 : Slab := by
  refine ⟨246,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m247 : Slab := by
  refine ⟨247,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m248 : Slab := by
  refine ⟨248,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m249 : Slab := by
  refine ⟨249,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m250 : Slab := by
  refine ⟨250,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m251 : Slab := by
  refine ⟨251,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m252 : Slab := by
  refine ⟨252,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m253 : Slab := by
  refine ⟨253,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m254 : Slab := by
  refine ⟨254,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m255 : Slab := by
  refine ⟨255,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m256 : Slab := by
  refine ⟨256,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m257 : Slab := by
  refine ⟨257,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m258 : Slab := by
  refine ⟨258,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m259 : Slab := by
  refine ⟨259,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m260 : Slab := by
  refine ⟨260,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m261 : Slab := by
  refine ⟨261,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m262 : Slab := by
  refine ⟨262,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m263 : Slab := by
  refine ⟨263,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m264 : Slab := by
  refine ⟨264,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m265 : Slab := by
  refine ⟨265,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m266 : Slab := by
  refine ⟨266,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m267 : Slab := by
  refine ⟨267,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m268 : Slab := by
  refine ⟨268,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m269 : Slab := by
  refine ⟨269,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m270 : Slab := by
  refine ⟨270,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m271 : Slab := by
  refine ⟨271,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m272 : Slab := by
  refine ⟨272,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m273 : Slab := by
  refine ⟨273,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m274 : Slab := by
  refine ⟨274,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m275 : Slab := by
  refine ⟨275,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m276 : Slab := by
  refine ⟨276,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m277 : Slab := by
  refine ⟨277,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m278 : Slab := by
  refine ⟨278,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m279 : Slab := by
  refine ⟨279,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m280 : Slab := by
  refine ⟨280,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m281 : Slab := by
  refine ⟨281,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m282 : Slab := by
  refine ⟨282,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m283 : Slab := by
  refine ⟨283,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m284 : Slab := by
  refine ⟨284,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m285 : Slab := by
  refine ⟨285,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m286 : Slab := by
  refine ⟨286,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m287 : Slab := by
  refine ⟨287,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m288 : Slab := by
  refine ⟨288,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m289 : Slab := by
  refine ⟨289,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m290 : Slab := by
  refine ⟨290,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m291 : Slab := by
  refine ⟨291,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m292 : Slab := by
  refine ⟨292,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m293 : Slab := by
  refine ⟨293,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m294 : Slab := by
  refine ⟨294,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m295 : Slab := by
  refine ⟨295,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m296 : Slab := by
  refine ⟨296,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m297 : Slab := by
  refine ⟨297,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m298 : Slab := by
  refine ⟨298,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m299 : Slab := by
  refine ⟨299,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m300 : Slab := by
  refine ⟨300,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m301 : Slab := by
  refine ⟨301,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m302 : Slab := by
  refine ⟨302,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m303 : Slab := by
  refine ⟨303,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m304 : Slab := by
  refine ⟨304,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m305 : Slab := by
  refine ⟨305,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m306 : Slab := by
  refine ⟨306,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m307 : Slab := by
  refine ⟨307,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m308 : Slab := by
  refine ⟨308,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m309 : Slab := by
  refine ⟨309,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m310 : Slab := by
  refine ⟨310,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m311 : Slab := by
  refine ⟨311,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m312 : Slab := by
  refine ⟨312,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m313 : Slab := by
  refine ⟨313,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m314 : Slab := by
  refine ⟨314,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m315 : Slab := by
  refine ⟨315,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m316 : Slab := by
  refine ⟨316,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m317 : Slab := by
  refine ⟨317,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m318 : Slab := by
  refine ⟨318,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m319 : Slab := by
  refine ⟨319,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m320 : Slab := by
  refine ⟨320,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m321 : Slab := by
  refine ⟨321,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m322 : Slab := by
  refine ⟨322,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m323 : Slab := by
  refine ⟨323,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m324 : Slab := by
  refine ⟨324,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m325 : Slab := by
  refine ⟨325,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m326 : Slab := by
  refine ⟨326,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m327 : Slab := by
  refine ⟨327,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m328 : Slab := by
  refine ⟨328,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m329 : Slab := by
  refine ⟨329,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m330 : Slab := by
  refine ⟨330,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m331 : Slab := by
  refine ⟨331,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m332 : Slab := by
  refine ⟨332,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m333 : Slab := by
  refine ⟨333,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m334 : Slab := by
  refine ⟨334,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m335 : Slab := by
  refine ⟨335,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m336 : Slab := by
  refine ⟨336,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m337 : Slab := by
  refine ⟨337,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m338 : Slab := by
  refine ⟨338,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m339 : Slab := by
  refine ⟨339,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m340 : Slab := by
  refine ⟨340,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m341 : Slab := by
  refine ⟨341,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m342 : Slab := by
  refine ⟨342,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m343 : Slab := by
  refine ⟨343,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m344 : Slab := by
  refine ⟨344,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m345 : Slab := by
  refine ⟨345,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m346 : Slab := by
  refine ⟨346,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m347 : Slab := by
  refine ⟨347,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m348 : Slab := by
  refine ⟨348,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m349 : Slab := by
  refine ⟨349,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m350 : Slab := by
  refine ⟨350,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m351 : Slab := by
  refine ⟨351,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m352 : Slab := by
  refine ⟨352,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m353 : Slab := by
  refine ⟨353,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m354 : Slab := by
  refine ⟨354,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m355 : Slab := by
  refine ⟨355,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m356 : Slab := by
  refine ⟨356,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m357 : Slab := by
  refine ⟨357,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m358 : Slab := by
  refine ⟨358,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m359 : Slab := by
  refine ⟨359,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m360 : Slab := by
  refine ⟨360,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m361 : Slab := by
  refine ⟨361,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m362 : Slab := by
  refine ⟨362,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m363 : Slab := by
  refine ⟨363,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m364 : Slab := by
  refine ⟨364,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m365 : Slab := by
  refine ⟨365,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m366 : Slab := by
  refine ⟨366,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m367 : Slab := by
  refine ⟨367,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m368 : Slab := by
  refine ⟨368,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m369 : Slab := by
  refine ⟨369,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m370 : Slab := by
  refine ⟨370,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m371 : Slab := by
  refine ⟨371,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m372 : Slab := by
  refine ⟨372,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m373 : Slab := by
  refine ⟨373,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m374 : Slab := by
  refine ⟨374,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m375 : Slab := by
  refine ⟨375,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m376 : Slab := by
  refine ⟨376,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m377 : Slab := by
  refine ⟨377,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m378 : Slab := by
  refine ⟨378,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m379 : Slab := by
  refine ⟨379,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m380 : Slab := by
  refine ⟨380,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m381 : Slab := by
  refine ⟨381,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m382 : Slab := by
  refine ⟨382,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m383 : Slab := by
  refine ⟨383,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m384 : Slab := by
  refine ⟨384,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m385 : Slab := by
  refine ⟨385,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m386 : Slab := by
  refine ⟨386,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m387 : Slab := by
  refine ⟨387,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m388 : Slab := by
  refine ⟨388,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m389 : Slab := by
  refine ⟨389,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m390 : Slab := by
  refine ⟨390,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m391 : Slab := by
  refine ⟨391,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m392 : Slab := by
  refine ⟨392,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m393 : Slab := by
  refine ⟨393,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m394 : Slab := by
  refine ⟨394,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m395 : Slab := by
  refine ⟨395,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m396 : Slab := by
  refine ⟨396,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m397 : Slab := by
  refine ⟨397,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m398 : Slab := by
  refine ⟨398,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m399 : Slab := by
  refine ⟨399,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m400 : Slab := by
  refine ⟨400,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m401 : Slab := by
  refine ⟨401,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m402 : Slab := by
  refine ⟨402,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m403 : Slab := by
  refine ⟨403,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m404 : Slab := by
  refine ⟨404,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m405 : Slab := by
  refine ⟨405,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m406 : Slab := by
  refine ⟨406,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m407 : Slab := by
  refine ⟨407,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m408 : Slab := by
  refine ⟨408,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m409 : Slab := by
  refine ⟨409,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m410 : Slab := by
  refine ⟨410,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m411 : Slab := by
  refine ⟨411,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m412 : Slab := by
  refine ⟨412,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m413 : Slab := by
  refine ⟨413,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m414 : Slab := by
  refine ⟨414,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m415 : Slab := by
  refine ⟨415,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m416 : Slab := by
  refine ⟨416,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m417 : Slab := by
  refine ⟨417,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m418 : Slab := by
  refine ⟨418,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m419 : Slab := by
  refine ⟨419,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m420 : Slab := by
  refine ⟨420,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m421 : Slab := by
  refine ⟨421,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m422 : Slab := by
  refine ⟨422,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m423 : Slab := by
  refine ⟨423,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m424 : Slab := by
  refine ⟨424,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m425 : Slab := by
  refine ⟨425,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m426 : Slab := by
  refine ⟨426,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m427 : Slab := by
  refine ⟨427,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m428 : Slab := by
  refine ⟨428,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m429 : Slab := by
  refine ⟨429,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m430 : Slab := by
  refine ⟨430,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m431 : Slab := by
  refine ⟨431,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m432 : Slab := by
  refine ⟨432,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m433 : Slab := by
  refine ⟨433,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m434 : Slab := by
  refine ⟨434,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m435 : Slab := by
  refine ⟨435,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m436 : Slab := by
  refine ⟨436,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m437 : Slab := by
  refine ⟨437,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m438 : Slab := by
  refine ⟨438,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m439 : Slab := by
  refine ⟨439,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m440 : Slab := by
  refine ⟨440,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m441 : Slab := by
  refine ⟨441,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m442 : Slab := by
  refine ⟨442,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m443 : Slab := by
  refine ⟨443,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m444 : Slab := by
  refine ⟨444,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m445 : Slab := by
  refine ⟨445,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m446 : Slab := by
  refine ⟨446,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m447 : Slab := by
  refine ⟨447,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m448 : Slab := by
  refine ⟨448,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m449 : Slab := by
  refine ⟨449,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m450 : Slab := by
  refine ⟨450,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m451 : Slab := by
  refine ⟨451,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m452 : Slab := by
  refine ⟨452,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m453 : Slab := by
  refine ⟨453,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m454 : Slab := by
  refine ⟨454,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m455 : Slab := by
  refine ⟨455,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m456 : Slab := by
  refine ⟨456,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m457 : Slab := by
  refine ⟨457,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m458 : Slab := by
  refine ⟨458,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m459 : Slab := by
  refine ⟨459,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m460 : Slab := by
  refine ⟨460,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m461 : Slab := by
  refine ⟨461,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m462 : Slab := by
  refine ⟨462,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m463 : Slab := by
  refine ⟨463,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m464 : Slab := by
  refine ⟨464,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m465 : Slab := by
  refine ⟨465,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m466 : Slab := by
  refine ⟨466,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m467 : Slab := by
  refine ⟨467,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m468 : Slab := by
  refine ⟨468,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m469 : Slab := by
  refine ⟨469,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m470 : Slab := by
  refine ⟨470,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m471 : Slab := by
  refine ⟨471,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m472 : Slab := by
  refine ⟨472,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m473 : Slab := by
  refine ⟨473,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m474 : Slab := by
  refine ⟨474,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m475 : Slab := by
  refine ⟨475,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m476 : Slab := by
  refine ⟨476,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m477 : Slab := by
  refine ⟨477,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m478 : Slab := by
  refine ⟨478,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m479 : Slab := by
  refine ⟨479,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m480 : Slab := by
  refine ⟨480,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m481 : Slab := by
  refine ⟨481,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m482 : Slab := by
  refine ⟨482,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m483 : Slab := by
  refine ⟨483,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m484 : Slab := by
  refine ⟨484,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m485 : Slab := by
  refine ⟨485,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m486 : Slab := by
  refine ⟨486,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m487 : Slab := by
  refine ⟨487,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m488 : Slab := by
  refine ⟨488,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m489 : Slab := by
  refine ⟨489,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m490 : Slab := by
  refine ⟨490,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m491 : Slab := by
  refine ⟨491,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m492 : Slab := by
  refine ⟨492,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m493 : Slab := by
  refine ⟨493,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m494 : Slab := by
  refine ⟨494,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m495 : Slab := by
  refine ⟨495,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m496 : Slab := by
  refine ⟨496,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m497 : Slab := by
  refine ⟨497,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m498 : Slab := by
  refine ⟨498,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m499 : Slab := by
  refine ⟨499,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m500 : Slab := by
  refine ⟨500,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m501 : Slab := by
  refine ⟨501,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m502 : Slab := by
  refine ⟨502,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m503 : Slab := by
  refine ⟨503,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m504 : Slab := by
  refine ⟨504,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m505 : Slab := by
  refine ⟨505,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m506 : Slab := by
  refine ⟨506,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m507 : Slab := by
  refine ⟨507,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m508 : Slab := by
  refine ⟨508,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m509 : Slab := by
  refine ⟨509,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m510 : Slab := by
  refine ⟨510,?_,?_⟩
  case refine_2 => conv_rhs => whnf
set_option maxRecDepth 8000 in
def m511 : Slab := by
  refine ⟨511,?_,?_⟩
  case refine_2 => conv_rhs => whnf

def shelf (j : Nat) : Slab := (cond (Nat.ble j 255) (cond (Nat.ble j 127) (cond (Nat.ble j 63) (cond (Nat.ble j 31) (cond (Nat.ble j 15) (cond (Nat.ble j 7) (cond (Nat.ble j 3) (cond (Nat.ble j 1) (cond (Nat.ble j 0) m0 m1) (cond (Nat.ble j 2) m2 m3)) (cond (Nat.ble j 5) (cond (Nat.ble j 4) m4 m5) (cond (Nat.ble j 6) m6 m7))) (cond (Nat.ble j 11) (cond (Nat.ble j 9) (cond (Nat.ble j 8) m8 m9) (cond (Nat.ble j 10) m10 m11)) (cond (Nat.ble j 13) (cond (Nat.ble j 12) m12 m13) (cond (Nat.ble j 14) m14 m15)))) (cond (Nat.ble j 23) (cond (Nat.ble j 19) (cond (Nat.ble j 17) (cond (Nat.ble j 16) m16 m17) (cond (Nat.ble j 18) m18 m19)) (cond (Nat.ble j 21) (cond (Nat.ble j 20) m20 m21) (cond (Nat.ble j 22) m22 m23))) (cond (Nat.ble j 27) (cond (Nat.ble j 25) (cond (Nat.ble j 24) m24 m25) (cond (Nat.ble j 26) m26 m27)) (cond (Nat.ble j 29) (cond (Nat.ble j 28) m28 m29) (cond (Nat.ble j 30) m30 m31))))) (cond (Nat.ble j 47) (cond (Nat.ble j 39) (cond (Nat.ble j 35) (cond (Nat.ble j 33) (cond (Nat.ble j 32) m32 m33) (cond (Nat.ble j 34) m34 m35)) (cond (Nat.ble j 37) (cond (Nat.ble j 36) m36 m37) (cond (Nat.ble j 38) m38 m39))) (cond (Nat.ble j 43) (cond (Nat.ble j 41) (cond (Nat.ble j 40) m40 m41) (cond (Nat.ble j 42) m42 m43)) (cond (Nat.ble j 45) (cond (Nat.ble j 44) m44 m45) (cond (Nat.ble j 46) m46 m47)))) (cond (Nat.ble j 55) (cond (Nat.ble j 51) (cond (Nat.ble j 49) (cond (Nat.ble j 48) m48 m49) (cond (Nat.ble j 50) m50 m51)) (cond (Nat.ble j 53) (cond (Nat.ble j 52) m52 m53) (cond (Nat.ble j 54) m54 m55))) (cond (Nat.ble j 59) (cond (Nat.ble j 57) (cond (Nat.ble j 56) m56 m57) (cond (Nat.ble j 58) m58 m59)) (cond (Nat.ble j 61) (cond (Nat.ble j 60) m60 m61) (cond (Nat.ble j 62) m62 m63)))))) (cond (Nat.ble j 95) (cond (Nat.ble j 79) (cond (Nat.ble j 71) (cond (Nat.ble j 67) (cond (Nat.ble j 65) (cond (Nat.ble j 64) m64 m65) (cond (Nat.ble j 66) m66 m67)) (cond (Nat.ble j 69) (cond (Nat.ble j 68) m68 m69) (cond (Nat.ble j 70) m70 m71))) (cond (Nat.ble j 75) (cond (Nat.ble j 73) (cond (Nat.ble j 72) m72 m73) (cond (Nat.ble j 74) m74 m75)) (cond (Nat.ble j 77) (cond (Nat.ble j 76) m76 m77) (cond (Nat.ble j 78) m78 m79)))) (cond (Nat.ble j 87) (cond (Nat.ble j 83) (cond (Nat.ble j 81) (cond (Nat.ble j 80) m80 m81) (cond (Nat.ble j 82) m82 m83)) (cond (Nat.ble j 85) (cond (Nat.ble j 84) m84 m85) (cond (Nat.ble j 86) m86 m87))) (cond (Nat.ble j 91) (cond (Nat.ble j 89) (cond (Nat.ble j 88) m88 m89) (cond (Nat.ble j 90) m90 m91)) (cond (Nat.ble j 93) (cond (Nat.ble j 92) m92 m93) (cond (Nat.ble j 94) m94 m95))))) (cond (Nat.ble j 111) (cond (Nat.ble j 103) (cond (Nat.ble j 99) (cond (Nat.ble j 97) (cond (Nat.ble j 96) m96 m97) (cond (Nat.ble j 98) m98 m99)) (cond (Nat.ble j 101) (cond (Nat.ble j 100) m100 m101) (cond (Nat.ble j 102) m102 m103))) (cond (Nat.ble j 107) (cond (Nat.ble j 105) (cond (Nat.ble j 104) m104 m105) (cond (Nat.ble j 106) m106 m107)) (cond (Nat.ble j 109) (cond (Nat.ble j 108) m108 m109) (cond (Nat.ble j 110) m110 m111)))) (cond (Nat.ble j 119) (cond (Nat.ble j 115) (cond (Nat.ble j 113) (cond (Nat.ble j 112) m112 m113) (cond (Nat.ble j 114) m114 m115)) (cond (Nat.ble j 117) (cond (Nat.ble j 116) m116 m117) (cond (Nat.ble j 118) m118 m119))) (cond (Nat.ble j 123) (cond (Nat.ble j 121) (cond (Nat.ble j 120) m120 m121) (cond (Nat.ble j 122) m122 m123)) (cond (Nat.ble j 125) (cond (Nat.ble j 124) m124 m125) (cond (Nat.ble j 126) m126 m127))))))) (cond (Nat.ble j 191) (cond (Nat.ble j 159) (cond (Nat.ble j 143) (cond (Nat.ble j 135) (cond (Nat.ble j 131) (cond (Nat.ble j 129) (cond (Nat.ble j 128) m128 m129) (cond (Nat.ble j 130) m130 m131)) (cond (Nat.ble j 133) (cond (Nat.ble j 132) m132 m133) (cond (Nat.ble j 134) m134 m135))) (cond (Nat.ble j 139) (cond (Nat.ble j 137) (cond (Nat.ble j 136) m136 m137) (cond (Nat.ble j 138) m138 m139)) (cond (Nat.ble j 141) (cond (Nat.ble j 140) m140 m141) (cond (Nat.ble j 142) m142 m143)))) (cond (Nat.ble j 151) (cond (Nat.ble j 147) (cond (Nat.ble j 145) (cond (Nat.ble j 144) m144 m145) (cond (Nat.ble j 146) m146 m147)) (cond (Nat.ble j 149) (cond (Nat.ble j 148) m148 m149) (cond (Nat.ble j 150) m150 m151))) (cond (Nat.ble j 155) (cond (Nat.ble j 153) (cond (Nat.ble j 152) m152 m153) (cond (Nat.ble j 154) m154 m155)) (cond (Nat.ble j 157) (cond (Nat.ble j 156) m156 m157) (cond (Nat.ble j 158) m158 m159))))) (cond (Nat.ble j 175) (cond (Nat.ble j 167) (cond (Nat.ble j 163) (cond (Nat.ble j 161) (cond (Nat.ble j 160) m160 m161) (cond (Nat.ble j 162) m162 m163)) (cond (Nat.ble j 165) (cond (Nat.ble j 164) m164 m165) (cond (Nat.ble j 166) m166 m167))) (cond (Nat.ble j 171) (cond (Nat.ble j 169) (cond (Nat.ble j 168) m168 m169) (cond (Nat.ble j 170) m170 m171)) (cond (Nat.ble j 173) (cond (Nat.ble j 172) m172 m173) (cond (Nat.ble j 174) m174 m175)))) (cond (Nat.ble j 183) (cond (Nat.ble j 179) (cond (Nat.ble j 177) (cond (Nat.ble j 176) m176 m177) (cond (Nat.ble j 178) m178 m179)) (cond (Nat.ble j 181) (cond (Nat.ble j 180) m180 m181) (cond (Nat.ble j 182) m182 m183))) (cond (Nat.ble j 187) (cond (Nat.ble j 185) (cond (Nat.ble j 184) m184 m185) (cond (Nat.ble j 186) m186 m187)) (cond (Nat.ble j 189) (cond (Nat.ble j 188) m188 m189) (cond (Nat.ble j 190) m190 m191)))))) (cond (Nat.ble j 223) (cond (Nat.ble j 207) (cond (Nat.ble j 199) (cond (Nat.ble j 195) (cond (Nat.ble j 193) (cond (Nat.ble j 192) m192 m193) (cond (Nat.ble j 194) m194 m195)) (cond (Nat.ble j 197) (cond (Nat.ble j 196) m196 m197) (cond (Nat.ble j 198) m198 m199))) (cond (Nat.ble j 203) (cond (Nat.ble j 201) (cond (Nat.ble j 200) m200 m201) (cond (Nat.ble j 202) m202 m203)) (cond (Nat.ble j 205) (cond (Nat.ble j 204) m204 m205) (cond (Nat.ble j 206) m206 m207)))) (cond (Nat.ble j 215) (cond (Nat.ble j 211) (cond (Nat.ble j 209) (cond (Nat.ble j 208) m208 m209) (cond (Nat.ble j 210) m210 m211)) (cond (Nat.ble j 213) (cond (Nat.ble j 212) m212 m213) (cond (Nat.ble j 214) m214 m215))) (cond (Nat.ble j 219) (cond (Nat.ble j 217) (cond (Nat.ble j 216) m216 m217) (cond (Nat.ble j 218) m218 m219)) (cond (Nat.ble j 221) (cond (Nat.ble j 220) m220 m221) (cond (Nat.ble j 222) m222 m223))))) (cond (Nat.ble j 239) (cond (Nat.ble j 231) (cond (Nat.ble j 227) (cond (Nat.ble j 225) (cond (Nat.ble j 224) m224 m225) (cond (Nat.ble j 226) m226 m227)) (cond (Nat.ble j 229) (cond (Nat.ble j 228) m228 m229) (cond (Nat.ble j 230) m230 m231))) (cond (Nat.ble j 235) (cond (Nat.ble j 233) (cond (Nat.ble j 232) m232 m233) (cond (Nat.ble j 234) m234 m235)) (cond (Nat.ble j 237) (cond (Nat.ble j 236) m236 m237) (cond (Nat.ble j 238) m238 m239)))) (cond (Nat.ble j 247) (cond (Nat.ble j 243) (cond (Nat.ble j 241) (cond (Nat.ble j 240) m240 m241) (cond (Nat.ble j 242) m242 m243)) (cond (Nat.ble j 245) (cond (Nat.ble j 244) m244 m245) (cond (Nat.ble j 246) m246 m247))) (cond (Nat.ble j 251) (cond (Nat.ble j 249) (cond (Nat.ble j 248) m248 m249) (cond (Nat.ble j 250) m250 m251)) (cond (Nat.ble j 253) (cond (Nat.ble j 252) m252 m253) (cond (Nat.ble j 254) m254 m255)))))))) (cond (Nat.ble j 383) (cond (Nat.ble j 319) (cond (Nat.ble j 287) (cond (Nat.ble j 271) (cond (Nat.ble j 263) (cond (Nat.ble j 259) (cond (Nat.ble j 257) (cond (Nat.ble j 256) m256 m257) (cond (Nat.ble j 258) m258 m259)) (cond (Nat.ble j 261) (cond (Nat.ble j 260) m260 m261) (cond (Nat.ble j 262) m262 m263))) (cond (Nat.ble j 267) (cond (Nat.ble j 265) (cond (Nat.ble j 264) m264 m265) (cond (Nat.ble j 266) m266 m267)) (cond (Nat.ble j 269) (cond (Nat.ble j 268) m268 m269) (cond (Nat.ble j 270) m270 m271)))) (cond (Nat.ble j 279) (cond (Nat.ble j 275) (cond (Nat.ble j 273) (cond (Nat.ble j 272) m272 m273) (cond (Nat.ble j 274) m274 m275)) (cond (Nat.ble j 277) (cond (Nat.ble j 276) m276 m277) (cond (Nat.ble j 278) m278 m279))) (cond (Nat.ble j 283) (cond (Nat.ble j 281) (cond (Nat.ble j 280) m280 m281) (cond (Nat.ble j 282) m282 m283)) (cond (Nat.ble j 285) (cond (Nat.ble j 284) m284 m285) (cond (Nat.ble j 286) m286 m287))))) (cond (Nat.ble j 303) (cond (Nat.ble j 295) (cond (Nat.ble j 291) (cond (Nat.ble j 289) (cond (Nat.ble j 288) m288 m289) (cond (Nat.ble j 290) m290 m291)) (cond (Nat.ble j 293) (cond (Nat.ble j 292) m292 m293) (cond (Nat.ble j 294) m294 m295))) (cond (Nat.ble j 299) (cond (Nat.ble j 297) (cond (Nat.ble j 296) m296 m297) (cond (Nat.ble j 298) m298 m299)) (cond (Nat.ble j 301) (cond (Nat.ble j 300) m300 m301) (cond (Nat.ble j 302) m302 m303)))) (cond (Nat.ble j 311) (cond (Nat.ble j 307) (cond (Nat.ble j 305) (cond (Nat.ble j 304) m304 m305) (cond (Nat.ble j 306) m306 m307)) (cond (Nat.ble j 309) (cond (Nat.ble j 308) m308 m309) (cond (Nat.ble j 310) m310 m311))) (cond (Nat.ble j 315) (cond (Nat.ble j 313) (cond (Nat.ble j 312) m312 m313) (cond (Nat.ble j 314) m314 m315)) (cond (Nat.ble j 317) (cond (Nat.ble j 316) m316 m317) (cond (Nat.ble j 318) m318 m319)))))) (cond (Nat.ble j 351) (cond (Nat.ble j 335) (cond (Nat.ble j 327) (cond (Nat.ble j 323) (cond (Nat.ble j 321) (cond (Nat.ble j 320) m320 m321) (cond (Nat.ble j 322) m322 m323)) (cond (Nat.ble j 325) (cond (Nat.ble j 324) m324 m325) (cond (Nat.ble j 326) m326 m327))) (cond (Nat.ble j 331) (cond (Nat.ble j 329) (cond (Nat.ble j 328) m328 m329) (cond (Nat.ble j 330) m330 m331)) (cond (Nat.ble j 333) (cond (Nat.ble j 332) m332 m333) (cond (Nat.ble j 334) m334 m335)))) (cond (Nat.ble j 343) (cond (Nat.ble j 339) (cond (Nat.ble j 337) (cond (Nat.ble j 336) m336 m337) (cond (Nat.ble j 338) m338 m339)) (cond (Nat.ble j 341) (cond (Nat.ble j 340) m340 m341) (cond (Nat.ble j 342) m342 m343))) (cond (Nat.ble j 347) (cond (Nat.ble j 345) (cond (Nat.ble j 344) m344 m345) (cond (Nat.ble j 346) m346 m347)) (cond (Nat.ble j 349) (cond (Nat.ble j 348) m348 m349) (cond (Nat.ble j 350) m350 m351))))) (cond (Nat.ble j 367) (cond (Nat.ble j 359) (cond (Nat.ble j 355) (cond (Nat.ble j 353) (cond (Nat.ble j 352) m352 m353) (cond (Nat.ble j 354) m354 m355)) (cond (Nat.ble j 357) (cond (Nat.ble j 356) m356 m357) (cond (Nat.ble j 358) m358 m359))) (cond (Nat.ble j 363) (cond (Nat.ble j 361) (cond (Nat.ble j 360) m360 m361) (cond (Nat.ble j 362) m362 m363)) (cond (Nat.ble j 365) (cond (Nat.ble j 364) m364 m365) (cond (Nat.ble j 366) m366 m367)))) (cond (Nat.ble j 375) (cond (Nat.ble j 371) (cond (Nat.ble j 369) (cond (Nat.ble j 368) m368 m369) (cond (Nat.ble j 370) m370 m371)) (cond (Nat.ble j 373) (cond (Nat.ble j 372) m372 m373) (cond (Nat.ble j 374) m374 m375))) (cond (Nat.ble j 379) (cond (Nat.ble j 377) (cond (Nat.ble j 376) m376 m377) (cond (Nat.ble j 378) m378 m379)) (cond (Nat.ble j 381) (cond (Nat.ble j 380) m380 m381) (cond (Nat.ble j 382) m382 m383))))))) (cond (Nat.ble j 447) (cond (Nat.ble j 415) (cond (Nat.ble j 399) (cond (Nat.ble j 391) (cond (Nat.ble j 387) (cond (Nat.ble j 385) (cond (Nat.ble j 384) m384 m385) (cond (Nat.ble j 386) m386 m387)) (cond (Nat.ble j 389) (cond (Nat.ble j 388) m388 m389) (cond (Nat.ble j 390) m390 m391))) (cond (Nat.ble j 395) (cond (Nat.ble j 393) (cond (Nat.ble j 392) m392 m393) (cond (Nat.ble j 394) m394 m395)) (cond (Nat.ble j 397) (cond (Nat.ble j 396) m396 m397) (cond (Nat.ble j 398) m398 m399)))) (cond (Nat.ble j 407) (cond (Nat.ble j 403) (cond (Nat.ble j 401) (cond (Nat.ble j 400) m400 m401) (cond (Nat.ble j 402) m402 m403)) (cond (Nat.ble j 405) (cond (Nat.ble j 404) m404 m405) (cond (Nat.ble j 406) m406 m407))) (cond (Nat.ble j 411) (cond (Nat.ble j 409) (cond (Nat.ble j 408) m408 m409) (cond (Nat.ble j 410) m410 m411)) (cond (Nat.ble j 413) (cond (Nat.ble j 412) m412 m413) (cond (Nat.ble j 414) m414 m415))))) (cond (Nat.ble j 431) (cond (Nat.ble j 423) (cond (Nat.ble j 419) (cond (Nat.ble j 417) (cond (Nat.ble j 416) m416 m417) (cond (Nat.ble j 418) m418 m419)) (cond (Nat.ble j 421) (cond (Nat.ble j 420) m420 m421) (cond (Nat.ble j 422) m422 m423))) (cond (Nat.ble j 427) (cond (Nat.ble j 425) (cond (Nat.ble j 424) m424 m425) (cond (Nat.ble j 426) m426 m427)) (cond (Nat.ble j 429) (cond (Nat.ble j 428) m428 m429) (cond (Nat.ble j 430) m430 m431)))) (cond (Nat.ble j 439) (cond (Nat.ble j 435) (cond (Nat.ble j 433) (cond (Nat.ble j 432) m432 m433) (cond (Nat.ble j 434) m434 m435)) (cond (Nat.ble j 437) (cond (Nat.ble j 436) m436 m437) (cond (Nat.ble j 438) m438 m439))) (cond (Nat.ble j 443) (cond (Nat.ble j 441) (cond (Nat.ble j 440) m440 m441) (cond (Nat.ble j 442) m442 m443)) (cond (Nat.ble j 445) (cond (Nat.ble j 444) m444 m445) (cond (Nat.ble j 446) m446 m447)))))) (cond (Nat.ble j 479) (cond (Nat.ble j 463) (cond (Nat.ble j 455) (cond (Nat.ble j 451) (cond (Nat.ble j 449) (cond (Nat.ble j 448) m448 m449) (cond (Nat.ble j 450) m450 m451)) (cond (Nat.ble j 453) (cond (Nat.ble j 452) m452 m453) (cond (Nat.ble j 454) m454 m455))) (cond (Nat.ble j 459) (cond (Nat.ble j 457) (cond (Nat.ble j 456) m456 m457) (cond (Nat.ble j 458) m458 m459)) (cond (Nat.ble j 461) (cond (Nat.ble j 460) m460 m461) (cond (Nat.ble j 462) m462 m463)))) (cond (Nat.ble j 471) (cond (Nat.ble j 467) (cond (Nat.ble j 465) (cond (Nat.ble j 464) m464 m465) (cond (Nat.ble j 466) m466 m467)) (cond (Nat.ble j 469) (cond (Nat.ble j 468) m468 m469) (cond (Nat.ble j 470) m470 m471))) (cond (Nat.ble j 475) (cond (Nat.ble j 473) (cond (Nat.ble j 472) m472 m473) (cond (Nat.ble j 474) m474 m475)) (cond (Nat.ble j 477) (cond (Nat.ble j 476) m476 m477) (cond (Nat.ble j 478) m478 m479))))) (cond (Nat.ble j 495) (cond (Nat.ble j 487) (cond (Nat.ble j 483) (cond (Nat.ble j 481) (cond (Nat.ble j 480) m480 m481) (cond (Nat.ble j 482) m482 m483)) (cond (Nat.ble j 485) (cond (Nat.ble j 484) m484 m485) (cond (Nat.ble j 486) m486 m487))) (cond (Nat.ble j 491) (cond (Nat.ble j 489) (cond (Nat.ble j 488) m488 m489) (cond (Nat.ble j 490) m490 m491)) (cond (Nat.ble j 493) (cond (Nat.ble j 492) m492 m493) (cond (Nat.ble j 494) m494 m495)))) (cond (Nat.ble j 503) (cond (Nat.ble j 499) (cond (Nat.ble j 497) (cond (Nat.ble j 496) m496 m497) (cond (Nat.ble j 498) m498 m499)) (cond (Nat.ble j 501) (cond (Nat.ble j 500) m500 m501) (cond (Nat.ble j 502) m502 m503))) (cond (Nat.ble j 507) (cond (Nat.ble j 505) (cond (Nat.ble j 504) m504 m505) (cond (Nat.ble j 506) m506 m507)) (cond (Nat.ble j 509) (cond (Nat.ble j 508) m508 m509) (cond (Nat.ble j 510) m510 m511)))))))))

end Rays

namespace Rays

def lineTotals (j : Nat) : Nat := (cond (Nat.ble j 7) (cond (Nat.ble j 3) (cond (Nat.ble j 1) (cond (Nat.ble j 0)
  0x104c22102d69100e700fefc80fd0fa0fb23b0f93590f74610f558c0f364c0f179c0ef8890ed9ad0ebad20e9bf90e7ccb0e5dcd0e3eec0e1f9c0e00940de1680dc2740da32a0d83ee0d64c20d45cb0d268b0d07480ce84b0cc9390ca9be0c8a590c6b380c4bce0c2c3e0c0cf80bed960bce110baeae0b8efd0b6f790b500b0b30770b10ec0af14f0ad1d40ab1fe0a92500a72670a52ae0a33240a136609f3ee09d40909b41009944a09748b09546a0934860914ac08f4d708d49f08b4610894570874390854140833f90813c807f38007d32507b2db0792950772330751e307313307108506efd906cf4a06aeb3068e22066d63064cc7062bbf060ae605ea1d05c94d05a84b05873705661c05450f05238905025504e0f604bf91049ded047c9f045b0604396504177b03f59603d3a303b1f9038ffe036d89034b6303290a03067b02e3e002c128029e5e027b8a02586f0235410211c801ee3101ca7801a67c018246015ddd0138fd0113f700ee7600c88000a212007acb00526c00286f000000
  0x1f58731f3ac41f1d011eff8b1ee1e41ec4661ea6d81e89271e6b7a1e4dc61e304d1e12991df4e41dd73b1db9a01d9c041d7e701d60b81d43461d25ee1d08171cea901ccc831caf0c1c910d1c73601c556e1c375c1c19941bfbc81bddf41bc0791ba26b1b84bc1b66f11b49301b2b891b0dc51aefe31ad2371ab4281a96811a78771a5aa41a3cbd1a1eb91a00c819e30419c54319a73f198925196b54194d68192f5a19112f18f35218d55918b76d189966187b3a185d42183f1f18212018038117e57b17c78417a99c178b42176d45174f2d1730eb1712ba16f48c16d64b16b860169a39167c1f165e10163fb51621ad16036815e50515c6b815a878158a45156c23154e25152ffb1511a714f32d14d4ce14b6aa1498191479a0145b7d143cfa141eb614007e13e1e913c36613a53b1387071368811349ef132b5d130cbb12ee7712d00212b1601292f91274781256051237711218c011fa2411dbbf11bccf119e48117fe311612311428d1123ed11050c10e61410c76910a8dd1089d0106b03) (cond (Nat.ble j 2)
  0x2defc42dd2e12db6422d992f2d7c4f2d5f462d42372d252e2d08202ceb4a2cce7a2cb1572c94c02c77c82c5ade2c3dcf2c211b2c046e2be7652bca6e2badba2b90ab2b73e82b56e32b39e52b1cff2afff12ae2f12ac5dc2aa8cd2a8beb2a6ee92a52192a34fa2a17f829faf829dde329c0ac29a322298652296916294c17292ef62911a528f49e28d7ad28ba66289d7b28802428633c28464b282945280c0827eeea27d1bf27b4a92797e7277aae275d8f27406d2723602705fc26e8a326cba526ae9b269152267474265736263a28261d1225ffd225e2bb25c57525a7f1258b1a256dde25505525331b2515eb24f8df24dbbd24be3b24a0f124839e24660324489e242b88240e0923f06623d35323b5d9239892237b01235d8623403c2323232305b722e83a22cad922adab22901622727d225576223815221ab521fd6121e01221c26721a525218783216a53214cd3212f4b2111e420f47320d6d820b98b209bee207e8d2061582043bb20264f2009071febba1fce871fb10f1f93521f75dd
  0x3c40473c23d83c07b93beb0e3bceaf3bb2383b958a3b79093b5c613b3fb73b234d3b07323aea493ace063ab1ad3a953f3a78ae3a5c6c3a401c3a23e63a078639eb0639ce8239b2143995623978ac395c46393fb039234239068d38ea1638cdb638b126389462387837385bb8383f0d3822a83805f737e96937cce237b0493793f9377760375b0e373ed437222d37058336e8eb36cc1b36afb93692d83676513659d1363d5736209736041f35e75c35cacf35ae403591db3575593558e0353bf2351f5535029834e5f434c94b34acc434902234739b345723343a96341e0134010633e46433c7ac33aae2338e5433714f335490333839331ba532fea132e1b232c53432a863328b7b326ef93252393235893218bb31fbc231df5e31c2d431a5c631891c316c8531501531334531164930f9be30dce430c06130a3e53086d4306a22304d4730308e3013a72ff6e22fda0c2fbd312fa0862f83ce2f670a2f49ff2f2d3d2f10562ef38a2ed68b2eb9d42e9cf22e80652e633d2e46922e297c2e0cbb)) (cond (Nat.ble j 5) (cond (Nat.ble j 4)
  0x4a5dd04a41d84a25c74a09a249ed9a49d1cc49b5ef4999b6497d8449614a494541492901490d5448f13e48d4e748b8d0489cca4880bd48648a48489a482c73480fd947f3af47d74147bb27479f2b4782ea47667e474a7e472eaa47127546f65c46da2a46be3346a1c74685d946699d464d7d46316c46152545f8f945dd0545c10f45a4ef4588bb456c6745504e4534504517f944fbe044dfe044c38944a728448aee446edb4452f04436db441ab143feab43e29a43c62843a9ba438d6c43714e4354f94338ab431c3843001c42e3df42c77442ab35428f3c4272cc4256b2423aae421e9b42024841e5fe41c98b41ad6f4191224174ff4158cc413c564120104103bc40e78740cb6140aefa4092464075ef4059a1403da14021444004d13fe85b3fcc143fafae3f93553f77103f5adc3f3ebb3f22283f05d23ee96b3ecd093eb0fc3e94b63e78353e5bc53e3f0f3e22cf3e06923dea1d3dcdca3db1993d953e3d78fb3d5ca93d403f3d23f13d07723ceb2a3cce923cb2483c95af3c790f3c5cc5
  0x58530c583751581ba357ffd557e40357c7ff57ac3f57909a5774945758c4573cff57219157056356e9ed56ce7456b2bc5696a9567adb565ee15643485627aa560bad55efe055d3e555b7a4559bef55804f55647955489f552cd35510b554f4f054d90f54bd4654a16e5485b55469a6544dea54325554162f53fa4a53de5353c2ba53a698538a5e536e8253529c5336a7531aef52ff3c52e2f452c6f752ab01528f6452737b525778523bbf521fb852045451e84a51cc2d51b03e5194685178a0515cd75140db5124d351093d50ed2050d12f50b565509958507d3450618850456050295f500d934ff17a4fd5904fb9844f9d434f815a4f65544f49c84f2e0e4f12314ef6724eda454ebe654ea23b4e86234e6a0e4e4e7d4e329f4e165a4dfa6a4dde244dc2124da62e4d8a454d6e1b4d52874d36584d1a844cfe884ce2684cc6954caa574c8e324c72314c56714c3a504c1e4d4c021b4be63b4bca334badfc4b91dc4b75e04b59e74b3e284b220f4b06454aea014acdf94ab2264a96644a7a0a) (cond (Nat.ble j 6)
  0x66292c660d8365f20965d65d65bae8659f786583c8656855654ca065312465154964f96b64ddfb64c26d64a6b1648b3f646fd3645465643891641cf364019163e5c263caa663aef96393496377b1635c376340b363254b6309fa62ee6262d2cc62b728629b6a627fda62641a624868622ce762116561f60161d9de61be1e61a28c6186c8616b4d61500f61342b6118c960fd4860e18060c5f160aa2d608eb56072cf6057a0603c776020706004ae5fe8e75fcd5d5fb18a5f95c75f7a0f5f5e635f42b75f27325f0b875eefe55ed3ed5eb7f35e9c1b5e805e5e65085e49655e2d5e5e11d65df62f5dda435dbe405da28b5d86fe5d6b795d4fae5d33e45d18385cfc7e5ce0c15cc5555ca9825c8dd15c72375c56a85c3aee5c1f1a5c036f5be7c55bcbe85bb0615b94b65b78f75b5cff5b41475b25195b09715aeda15ad2185ab6645a9a7f5a7ed65a63185a47755a2bca5a100559f44259d87759bc4b59a07f5984b559689b594cf859316159158858f9b558ddd158c22258a623588a49586eb2
  0x73e2b373c73a73ac0f7390b5737575735a49733ea77323c673082c72ecd372d14d72b60c729aea727f5d726420724892722d7972121c71f70f71db3e71bff971a477718931716de17152237136a5711b3070ff9c70e48370c90870adb070926a70775a705c447040827025487009ab6fee3a6fd2946fb7686f9bf16f803d6f64ca6f49096f2db36f12856ef7146edb546ec0006ea46f6e89486e6db16e52786e37406e1b896e00116de4bb6dc9556dade66d92536d76f46d5b646d3fe26d245c6d08986ced356cd2076cb6726c9ad36c7f6e6c63fd6c489c6c2d106c11c06bf6396bdaaa6bbeed6ba39f6b87f86b6c7b6b50da6b358f6b19db6afe436ae2aa6ac76a6aabee6a902b6a74906a59526a3e166a22a46a074269eb9769d02d69b4a7699923697daa6962556946c7692adf690f3668f42868d8a268bd5868a1e5688686686b04684f356833656817f767fc8167e0f667c55667a9e9678ead67736267581d673c826720ff67052e66e9db66ce5e66b2df669754667b9b665ffe664473))) (cond (Nat.ble j 11) (cond (Nat.ble j 9) (cond (Nat.ble j 8)
  0x818599816a31814f4381340b8118f980fdef80e29280c78080ac328090fd8075d6805aaf803f8980245680094c7fee247fd2e87fb7be7f9c677f812c7f660c7f4af07f2faf7f144f7ef9367ede2b7ec29b7ea78e7e8c6d7e71367e55d37e3a907e1f227e03ea7de8cd7dcdb67db2567d970e7d7b837d607b7d45097d29c27d0ea57cf3367cd8597cbd2f7ca2067c870a7c6b8a7c50b27c352c7c19ca7bfe7e7be32d7bc8137bac997b916a7b75ff7b5a9b7b3f577b23ea7b08a17aed3a7ad1ed7ab6d67a9b4d7a800b7a649e7a49137a2da97a128779f72479dc0179c08379a51d798a00796ea67953e4793893791d5379023678e6e178cbbe78b07f7895107879ac785e40784301782782780c2977f10177d5ae77ba42779ee17783ac77686c774cc47731f37716b876fb8a76e05f76c57376a9ed768e437672d27657c1763c7076212f7605e775ea7b75ced475b331759834757cb475617c75462a752ae0750fdf74f48974d94c74be3174a291748714746b9f74502374350b74198f73fdf5
  0x8f13328ef8398edcf38ec20b8ea6e18e8baf8e70be8e55c58e3aba8e1f888e04698de9178dce1a8db30b8d98148d7cec8d62368d470b8d2c4b8d11508cf65b8cdb3f8cc0378ca55b8c8a0d8c6f0f8c54078c39128c1e638c02ec8be7e58bcccb8bb1918b96418b7ad68b5ff98b44fa8b29af8b0e9d8af3918ad8988abd628aa26a8a87428a6c5a8a513d8a36448a1b148a004a89e58289ca7b89af6489940b8978dd895d9289425d89275c890c6a88f13488d5f688ba96889f6988846488697c884e5a8833628817ff87fcc287e1a987c6c387abed8790ea8775b4875ae2873f9387247487093c86ee6a86d32186b815869cdb8681c78666c9864b9186304f86156385fa4585dee785c3e385a897858d6185724a8556ee853ba18520b985059c84ea5084cf3984b41b849926847dae84629d84474c842c4184114183f63283dae383bf9583a45a83892f836e1683530d8337af831cbb83015282e5cc82cab482afb28294a38279b3825e8d82435b82286d820d2d81f20a81d70c81bb8d81a075) (cond (Nat.ble j 10)
  0x9c8f9c9c74a19c59869c3eac9c23ad9c08f69beded9bd2c79bb7ae9b9cbb9b82129b671b9b4c4a9b31b89b16e29afbf29ae1529ac6539aab959a90bd9a75d39a5ac39a40049a253a9a0a5b99ef9399d48b99b9d8999edc99843299695b994ea19933c89918ec98fdbf98e31f98c7c098ac8c9891c698769c985bd19840bc9825ff980ac797efca97d4b997ba15979f8f97846997694e974e0b97331997184396fd1a96e23496c77196ac65969130967650965b0396403f96253e960a4595ef5195d47495b94e959e5f95837495688f954d7e95323495171c94fc2694e11094c62294ab7a94907c9475c0945aa3943fd99424b59409c593eeca93d3df93b8be939d719382a893678f934ca29331a49316c592fba992e09e92c58d92aab3928fb39274da925985923eab9223c59208c191ed9c91d25691b718919c2b91814a91665d914b7091306591154890fa0f90df3190c40e90a952908e149072b890579a903cac90219890066f8feb978fd0458fb55b8f9a5d8f7f478f64638f495f8f2e4c
  0xa9fa41a9df49a9c499a9a9d9a98f0aa97443a9595aa93f09a923efa908eea8edcca8d32ba8b8b9a89dd6a882eda867efa84d38a8327fa817f0a7fd37a7e251a7c74ea7ac69a79167a776dca75c37a7416fa726cfa70c48a6f1aea6d6d3a6bbfda6a16fa686a5a66bb5a650eba6361ca61b3aa600daa5e642a5cb3ca5b041a595a3a57ae8a56011a5455aa52aaba50ff6a4f4eea4d9b9a4bee7a4a43fa48952a46e6fa453b9a438c6a41de3a40316a3e7eda3ccc2a3b20da3977fa37ca7a361afa34707a32c0ca310dba2f630a2db23a2c003a2a565a28aaaa26ff6a25545a23a9ea21ff1a2053aa1ea69a1cf8da1b4f3a19a2ba17f45a1649ba149cfa12ee0a11421a0f8fea0de10a0c330a0a884a08dd3a072e2a05807a03ce3a021fda0071c9fec419fd1a89fb6c29f9c029f81389f66739f4b5d9f30669f15ce9efb2f9edfe89ec4d39ea9ed9e8f449e742f9e59759e3e679e236e9e08c39dedd39dd32d9db8039d9d1a9d825a9d678d9d4c849d31b39d166d9cfbec9ce0f09cc5c09caaaf)) (cond (Nat.ble j 13) (cond (Nat.ble j 12)
  0xb7561cb73b50b720f6b70661b6ec08b6d0fab6b64ab69b86b68127b66648b64bcab63151b616a2b5fc20b5e151b5c682b5abd0b59138b57696b55be7b54179b52693b50bd2b4f107b4d610b4bb42b4a040b48594b46b1db45073b4359fb41aecb40046b3e5dfb3cb78b3b0bcb395ffb37b65b360a6b34593b32b1eb31076b2f5b2b2db22b2c018b2a5d7b28af2b2707ab255e2b23b3ab22053b20575b1eaa1b1d002b1b550b19a93b18006b16533b14acdb13019b11570b0fad3b0e00cb0c55ab0aa1db08f61b07488b059cbb03efdb02489b009bdafef03afd420afb975af9f23af8466af69bbaf4f17af3463af198aaefec2aee3d3aec8eaaeae51ae93c2ae78f0ae5dd5ae4347ae288eae0dd3adf2e9add840adbd80ada2f5ad8817ad6d78ad52c4ad37e8ad1d18ad028cace7bdacccd6acb208ac9744ac7c5bac61bfac4728ac2c58ac1152abf67aabdbe0abc15baba64dab8b9aab709aab5611ab3affab207dab05ceaaeb35aad059aab596aa9affaa8004aa651aaa4a2daa2fc5aa14f0
  0xc4a428c48951c46ec4c4542dc439dcc41f2dc40481c3ea2fc3cfd7c3b563c39ab9c38041c365ffc34b6fc33135c31670c2fbbcc2e138c2c6bec2ac43c291cdc27743c25c8fc2422ac22778c20d09c1f253c1d797c1bcefc1a281c187e2c16d36c1523ac13785c11d18c10286c0e822c0cd0cc0b297c097bdc07d61c062b9c04858c02decc01351bff889bfde09bfc323bfa8a1bf8dfdbf7360bf586ebf3e19bf2399bf0919beeedcbed473beb9abbe9f30be8463be69e2be4f2fbe3478be19edbdff35bde4ccbdca04bdaf57bd94a9bd79d6bd5f67bd44e7bd2a65bd0fe6bcf584bcdaa1bcc00ebca5bebc8b27bc709abc55cabc3ad7bc2013bc05b6bbeb7ebbd0cfbbb606bb9b13bb8059bb657dbb4ab9bb3011bb15afbafacdbae002bac5a3baaad3ba9000ba7542ba5a9bba3ff7ba254cba0ae1b9f018b9d543b9ba8ab99fedb98575b96acbb95017b93571b91b1bb90064b8e5b0b8cb27b8b0b3b8960fb87b53b860f2b84623b82b5fb810c6b7f5f5b7db63b7c0cbb7a659b78bddb770e6) (cond (Nat.ble j 14)
  0xd1e816d1cdbfd1b2fed198a8d17e13d16364d148ecd12e97d113f2d0f991d0df2ad0c47fd0aa28d08fc4d07531d05ad9d04044d025dcd00b55cff0b3cfd618cfbbd7cfa173cf86d2cf6c49cf51c7cf36e2cf1c7ecf0202cee783cecd26ceb2c5ce980dce7dc9ce6356ce48e4ce2e57ce13facdf952cddeadcdc415cda9c9cd8f86cd753ccd5a93cd402fcd25eccd0b57ccf0bbccd605ccbbadcca10fcc8626cc6b34cc5088cc3612cc1b65cc00eccbe6cdcbcc25cbb1e5cb974ecb7cdecb6279cb47c1cb2d4acb12b2caf830caddc7cac384caa8f9ca8ec2ca744dca59bfca3f55ca24c0ca0a85c9efcbc9d586c9baf9c9a066c98612c96b66c950cac9367cc91b7bc900e4c8e623c8cb6ec8b105c8968fc87bfac8613dc846b8c82c45c811c7c7f782c7dd10c7c282c7a7d4c78d6fc772b6c7582dc73d86c722b7c7080bc6ed95c6d2aec6b83dc69dc0c682f1c66881c64dabc632f0c61881c5fdc6c5e37cc5c8f6c5ae31c59375c578ebc55ea4c54424c52992c50ec8c4f42dc4d97bc4bf03 (cond (Nat.ble j 15)
  0xdf1dcbdf038edee946deceeedeb456de99fade7f81de653ede4af1de30bdde162cddfbb9dde185ddc72dddacf5dd930add78c6dd5e48dd43ffdd2992dd0f11dcf4acdcda0bdcbf26dca49cdc8a2cdc6fc7dc553edc3afbdc20acdc0658dbebe0dbd146dbb722db9ce6db8283db683fdb4e17db33d4db19b4daff33dae4e3daca42dab019da958ada7b2fda60acda460fda2b40da10fad9f676d9dc2ad9c1ced9a6f0d98c90d9722dd957d6d93d57d922bbd9084dd8edb5d8d36bd8b915d89ec5d88426d869d5d84fb9d83575d81aded80058d7e5d7d7cb6cd7b131d796b8d77c34d76194d7475fd72cfbd7126fd6f80ad6dd9fd6c33fd6a8d8d68e28d673ead65943d63ed8d623fbd6097fd5ef2dd5d517d5bae5d5a0b7d58645d56be3d55167d536cfd51c45d501d3d4e715d4ccc8d4b26dd497fed47d78d4631dd4487fd42df6d4136ad3f8cbd3deaed3c3f7d3a96fd38f5ad374dbd35a56d33f94d32503d30ad0d2f06bd2d5ead2bbb9d2a106d28674d26c35d251abd236f8d21c9cd202c9
  0xdf384f)))))

def startAt (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight (lineTotals (Nat.div i 128)) (Nat.mul (Nat.mod i 128) 24)) 16777216

lemma startShelf : ValidShelf shelf startAt 0 := by
  exact ⟨base (by decide +kernel),fun j hj => (Nat.not_lt_zero j hj).elim⟩

set_option maxRecDepth 6000 in
lemma stop256 : ValidShelf shelf startAt 256 :=
  shelf_succ startShelf 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop512 : ValidShelf shelf startAt 512 :=
  shelf_succ stop256 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop768 : ValidShelf shelf startAt 768 :=
  shelf_succ stop512 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop1024 : ValidShelf shelf startAt 1024 :=
  shelf_succ stop768 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop1280 : ValidShelf shelf startAt 1280 :=
  shelf_succ stop1024 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop1536 : ValidShelf shelf startAt 1536 :=
  shelf_succ stop1280 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop1792 : ValidShelf shelf startAt 1792 :=
  shelf_succ stop1536 256 (by decide +kernel)

set_option maxRecDepth 6000 in
lemma stop2048 : ValidShelf shelf startAt 2048 :=
  shelf_succ stop1792 256 (by decide +kernel)

end Rays

namespace Rays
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

lemma prime_large {p : ℕ} (hl : 38873 ≤ p) (hu : p ≤ 268435454)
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
    Nat.ble 38873 p && Nat.ble p 268435454 && Nat.beq (Nat.gcd p primorialCache.val) 1 &&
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
    exact (midway_ok stop2048 (by omega) (Nat.lt_succ_of_le hu)).symm.trans hr

/- Weight i is half of the predecessor of the prime of rank i².
We store 64 proposed weights per row, with 27 bits per entry. -/
def weightRows (j : Nat) : Nat := (cond (Nat.ble j 29) (cond (Nat.ble j 14) (cond (Nat.ble j 6) (cond (Nat.ble j 2) (cond (Nat.ble j 0) 
  0x927c0011af000220800041a60007eac000f3ec001d57800383c0006c5a000cf980018df0002f930005b1e000ae440014e380027d40004c0e000903800113200020b50003e0400075f8000dfd8001a5d00031c60005e20000b0e00014c100026ca00048f80008880000ff00001d9400036a80006540000bbb000158e000277400048700008390000eda0001b08000302800055a000098400010bc0001d58000329000059200009500000fc000019d00002940000438000068800009b00000e2000012c000018000001a0000016000000c0000008000000 (cond (Nat.ble j 1) 
  0x2b5b4005532c00a78200149250028650004f578009bc800131d8002580a0049ae80090b80011c100022cc800444a80085ed80106dd0020356003f200007bbf800f28a001db1e003a38800720d800df3d001b4f6003570000688b000cc8c0018fb80030e90005f95800bab90016d26002c9e8005735800aa370014c2c0028794004f080009a400012cd80024a100047590008b2f0010f180020f480040258007ca0000f280001d7000039348006f3b000d854001a3c40032e600062b7000bf8c001734c002ce900056e8000a7be00145500027498004bec 
  0x69f3c00d1a60019e4c803333200653d400c81bc018b890030d22006078a00bec640178f3002e8de005bf6e00b5bfc0166ab002c4e4005779200acc1c015536802a1dd00532f200a43780144298028004004efee009bf3c0134040025fe2004af040093f980124020023fcc0046f62008bf200113f70022056004319e00843f00104f40020286003f5da007cdb800f610001e4f5003bbd20075c3000e809801c8cb00382ea006ebb000da06801ad5a0034da00067fe800cca800192ef00318ea00617f000bfd30017922002e5d8005b30800b364001608b)) (cond (Nat.ble j 4) (cond (Nat.ble j 3) 
  0xc6e26018a610030de58060eb200c0310017d16802f37a005d9cc00b9a5a017007002d99a005a56a00b31780162fb402bfca805726300acc5601567ac02a694805409f00a68a2014a0b0028e090050fee00a0774013debc0275cb804df66009a6a20131d38025daa004afa50094870012625402469600481a1008ed14011acfc023002804551f00893b6010fa7c0219b9804284b0083a6401049780203aa803fcbf007e49c00f9f0001ee97003d26e007903e00ef80401d9e3803a9520073e9a00e55f001c5c58038126006ee4400db4d401b16f0035961 
  0x14358c028265404fbe5809e627013a95c0270e9404d91c009a17301321c6025fe7804b7758095d1d0129816024ef2404951600919700121222023e490047452008d8b10119112022e0d40453da80897ff0110eaa021de6804340b80858350109116020e3940414888081978010133201fe5f003f504007da8300f960001ef07403d6a70079e5000f1eac01e009c03b83200761f900ea64c01d0fa8039a69807265000e2f1801c2554037d71806ec6600dbc4801b3ea80360c1006b36900d4a1201a5e680344d78067ba700cdb220197f040328f780644c4) (cond (Nat.ble j 5) 
  0x1e04f203bb154076b7480ec19201d58cc03a5cd80740f080e6c5b01caeec03907640716b500e18c401c079e037bb2806ed0180dc5ad01b625603670c406c41e00d73cf01abcae0352a28069b1280d219b01a1a14033e3e40672a300cd0a60197a10032a624064b0180c8211018dc1a0316bb006239500c342f01840cc030330c05fcb000be5cc017a5f802eff2c05d62d00b99250170c1002dcfa405b09f80b4ea0016786e02ca534058b9c00b04ea015e50202b838c05671900abbcf01552f202a5eb80542c880a73f9014c42e0294158051f1080a2cb6 
  0x29eb2a0536d680a6064814a7a90291c48051d3640a2d7381441a302851020503ed409fae4013dcb4027868c04eaa4009c904813795d026bfa404d1bd009974b0131640025fa4c04b9390096616012b40502537dc04a0c24093579012528002474fa0488ad8090539811f300023b5a20470a9c08d55301192bf022f6960458c8408a61f81135b20223c8a0441b70087802010d8610218214042a8b40849928107bd4020cb320413c9c081c5b8102221020171a03fd48407ef4680fc81001f645603e6e4407c28880f6f4a01eb36a03d105407977000f1938))) (cond (Nat.ble j 10) (cond (Nat.ble j 8) (cond (Nat.ble j 7) 
  0x37f0c606f67c80ddd7301b9d8e037013406d8c780da28901b275c036136e06bae900d669301aafc203522e4069cd140d2a8601a388803437b2067fb5c0cf134819c568033532c0662cb80cb74181951a30326b2c06461180c7e00018df7403186780629c6c0c45628186eeb030a818060df800c0e2001800ce02fc86e05f24280bd6cd81791ab02eed0c05d6da40b9fe3017242802e119005bb4800b694f016b7a902d38e205a05fc0b33358164b4a02c614205857b80afda2815dfcd02b8b0e056ab280ac88a015771302abbd80550e5c0a94b08150fd4 
  0x481afe08fac5c11e432823a702047097008d87b0119fc10231dd9045f75a08b66c4115c378229619044e828089476811184d0220f65043dc10087351c10d6778218b80042d49408524d01093cc8210683041cb0e08312781051af82081fd040c2d608101c4100fea01fffbb03fc01207efe640fcfd501f7ee303ebba607cf7d00f8f1181efea203dbd0607aff700f503101e80f703cc05a07902f80f104201e017c03bc53e0770d5c0ed26501d850e03acbf40751c700e941c01d09d3039d6d207332600e566a81c8e91038e01a07149f80e19eb01c15b5) (cond (Nat.ble j 9) 
  0x5a77ce0b458081677c402cc9a905945160b1f068162a5a02c2ed80580ffe0af834415dd2382b94b8056ddba0ad237015914b82afbfa055abfc0aac0541544f102a64d90547c860a8623c14f98b029cde90534fbe0a60a9c14aef502938b005225ca0a3ba741464a5028a51d050ff580a16ed0141b4902811ec04fdc7609f27cc13d300827816004eb9d009ce160138a56026f07b04d98c609aa31c13428282660a904c7a4e098633012fb2f825d2ef04b5ff8096329012b482025473904a485c09405a4126f79024bbbe0493236091d76812296d0242fa0 
  0x6f09ba0dd67801b9785837038306db0840dab3a01b40e2836562b06c56d00d802b81aeac9835ab8b06b03c40d55d301a963c8350288069b13c0d2b9dc1a42080345a8f06863020d01c7819ef04033b39106713380cd8090199b7c0330e49065c85a0cae86419485303267440647c560c8574018f65e831c3fe06335be0c5ca8018a4a283120f2061ef6a0c33ce01852fb0307c86060a8100c0afe018025082fdc7b05f6b080be358417b25882f3d3f05e28ec0bbb5181762c682e9dc005ced7c0b93d681713fd02dfecd05bb1260b6c56416c51502d6284)) (cond (Nat.ble j 12) (cond (Nat.ble j 11) 
  0x85dbd210afb0421476d0425fa50846036108035420e87b041a1c7082e44a1050d1c208a5a840e6480816fa210222d0202c930402a0207ff5220ff2fd01fced183f6ea307e80e20fc49641f717d83eb4e707d0ed80f964ac1f160283dfcbe07b9f120f6824c1eb96b83d44e607a2db00f3a4001e5dc183c8e1f078c0c40f0cb4c1e032683bd939077594a0ee00341da90903b254b075ef860eb2bcc1d4f3a83a71c30748ad60e863c41cf6ca839c09807328880e5a22c1c9dfe0390ef9071c59e0e2dbb01c45cf8385f26070674c0e021b81bedd7837b012 
  0x9efa8a13d27d0278ad084ee0d009d5b04139e1f827228584e10aa09bb97a136a0dc26b9c084d403f09a19ce13366642652eb04c73610987fc01302dbc25ebd304ba50f096e2d412cf67425850e04ad7410954a72129c7c4251f7a84a0cfa093b2f81269e6424ba8204942c509223561237fb82456e18487c0209092e61205d5023f293047b32c08f01d011d3e94238f3e046ed0b08d770a11a2a6c232cbb84628b808bf00c1171a0022cb0784564bb08a68b01140d58226925844a093088e198110feb82207db843df690875f4c10dfb7421a7428431dae) (cond (Nat.ble j 13) 
  0xba5752173ca302e5c8385c80640b89014170376c2deb0685b9d660b6c8a416cafc02d7a1105abc0c0b507d61692e0c2d0958859dc980b346ea165adb42c99c2858fb5f0b1877216235282c2b0d8581e670afd17215ec3402bbcbf85743430ae16ea15b51882b4e5d05665e00ac5cea157de742ae09e85589f30aaa68e15477b02a73e1054b0790a8f68a15116242a07e4053d8f10a7452e14db4b0299bba85302680a597cc14a5e342930f28522c210a3ea72146fff028c5ab05157530a244d4143b68c285c3785084060a09db8140687027f2da84fb1a7 
  0xd807c81af1b6035c4b506b4c600d61c141ab43c435494806a54790d42e641a76d7c34cf6c86961b30d24b521a3a2543455d18686ef20d066b419fde7033dd940677f5d0ce852419c17983364c50668c6f0cca11c1984fe832ec638659c580cac27e19497b03274d2864aea00c8e7b6190e05c31fe6a863c0ae0c7098618d24b0318788862d3230c52fc0189711831106f861e6810c35848185c6e4309bcb860fee40c188bc1822878302814060167f0bfb9e017e88e82fb48305f2ddc0bde7a217ae82c2f40a805e48da0bc1e441775a502ecef585d642b)))) (cond (Nat.ble j 21) (cond (Nat.ble j 17) (cond (Nat.ble j 15) 
  0xf80caa1ef10883dc1a607b3fcb0f5fb601eaedd03d3c9c87a37590f3e9f41e6cda43cb8e60792f6f0f1de141e2bc383c36630782af90efd1f21dea25c3bb3fb07726400edcc401da96483b32c187625d30ebcadc1d68fb03ab16387520f60e9c0ce1d281c43a307207421510e7c1981ce835839b04e87320680e5c08c1ca83dc3930b107220850e3c4641c6864438b0c687122ab0e1c71a1c293c03832fe07027850dfd15a1bea5b437b4b306f2bce0ddda361baba4c37380886e31090dbe4901b6d26836bbf906d39a90d9f76a1b2fae436408c06c42a5 (cond (Nat.ble j 16) 
  0x11a6546233a7f44651ab88c5c7a1182a1e22f33b845c3b988b41bf115f8e822ad4144536e708a27ae113c2e022667fc44a96a0890d9e11193702220efc441f64087f7b510f647421db47c439324086e1a010d340c2195780430819885cbc810b0cb82150e58427f1b884ba6e108ea5e210c1b841f722883a9d2106cb1e20c82c8416d630829572104a274208367040e4c30818664102888a2040134405e2e080783d1006a621ffc9d43fd79087f6c760fe51941fb977c3f517987e60680fc38f81f763a03ecba587d53ac0fa23461f33c8c3e45a307c487f 
  0x13f1bec27d06f44f7b8b89ea9da13cbb9a27848dc4ee43b89d7d9513a64422739e704e4e0589c526b1380e0a26eebe84db7de89b2556135b4a826a3d084d2268899f8631335f6a26591044c8cea098d03c1310d54260f4504bf9fd897aa0012ec1a225c59604b66d689684fc12c775e257c8e84ad4770955fd312a291c2532b544a4075094387e127df5024e9fb449afbc89317181259e2c24a1474491e74091f52412357822458d34488d91090d3f112115b424112a047fd5c88fb40011ed85a23c8f68476ed888e95f011c9a9a2381b9846e07808d79b0)) (cond (Nat.ble j 19) (cond (Nat.ble j 18) 
  0x16630ae2cb2528593bf38b226fc163acfa2c61e4c589bf00b0e6851612eee2c11b9857fb428afa69f15eb0782bc20bc575c3f8ae69c515c368a2b72b4456bd8c8ad2c6b159bd942b23d14561ffd8abf1f815747ee2ad55a05582f68aab67f154cf1a2a8676054e5560a97b62152585a2a377005447a78a83e5514fe4dc29e914853aba78a70a5c14d7a16299bfa45311738a5d5aa14b1118294efc05277148a4a1c4148a8f2290184051dcd68a36e14146429e28b518c5143b40a23c57143e05a2868bcc50aab60a1098514178b8281c2385012e209fda39 
  0x18fae8e31e04d06396448c6d6ef18d0470318b50862ec218c5831618a5cbe3136bc862430c0c43227187bd8a30e264c619a490c2e06718518aa308e28c60f2520c1911e182777e303a1a8604a5f0c03f0617fd61e2fe57ac5fa1df8beef9217d38862f928805efadf0bda30b17a9d202f3f0005e541d0bc56d11780b182eec98c5dafd88bb0d9c17577b42e99e245d0ade8b9c45d172e2fa2e484e85c67e38b87d931705b662df6c445bc46b0b736e316dcd4c2da51f85b21d88b5f2e616b417a2d53e445a7f1c8b4ac65168b8122d02ca859dcf60b369d2) (cond (Nat.ble j 20) 
  0x1bb8d9e375b0786e892b8dcb6e91b8bb1c37011486dd4dd8db4ef81b5eb4e36a6db86d21678d9e9361b31ec6364dedc6c6f498d884da1b0553635f4d4c6bbd1e8d7237c1ad9174359c2446b0c310d5bf1e1aacd1e3543ab86a5bcf8d45f1d1a80d4a34eb48c69aba20d2fe731a54b2a3493fbc68fc520d1a0931a291d4343caf0684d6a8d0430a19fd67433e4e9c679daa0cee55419d1f6c338e20c66f0ee8cd8b9c19a6afc3337dc46644b90cc3330197b45832e137c6597610cad85819505dc328b5f064ecac0c982081925cc232360fc6441b40c82c41 
  0x1e9d5103d22d387a15950f3cca71e6dc3e3cc3b187958b20f253e91e3e6ca3c658c4789c010f0d9e31e0f7ea3c0731477deef0ef5fa41de04503ba935477236f8edea1d1db164c3b4b6347667038ec71521d8243e3aed45875aca38eafc621d53d7a3a9050c74f26f8e989b21d25c043a34a00743af58e817211cf764a39d7d5c7382118e6a7891cc989a397c13c72ca020e539981c9bd663920d307214ba8e3cf1b1c6e9d638c621c715ddb8e261af1c40d94386b1b470a88f0e0f61e1c136b8380fb406ff2758df8a9a1be641837b59606f3dad0de20f1))) (cond (Nat.ble j 25) (cond (Nat.ble j 23) (cond (Nat.ble j 22) 
  0x21a978e4339e748642a910c21552177b0842d64c4857a6610a912d2145dba427324484b4c9109058621144c4420f44083ed38107772e20e2ac641accfc832891905ed0c20b134c4149c208261fa1046066207fc2840e6c78819c34902d47c204e5b0408432880d8321014fd2201dcd240233788015370ffca221fece2e3fc1a647f531e0fe460b1fbcc283f616b87e927a8fcc4411f8c87c3f00af47dd0d18fb426a1f5c6483ea0a047d10cf0f9c0fe1f2c3463e403b47c50ab0f841df1efc53a3de12b07b92238f6c56f1eccc783d81cf87ad3f88f5479d 
  0x24dbcd2499d460930602925a34b24a749c4934834923497924028124735f448ccf7891663212264e4243fbc848657149096ee120c50d240ba6a47fd5c48fc71f11f26f123d80d647960108ef91811d8b0123a47fe472f6108e2b3711beda32370e1646c87588d5e6211a5664233e30046629188c915e918bbed230aeda45fbf7c8bc498117221c22d7a844595d308af93a1158b7c22a4e444530a808a2f72913f88f227258a44cb9c889647a912652722400c244666f0889a91110d0ba220d9c44401fa887d21490f3f0b21db65a439da4487097090daef7) (cond (Nat.ble j 24) 
  0x2835306504f0e4a06779140618a27fe4e44fe0d8c9f8b4b13eaa5827c7b2a4f746689eb16093cf4812790f584f06dd89dd6d913b41c3275a8c84e99d709cfd181398e9127246484e2dc209c25bd937dc9e26ee3944dc19e49b4e7c136319126b8a904d55f689a767a93481582682b0e4ceaa9c99a0d4132d754264d6fc4c8040498cb459312b5d26180944c1521497f4e012f7e3c25e28964baa3e8971fe492dd70e25ada9e4b40ddc964d4d92c30142578f744ad7e20957b3592a8d73254496a4a6e99494a81f928e7d9250fcc64a057b893d6fd9274741 
  0x2bb5cfa574e3d8ae63c315c55622b7c5ce56dc2ccad7f9795a8f4b2b4379c566b170ac9dc0958cae42b0af0855f95e4abbaca957041f2ad26be55887bcaad7bd9553f392a99eb0551750ca9f72e1537db52a6190854a6ef8a9153e151baad2a294045436978a8344f94ff85329f0e8453c68aca7540894e390d29b929053561b4a6736714c75a22980fb052e633ca5950c94abae0294986e5276f60a4b67e148fe7129120b65208374a3d81714741ac28da1cc5198c60a2f9fd945854228a2efa512a158a21cdb943cd32286bac650bc1c0a141b594216bd)) (cond (Nat.ble j 27) (cond (Nat.ble j 26) 
  0x2f5ea3c5e9f490bd03be979906d2f2340e5e28f30bc16f7977b6512ee81125db23ecbb28e4975db762eac8685d3b610ba3b6b17401ec2e713005cc4d58b94ea297225942e3632a5c4e7bcb862001704f512dfb07a5bd894cb776b716e75ba2dbfef65b62510b68a9096ca0ff2d8552a5aed75cb59faf96ac9f12d4ab3e5a781dcb4b5fd968f6a22d106545a038c4b3cd2b167274b2cd61f8598f1fcb2e43d96554952c9c2d2591b2ecb1fcfa963879b2c6265a58a8224b11634961b9cb2c28cea5834870b02f5795feb982beee8a57c1460af489095e2010 
  0x332f1d8663f69ccc3fda998029632f0ac065c1bf4cb464a996109d32b291c6546488ca4f3c99422ff3274cd264cacc4c9577199234053237186644faf8c861ba19047d431f984263d4a60c76b1398e5b4a31bbf6a6359250c6756d98c6fb6317eb7c62deb94c5814c18a89533141c666264dbcc48d55988a1fa3104bbc61ebc48c39a3d986bb8e30c83d661723bcc2a76c184d45f308b4b060f82f8c1b436982f0ea304ef70607f68cc0c3079810e093012ca06007130bfd29217f2cc52fd67125f8f1e4bee1f917d4aaf2f9a5ca5f16ef4bdf21617b6d58) (cond (Nat.ble j 28) 
  0x37275186e2e348dc1b289b7b49d36e648a6dac658db17e21b5ae1e36a5bf86d2be1cda170e1b3ae813665adc6cab35cd915d99b1a9f736254ca6c2acf8d816f61afae8a35e5db66babcc0d716551adac2235a59646b2ae1cd6170e9abb10e35662086aac7c0d518ee1a9b338352697a6a2ddfcd41cc11a7b9e134e738669aee88d31e769a5be3f34a7ea4693039cd220ad1a3c58b346906068b2ce4d1256c1a1cd103429c2a6833f4cd029fd99fd78633eb07267b6740cf2e9219ddf5d33ac1a46738a58ce32c219be825336d7a466bc2d0cd396b199f58d 
  0x3b47b9a766e1e8ec99699d8ac663b04bc275e8398eb8d049d6938e3ac1b367561a84ea805a9d47bbc3a7ec3874db888e974861d2611f3a3b5c87455858e8685b9d04ace39f90ac73d145ce75f7b9ce3c7739b6dd2734ca08e657119cc29a739749f472c85ece54ecf9ca192a3932b0e724401ce445e89c8093238f0a7871c039ce33f3b9c5fb5b38aeef6713cda8e237bf9c3ece3386d0a270b90e4e1308e1c1de61382b37c7035ae0e02b7d9bfd4e837ea3546fb4038df27b11bdcc3237a91466f31dd0de23329bbc3c937682b86eb0260dd1ee49b9bbca))))) (cond (Nat.ble j 44) (cond (Nat.ble j 36) (cond (Nat.ble j 32) (cond (Nat.ble j 30) 
  0x3f8fa227efcb30fdb32a1fadb3c3f4a11e7e71f24fc9e371f8b3843f04e2e7de7364fb8a1a1f689153ec005c7d5d1d8fa74ea1f45e053e7a5667cd28c0f9610a9f2366c3e3599e7c487fcf84ba29f00d573df08907bbefb8f7389a9ede6743dab88e7b34794f6233a1ebbcf53d668c47aaac10f511dd1e99a793d2222c7a22420f3ffaf1e777003cde024799a730f2f04d9e558a73c9a1aa7912160f1e0f59e33aef3c562b4788aae8f0d1a79e11c573c126427802d0cefc24c9defcf53bced9e777c374eeb4b31dcdfea3b8b16876f433ceda6939dac587 (cond (Nat.ble j 31) 
  0x440044c87dc5790f7033a1e513743b81be874c20d0e504321c0f87436fdc886bb6c90d2e5a219ccd14327dd0862c0f90c105ca17913742e058a859cafd0af189a15531d4298568850ccd509d29ca1317be425129e847ed2d08b6d9210e183420a6a483f0a010799daa0ea5b341c30fa83625c9067de720c6c60417bcce82d431505613820a369b413505a8246359044628207ff0b40ee23881b8ebd032b41205ca9f40a7cbe812c229021285a03978a4061680809fff500fa15a01688a401bb008014c5cffe2b59ff38d83fd59a27f882b8feca1f9fd083e 
  0x489887e910b77d21cc9c243041f484dfc2907725120a324240b138480363c8fe19591f797aa3e5efd47b95ea8f4ded91e51caa3c0db4476f10c8eb923d1d28dca39bddc47250ca8e253951bff7ca376bed46db26a8d90df51ad826a351c2e4690aee8cfc82d19b031a32ccd946472e68c69df9188a4ca3082dd45fda6a8bd6e091764b5a2e358445b436c8b43ded163eb5a2bebe9456b7ea8ab1bf5151b46a29a16b45222c48a1f88113f630a275c0d44d98ca898efb512d5ce2251a1244912ce88fe16911b26fa22d32044483f8886c76d1090aaa209344)) (cond (Nat.ble j 34) (cond (Nat.ble j 33) 
  0x4d5a8989a8eab134d1b1a6908594d0df7099f5d8d339e19a66a0ff4cc0de2995b4e93269cba643b484c7433a98c1d75313740a61d2b44c273309827ec5300318a5f6d0d4bda6d4978e8112ed10625d08ec4b8ddf296f55e12d9ef325aa49a4b4193a965cd212c6d2aa5842774af52d895c4d052b3d63255e1844aa91f6952bda52a0b6f2537fbd4a5d0b2949460128dd43a5122574a1184e93fce0527ae2aa4ec4cc49c58ee9365761267f6024c697b497a4ec92cf27125533324a106d492f5b092387352425a0247b64748e3a7c91a228122f8a2a4559a1 
  0x5245ab0a462ef14875932904cf651f58f2a3c35814736d6a8dcec851a5fbaa323aed45f80c28b53be5156c04a285a6544bbcca88d8e35107048a1e6401437cc5a865c0550b7b06a1478d9423fc3283e269506883aa0a98f541033028167b05019142a00b7113fc931a7ef4654fcb1b69f6e81d3e8e1ea7c7fc14f7c4d89ed16353d539027a08ef4f2d66c9e33ad53c18ff27798a84edf6329d984053ae24ca75286b4e918dc9cfc2fd39a9ce272b3dc4e4329a9c5fead3871f5a7049134df593e9bc4651373b0c26dda4b4da7e6c9b2967d36045b26b6ec3) (cond (Nat.ble j 35) 
  0x5758a2eae87b895cbcdd2b8d45557060c0ade3a3d5b749cab6449e56b4244ad3ef655a2ccdab3b57c5661fd0ac9ab2158e3dcab1247256103acabf7b79579e0baae9a7d55bec0aab54ffd5657852ac09ec556ca7caab0545550ea5aa979cb551acaeaa0d60953c9bfaa6ef1b54c9bfaa96b3ed52858faa4685954790c0a8c89d1513ffc2a1dc845427900a8274394ffceda9f5a5553d733ca7864794ebbdf29cd57c538681ea6e504d4d79f3a9a4f655335d70a64390d4c3638a97cd2652e5818a5a31014af5f5a954a925295622a5029b549b5efa92cc4d 
  0x5c94264b8fe0b171a79e2e2a39a5c3f3e6b8544b57054d42dffef95beabfcb7ab2616f012f2dd58275b95c88b7018e16daed7adab6b15b415a0b65878d6c5c5e2d811765aed4b4b5b06c16b0cc62d570ba5a98deeb50834969bd5a2d2d4ec5a459fab4616d1686ec8ad0362459f1ad2b3b9741671f762cd97b6599e302b312eb165d2dfacafe82594aa9eb26b7c96483842c85f8158f7788b1c4bf96336bf2c5c6f858a3aaeb11db1d61e91d2c32c355850fcab0783fd609dd4ac0964657fdda4afd25395f51792bdfe3b57ab598af2d1595e061a2bb6927))) (cond (Nat.ble j 40) (cond (Nat.ble j 38) (cond (Nat.ble j 37) 
  0x61f8edac3c5fcd8734bb30dba7a61a171ac31785985d87c30b02be614aa3ec269e41847d31b084beb60f38c4c1bb39d831fc3305917b609c7fec10d93d81c465302dc626045fbec060d45806a30300277a5fef0d4bfb2a817f0e8bafd6e1f5f9817abf054b97db4722fabc305f42130be592dd7c5b80af8089b5eec0fabdad5297b038aaf55af15e957f0bcffc8579ab24af2a8fd5e3f86cbc53801785073aeff5c55de96c2bba828d76fafaaed4bea5d9405abafcd1175a321aea9d7e5d3e6a0ba5211d744ea32e7f4455ce99e4b9a8bb172fc422e54c88 
  0x6785ff4cedf6219d65beb3a190a672ce10ce2cb819bff83b37486766d28e2cd783e99a97943347c9d6678d5accc51bd99311bb31b12e661ff18cc12fcd97cc0eb2ee68465c649acb5fb21966658b2c1a91656d13ccaadd6995020232950116513dbcc9fafd1939ccfb2688c964babccc948da5923819323c07b6461b4ec8972c590d5ff320f9cc6409356c7e66498f733231e34a363b08eac734b358e11b5b1b70ee6358528c684d458cb299b18b6a06300c10c5d557d8b526f315f41662a8628c52565d89f35e31335746250816c475a558892f4b1077a2) (cond (Nat.ble j 39) 
  0x6d3e9d8da4e3c1b43e40367c58f6ce1a4ad9951d1b2cc80b64e0806c84e2ed8db23db15997361f81b6c27f1ed821c8dafe71a35f15f76bcc05ed769f61ae770335c37ff6b7011ad6b2185ad085235956a16b141dcd5f9ef1ab98f63567c926ab875ed543741aa2bd2b53a1166a5d0e4d48c0b9a8bc53b50c1086a015b0d3d4c2da74edf34de77b69a61f8d31ece9a5e307b4b0d58694b364d268161a47472b48300f68ef930d1b1f25a309653455f8b68950c2d0fcfa1a19ffeb428c72683ac18d048701a0373a33fb8f867e06aecf933f99ecd5db3ce486 
  0x731fe48e610025cbc0a9b96c24e72c05b8e550961ca41ba393c7c272614aae493fedc8c8ffb90d2e07202a18e3d60bdc74d1738ddda871a3ceee317b61c5d0d0b8ae20271445aee259bf1c454c9b87eb3770e606ce19cb31c2dabcb84f91b7087a38e0e0675c1629db82091670295e0e024781bfeafd37f16f16fcb76adf6821dbe7245b7c29c96f6dc92deac309bcfa9e379399b6f0fc5addf1369bb85313764df56eb27f0dd36b05ba11f6373679d6e55c0adc7cc01b89c6d3707def6df8490dbc218db7279f36d95306d9b4fcdb08635b5b3bab6aabd1)) (cond (Nat.ble j 42) (cond (Nat.ble j 41) 
  0x7929376f222115e3e1a53c6ff1d78c765cf15e36de25a17bc3f1e37865d2ef09af11e0d459bc0e766780493eefd8e89df50953bddd7f77a34c2ef15a49ddca3c3bad4b777421deee53ba9dc467f3b7ca6176e130eed91be1dac1f7bb4c1bc76802f2ecd08d1d93f9ebb1be67761fd64ec0f619d7bf14baebcc175bf494eb4ed19d63cf73abbab4755f72eea8e615d4bb4fba8b90c74ff3b8e9ceb51d33c89ba5b6a9749e9fce90d7d5d1ba0dba2b577743ec9ee84dbb5d03c5839fb5fb73deeace78e645cebd26b9cb82e737f33ee6cf5ddcd3ff6b99c14a 
  0x7f5d138fe87791fcabb73f88f227ef8490fdbef61fb19f7bf56ac87e943bafcf6555f987c0bf248397e2fec6fc2e011f7f86dbef27227dcbdf2fb65611f666debec08747d67f04fa9e091f4d9463e8e9627d0464ef9d6f89f34b16be5d0107ca1600f911451f1bf1b3e2b6547c3e096f84a2c9f0308abdf9af67bda17cf782419eea25dbdc7f997b7743cf6bd1a5ed18033d96b957b14964f5f7d15eb8c69bd6567b7ab265af533badea05663d345e67a4fe8ef46e72de87a90bd0330779ed9d8f3aa221e6f31e3cd1f3c798b704f2e5be5e568fe3ca0c35) (cond (Nat.ble j 43) 
  0x85badbf0b42176161caec2b6e168553d8b0a7490614824ec2836af84ed62b09a75de12e7ffc25012a848672908d9dd2114daac21cdf38420089080cb2a0fb337c1e98cc83b9a89073f6420e176341b615183529d30671a660c7db2c1832cf82eccb905a6b2e0ae70941501758286b2704d9d5e094e02c11d33582213d904103f207badf40eab3681bbcd50344aea0623d8c0b7bde81562010278aba048c99c084e3b80f064501adeee02f777c0525df808ba1900e52e20164edc01fdc9802696d001af3dffd1d53fedaec7fc24a8ff51c81fe3ed5bfbb37d 
  0x8c40f5f184d4e230323e45f8fb18bd7d79177ab1e2e8b91c5c42b18b6e12716a7a062ce70c458fc198b0530715d5c2a2b42a1c55b1cc8a9c011150389a299d0cc5266de8a32bb714309a627f783c4f1d3e89c9515135ec6e26544144bd97589610e9128db1a24b2e0c48954588f871f11bd0fa23121fc45541c8890aad10ecaae217228442141d8828ad7101d71a1fd2fdc3ed46c87c0bb30f4d6aa1e3434c3b9921875971f0e7f43e1c96764385de786f1d690daf67a1af874c352214868a76d0ce0d721959e0c31e0b886225d10c1150217baab42ea564)))) (cond (Nat.ble j 51) (cond (Nat.ble j 47) (cond (Nat.ble j 45) 
  0x92f356d25b031e4af402495106e928713124d8376494490c91afe6921afcf23ffd9647949548e508691af24f23287e645e615c8af52c914386d225134e4435d848791ed90d755d21793264285d948434af906befd20a19e640d86a480dad390006fd1fcaa163f2a6ec7d7e568f94c311ef43ea3d7d1647a22778f29b351e1e56a3bd111c76cc858ebf03b1d48b8a3a26c447375848e542df1c730ee387ae2c7020108de99451b9dbfa36d18646ccf898d7f4631ac933e35281dc697b888d14f0519f5006337fb9c662adc8cab0571920ee231d807c62dbb1 (cond (Nat.ble j 46) 
  0x99cdd153363cee66589c4cbd44c995f02d3286cb6649f134c85fcf98f097131a989262e5504c4ecfa988229930cd242612d23cc17b229813b9f2ff05e65f729e4be077797a5a5f2f14d0a5dbb4dcba997f97372e72e3751e5c000ccb7236296c8c832d5af065a48e04b3b5e0965b48d2c7f56a5892404b0487b95ed9112ba43b256db574acdacd958013b2ac9c42552537ca971029512d4329ef23653717c4a6095294a5ff129162da51bde84a2a4329439727283bc8e500b5549f3cf593cc75527624364e580a49bd688935feeb2689c964ca6da498740c 
  0xa0d30cf416d8fe826942503efd1a0619e1408a5be80a2da50064a89ff04993fa7ec67edecfcfcdc729f7f0873ec5a1a7d1ae24f954f49f0e2b53de35867b56894f5cd749e9d7733d034c279959b4f249d39e2d0153c21ca277d1db4eebf749dbc17f3b3f8ba760e764eb3c099d4b5c53a5e32e744b79ce7b7709cdb02b397df76728c13ce437219c6a62d389d41270cb6a4e0b7599bfb15937be4f66f0dc4cdd3f7a9b8bed536dfa2e6d4fd54d9c1879b1c64f360117a6b91b0cd647649aacf0b35225ee69d509cd2c9fa9a3d545344300e6816a14cf4f2b)) (cond (Nat.ble j 49) (cond (Nat.ble j 48) 
  0xa800dbb4fc75e69f1b8653d4fc4a78c8bf4edf6729d4a37539ade2a7194734df8b169b7d52d3612d0a6a55af4d10a2a99ac915327052a6313ef4c283c297ddddd2ed5bfa5bdb4d4b4193a960f2052b39e7a54a8ab4a5b3ee9443d2d27a30ba4d784349753629276bdd240825a464233488f2ce90aba152071b4a3f170b47a979e8ee1acd1cd9b3a37ea8746c417e8d16b251949aaa30cbaf45e07b28b4e94d15b6cea29a45344fafea8983cdd122481a22842944171ce87bcdcd0e93b8a1b5f01433304a85f608d0b094ca1449a54250b42842fdfd077abb 
  0xaf5b0d55e7a672bc7e82d781177aee4b0b5d8e1aabaa49b5745cddae6df455ca0006b8c796570a42dadf6b5b5bb1c92b6edc1d6cec95ad7ff8b5ac4ea2b513c0d693b19ad09a4d59d8256b339d156586e6ac9353558eb976b16135d61d42dac1d14b57febfeaf8786d5e22daaba6f33571312eadb19b55a7a52ab3217356296e6abdde4556d036aabcd4d553ecc6aa09fb5532906aa47d21545507aa8349d54f7c46a9d297b536b096a66161d4bdabea95e0035281fb6a48f635483409a8e96395198d36a2bd7c54493c2a8754a350b0716a0ec25540efc0) (cond (Nat.ble j 50) 
  0xb6def5d6d80d92da86be5b41acbb664c7f6c8c6fed8a079db04cc7b5eb0876b99686d6b96a5ac7ec0b5719836aa68f2d4d4a35a8b926b4f8cb769b5992d2f0b7da4f0a9b47fe5568c33ced10fa85a12ed9b40795567d2ed2cf2ccf59d6710b38eda966e09dacd49ae599a401b31685765f1166cb6820d95decbb29e29b6500deec98a00d9223dbb2267676410a42c7aafb58e64dfb1aec296321a56c5caecd8aa6b6b136df96232572c3ec0e586e920b0bf6bd6142dfac21090d832f32b04866b6054f12c033df57f7accafd1e7d5f683babe59f0d7bc5c8 
  0xbe8d9f17cdcf0ef93ca65f18007be115c97be4f2af74e0c5eda383bd951b37aec28ef55d895e9c437bd19f4f79f5f6af36f715e5e703bc9e01978fdd6ef17eb25e2049bbc21b8d7805e2aef8f4b5de273cbba6875770f182eda2f75da50b6bb2aeeb7617e6eebb411dd6751ebaafa1b752214ae9c99f5d29d3bba34a53742bb92e7dcac5cec686b9ba8097337e56e5f437dcaf48bb9400cd7242be2e40bae5c722f7b8c5ed5714f526e225895c35649b84c461705b3a6e03bea5bf8383b7d238f6f681dede56035bbb7efb758b2f6e7533edc6fdc5b7ec0a))) (cond (Nat.ble j 55) (cond (Nat.ble j 53) (cond (Nat.ble j 52) 
  0xc6652738c8b03b189643e30315fc5e65d38b8deef169d9e62c3da5c567f778a90ee714a3ebe284cb7c4e9cfd8994b6f12ab4e62459afc46b9298897fc310b1e4e20670cc3ed541879bdd70eb964e1c77e3c36f30d86a00230cc2bc6188898c2f1f1185a506f0acb9be149b4ac27417584a9f0708d75ae10b04ec1f6aad83aefe306e09ee0cc897c1799ab82b4e2f04ebad608dbcdc0fc37381ba0bb02f68f604f1bec07f58b80c087301050a6010c89c002a077fc667eff112ddfd29abbf85cb57ecd4a6fd1e2d5f94552bf0913d7dd3fd2fb2d5c5f56566 
  0xce681879c8fa7f389ed86703928cde713b9b8d29f36991666c2e55cd657699a8a6ff3494776682806cce4ea199898f33294216642629cc646db98884d33090136601e4ecbe3adb9786b2f2e8aa565c13b6cb62657968434f2c8843658143bcae20d59583d772a87efe540de9ca6201794833232886b3e500bc1c9e142793824a726856764c0d27c961c679283d7b2487586480f39c8e1abf9183ccb2286a1e440d8fc861f29908397720882464010f3c7e2ccf8f8609f1e8d1063c1cc8c763fa98e87a231c8f91638238fc6e4ab58d89c331a93076342821) (cond (Nat.ble j 54) 
  0xd695f23aceaa17594f976b19486d611b09abe1583573feb6ad7848d58df73aad968b552e826a95659d50a699a9d311f53245aea54169d487633a8cca1b5116606a12862d403ebda7c60834f0a1169d0f28d381259a6c094b4cfe4de98f471d2fdf21a5ba6ef4af2dd694e023d27b0eba4b4eeb48e66fe90c89fd1f808ba3ae94346db13e8cae90d17533ba2a8f7744cf1068898ddd0f28aba1a3daf42c596e848811d07099ba09fb1340bb7d680748bcfee6b79f9bf5f3eb40267c6467cf6bf5d9e96abf3cacea67857e3ceea6339d9424b3aa5bf67444c2 
  0xdeef549bd9a89b7aaff46f45009de67fc7bc8caab78917fef016e6dde1651bb7f6a776778eeebe173dd5a91bba7160b745e6bee7adc4dcd4583b964c43724535ee37e37dc4e415b85941b702dd76df5096dbc8d83b74eef36e177cedb21a8db43615b6438db6c02d5ed6f87edabdcadb537e6f69ea1b6d2cb4fda37de7b42d2a767d6bc6cea1eed9b2fddb3237a765c2c6eca792ed92de4db2182cb63aa196c64b6ed8a8401b10e0fb619700ec224c0d823c77b0053575f85486be0052d79f1fdaefc1af5d74aaeb9e19fd71af0fadf311f5b618deb5b812)) (cond (Nat.ble j 57) (cond (Nat.ble j 56) 
  0xe7716c5ce9cf779cb113f384cb5e6e7309cd898179a8961f3400aee65d68fcc76b739862f972fb3e4e5d40adcb635eb963ec872b6d20e54ba3fca53227941ec7f272d49e4c3415c9420e391fc16f22e7cfe43ae31c8313c78fd95271ea027e3b1e63c71ff778db7a371a5da5e329cf7c60fb9b8b9915f1623afe2a21f3c501343897a07f11e4a1e21ac7dc3f1bd3875d4ff0daa01e19383fc2e2ffb853dc87096f35e10bfa7c1d45a78320837052ef7e0843f5c0c51bb8103a7f00f9b8dffd3d5bfb7e5b7ee987efcc3f8df76c77bea9f877ccd556f88d60 
  0xf01eb75dff5f0bbf602af7da81def923f9dede8ffbd314a7794c15ef066f5ddc73efbb025d774eca0ee7aca9dcaf44fb8d2faf708eccedef327db9817fb6a4d176c3470ed63ca3da817f7b4774bf67d99cecd8807d96bdafb24d0776384b9ec4dae9d855b5fb01f38f5f2ac9ebc2995d73f6d7adf32875ad20deb37741d629f8fabc9c07567d1beaace1fd513e5fa99e20f522596ea21e23d3fee57a773f2f4dd40fe998199d2ec08fa54faa7498cbee90f045d1d95e3a3293974539f8e8851c1d0c4863a0ff54f40ea24e7faccdcfb116f9ed89273c9eb4) (cond (Nat.ble j 58) 
  0xf8f7733f1a7413e2c085fc4634ef868fdbf08a6dfe085f47bfee1cf7da32bef6cb63de489d7bb761af74b4ddee4fabbdc11907b7041ff6bce09ed332fbd9d7c5fb292d1f62f131ec16b6bd79f68fae222df5a0c43eafb797d5680efa9b62ff513a37e9e0933d333057a54985f485627e8c32e3d0f964fa0d6aaf3f7b2be7a8b83cec4d6f9c6f37f36ac03e68ea4fcc8fd07980642f2dd8a3e574c1fca5ceb793a03df250e1fe45b1b7c82ad078f38eef1c3d45e3419a3c5f7bb78ad588f137741e229047c3c40df866ed5f0ab14be10f157c1928cf820f1b 
  0x3fffc1c7fed78bffb6857ff23f83fdb814ffa4ec4ff25901fe02dfffb751f7f5c726fe94a6ffce1937f9322f7f1420ffe037d9fbbe607f6ec1c7ecb92efd7329ffa9e583f4ad457e83e94fce3db3f980153f270a57e3c0e0fc54215f85f733f02f42fdf4402fbc42d7f73fe17edf05a7dabc0ffb33a23f61e8cfebaddcfd63b76faa40dff4ffb3be97065fd1c29cfa1494ff3e2c3fe7364ffcd5043f986047f2c44c7e4fbdc7c8d86e))))))

def weight (i : Nat) : Nat :=
  force (Nat.div i 64) (fun j =>
    Nat.mod (Nat.shiftRight (weightRows j) (Nat.mul 27 (Nat.mod i 64))) 134217728)

def validWeight (i : Nat) : Bool :=
  checkAt (Nat.mul i i) (Nat.add (Nat.mul 2 (weight i)) 1)

def inspectFrom (a : Nat) : Nat → Bool
  | 0 => true
  | k+1 => inspectFrom a k && validWeight (Nat.add a k)

def Verified (b : ℕ) : Prop :=
  ∀ i, 2 ≤ i → i < b → prime (i^2) = 2 * weight i + 1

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

lemma prime_square2 : Verified 2 := by
  intro i hi hu
  omega

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square130 : Verified 130 :=
  add_weights prime_square2 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square258 : Verified 258 :=
  add_weights prime_square130 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square386 : Verified 386 :=
  add_weights prime_square258 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square514 : Verified 514 :=
  add_weights prime_square386 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square642 : Verified 642 :=
  add_weights prime_square514 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square770 : Verified 770 :=
  add_weights prime_square642 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square898 : Verified 898 :=
  add_weights prime_square770 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1026 : Verified 1026 :=
  add_weights prime_square898 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1154 : Verified 1154 :=
  add_weights prime_square1026 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1282 : Verified 1282 :=
  add_weights prime_square1154 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1410 : Verified 1410 :=
  add_weights prime_square1282 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1538 : Verified 1538 :=
  add_weights prime_square1410 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1666 : Verified 1666 :=
  add_weights prime_square1538 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1794 : Verified 1794 :=
  add_weights prime_square1666 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square1922 : Verified 1922 :=
  add_weights prime_square1794 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2050 : Verified 2050 :=
  add_weights prime_square1922 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2178 : Verified 2178 :=
  add_weights prime_square2050 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2306 : Verified 2306 :=
  add_weights prime_square2178 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2434 : Verified 2434 :=
  add_weights prime_square2306 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2562 : Verified 2562 :=
  add_weights prime_square2434 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2690 : Verified 2690 :=
  add_weights prime_square2562 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2818 : Verified 2818 :=
  add_weights prime_square2690 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square2946 : Verified 2946 :=
  add_weights prime_square2818 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3074 : Verified 3074 :=
  add_weights prime_square2946 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3202 : Verified 3202 :=
  add_weights prime_square3074 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3330 : Verified 3330 :=
  add_weights prime_square3202 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3458 : Verified 3458 :=
  add_weights prime_square3330 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3586 : Verified 3586 :=
  add_weights prime_square3458 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3714 : Verified 3714 :=
  add_weights prime_square3586 (by decide) (by decide +kernel)

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 6000 in
lemma prime_square3826 : Verified 3826 :=
  add_weights prime_square3714 (by decide) (by decide +kernel)

end Rays

namespace Spectrum
open Rays OMA.S_oeis_a389525

/- Insert all the translates of a support by a range of weights.
Only the implication from a set bit to a representation is needed. -/
def shifts (v mul a : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.lor (shifts v mul a k)
      (Nat.shiftLeft v (Nat.mul mul (weight (Nat.add a k))))

lemma shifts_ok {v mul a k t : ℕ} (h : (shifts v mul a k).testBit t = true) :
    ∃ r s, a ≤ r ∧ r < a+k ∧ v.testBit s = true ∧ t = s + mul * weight r := by
  induction k with
  | zero => simp [shifts] at h
  | succ k ih =>
    change (shifts v mul a k ||| (v <<< (mul * weight (a+k)))).testBit t = true at h
    rw [Nat.testBit_or,Bool.or_eq_true,Nat.testBit_shiftLeft,Bool.and_eq_true,
        decide_eq_true_eq] at h
    rcases h with h|⟨hl,h⟩
    · obtain ⟨r,s,hr,hu,hs,he⟩ := ih h
      exact ⟨r,s,hr,by omega,hs,he⟩
    · exact ⟨a+k,t - mul * weight (a+k),by omega,by omega,h,by omega⟩

def Triples (v a b c : ℕ) : Prop :=
  ∀ t, v.testBit t = true →
    ∃ j k m, a ≤ m ∧ m ≤ b ∧ b ≤ k ∧ k ≤ j ∧ j ≤ c ∧
      t = weight j + weight k + 2 * weight m

lemma triples_ok {a b c x y z : ℕ}
    (hx : x = shifts 1 2 a (b+1-a))
    (hy : y = shifts x 1 b (c+1-b))
    (hz : z = shifts y 1 b (c+1-b)) : Triples z a b c := by
  intro t ht
  rw [hz] at ht
  obtain ⟨j,u,hj,hj',hu,he⟩ := shifts_ok ht
  rw [hy] at hu
  obtain ⟨k,w,hk,hk',hw,hf⟩ := shifts_ok hu
  rw [hx] at hw
  obtain ⟨m,s,hm,hm',hs,hg⟩ := shifts_ok hw
  rw [show (1 : ℕ).testBit s = decide (0 = s) by
    simpa using (Nat.testBit_two_pow (n := 0) (m := s)),decide_eq_true_eq] at hs
  rcases le_total k j with h|h
  · exact ⟨j,k,m,hm,by omega,hk,h,by omega,by omega⟩
  · exact ⟨k,j,m,hm,by omega,hj,h,by omega,by omega⟩

/- Bit p in a window with origin u stands for n = u+p. The
triple target is n-2-weight i, which may start below zero. -/
def align (v u w : Nat) : Nat :=
  bif Nat.ble (Nat.add w 2) u then Nat.shiftRight v (Nat.sub u (Nat.add w 2))
  else Nat.shiftLeft v (Nat.sub (Nat.add w 2) u)

lemma align_ok {v u w p : ℕ} (h : (align v u w).testBit p = true) :
    ∃ t, v.testBit t = true ∧ u+p = t+w+2 := by
  unfold align at h
  cases e : Nat.ble (Nat.add w 2) u with
  | true =>
    rw [e,cond_true] at h
    have hu : w+2 ≤ u := Nat.ble_eq.mp e
    change (v >>> (u-(w+2))).testBit p = true at h
    rw [Nat.testBit_shiftRight] at h
    exact ⟨_,h,by omega⟩
  | false =>
    rw [e,cond_false] at h
    have hu : ¬w+2 ≤ u := fun f => Bool.noConfusion ((Nat.ble_eq.mpr f).symm.trans e)
    change (v <<< (w+2-u)).testBit p = true at h
    rw [Nat.testBit_shiftLeft,Bool.and_eq_true,decide_eq_true_eq] at h
    exact ⟨_,h.2,by omega⟩

def overlay (v u lo : Nat) : Nat → Nat
  | 0 => 0
  | k+1 => Nat.lor (overlay v u lo k) (align v u (weight (Nat.add lo k)))

lemma overlay_ok {v u lo k p : ℕ} (h : (overlay v u lo k).testBit p = true) :
    ∃ i t, lo ≤ i ∧ i < lo+k ∧ v.testBit t = true ∧ u+p = t+weight i+2 := by
  induction k with
  | zero => simp [overlay] at h
  | succ k ih =>
    change (overlay v u lo k ||| align v u (weight (lo+k))).testBit p = true at h
    rw [Nat.testBit_or,Bool.or_eq_true] at h
    rcases h with h|h
    · obtain ⟨i,t,hi,hu,ht,he⟩ := ih h
      exact ⟨i,t,hi,by omega,ht,he⟩
    · obtain ⟨t,ht,he⟩ := align_ok h
      exact ⟨lo+k,t,by omega,by omega,ht,he⟩

def check (v u stop c lo sz : Nat) :=
  let mask := ones (Nat.sub stop u)
  Nat.ble c lo && Nat.ble (Nat.add lo sz) 3826 &&
  Nat.beq (Nat.land (overlay v u lo sz) mask) mask

def Window (v c start stop : ℕ) : Prop :=
  ∀ n, start ≤ n → n < stop →
    ∃ i t, c ≤ i ∧ i < 3826 ∧ v.testBit t = true ∧ n = t+weight i+2

lemma extend {v c start u stop : ℕ} (h : Window v c start u)
    (lo sz : ℕ) (hc : check v u stop c lo sz = true) : Window v c start stop := by
  intro n hn hn'
  by_cases hnu : n < u
  · exact h n hn hnu
  unfold check at hc
  dsimp only at hc
  rw [Bool.and_eq_true,Bool.and_eq_true,Nat.ble_eq,Nat.ble_eq,Nat.beq_eq] at hc
  obtain ⟨⟨hlo,hhi⟩,he⟩ := hc
  change (overlay v u lo sz &&& ones (stop-u)) = ones (stop-u) at he
  have hb := congrArg (fun x : ℕ => x.testBit (n-u)) he
  rw [Nat.testBit_and,ones_eq,Nat.testBit_two_pow_sub_one,
      decide_eq_true (show n-u < stop-u by omega), Bool.and_true] at hb
  obtain ⟨i,t,hi,hi',ht,ht'⟩ := overlay_ok hb
  exact ⟨i,t,hlo.trans hi,lt_of_lt_of_le hi' hhi,ht,by omega⟩

def Represents (a b c n : ℕ) : Prop :=
  ∃ i j k m : ℕ, a ≤ m ∧ m ≤ b ∧ b ≤ k ∧ k ≤ j ∧ j ≤ c ∧ c ≤ i ∧ i ≤ 3825 ∧
    2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2)

lemma extract {v a b c start stop : ℕ} (ha : 2 ≤ a)
    (ht : Triples v a b c) (hw : Window v c start stop)
    {n : ℕ} (hn : start ≤ n) (hn' : n < stop) : Represents a b c n := by
  obtain ⟨i,t,hi,hi',hb,he⟩ := hw n hn hn'
  obtain ⟨j,k,m,hm,hm',hk,hk',hj,hf⟩ := ht t hb
  refine ⟨i,j,k,m,hm,hm',hk,hk',hj,hi,by omega,?_⟩
  rw [prime_square3826 i (by omega) hi',prime_square3826 j (by omega) (by omega),
    prime_square3826 k (by omega) (by omega),prime_square3826 m (by omega) (by omega)]
  omega

end Spectrum

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/27364
-- Adapted from @grp06's A389525Pilot. For the short initial interval
-- use raw primes so that the even prime 2 is allowed at rank one.
namespace A389525Pilot

structure Masks where
  one : Nat := 0
  two : Nat := 0
  three : Nat := 0
  cover : Nat := 0

def step (mask : Nat) (w : Nat) (s : Masks) : Masks :=
  let one := s.one ||| (1 <<< w)
  let two := (s.two ||| (one <<< w)) &&& mask
  let three := (s.three ||| (two <<< w)) &&& mask
  let cover := (s.cover ||| (three <<< (2*w))) &&& mask
  ⟨one, two, three, cover⟩

def packed (upper : Nat) (values : List Nat) : Nat :=
  let mask := (1 <<< (upper+1)) - 1
  (values.foldr (step mask) {}).cover


/-- The bits at the first 2^l multiples of d, starting at zero. -/
def progression (d : Nat) : Nat → Nat
  | 0 => 1
  | l+1 =>
    let old := progression d l
    old ||| (old <<< (d * 2^l))

theorem progression_bit (d l n : Nat) :
    (progression d l).testBit n = true ↔ ∃ k < 2^l, n = d*k := by
  induction l generalizing n with
  | zero =>
    simp only [progression, Nat.testBit_one_eq_true_iff_self_eq_zero, pow_zero]
    constructor
    · intro hn
      exact ⟨0, Nat.zero_lt_one, by simpa using hn⟩
    · rintro ⟨k, hk, hn⟩
      simpa [show k = 0 by omega] using hn
  | succ l ih =>
    simp only [progression, Nat.testBit_or, Bool.or_eq_true, Nat.testBit_shiftLeft,
      Bool.and_eq_true, decide_eq_true_eq, ih, pow_succ]
    constructor
    · rintro (⟨k, hk, rfl⟩ | ⟨hle, k, hk, he⟩)
      · have hpos : 0 < (2:Nat)^l := Nat.two_pow_pos l
        exact ⟨k, by omega, rfl⟩
      · refine ⟨2^l+k, by omega, ?_⟩
        rw [Nat.mul_add]
        omega
    · rintro ⟨k, hk, rfl⟩
      by_cases hl : k < 2^l
      · exact Or.inl ⟨k, hl, rfl⟩
      · refine Or.inr ⟨Nat.mul_le_mul_left _ (by omega), k-2^l, by omega, ?_⟩
        exact (Nat.mul_sub_left_distrib _ _ _).symm

def trim (m size : Nat) : Nat := m &&& ((1 <<< size) - 1)

theorem trim_bit (m size i : Nat) (hi : i < size) :
    (trim m size).testBit i = m.testBit i := by
  have h : ((1 <<< size) - 1).testBit i = true := by
    rw [Nat.shiftLeft_eq, Nat.one_mul, Nat.testBit_two_pow_sub_one]
    exact decide_eq_true hi
  rw [trim, Nat.testBit_and, h, Bool.and_true]

def IndexedWeights (i : Nat) : List Nat → Prop
  | [] => True
  | q :: qs => Nat.nth Nat.Prime (i^2-1) = q ∧ IndexedWeights (i+1) qs

noncomputable def weight (i : Nat) : Nat := Nat.nth Nat.Prime (i^2-1)

def RepOne (a n : Nat) : Prop := ∃ i, a ≤ i ∧ n = weight i

def RepTwo (a n : Nat) : Prop :=
  ∃ i j, a ≤ j ∧ j ≤ i ∧ n = weight i + weight j

def RepThree (a n : Nat) : Prop :=
  ∃ i j k, a ≤ k ∧ k ≤ j ∧ j ≤ i ∧ n = weight i + weight j + weight k

def RepFour (a n : Nat) : Prop :=
  ∃ i j k m, a ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    n = weight i + weight j + weight k + 2 * weight m

structure Sound (a : Nat) (s : Masks) : Prop where
  one : ∀ n, s.one.testBit n = true → RepOne a n
  two : ∀ n, s.two.testBit n = true → RepTwo a n
  three : ∀ n, s.three.testBit n = true → RepThree a n
  cover : ∀ n, s.cover.testBit n = true → RepFour a n

theorem bit_split (a b w n : Nat) (h : (a ||| (b <<< w)).testBit n = true) :
    a.testBit n = true ∨ ∃ r, b.testBit r = true ∧ n = r+w := by
  simp only [Nat.testBit_or, Nat.testBit_shiftLeft, Bool.or_eq_true, Bool.and_eq_true,
    decide_eq_true_eq] at h
  rcases h with h | ⟨hle, hr⟩
  · exact Or.inl h
  · exact Or.inr ⟨n-w, hr, by omega⟩

theorem drop_mask {m mask n : Nat} (h : (m &&& mask).testBit n = true) :
    m.testBit n = true := by
  rw [Nat.testBit_and, Bool.and_eq_true] at h
  exact h.1

theorem step_sound (mask q a : Nat) (s : Masks) (hw : weight a = q)
    (h : Sound (a+1) s) : Sound a (step mask q s) := by
  let s' := step mask q s
  have one : ∀ n, s'.one.testBit n = true → RepOne a n := by
    intro n hn
    change (s.one ||| (1 <<< q)).testBit n = true at hn
    rcases bit_split _ _ _ _ hn with h₁ | ⟨r, hr, he⟩
    · obtain ⟨i, hi, rfl⟩ := h.one n h₁
      exact ⟨i, by omega, rfl⟩
    · have h0 := Nat.testBit_one_eq_true_iff_self_eq_zero.mp hr
      exact ⟨a, le_rfl, by rw [hw]; omega⟩
  have two : ∀ n, s'.two.testBit n = true → RepTwo a n := by
    intro n hn
    change ((s.two ||| (s'.one <<< q)) &&& mask).testBit n = true at hn
    rcases bit_split _ _ _ _ (drop_mask hn) with h₂ | ⟨r, hr, he⟩
    · obtain ⟨i, j, hj, hji, rfl⟩ := h.two n h₂
      exact ⟨i, j, by omega, hji, rfl⟩
    · obtain ⟨i, hi, rfl⟩ := one r hr
      exact ⟨i, a, le_rfl, hi, by rwa [hw]⟩
  have three : ∀ n, s'.three.testBit n = true → RepThree a n := by
    intro n hn
    change ((s.three ||| (s'.two <<< q)) &&& mask).testBit n = true at hn
    rcases bit_split _ _ _ _ (drop_mask hn) with h₃ | ⟨r, hr, he⟩
    · obtain ⟨i, j, k, hk, hkj, hji, rfl⟩ := h.three n h₃
      exact ⟨i, j, k, by omega, hkj, hji, rfl⟩
    · obtain ⟨i, j, hj, hji, rfl⟩ := two r hr
      exact ⟨i, j, a, le_rfl, hj, hji, by rwa [hw]⟩
  refine ⟨one, two, three, ?_⟩
  intro n hn
  change ((s.cover ||| (s'.three <<< (2*q))) &&& mask).testBit n = true at hn
  rcases bit_split _ _ _ _ (drop_mask hn) with h₄ | ⟨r, hr, he⟩
  · obtain ⟨i, j, k, m, hm, hmk, hkj, hji, rfl⟩ := h.cover n h₄
    exact ⟨i, j, k, m, by omega, hmk, hkj, hji, rfl⟩
  · obtain ⟨i, j, k, hk, hkj, hji, rfl⟩ := three r hr
    exact ⟨i, j, k, a, le_rfl, hk, hkj, hji, by rwa [hw]⟩

theorem foldr_sound (mask a : Nat) (qs : List Nat) (h : IndexedWeights a qs) :
    Sound a (qs.foldr (step mask) {}) := by
  induction qs generalizing a with
  | nil =>
    constructor <;> intro n hn <;> change (0:Nat).testBit n = true at hn <;> simp at hn
  | cons q qs ih =>
    exact step_sound mask q a _ h.1 (ih (a+1) h.2)

def certifiedWanted (upper : Nat) : Nat :=
  trim (progression 2 ((upper - 3200).log2+1) <<< 1) (2 * (upper-3200))

theorem oddWanted (upper n : Nat) (hlo : 3200 < n) (hhi : n ≤ upper) :
    (certifiedWanted upper).testBit (2*(n-3201)+1) = true := by
  rw [certifiedWanted, trim_bit _ _ _ (by omega), Nat.testBit_shiftLeft, Bool.and_eq_true,
    decide_eq_true_eq, progression_bit]
  have hpow := Nat.lt_log2_self (n := upper-3200)
  refine ⟨Nat.succ_pos _, n-3201, ?_, Nat.add_sub_cancel _ _⟩
  exact (show n-3201 ≤ upper-3200 by omega).trans_lt hpow

theorem covered (upper : Nat) (qs : List Nat) (hindex : IndexedWeights 1 qs)
    (hcover : ((packed (2*upper+1) qs >>> 6402) &&& certifiedWanted upper) =
      certifiedWanted upper) :
    ∀ n, 3200 < n → n ≤ upper → RepFour 1 (2*n+1) := by
  intro n hlo hhi
  have hbit : ((packed (2*upper+1) qs >>> 6402) &&& certifiedWanted upper).testBit
        (2*(n-3201)+1) = (certifiedWanted upper).testBit (2*(n-3201)+1) :=
    congrArg (fun m : Nat => m.testBit (2*(n-3201)+1)) hcover
  rw [Nat.testBit_and, oddWanted upper n hlo hhi, Bool.and_true, Nat.testBit_shiftRight,
    show 6402 + (2*(n-3201)+1) = 2*n+1 by omega] at hbit
  exact (foldr_sound _ 1 qs hindex).cover _ hbit


def firstValues (i : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => Nat.add (Nat.mul 2 (Rays.weight i)) 1 :: firstValues (i+1) k

lemma values_ok (i k : ℕ) (hi : 2 ≤ i) (hu : i+k ≤ 3826) :
    IndexedWeights i (firstValues i k) := by
  induction k generalizing i with
  | zero => trivial
  | succ k ih =>
    rw [firstValues,IndexedWeights]
    exact ⟨Rays.prime_square3826 i hi (by omega),ih (i+1) (by omega) (by omega)⟩

def startList := 2 :: firstValues 2 399

lemma start_ok : IndexedWeights 1 startList := by
  rw [startList,IndexedWeights]
  exact ⟨Rays.at_table (by decide) (by decide) (by decide +kernel),
    values_ok 2 399 le_rfl (by decide)⟩

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
lemma start_mask :
    ((packed (2*1016421+1) startList >>> 6402) &&& certifiedWanted 1016421) =
      certifiedWanted 1016421 := by decide +kernel

theorem initial : ∀ n, 3200 < n → n ≤ 1016421 → RepFour 1 (2*n+1) :=
  covered 1016421 startList start_ok start_mask

end A389525Pilot

namespace Spectrum

namespace Band2

/- Build the support once. Each cached value comes with a proof of
its defining equation, obtained by reducing the right-hand side. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def doubled : {t : ℕ // t = shifts 1 2 2 89} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def paired : {t : ℕ // t = shifts doubled.val 1 90 271} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def tripled : {t : ℕ // t = shifts paired.val 1 90 271} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

theorem support : Triples tripled.val 2 90 360 :=
  triples_ok doubled.property paired.property tripled.property

lemma base : Window tripled.val 360 1016422 1016422 := by
  intro n hl hu
  omega

set_option maxHeartbeats 1000000 in
lemma until2064998 : Window tripled.val 360 1016422 2064998 :=
  extend base 360 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until3113574 : Window tripled.val 360 1016422 3113574 :=
  extend until2064998 485 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until4162150 : Window tripled.val 360 1016422 4162150 :=
  extend until3113574 607 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until5210726 : Window tripled.val 360 1016422 5210726 :=
  extend until4162150 708 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until6259302 : Window tripled.val 360 1016422 6259302 :=
  extend until5210726 795 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until7307878 : Window tripled.val 360 1016422 7307878 :=
  extend until6259302 872 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until7700001 : Window tripled.val 360 1016422 7700001 :=
  extend until7307878 925 7 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until8748577 : Window tripled.val 360 1016422 8748577 :=
  extend until7700001 968 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until9797153 : Window tripled.val 360 1016422 9797153 :=
  extend until8748577 1031 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until10845729 : Window tripled.val 360 1016422 10845729 :=
  extend until9797153 1089 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until11894305 : Window tripled.val 360 1016422 11894305 :=
  extend until10845729 1146 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until12942881 : Window tripled.val 360 1016422 12942881 :=
  extend until11894305 1198 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until13991457 : Window tripled.val 360 1016422 13991457 :=
  extend until12942881 1247 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until15040033 : Window tripled.val 360 1016422 15040033 :=
  extend until13991457 1297 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until16088609 : Window tripled.val 360 1016422 16088609 :=
  extend until15040033 1342 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until17137185 : Window tripled.val 360 1016422 17137185 :=
  extend until16088609 1387 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until18185761 : Window tripled.val 360 1016422 18185761 :=
  extend until17137185 1430 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until19234337 : Window tripled.val 360 1016422 19234337 :=
  extend until18185761 1471 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until20282913 : Window tripled.val 360 1016422 20282913 :=
  extend until19234337 1508 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until21331489 : Window tripled.val 360 1016422 21331489 :=
  extend until20282913 1551 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until22380065 : Window tripled.val 360 1016422 22380065 :=
  extend until21331489 1588 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until23428641 : Window tripled.val 360 1016422 23428641 :=
  extend until22380065 1625 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until24477217 : Window tripled.val 360 1016422 24477217 :=
  extend until23428641 1661 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until25525793 : Window tripled.val 360 1016422 25525793 :=
  extend until24477217 1696 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until26574369 : Window tripled.val 360 1016422 26574369 :=
  extend until25525793 1732 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until27622945 : Window tripled.val 360 1016422 27622945 :=
  extend until26574369 1765 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until28671521 : Window tripled.val 360 1016422 28671521 :=
  extend until27622945 1797 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until29720097 : Window tripled.val 360 1016422 29720097 :=
  extend until28671521 1830 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until30768673 : Window tripled.val 360 1016422 30768673 :=
  extend until29720097 1862 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until31817249 : Window tripled.val 360 1016422 31817249 :=
  extend until30768673 1891 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until32865825 : Window tripled.val 360 1016422 32865825 :=
  extend until31817249 1924 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until33914401 : Window tripled.val 360 1016422 33914401 :=
  extend until32865825 1953 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until34962977 : Window tripled.val 360 1016422 34962977 :=
  extend until33914401 1983 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until36011553 : Window tripled.val 360 1016422 36011553 :=
  extend until34962977 2011 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until37060129 : Window tripled.val 360 1016422 37060129 :=
  extend until36011553 2041 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until38108705 : Window tripled.val 360 1016422 38108705 :=
  extend until37060129 2070 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until39157281 : Window tripled.val 360 1016422 39157281 :=
  extend until38108705 2096 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until40205857 : Window tripled.val 360 1016422 40205857 :=
  extend until39157281 2123 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until41254433 : Window tripled.val 360 1016422 41254433 :=
  extend until40205857 2149 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until42303009 : Window tripled.val 360 1016422 42303009 :=
  extend until41254433 2177 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until43351585 : Window tripled.val 360 1016422 43351585 :=
  extend until42303009 2203 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until44400161 : Window tripled.val 360 1016422 44400161 :=
  extend until43351585 2229 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until45448737 : Window tripled.val 360 1016422 45448737 :=
  extend until44400161 2255 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until46497313 : Window tripled.val 360 1016422 46497313 :=
  extend until45448737 2281 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until47545889 : Window tripled.val 360 1016422 47545889 :=
  extend until46497313 2305 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until48594465 : Window tripled.val 360 1016422 48594465 :=
  extend until47545889 2330 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until49643041 : Window tripled.val 360 1016422 49643041 :=
  extend until48594465 2354 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until50691617 : Window tripled.val 360 1016422 50691617 :=
  extend until49643041 2378 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until51740193 : Window tripled.val 360 1016422 51740193 :=
  extend until50691617 2401 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until52788769 : Window tripled.val 360 1016422 52788769 :=
  extend until51740193 2425 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until53837345 : Window tripled.val 360 1016422 53837345 :=
  extend until52788769 2449 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until54885921 : Window tripled.val 360 1016422 54885921 :=
  extend until53837345 2472 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until55934497 : Window tripled.val 360 1016422 55934497 :=
  extend until54885921 2494 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until56983073 : Window tripled.val 360 1016422 56983073 :=
  extend until55934497 2517 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until58031649 : Window tripled.val 360 1016422 58031649 :=
  extend until56983073 2540 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until59080225 : Window tripled.val 360 1016422 59080225 :=
  extend until58031649 2562 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until60128801 : Window tripled.val 360 1016422 60128801 :=
  extend until59080225 2584 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until61177377 : Window tripled.val 360 1016422 61177377 :=
  extend until60128801 2605 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until62225953 : Window tripled.val 360 1016422 62225953 :=
  extend until61177377 2627 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until63274529 : Window tripled.val 360 1016422 63274529 :=
  extend until62225953 2647 15 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until64323105 : Window tripled.val 360 1016422 64323105 :=
  extend until63274529 2668 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until65371681 : Window tripled.val 360 1016422 65371681 :=
  extend until64323105 2690 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until66420257 : Window tripled.val 360 1016422 66420257 :=
  extend until65371681 2712 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until67468833 : Window tripled.val 360 1016422 67468833 :=
  extend until66420257 2731 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until68517409 : Window tripled.val 360 1016422 68517409 :=
  extend until67468833 2752 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until69565985 : Window tripled.val 360 1016422 69565985 :=
  extend until68517409 2772 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until70614561 : Window tripled.val 360 1016422 70614561 :=
  extend until69565985 2792 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until71663137 : Window tripled.val 360 1016422 71663137 :=
  extend until70614561 2813 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until72711713 : Window tripled.val 360 1016422 72711713 :=
  extend until71663137 2832 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until73760289 : Window tripled.val 360 1016422 73760289 :=
  extend until72711713 2852 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until74808865 : Window tripled.val 360 1016422 74808865 :=
  extend until73760289 2871 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until75857441 : Window tripled.val 360 1016422 75857441 :=
  extend until74808865 2891 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until76906017 : Window tripled.val 360 1016422 76906017 :=
  extend until75857441 2909 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until77954593 : Window tripled.val 360 1016422 77954593 :=
  extend until76906017 2928 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until79003169 : Window tripled.val 360 1016422 79003169 :=
  extend until77954593 2948 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until80051745 : Window tripled.val 360 1016422 80051745 :=
  extend until79003169 2967 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until81100321 : Window tripled.val 360 1016422 81100321 :=
  extend until80051745 2984 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until82148897 : Window tripled.val 360 1016422 82148897 :=
  extend until81100321 3003 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until83197473 : Window tripled.val 360 1016422 83197473 :=
  extend until82148897 3021 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until84246049 : Window tripled.val 360 1016422 84246049 :=
  extend until83197473 3040 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until85294625 : Window tripled.val 360 1016422 85294625 :=
  extend until84246049 3058 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until86343201 : Window tripled.val 360 1016422 86343201 :=
  extend until85294625 3076 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until87391777 : Window tripled.val 360 1016422 87391777 :=
  extend until86343201 3094 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until88440353 : Window tripled.val 360 1016422 88440353 :=
  extend until87391777 3112 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until89488929 : Window tripled.val 360 1016422 89488929 :=
  extend until88440353 3129 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until90537505 : Window tripled.val 360 1016422 90537505 :=
  extend until89488929 3148 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until91586081 : Window tripled.val 360 1016422 91586081 :=
  extend until90537505 3165 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until92634657 : Window tripled.val 360 1016422 92634657 :=
  extend until91586081 3182 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until93683233 : Window tripled.val 360 1016422 93683233 :=
  extend until92634657 3199 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until94731809 : Window tripled.val 360 1016422 94731809 :=
  extend until93683233 3216 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until95780385 : Window tripled.val 360 1016422 95780385 :=
  extend until94731809 3233 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until96828961 : Window tripled.val 360 1016422 96828961 :=
  extend until95780385 3250 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until97877537 : Window tripled.val 360 1016422 97877537 :=
  extend until96828961 3267 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until98926113 : Window tripled.val 360 1016422 98926113 :=
  extend until97877537 3284 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until99974689 : Window tripled.val 360 1016422 99974689 :=
  extend until98926113 3301 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until101023265 : Window tripled.val 360 1016422 101023265 :=
  extend until99974689 3318 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until102071841 : Window tripled.val 360 1016422 102071841 :=
  extend until101023265 3334 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until103120417 : Window tripled.val 360 1016422 103120417 :=
  extend until102071841 3351 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until104168993 : Window tripled.val 360 1016422 104168993 :=
  extend until103120417 3367 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until105217569 : Window tripled.val 360 1016422 105217569 :=
  extend until104168993 3383 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until106266145 : Window tripled.val 360 1016422 106266145 :=
  extend until105217569 3399 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until107314721 : Window tripled.val 360 1016422 107314721 :=
  extend until106266145 3415 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until108363297 : Window tripled.val 360 1016422 108363297 :=
  extend until107314721 3431 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until109411873 : Window tripled.val 360 1016422 109411873 :=
  extend until108363297 3447 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until110460449 : Window tripled.val 360 1016422 110460449 :=
  extend until109411873 3462 14 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until111509025 : Window tripled.val 360 1016422 111509025 :=
  extend until110460449 3478 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until112557601 : Window tripled.val 360 1016422 112557601 :=
  extend until111509025 3493 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until113606177 : Window tripled.val 360 1016422 113606177 :=
  extend until112557601 3510 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until114654753 : Window tripled.val 360 1016422 114654753 :=
  extend until113606177 3525 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until115703329 : Window tripled.val 360 1016422 115703329 :=
  extend until114654753 3541 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until116751905 : Window tripled.val 360 1016422 116751905 :=
  extend until115703329 3556 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until117800481 : Window tripled.val 360 1016422 117800481 :=
  extend until116751905 3571 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until118849057 : Window tripled.val 360 1016422 118849057 :=
  extend until117800481 3586 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until119897633 : Window tripled.val 360 1016422 119897633 :=
  extend until118849057 3601 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until120946209 : Window tripled.val 360 1016422 120946209 :=
  extend until119897633 3617 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until121994785 : Window tripled.val 360 1016422 121994785 :=
  extend until120946209 3632 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until123043361 : Window tripled.val 360 1016422 123043361 :=
  extend until121994785 3646 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until124091937 : Window tripled.val 360 1016422 124091937 :=
  extend until123043361 3661 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until125140513 : Window tripled.val 360 1016422 125140513 :=
  extend until124091937 3676 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until126189089 : Window tripled.val 360 1016422 126189089 :=
  extend until125140513 3691 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until127237665 : Window tripled.val 360 1016422 127237665 :=
  extend until126189089 3705 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until128286241 : Window tripled.val 360 1016422 128286241 :=
  extend until127237665 3720 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until129334817 : Window tripled.val 360 1016422 129334817 :=
  extend until128286241 3734 13 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until130383393 : Window tripled.val 360 1016422 130383393 :=
  extend until129334817 3749 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until131431969 : Window tripled.val 360 1016422 131431969 :=
  extend until130383393 3764 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until132480545 : Window tripled.val 360 1016422 132480545 :=
  extend until131431969 3778 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until133529121 : Window tripled.val 360 1016422 133529121 :=
  extend until132480545 3792 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until134577697 : Window tripled.val 360 1016422 134577697 :=
  extend until133529121 3807 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until135000001 : Window tripled.val 360 1016422 135000001 :=
  extend until134577697 3818 6 (by decide +kernel)

theorem complete {n : ℕ} (hl : 1016421 < n) (hu : n ≤ 135000000) :
    Represents 2 90 360 n :=
  extract (by decide) support until135000001 hl (Nat.lt_succ_of_le hu)

end Band2

namespace Band91

/- Build the support once. Each cached value comes with a proof of
its defining equation, obtained by reducing the right-hand side. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def doubled : {t : ℕ // t = shifts 1 2 91 85} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def paired : {t : ℕ // t = shifts doubled.val 1 175 256} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def tripled : {t : ℕ // t = shifts paired.val 1 175 256} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

theorem support : Triples tripled.val 91 175 430 :=
  triples_ok doubled.property paired.property tripled.property

lemma base : Window tripled.val 430 7700001 7700001 := by
  intro n hl hu
  omega

set_option maxHeartbeats 1000000 in
lemma until8748577 : Window tripled.val 430 7700001 8748577 :=
  extend base 935 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until9797153 : Window tripled.val 430 7700001 9797153 :=
  extend until8748577 1001 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until10845729 : Window tripled.val 430 7700001 10845729 :=
  extend until9797153 1061 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until11894305 : Window tripled.val 430 7700001 11894305 :=
  extend until10845729 1118 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until12942881 : Window tripled.val 430 7700001 12942881 :=
  extend until11894305 1173 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until13991457 : Window tripled.val 430 7700001 13991457 :=
  extend until12942881 1224 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until15040033 : Window tripled.val 430 7700001 15040033 :=
  extend until13991457 1273 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until16088609 : Window tripled.val 430 7700001 16088609 :=
  extend until15040033 1321 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until17137185 : Window tripled.val 430 7700001 17137185 :=
  extend until16088609 1366 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until18185761 : Window tripled.val 430 7700001 18185761 :=
  extend until17137185 1409 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until19234337 : Window tripled.val 430 7700001 19234337 :=
  extend until18185761 1452 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until20282913 : Window tripled.val 430 7700001 20282913 :=
  extend until19234337 1493 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until21331489 : Window tripled.val 430 7700001 21331489 :=
  extend until20282913 1533 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until22380065 : Window tripled.val 430 7700001 22380065 :=
  extend until21331489 1571 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until23428641 : Window tripled.val 430 7700001 23428641 :=
  extend until22380065 1607 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until24477217 : Window tripled.val 430 7700001 24477217 :=
  extend until23428641 1645 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until25525793 : Window tripled.val 430 7700001 25525793 :=
  extend until24477217 1680 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until26574369 : Window tripled.val 430 7700001 26574369 :=
  extend until25525793 1715 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until27622945 : Window tripled.val 430 7700001 27622945 :=
  extend until26574369 1750 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until28671521 : Window tripled.val 430 7700001 28671521 :=
  extend until27622945 1782 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until29720097 : Window tripled.val 430 7700001 29720097 :=
  extend until28671521 1816 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until30768673 : Window tripled.val 430 7700001 30768673 :=
  extend until29720097 1848 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until31817249 : Window tripled.val 430 7700001 31817249 :=
  extend until30768673 1878 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until32865825 : Window tripled.val 430 7700001 32865825 :=
  extend until31817249 1909 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until33914401 : Window tripled.val 430 7700001 33914401 :=
  extend until32865825 1940 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until34962977 : Window tripled.val 430 7700001 34962977 :=
  extend until33914401 1970 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until36011553 : Window tripled.val 430 7700001 36011553 :=
  extend until34962977 1999 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until37060129 : Window tripled.val 430 7700001 37060129 :=
  extend until36011553 2028 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until38108705 : Window tripled.val 430 7700001 38108705 :=
  extend until37060129 2056 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until39157281 : Window tripled.val 430 7700001 39157281 :=
  extend until38108705 2083 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until40205857 : Window tripled.val 430 7700001 40205857 :=
  extend until39157281 2112 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until41254433 : Window tripled.val 430 7700001 41254433 :=
  extend until40205857 2138 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until42303009 : Window tripled.val 430 7700001 42303009 :=
  extend until41254433 2165 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until43351585 : Window tripled.val 430 7700001 43351585 :=
  extend until42303009 2192 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until44400161 : Window tripled.val 430 7700001 44400161 :=
  extend until43351585 2217 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until45448737 : Window tripled.val 430 7700001 45448737 :=
  extend until44400161 2243 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until46497313 : Window tripled.val 430 7700001 46497313 :=
  extend until45448737 2269 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until47545889 : Window tripled.val 430 7700001 47545889 :=
  extend until46497313 2294 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until48594465 : Window tripled.val 430 7700001 48594465 :=
  extend until47545889 2319 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until49643041 : Window tripled.val 430 7700001 49643041 :=
  extend until48594465 2344 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until50691617 : Window tripled.val 430 7700001 50691617 :=
  extend until49643041 2367 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until51740193 : Window tripled.val 430 7700001 51740193 :=
  extend until50691617 2391 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until52788769 : Window tripled.val 430 7700001 52788769 :=
  extend until51740193 2414 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until53837345 : Window tripled.val 430 7700001 53837345 :=
  extend until52788769 2439 8 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until54885921 : Window tripled.val 430 7700001 54885921 :=
  extend until53837345 2461 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until55934497 : Window tripled.val 430 7700001 55934497 :=
  extend until54885921 2484 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until56983073 : Window tripled.val 430 7700001 56983073 :=
  extend until55934497 2506 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until58031649 : Window tripled.val 430 7700001 58031649 :=
  extend until56983073 2530 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until59080225 : Window tripled.val 430 7700001 59080225 :=
  extend until58031649 2552 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until60128801 : Window tripled.val 430 7700001 60128801 :=
  extend until59080225 2574 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until61177377 : Window tripled.val 430 7700001 61177377 :=
  extend until60128801 2595 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until62225953 : Window tripled.val 430 7700001 62225953 :=
  extend until61177377 2617 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until63274529 : Window tripled.val 430 7700001 63274529 :=
  extend until62225953 2639 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until64323105 : Window tripled.val 430 7700001 64323105 :=
  extend until63274529 2660 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until65371681 : Window tripled.val 430 7700001 65371681 :=
  extend until64323105 2681 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until66420257 : Window tripled.val 430 7700001 66420257 :=
  extend until65371681 2701 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until67468833 : Window tripled.val 430 7700001 67468833 :=
  extend until66420257 2722 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until68517409 : Window tripled.val 430 7700001 68517409 :=
  extend until67468833 2742 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until69565985 : Window tripled.val 430 7700001 69565985 :=
  extend until68517409 2762 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until70614561 : Window tripled.val 430 7700001 70614561 :=
  extend until69565985 2783 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until71663137 : Window tripled.val 430 7700001 71663137 :=
  extend until70614561 2803 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until72711713 : Window tripled.val 430 7700001 72711713 :=
  extend until71663137 2822 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until73760289 : Window tripled.val 430 7700001 73760289 :=
  extend until72711713 2843 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until74808865 : Window tripled.val 430 7700001 74808865 :=
  extend until73760289 2862 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until75857441 : Window tripled.val 430 7700001 75857441 :=
  extend until74808865 2882 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until76906017 : Window tripled.val 430 7700001 76906017 :=
  extend until75857441 2900 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until77954593 : Window tripled.val 430 7700001 77954593 :=
  extend until76906017 2920 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until79003169 : Window tripled.val 430 7700001 79003169 :=
  extend until77954593 2939 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until80051745 : Window tripled.val 430 7700001 80051745 :=
  extend until79003169 2958 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until81100321 : Window tripled.val 430 7700001 81100321 :=
  extend until80051745 2976 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until82148897 : Window tripled.val 430 7700001 82148897 :=
  extend until81100321 2994 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until83197473 : Window tripled.val 430 7700001 83197473 :=
  extend until82148897 3013 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until84246049 : Window tripled.val 430 7700001 84246049 :=
  extend until83197473 3032 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until85294625 : Window tripled.val 430 7700001 85294625 :=
  extend until84246049 3049 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until86343201 : Window tripled.val 430 7700001 86343201 :=
  extend until85294625 3068 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until87391777 : Window tripled.val 430 7700001 87391777 :=
  extend until86343201 3085 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until88440353 : Window tripled.val 430 7700001 88440353 :=
  extend until87391777 3104 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until89488929 : Window tripled.val 430 7700001 89488929 :=
  extend until88440353 3121 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until90537505 : Window tripled.val 430 7700001 90537505 :=
  extend until89488929 3139 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until91586081 : Window tripled.val 430 7700001 91586081 :=
  extend until90537505 3157 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until92634657 : Window tripled.val 430 7700001 92634657 :=
  extend until91586081 3174 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until93683233 : Window tripled.val 430 7700001 93683233 :=
  extend until92634657 3191 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until94731809 : Window tripled.val 430 7700001 94731809 :=
  extend until93683233 3209 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until95780385 : Window tripled.val 430 7700001 95780385 :=
  extend until94731809 3226 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until96828961 : Window tripled.val 430 7700001 96828961 :=
  extend until95780385 3243 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until97877537 : Window tripled.val 430 7700001 97877537 :=
  extend until96828961 3259 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until98926113 : Window tripled.val 430 7700001 98926113 :=
  extend until97877537 3274 12 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until99974689 : Window tripled.val 430 7700001 99974689 :=
  extend until98926113 3293 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until101023265 : Window tripled.val 430 7700001 101023265 :=
  extend until99974689 3310 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until102071841 : Window tripled.val 430 7700001 102071841 :=
  extend until101023265 3326 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until103120417 : Window tripled.val 430 7700001 103120417 :=
  extend until102071841 3342 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until104168993 : Window tripled.val 430 7700001 104168993 :=
  extend until103120417 3359 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until105217569 : Window tripled.val 430 7700001 105217569 :=
  extend until104168993 3375 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until106266145 : Window tripled.val 430 7700001 106266145 :=
  extend until105217569 3391 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until107314721 : Window tripled.val 430 7700001 107314721 :=
  extend until106266145 3407 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until108363297 : Window tripled.val 430 7700001 108363297 :=
  extend until107314721 3423 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until109411873 : Window tripled.val 430 7700001 109411873 :=
  extend until108363297 3438 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until110460449 : Window tripled.val 430 7700001 110460449 :=
  extend until109411873 3455 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until111509025 : Window tripled.val 430 7700001 111509025 :=
  extend until110460449 3470 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until112557601 : Window tripled.val 430 7700001 112557601 :=
  extend until111509025 3487 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until113606177 : Window tripled.val 430 7700001 113606177 :=
  extend until112557601 3501 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until114654753 : Window tripled.val 430 7700001 114654753 :=
  extend until113606177 3517 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until115703329 : Window tripled.val 430 7700001 115703329 :=
  extend until114654753 3533 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until116751905 : Window tripled.val 430 7700001 116751905 :=
  extend until115703329 3547 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until117800481 : Window tripled.val 430 7700001 117800481 :=
  extend until116751905 3564 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until118849057 : Window tripled.val 430 7700001 118849057 :=
  extend until117800481 3579 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until119897633 : Window tripled.val 430 7700001 119897633 :=
  extend until118849057 3594 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until120946209 : Window tripled.val 430 7700001 120946209 :=
  extend until119897633 3608 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until121994785 : Window tripled.val 430 7700001 121994785 :=
  extend until120946209 3624 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until123043361 : Window tripled.val 430 7700001 123043361 :=
  extend until121994785 3639 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until124091937 : Window tripled.val 430 7700001 124091937 :=
  extend until123043361 3653 11 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until125140513 : Window tripled.val 430 7700001 125140513 :=
  extend until124091937 3669 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until126189089 : Window tripled.val 430 7700001 126189089 :=
  extend until125140513 3684 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until127237665 : Window tripled.val 430 7700001 127237665 :=
  extend until126189089 3698 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until128286241 : Window tripled.val 430 7700001 128286241 :=
  extend until127237665 3712 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until129334817 : Window tripled.val 430 7700001 129334817 :=
  extend until128286241 3728 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until130383393 : Window tripled.val 430 7700001 130383393 :=
  extend until129334817 3741 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until131431969 : Window tripled.val 430 7700001 131431969 :=
  extend until130383393 3756 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until132480545 : Window tripled.val 430 7700001 132480545 :=
  extend until131431969 3770 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until133529121 : Window tripled.val 430 7700001 133529121 :=
  extend until132480545 3785 9 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until134577697 : Window tripled.val 430 7700001 134577697 :=
  extend until133529121 3798 10 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until135000001 : Window tripled.val 430 7700001 135000001 :=
  extend until134577697 3810 8 (by decide +kernel)

theorem complete {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 135000000) :
    Represents 91 175 430 n :=
  extract (by decide) support until135000001 hl (Nat.lt_succ_of_le hu)

end Band91

namespace Band176

/- Build the support once. Each cached value comes with a proof of
its defining equation, obtained by reducing the right-hand side. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def doubled : {t : ℕ // t = shifts 1 2 176 85} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def paired : {t : ℕ // t = shifts doubled.val 1 260 231} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def tripled : {t : ℕ // t = shifts paired.val 1 260 231} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

theorem support : Triples tripled.val 176 260 490 :=
  triples_ok doubled.property paired.property tripled.property

lemma base : Window tripled.val 490 7700001 7700001 := by
  intro n hl hu
  omega

set_option maxHeartbeats 1000000 in
lemma until8748577 : Window tripled.val 490 7700001 8748577 :=
  extend base 883 26 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until9797153 : Window tripled.val 490 7700001 9797153 :=
  extend until8748577 954 24 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until10845729 : Window tripled.val 490 7700001 10845729 :=
  extend until9797153 1014 24 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until11894305 : Window tripled.val 490 7700001 11894305 :=
  extend until10845729 1074 26 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until12942881 : Window tripled.val 490 7700001 12942881 :=
  extend until11894305 1133 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until13991457 : Window tripled.val 490 7700001 13991457 :=
  extend until12942881 1183 25 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until15040033 : Window tripled.val 490 7700001 15040033 :=
  extend until13991457 1235 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until16088609 : Window tripled.val 490 7700001 16088609 :=
  extend until15040033 1285 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until17137185 : Window tripled.val 490 7700001 17137185 :=
  extend until16088609 1327 26 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until18185761 : Window tripled.val 490 7700001 18185761 :=
  extend until17137185 1376 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until19234337 : Window tripled.val 490 7700001 19234337 :=
  extend until18185761 1417 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until20282913 : Window tripled.val 490 7700001 20282913 :=
  extend until19234337 1459 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until21331489 : Window tripled.val 490 7700001 21331489 :=
  extend until20282913 1496 26 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until22380065 : Window tripled.val 490 7700001 22380065 :=
  extend until21331489 1539 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until23428641 : Window tripled.val 490 7700001 23428641 :=
  extend until22380065 1576 24 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until24477217 : Window tripled.val 490 7700001 24477217 :=
  extend until23428641 1614 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until25525793 : Window tripled.val 490 7700001 25525793 :=
  extend until24477217 1649 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until26574369 : Window tripled.val 490 7700001 26574369 :=
  extend until25525793 1684 24 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until27622945 : Window tripled.val 490 7700001 27622945 :=
  extend until26574369 1722 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until28671521 : Window tripled.val 490 7700001 28671521 :=
  extend until27622945 1750 27 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until29720097 : Window tripled.val 490 7700001 29720097 :=
  extend until28671521 1786 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until30768673 : Window tripled.val 490 7700001 30768673 :=
  extend until29720097 1820 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until31817249 : Window tripled.val 490 7700001 31817249 :=
  extend until30768673 1851 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until32865825 : Window tripled.val 490 7700001 32865825 :=
  extend until31817249 1882 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until33914401 : Window tripled.val 490 7700001 33914401 :=
  extend until32865825 1913 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until34962977 : Window tripled.val 490 7700001 34962977 :=
  extend until33914401 1943 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until36011553 : Window tripled.val 490 7700001 36011553 :=
  extend until34962977 1973 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until37060129 : Window tripled.val 490 7700001 37060129 :=
  extend until36011553 2001 25 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until38108705 : Window tripled.val 490 7700001 38108705 :=
  extend until37060129 2031 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until39157281 : Window tripled.val 490 7700001 39157281 :=
  extend until38108705 2059 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until40205857 : Window tripled.val 490 7700001 40205857 :=
  extend until39157281 2085 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until41254433 : Window tripled.val 490 7700001 41254433 :=
  extend until40205857 2113 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until42303009 : Window tripled.val 490 7700001 42303009 :=
  extend until41254433 2140 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until43351585 : Window tripled.val 490 7700001 43351585 :=
  extend until42303009 2168 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until44400161 : Window tripled.val 490 7700001 44400161 :=
  extend until43351585 2192 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until45448737 : Window tripled.val 490 7700001 45448737 :=
  extend until44400161 2219 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until46497313 : Window tripled.val 490 7700001 46497313 :=
  extend until45448737 2245 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until47545889 : Window tripled.val 490 7700001 47545889 :=
  extend until46497313 2269 23 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until48594465 : Window tripled.val 490 7700001 48594465 :=
  extend until47545889 2295 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until49643041 : Window tripled.val 490 7700001 49643041 :=
  extend until48594465 2318 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until50691617 : Window tripled.val 490 7700001 50691617 :=
  extend until49643041 2345 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until51740193 : Window tripled.val 490 7700001 51740193 :=
  extend until50691617 2368 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until52788769 : Window tripled.val 490 7700001 52788769 :=
  extend until51740193 2393 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until53837345 : Window tripled.val 490 7700001 53837345 :=
  extend until52788769 2416 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until54885921 : Window tripled.val 490 7700001 54885921 :=
  extend until53837345 2441 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until55934497 : Window tripled.val 490 7700001 55934497 :=
  extend until54885921 2464 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until56983073 : Window tripled.val 490 7700001 56983073 :=
  extend until55934497 2485 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until58031649 : Window tripled.val 490 7700001 58031649 :=
  extend until56983073 2507 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until59080225 : Window tripled.val 490 7700001 59080225 :=
  extend until58031649 2530 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until60128801 : Window tripled.val 490 7700001 60128801 :=
  extend until59080225 2552 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until61177377 : Window tripled.val 490 7700001 61177377 :=
  extend until60128801 2573 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until62225953 : Window tripled.val 490 7700001 62225953 :=
  extend until61177377 2596 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until63274529 : Window tripled.val 490 7700001 63274529 :=
  extend until62225953 2619 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until64323105 : Window tripled.val 490 7700001 64323105 :=
  extend until63274529 2638 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until65371681 : Window tripled.val 490 7700001 65371681 :=
  extend until64323105 2660 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until66420257 : Window tripled.val 490 7700001 66420257 :=
  extend until65371681 2680 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until67468833 : Window tripled.val 490 7700001 67468833 :=
  extend until66420257 2703 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until68517409 : Window tripled.val 490 7700001 68517409 :=
  extend until67468833 2722 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until69565985 : Window tripled.val 490 7700001 69565985 :=
  extend until68517409 2743 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until70614561 : Window tripled.val 490 7700001 70614561 :=
  extend until69565985 2763 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until71663137 : Window tripled.val 490 7700001 71663137 :=
  extend until70614561 2783 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until72711713 : Window tripled.val 490 7700001 72711713 :=
  extend until71663137 2804 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until73760289 : Window tripled.val 490 7700001 73760289 :=
  extend until72711713 2824 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until74808865 : Window tripled.val 490 7700001 74808865 :=
  extend until73760289 2844 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until75857441 : Window tripled.val 490 7700001 75857441 :=
  extend until74808865 2863 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until76906017 : Window tripled.val 490 7700001 76906017 :=
  extend until75857441 2879 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until77954593 : Window tripled.val 490 7700001 77954593 :=
  extend until76906017 2900 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until79003169 : Window tripled.val 490 7700001 79003169 :=
  extend until77954593 2920 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until80051745 : Window tripled.val 490 7700001 80051745 :=
  extend until79003169 2938 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until81100321 : Window tripled.val 490 7700001 81100321 :=
  extend until80051745 2957 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until82148897 : Window tripled.val 490 7700001 82148897 :=
  extend until81100321 2977 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until83197473 : Window tripled.val 490 7700001 83197473 :=
  extend until82148897 2992 22 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until84246049 : Window tripled.val 490 7700001 84246049 :=
  extend until83197473 3010 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until85294625 : Window tripled.val 490 7700001 85294625 :=
  extend until84246049 3031 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until86343201 : Window tripled.val 490 7700001 86343201 :=
  extend until85294625 3049 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until87391777 : Window tripled.val 490 7700001 87391777 :=
  extend until86343201 3066 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until88440353 : Window tripled.val 490 7700001 88440353 :=
  extend until87391777 3084 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until89488929 : Window tripled.val 490 7700001 89488929 :=
  extend until88440353 3102 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until90537505 : Window tripled.val 490 7700001 90537505 :=
  extend until89488929 3122 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until91586081 : Window tripled.val 490 7700001 91586081 :=
  extend until90537505 3138 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until92634657 : Window tripled.val 490 7700001 92634657 :=
  extend until91586081 3157 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until93683233 : Window tripled.val 490 7700001 93683233 :=
  extend until92634657 3174 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until94731809 : Window tripled.val 490 7700001 94731809 :=
  extend until93683233 3192 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until95780385 : Window tripled.val 490 7700001 95780385 :=
  extend until94731809 3206 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until96828961 : Window tripled.val 490 7700001 96828961 :=
  extend until95780385 3225 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until97877537 : Window tripled.val 490 7700001 97877537 :=
  extend until96828961 3241 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until98926113 : Window tripled.val 490 7700001 98926113 :=
  extend until97877537 3260 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until99974689 : Window tripled.val 490 7700001 99974689 :=
  extend until98926113 3276 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until101023265 : Window tripled.val 490 7700001 101023265 :=
  extend until99974689 3293 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until102071841 : Window tripled.val 490 7700001 102071841 :=
  extend until101023265 3310 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until103120417 : Window tripled.val 490 7700001 103120417 :=
  extend until102071841 3324 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until104168993 : Window tripled.val 490 7700001 104168993 :=
  extend until103120417 3341 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until105217569 : Window tripled.val 490 7700001 105217569 :=
  extend until104168993 3356 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until106266145 : Window tripled.val 490 7700001 106266145 :=
  extend until105217569 3374 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until107314721 : Window tripled.val 490 7700001 107314721 :=
  extend until106266145 3391 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until108363297 : Window tripled.val 490 7700001 108363297 :=
  extend until107314721 3408 16 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until109411873 : Window tripled.val 490 7700001 109411873 :=
  extend until108363297 3422 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until110460449 : Window tripled.val 490 7700001 110460449 :=
  extend until109411873 3439 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until111509025 : Window tripled.val 490 7700001 111509025 :=
  extend until110460449 3454 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until112557601 : Window tripled.val 490 7700001 112557601 :=
  extend until111509025 3471 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until113606177 : Window tripled.val 490 7700001 113606177 :=
  extend until112557601 3485 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until114654753 : Window tripled.val 490 7700001 114654753 :=
  extend until113606177 3501 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until115703329 : Window tripled.val 490 7700001 115703329 :=
  extend until114654753 3517 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until116751905 : Window tripled.val 490 7700001 116751905 :=
  extend until115703329 3533 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until117800481 : Window tripled.val 490 7700001 117800481 :=
  extend until116751905 3547 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until118849057 : Window tripled.val 490 7700001 118849057 :=
  extend until117800481 3562 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until119897633 : Window tripled.val 490 7700001 119897633 :=
  extend until118849057 3576 20 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until120946209 : Window tripled.val 490 7700001 120946209 :=
  extend until119897633 3594 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until121994785 : Window tripled.val 490 7700001 121994785 :=
  extend until120946209 3608 19 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until123043361 : Window tripled.val 490 7700001 123043361 :=
  extend until121994785 3623 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until124091937 : Window tripled.val 490 7700001 124091937 :=
  extend until123043361 3638 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until125140513 : Window tripled.val 490 7700001 125140513 :=
  extend until124091937 3653 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until126189089 : Window tripled.val 490 7700001 126189089 :=
  extend until125140513 3668 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until127237665 : Window tripled.val 490 7700001 127237665 :=
  extend until126189089 3683 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until128286241 : Window tripled.val 490 7700001 128286241 :=
  extend until127237665 3697 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until129334817 : Window tripled.val 490 7700001 129334817 :=
  extend until128286241 3710 21 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until130383393 : Window tripled.val 490 7700001 130383393 :=
  extend until129334817 3726 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until131431969 : Window tripled.val 490 7700001 131431969 :=
  extend until130383393 3741 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until132480545 : Window tripled.val 490 7700001 132480545 :=
  extend until131431969 3755 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until133529121 : Window tripled.val 490 7700001 133529121 :=
  extend until132480545 3769 18 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until134577697 : Window tripled.val 490 7700001 134577697 :=
  extend until133529121 3784 17 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until135000001 : Window tripled.val 490 7700001 135000001 :=
  extend until134577697 3796 14 (by decide +kernel)

theorem complete {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 135000000) :
    Represents 176 260 490 n :=
  extract (by decide) support until135000001 hl (Nat.lt_succ_of_le hu)

end Band176

namespace Band261

/- Build the support once. Each cached value comes with a proof of
its defining equation, obtained by reducing the right-hand side. -/

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def doubled : {t : ℕ // t = shifts 1 2 261 80} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def paired : {t : ℕ // t = shifts doubled.val 1 340 221} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
def tripled : {t : ℕ // t = shifts paired.val 1 340 221} := by
  refine ⟨?_,?_⟩
  case refine_2 => conv_rhs => whnf

theorem support : Triples tripled.val 261 340 560 :=
  triples_ok doubled.property paired.property tripled.property

lemma base : Window tripled.val 560 7700001 7700001 := by
  intro n hl hu
  omega

set_option maxHeartbeats 1000000 in
lemma until8748577 : Window tripled.val 560 7700001 8748577 :=
  extend base 785 69 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until9797153 : Window tripled.val 560 7700001 9797153 :=
  extend until8748577 859 67 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until10845729 : Window tripled.val 560 7700001 10845729 :=
  extend until9797153 933 60 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until11894305 : Window tripled.val 560 7700001 11894305 :=
  extend until10845729 996 60 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until12942881 : Window tripled.val 560 7700001 12942881 :=
  extend until11894305 1057 59 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until13991457 : Window tripled.val 560 7700001 13991457 :=
  extend until12942881 1110 58 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until15040033 : Window tripled.val 560 7700001 15040033 :=
  extend until13991457 1164 57 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until16088609 : Window tripled.val 560 7700001 16088609 :=
  extend until15040033 1217 55 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until17137185 : Window tripled.val 560 7700001 17137185 :=
  extend until16088609 1266 52 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until18185761 : Window tripled.val 560 7700001 18185761 :=
  extend until17137185 1314 50 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until19234337 : Window tripled.val 560 7700001 19234337 :=
  extend until18185761 1361 47 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until20282913 : Window tripled.val 560 7700001 20282913 :=
  extend until19234337 1402 49 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until21331489 : Window tripled.val 560 7700001 21331489 :=
  extend until20282913 1446 46 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until22380065 : Window tripled.val 560 7700001 22380065 :=
  extend until21331489 1485 47 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until23428641 : Window tripled.val 560 7700001 23428641 :=
  extend until22380065 1521 53 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until24477217 : Window tripled.val 560 7700001 24477217 :=
  extend until23428641 1563 46 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until25525793 : Window tripled.val 560 7700001 25525793 :=
  extend until24477217 1600 46 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until26574369 : Window tripled.val 560 7700001 26574369 :=
  extend until25525793 1636 45 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until27622945 : Window tripled.val 560 7700001 27622945 :=
  extend until26574369 1672 46 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until28671521 : Window tripled.val 560 7700001 28671521 :=
  extend until27622945 1707 45 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until29720097 : Window tripled.val 560 7700001 29720097 :=
  extend until28671521 1741 43 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until30768673 : Window tripled.val 560 7700001 30768673 :=
  extend until29720097 1776 43 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until31817249 : Window tripled.val 560 7700001 31817249 :=
  extend until30768673 1808 42 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until32865825 : Window tripled.val 560 7700001 32865825 :=
  extend until31817249 1840 42 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until33914401 : Window tripled.val 560 7700001 33914401 :=
  extend until32865825 1871 41 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until34962977 : Window tripled.val 560 7700001 34962977 :=
  extend until33914401 1900 42 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until36011553 : Window tripled.val 560 7700001 36011553 :=
  extend until34962977 1928 46 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until37060129 : Window tripled.val 560 7700001 37060129 :=
  extend until36011553 1962 39 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until38108705 : Window tripled.val 560 7700001 38108705 :=
  extend until37060129 1989 42 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until39157281 : Window tripled.val 560 7700001 39157281 :=
  extend until38108705 2019 41 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until40205857 : Window tripled.val 560 7700001 40205857 :=
  extend until39157281 2049 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until41254433 : Window tripled.val 560 7700001 41254433 :=
  extend until40205857 2077 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until42303009 : Window tripled.val 560 7700001 42303009 :=
  extend until41254433 2105 39 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until43351585 : Window tripled.val 560 7700001 43351585 :=
  extend until42303009 2130 40 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until44400161 : Window tripled.val 560 7700001 44400161 :=
  extend until43351585 2158 37 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until45448737 : Window tripled.val 560 7700001 45448737 :=
  extend until44400161 2181 40 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until46497313 : Window tripled.val 560 7700001 46497313 :=
  extend until45448737 2209 39 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until47545889 : Window tripled.val 560 7700001 47545889 :=
  extend until46497313 2235 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until48594465 : Window tripled.val 560 7700001 48594465 :=
  extend until47545889 2261 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until49643041 : Window tripled.val 560 7700001 49643041 :=
  extend until48594465 2285 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until50691617 : Window tripled.val 560 7700001 50691617 :=
  extend until49643041 2311 37 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until51740193 : Window tripled.val 560 7700001 51740193 :=
  extend until50691617 2336 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until52788769 : Window tripled.val 560 7700001 52788769 :=
  extend until51740193 2359 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until53837345 : Window tripled.val 560 7700001 53837345 :=
  extend until52788769 2382 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until54885921 : Window tripled.val 560 7700001 54885921 :=
  extend until53837345 2406 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until55934497 : Window tripled.val 560 7700001 55934497 :=
  extend until54885921 2425 41 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until56983073 : Window tripled.val 560 7700001 56983073 :=
  extend until55934497 2452 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until58031649 : Window tripled.val 560 7700001 58031649 :=
  extend until56983073 2477 34 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until59080225 : Window tripled.val 560 7700001 59080225 :=
  extend until58031649 2500 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until60128801 : Window tripled.val 560 7700001 60128801 :=
  extend until59080225 2523 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until61177377 : Window tripled.val 560 7700001 61177377 :=
  extend until60128801 2542 37 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until62225953 : Window tripled.val 560 7700001 62225953 :=
  extend until61177377 2562 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until63274529 : Window tripled.val 560 7700001 63274529 :=
  extend until62225953 2587 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until64323105 : Window tripled.val 560 7700001 64323105 :=
  extend until63274529 2608 34 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until65371681 : Window tripled.val 560 7700001 65371681 :=
  extend until64323105 2631 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until66420257 : Window tripled.val 560 7700001 66420257 :=
  extend until65371681 2649 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until67468833 : Window tripled.val 560 7700001 67468833 :=
  extend until66420257 2671 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until68517409 : Window tripled.val 560 7700001 68517409 :=
  extend until67468833 2692 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until69565985 : Window tripled.val 560 7700001 69565985 :=
  extend until68517409 2714 34 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until70614561 : Window tripled.val 560 7700001 70614561 :=
  extend until69565985 2732 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until71663137 : Window tripled.val 560 7700001 71663137 :=
  extend until70614561 2753 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until72711713 : Window tripled.val 560 7700001 72711713 :=
  extend until71663137 2774 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until73760289 : Window tripled.val 560 7700001 73760289 :=
  extend until72711713 2795 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until74808865 : Window tripled.val 560 7700001 74808865 :=
  extend until73760289 2814 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until75857441 : Window tripled.val 560 7700001 75857441 :=
  extend until74808865 2832 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until76906017 : Window tripled.val 560 7700001 76906017 :=
  extend until75857441 2854 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until77954593 : Window tripled.val 560 7700001 77954593 :=
  extend until76906017 2875 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until79003169 : Window tripled.val 560 7700001 79003169 :=
  extend until77954593 2893 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until80051745 : Window tripled.val 560 7700001 80051745 :=
  extend until79003169 2910 35 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until81100321 : Window tripled.val 560 7700001 81100321 :=
  extend until80051745 2931 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until82148897 : Window tripled.val 560 7700001 82148897 :=
  extend until81100321 2950 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until83197473 : Window tripled.val 560 7700001 83197473 :=
  extend until82148897 2965 36 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until84246049 : Window tripled.val 560 7700001 84246049 :=
  extend until83197473 2986 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until85294625 : Window tripled.val 560 7700001 85294625 :=
  extend until84246049 3006 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until86343201 : Window tripled.val 560 7700001 86343201 :=
  extend until85294625 3019 38 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until87391777 : Window tripled.val 560 7700001 87391777 :=
  extend until86343201 3042 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until88440353 : Window tripled.val 560 7700001 88440353 :=
  extend until87391777 3060 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until89488929 : Window tripled.val 560 7700001 89488929 :=
  extend until88440353 3078 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until90537505 : Window tripled.val 560 7700001 90537505 :=
  extend until89488929 3094 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until91586081 : Window tripled.val 560 7700001 91586081 :=
  extend until90537505 3114 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until92634657 : Window tripled.val 560 7700001 92634657 :=
  extend until91586081 3130 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until93683233 : Window tripled.val 560 7700001 93683233 :=
  extend until92634657 3148 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until94731809 : Window tripled.val 560 7700001 94731809 :=
  extend until93683233 3166 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until95780385 : Window tripled.val 560 7700001 95780385 :=
  extend until94731809 3183 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until96828961 : Window tripled.val 560 7700001 96828961 :=
  extend until95780385 3197 34 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until97877537 : Window tripled.val 560 7700001 97877537 :=
  extend until96828961 3216 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until98926113 : Window tripled.val 560 7700001 98926113 :=
  extend until97877537 3233 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until99974689 : Window tripled.val 560 7700001 99974689 :=
  extend until98926113 3252 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until101023265 : Window tripled.val 560 7700001 101023265 :=
  extend until99974689 3267 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until102071841 : Window tripled.val 560 7700001 102071841 :=
  extend until101023265 3285 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until103120417 : Window tripled.val 560 7700001 103120417 :=
  extend until102071841 3300 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until104168993 : Window tripled.val 560 7700001 104168993 :=
  extend until103120417 3317 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until105217569 : Window tripled.val 560 7700001 105217569 :=
  extend until104168993 3336 29 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until106266145 : Window tripled.val 560 7700001 106266145 :=
  extend until105217569 3351 29 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until107314721 : Window tripled.val 560 7700001 107314721 :=
  extend until106266145 3367 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until108363297 : Window tripled.val 560 7700001 108363297 :=
  extend until107314721 3383 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until109411873 : Window tripled.val 560 7700001 109411873 :=
  extend until108363297 3398 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until110460449 : Window tripled.val 560 7700001 110460449 :=
  extend until109411873 3412 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until111509025 : Window tripled.val 560 7700001 111509025 :=
  extend until110460449 3432 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until112557601 : Window tripled.val 560 7700001 112557601 :=
  extend until111509025 3446 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until113606177 : Window tripled.val 560 7700001 113606177 :=
  extend until112557601 3462 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until114654753 : Window tripled.val 560 7700001 114654753 :=
  extend until113606177 3478 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until115703329 : Window tripled.val 560 7700001 115703329 :=
  extend until114654753 3492 33 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until116751905 : Window tripled.val 560 7700001 116751905 :=
  extend until115703329 3509 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until117800481 : Window tripled.val 560 7700001 117800481 :=
  extend until116751905 3525 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until118849057 : Window tripled.val 560 7700001 118849057 :=
  extend until117800481 3538 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until119897633 : Window tripled.val 560 7700001 119897633 :=
  extend until118849057 3557 28 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until120946209 : Window tripled.val 560 7700001 120946209 :=
  extend until119897633 3572 27 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until121994785 : Window tripled.val 560 7700001 121994785 :=
  extend until120946209 3585 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until123043361 : Window tripled.val 560 7700001 123043361 :=
  extend until121994785 3601 29 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until124091937 : Window tripled.val 560 7700001 124091937 :=
  extend until123043361 3616 30 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until125140513 : Window tripled.val 560 7700001 125140513 :=
  extend until124091937 3627 34 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until126189089 : Window tripled.val 560 7700001 126189089 :=
  extend until125140513 3647 28 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until127237665 : Window tripled.val 560 7700001 127237665 :=
  extend until126189089 3661 29 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until128286241 : Window tripled.val 560 7700001 128286241 :=
  extend until127237665 3675 29 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until129334817 : Window tripled.val 560 7700001 129334817 :=
  extend until128286241 3689 32 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until130383393 : Window tripled.val 560 7700001 130383393 :=
  extend until129334817 3703 31 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until131431969 : Window tripled.val 560 7700001 131431969 :=
  extend until130383393 3720 28 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until132480545 : Window tripled.val 560 7700001 132480545 :=
  extend until131431969 3735 28 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until133529121 : Window tripled.val 560 7700001 133529121 :=
  extend until132480545 3748 29 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until134577697 : Window tripled.val 560 7700001 134577697 :=
  extend until133529121 3763 28 (by decide +kernel)

set_option maxHeartbeats 1000000 in
lemma until135000001 : Window tripled.val 560 7700001 135000001 :=
  extend until134577697 3774 27 (by decide +kernel)

theorem complete {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 135000000) :
    Represents 261 340 560 n :=
  extract (by decide) support until135000001 hl (Nat.lt_succ_of_le hu)

end Band261


open OMA.S_oeis_a389525

def DoubledAt (n m : ℕ) : Prop :=
  ∃ i j k : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
    2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2)

lemma lower {a b c n : ℕ} (ha : 1 ≤ a) (h : Represents a b c n) :
    ∃ m, a ≤ m ∧ m ≤ b ∧ DoubledAt n m := by
  obtain ⟨i,j,k,m,hm,hm',hk,hk',hj,hi,_,he⟩ := h
  exact ⟨m,hm,hm',i,j,k,ha.trans hm,hm'.trans hk,hk',hj.trans hi,he⟩

/-- Four disjoint ranges for the doubled index give four distinct
ordered tuples, including when some of the middle indices coincide. -/
theorem four {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 135000000) :
    ∃ r s t u, r < s ∧ s < t ∧ t < u ∧
      DoubledAt n r ∧ DoubledAt n s ∧ DoubledAt n t ∧ DoubledAt n u := by
  obtain ⟨r,_,hr,fr⟩ := lower (by decide) (Band2.complete (by omega) hu)
  obtain ⟨s,hs,hs',fs⟩ := lower (by decide) (Band91.complete hl hu)
  obtain ⟨t,ht,ht',ft⟩ := lower (by decide) (Band176.complete hl hu)
  obtain ⟨u,hu',_,fu⟩ := lower (by decide) (Band261.complete hl hu)
  exact ⟨r,s,t,u,by omega,by omega,by omega,fr,fs,ft,fu⟩

/-- A single bounded form of Sun's conjecture, with the order from
the sequence definition and primes numbered from one. -/
theorem through135Million {n : ℕ} (hl : 3200 < n) (hu : n ≤ 135000000) :
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2*n+1 = prime (i^2) + prime (j^2) + prime (k^2) + 2*prime (m^2) := by
  by_cases h : n ≤ 1016421
  · exact A389525Pilot.initial n hl h
  obtain ⟨m,_,_,i,j,k,hm,hk,hj,hi,he⟩ :=
    lower (by decide) (Band2.complete (by omega) hu)
  exact ⟨i,j,k,m,hm,hk,hj,hi,he⟩

end Spectrum

theorem OMA.solution : OMA.R_oeis_a389525_R1_H2_R1_H1_R1.H1 := by
  intro n hl hu _
  obtain ⟨m,_,_,_,_,_,_,h,_⟩ := Spectrum.four hl (by omega)
  obtain ⟨i,j,k,hm,hk,hj,hi,he⟩ := h
  exact ⟨i,j,k,m,hm,hk,hj,hi,he⟩
