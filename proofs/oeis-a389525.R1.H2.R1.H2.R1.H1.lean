import OMAReductions.R_oeis_a389525_R1_H2_R1_H2_R1

-- Step oeis-a389525.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a389525.R1.H2.R1.H2.R1
-- Credit: @Cameron-Lyons
-- H1 := ∀ n : ℕ, 7700000 < n → n ≤ 7701000 → n % 4 = 1 →     ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧       2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

-- Source: Zhi-Wei Sun, https://oeis.org/A389525
-- Source: https://lefttosolve.com/r/146391
-- The rank certificates use a smaller version of my sieve from
-- https://lefttosolve.com/r/145900 and https://lefttosolve.com/r/145033.
-- Thanks to @grp06 for the descending pass in A389525Pilot and
-- @divmxnd0x for the original statement.

/-!
# The least possible uniform bound on the largest square index

Let q(i) be the prime of rank i², with q(1) = 2. For every integer
n in (7700000,7701000], consider the ordered solutions

    2n+1 = q(i) + q(j) + q(k) + 2q(m),    1 ≤ m ≤ k ≤ j ≤ i.

* The least uniform upper bound on i is 533. Only n = 7700125
  needs this much. One choice there is (533,497,457,430).
* If all four indices must be different, the answer is 535. Only
  n = 7700686 forces it. One choice there is (535,534,503,376).

The two tables give witnesses. The checker verifies their indices,
order, sum, and the tighter constraints away from the exceptional
inputs. The prime ranks up to 535² are obtained from a sieve of
eight blocks of 262144 odd numbers and exact cumulative counts.

For the first obstruction, suppose i ≤ 532. The largest possible
prime B is 3998191. Since 3B + 2q(358) < 15400251, m ≥ 359.
Replace q(r) by its loss B - q(r). We need a total loss 4590704.
Scan indices 532 down to 359, maintaining all possible losses for
one, two and three terms by unions of translates. At each index m
we can now include the doubled term. The target bit is never set.
The second obstruction uses the same argument on shifted indices.
The proofs check the direction needed for exclusion, including
repeated indices in the ordinary problem.

The final statement uses only the residue-one part of the first bound.
The full conjecture for unbounded n remains open.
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

lemma midway_ok {s : ℕ → Slab} {o : ℕ → ℕ} (h : ValidShelf s o 32)
    {n : ℕ} (hl : 16411 ≤ n) (hu : n < 4194303) : midway s o n = tally n := by
  let x := (n+1)/2
  have ht : x/piece < 32 := by unfold piece x;omega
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

def shelf (j : Nat) : Slab := (cond (Nat.ble j 3) (cond (Nat.ble j 1) (cond (Nat.ble j 0) m0 m1) (cond (Nat.ble j 2) m2 m3)) (cond (Nat.ble j 5) (cond (Nat.ble j 4) m4 m5) (cond (Nat.ble j 6) m6 m7)))

def startAt (i : Nat) : Nat :=
  Nat.mod (Nat.shiftRight 0x47c9f045b0604396504177b03f59603d3a303b1f9038ffe036d89034b6303290a03067b02e3e002c128029e5e027b8a02586f0235410211c801ee3101ca7801a67c018246015ddd0138fd0113f700ee7600c88000a212007acb00526c00286f000000 (Nat.mul i 24)) 16777216

lemma startShelf : ValidShelf shelf startAt 0 := by
  exact ⟨base (by decide +kernel),fun j hj => (Nat.not_lt_zero j hj).elim⟩

set_option maxRecDepth 6000 in
lemma stop : ValidShelf shelf startAt 32 :=
  shelf_succ startShelf 32 (by decide +kernel)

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

lemma prime_large {p : ℕ} (hl : 38873 ≤ p) (hu : p ≤ 4194302)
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
    Nat.ble 38873 p && Nat.ble p 4194302 && Nat.beq (Nat.gcd p primorialCache.val) 1 &&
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
def packedRow (j : Nat) : Nat := (cond (Nat.ble j 3) (cond (Nat.ble j 1) (cond (Nat.ble j 0) 
  0x927d008d7900882100834d007ead0079f700755f007079006c5b0067cd00637d005f27005b1f00572300538f004fa9004c0f00481d0044c900416b003e05003afd0037f70034bb0031c7002f11002c390029830026cb00247d002221001fe1001d95001b5500195100177700158f0013bb00121d001073000edb000d85000c0b000ab500098500085f0007570006530005930004a90003f100033b00029500021d0001a30001370000e3000097000061000035000017000007000002000000 
  0x2b5b502a997029e0902924b028651027abd026f210263b102580b024d750242e1023821022cc90222550217b7020dbb02035701f90101eeff01e51501db1f01d1c501c83701be7b01b4f701ab8101a22d019919018fb9018749017e57017573016d270164f5015cd701546f014c2d0143cb013c21013481012cd9012509011d6501165f010f190107a501009700f94100f28100eb8100e4d300de7700d85500d1e300cb9900c56f00bf8d00b9a700b3a500add100a7bf00a2a9009d270097d9) (cond (Nat.ble j 2) 
  0x69f3d068d310679330666650653d50640df062e25061a4506078b05f63305e3cd05d1bd05bf6f05adff059aad0589c905779305660f0554db0543bb0532f30521bd0510a705000904efef04df9f04d01104bfc504af05049fcd049009047f99046f63045f91044fdd0440ad04319f0421f90413d104050d03f5db03e6dd03d84103c9eb03bbd303ae1903a0270391970382eb0375d903681b035ab5034da1033ff50332a10325df0318eb030bf902ff4d02f24502e5d902d98502cd9102c117 
  0xc6e270c53090c37970c1d650c03110be8b50bcde90bb3990b9a5b0b80390b66690b4ad50b31790b17db0aff2b0ae4c70acc570ab3d70a9a530a813f0a68a30a50590a38250a1fdd0a077509ef5f09d72f09becd09a6a3098e9d0976a9095f4b09487109312b091a5909034308ed1508d67f08c00b08aa3f0893b7087d3f0866e7085097083a650824bd080eab07f97f07e49d07cf8107ba5d07a4dd07903f077c0307678f0752a5073e9b072af907171707024d06ee4506da6b06c5bd06b2c3)) (cond (Nat.ble j 5) (cond (Nat.ble j 4) 
  0x14358d14132b13ef9713cc4f13a95d13874b1364711342e71321c712ff3d12ddd712ba3b1298171277931254591232e112122311f24911d14911b16311911311706b114f6b112fff110eab10ef3510d02f10b06b1091171071cb1052231032f11013330ff2f90fd4110fb5070f96010f783b0f5a9d0f3ca10f1ead0f004f0ee0c90ec3f30ea64d0e87d50e69a70e4ca10e2f190e12ab0df5c70dd8cd0dbc490d9f550d83050d66d30d4a130d2f350d135f0cf74f0cdb230cbf830ca3df0c8989 
  0x1e04f31dd8ab1dadd31d83251d58cd1d2e6d1d03c31cd8b71caeed1c83b31c5ad51c31891c079f1bdd951bb4071b8b5b1b62571b38631b10791ae79f1abcaf1a95151a6c4b1a43371a1a1519f1f319ca8d19a14d197a11195313192c0719042318dc1b18b5d9188e5518685f1840cd18198717f2c117cb9917a5f9177f971758b517324b170c1116e7d316c27f169d4116786f16529b162e711609d515e50315c1c7159c6515779f1552f3152f5d150b2314e7f314c42f14a0ad147c4314596d) (cond (Nat.ble j 6) 
  0x29eb2b29b6b5298193294f53291c4928e9b328b5cf288347285103281f6b27eb9127b96927868d27552127241326f2bb26bfa5268de9265d2d262c8125fa4d25c9c925985925680b2537dd25061324d5e524a5012474fb24456d2414e723e60123b5a323854f23554d23257f22f69722c64322987f226b65223c8b220db921e00921b0c321821521545b21264b20f7a920cb33209e4f20716f20444320171b1fea431fbd1b1f90211f64571f37231f0a231ede951eb36b1e882b1e5dc11e3271 (cond (Nat.ble j 7) 
  0x37f0c737b3e53775cd373b1d37013536c63d368a25364eb936136f35d749359a4d355f853522e534e68b34aa193471113437b333fdaf33c4d3338ad133532d33165d32dd0732a347326b2d32308d31f80131bee9318679314e3731158b30ddd730a819306fc130388130019d2fc86f2f92152f5b372f23572eed0d2eb6d32e7f8d2e48512e11912dda412da53d2d6f532d38e32d02ff2cccd72c96952c61432c2bdd2bf68b2bbf9b2b8b0f2b55952b22292aee272abbd92a872f2a52c32a1fa9 
  0x3dbd073d7fb93d40c53d01ef3cc05b3c817d3c41093c02f93bc53f3b86af3b49953b0a1d3acbf53a8e393a50713a13a739d6d33999313959ab391d2338e01b38a4fd3867ad382b6b))))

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
lemma verified536 : Verified 536 :=
  add_weights verified513 (by decide) (by decide +kernel)

end Rays

namespace Optimum
open Rays OMA.S_oeis_a389525

noncomputable def q (i : ℕ) := prime (i^2)

theorem mono : Monotone q := by
  intro i j h
  exact (Nat.nth_strictMono Nat.infinite_setOfPred_prime).monotone
    (Nat.sub_le_sub_right (Nat.pow_le_pow_left h 2) 1)

def limit : ℕ := 535

lemma ranked {i : ℕ} (hl : 1 ≤ i) (hu : i ≤ limit) : q i = value i :=
  verified536 i hl (Nat.lt_succ_of_le hu)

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

/- Each witness consists of four ten-bit fields, with m first
from the low end. No assumption about the encoding is needed. -/
def atMost (u n : Nat) : Nat :=
  if u = 533 then (if n = 7700125 then 533 else 532)
  else if u = 535 then (if n = 7700686 then 535 else 534)
  else u

lemma atMost_le (u n : ℕ) : atMost u n ≤ u := by
  unfold atMost
  split_ifs <;> omega

lemma weaken {l u v g n : ℕ} (h : Fits l u g n) (hu : u ≤ v) : Fits l v g n := by
  obtain ⟨i,j,k,m,hs,hl,hi,hg⟩ := h
  exact ⟨i,j,k,m,hs,hl,hi.trans hu,hg⟩

def validate (l u g n data : Nat) : Nat → Bool
  | 0 => true
  | k+1 =>
    validate l u g n data k &&
    (let v := Nat.shiftRight data (Nat.mul 40 k)
     test l (atMost u (Nat.add n k)) g (Nat.add n k) (Nat.mod (Nat.shiftRight v 30) 1024)
        (Nat.mod (Nat.shiftRight v 20) 1024) (Nat.mod (Nat.shiftRight v 10) 1024)
        (Nat.mod v 1024))

def Through (l u g b : ℕ) : Prop :=
  ∀ n, 7700000 < n → n < b → Fits l (atMost u n) g n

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
lemma cap50 : Through 1 533 0 7700051 :=
  more (start 1 533 0)
    0x799e574dcb805f8785a97e9db76dc17e1ee74dbc81dfa785a47bdeb79db87f1f2741b97f1e8755bc7f5f2735ba7f5ea739be7b1eb749c57bdef759bf7b5ed779bd7ddee7a1b17a9db765cb7d1f37c9aa7d5f1755bb795e1779c87e9f6701c082e00701b079de3751cb835e776daf7d1e8761bf7b1d8751ce7f1ed711c27d5e8755c07f1f776db07d5f17b9ad7bdef78db87e5ea761bb7ede6769bb7c9ea769be7edfa7c5a27f1f2791ae7a5dc765cb7f5ef751b87add9741d07a5de75dcb7f9f9701bc7b5ec731c77a1e2751cb7d5df735c97a1e373dcd7cde1755c57dde7741c27cde4741c67d5f5715c17ddd574dca7adda745cf801f079dab
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap100 : Through 1 533 0 7700101 :=
  more cap50
    0x7ade6771c37c9df769c479ddd771ca7fdf67c5a27e5e7799b5805d1739c9791e4769c97f9d974dc47f9fe771aa7c9dd771c47b5e576dc37e1d1739ce795df779c97e9f77ada87e1d073dce7f9fa76dad805d3731c9801f177daf805ef709bf801f77dd9d7c5e9725c87dde4791b97e9ef721c07b5d4745d17e1f5795ae7a1de769ca805d3729ca7f9dc739c57adda74dce7fdf97d99d7e5e871dc57c9e7729c87f5e0735c47e1d3741cc7c5eb769be7ddec7a9b1801e5739bf7edf97c9a27d1e273dc7801d6741c67b9e476dc37c5f1739c17addb741cf7add9751ce811f87b5a07d9dc72dcb826007859f7adea759c47e5e4745c279de473dcd
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap150 : Through 1 533 0 7700151 :=
  more cap100
    0x7d9ec7adb17d5f07bdad7a5e1751cb7ddf0749bc7e9e2785ba819f571db67a9df745cd805e373dbf815f86f5ba799e0779c87d5f3795b17a9df73dce7f1f174db87d9f0781b57e1f875db47d9eb725c47d1ed72dc37b1e8799bc7f1eb7adae7b5d5749d07f1fa7c1a27ddf7739ba7fdfa785a97add875dcd7f5fa719b9855f1725ae7e1f879dab7a9e979dbc7a9e0741cd7ddf0799b17a9df74dcc7c1ea725c87f1ed765b77a9e9769c3801f7701bc795e077dc8799de779c97ede5721c57f5f3729bb7c9e5749c57e1f4751b87c9eb75dbf791e3775c8799e0771c979ddf769ca7e9e2749c27e1d3749cb835ff6d5b57a9da769cb7add7759ce
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap200 : Through 1 533 0 7700201 :=
  more cap150
    0x7cded7a1b4799e1775c87b5ec739c67d9d875dc77f9f47d1a2799e6739cd7d9e9781b97e1ef775b67d5df745c77cde2751c58220780986811e071dc3822077ad95819eb741b77b5e9755c47d1ef715c5821ef745b37ddf1795b17edf87cda27c5ee755bf7e9f874db57f5e7781b6795e3769c982a0a7a5937eded72dbf845d970dc181de9771b17addb751cd7a1e175dca799e6741cc7d5e0741c7805eb741ba80df17a1a87ade3785c2825ee7a1a67c5ec765be7c1ef789b87dde578db97d1ea751c0811fd74dac7f5fd7f1987b1e3781c27e5e7729c4825f8709b57c1e6755c47b9e3771c37d1eb745c17d9e2771bf7bde1775c37b9e6799bc
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap250 : Through 1 533 0 7700251 :=
  more cap200
    0x7fdff7ed967f5e2771bb7d5e172dc97d1f2755bb79de474dcb79de275dca7b9ed775bd7cdef729c38260978d987d1e2745c67e9f97cda2819da725c47c9e275dc480e02751a97d1f27b9ad7edf8741b680e03769a57d5ec72dc37fde6741be819e7725bd7d1ec77db97fdf47cda281dfa711b47d5e277dbe7e5f8799ab799e4759ca829df715c17b1da741cf7fdfe705b87d9e6759c07ade2789c27cdef799b47c5e5755c47e9e3781ba7d5e3779be795e2775c8809eb78daf805de761bd7b1db73dcf7b5d7749cf7c5ef785b87f5d875dc3799e6749cb7c9f1771b97f1f9731b77cde5735c77e5e6779ba7a1e374dcb809f87d19d7cdf37b9ad
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap300 : Through 1 533 0 7700301 :=
  more cap250
    0x7b1d775dcd7f5fa7bda27d1ef71dc47cdee79db47f5df77dbb795e476dc87f9de731c57ddf6795ae79de076dc97cde5725c97b9e8791bc7f1f5705bf7c5e972dc77b1db74dcd7adda755cd7ade776dc37a5df759cb7b5d5751cf7b1d6759ce7f1fa725b87a9dd75dcb7e1d5739cc7a5e8779c27c9e7731c7809f773db3809e0745bf81a047c9947c9ec78db87d9ef759bb829f86e5b97f9ea769b77d1db769c5815fd7dd96805d472dc97edfb7c1a27d9dd741c87a1df765ca7a9e1745cc7bde376dc37ade4781c27bde9745c57b5e1785c27edef761b7829fe7dd927b9ec725c87f1f3735ba799df775c97a1dc771ca822087d58e7fde7795b2
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap350 : Through 1 533 0 7700351 :=
  more cap300
    0x7b5d674dcf7d5f571dc07c9f2719c47a1e4749cb7a9db76dca7cde573dc67d1e3729c9839f86f9b4811e3789b37f5f9759b17f5f97ada57b9d4749d07add9759cd7e1ec789b57c9f1725c37d9dc73dc97a1e4739cd7e9de761c17d5e173dc77d5eb739c27c5e7745c57e9f7799ab7c9f2791b47c1ea72dc77a5dc76dca805fc76daa7cdf0795b4801f170dbe80a0177da47f1fc7b9a27b5e8795bc82a0575da17b1ea791bc7bde7755c47cdea791b87cdef775b97fdf277daf7f1eb739be7cde677dbd7d1e3785bd7a1e4741cc799e376dc87b1d8759cd7c1ef755bf791e4771c87f5ea741bd799e6795c17ddda731cb7d9e4769bf801f7709bb
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap400 : Through 1 533 0 7700401 :=
  more cap350
    0x80df4709bb7ede1749c27f5e4769bb815fc74dac7d5ee71dc47a5dd769ca7a5e274dcb799e3765c97fdee745b97fdf1729bb795e3771c87c1f07bdb0809fc7ada07c5ea721c87c5e6751c47b1d9755cd7cde374dc57b5e2781c27f9f9719b97e5e6735c37bde2771c3795e4765c97e5f0731be7b5e7799bc7b1ec745c57c9eb791b87b5d8745cf7e5ee775b67e1ec75dbb7b5e6769c37f5f5779af7d9de73dc87c5e9735c67e1ef799b1819f174db27c1e0775c37d1e2789bd801fd70db7825cf725c87d9e9745c17d1ea7a9b47f1f5759b47e1dd775c07a9e0751cb7d9da755c77f5f471dbc7b9eb739c67d9ea739c27f1f6795ab805d473dc7
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap450 : Through 1 533 0 7700451 :=
  more cap400
    0x7b1e7769c37e5f275db780dec785af81dfa719b3809fb749af7e1ee79db17a5de765ca7a1e5791c180200791a3801f3749b57ede1785ba7d1dd761c57c5ed761be79de5741cc7a9e7779c27dddb72dcb7a5e075dca7a9ea765c3809ff721b27ddd5755c97addd749cd801e6771b77addb759cc799e2771c87e1f87d9a27c9e8725c8819f5775aa7c5f0781b87d1ed735c27cdef731c27b5d6745d0839e3755b47e1d7731cc7b9e7795bc7c1ee761be801ee739ba7d1f4771b67e1f270dc27adda75dcc7a9de759cb7e9dc769c17addc73dcf7d9d9759c77b9e1781c27ddd974dc87cde9769be7b5e9791bc7ade9799bc7e5f377db27e5f5741b9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap500 : Through 1 533 0 7700501 :=
  more cap450
    0x79de6791c17bdef761be7c9e3759c47c9ed789b87b9ee771bd7ddf2739bd791e1785c77ddef781b57bde878dbc7b9d4751cf7adeb7adb87d5f277db57f1ea779b680e027d1967edfa731b77a1e2759ca7addc74dcd7d9de72dca7addc745ce7f5e877db67ede273dc37a9e174dcb7a5e3741cc7f5fc7a1a57f1e0741c37b1db755cc799df77dc8809ef7ada87e1f0795b17d1e975dbf805e3779b77c1e1771c37edf4769b37f9f0741b97c1eb775bd799e4761c97b9ec72dc77d5f57bdaa812037959e79de5739cd7b5d7741d07e5e5741c2799e5755ca7a1e678dc17b1e779dbc7b5ea751c47cde779db881dfb7e9947f5f879da8812017d196
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap550 : Through 1 533 0 7700551 :=
  more cap500
    0x7e9e7795b57d1e776dbe7a9df755cb7e5ee799b179dde775c97a9e8775c27b9ec735c67c5ec76dbd7d5ec779b97d1e3741c67d9f0755bb7a1e176dc8805eb775b37c5ef751bf7e1f77dda2795e5761c97e9e0759c17dde276dbf7e1eb7a9b1801f7711ba7ede8761bb7bde4769c37cde0761c47a5e4791c17b1dc749cd7d1f1761ba78de2785c7805d5739c77e1d474dca7c9ee785b87dddb745c87b5ea78dbc7f1f378dae7ddd6759c87a1e0769c97a5e3749cb7c9f172dc2805e572dc07e1d5749ca7b1d975dcc7ddda739ca7ade8769c37e1ed785b5831f6739ae821d1739c579de3759ca7a5df761ca7b5d7751ce7a5e3739cd7dde8781b9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap600 : Through 1 533 0 7700601 :=
  more cap550
    0x7b1e5779c2819d7739c37a5e9775c27c9f17b1b07b9ea789bc78de3781c77a1df76dc97b1da759cc7d5f4791b17e9e978db57c1e7751c47e9e1755c17f5f273db97d9e5765bf825e2761b67f5fb6fdbc7f9ed781b283dfa745a8805e3745be7e9e771dc57c1f0751bf7e9f5735ba805d8725c8789e2789c7799e4769c882de4741b87e1f6791ae79de0775c8805eb749b9811fb7a9a079de5795c17d5e676dbe7e1f375db7805ff775a77f5dc74dc37d1dc765c57d9f575db77c9e6745c57c1ec771bd82a07729a77bdeb725c882a076edaf7c1df779c3835f278da47e1f477db27edef715c17d9dc74dc77b9d574dcf80de874db97d9f17b5ad
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap650 : Through 1 533 0 7700651 :=
  more cap600
    0x7a1e573dcc7b9ed721c87a5e6789c17c9e4755c4795e5769c87cded749c07bded771bd816027959e7a9e478dc181e04761a37a9e2739cd7c5e0771c37d9f3791b17d1e0755c57e5e7775ba822006f1b47c1e8789bc7c9e872dc77b5d6755ce7a9de761ca7d9e0735c87f5fd765ad7addd751cc7e1e773dc2799e6751ca7b5d9741cf821e0775b57a1e1765c9805e4775b782e067dd8c801ed745b97d5f476db6791e2781c77e5d2739cd7a9e2741cc7e9f777daf7f5f977dac7cdf176db979de276dc87a1e3755ca7c5e8741c57f5f3765b37b1e8765c37addd741ce80df9721b57fde2761bc7cde7779bd7bdee76dbd7e1d673dcb7e1f6741b9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap700 : Through 1 533 0 7700701 :=
  more cap650
    0x811fa73db07d9f2745bc7bdea741c57d1e1751c579de2765c97e9f071dc0801f6759b17bdd2745d17adde74dcc7b5ed735c67ade577dc27e5ec785b57d5e2739c77a1e8785c1829e0709c27cde6739c67ddf37bdaa7bde9789bc7d9da75dc67edf27c5a77b5da73dcf7b5eb745c57d5ea74dc079de1771c87f1dd755c2831ef749b07e9f070dc27d9e6761bf795e1781c7845ee769a9805ff7a5a07d5f5725bf7addb761cb7d5e2729c9805d6735c77d9f376db67f1f6779af809ec7a5ab7e1d8735cb7ddf1745bc811ed751b57f5f5711bd7b5d8755cd7c9ef7b9b07e1ee781b57a1dd775c979de4755ca7a9e2749cb7edf075db77e1f7769b3
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap750 : Through 1 533 0 7700751 :=
  more cap700
    0x7c9ec761be7a9e5789c182601749a77c5e2769c37fdf0735ba79de3761c97eded73dbd7d1e4725c97b1dd74dcc7d1ef795b47b5d9751cd7ddf475db78260476da07d1e9791b8805f070dbe7a1de779c87a5e473dcc7a9e6785c179ddf771c97e5f8705bf7d5e6799b87e5d173dcd7a1e0771c87ddeb7adb17ddda741c97a1e2761c97b1dc751cc801fc755ae7c9f07b5b07cdea765be7e1f8729bb815fa795a3805ff72db17b5e4779c27adde745cd7dddb73dc9829ed7b5a37c9e8735c6836027ad957a9dd765ca7a1e5735cd7cde175dc47a9dc769ca79de673dcc7e9f9749b57b5e377dc27edf670dbe7b1dc741ce7c1e9741c57a1de771c9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap800 : Through 1 533 0 7700801 :=
  more cap750
    0x815f5781a97b1ec789bc7f5de745c37b9d6741d07d1f0719c47f1f2749b87a5e4735cd7f1f27c1a77c5ea729c77e5e8771ba7cddc771c4819fd761a884ddd739b87e9ed775b67c5df775c37c9e9721c87b5d7759cd7ede3739c37b9e277dc2815e8735bb799e0781c77d1ed79db481dd8729c47d5eb741c17d1f0791b47f5ed715c17a5de76dc97b9d774dce7c1e9785bc7b9e3779c27d5db765c57f5e6761bb7bdea785bc79de6735cd79ddf779c87a1e4751ca7e9ea75dbb7c1e874dc47adeb755c47b1dd73dce7a1e7789c1811f37a9a57f9eb719c17bdd3749d0815f973db07b5da74dcd7e1f2725bf7b5da745ce7e5f870dbe7b9d8741cf
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap850 : Through 1 533 0 7700851 :=
  more cap800
    0x7edf9769b07a9e373dcc7b1e9761c37e1f37b9aa7e5f178db17dde6755c07c5f177db87c5f1741c07e9f578dae7b1db75dcb7b9d6751ce7d5ee795b47c9ef745c081a05719ad7a1e2769c87b9d5755ce7d1e577dbd7b1da761cb7a9e0759ca821ee705bc7b5db751cc7cdf278db47f5d9761c27fdf3779af7e5e378db97ddf17b1ad799e575dc97d5ed729c37e1d873dca7d9e2779be7f5f1775b2809db769bd7f9e6755bc7c9ef781b8805eb7adab7d9e1731c87b1eb751c4801ec799ae7bde974dc47d9ed715c5811f37bda27b5db741ce7f5fd79da57f5ee75db77fdd9749c47d1eb7a5b4835df745b9849d670dc27a5e2755ca7a5e076dc8
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap900 : Through 1 533 0 7700901 :=
  more cap850
    0x7b5ec741c57bdd5749cf7a5e7785c1801f2711bd7ddef755bb7d5ed775b97a9df75dca7c1ef75dbe79de5751ca809d172dca7ddf3725bf811de779b87fdf1765b37a9e1755ca7ede377dba7a5e0765c97f9fe755ae83200771a07c5e774dc47b5e8761c3805fd769aa7edef70dc27ade9765c3815fb775a77cdeb78db87a1df775c87e5e9721c47edf973db67c5f074dbf7c1eb721c87d9df731c97a1e5745cb7e1e176dbf7ede2745c27b9d8751cd7c9e4791bc7c9f1735c17a5e1761c9805fd7e198799e5765c87d1e6779bd80de4719c27e9f37c5a77f1f4765b379de3769c87e9f770dbe7d1f4745bc7e5f172dbe7b5e7765c37f9f673db6
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap950 : Through 1 533 0 7700951 :=
  more cap900
    0x7d9e3775be7a5e8781c17fdea711c2799e6761c87e5df769c07f9fd735b3821f0789a97b5da755cc7c5e9781bc7fdfd7e998791e377dc77cdf072dc27ade073dcd7b1de741cd7f1e97a1b17b1de739ce7dddb74dc77a5e3751ca7edde75dc17a9ea76dc27edfb77dac801e7731bf7b1ec74dc483608749a079de6745cb7c5e3765c37d9e072dc97b9e4775c27fdd6755c47fdfa769ad7edf8791ab805e771dc17f5db759c27ade0745cc7ede97a5b17e1d9749c87f9e9741bd821d5729c57e9f771dbc7a9e9771c27e1e8739c27a9e3735cd805ec745b9801f6799a87e5f9779af7fdf679da87e9f7759b47e5e5785b97d1f3751bb82df17a1a3
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma cap1000 : Through 1 533 0 7701001 :=
  more cap950
    0x7f1ef7b9aa801dc729c6825fb731ae7c5e4761c37bde2779c27b5d9759cc7e9fa769b07e9f1711c17ddf57c9a782df97a19e7a1e6739cc7c1ee769bd81e066e9b27b9d7755cd7c9e6789bc7ddda751c77e1f272dbe7c5e8749c4805f77a5a57c1ea781bc7adeb791bc7bdd4745d07b9e7761c37a1e375dc97fdff6f9b9811f5769ad7a5e1769c87ede975dbb7d5f57d1a7801d973dc57b5ec785bc7cde7725c87cded785b87fdf4791ab7e9e374dc182df1709b8805fc715b67e1e4759c07b1d9765cb7e9ed799b17fdeb785b27d9ea7a1b47f1e8789b57d5e3735c77cdee7b9b07ddd8759c77bde177dc27a5e4745cb791e4779c77d9f4725bf
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict50 : Through 1 535 1 7700051 :=
  more (start 1 535 1)
    0x799e574dcb805f8785a97fdf2715bd7e1ee74dbc81dfa785a47bdeb79db87f1f2741b97f1e8755bc7f5f2735ba7f5ea739be7b1eb749c57c9f0731c27c5ee789b87ddee7a1b17a9db765cb7d1f37c9aa7d5f1755bb795e1779c87f9e0721c682e00701b079de3751cb835e776daf7d1e8761bf7b1d8751ce7f1ed711c27d5e8755c07f1f776db07d5f17b9ad83a007f58a7e5ea761bb7ede6769bb7c9ea769be7edfa7c5a27f1f2791ae7a5dc765cb7f5ef751b87cddf75dc57a5de75dcb7f9f9701bc7b5ec731c77a1e2751cb7d5df735c97a1e373dcd7cde1755c57dde7741c27cde4741c6825e8789ad7ddd574dca7adda745cf801f079dab
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict100 : Through 1 535 1 7700101 :=
  more strict50
    0x7ade6771c37c9df769c479ddd771ca7fdf67c5a27e5e7799b5805d1739c97bde0779c37f9d974dc4805d073dc97c9dd771c47b5e576dc37e1f2715c1795df779c97e9f77ada87e1d073dce7f9fa76dad805d3731c9801f177daf805ef709bf82dfc7b5997c5e9725c87edda765c27e9ef721c0815e872dbc7e1f5795ae7a1de769ca809f37c5a27f9dc739c57adda74dce7fdf97d99d7e5e871dc57c9e7729c87f5e0735c47e1d3741cc7c5eb769be7ddec7a9b1801e5739bf7edf97c9a27d1e273dc7801d6741c67b9e476dc3811f874daf7addb741cf7add9751ce811f87b5a0819e5735bc826007859f7adea759c47e5e4745c279de473dcd
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict150 : Through 1 535 1 7700151 :=
  more strict100
    0x7d9ec7adb17d5f07bdad7a5e1751cb7ddf0749bc7e9e2785ba819f571db67a9df745cd805e373dbf815f86f5ba799e0779c87d5f3795b17a9df73dce7f1f174db87d9f0781b57fdfd721b57d9eb725c47d1ed72dc37b1e8799bc805d2745c77b5d5749d07f1fa7c1a27fdf675db17fdfa785a97add875dcd7f5fa719b9855f1725ae7fde8791b27a9e979dbc7a9e0741cd7ddf0799b17a9df74dcc7c1ea725c87f1ed765b77a9e9769c3801f7701bc795e077dc87b1da749ce7ede5721c57f5f3729bb7c9e5749c57e1f4751b87c9eb75dbf791e3775c8799e0771c979ddf769ca7e9e2749c27e1d3749cb841dc71dbe7e1e7779ba7add7759ce
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict200 : Through 1 535 1 7700201 :=
  more strict150
    0x7cded7a1b4799e1775c87b5ec739c67d9d875dc781de2771b57bdeb779bd7d9e9781b97e1ef775b67d5df745c77cde2751c58220780986811e071dc3822077ad95819eb741b77b5e9755c47f9df725c6821ef745b37ddf1795b17edf87cda27c5ee755bf7e9f874db57f5e7781b6795e3769c984e0d79d8c7eded72dbf845d970dc181de9771b17addb751cd7a1e175dca7b1d974dce7d5e0741c7805eb741ba80df17a1a87ade3785c2825ee7a1a67c5ec765be7c1ef789b87dde578db97d1ea751c0811fd74dac839ff749a57b1e3781c27e5e7729c4825f8709b57c1e6755c47b9e3771c37d1eb745c17d9e2771bf7bde1775c37dded7a5b1
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict250 : Through 1 535 1 7700251 :=
  more strict200
    0x825f0799a67f5e2771bb7d5e172dc97d1f2755bb79de474dcb79de275dca7b9ed775bd7cdef729c3851eb7a5a07d1e2745c67e9f97cda2819da725c47c9e275dc480e02751a97d1f27b9ad7edf8741b6811f1781ac7d5ec72dc37fde6741be819e7725bd7d1ec77db97fdf47cda281dfa711b47d5e277dbe7e5f8799ab799e4759ca829df715c17b1da741cf7fdfe705b87d9e6759c07ddf2731be7cdef799b47c5e5755c47e9e3781ba7d5e3779be795e2775c8809eb78daf805de761bd835f97919f7b5d7749cf7c5ef785b87f5d875dc37dded75dbb7c9f1771b97f1f9731b77cde5735c77e5e6779ba7a1e374dcb809f87d19d7ddd8741ca
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict300 : Through 1 535 1 7700301 :=
  more strict250
    0x7cdec74dc07f5fa7bda27d1ef71dc47cdee79db4801f2795ab795e476dc87f9de731c57ddf6795ae79de076dc983df7735ac7b9e8791bc7f1f5705bf7c5e972dc77b1db74dcd7adda755cd7ade776dc37a5df759cb7b5d5751cf7d5f47c1aa7f1fa725b87a9dd75dcb7e1d5739cc7a5e8779c27c9e7731c7809f773db3809e0745bf81a047c9947c9ec78db87d9ef759bb849fe7b5937f9ea769b77d1db769c5815fd7dd96805d472dc97fde9715c27d9dd741c87a1df765ca7a9e1745cc7bde376dc37ade4781c27bde9745c57d9f2771b67edef761b7829fe7dd927b9ec725c87f1f3735ba799df775c97f5e1731c482de3745b87fde7795b2
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict350 : Through 1 535 1 7700351 :=
  more strict300
    0x7b5d674dcf7ddda749c87e1ed7a1b17a1e4749cb7e9e6729c47cde573dc67d1e3729c9839f86f9b4811e3789b37f5f9759b17f5f97ada57b9d4749d07add9759cd7e1ec789b57c9f1725c37d9dc73dc97a1e4739cd7e9de761c17d5e173dc77d5eb739c27c5e7745c57e9f7799ab7d9f37c1aa7c1ea72dc77a5dc76dca805fc76daa7cdf0795b4801f170dbe80a0177da4809e5765b87b5e8795bc82a0575da17b1ea791bc7bde7755c47cdea791b87cdef775b97fdf277daf7f1eb739be7cde677dbd7d1e3785bd7a1e4741cc799e376dc87b1d8759cd7c1ef755bf7f9fa749b27f5ea741bd815f6725b57ddda731cb7d9e4769bf801f7709bb
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict400 : Through 1 535 1 7700401 :=
  more strict350
    0x80df4709bb7ede1749c27f5e4769bb815fc74dac7d5ee71dc47a5dd769ca7a5e274dcb799e3765c97fdee745b97fdf1729bb795e3771c8859fa741a4809fc7ada0801e871dc17c5e6751c47b1d9755cd7cde374dc57b5e2781c27f9f9719b97e5e6735c37bde2771c3795e4765c97e5f0731be7b5e7799bc805ee72dbb7c9eb791b87b5d8745cf7e5ee775b67e1ec75dbb7b5e6769c37f5f5779af7d9de73dc87c5e9735c67e1ef799b1819f174db27c1e0775c37d1e6771be801fd70db7825cf725c87d9e9745c17f1f4729bb7f1f5759b47e1e6749c17a9e0751cb7d9da755c77f5f471dbc7b9eb739c67d9ea739c27f1f6795ab805d473dc7
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict450 : Through 1 535 1 7700451 :=
  more strict400
    0x7b1e7769c37e5f275db780dec785af81dfa719b3809fb749af7e1ee79db17a5de765ca7a1e5791c180de2729c1801f3749b57f9f0791ae7d1dd761c57c5ed761be79de5741cc7a9e7779c281a00719b07a5e075dca7fdd9741c5809ff721b2805f7749b27addd749cd801e6771b77addb759cc799e2771c87f9f5749b57c9e8725c8819f5775aa7c5f0781b87d1ed735c27cdef731c27b5d6745d0839e3755b481dd5735c47b9e7795bc7c1ee761be801ee739ba805e0759bd7e1f270dc27adda75dcc7a9de759cb7e9dc769c17f1e6765bb7d9d9759c77b9e1781c27ddd974dc87cde9769be7b5e9791bc7ade9799bc7e5f377db27e5f5741b9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict500 : Through 1 535 1 7700501 :=
  more strict450
    0x79de6791c1829f7701b67c9e3759c47c9ed789b87c9f0739c17ddf2739bd7dde0775bf7ddef781b57bde878dbc7ddf577db2811e5781b37d5f277db57f1ea779b680e027d1967edfa731b77a1e2759ca7addc74dcd7d9de72dca7addc745ce7f5e877db67ede273dc37a9e174dcb7a5e3741cc7f5fc7a1a57f1e0741c37b1db755cc79de5749cb809ef7ada87e1f0795b17d1e975dbf805e3779b77c1e1771c37edf4769b37f9f0741b97c1eb775bd799e4761c97b9ec72dc77d9dd739c9812037959e79de5739cd81de671dbe7e5e5741c2799e5755ca7a1e678dc1819f0715ba7b5ea751c4801f6725b881dfb7e9947f5f879da8812017d196
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict550 : Through 1 535 1 7700551 :=
  more strict500
    0x7e9e7795b57d1e776dbe7a9df755cb7e5ee799b179dde775c97a9e8775c27b9ec735c67c5ec76dbd7d5ec779b97d1e3741c67d9f0755bb7a1e176dc8805eb775b37c5ef751bf821f371db67bde7791bc7e9e0759c17dde276dbf7e1eb7a9b1801f7711ba7ede8761bb7bde4769c37cde0761c480ddc751bf7b1dc749cd7d1f1761ba78de2785c7805d5739c77e1d474dca7c9ee785b87dddb745c87b5ea78dbc7f1f378dae811fe715b37a1e0769c97a5e3749cb7c9f172dc2805e572dc07e1d5749ca7b1d975dcc7ddda739ca7ade8769c37e1ed785b5831f6739ae821d1739c579de3759ca7a5df761ca7b5d7751ce7a5e3739cd7dde8781b9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict600 : Through 1 535 1 7700601 :=
  more strict550
    0x7b1e5779c2819d7739c37dde1771bf7c9f17b1b07b9ea789bc835ff6edb27a1df76dc97b1da759cc7d5f4791b17e9e978db57c1e7751c47e9e1755c17f5f273db97d9e5765bf825e2761b67f5fb6fdbc7f9ed781b283dfa745a8805e3745be7e9e771dc5809f6749b27e9f5735ba805d8725c87d1ee729c3799e4769c882de4741b87e1f6791ae79de0775c8805eb749b9811fb7a9a07ddf371dc07d5e676dbe7e1f375db7805ff775a77f5dc74dc37d1dc765c57d9f575db77c9e6745c57c1ec771bd82a07729a77bdeb725c882a076edaf7c1df779c3835f278da47e1f477db27edef715c17d9dc74dc77b9d574dcf80de874db97d9f17b5ad
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict650 : Through 1 535 1 7700651 :=
  more strict600
    0x7a1e573dcc7d1ee775b97a5e6789c17c9e4755c481df5711b77cded749c07bded771bd816027959e7a9e478dc181e04761a37a9e2739cd7c5e0771c37d9f3791b17d1e0755c57e5e7775ba822006f1b47c1e8789bc7c9e872dc77b5d6755ce7a9de761ca7d9e0735c8809fe7b99d7addd751cc7e1e773dc27b9e6765c37b5d9741cf821e0775b57a1e1765c9805e4775b782e067dd8c801ed745b97d5f476db6791e2781c77e5d2739cd7a9e2741cc7e9f777daf7f5f977dac7cdf176db979de276dc87a1e3755ca7c5e8741c57f5f3765b37b1e8765c37addd741ce80df9721b57fde2761bc7cde7779bd7bdee76dbd7e1d673dcb7e1f6741b9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict700 : Through 1 535 1 7700701 :=
  more strict650
    0x811fa73db07d9f2745bc7bdea741c57d1e1751c579de2765c97e9f071dc0801f6759b17c9ea771bd7adde74dcc7e5de76dc07ade577dc27e5ec785b57d5e2739c77dddf779bf85e167dd787cde6739c67ddf37bdaa7bde9789bc7d9da75dc67edf27c5a77c5e8785bc7b5eb745c57d5ea74dc079de1771c87f1dd755c2831ef749b07e9f070dc27d9e6761bf795e1781c7845ee769a9805ff7a5a0831e4735b97addb761cb7d5e2729c9805d6735c77d9f376db67f1f6779af809ec7a5ab7e1d8735cb7ddf1745bc811ed751b57f5f5711bd7b5d8755cd7c9ef7b9b07e1ee781b57f9e5759bc79de4755ca7a9e2749cb7edf075db77e1f7769b3
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict750 : Through 1 535 1 7700751 :=
  more strict700
    0x7c9ec761be7a9e5789c182601749a77c5e2769c37fdf0735ba79de3761c97eded73dbd7f1f7791ab7b1dd74dcc7d1ef795b47b5d9751cd7ddf475db78260476da07d1e9791b8805f070dbe7e5ef795b17a5e473dcc7a9e6785c179ddf771c97e5f8705bf7e9f6729bb7e5d173dcd7a1e0771c87e9ef731be7ddda741c97a1e2761c97b1dc751cc801fc755ae7c9f07b5b07cdea765be839e773db5815fa795a3805ff72db17b5e4779c27adde745cd7dddb73dc982e077fd867c9e8735c6836027ad957a9dd765ca7d1e7799b87cde175dc47a9dc769ca79de673dcc7e9f9749b57b5e377dc27edf670dbe7b1dc741ce7c1e9741c57a1de771c9
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict800 : Through 1 535 1 7700801 :=
  more strict750
    0x815f5781a97d5ed799b47f5de745c37cdec789b87d1f0719c47f1f2749b87f1fa77dac7f1f27c1a77c5ea729c77e5e8771ba7ede7791b5819fd761a884ddd739b87e9ed775b67c5df775c3805f0759b47b5d7759cd7ede3739c37b9e277dc2815e8735bb7c9eb765be7d1ed79db481dd8729c47d5eb741c17d1f0791b47f5ed715c17a5de76dc97b9d774dce7c1e9785bc7b9e3779c27d5db765c57f5e6761bb7bdea785bc7c5ee75dbe79ddf779c87a1e4751ca7e9ea75dbb7c1e874dc47c5ea731c67b1dd73dce7a1e7789c1811f37a9a57f9eb719c17bdd3749d0815f973db07b5da74dcd7e1f2725bf7b5da745ce7e5f870dbe7b9d8741cf
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict850 : Through 1 535 1 7700851 :=
  more strict800
    0x7edf9769b07a9e373dcc7b1e9761c37e1f37b9aa7e5f178db17dde6755c07e1f57c5a77d9f57b9aa7e9f578dae7b1db75dcb7b9d6751ce7d5ee795b47c9ef745c081a05719ad7a1e2769c87e9e5735c37d1e577dbd7b1da761cb7a9e0759ca821ee705bc7b5db751cc7cdf278db47f5d9761c27fdf3779af7edfa79da87ddf17b1ad799e575dc97d5ed729c37e1d873dca7d9e2779be7f5f1775b2809db769bd7f9e6755bc7c9ef781b8829f7711b47d9e1731c87b1eb751c4801ec799ae7bde974dc47f9f779da8811f37bda27b5db741ce815ed745b67f5ee75db77fdd9749c47d1eb7a5b4835df745b9849d670dc27a5e2755ca7a5e076dc8
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict900 : Through 1 535 1 7700901 :=
  more strict850
    0x7b5ec741c57bdd5749cf7a5e7785c1801f2711bd7ddef755bb7d5ed775b97a9df75dca7c1ef75dbe79de5751ca809d172dca7ddf3725bf829df725bf7fdf1765b37a9e1755ca7ede377dba7a5e0765c9815fb7b99d83200771a07c5e774dc47b5e8761c3805fd769aa7edef70dc27ade9765c3815fb775a77cdeb78db87a1df775c87e5e9721c47edf973db67c5f074dbf825f2775aa7d9df731c97a1e5745cb7e1e176dbf7ede2745c27b9d8751cd7f1ee70dc27c9f1735c17a5e1761c9805fd7e198799e5765c87d1e6779bd80de4719c27e9f37c5a77f1f4765b379de3769c87e9f770dbe821f56f5ba7e5f172dbe7b5e7765c37f9f673db6
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict950 : Through 1 535 1 7700951 :=
  more strict900
    0x7d9e3775be7a5e8781c17fdea711c2815de729c27e5df769c07f9fd735b3821f0789a97b5da755cc7c5e9781bc7fdfd7e998791e377dc77cdf072dc27ade073dcd7b1de741cd7f1e97a1b17eddc765c17dddb74dc77a5e3751ca7edde75dc17d5ec73dc1811ec711be801e7731bf7f5ea775b683608749a079de6745cb7c5e3765c37d9e072dc97b9e4775c27fdd6755c47fdfa769ad7edf8791ab805e771dc17f5db759c27ade0745cc801fd71db57e1d9749c87f9e9741bd821d5729c57e9f771dbc7a9e9771c27e1e8739c27bdd474dcf805ec745b9801f6799a881dfb765a87fdf679da87e9f7759b47e5e5785b97d1f3751bb82df17a1a3
    50 (by decide +kernel)

set_option maxRecDepth 3000 in
lemma strict1000 : Through 1 535 1 7701001 :=
  more strict950
    0x7f1ef7b9aa801dc729c6825fb731ae7c5e4761c37bde2779c27b5d9759cc7f1e2739c37e9f1711c17ddf57c9a782df97a19e7a1e6739cc7c1ee769bd81e066e9b27b9d7755cd7c9e6789bc7ddda751c77e1f272dbe7c5e8749c4805f77a5a57c1ea781bc7d1ec749c07bdd4745d07b9e7761c37a1e375dc9805ff759ab811f5769ad7a5e1769c87ede975dbb7f5e5791b5801d973dc57b5ec785bc7cde7725c87cded785b87fdf4791ab7e9e374dc182df1709b8805fc715b67e1e4759c07d9de74dc67e9ed799b17fdeb785b27d9ea7a1b47f1e8789b57d5e3735c77e5f678dae7ddd8759c77bde177dc27a5e4745cb7fdec781b27d9f4725bf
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

def loss (top i : Nat) : Nat := Nat.sub top (value i)

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma miss : (sweep (loss 3998191) (loss 3998191) (loss 3998191)
    (fun m => Nat.mul 2 (loss 3998191 m)) 4590704 359 174).hit = false := by
  decide +kernel

set_option maxRecDepth 8000 in
set_option maxHeartbeats 2000000 in
lemma miss_strict : (sweep (fun i => loss 4030393 (i+3)) (fun j => loss 4030393 (j+2))
    (fun k => loss 4030393 (k+1)) (fun m => Nat.mul 2 (loss 4030393 m))
    4750592 354 178).hit = false := by
  decide +kernel
end Optimum

namespace Optimum
open Rays

lemma min_index {n i j k m u d : ℕ}
    (hw : SumAt n i j k m) (hi : i ≤ u) (h : 3*q u + 2*q d < 2*n+1) : d < m := by
  obtain ⟨_,_,hkj,hji,he⟩ := hw
  by_contra! hle
  have ha := mono hi
  have hb := mono (hji.trans hi)
  have hc := mono (hkj.trans (hji.trans hi))
  have hd := mono hle
  omega

lemma total_loss {n i j k m u b : ℕ} (hw : SumAt n i j k m)
    (hi : i ≤ u) (hu : u ≤ limit) (hb : q u = b) :
    loss b i + loss b j + loss b k + 2*loss b m = 5*b - (2*n+1) := by
  obtain ⟨hm,hmk,hkj,hji,he⟩ := hw
  have ha := mono hi
  have hc := mono (hji.trans hi)
  have hd := mono (hkj.trans (hji.trans hi))
  have hf := mono (hmk.trans (hkj.trans (hji.trans hi)))
  change b - value i + (b - value j) + (b - value k) + 2*(b - value m) = _
  rw [← ranked (i:=i) (by omega) (by omega),← ranked (i:=j) (by omega) (by omega),
      ← ranked (i:=k) (by omega) (by omega),← ranked hm (by omega)]
  omega

/-- An input that requires the full bound. -/
theorem obstruction {i j k m : ℕ} (hw : SumAt 7700125 i j k m) : 533 ≤ i := by
  by_contra! hi
  have hu : i ≤ 532 := by omega
  have hm : 358 < m := min_index hw hu (by
    rw [ranked (i:=532) (by decide) (by decide),ranked (i:=358) (by decide) (by decide)]
    decide +kernel)
  obtain ⟨_,hmk,hkj,hji,_⟩ := id hw
  apply avoids miss (i:=i) (j:=j) (k:=k) (m:=m) hm hmk hkj hji (by omega)
  exact total_loss (b:=3998191) hw hu (by decide) (by
    rw [ranked (by decide) (by decide)]
    decide +kernel)

/- For strictly decreasing indices, the four adjusted indices
i-3 ≥ j-2 ≥ k-1 ≥ m are weakly decreasing. This permits using
the same computation with three shifted loss functions. -/
theorem strict_obstruction {i j k m : ℕ} (hw : SumAt 7700686 i j k m)
    (hmk : m < k) (hkj : k < j) (hji : j < i) : 535 ≤ i := by
  by_contra! hi
  have hu : i ≤ 534 := by omega
  have hm : 353 < m := min_index hw hu (by
    rw [ranked (i:=534) (by decide) (by decide),ranked (i:=353) (by decide) (by decide)]
    decide +kernel)
  apply avoids miss_strict (i:=i-3) (j:=j-2) (k:=k-1) (m:=m)
    hm (by omega) (by omega) (by omega) (by omega)
  rw [Nat.sub_add_cancel (by omega : 3 ≤ i),Nat.sub_add_cancel (by omega : 2 ≤ j),
    Nat.sub_add_cancel (by omega : 1 ≤ k)]
  exact total_loss (b:=4030393) hw hu (by decide) (by
    rw [ranked (by decide) (by decide)]
    decide +kernel)

def Bound (g u : ℕ) : Prop :=
  ∀ n, 7700000 < n → n ≤ 7701000 → Fits 1 u g n

theorem ordinary : IsLeast {u | Bound 0 u} 533 := by
  constructor
  · intro n hl hu
    exact weaken (cap1000 n hl (by omega)) (atMost_le _ _)
  · intro u hb
    obtain ⟨i,j,k,m,hw,_,hi,_⟩ := hb 7700125 (by decide) (by decide)
    exact (obstruction hw).trans hi

theorem strict : IsLeast {u | Bound 1 u} 535 := by
  constructor
  · intro n hl hu
    exact weaken (strict1000 n hl (by omega)) (atMost_le _ _)
  · intro u hb
    obtain ⟨i,j,k,m,hw,_,hi,ha,hb',hc⟩ := hb 7700686 (by decide) (by decide)
    exact (strict_obstruction hw ha hb' hc).trans hi

theorem only_ordinary {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 7701000) :
    (¬Fits 1 532 0 n) ↔ n = 7700125 := by
  constructor
  · intro h
    by_contra hne
    apply h
    simpa [atMost,hne] using cap1000 n hl (by omega)
  · rintro rfl ⟨i,j,k,m,hw,_,hi,_⟩
    exact (Nat.not_lt_of_le (obstruction hw)) (Nat.lt_succ_of_le hi)

theorem only_strict {n : ℕ} (hl : 7700000 < n) (hu : n ≤ 7701000) :
    (¬Fits 1 534 1 n) ↔ n = 7700686 := by
  constructor
  · intro h
    by_contra hne
    apply h
    simpa [atMost,hne] using strict1000 n hl (by omega)
  · rintro rfl ⟨i,j,k,m,hw,_,hi,ha,hb,hc⟩
    exact (Nat.not_lt_of_le (strict_obstruction hw ha hb hc)) (Nat.lt_succ_of_le hi)

end Optimum

theorem OMA.solution : OMA.R_oeis_a389525_R1_H2_R1_H2_R1.H1 := by
  intro n hl hu _
  obtain ⟨i,j,k,m,hw,_⟩ := Optimum.ordinary.1 n hl hu
  exact ⟨i,j,k,m,hw⟩
