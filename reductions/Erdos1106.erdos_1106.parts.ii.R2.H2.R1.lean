import OMAReductions.R_Erdos1106_erdos_1106_parts_ii_R2

/-!
# Counting repeated primes by multiplicity

Write m(q) for the number of indices i in [1,n] with q dividing p(i).
A prime with m(q) ≥ 2 contributes at most m(q)² pairs. Separate the
number of such primes from the contribution of large multiplicities.

* H1 is proved below using Chebyshev's estimate. It handles all primes up
  to any fixed multiple of n when the multiplicity is bounded.
* H2 counts distinct repeated primes beyond a freely chosen multiple of n.
  It charges a prime just once regardless of its multiplicity.
* H3 asks for an O(n/k³) bound on the number of primes above n with at
  least k hits, uniformly for sufficiently large k. It allows a linear
  number of primes at each fixed level and says nothing about low levels.

Doubling the multiplicity threshold gives a geometric bound for the
second moment above K. Both arithmetic hypotheses concern finite sets
of primes and require no products of partition numbers or pair sums.
-/

namespace OMA.R_Erdos1106_erdos_1106_parts_ii_R2_H2_R1

open Finset Filter

/-- Primes have density zero. -/
def H1 : Prop :=
  ∀ d : ℕ, ∀ᶠ n : ℕ in atTop, d * Nat.primeCounting n < n

/-- For every desired density, a sufficiently large fixed multiple of
n cuts off all but that density of distinct repeated primes. -/
def H2 : Prop :=
  ∀ d : ℕ, ∃ a : ℕ, 0 < a ∧ ∀ᶠ n : ℕ in atTop, ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ a * n < q ∧
      2 ≤ #((Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i))) →
    d * #S < n

/-- Uniform cubic decay of the count of primes with many hits. -/
def H3 : Prop :=
  ∃ C k₀ : ℕ, ∀ᶠ n : ℕ in atTop, ∀ k : ℕ, k₀ ≤ k → ∀ S : Finset ℕ,
    (∀ q ∈ S, Nat.Prime q ∧ n < q ∧
      k ≤ #((Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i))) →
    k ^ 3 * #S ≤ C * n

theorem prime_density : H1 := by
  intro d
  have hcast : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop
  have hlog := Real.tendsto_log_atTop.comp hcast
  filter_upwards [hcast.eventually (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num)),
    hlog.eventually (eventually_gt_atTop ((d : ℝ) * (Real.log 4 + 1))),
    eventually_gt_atTop (1 : ℕ)] with n hπ hlarge hn
  rw [Nat.floor_natCast] at hπ
  change (d : ℝ) * (Real.log 4 + 1) < Real.log n at hlarge
  have hpos : 0 < Real.log n := Real.log_pos (by exact_mod_cast hn)
  have h : (d : ℝ) * (Nat.primeCounting n : ℝ) < n := by
    refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left hπ (Nat.cast_nonneg d)) ?_
    rw [← mul_div_assoc, div_lt_iff₀ hpos, ← mul_assoc, mul_comm (n : ℝ)]
    exact mul_lt_mul_of_pos_right hlarge (by exact_mod_cast (show 0 < n by omega))
  exact_mod_cast h

/-- Split off the part of a second moment above a threshold. -/
lemma split_squares (S : Finset ℕ) (f : ℕ → ℕ) (k : ℕ) :
    ∑ q ∈ S, f q ^ 2 ≤ k ^ 2 * #S +
      ∑ q ∈ S.filter (fun q => k ≤ f q), f q ^ 2 := by
  rw [mul_comm (k ^ 2), ← smul_eq_mul, ← sum_const, sum_filter, ← sum_add_distrib]
  refine sum_le_sum fun q _ => ?_
  split_ifs with h
  · exact Nat.le_add_left _ _
  · rw [add_zero]
    exact Nat.pow_le_pow_left (le_of_not_ge h) _

/-- Dyadic summation without division. On the first band the cost is at
most 4M/k, and the estimate for the remaining bands starts at 2k. -/
lemma square_tail (S : Finset ℕ) (f : ℕ → ℕ) (M k L : ℕ)
    (hk : 0 < k) (hL : ∀ q ∈ S, f q < k + L)
    (hcount : ∀ t : ℕ, k ≤ t → t ^ 3 * #(S.filter (fun q => t ≤ f q)) ≤ M) :
    k * (∑ q ∈ S.filter (fun q => k ≤ f q), f q ^ 2) ≤ 8 * M := by
  induction L generalizing k with
  | zero =>
    have hempty : S.filter (fun q => k ≤ f q) = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      intro q hq
      obtain ⟨hqS, hqk⟩ := mem_filter.mp hq
      have := hL q hqS
      omega
    simp [hempty]
  | succ L ih =>
    have ht := ih (2 * k) (by omega)
      (fun q hq => by have := hL q hq; omega)
      (fun t ht => hcount t (by omega))
    have hb := split_squares (S.filter (fun q => k ≤ f q)) f (2 * k)
    have he : (S.filter (fun q => k ≤ f q)).filter (fun q => 2 * k ≤ f q) =
        S.filter (fun q => 2 * k ≤ f q) := by
      ext q
      simp only [mem_filter]
      exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, le_trans (by omega : k ≤ 2 * k) h.2⟩, h.2⟩⟩
    rw [he] at hb
    refine (Nat.mul_le_mul_left k hb).trans ?_
    rw [mul_add]
    have hfirst : k * ((2 * k) ^ 2 * #(S.filter (fun q => k ≤ f q))) ≤ 4 * M := by
      calc
        _ = 4 * (k ^ 3 * #(S.filter (fun q => k ≤ f q))) := by ring
        _ ≤ _ := Nat.mul_le_mul_left 4 (hcount k le_rfl)
    rw [mul_assoc] at ht
    omega

/-- A singleton or empty fibre contributes nothing. -/
lemma pairs_le_square (A : Finset ℕ) :
    (∑ i ∈ A, #(A.filter (i < ·))) ≤ if 2 ≤ #A then #A ^ 2 else 0 := by
  split_ifs with h
  · calc
      _ ≤ ∑ _i ∈ A, #A := sum_le_sum fun i _ => card_filter_le _ _
      _ = _ := by rw [sum_const, smul_eq_mul, sq]
  · refine le_of_eq (sum_eq_zero fun i hi => card_eq_zero.mpr ?_)
    apply eq_empty_iff_forall_notMem.mpr
    intro j hj
    obtain ⟨hjA, hij⟩ := mem_filter.mp hj
    exact hij.ne (card_le_one.mp (by omega : #A ≤ 1) i hi j hjA)

theorem main : H1 → H2 → H3 → OMA.R_Erdos1106_erdos_1106_parts_ii_R2.H2 := by
  rintro hπ hfar ⟨C, k₀, hmany⟩
  let K := k₀ + 16 * C + 2
  let d := 4 * K ^ 2
  obtain ⟨a, ha, hcut⟩ := hfar d
  have hnear : ∀ᶠ n : ℕ in atTop, d * Nat.primeCounting (a * n) < n := by
    obtain ⟨N, hN⟩ := eventually_atTop.1 (hπ (a * d))
    filter_upwards [eventually_ge_atTop N] with n hn
    have hb := hN (a * n) (hn.trans (Nat.le_mul_of_pos_left n ha))
    rw [mul_assoc] at hb
    exact lt_of_mul_lt_mul_left hb (Nat.zero_le a)
  filter_upwards [hnear, hcut, hmany] with n hn hfar' hmany'
  rw [OMA.R_Erdos1106_erdos_1106_parts_ii_R2.sum_pairs_eq]
  let P := (∏ i ∈ Icc 1 n, Nat.partitionNumber i).primeFactors.filter (n < ·)
  let A := fun q : ℕ => (Icc 1 n).filter (fun i => q ∣ Nat.partitionNumber i)
  let f := fun q : ℕ => #(A q)
  let S := P.filter (fun q => 2 ≤ f q)
  have hs (q : ℕ) (hq : q ∈ S) : Nat.Prime q ∧ n < q ∧ 2 ≤ f q := by
    obtain ⟨hp, hf⟩ := mem_filter.mp hq
    obtain ⟨hprime, hgt⟩ := mem_filter.mp hp
    exact ⟨(Nat.mem_primeFactors.mp hprime).1, hgt, hf⟩
  have hsmall : 2 * (K ^ 2 * #S) < n := by
    let T := S.filter (a * n < ·)
    have ht : d * #T < n := by
      apply hfar'
      intro q hq
      obtain ⟨hqS, hqT⟩ := mem_filter.mp hq
      exact ⟨(hs q hqS).1, hqT, (hs q hqS).2.2⟩
    have hsub : S ⊆ Nat.primesLE (a * n) ∪ T := by
      intro q hq
      rcases le_or_gt q (a * n) with h | h
      · exact mem_union_left _ (Nat.mem_primesLE.mpr ⟨h, (hs q hq).1⟩)
      · exact mem_union_right _ (mem_filter.mpr ⟨hq, h⟩)
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    rw [Nat.primesLE_card_eq_primeCounting] at hc
    have hd := Nat.mul_le_mul_left d hc
    rw [mul_add] at hd
    have : d * #S < n + n := hd.trans_lt (Nat.add_lt_add hn ht)
    dsimp [d] at this
    rw [mul_assoc] at this
    omega
  have hlarge : 2 * (∑ q ∈ S.filter (fun q => K ≤ f q), f q ^ 2) ≤ n := by
    have hk : 0 < K := by unfold K; omega
    have ht := square_tail S f (C * n) K n hk (by
      intro q _
      have hb : f q ≤ n :=
        (card_filter_le (Icc 1 n) (fun i => q ∣ Nat.partitionNumber i)).trans (by simp)
      exact hb.trans_lt (Nat.lt_add_of_pos_left hk)) (by
      intro t ht
      apply hmany' t (by unfold K at ht; omega)
      intro q hq
      obtain ⟨hqS, hqt⟩ := mem_filter.mp hq
      exact ⟨(hs q hqS).1, (hs q hqS).2.1, hqt⟩)
    apply le_of_mul_le_mul_left _ hk
    rw [mul_left_comm K]
    refine (Nat.mul_le_mul_left 2 ht).trans ?_
    rw [← mul_assoc, ← mul_assoc]
    exact Nat.mul_le_mul_right n (by unfold K; omega)
  calc
    _ ≤ ∑ q ∈ P, if 2 ≤ f q then f q ^ 2 else 0 :=
      sum_le_sum fun q _ => pairs_le_square (A q)
    _ = ∑ q ∈ S, f q ^ 2 := (Finset.sum_filter (fun q => 2 ≤ f q) (fun q => f q ^ 2)).symm
    _ ≤ _ := split_squares S f K
    _ < n := by omega

end OMA.R_Erdos1106_erdos_1106_parts_ii_R2_H2_R1
