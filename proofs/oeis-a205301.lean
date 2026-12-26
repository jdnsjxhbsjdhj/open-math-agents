import OMAStatements.S_oeis_a205301

open Finset OMA.S_oeis_a205301

namespace A205301

private lemma window_pos (x : ℕ) (hx : 2 ≤ x) : 1 ≤ (primeWindow x).card := by
  obtain ⟨p, hp, hlo, hhi⟩ := Nat.exists_prime_lt_and_le_two_mul (x / 2) (by omega)
  exact Finset.card_pos.mpr ⟨p, mem_filter.mpr ⟨Nat.mem_primesLE.mpr ⟨by omega, hp⟩, hlo⟩⟩

-- Bertrand reserves rank one for 2. Distinct larger Ramanujan primes
-- below x therefore use distinct ranks in the interval [2, #window].
private lemma rank_bound (s : Finset ℕ) (x : ℕ) (hx : 2 ≤ x)
    (hs : ∀ p ∈ s, IsRamanujanPrime p ∧ 2 < p ∧ p ≤ x) :
    s.card + 1 ≤ (primeWindow x).card := by
  have ranks : ∀ p ∈ s, ∃ r : ℕ,
      IsLeast {a : ℕ | ∀ y ≥ a, r + 1 ≤ (primeWindow y).card} p :=
    fun p hp => (hs p hp).1.2
  choose! r hr using ranks
  have hcard : s.card ≤ (Ico 1 (primeWindow x).card).card := by
    refine card_le_card_of_injOn r ?_ ?_
    · intro p hp
      obtain ⟨_, hp2, hpx⟩ := hs p hp
      refine mem_Ico.mpr ⟨?_, (hr p hp).1 x hpx⟩
      by_contra! he
      have heq : r p = 0 := by omega
      have hle : p ≤ 2 := (hr p hp).2 (by
        intro y hy
        rw [heq]
        exact window_pos y hy)
      omega
    · intro p hp q hq he
      have h := hr p hp
      rw [he] at h
      exact h.unique (hr q hq)
  rw [Nat.card_Ico] at hcard
  have := window_pos x hx
  omega

-- Reflect the smaller summands about k. The two sets can overlap only at k.
private lemma twice_partitions_le_window (k : ℕ) (hk : 2 < k) :
    2 * partitions k ≤ (primeWindow (2 * k)).card := by
  classical
  let s := (range (k + 1)).filter fun p =>
    IsRamanujanPrime p ∧ IsRamanujanPrime (2 * k - p)
  let f := fun p : ℕ => 2 * k - p
  have hs (p : ℕ) (hp : p ∈ s) :
      p ≤ k ∧ IsRamanujanPrime p ∧ IsRamanujanPrime (f p) := by
    obtain ⟨hl, hr⟩ := mem_filter.mp hp
    exact ⟨Nat.lt_succ_iff.mp (mem_range.mp hl), hr⟩
  have hgt (p : ℕ) (hp : p ∈ s) : 2 < p := by
    obtain ⟨_, hp', hq⟩ := hs p hp
    have := hp'.1.two_le
    have ho := hq.1.eq_two_or_odd
    dsimp [f] at ho
    omega
  have him : (s.image f).card = s.card := by
    apply card_image_of_injOn
    intro p hp q hq he
    have hp' := (hs p hp).1
    have hq' := (hs q hq).1
    dsimp [f] at he
    omega
  have hint : (s ∩ s.image f).card ≤ 1 := by
    apply card_le_one_iff_subset_singleton.mpr
    refine ⟨k, ?_⟩
    intro p hp
    obtain ⟨hps, hpi⟩ := mem_inter.mp hp
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hpi
    have hq' := (hs q hq).1
    have hp' := (hs (f q) hps).1
    rw [mem_singleton]
    dsimp [f] at hp' ⊢
    omega
  have hu : (s ∪ s.image f).card + 1 ≤ (primeWindow (2 * k)).card := by
    apply rank_bound _ _ (by omega)
    intro p hp
    rcases mem_union.mp hp with h | h
    · obtain ⟨hle, hr, _⟩ := hs p h
      exact ⟨hr, hgt p h, by omega⟩
    · obtain ⟨q, hq, rfl⟩ := mem_image.mp h
      obtain ⟨hle, _, hr⟩ := hs q hq
      refine ⟨hr, ?_⟩
      dsimp [f]
      omega
  have := card_union_add_card_inter s (s.image f)
  change 2 * s.card ≤ _
  omega

-- The product of the primes in (k, 2k] divides the central binomial coefficient.
private lemma window_power (k : ℕ) (hk : 0 < k) :
    (k + 1) ^ (primeWindow (2 * k)).card < 4 ^ k := by
  have spec (p : ℕ) (hp : p ∈ primeWindow (2 * k)) :
      p.Prime ∧ k < p ∧ p ≤ 2 * k := by
    obtain ⟨h, h'⟩ := mem_filter.mp hp
    obtain ⟨hle, hpr⟩ := Nat.mem_primesLE.mp h
    exact ⟨hpr, by omega, hle⟩
  have hdvd : (∏ p ∈ primeWindow (2 * k), p) ∣ k.centralBinom := by
    refine prod_primes_dvd _ (fun p hp => (spec p hp).1.prime) ?_
    intro p hp
    obtain ⟨hpr, hlo, hhi⟩ := spec p hp
    rw [Nat.centralBinom_eq_two_mul_choose]
    exact hpr.dvd_choose hlo (by omega) hhi
  calc
    _ = ∏ _p ∈ primeWindow (2 * k), (k + 1) := by rw [prod_const]
    _ ≤ ∏ p ∈ primeWindow (2 * k), p :=
      prod_le_prod (fun _ _ => Nat.zero_le _) (fun p hp => (spec p hp).2.1)
    _ ≤ k.centralBinom := Nat.le_of_dvd (Nat.centralBinom_pos k) hdvd
    _ < 4 ^ k := Nat.centralBinom_lt_four_pow hk.ne'

private lemma obstruction (k : ℕ) (hk : 0 < k) : (k + 1) ^ partitions k < 2 ^ k := by
  classical
  by_cases h : k ≤ 2
  · have hc : partitions k ≤ k - 1 := by
      unfold partitions
      have hsub : ((range (k + 1)).filter fun p =>
          IsRamanujanPrime p ∧ IsRamanujanPrime (2 * k - p)) ⊆ Icc 2 k := by
        intro p hp
        obtain ⟨ha, hb⟩ := mem_filter.mp hp
        exact mem_Icc.mpr ⟨hb.1.1.two_le, Nat.lt_succ_iff.mp (mem_range.mp ha)⟩
      have hcard := card_le_card hsub
      rw [Nat.card_Icc] at hcard
      omega
    rcases (show k = 1 ∨ k = 2 by omega) with rfl | rfl
    · rw [show partitions 1 = 0 by omega]
      decide
    · exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 2 + 1) hc) (by decide)
  have hpow : ((k + 1) ^ partitions k) ^ 2 < (2 ^ k) ^ 2 := by
    rw [pow_right_comm 2 k 2, ← pow_mul, Nat.mul_comm (partitions k) 2]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by omega)
      (twice_partitions_le_window k (by omega))) (window_power k hk)
  exact lt_of_not_ge fun hle => hpow.not_ge (Nat.pow_le_pow_left hle 2)

-- An explicit witness ensures that the infimum is attained for every n.
private lemma bound_spec (n : ℕ) : (lowerBound n + 1) ^ n < 2 ^ lowerBound n := by
  apply Nat.sInf_mem (s := {k : ℕ | (k + 1) ^ n < 2 ^ k})
  let a := 2 * (n + 1)
  have h : a * n + 1 < 2 ^ a := by
    dsimp [a]
    nlinarith [Nat.two_mul_sq_add_one_le_two_pow_two_mul (n + 1)]
  refine ⟨2 ^ a - 1, ?_⟩
  change (2 ^ a - 1 + 1) ^ n < 2 ^ (2 ^ a - 1)
  rw [Nat.sub_add_cancel (by omega), ← pow_mul, Nat.pow_lt_pow_iff_right Nat.one_lt_two]
  omega

private lemma bound_strictMono : StrictMono lowerBound := by
  apply strictMono_nat_of_lt_succ
  intro n
  have h := bound_spec (n + 1)
  cases he : lowerBound (n + 1) with
  | zero => simp [he] at h
  | succ k =>
    rw [he, pow_succ, pow_succ 2 k] at h
    apply Nat.lt_succ_of_le
    apply Nat.sInf_le
    change (k + 1) ^ n < 2 ^ k
    apply (Nat.mul_lt_mul_right Nat.two_pos).mp
    exact lt_of_le_of_lt (Nat.mul_le_mul (Nat.pow_le_pow_left (by omega) _) (by omega)) h

private lemma log_estimate (n : ℕ) :
    n * Nat.log 2 (2 * n + 1) < lowerBound n := by
  let k := lowerBound n
  have h : (k + 1) ^ n < 2 ^ k := bound_spec n
  have hk : k ≠ 0 := by
    intro he
    simp [he] at h
  have hn : n < k := (Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp
    (lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2 ≤ k + 1) n) h)
  have hkn : 2 * n ≤ k := by
    by_cases hsmall : k ≤ 2
    · omega
    have hpow : 2 ^ (2 * n) < 2 ^ k := by
      rw [pow_mul]
      exact lt_of_le_of_lt (Nat.pow_le_pow_left (by omega : 2 ^ 2 ≤ k + 1) n) h
    exact ((Nat.pow_lt_pow_iff_right Nat.one_lt_two).mp hpow).le
  change n * Nat.log 2 (2 * n + 1) < k
  rw [Nat.mul_comm, ← Nat.pow_lt_pow_iff_right Nat.one_lt_two, pow_mul]
  exact lt_of_le_of_lt (Nat.pow_le_pow_left
    ((Nat.pow_log_le_self 2 (Nat.succ_ne_zero (2 * n))).trans (by omega)) n) h

end A205301

open A205301

theorem OMA.solution : type_of% @OMA.S_oeis_a205301.main := by
  refine ⟨bound_strictMono, log_estimate, obstruction, ?_⟩
  intro n k h
  obtain ⟨hk, rfl⟩ := h.1
  exact Nat.sInf_le (s := {m : ℕ | (m + 1) ^ partitions k < 2 ^ m}) (obstruction k hk)
