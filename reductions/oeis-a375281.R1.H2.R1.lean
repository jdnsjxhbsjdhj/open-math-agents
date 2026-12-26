import OMAReductions.R_oeis_a375281_R1

/-!
# A375281: bounded numbers of distinct prime factors force coverage

If no term has a sufficiently long initial segment of primes as its exact
support, the number of distinct prime factors tends to infinity. In fact
any bounded subsequence of these counts would give arbitrarily large
primorial supports, even when the primes in those terms vary without bound.

We use the greedy comparison from @MBimrose's R1 and the complement idea
from @vavo's R2. Applying the complement twice strictly reduces the number
of prime factors in a sparse support. The second complement, if small in
value, makes the first complement compatible with a fixed large primorial.
-/

-- Credit: @tibbar213
namespace OMA.R_oeis_a375281_R1_H2_R1

open OMA.S_oeis_a375281 OMA.R_oeis_a375281_R1 Nat Finset Filter

variable {a : ℕ → ℕ} {n r : ℕ}

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/cb014efe7688efc5613222cf46bb46a1b352520f/reductions/oeis-a375281.R2.lean#L166-L194 (via LTS Wiki)
-- Adapted from @vavo's complement lemma and the adjacency argument of @jh005479-sudo.
private theorem complement (ha : IsLexEarliest a) (hr : r ∈ (a n).primeFactors)
    (top : (a n).primeFactors ⊆ primesLE r)
    (ne : (a n).primeFactors.card ≠ (primesLE r \ (a n).primeFactors).card) :
    ∃ j, (a j).primeFactors = primesLE r \ (a n).primeFactors := by
  let S := primesLE r \ (a n).primeFactors
  let x := ∏ t ∈ S, t
  have primeS : ∀ t ∈ S, Nat.Prime t :=
    fun _ h => (mem_primesLE.mp (mem_sdiff.mp h).1).2
  have pos : 0 < x := prod_pos fun t h => (primeS t h).pos
  have pf : x.primeFactors = S := Nat.primeFactors_prod primeS
  have adj : Adj (a n) x := by
    refine ⟨by rwa [pf], r, rad_mul_of_union (ha.1.1 _).ne' pos.ne' ?_⟩
    rw [pf, union_sdiff_of_subset top]
  have sub : S ⊆ (a (n+1)).primeFactors := by
    obtain ⟨_, b, h⟩ := ha.1.2.2 n
    unfold rad at h
    rw [primeFactors_mul (ha.1.1 _).ne' (ha.1.1 _).ne'] at h
    have e := congrArg Nat.primeFactors h
    rw [Nat.primeFactors_prod (fun p hp => (mem_union.mp hp).elim
        Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors), primeFactors_primorial] at e
    have rb : r ∈ primesLE b := by rw [← e]; exact mem_union_left _ hr
    intro p hp
    obtain ⟨hpr, hout⟩ := mem_sdiff.mp hp
    have pb := primesLE_mono (mem_primesLE.mp rb).1 hpr
    rw [← e] at pb
    exact (mem_union.mp pb).resolve_left hout
  have ub : x ≤ a (n+1) :=
    Nat.le_of_dvd (ha.1.1 _) (dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ sub)
      (a (n+1)).prod_primeFactors_dvd)
  by_cases used : ∃ i ≤ n, a i = x
  · obtain ⟨i, _, hi⟩ := used
    exact ⟨i, by rwa [hi]⟩
  push Not at used
  have eq := le_antisymm (next_le_of_adj_unused ha pos adj used) ub
  exact ⟨n+1, by rwa [eq]⟩

private theorem wide (b k : ℕ) : ∃ c ≥ b, k < (primesLE c).card := by
  simpa only [primesLE_card_eq_primeCounting] using
    ((eventually_ge_atTop b).and (tendsto_primeCounting.eventually_gt_atTop k)).exists

private theorem escapes (ha : IsLexEarliest a) (m : ℕ) : ∃ N, ∀ n ≥ N, m < a n := by
  have h : Tendsto a atTop atTop := by
    simpa only [Nat.cofinite_eq_atTop] using ha.1.2.1.tendsto_cofinite
  exact eventually_atTop.1 (h.eventually_gt_atTop m)

private theorem smooth {x b : ℕ} (h : x ≤ b) : x.primeFactors ⊆ primesLE b :=
  fun _ hp => mem_primesLE.mpr ⟨(le_of_mem_primeFactors hp).trans h, prime_of_mem_primeFactors hp⟩

private theorem maximal {x : ℕ} (h : x.primeFactors.Nonempty) :
    ∃ r ∈ x.primeFactors, x.primeFactors ⊆ primesLE r :=
  ⟨_, max'_mem _ h, fun _ hp => mem_primesLE.mpr ⟨le_max' _ _ hp, prime_of_mem_primeFactors hp⟩⟩

/-- A missing primorial cannot be compatible with late terms. -/
private theorem avoids (ha : IsLexEarliest a) (b : ℕ) (miss : ∀ i, a i ≠ primorial b) :
    ∃ N, ∀ n ≥ N, ∀ t, (a n).primeFactors ∪ primesLE b = primesLE t →
      (a n).primeFactors.card = (primesLE b).card := by
  obtain ⟨N, big⟩ := escapes ha (primorial b)
  refine ⟨N, ?_⟩
  intro n hn t h
  by_contra ne
  have pos := Nat.pos_of_ne_zero (primorial_ne_zero b)
  apply (big (n+1) (by omega)).not_ge
  refine next_le_of_adj_unused ha pos ⟨?_, t, rad_mul_of_union (ha.1.1 _).ne' pos.ne' ?_⟩
    (fun i _ => miss i)
  · rwa [primeFactors_primorial]
  · rwa [primeFactors_primorial]

/-- Two complements remove the largest prime, possibly along with others. -/
private theorem twice {s d : Finset ℕ} {t : ℕ} (hr : r ∈ s)
    (hd : d = primesLE r \ s) (ht : t ∈ d) :
    primesLE t \ d ⊂ s := by
  have tr := (mem_primesLE.mp (mem_sdiff.mp (hd ▸ ht)).1).1
  have ne : t ≠ r := by
    intro e
    exact (mem_sdiff.mp (hd ▸ ht)).2 (e.symm ▸ hr)
  have sub : primesLE t \ d ⊆ s := by
    intro q hq
    obtain ⟨hqt, out⟩ := mem_sdiff.mp hq
    by_contra absent
    apply out
    rw [hd]
    exact mem_sdiff.mpr ⟨primesLE_mono tr hqt, absent⟩
  refine (ssubset_iff_of_subset sub).mpr ⟨r, hr, ?_⟩
  intro mem
  have := (mem_primesLE.mp (mem_sdiff.mp mem).1).1
  omega

/-- If large primorials are absent, even the sparsest late terms have
arbitrarily many distinct prime factors. -/
theorem rank_grows (ha : IsLexEarliest a) (L : ℕ)
    (miss : ∀ b ≥ L, ∀ i, a i ≠ primorial b) (k : ℕ) :
    ∃ N, ∀ n ≥ N, k ≤ (a n).primeFactors.card := by
  induction k with
  | zero => exact ⟨0, fun _ _ => Nat.zero_le _⟩
  | succ k ih =>
    obtain ⟨I, low⟩ := ih
    -- Every term with fewer than k prime factors is bounded by w.
    obtain ⟨w, hw, wk⟩ := wide (L + (range I).sup a) k
    obtain ⟨J, avoidW⟩ := avoids ha w (miss w (by omega))
    -- A much larger cutoff permits two applications of the complement.
    let cap := (range J).sup (fun i => (a i).primeFactors.card)
    obtain ⟨b, bw, big⟩ := wide w (cap + 2*k + (primesLE w).card)
    obtain ⟨N, avoidB⟩ := avoids ha b (miss b (by omega))
    refine ⟨N, ?_⟩
    intro n hn
    by_contra! few
    have outside : ¬ (a n).primeFactors ⊆ primesLE b := by
      intro sub
      have := avoidB n hn b (union_eq_right.mpr sub)
      omega
    obtain ⟨p, hp, hpout⟩ := Finset.not_subset.mp outside
    obtain ⟨r, hr, top⟩ := maximal ⟨p, hp⟩
    have br : b < r := by
      by_contra! h
      exact hpout (primesLE_mono h (top hp))
    have size := card_le_card (primesLE_mono br.le)
    have dc := card_sdiff_of_subset top
    obtain ⟨j, eq⟩ := complement ha hr top (by omega)
    have large : cap + k + (primesLE w).card < (a j).primeFactors.card := by
      rw [eq]
      omega
    have late : J ≤ j := by
      by_contra! h
      have : (a j).primeFactors.card ≤ cap := le_sup (f := fun i => (a i).primeFactors.card)
        (mem_range.mpr h)
      omega
    obtain ⟨t, ht, topD⟩ := maximal (card_pos.mp (by omega : 0 < (a j).primeFactors.card))
    have wt : w ≤ t := by
      by_contra! h
      have := card_le_card (topD.trans (primesLE_mono h.le))
      omega
    have smaller := card_lt_card (twice hr eq ht)
    obtain ⟨i, eq'⟩ := complement ha ht topD (by omega)
    have early : i < I := by
      by_contra! h
      have bound := low i h
      rw [eq'] at bound
      omega
    have small : primesLE t \ (a j).primeFactors ⊆ primesLE w := by
      have bound := le_sup (f := a) (mem_range.mpr early)
      rw [← eq']
      exact smooth (by omega)
    have union : (a j).primeFactors ∪ primesLE w = primesLE t := by
      refine Subset.antisymm (union_subset topD (primesLE_mono wt)) ?_
      intro q hq
      by_cases mem : q ∈ (a j).primeFactors
      · exact mem_union_left _ mem
      · exact mem_union_right _ (small (mem_sdiff.mpr ⟨hq, mem⟩))
    have := avoidW j late t union
    omega

private theorem recurrent_of_full (ha : IsLexEarliest a)
    (full : ∀ L, ∃ b ≥ L, ∃ i, a i = primorial b) :
    ∀ m, 1 ≤ m → ∀ N, ∃ j, N ≤ j ∧ m < a j ∧ Adj (a j) m := by
  intro m hm N
  obtain ⟨p, hp, prime⟩ := Nat.exists_infinite_primes (m + (range N).sup a + 1)
  obtain ⟨b, hb, i, hi⟩ := full p
  have hpf : (a i).primeFactors = primesLE b := by rw [hi, primeFactors_primorial]
  have mem : p ∈ (a i).primeFactors := by
    rw [hpf]
    exact mem_primesLE.mpr ⟨hb, prime⟩
  have le := le_of_mem_primeFactors mem
  have late : N ≤ i := by
    by_contra! lt
    have := le_sup (f := a) (mem_range.mpr lt)
    omega
  have sub : m.primeFactors ⊆ (a i).primeFactors := by
    rw [hpf]
    exact smooth (by omega)
  have strict : m.primeFactors ⊂ (a i).primeFactors := by
    refine (ssubset_iff_of_subset sub).mpr ⟨p, mem, ?_⟩
    intro h
    have := le_of_mem_primeFactors h
    omega
  refine ⟨i, late, by omega, (card_lt_card strict).ne', b,
    rad_mul_of_union (ha.1.1 _).ne' (by omega) ?_⟩
  rwa [union_eq_left.mpr sub]
/-- The same bound on the number of distinct prime factors may be attained
with completely different sets of primes at different indices. -/
theorem recurring (ha : IsLexEarliest a) (K : ℕ)
    (often : ∀ N, ∃ n ≥ N, (a n).primeFactors.card ≤ K) :
    ∀ m, 1 ≤ m → ∀ N, ∃ j, N ≤ j ∧ m < a j ∧ Adj (a j) m := by
  have full : ∀ L, ∃ b ≥ L, ∃ i, a i = primorial b := by
    by_contra! fail
    obtain ⟨L, miss⟩ := fail
    obtain ⟨N, big⟩ := rank_grows ha L miss (K+1)
    obtain ⟨n, hn, few⟩ := often N
    have := big n hn
    omega
  exact recurrent_of_full ha full

/-- If primorials stop appearing, the next term is bounded exponentially
in the largest prime factor. Bertrand gives a fresh, strictly larger support. -/
private theorem next_bound (ha : IsLexEarliest a) {L : ℕ}
    (miss : ∀ b ≥ L, ∀ i, a i ≠ primorial b)
    (hr : r ∈ (a n).primeFactors) (top : (a n).primeFactors ⊆ primesLE r)
    (lr : L ≤ r) : a (n+1) ≤ 2 ^ (4*r) := by
  obtain ⟨p, prime, rp, hp⟩ := Nat.exists_prime_lt_and_le_two_mul r
    (prime_of_mem_primeFactors hr).ne_zero
  have sub : (a n).primeFactors ⊆ primesLE p := top.trans (primesLE_mono rp.le)
  have strict : (a n).primeFactors ⊂ primesLE p := by
    refine (ssubset_iff_of_subset sub).mpr ⟨p, mem_primesLE.mpr ⟨le_rfl, prime⟩, ?_⟩
    exact fun h => rp.not_ge (mem_primesLE.mp (top h)).1
  have pos := Nat.pos_of_ne_zero (primorial_ne_zero p)
  have adj : Adj (a n) (primorial p) := by
    refine ⟨?_, p, rad_mul_of_union (ha.1.1 _).ne' pos.ne' ?_⟩
    · rw [primeFactors_primorial]
      exact (card_lt_card strict).ne
    · rw [primeFactors_primorial, union_eq_right.mpr sub]
  calc
    a (n+1) ≤ primorial p := next_le_of_adj_unused ha pos adj (fun i _ => miss p (by omega) i)
    _ ≤ 4^p := primorial_le_four_pow p
    _ = 2^(2*p) := by rw [pow_mul]; rfl
    _ ≤ 2^(4*r) := Nat.pow_le_pow_right (by decide) (by omega)

/-- A large jump out of x makes x a bounded multiple of its largest
prime factor. Every remaining prime divides the bounded cofactor. -/
private theorem cofactor (ha : IsLexEarliest a) (hr : r ∈ (a n).primeFactors)
    {B : ℕ} (small : a n ≤ B*r) :
    (a n).primeFactors.card ≤ (primesLE B).card + 1 := by
  obtain ⟨q, eq⟩ := dvd_of_mem_primeFactors hr
  have rp := prime_of_mem_primeFactors hr
  have bound : q ≤ B := by
    rw [eq, mul_comm B r] at small
    exact Nat.le_of_mul_le_mul_left small rp.pos
  have nq : q ≠ 0 := by
    intro h
    have hx := ha.1.1 n
    rw [eq, h, mul_zero] at hx
    omega
  rw [eq, primeFactors_mul rp.ne_zero nq, rp.primeFactors, singleton_union]
  exact (card_insert_le _ _).trans (Nat.add_le_add_right (card_le_card (smooth bound)) 1)

/-- Missing all large primorials forces every sufficiently late jump to
be subexponential in its starting value, at any fixed exponential rate. -/
theorem subexponential (ha : IsLexEarliest a) (L : ℕ)
    (miss : ∀ b ≥ L, ∀ i, a i ≠ primorial b) (C : ℕ) :
    ∃ N, ∀ n ≥ N, C * Nat.log 2 (a (n+1)) < a n := by
  let B := C*4 + L
  obtain ⟨N, many⟩ := rank_grows ha L miss ((primesLE B).card + 2)
  refine ⟨N, ?_⟩
  intro n hn
  have size := many n hn
  obtain ⟨r, hr, top⟩ := maximal (card_pos.mp (by omega : 0 < (a n).primeFactors.card))
  have lr : L ≤ r := by
    by_contra! lt
    have := card_le_card (top.trans (primesLE_mono (show r ≤ B by unfold B; omega)))
    omega
  have bound := next_bound ha miss hr top lr
  have power := Nat.pow_log_le_self 2 (ha.1.1 (n+1)).ne'
  have hlog := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (power.trans bound)
  by_contra! small
  have h : a n ≤ B*r := calc
    a n ≤ C * Nat.log 2 (a (n+1)) := small
    _ ≤ C * (4*r) := Nat.mul_le_mul_left C hlog
    _ ≤ B*r := by rw [← mul_assoc]; exact Nat.mul_le_mul_right _ (Nat.le_add_right _ _)
  have := cofactor ha hr h
  omega

/-- Infinitely often a descent lands below a constant times the binary
logarithm of the starting value. -/
def H1 : Prop := ∀ a : ℕ → ℕ, IsLexEarliest a → ∃ C : ℕ, ∀ N : ℕ, ∃ n ≥ N,
  a (n+1) < a n ∧ a (n+1) ≤ C * Nat.log 2 (a n)

/-- After each sufficiently late descent, the old value is at most a
fixed power of the value one step after the trough. -/
def H2 : Prop := ∀ a : ℕ → ℕ, IsLexEarliest a → ∃ D N : ℕ, ∀ n ≥ N,
  a (n+1) < a n → a n ≤ a (n+2) ^ D

theorem main : H1 → H2 → OMA.R_oeis_a375281_R1.H2 := by
  intro falls rebound a ha
  obtain ⟨C, often⟩ := falls a ha
  obtain ⟨D, M, recover⟩ := rebound a ha
  have full : ∀ L, ∃ b ≥ L, ∃ i, a i = primorial b := by
    by_contra! fail
    obtain ⟨L, miss⟩ := fail
    obtain ⟨N, slow⟩ := subexponential ha L miss (C * (2*D))
    obtain ⟨J, big⟩ := escapes ha 1
    obtain ⟨n, hn, drop, small⟩ := often (N + M + J)
    let k := Nat.log 2 (a (n+2))
    have hk : 0 < k := Nat.log_pos (by decide) (big (n+2) (by omega))
    have power : 2 ^ Nat.log 2 (a n) ≤ 2 ^ (2*D*k) := calc
      2 ^ Nat.log 2 (a n) ≤ a n := Nat.pow_log_le_self _ (ha.1.1 _).ne'
      _ ≤ a (n+2)^D := recover n (by omega) drop
      _ ≤ (2^(k+1))^D := Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) _).le _
      _ ≤ 2 ^ (2*D*k) := by
        rw [← pow_mul]
        apply Nat.pow_le_pow_right (by decide)
        calc
          (k+1)*D ≤ (2*k)*D := Nat.mul_le_mul_right _ (by omega)
          _ = 2*D*k := by ring
    have bound := (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp power
    have upper := small.trans (Nat.mul_le_mul_left C bound)
    rw [← mul_assoc] at upper
    exact (slow (n+1) (by omega)).not_ge upper
  exact recurrent_of_full ha full

end OMA.R_oeis_a375281_R1_H2_R1
