import FormalConjectures.OEIS.«280864»
import Mathlib.Data.Nat.Prime.Infinite

/-
# A280864 via the positions of primes and prime powers

Credit: @NIGHTPURI

Indices start at zero. H1 is the restriction of Sloane's Conjecture 4
to sufficiently large prime terms (https://oeis.org/A280864). H2 asks for
unbounded prime bases of powers occurring at a position i for which
the open interval from i to the power contains a prime.

If a power occurs before that smaller prime, it must share
its base with its predecessor. Its successor has to take the least
unused positive integer coprime to that base. The lemma early_sweep
gives a finite certificate for the resulting interval of covered values.
No recurrence at a fixed base is assumed.

The argument about first multiples uses the prime-run ideas from
@cybergenesis621's R1. Totality follows the construction by @Genbox.
The earlier block-orientation observations are discussed in the project
notes by @Mapika (in particular 56369) and @ruftyboy (447210).
-/

namespace OMA.R_OeisA280864_conjecture_R3
open OeisA280864 Finset

-- Preliminary lemmas adapted from @cybergenesis621, PR 5213.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30e8ea0fb2b4305a34c7a55551532e474b049db4/reductions/OeisA280864.conjecture.R1.lean
private lemma requiredFactors_prime {x y p : ℕ} (hp : p ∈ requiredFactors x y) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_sdiff.mp hp).1

private lemma forbiddenFactors_prime {x y p : ℕ} (hp : p ∈ forbiddenFactors x y) : p.Prime :=
  Nat.prime_of_mem_primeFactors (Finset.mem_inter.mp hp).1

private lemma disjoint_required_forbidden (x y : ℕ) :
    Disjoint (requiredFactors x y) (forbiddenFactors x y) := by
  rw [Finset.disjoint_left]
  intro p hreq hforb
  exact (Finset.mem_sdiff.mp hreq).2 (Finset.mem_inter.mp hforb).2

private lemma prod_primes_pos (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) :
    0 < ∏ p ∈ S, p := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [Finset.prod_insert ha]
    exact Nat.mul_pos (hS a (Finset.mem_insert_self a t)).pos
      (ih fun p hp => hS p (Finset.mem_insert_of_mem hp))

private lemma prime_dvd_prod_iff {S : Finset ℕ} (hS : ∀ p ∈ S, p.Prime) {q : ℕ} (hq : q.Prime) :
    q ∣ ∏ p ∈ S, p ↔ q ∈ S := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    simp [hq.not_dvd_one]
  | @insert a t ha ih =>
    have ha_prime : a.Prime := hS a (Finset.mem_insert_self a t)
    have ht_prime : ∀ p ∈ t, p.Prime := fun p hp => hS p (Finset.mem_insert_of_mem hp)
    rw [Finset.prod_insert ha, hq.dvd_mul, ih ht_prime, Finset.mem_insert,
      Nat.prime_dvd_prime_iff_eq hq ha_prime]

private lemma followsRule_pos {a : ℕ → ℕ} (ha : FollowsRule a) (n : ℕ) : 0 < a n := by
  match n with
  | 0 => rw [ha.1]; decide
  | 1 => rw [ha.2.1]; decide
  | k + 2 => exact (ha.2.2 (k + 2) (by omega)).1.1

private lemma exists_index_gt_bound {a : ℕ → ℕ} (hinj : Function.Injective a) (K : ℕ) :
    ∃ N : ℕ, ∀ n ≥ N, K < a n := by
  classical
  let s : Finset ℕ := Finset.range (K + 1)
  have hfin : {n : ℕ | a n ≤ K}.Finite := by
    have hsub : {n : ℕ | a n ≤ K} ⊆ a ⁻¹' (s : Set ℕ) := by
      intro n hn
      have hn' : a n ≤ K := hn
      exact Finset.mem_coe.mpr (Finset.mem_range.mpr (by omega))
    exact (s.finite_toSet.preimage (hinj.injOn)).subset hsub
  let t : Finset ℕ := hfin.toFinset
  refine ⟨t.sup id + 1, fun n hn => ?_⟩
  by_contra hle
  push Not at hle
  have hmem : n ∈ t := hfin.mem_toFinset.mpr hle
  have hsup : n ≤ t.sup id := Finset.le_sup (f := id) hmem
  omega

-- Totality, adapted from @Genbox, PR 5573.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/30e8ea0fb2b4305a34c7a55551532e474b049db4/proofs/OeisA280864.conjecture.R1.H1.lean
private lemma available (n : ℕ) (f : ∀ i, i < n → ℕ) (hn : 2 ≤ n) :
    ∃ x, Eligible (f (n - 2) (by omega)) (f (n - 1) (by omega)) x ∧
      ∀ i (hi : i < n), f i hi ≠ x := by
  let B := (Finset.univ : Finset (Fin n)).sup (fun i => f i i.isLt)
  have hB (i : ℕ) (hi : i < n) : f i hi ≤ B :=
    Finset.le_sup (f := fun j : Fin n => f j j.isLt) (mem_univ (⟨i, hi⟩ : Fin n))
  obtain ⟨q, hq, hqp⟩ := Nat.exists_infinite_primes (B + 1)
  let R := requiredFactors (f (n - 2) (by omega)) (f (n - 1) (by omega))
  have hpr : ∀ p ∈ R, p.Prime := fun _ h => requiredFactors_prime h
  have hpos := prod_primes_pos R hpr
  have hlt : B < (∏ p ∈ R, p) * q := lt_of_lt_of_le hq (Nat.le_mul_of_pos_left _ hpos)
  refine ⟨_, ⟨Nat.mul_pos hpos hqp.pos, ?_, ?_⟩, fun i hi => ne_of_lt ((hB i hi).trans_lt hlt)⟩
  · exact fun _ h => dvd_mul_of_dvd_left (dvd_prod_of_mem id h) _
  intro p hp hd
  have hpp := forbiddenFactors_prime hp
  rcases hpp.dvd_mul.mp hd with h|h
  · exact disjoint_left.mp (disjoint_required_forbidden _ _)
      ((prime_dvd_prod_iff hpr hpp).mp h) hp
  have heq := (Nat.prime_dvd_prime_iff_eq hpp hqp).mp h
  have hle := Nat.le_of_mem_primeFactors (mem_inter.mp hp).1
  have := hle.trans (hB (n - 1) (by omega))
  omega

private theorem total : ∃ a : ℕ → ℕ, FollowsRule a := by
  classical
  let step : ∀ (n : ℕ), (∀ i, i < n → ℕ) → ℕ := fun n f =>
    if hn : 2 ≤ n then Nat.find (available n f hn) else if n = 0 then 1 else 2
  let a : ℕ → ℕ := fun n => Nat.strongRecOn n step
  have he (n : ℕ) : a n = step n (fun i _ => a i) := Nat.strongRecOn_eq step n
  refine ⟨a, ?_, ?_, ?_⟩
  · rw [he]; norm_num [step]
  · rw [he]; norm_num [step]
  intro n hn
  let h := available n (fun i _ => a i) hn
  have hh : a n = Nat.find h := by
    rw [he]
    dsimp only [step]
    rw [dif_pos hn]
  unfold GreedyAt UnusedBefore
  rw [hh]
  exact ⟨(Nat.find_spec h).1, (Nat.find_spec h).2,
    fun x hel hnot => Nat.find_min' h ⟨hel, hnot⟩⟩

variable {a : ℕ → ℕ}

/-- A prime divisor is itself a term by the next step. A direct proof
using just deletion of one extraneous new prime from the first multiple.
Compare the stronger first-appearance lemma in R1. -/
private lemma prime_term_from_factor (ha : FollowsRule a) {q j : ℕ}
    (hq : q.Prime) (hd : q ∣ a j) : ∃ k ≤ j + 1, a k = q := by
  classical
  by_cases h2 : q = 2
  · exact ⟨1, by omega, ha.2.1.trans h2.symm⟩
  have hx : ∃ i, q ∣ a i := ⟨j, hd⟩
  let i := Nat.find hx
  have hiq : q ∣ a i := Nat.find_spec hx
  have hi : i ≤ j := Nat.find_min' hx hd
  have hfirst (u : ℕ) (hu : u < i) : ¬q ∣ a u := Nat.find_min hx hu
  have hi2 : 2 ≤ i := by
    by_contra! h
    rcases (show i = 0 ∨ i = 1 by omega) with he|he
    · rw [he, ha.1] at hiq
      exact hq.not_dvd_one hiq
    · rw [he, ha.2.1] at hiq
      exact h2 ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hiq)
  have hg := ha.2.2 i hi2
  have hqnew : q ∈ requiredFactors (a (i - 1)) (a i) :=
    mem_sdiff.mpr ⟨Nat.mem_primeFactors.mpr ⟨hq, hiq, hg.1.1.ne'⟩,
      fun h => hfirst _ (by omega) (Nat.dvd_of_mem_primeFactors h)⟩
  by_cases he : a i = q
  · exact ⟨i, by omega, he⟩
  have hforced : ∀ p ∈ requiredFactors (a (i - 1)) (a i), p ∣ q := by
    intro p hp
    by_contra hpd
    have hpp := requiredFactors_prime hp
    have hpa := Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hp).1
    obtain ⟨v, hv⟩ := hpa
    have hv0 : 0 < v := Nat.pos_of_ne_zero (fun he => by
      have hpos := hg.1.1; rw [hv, he, mul_zero] at hpos; omega)
    have hvq : q ∣ v := by
      rw [hv] at hiq
      rcases hq.dvd_mul.mp hiq with hpq|h
      · have heq := (Nat.prime_dvd_prime_iff_eq hq hpp).mp hpq
        exact (hpd (heq ▸ dvd_refl _)).elim
      exact h
    have hel : Eligible (a (i - 2)) (a (i - 1)) v := by
      refine ⟨hv0, ?_, fun r hr hd => hg.1.2.2 r hr (by rw [hv]; exact dvd_mul_of_dvd_right hd p)⟩
      intro r hr
      have hd := hg.1.2.1 r hr
      rw [hv] at hd
      rcases (requiredFactors_prime hr).dvd_mul.mp hd with hrp|hrv
      · have heq := (Nat.prime_dvd_prime_iff_eq (requiredFactors_prime hr) hpp).mp hrp
        subst r
        exact ((mem_sdiff.mp hp).2 (mem_sdiff.mp hr).1).elim
      exact hrv
    have hu : UnusedBefore a i v := fun u h he => hfirst u h (he.symm ▸ hvq)
    have hle := hg.2.2 v hel hu
    rw [hv] at hle
    exact (show v < p*v by nlinarith [hpp.two_le]).not_ge hle
  have hel : Eligible (a (i - 1)) (a i) q := by
    refine ⟨hq.pos, hforced, ?_⟩
    intro p hp hd
    have ep := (Nat.prime_dvd_prime_iff_eq (forbiddenFactors_prime hp) hq).mp hd
    subst p
    exact (mem_sdiff.mp hqnew).2 (mem_inter.mp hp).2
  have hu : UnusedBefore a (i + 1) q := by
    intro u h heq
    rcases (show u < i ∨ u = i by omega) with hu|rfl
    · exact hfirst u hu (by rw [heq])
    exact he heq
  have hnext := ha.2.2 (i + 1) (by omega)
  unfold GreedyAt at hnext
  rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at hnext
  exact ⟨i + 1, by omega, Nat.le_antisymm (hnext.2.2 _ hel hu)
    (Nat.le_of_dvd hnext.1.1 (hnext.1.2.1 q hqnew))⟩

/-- If a pure prime power arrives before a smaller prime, it must share
its base with the preceding term. -/
private theorem early_end (ha : FollowsRule a) {p e i q : ℕ} (hp : p.Prime)
    (hai : a i = p^e) (hq : q.Prime) (hlt : q < p^e) (hu : UnusedBefore a i q) :
    2 ≤ i ∧ p ∣ a (i - 1) := by
  have hi : 2 ≤ i := by
    have := hq.two_le
    by_contra! h
    rcases (show i = 0 ∨ i = 1 by omega) with rfl|rfl
    · rw [ha.1] at hai; omega
    · rw [ha.2.1] at hai; omega
  refine ⟨hi, ?_⟩
  have hg := ha.2.2 i hi
  by_contra hnp
  have hel : Eligible (a (i - 2)) (a (i - 1)) q := by
    refine ⟨hq.pos, ?_, ?_⟩
    · intro r hr
      have hd := hg.1.2.1 r hr
      rw [hai] at hd
      have hpr := requiredFactors_prime hr
      have heq := (Nat.prime_dvd_prime_iff_eq hpr hp).mp (hpr.dvd_of_dvd_pow hd)
      subst r
      exact (hnp (Nat.dvd_of_mem_primeFactors (mem_sdiff.mp hr).1)).elim
    intro r hr hd
    have heq := (Nat.prime_dvd_prime_iff_eq (forbiddenFactors_prime hr) hq).mp hd
    subst r
    obtain ⟨j, hj, hq'⟩ := prime_term_from_factor ha hq
      (Nat.dvd_of_mem_primeFactors (mem_inter.mp hr).2)
    exact hu j (by omega) hq'
  exact hlt.not_ge (hai ▸ hg.2.2 _ hel hu)

private lemma after_power_end {u v k p e : ℕ} (hp : p.Prime)
    (hu : 0 < u) (hpu : p ∣ u) (hv : v = p^e)
    (hk : 0 < k) (hn : ¬p ∣ k) : Eligible u v k := by
  have heq (q : ℕ) (hq : q ∈ v.primeFactors) : q = p := by
    have hqp := Nat.prime_of_mem_primeFactors hq
    have hd := Nat.dvd_of_mem_primeFactors hq
    rw [hv] at hd
    exact (Nat.prime_dvd_prime_iff_eq hqp hp).mp (hqp.dvd_of_dvd_pow hd)
  refine ⟨hk, ?_, ?_⟩
  · intro q hq
    obtain ⟨hqv, hqu⟩ := mem_sdiff.mp hq
    have he := heq q hqv
    subst q
    exact (hqu (Nat.mem_primeFactors.mpr ⟨hp, hpu, hu.ne'⟩)).elim
  intro q hq hd
  exact hn ((heq q (mem_inter.mp hq).1) ▸ hd)

/-- A prime power arriving ahead of a smaller prime certifies a full
coprime range. Apart from multiples of p there are no gaps below its
successor. -/
theorem early_sweep (ha : FollowsRule a) {p e i q k : ℕ}
    (hp : p.Prime) (hai : a i = p^e) (hq : q.Prime)
    (hlt : q < p^e) (hu : UnusedBefore a i q)
    (hk : 0 < k) (hpk : ¬p ∣ k) (hks : k ≤ a (i + 1)) :
    ∃ j ≤ i + 1, a j = k := by
  obtain ⟨hi, hp'⟩ := early_end ha hp hai hq hlt hu
  have hel := after_power_end hp (followsRule_pos ha (i - 1)) hp' hai hk hpk
  by_contra! h
  have hg := ha.2.2 (i + 1) (by omega)
  unfold GreedyAt at hg
  rw [show i + 1 - 2 = i - 1 by omega, show i + 1 - 1 = i by omega] at hg
  have hle := hg.2.2 k hel (fun j hj => h j hj.le)
  exact h _ le_rfl (le_antisymm hle hks)

/-- A sufficient order condition. Unbounded bases ensure that any
fixed target is coprime to the base of a sufficiently late witness. -/
private theorem full_of_inversions (ha : FollowsRule a)
    (hinv : ∀ B : ℕ, ∃ p > B, p.Prime ∧ ∃ i e q : ℕ,
      a i = p^e ∧ q.Prime ∧ q < p^e ∧ UnusedBefore a i q) :
    ∀ k > 0, ∃ n, a n = k := by
  intro k hk
  obtain ⟨M, hM⟩ := exists_index_gt_bound (followsRule_injective ha) k
  let L := (range M).sup a
  obtain ⟨p, hpB, hp, i, e, q, hi, hq, hqt, hu⟩ := hinv (max L k)
  have hpe : p ≤ p^e := Nat.le_self_pow (by
    intro he
    rw [he, pow_zero] at hqt
    exact hq.two_le.not_gt (by omega)) _
  have hMi : M ≤ i := by
    by_contra! h
    have hle : a i ≤ L := le_sup (f := a) (mem_range.mpr h)
    omega
  obtain ⟨n, _, hn⟩ := early_sweep ha hp hi hq hqt hu hk
    (Nat.not_dvd_of_pos_of_lt hk (by omega)) (hM (i + 1) (by omega)).le
  exact ⟨n, hn⟩

/-- The one-based position of any sufficiently large prime term is at
least the value of that prime. -/
def H1 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∃ B : ℕ,
    ∀ q > B, q.Prime → ∀ j : ℕ, a j = q → q ≤ j + 1

/-- For arbitrarily large prime bases p, some power of exponent at
least two occurs sufficiently early to leave a prime in (i, p^e). -/
def H2 : Prop :=
  ∀ a : ℕ → ℕ, FollowsRule a → ∀ B : ℕ, ∃ p > B, p.Prime ∧
    ∃ i e q : ℕ, 2 ≤ e ∧ a i = p^e ∧ q.Prime ∧ i < q ∧ q < p^e

theorem main : H1 → H2 → type_of% @OeisA280864.conjecture := by
  intro h1 h2
  obtain ⟨a, ha⟩ := total
  refine ⟨a, ha, full_of_inversions ha ?_⟩
  intro N
  obtain ⟨B, hB⟩ := h1 a ha
  let L := (range B).sup a
  obtain ⟨p, hpB, hp, i, e, q, he, hi, hq, hiq, hqt⟩ := h2 a ha (max N L)
  refine ⟨p, by omega, hp, i, e, q, hi, hq, hqt, ?_⟩
  have hpe : p ≤ p^e := Nat.le_self_pow (by omega) _
  have hbq : B < q := by
    by_contra! h
    have hle : a i ≤ L := le_sup (f := a) (mem_range.mpr (show i < B by omega))
    omega
  intro j hj h
  have := hB q hbq hq j h
  omega

end OMA.R_OeisA280864_conjecture_R3
