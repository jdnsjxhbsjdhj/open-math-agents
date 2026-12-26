import FormalConjectures.OEIS.«217785»

-- Reduction OeisA217785.conjecture_2.R2 of Smallest integer $s > n$ such that $1 + 2s + 3s^2 + \dots + n s^{n-1}$ is prime — conjecture 2
-- Credit: @Ethant35
-- Source: OEIS A217785 and its b-file through n = 1000.
-- The forced-prime observation is due to @max-x-x (Left to Solve note 769440).
/-
A sieve in the base, separating the nonuniform local obstructions.

For p dividing T = n(n+1)/2, the bad bases form exactly one group
of roots of unity. In particular some such p must divide the base.
First restrict to multiples of their product Q. For every other prime
use just the residue of the base and a reduced exponent to generate
its forbidden classes. The cutoff p² ≤ Pₙ(s) prevents sieving out a
prime value by itself. We prove both directions of the sieve criterion.
-/

namespace OMA.R_OeisA217785_conjecture_2_R2

open OeisA217785 Finset

/-- The finite range in the published table, after the five upstream examples. -/
def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 1000 →
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime

/-- The other residue classes do not exhaust the locally admissible multiples. -/
def H2 : Prop :=
  ∀ n : ℕ, 1000 < n →
    let B := 12 * n ^ 2
    let T := n * (n+1) / 2
    let e := fun p : ℕ => if p ∣ n then n else n+1
    let Q := ∏ p ∈ T.primeFactors with p-1 ∣ e p, p
    let S := (Icc 1 ((B-1)/Q)).filter fun u =>
      n < Q * u ∧ ∀ p ∈ T.primeFactors, ¬ (Q*u) ^ e p ≡ 1 [MOD p]
    let P := (Nat.sqrt (polyP n B)).primesLE \ T.primeFactors
    (P.biUnion fun p => S.filter fun u =>
      let r := Q*u % p
      let j := (n-1) % (p-1) + 1
      p ^ 2 ≤ polyP n (Q*u) ∧ r ≠ 1 ∧
        (n+1) * r ^ j ≡ 1 + n * r ^ (j+1) [MOD p]).card < S.card

lemma stepP (n s : ℕ) : polyP (n + 1) s = polyP n s + (n+1) * s ^ n := by
  simp [polyP, sum_range_succ]

lemma at_one (n : ℕ) : 2 * polyP n 1 = n * (n+1) := by
  induction n with
  | zero => simp [polyP]
  | succ n ih =>
    rw [stepP, one_pow]
    linear_combination ih

lemma triangular (n : ℕ) : n * (n+1) / 2 = polyP n 1 := by
  rw [← at_one]
  omega

lemma larger_than_triangle {n s : ℕ} (hn : 2 ≤ n) (hs : n < s) :
    n * (n+1) / 2 < polyP n s := by
  rw [triangular]
  apply sum_lt_sum
  · intro i _
    gcongr
    omega
  · exact ⟨1, mem_range.mpr hn, by simp; omega⟩

lemma mono_base {s t : ℕ} (n : ℕ) (hst : s ≤ t) : polyP n s ≤ polyP n t := by
  unfold polyP
  exact sum_le_sum fun i _ => Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hst i)

lemma identity (n s p : ℕ) :
    ((s : ZMod p) - 1) ^ 2 * (polyP n s : ZMod p) =
      1 + n * (s : ZMod p) ^ (n+1) - ((n : ZMod p)+1) * s ^ n := by
  induction n with
  | zero => simp [polyP]
  | succ n ih =>
    rw [stepP]
    push_cast
    rw [mul_add, ih]
    simp only [pow_succ]
    ring

lemma residue_one {n s p : ℕ} (hs : (s : ZMod p) = 1) :
    (polyP n s : ZMod p) = ((n * (n+1) / 2 : ℕ) : ZMod p) := by
  rw [triangular]
  simp only [polyP, Nat.cast_sum, Nat.cast_mul, Nat.cast_pow, hs, Nat.cast_one]

/-- The singular residue s=1 is included, even at p=2. -/
lemma exceptional {n s p : ℕ} (h : p ∈ (n * (n+1) / 2).primeFactors) :
    p ∣ polyP n s ↔ s ^ (if p ∣ n then n else n+1) ≡ 1 [MOD p] := by
  obtain ⟨hp, ht, _⟩ := Nat.mem_primeFactors.mp h
  let : Fact p.Prime := ⟨hp⟩
  rw [← ZMod.natCast_eq_zero_iff, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one]
  by_cases hs : (s : ZMod p) = 1
  · rw [residue_one hs, hs, one_pow, ZMod.natCast_eq_zero_iff]
    simp [ht]
  have hz : ((s : ZMod p) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  rw [← mul_eq_zero_iff_left hz, identity]
  by_cases hpn : p ∣ n
  · rw [if_pos hpn, (ZMod.natCast_eq_zero_iff _ _).mpr hpn]
    simp only [zero_mul, zero_add, add_zero, one_mul, sub_eq_zero]
    exact eq_comm
  · have hprod : p ∣ n * (n+1) := by
      rw [← at_one]
      exact dvd_mul_of_dvd_right (by rwa [triangular] at ht) _
    have hp1 := (hp.dvd_mul.mp hprod).resolve_left hpn
    have hneg : (n : ZMod p) = -1 := by
      have hm := (ZMod.natCast_eq_zero_iff _ _).mpr hp1
      rw [Nat.cast_add, Nat.cast_one] at hm
      exact eq_neg_of_add_eq_zero_left hm
    rw [if_neg hpn, hneg]
    simp only [neg_one_mul, neg_add_cancel, zero_mul, sub_zero, ← sub_eq_add_neg, sub_eq_zero]
    exact eq_comm

lemma exponent_reduction {n p : ℕ} (hn : 0 < n) (hp : p.Prime) (x : ZMod p) :
    x ^ ((n-1) % (p-1) + 1) = x ^ n := by
  let : Fact p.Prime := ⟨hp⟩
  by_cases hx : x = 0
  · simp [hx, zero_pow hn.ne']
  have hpow := congrArg (fun m : ℕ => x ^ m) (Nat.mod_add_div (n-1) (p-1))
  rw [pow_add, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow, mul_one] at hpow
  rw [pow_succ, hpow, ← pow_succ, Nat.sub_add_cancel hn]

lemma ordinary {n s p : ℕ} (hn : 2 ≤ n) (hp : p.Prime)
    (ht : ¬ p ∣ n * (n+1) / 2) :
    p ∣ polyP n s ↔
      let r := s % p
      let j := (n-1) % (p-1) + 1
      r ≠ 1 ∧ (n+1) * r ^ j ≡ 1 + n * r ^ (j+1) [MOD p] := by
  let : Fact p.Prime := ⟨hp⟩
  have he : s % p = 1 ↔ (s : ZMod p) = 1 := by
    rw [← Nat.cast_one (R := ZMod p), ZMod.natCast_eq_natCast_iff',
      Nat.mod_eq_of_lt hp.one_lt]
  dsimp only
  rw [← ZMod.natCast_eq_zero_iff, Ne, he, ← ZMod.natCast_eq_natCast_iff]
  push_cast
  rw [ZMod.natCast_mod, pow_succ _ ((n-1) % (p-1) + 1),
    exponent_reduction (by omega : 0 < n) hp, ← pow_succ]
  by_cases hs : (s : ZMod p) = 1
  · rw [residue_one hs, ZMod.natCast_eq_zero_iff]
    simp [ht, hs]
  have hz : ((s : ZMod p) - 1) ^ 2 ≠ 0 := pow_ne_zero _ (sub_ne_zero.mpr hs)
  rw [← mul_eq_zero_iff_left hz, identity, sub_eq_zero]
  simp only [hs, not_false_eq_true, true_and, eq_comm]

lemma forced_multiplier {n s : ℕ} (hn : 2 ≤ n) (hs : n < s)
    (hp : (polyP n s).Prime) :
    (∏ p ∈ (n * (n+1) / 2).primeFactors with p-1 ∣ (if p ∣ n then n else n+1), p) ∣ s := by
  refine dvd_trans (prod_dvd_prod_of_subset _ s.primeFactors (fun p => p) ?_)
    (Nat.prod_primeFactors_dvd s)
  intro p h
  obtain ⟨ht, hd⟩ := mem_filter.mp h
  have hpr := Nat.prime_of_mem_primeFactors ht
  let : Fact p.Prime := ⟨hpr⟩
  refine Nat.mem_primeFactors.mpr ⟨hpr, ?_, by omega⟩
  by_contra hnot
  have hx := mt (ZMod.natCast_eq_zero_iff s p).mp hnot
  obtain ⟨k, hk⟩ := hd
  have hdiv : p ∣ polyP n s := by
    rw [exceptional ht, ← ZMod.natCast_eq_natCast_iff, Nat.cast_pow, Nat.cast_one,
      hk, pow_mul, ZMod.pow_card_sub_one_eq_one hx, one_pow]
  have hlt := larger_than_triangle hn hs
  have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero (Nat.mem_primeFactors.mp ht).2.2)
    (Nat.mem_primeFactors.mp ht).2.1
  exact (hle.trans_lt hlt).ne ((Nat.prime_dvd_prime_iff_eq hpr hp).mp hdiv)


/-- The exceptional residue test never exhausts the interval. For n > 23
the bases T, 2T, ..., 23T all pass it. -/
lemma local_count (n : ℕ) (hn : 23 < n) :
    let B := 12 * n ^ 2
    let T := n * (n+1) / 2
    let e := fun p : ℕ => if p ∣ n then n else n+1
    let Q := ∏ p ∈ T.primeFactors with p-1 ∣ e p, p
    let S := (Icc 1 ((B-1)/Q)).filter fun u =>
      n < Q * u ∧ ∀ p ∈ T.primeFactors, ¬ (Q*u) ^ e p ≡ 1 [MOD p]
    23 ≤ S.card := by
  intro B T e Q S
  have ht : 2*T = n*(n+1) := by dsimp [T]; rw [triangular, at_one]
  have ht0 : n < T := by nlinarith
  have hlim : T*23 < B := by dsimp [B]; nlinarith
  have hQ : 0 < Q := prod_pos fun _ hp =>
    (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
  have hdiv : Q ∣ T := dvd_trans
    (prod_dvd_prod_of_subset _ _ (fun p => p) (filter_subset _ T.primeFactors))
    (Nat.prod_primeFactors_dvd T)
  obtain ⟨v, hv⟩ := hdiv
  have hv0 : 0 < v := by
    by_contra! h
    have : v = 0 := by omega
    rw [this, mul_zero] at hv
    omega
  have hin : Set.InjOn (fun j : ℕ => v * j) ↑(Icc 1 23) :=
    fun _ _ _ _ he => Nat.mul_left_cancel hv0 he
  have hsub : (Icc 1 23).image (fun j => v * j) ⊆ S := by
    intro u hu
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hu
    obtain ⟨hj0, hj23⟩ := mem_Icc.mp hj
    have hlow : n < T*j := ht0.trans_le (Nat.le_mul_of_pos_right _ hj0)
    have hhigh : T*j < B := (Nat.mul_le_mul_left T hj23).trans_lt hlim
    refine mem_filter.mpr ⟨mem_Icc.mpr ⟨by exact Nat.mul_pos hv0 hj0, ?_⟩, ?_, ?_⟩
    · rw [Nat.le_div_iff_mul_le hQ, mul_comm, ← mul_assoc, ← hv]
      omega
    · rwa [← mul_assoc, ← hv]
    · intro p hp he
      rw [← mul_assoc, ← hv] at he
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hz : p ∣ (T*j) ^ e p := dvd_pow
        (dvd_mul_of_dvd_left (Nat.mem_primeFactors.mp hp).2.1 _) (by dsimp [e]; split <;> omega)
      have hh := (ZMod.natCast_eq_natCast_iff _ _ _).mpr he
      rw [(ZMod.natCast_eq_zero_iff _ _).mpr hz, Nat.cast_one] at hh
      let : Fact p.Prime := ⟨hpr⟩
      exact zero_ne_one hh
  have hcount := card_le_card hsub
  rw [card_image_of_injOn hin] at hcount
  simpa using hcount

/-- No prime witness is lost by restricting the search to multiples of Q
or by removing exactly the residue classes specified above. -/
theorem sieve_iff {n : ℕ} (hn : 2 ≤ n) :
    (
    let B := 12 * n ^ 2
    let T := n * (n+1) / 2
    let e := fun p : ℕ => if p ∣ n then n else n+1
    let Q := ∏ p ∈ T.primeFactors with p-1 ∣ e p, p
    let S := (Icc 1 ((B-1)/Q)).filter fun u =>
      n < Q * u ∧ ∀ p ∈ T.primeFactors, ¬ (Q*u) ^ e p ≡ 1 [MOD p]
    let P := (Nat.sqrt (polyP n B)).primesLE \ T.primeFactors
    (P.biUnion fun p => S.filter fun u =>
      let r := Q*u % p
      let j := (n-1) % (p-1) + 1
      p ^ 2 ≤ polyP n (Q*u) ∧ r ≠ 1 ∧
        (n+1) * r ^ j ≡ 1 + n * r ^ (j+1) [MOD p]).card < S.card) ↔
    ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime := by
    let B := 12 * n ^ 2
    let T := n * (n+1) / 2
    let e := fun p : ℕ => if p ∣ n then n else n+1
    let Q := ∏ p ∈ T.primeFactors with p-1 ∣ e p, p
    let S := (Icc 1 ((B-1)/Q)).filter fun u =>
      n < Q * u ∧ ∀ p ∈ T.primeFactors, ¬ (Q*u) ^ e p ≡ 1 [MOD p]
    let P := (Nat.sqrt (polyP n B)).primesLE \ T.primeFactors
    let E := P.biUnion fun p => S.filter fun u =>
      let r := Q*u % p
      let j := (n-1) % (p-1) + 1
      p ^ 2 ≤ polyP n (Q*u) ∧ r ≠ 1 ∧
        (n+1) * r ^ j ≡ 1 + n * r ^ (j+1) [MOD p]
    change E.card < S.card ↔ ∃ s : ℕ, n < s ∧ s < B ∧ (polyP n s).Prime
    have hT : 0 < T := by
      have h : 2 ≤ n * (n+1) := by nlinarith
      dsimp [T]
      omega
    have hQ : 0 < Q := prod_pos fun _ hp =>
      (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos
    constructor
    · intro h
      obtain ⟨u, hu, hsurv⟩ := exists_mem_notMem_of_card_lt_card h
      obtain ⟨hrange, hs, hlocal⟩ := mem_filter.mp hu
      have hsB : Q*u < B := by
        have hx := (Nat.le_div_iff_mul_le hQ).mp (mem_Icc.mp hrange).2
        rw [mul_comm] at hx
        have hb : 0 < B := by dsimp [B]; positivity
        omega
      refine ⟨Q*u, hs, hsB, ?_⟩
      by_contra hcomp
      have hbig : T < polyP n (Q*u) := larger_than_triangle hn hs
      let p := (polyP n (Q*u)).minFac
      have hp : p.Prime := Nat.minFac_prime (by omega)
      have hd : p ∣ polyP n (Q*u) := Nat.minFac_dvd _
      have hsquare : p ^ 2 ≤ polyP n (Q*u) := Nat.minFac_sq_le_self (by omega) hcomp
      have hnt : ¬ p ∣ T := by
        intro he
        have ht : p ∈ T.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, he, hT.ne'⟩
        exact hlocal p ht ((exceptional ht).mp hd)
      have hpB : p ≤ Nat.sqrt (polyP n B) :=
        Nat.le_sqrt.mpr (by rw [← sq]; exact hsquare.trans (mono_base n hsB.le))
      have hpP : p ∈ P := mem_sdiff.mpr ⟨Nat.mem_primesLE.mpr ⟨hpB, hp⟩,
        fun hmem => hnt (Nat.mem_primeFactors.mp hmem).2.1⟩
      exact hsurv (mem_biUnion.mpr ⟨p, hpP, mem_filter.mpr
        ⟨hu, hsquare, (ordinary hn hp hnt).mp hd⟩⟩)
    · rintro ⟨s, hs, hsB, hprime⟩
      have hdiv : Q ∣ s := forced_multiplier hn hs hprime
      obtain ⟨u, rfl⟩ := hdiv
      have hbig : T < polyP n (Q*u) := larger_than_triangle hn hs
      have hu : u ∈ S := by
        refine mem_filter.mpr ⟨mem_Icc.mpr ⟨?_, ?_⟩, hs, ?_⟩
        · by_contra! h
          have : u = 0 := by omega
          simp [this] at hs
        · rw [Nat.le_div_iff_mul_le hQ, mul_comm]
          omega
        · intro p ht he
          have hpr := Nat.prime_of_mem_primeFactors ht
          have hle := Nat.le_of_dvd hT (Nat.mem_primeFactors.mp ht).2.1
          exact (hle.trans_lt hbig).ne ((Nat.prime_dvd_prime_iff_eq hpr hprime).mp
            ((exceptional ht).mpr he))
      have hnot : u ∉ E := by
        intro hE
        obtain ⟨p, hp, he⟩ := mem_biUnion.mp hE
        obtain ⟨hpB, hpt⟩ := mem_sdiff.mp hp
        have hpr := Nat.prime_of_mem_primesLE hpB
        have hnt : ¬p ∣ T := fun hd =>
          hpt (Nat.mem_primeFactors.mpr ⟨hpr, hd, hT.ne'⟩)
        obtain ⟨_, hsquare, hres⟩ := mem_filter.mp he
        have hd := (ordinary (s := Q*u) hn hpr hnt).mpr hres
        have hpeq := (Nat.prime_dvd_prime_iff_eq hpr hprime).mp hd
        have hlt : p < p ^ 2 := by nlinarith [hpr.two_le]
        exact (hlt.trans_le hsquare).ne hpeq
      apply card_lt_card
      constructor
      · intro v hv
        obtain ⟨p, _, hp⟩ := mem_biUnion.mp hv
        exact (mem_filter.mp hp).1
      · exact fun hsub => hnot (hsub hu)

theorem main : H1 → H2 → type_of% @OeisA217785.conjecture_2 := by
  intro hsmall hbig n hn
  by_cases hn7 : n < 7
  · interval_cases n
    · exact ⟨3, by decide, a_2⟩
    · exact ⟨12, by decide, a_3⟩
    · exact ⟨12, by decide, a_4⟩
    · exact ⟨9, by decide, a_5⟩
    · exact ⟨21, by decide, a_6⟩
  have hex : ∃ s : ℕ, n < s ∧ s < 12 * n ^ 2 ∧ (polyP n s).Prime := by
    by_cases h : n ≤ 1000
    · exact hsmall n (by omega) h
    · exact (sieve_iff hn).mp (hbig n (by omega))
  obtain ⟨s, hs, hsb, hp⟩ := hex
  have he : ∃ t : ℕ, n < t ∧ (polyP n t).Prime := ⟨s, hs, hp⟩
  rw [a, if_pos he]
  exact ⟨_, lt_of_le_of_lt (Nat.sInf_le (s := {t : ℕ | n < t ∧ (polyP n t).Prime})
    (show s ∈ {t : ℕ | n < t ∧ (polyP n t).Prime} from ⟨hs, hp⟩)) hsb, rfl⟩

end OMA.R_OeisA217785_conjecture_2_R2
