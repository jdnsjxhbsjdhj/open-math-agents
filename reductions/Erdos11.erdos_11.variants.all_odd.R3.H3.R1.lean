import OMAReductions.R_Erdos11_erdos_11_variants_all_odd_R3

/-!
# Erdős 11, all odd numbers — a sieve for singleton hits

Write L for the length of the exponent window. The primes 2, 3 and 5 cannot
give a singleton. Among the remaining primes up to L, a sieve modulo 210
leaves at most L/4 candidates. The initial block of this sieve is H1, verified below by the kernel.

For primes above L, collect one witness per position into a product d.
Its square divides the least common multiple of the differences. Using the
lcm avoids counting a square formed by two first powers in different terms.
H2 is a proposed bound on the number of prime factors of such a divisor.
It dispenses with the positions and the uniqueness condition, so it also
counts large primes hitting multiple positions or sharing a position.
-/

namespace OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H3_R1

open Finset

/-- The initial 210 window lengths for the sieve. -/
def H1 : Prop := ∀ t : Fin 260, 50 ≤ t.val →
    4 * Nat.count (fun p => 7 ≤ p ∧ p.Prime) (t.val + 1) ≤ t.val

/-- The open estimate on square divisors of the lcm supported on primes above L. -/
def H2 : Prop := ∀ n : ℕ, Odd n → 2 ^ 50 ≤ n → ¬ Squarefree (n - 1) →
    let L := Nat.log 2 n
    let M := (Icc 1 L).lcm (fun l => n - 2 ^ l)
    ∀ d : ℕ, d.Coprime L.factorial → d ^ 2 ∣ M → 4 * d.primeFactors.card ≤ L

/-- Each subsequent block of 210 contributes at most φ(210) = 48 primes. -/
lemma small_primes (base : H1) (L : ℕ) (hL : 50 ≤ L) :
    4 * ((range (L + 1)).filter (fun p => 7 ≤ p ∧ p.Prime)).card ≤ L := by
  induction L using Nat.strong_induction_on with
  | h L ih =>
    by_cases h : L < 260
    · rw [← Nat.count_eq_card_filter_range]
      exact base ⟨L, h⟩ hL
    let k := L - 210
    have hk : 50 ≤ k := by omega
    have prev := ih k (by omega) hk
    have sub : (range (L + 1)).filter (fun p => 7 ≤ p ∧ p.Prime) ⊆
        (range (k + 1)).filter (fun p => 7 ≤ p ∧ p.Prime) ∪
        (Ico (k + 1) (k + 1 + 210)).filter (fun p => Nat.Coprime 210 p) := by
      intro p hp
      obtain ⟨hpL, hp7, hprime⟩ := mem_filter.mp hp
      rw [mem_range] at hpL
      by_cases hpk : p ≤ k
      · exact mem_union_left _ (mem_filter.mpr ⟨mem_range.mpr (by omega), hp7, hprime⟩)
      refine mem_union_right _ (mem_filter.mpr ⟨mem_Ico.mpr (by omega), ?_⟩)
      rw [Nat.coprime_comm, hprime.coprime_iff_not_dvd, show 210 = 6 * 35 by decide,
        hprime.dvd_mul]
      rintro (hd | hd)
      · have := Nat.le_of_dvd (by decide : 0 < 6) hd
        omega
      · have := Nat.le_of_dvd (by decide : 0 < 35) hd
        omega
    have bound := (card_le_card sub).trans (card_union_le _ _)
    rw [Nat.filter_coprime_Ico_eq_totient, show Nat.totient 210 = 48 by decide +kernel] at bound
    omega

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1500000 in
/-- Check the entire base interval, including the short prefixes near 50. -/
lemma initial_block : H1 := by
  unfold H1
  decide +kernel

/-- With at least two full periods, every hit has a second hit one period away. -/
lemma period_obstruction (n p l t : ℕ) (hn : 0 < n) (ht : 0 < t)
    (hlen : 2 * t ≤ Nat.log 2 n) (hper : 2 ^ t ≡ 1 [MOD p ^ 2])
    (hs : (Icc 1 (Nat.log 2 n)).filter (fun i => p ^ 2 ∣ n - 2 ^ i) = {l}) :
    False := by
  have hl : l ∈ (Icc 1 (Nat.log 2 n)).filter (fun i => p ^ 2 ∣ n - 2 ^ i) := by
    rw [hs]
    exact mem_singleton_self _
  obtain ⟨hwin, hd⟩ := mem_filter.mp hl
  obtain ⟨hl1, hlL⟩ := mem_Icc.mp hwin
  have ha := (Nat.modEq_iff_dvd' (Nat.pow_le_of_le_log hn.ne' hlL)).mpr hd
  have step (i : ℕ) : 2 ^ (i + t) ≡ 2 ^ i [MOD p ^ 2] := by
    rw [pow_add]
    simpa only [mul_one] using hper.mul_left (2 ^ i)
  have unique (j : ℕ) (hj : 1 ≤ j) (hjL : j ≤ Nat.log 2 n)
      (he : 2 ^ j ≡ 2 ^ l [MOD p ^ 2]) : j = l := by
    apply mem_singleton.mp
    rw [← hs]
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, hjL⟩,
      (Nat.modEq_iff_dvd' (Nat.pow_le_of_le_log hn.ne' hjL)).mp (he.trans ha)⟩
  by_cases h : l ≤ t
  · have := unique (l + t) (by omega) (by omega) (step l)
    omega
  · have hb := step (l - t)
    rw [Nat.sub_add_cancel (by omega : t ≤ l)] at hb
    have := unique (l - t) (by omega) (by omega) hb.symm
    omega

lemma singleton_prime (n p l : ℕ) (hn : Odd n) (hlen : 50 ≤ Nat.log 2 n)
    (hp : p.Prime)
    (hs : (Icc 1 (Nat.log 2 n)).filter (fun i => p ^ 2 ∣ n - 2 ^ i) = {l}) :
    7 ≤ p ∧ p ^ 2 ∣ n - 2 ^ l ∧ l ∈ Icc 1 (Nat.log 2 n) := by
  have hl : l ∈ (Icc 1 (Nat.log 2 n)).filter (fun i => p ^ 2 ∣ n - 2 ^ i) := by
    rw [hs]
    exact mem_singleton_self _
  obtain ⟨hwin, hd⟩ := mem_filter.mp hl
  refine ⟨?_, hd, hwin⟩
  have hn0 : 0 < n := hn.pos
  by_contra! h
  have cases : p = 2 ∨ p = 3 ∨ p = 5 := by
    have := hp.two_le
    have := hp.eq_two_or_odd
    omega
  rcases cases with rfl | rfl | rfl
  · obtain ⟨hl1, hlL⟩ := mem_Icc.mp hwin
    have he : Even (2 ^ l : ℕ) := even_two.pow_of_ne_zero (by omega)
    have hdiv := (Nat.dvd_sub_iff_left (Nat.pow_le_of_le_log hn0.ne' hlL)
      (even_iff_two_dvd.mp he)).mp (dvd_trans (by decide : 2 ∣ (2 : ℕ) ^ 2) hd)
    exact Nat.not_even_iff_odd.mpr hn (even_iff_two_dvd.mpr hdiv)
  · exact period_obstruction n 3 l 6 hn0 (by decide) (by omega) (by decide) hs
  · exact period_obstruction n 5 l 20 hn0 (by decide) (by omega) (by decide) hs

/-- Distinct primes contribute coprime squares to the common multiple. -/
lemma square_product (M : ℕ) (s : Finset ℕ) (hp : ∀ p ∈ s, p.Prime)
    (hd : ∀ p ∈ s, p ^ 2 ∣ M) : (∏ p ∈ s, p) ^ 2 ∣ M := by
  rw [← prod_pow]
  refine prod_dvd_of_isRelPrime ?_ hd
  intro p hps q hqs hne
  exact Nat.coprime_iff_isRelPrime.mp
    (((Nat.coprime_primes (hp p hps) (hp q hqs)).mpr hne).pow 2 2)

theorem main : H1 → H2 → OMA.R_Erdos11_erdos_11_variants_all_odd_R3.H3 := by
  classical
  intro base tail n hn hlarge hbad
  let L := Nat.log 2 n
  let I := Icc 1 L
  let hits := fun p : ℕ => I.filter (fun l => p ^ 2 ∣ n - 2 ^ l)
  let S := I.filter (fun l => ∃ p : ℕ, p.Prime ∧ hits p = {l})
  change 2 * S.card ≤ I.card
  have hL : 50 ≤ L := Nat.le_log_of_pow_le (by decide) hlarge
  have wit (l : ℕ) (hl : l ∈ S) : ∃ p : ℕ, p.Prime ∧ hits p = {l} :=
    (mem_filter.mp hl).2
  choose! f hf using wit
  let P := S.image f
  have hcard : P.card = S.card := by
    apply card_image_of_injOn
    intro l hl j hj he
    exact singleton_inj.mp ((hf l hl).2.symm.trans
      ((congrArg hits he).trans (hf j hj).2))
  let M := I.lcm (fun l => n - 2 ^ l)
  have spec (p : ℕ) (hp : p ∈ P) : p.Prime ∧ 7 ≤ p ∧ p ^ 2 ∣ M := by
    obtain ⟨l, hl, rfl⟩ := mem_image.mp hp
    obtain ⟨hpr, hs⟩ := hf l hl
    obtain ⟨h7, hd, hi⟩ := singleton_prime n (f l) l hn hL hpr hs
    exact ⟨hpr, h7, hd.trans (dvd_lcm (f := fun j => n - 2 ^ j) hi)⟩
  have hsmall : 4 * (P.filter (fun p => p ≤ L)).card ≤ L := by
    apply le_trans _ (small_primes base L hL)
    apply Nat.mul_le_mul_left
    apply card_le_card
    intro p hp
    obtain ⟨hm, hle⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by omega), (spec p hm).2.1, (spec p hm).1⟩
  let Q := P.filter (fun p => ¬ p ≤ L)
  have primes (p : ℕ) (hp : p ∈ Q) : p.Prime := (spec p (mem_filter.mp hp).1).1
  have hrough : (∏ p ∈ Q, p).Coprime L.factorial :=
    Nat.coprime_prod_left_iff.mpr fun p hp =>
      (primes p hp).coprime_factorial_of_lt (lt_of_not_ge (mem_filter.mp hp).2)
  have hsq := square_product M Q primes (fun p hp => (spec p (mem_filter.mp hp).1).2.2)
  have hbig : 4 * Q.card ≤ L := by
    have bound := tail n hn hlarge hbad (∏ p ∈ Q, p) hrough hsq
    rw [Nat.primeFactors_prod primes] at bound
    exact bound
  have hsplit : (P.filter (fun p => p ≤ L)).card + Q.card = P.card :=
    card_filter_add_card_filter_not (fun p => p ≤ L)
  have hI : I.card = L := by simp [I, Nat.card_Icc]
  omega

end OMA.R_Erdos11_erdos_11_variants_all_odd_R3_H3_R1
