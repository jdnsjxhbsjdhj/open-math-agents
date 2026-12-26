import OMAReductions.R_oeis_a385613_R1_H2_R1_H2_R1

-- Binary powering and Lucas criterion from the merged A155860 reduction
-- oeis-a155860.R1.H2.R1.H2.R1.H2.R1.H2.R1.H2.R1.
private lemma pow_bits (p a n : ℕ) :
    ((n.bits.foldr (fun b v => (if b then v * v * a else v * v) % p) 1 : ℕ) : ZMod p) = (a : ZMod p) ^ n := by
  induction n using Nat.binaryRec' with
  | zero => simp
  | bit b n hb ih =>
    rw [Nat.bits_append_bit n b hb, List.foldr_cons, ZMod.natCast_mod]
    cases b <;> simp [Nat.bit_val, Nat.cast_mul, ih, two_mul, pow_add]

private lemma lucas_prime (p a : ℕ) (factors : List ℕ) (h1 : 1 < p) (hf : factors.prod = p - 1)
    (hp : ∀ q ∈ factors, q.Prime)
    (hc : let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
      v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true) : p.Prime := by
  let v (n : ℕ) := n.bits.foldr (fun b t => (if b then t * t * a else t * t) % p) 1
  change v (p - 1) = 1 ∧ factors.all (fun q => decide (v ((p - 1) / q) ≠ 1)) = true at hc
  have hpow (n : ℕ) : (v n : ZMod p) = (a : ZMod p) ^ n := pow_bits p a n
  have hlt (n : ℕ) : v n < p := by
    cases hb : n.bits with
    | nil => dsimp only [v]; rw [hb]; exact h1
    | cons b bs =>
      dsimp only [v]; rw [hb, List.foldr_cons]
      exact Nat.mod_lt _ (by omega)
  apply lucas_primality p (a : ZMod p)
  · rw [← hpow, hc.1, Nat.cast_one]
  · intro q hq hd
    have hmem : q ∈ factors := mem_list_primes_of_dvd_prod (Nat.prime_iff.mp hq)
      (fun b hb => Nat.prime_iff.mp (hp b hb)) (hf ▸ hd)
    have hv : v ((p - 1) / q) ≠ 1 := of_decide_eq_true (List.all_eq_true.mp hc.2 q hmem)
    rw [← hpow]
    intro heq
    have : Fact (1 < p) := ⟨h1⟩
    have := congr_arg ZMod.val heq
    rw [ZMod.val_natCast_of_lt (hlt _), ZMod.val_one] at this
    exact hv this

open OMA.S_oeis_a385613 Function

-- The orbit at u = 425 passes through both of these primes. The larger
-- certificate needs one intermediate prime factor of p - 1.
private theorem large₁ : Nat.Prime 103038620257 := by
  apply lucas_prime _ 5 [2,2,2,2,2,3,3,11,13,191,13099] (by decide) (by decide)
  · norm_num
  · decide +kernel

private theorem large₂ : Nat.Prime 59933034510695923 := by
  have factor : Nat.Prime 2429783285117 := by
    apply lucas_prime _ 2 [2,2,11,11,647,1259,6163] (by decide) (by decide)
    · norm_num
    · decide +kernel
  apply lucas_prime _ 2 [2,3,4111,2429783285117] (by decide) (by decide)
  · simp only [List.mem_cons, List.not_mem_nil, or_false]
    rintro q (rfl | rfl | rfl | rfl)
    · decide
    · decide
    · norm_num
    · exact factor
  · decide +kernel

private def primes : List ℕ :=
  [1021, 2693, 2803, 3643, 4289, 5737, 6217, 7159, 7757, 8443, 8521, 10627,
   15083, 24509, 30469, 33083, 33199, 33637, 60397, 89533, 94933, 96997,
   152623, 4656163, 5003837, 13607081, 103038620257, 59933034510695923]

set_option maxHeartbeats 4000000 in
private theorem primes_ok : ∀ p ∈ primes, Nat.Prime p := by
  simp only [primes, List.forall_mem_cons, List.not_mem_nil, IsEmpty.forall_iff,
    implies_true, and_true, large₁, large₂]
  norm_num

-- A proper divisor certifies compositeness, regardless of its primality.
private def composite (n : ℕ) : Bool :=
  [3,5,7,11,13,17,19,23,29,31,37,43,53,73,79,101,113,173,181,229,269,271,
   557,1367,2129,3169,24677].any fun d => decide (1 < d ∧ d < n ∧ d ∣ n)

private theorem composite_ok {n : ℕ} (h : composite n) : ¬ n.Prime := by
  obtain ⟨d, _, hd⟩ := List.any_eq_true.mp h
  have ⟨hlo, hhi, hv⟩ := of_decide_eq_true hd
  intro hp
  rcases (Nat.dvd_prime hp).mp hv with e | e <;> omega

-- No guess is made for an unrecognized odd input: the check fails there.
private def descends (bound : ℕ) : ℕ → ℕ → Bool
  | 0, n => decide (n ≤ bound)
  | k+1, n =>
    if n ≤ bound then true
    else if n % 2 = 0 then descends bound k (n / 3)
    else if n ∈ primes then descends bound k (n ^ 2 - 1)
    else composite n && descends bound k (n - 1)

private theorem descent {b k n : ℕ} (h : descends b k n) : ∃ j, f^[j] n ≤ b := by
  induction k generalizing n with
  | zero => exact ⟨0, of_decide_eq_true h⟩
  | succ k ih =>
    by_cases hn : n ≤ b
    · exact ⟨0, hn⟩
    have step : descends b k (f n) := by
      rw [descends, if_neg hn] at h
      by_cases he : n % 2 = 0
      · rw [OMA.R_oeis_a385613_R1.even_step n (Nat.even_iff.mpr he)]
        rw [if_pos he] at h
        exact h
      rw [if_neg he] at h
      have ho : Odd n := Nat.not_even_iff_odd.mp (mt Nat.even_iff.mp he)
      by_cases hp : n ∈ primes
      · rw [if_pos hp] at h
        simpa only [f, if_pos (And.intro (primes_ok n hp) ho)] using h
      rw [if_neg hp, Bool.and_eq_true] at h
      simpa [f, composite_ok h.1, Nat.even_iff, he] using h.2
    obtain ⟨j, hj⟩ := ih step
    exact ⟨j+1, by rw [iterate_succ_apply]; exact hj⟩

private def row (u : ℕ) : Bool :=
  if (u % 6 = 1 ∨ u % 6 = 5) ∧ ¬ composite (3*u+2) then
    descends (3*u+2) 110 ((u^2 + u + (u+1)/3) / 3)
  else true

set_option maxRecDepth 10000 in
set_option maxHeartbeats 4000000 in
private theorem rows : (List.range 300).all (fun i => row (257 + i)) = true := by
  decide +kernel

theorem OMA.solution : OMA.R_oeis_a385613_R1_H2_R1_H2_R1.H1 := by
  intro u hlo hhi hp hr
  have h := List.all_eq_true.mp rows (u - 257) (List.mem_range.mpr (by omega))
  change row (257 + (u - 257)) = true at h
  have hc : ¬ composite (3*u+2) := fun hc => composite_ok hc hp
  rw [show 257 + (u - 257) = u by omega, row, if_pos ⟨hr, hc⟩] at h
  obtain ⟨k, hk⟩ := descent h
  exact ⟨k, Or.inl hk⟩
