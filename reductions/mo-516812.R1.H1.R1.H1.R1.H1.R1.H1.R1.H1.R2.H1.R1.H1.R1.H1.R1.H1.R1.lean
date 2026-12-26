import OMAReductions.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1

-- Reduction mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1.R1
-- of step mo-516812.R1.H1.R1.H1.R1.H1.R1.H1.R1.H1.R2.H1.R1.H1.R1.H1.R1.H1
-- Credit: @bigdegenenergy

/-!
Smallest non-divisor primes and index-length coprimality for near-repunit primes

The parent step asks, for an odd base `b >= 19` with every prime up to 43
dividing `b - 1` and both length-4 candidates composite, for a near-repunit
prime `R n b - b ^ k` with `48 <= n` and `1 <= k <= n - 2`.

Instead of peeling off individual primes from `b - 1` two at a time, we jump
directly to the smallest prime `q` not dividing `b - 1` and the second smallest
prime `q2` not dividing `b - 1`. Every prime up to 43 divides `b - 1`, so
`47 <= q`, both length-4 cubic hypotheses are automatic consequences of
`3 | b - 1`, and any witness must satisfy `q + 1 <= n`.

We also establish a new divisibility obstruction on the deletion position `k`:
whenever `d | gcd (n - 1) k`, the repunit `R d b` divides `R n b - b ^ k` via
the identity `(R n b - b ^ k) + (b - 1) * R k b = b * R (n - 1) b`, so every
near-repunit prime must satisfy `Nat.Coprime (n - 1) k`.

Testing length `q + 1` and then splitting on `q2 < q ^ 2` versus `q ^ 2 < q2`
(testing length `q2 + 1` in the first branch and coprime deletions at length
`q ^ 2 + 1` in the second) yields two clean, lossless leaves `H1` and `H2`.
The converse theorem proves that both leaves follow from the parent step.
-/

open Finset
open OMA.S_mo_516812
open OMA.NearRepunit

namespace OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1

/-- Regular case: `q >= 47` is the smallest prime not dividing `b - 1` and
`q2 < q ^ 2` is the second smallest prime not dividing `b - 1`. Neither length
`q + 1` nor length `q2 + 1` produces a prime, forcing any witness to have even
length at least `q2 + 3` with `Nat.Coprime (b - 1) (n - 1)` and
`Nat.Coprime (n - 1) k`. -/
def H1 : Prop := ∀ b q q2 : ℕ, 19 ≤ b → 47 ≤ q →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q2 < q ^ 2 →
    (∀ k : ℕ, 1 ≤ k → k ≤ q - 1 → ¬ (R (q + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q2 - 1 → ¬ (R (q2 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, q2 + 3 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

/-- Primorial-gap case: `q >= 47` is the smallest prime not dividing `b - 1`,
every prime below `q ^ 2` other than `q` divides `b - 1`, and `q2 > q ^ 2` is
the second smallest prime not dividing `b - 1`. Neither length `q + 1` nor the
coprime-deletion candidates at length `q ^ 2 + 1` produce a prime, forcing any
witness to have even length at least `min (q ^ 3) q2 + 1` with
`Nat.Coprime (b - 1) (n - 1)` and `Nat.Coprime (n - 1) k`. -/
def H2 : Prop := ∀ b q q2 : ℕ, 19 ≤ b → 47 ≤ q →
    q.Prime → ¬ q ∣ b - 1 → (∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) →
    q2.Prime → q < q2 → ¬ q2 ∣ b - 1 →
    (∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1) →
    q ^ 2 < q2 →
    (∀ k : ℕ, 1 ≤ k → k ≤ q - 1 → ¬ (R (q + 1) b - b ^ k).Prime) →
    (∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k → ¬ (R (q ^ 2 + 1) b - b ^ k).Prime) →
    ∃ n k : ℕ, min (q ^ 3) q2 + 1 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime

theorem repunit_dvd_of_dvd {b d m : ℕ} (hd : d ∣ m) : R d b ∣ R m b := by
  let D := R d b
  let z : ZMod D := b
  have hsum : ∑ i ∈ range d, z ^ i = 0 := by
    have h : ((∑ i ∈ range d, b ^ i : ℕ) : ZMod D) = 0 :=
      (ZMod.natCast_eq_zero_iff D D).mpr (dvd_refl _)
    simpa only [z, Nat.cast_sum, Nat.cast_pow] using h
  apply (ZMod.natCast_eq_zero_iff _ _).mp
  change ((∑ i ∈ range m, b ^ i : ℕ) : ZMod D) = 0
  push_cast
  exact sum_multiple_zero z hsum hd

theorem repunit_succ (m b : ℕ) : R (m + 1) b = 1 + b * R m b := by
  induction m with
  | zero => simp [R]
  | succ m ih =>
    have h1 : R (m + 2) b = R (m + 1) b + b ^ (m + 1) := by
      simp [R, sum_range_succ]
    have h2 : R (m + 1) b = R m b + b ^ m := by
      simp [R, sum_range_succ]
    calc R (m + 2) b = R (m + 1) b + b ^ (m + 1) := h1
      _ = (1 + b * R m b) + b * b ^ m := by rw [ih, pow_succ']
      _ = 1 + b * (R m b + b ^ m) := by ring
      _ = 1 + b * R (m + 1) b := by rw [h2]

theorem mul_repunit_add_one {b : ℕ} (hb : 1 ≤ b) (k : ℕ) :
    (b - 1) * R k b + 1 = b ^ k := by
  induction k with
  | zero => simp [R]
  | succ k ih =>
    have h1 : R (k + 1) b = R k b + b ^ k := by
      simp [R, sum_range_succ]
    have h2 : (b - 1) * b ^ k + b ^ k = b * b ^ k := by
      rw [← add_one_mul, Nat.sub_add_cancel hb]
    calc (b - 1) * R (k + 1) b + 1
        = (b - 1) * (R k b + b ^ k) + 1 := by rw [h1]
      _ = ((b - 1) * R k b + 1) + (b - 1) * b ^ k := by ring
      _ = b ^ k + (b - 1) * b ^ k := by rw [ih]
      _ = b * b ^ k := by rw [add_comm]; exact h2
      _ = b ^ (k + 1) := (pow_succ' b k).symm

theorem near_repunit_add_eq {b n k : ℕ} (hb : 1 ≤ b) (hn : 1 ≤ n) (hk : k < n) :
    R n b - b ^ k + (b - 1) * R k b = b * R (n - 1) b := by
  have hle : b ^ k ≤ R n b :=
    single_le_sum (fun i _ ↦ Nat.zero_le (b ^ i)) (mem_range.mpr hk)
  have hpos : 1 ≤ b ^ k := Nat.one_le_pow k b (by omega)
  have hsucc : R n b = 1 + b * R (n - 1) b := by
    have h := repunit_succ (n - 1) b
    rwa [Nat.sub_add_cancel hn] at h
  have hgeom := mul_repunit_add_one hb k
  omega

theorem repunit_lt_pow {d b : ℕ} (hb : 2 ≤ b) : R d b < b ^ d := by
  have hgeom := mul_repunit_add_one (by omega : 1 ≤ b) d
  have hle : R d b ≤ (b - 1) * R d b := Nat.le_mul_of_pos_left _ (by omega)
  omega

/-- Every near-repunit prime `R n b - b ^ k` forces `Nat.Coprime (n - 1) k`,
since any common divisor `d >= 2` yields the proper factor `R d b`. -/
theorem coprime_pred_len_pos {b n k : ℕ} (hb : 2 ≤ b) (hn : 3 ≤ n)
    (hk0 : 1 ≤ k) (hk : k ≤ n - 2) (hP : (R n b - b ^ k).Prime) :
    Nat.Coprime (n - 1) k := by
  let d := (n - 1).gcd k
  have hdn : d ∣ n - 1 := Nat.gcd_dvd_left ..
  have hdk : d ∣ k := Nat.gcd_dvd_right ..
  have hdpos : 0 < d := Nat.gcd_pos_of_pos_right _ (by omega)
  by_contra hbad
  have hd2 : 2 ≤ d := by change d ≠ 1 at hbad; omega
  have hdiv_n : R d b ∣ R (n - 1) b := repunit_dvd_of_dvd hdn
  have hdiv_k : R d b ∣ R k b := repunit_dvd_of_dvd hdk
  have heq := near_repunit_add_eq (by omega : 1 ≤ b) (by omega : 1 ≤ n) (by omega : k < n)
  have hdiv : R d b ∣ R n b - b ^ k := by
    have h1 : R d b ∣ b * R (n - 1) b := dvd_mul_of_dvd_right hdiv_n b
    have h2 : R d b ∣ (b - 1) * R k b := dvd_mul_of_dvd_right hdiv_k (b - 1)
    rw [← heq] at h1
    exact (Nat.dvd_add_left h2).mp h1
  have hge : 2 ≤ R d b := hb.trans (repunit_minimum hd2)
  have hdk_le : d ≤ k := Nat.le_of_dvd (by omega) hdk
  have hlt : R d b < R n b - b ^ k := calc
    R d b < b ^ d := repunit_lt_pow hb
    _ ≤ b ^ (n - 1) := Nat.pow_le_pow_right (by omega) (by omega)
    _ ≤ R n b - b ^ k := last_power_le (by omega) (by omega)
  exact Nat.not_prime_of_dvd_of_lt hdiv hge hlt hP

theorem exists_first_non_dvd_prime {b : ℕ} (hb : 2 ≤ b) :
    ∃ q : ℕ, q.Prime ∧ ¬ q ∣ b - 1 ∧ ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1 := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ ¬ p ∣ b - 1 := by
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes b
    refine ⟨p, hp, fun hdvd ↦ ?_⟩
    have hle := Nat.le_of_dvd (by omega : 0 < b - 1) hdvd
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2, ?_⟩
  intro p hp hlt
  by_contra hnd
  exact Nat.find_min hex hlt ⟨hp, hnd⟩

theorem exists_second_non_dvd_prime {b : ℕ} (hb : 2 ≤ b) (q : ℕ) :
    ∃ q2 : ℕ, q2.Prime ∧ q < q2 ∧ ¬ q2 ∣ b - 1 ∧
      ∀ p : ℕ, p.Prime → q < p → p < q2 → p ∣ b - 1 := by
  classical
  have hex : ∃ p : ℕ, p.Prime ∧ q < p ∧ ¬ p ∣ b - 1 := by
    obtain ⟨p, hge, hp⟩ := Nat.exists_infinite_primes (max b (q + 1))
    refine ⟨p, hp, by omega, fun hdvd ↦ ?_⟩
    have hle := Nat.le_of_dvd (by omega : 0 < b - 1) hdvd
    omega
  refine ⟨Nat.find hex, (Nat.find_spec hex).1, (Nat.find_spec hex).2.1,
    (Nat.find_spec hex).2.2, ?_⟩
  intro p hp hgt hlt
  by_contra hnd
  exact Nat.find_min hex hlt ⟨hp, hgt, hnd⟩

private lemma prime_lt_47_mem {q : ℕ} (hq : q.Prime) (h47 : q < 47) :
    q = 2 ∨ q = 3 ∨ q = 5 ∨ q = 7 ∨ q = 11 ∨ q = 13 ∨ q = 17 ∨
    q = 19 ∨ q = 23 ∨ q = 29 ∨ q = 31 ∨ q = 37 ∨ q = 41 ∨ q = 43 := by
  by_cases h2 : 2 ∣ q
  · left
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_two hq).mp h2).symm
  by_cases h3 : 3 ∣ q
  · right; left
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_three hq).mp h3).symm
  by_cases h5 : 5 ∣ q
  · right; right; left
    exact ((Nat.prime_dvd_prime_iff_eq Nat.prime_five hq).mp h5).symm
  have hm2 : q % 2 ≠ 0 := fun h0 ↦ h2 (Nat.dvd_of_mod_eq_zero h0)
  have hm3 : q % 3 ≠ 0 := fun h0 ↦ h3 (Nat.dvd_of_mod_eq_zero h0)
  have hm5 : q % 5 ≠ 0 := fun h0 ↦ h5 (Nat.dvd_of_mod_eq_zero h0)
  have hq2 := hq.two_le
  clear h2 h3 h5 hq
  interval_cases q <;> omega

private lemma first_non_dvd_ge_47 {b q : ℕ} (ho : Odd b)
    (h5 : 5 ∣ b - 1) (h7 : 7 ∣ b - 1) (h3 : 3 ∣ b - 1)
    (h11 : 11 ∣ b - 1) (h13 : 13 ∣ b - 1) (h17 : 17 ∣ b - 1)
    (h19 : 19 ∣ b - 1) (h23 : 23 ∣ b - 1) (h29 : 29 ∣ b - 1)
    (h31 : 31 ∣ b - 1) (h37 : 37 ∣ b - 1) (h41 : 41 ∣ b - 1)
    (h43 : 43 ∣ b - 1) (hqP : q.Prime) (hqnd : ¬ q ∣ b - 1) : 47 ≤ q := by
  by_contra! hlt
  have h2 : 2 ∣ b - 1 := by
    obtain ⟨m, rfl⟩ := ho
    exact ⟨m, Nat.add_sub_cancel (2 * m) 1⟩
  rcases prime_lt_47_mem hqP hlt with rfl | rfl | rfl | rfl | rfl | rfl | rfl |
    rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact hqnd h2
  · exact hqnd h3
  · exact hqnd h5
  · exact hqnd h7
  · exact hqnd h11
  · exact hqnd h13
  · exact hqnd h17
  · exact hqnd h19
  · exact hqnd h23
  · exact hqnd h29
  · exact hqnd h31
  · exact hqnd h37
  · exact hqnd h41
  · exact hqnd h43

theorem main : H1 → H2 →
    OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1 := by
  intro h1 h2 b hb ho h5 h7 h3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 _ _
  have hb2 : 2 ≤ b := (by norm_num : 2 ≤ 19).trans hb
  obtain ⟨q, hqP, hqnd, hqmin⟩ := exists_first_non_dvd_prime hb2
  have hq47 : 47 ≤ q :=
    first_non_dvd_ge_47 ho h5 h7 h3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43 hqP hqnd
  clear ho h5 h7 h3 h11 h13 h17 h19 h23 h29 h31 h37 h41 h43
  obtain ⟨q2, hq2P, hqlt, hq2nd, hq2min⟩ := exists_second_non_dvd_prime hb2 q
  by_cases w1 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q - 1 ∧ (R (q + 1) b - b ^ k).Prime
  · obtain ⟨k, hk, hk', hp⟩ := w1
    exact ⟨q + 1, k, by omega, hk, by omega, hp⟩
  have c1 : ∀ k : ℕ, 1 ≤ k → k ≤ q - 1 → ¬ (R (q + 1) b - b ^ k).Prime :=
    fun k hk hk' hp ↦ w1 ⟨k, hk, hk', hp⟩
  by_cases hlt : q2 < q ^ 2
  · by_cases w2 : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q2 - 1 ∧ (R (q2 + 1) b - b ^ k).Prime
    · obtain ⟨k, hk, hk', hp⟩ := w2
      exact ⟨q2 + 1, k, by omega, hk, by omega, hp⟩
    have c2 : ∀ k : ℕ, 1 ≤ k → k ≤ q2 - 1 → ¬ (R (q2 + 1) b - b ^ k).Prime :=
      fun k hk hk' hp ↦ w2 ⟨k, hk, hk', hp⟩
    obtain ⟨n, k, hn, _, _, _, hk, hkn, hp⟩ :=
      h1 b q q2 hb hq47 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hlt c1 c2
    exact ⟨n, k, by omega, hk, hkn, hp⟩
  · have hqle2 : q ≤ q ^ 2 := by
      rw [sq]
      exact Nat.le_mul_self q
    have hqlt2 : q < q ^ 2 := by
      calc q = q * 1 := (mul_one q).symm
        _ < q * q := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
        _ = q ^ 2 := (sq q).symm
    have hne : q2 ≠ q ^ 2 := by
      intro heq
      have hnsq : ¬ (q ^ 2).Prime :=
        Nat.not_prime_of_dvd_of_lt (dvd_pow_self q (by norm_num : 2 ≠ 0)) (by omega) hqlt2
      exact hnsq (heq ▸ hq2P)
    have hgt : q ^ 2 < q2 := by omega
    by_cases wsq : ∃ k : ℕ, 1 ≤ k ∧ k ≤ q ^ 2 - 1 ∧ Nat.Coprime q k ∧
        (R (q ^ 2 + 1) b - b ^ k).Prime
    · obtain ⟨k, hk, hk', _, hp⟩ := wsq
      exact ⟨q ^ 2 + 1, k, by omega, hk, by omega, hp⟩
    have csq : ∀ k : ℕ, 1 ≤ k → k ≤ q ^ 2 - 1 → Nat.Coprime q k →
        ¬ (R (q ^ 2 + 1) b - b ^ k).Prime :=
      fun k hk hk' hc hp ↦ wsq ⟨k, hk, hk', hc, hp⟩
    obtain ⟨n, k, hn, _, _, _, hk, hkn, hp⟩ :=
      h2 b q q2 hb hq47 hqP hqnd hqmin hq2P hqlt hq2nd hq2min hgt c1 csq
    have hqle3 : q ≤ q ^ 3 := by
      rw [pow_succ]
      exact hqle2.trans (Nat.le_mul_of_pos_right _ (by omega))
    have hlo : 48 ≤ min (q ^ 3) q2 + 1 := by omega
    exact ⟨n, k, hlo.trans hn, hk, hkn, hp⟩

private lemma parent_witness_of_first_non_dvd
    (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1)
    {b q : ℕ} (hb : 19 ≤ b) (hq47 : 47 ≤ q)
    (hqmin : ∀ p : ℕ, p.Prime → p < q → p ∣ b - 1) :
    ∃ n k : ℕ, 48 ≤ n ∧ Even n ∧ Nat.Coprime (b - 1) (n - 1) ∧
      Nat.Coprime (n - 1) k ∧ 1 ≤ k ∧ k ≤ n - 2 ∧ (R n b - b ^ k).Prime := by
  have ho : Odd b := by
    obtain ⟨m, hm⟩ := hqmin 2 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47)
    exact ⟨m, by omega⟩
  have h3 : 3 ∣ b - 1 := hqmin 3 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47)
  have hb2 : 2 ≤ b := (by norm_num : 2 ≤ 19).trans hb
  have ha : ¬ (b ^ 3 + b ^ 2 + 1).Prime := by
    intro hp
    rw [← OMA.R_mo_516812_R1_H1_R1.len4a] at hp
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) h3 (by norm_num : 3 ∣ 4 - 1)
      (gcd_base_length hb2 (by norm_num) (by norm_num) hp)
  have hc : ¬ (b ^ 3 + b + 1).Prime := by
    intro hp
    rw [← OMA.R_mo_516812_R1_H1_R1.len4b] at hp
    exact Nat.not_coprime_of_dvd_of_dvd (by norm_num : 1 < 3) h3 (by norm_num : 3 ∣ 4 - 1)
      (gcd_base_length hb2 (by norm_num) (by norm_num) hp)
  obtain ⟨n, k, hn, hk, hkn, hp⟩ :=
    h b hb ho
      (hqmin 5 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 7 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      h3
      (hqmin 11 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 13 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 17 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 19 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 23 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 29 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 31 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 37 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 41 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      (hqmin 43 (by norm_num) (Nat.lt_of_lt_of_le (by norm_num) hq47))
      ha hc
  have hn3 : 3 ≤ n := (by norm_num : 3 ≤ 48).trans hn
  have hev : Even n := even_length_of_odd_base hb2 ho hn3 hkn hp
  have hcb : Nat.Coprime (b - 1) (n - 1) := gcd_base_length hb2 hn3 hkn hp
  have hck : Nat.Coprime (n - 1) k := coprime_pred_len_pos hb2 hn3 hk hkn hp
  exact ⟨n, k, hn, hev, hcb, hck, hk, hkn, hp⟩

/-- Both leaves follow from the parent target, so the reduction is lossless. -/
theorem converse
    (h : OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1.H1) :
    H1 ∧ H2 := by
  constructor
  · intro b q q2 hb hq47 _ _ hqmin hq2P hqlt _ hq2min hlt c1 c2
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hp⟩ :=
      parent_witness_of_first_non_dvd h hb hq47 hqmin
    refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hp⟩
    by_contra! hnsmall
    have hq2odd : Odd q2 := hq2P.odd_of_ne_two (by omega)
    have hnle : n ≤ q2 + 1 := by
      obtain ⟨u, rfl⟩ := hev
      obtain ⟨v, hv⟩ := hq2odd
      omega
    let m := n - 1
    have hm47 : 47 ≤ m := by omega
    have hmle : m ≤ q2 := by omega
    let p := m.minFac
    have hpP : p.Prime := Nat.minFac_prime (by omega)
    have hpm : p ∣ m := Nat.minFac_dvd m
    have hple : p ≤ m := Nat.le_of_dvd (by omega) hpm
    have hpnd : ¬ p ∣ b - 1 := fun hpb ↦
      Nat.not_coprime_of_dvd_of_dvd hpP.one_lt hpb hpm hcb
    have hqp : q ≤ p := by
      by_contra! hpl
      exact hpnd (hqmin p hpP hpl)
    by_cases hpq : p = q
    · by_cases hmq : m = q
      · have hn1 : n = q + 1 := by omega
        subst hn1
        exact c1 k hk (by omega) hp
      · obtain ⟨t, ht⟩ := hpm
        rw [hpq] at ht
        have ht2 : 2 ≤ t := by
          by_contra! htl
          have h01 : t = 0 ∨ t = 1 := by omega
          rcases h01 with rfl | rfl <;> simp at ht <;> omega
        let r := t.minFac
        have hrP : r.Prime := Nat.minFac_prime (by omega)
        have hrt : r ∣ t := Nat.minFac_dvd t
        have hrm : r ∣ m := dvd_trans hrt ⟨q, by linarith⟩
        have hpr : p ≤ r := Nat.minFac_le_of_dvd hrP.two_le hrm
        have hrle : r ≤ t := Nat.le_of_dvd (by omega) hrt
        have hqt : q ≤ t := by omega
        have hsqle : q ^ 2 ≤ m := by
          rw [sq, ht]
          exact Nat.mul_le_mul_left q hqt
        omega
    · have hq2le : q2 ≤ p := by
        by_contra! hpl
        exact hpnd (hq2min p hpP (by omega) hpl)
      have hmq2 : m = q2 := by omega
      have hn2 : n = q2 + 1 := by omega
      subst hn2
      exact c2 k hk (by omega) hp
  · intro b q q2 hb hq47 _ _ hqmin _ _ _ hq2min _ c1 csq
    obtain ⟨n, k, hn, hev, hcb, hck, hk, hkn, hp⟩ :=
      parent_witness_of_first_non_dvd h hb hq47 hqmin
    refine ⟨n, k, ?_, hev, hcb, hck, hk, hkn, hp⟩
    by_contra! hnsmall
    let m := n - 1
    have hm47 : 47 ≤ m := by omega
    have hmq3 : m < q ^ 3 := by omega
    have hmq2 : m < q2 := by omega
    have hprime_eq_q : ∀ p : ℕ, p.Prime → p ∣ m → p = q := by
      intro p hpP hpm
      have hple : p ≤ m := Nat.le_of_dvd (by omega) hpm
      have hpnd : ¬ p ∣ b - 1 := fun hpb ↦
        Nat.not_coprime_of_dvd_of_dvd hpP.one_lt hpb hpm hcb
      have hqp : q ≤ p := by
        by_contra! hpl
        exact hpnd (hqmin p hpP hpl)
      by_contra hpne
      exact hpnd (hq2min p hpP (by omega) (by omega))
    have hqm : q ∣ m := by
      have heq := hprime_eq_q m.minFac (Nat.minFac_prime (by omega)) (Nat.minFac_dvd m)
      rw [← heq]
      exact Nat.minFac_dvd m
    obtain ⟨t, ht⟩ := hqm
    by_cases ht1 : t = 1
    · subst ht1
      simp at ht
      have hn1 : n = q + 1 := by omega
      subst hn1
      exact c1 k hk (by omega) hp
    · have ht2 : 2 ≤ t := by
        by_contra! htl
        have h01 : t = 0 ∨ t = 1 := by omega
        rcases h01 with rfl | rfl <;> simp at ht <;> omega
      have hqt : q ∣ t := by
        have htm : t.minFac ∣ m := dvd_trans (Nat.minFac_dvd t) ⟨q, by linarith⟩
        have heq := hprime_eq_q t.minFac (Nat.minFac_prime (by omega)) htm
        rw [← heq]
        exact Nat.minFac_dvd t
      obtain ⟨u, hu⟩ := hqt
      by_cases hu1 : u = 1
      · subst hu1
        simp at hu
        have hmq2' : m = q ^ 2 := by rw [ht, hu, sq]
        have hnsq : n = q ^ 2 + 1 := by omega
        have hck_q : Nat.Coprime q k := by
          have hck' : Nat.Coprime (q ^ 2) k := by
            simpa only [m, hmq2'] using hck
          exact hck'.coprime_dvd_left (dvd_pow_self q (by norm_num : 2 ≠ 0))
        subst hnsq
        exact csq k hk (by omega) hck_q hp
      · have hu2 : 2 ≤ u := by
          by_contra! hul
          have h01 : u = 0 ∨ u = 1 := by omega
          rcases h01 with rfl | rfl <;> simp at hu <;> omega
        have hqu : q ∣ u := by
          have hum : u.minFac ∣ m :=
            dvd_trans (Nat.minFac_dvd u) ⟨q * q, by rw [ht, hu]; ring⟩
          have heq := hprime_eq_q u.minFac (Nat.minFac_prime (by omega)) hum
          rw [← heq]
          exact Nat.minFac_dvd u
        have hqle : q ≤ u := Nat.le_of_dvd (by omega) hqu
        have hq3le : q ^ 3 ≤ m := by
          rw [ht, hu, pow_succ', sq]
          exact Nat.mul_le_mul_left q (Nat.mul_le_mul_left q hqle)
        omega

end OMA.R_mo_516812_R1_H1_R1_H1_R1_H1_R1_H1_R1_H1_R2_H1_R1_H1_R1_H1_R1_H1_R1
