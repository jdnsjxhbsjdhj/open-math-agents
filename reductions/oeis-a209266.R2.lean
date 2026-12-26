import OMAStatements.S_oeis_a209266
import Mathlib

/-!
# Reduction of oeis-a209266: the finite range of primes up to 1000

`A209266` claims that for every `n ≥ 3` there is an even 5-smooth `j` with
`p - j` and `p + j` prime, where `p` is the `n`-th prime.  This file splits the claim at
`p = 1000`:

* `H1`: the claim for every prime `5 ≤ q ≤ 1000` (proved here by computation: a witness
  table and a kernel primality test);
* `H2`: the claim for every prime `q > 1000` (the residual, open part).

`main` derives the indexed statement `OMA.S_oeis_a209266.main` from `H1` and `H2`, using only
that `p n` is prime and monotone in `n` and the single value `p 3 = 5`.
-/

namespace OMA.R_oeis_a209266_R2

open OMA.S_oeis_a209266

/-- Trial division with explicit fuel and divisor bound: true when no `d ≤ e < d + f`
with `e < n` divides `n`. -/
private def trial (n : ℕ) : ℕ → ℕ → Bool
  | 0, _ => true
  | f + 1, d => if d < n ∧ n % d = 0 then false else trial n f (d + 1)

lemma trial_eq_true {n f d : ℕ} (h : trial n f d = true) :
    ∀ e, d ≤ e → e < d + f → e < n → n % e ≠ 0 := by
  induction f generalizing d with
  | zero =>
      intro e _ h2 _
      omega
  | succ f ih =>
      intro e h1 h2 hen
      unfold trial at h
      split at h
      · simp at h
      · rename_i hd
        by_cases he : e = d
        · subst he
          intro hmod
          exact hd ⟨hen, hmod⟩
        · exact ih h e (by omega) (by omega) hen

lemma trial_eq_true_of {n f d : ℕ} (h : ∀ e, d ≤ e → e < d + f → e < n → n % e ≠ 0) :
    trial n f d = true := by
  induction f generalizing d with
  | zero => rfl
  | succ f ih =>
      unfold trial
      rw [if_neg]
      · exact ih (fun e h1 h2 hen => h e (by omega) (by omega) hen)
      · rintro ⟨hdn, hmod⟩
        exact h d le_rfl (by omega) hdn hmod

/-- Kernel-friendly primality test for `n ≤ 50 * 50`: trial division by `2, …, 52`. -/
private def isPrimeB (n : ℕ) : Bool := decide (2 ≤ n) && trial n 50 2

lemma isPrimeB_sound {n : ℕ} (hn : n ≤ 2500) (h : isPrimeB n = true) : Nat.Prime n := by
  rw [Nat.prime_def_le_sqrt]
  rw [isPrimeB, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨h2, ht⟩ := h
  refine ⟨h2, fun m hm2 hms hmpos => ?_⟩
  have hs200 : Nat.sqrt n ≤ 50 := by
    have h1 : Nat.sqrt n ≤ Nat.sqrt 2500 := Nat.sqrt_le_sqrt hn
    have h2 : Nat.sqrt 2500 = 50 := by
      rw [show (2500 : ℕ) = 50 * 50 by norm_num, Nat.sqrt_eq]
    omega
  have hmn : m < n := by
    have := Nat.sqrt_lt_self (by omega : 1 < n)
    omega
  exact (trial_eq_true ht m (by omega) (by omega) hmn) (Nat.mod_eq_zero_of_dvd hmpos)

lemma isPrimeB_complete {n : ℕ} (h : Nat.Prime n) : isPrimeB n = true := by
  rw [isPrimeB, Bool.and_eq_true]
  refine ⟨by simpa using h.two_le, trial_eq_true_of ?_⟩
  intro e he2 helt hen heq
  rcases h.eq_one_or_self_of_dvd e (Nat.dvd_of_mod_eq_zero heq) with h1 | h1
  · omega
  · omega

/-- Boolean test that `j` is 5-smooth: `j` divides `2 ^ 14 * 3 ^ 9 * 5 ^ 6`. -/
private def smooth5b (j : ℕ) : Bool := (j != 0) && ((2 ^ 14 * 3 ^ 9 * 5 ^ 6) % j == 0)

lemma smooth5_of_dvd_pow {j a b c : ℕ} (h : j ∣ 2 ^ a * 3 ^ b * 5 ^ c) : Smooth5 j := by
  intro q hq
  obtain ⟨hqp, hqdj, -⟩ := Nat.mem_primeFactors.mp hq
  have hqd : q ∣ (2 ^ a * 3 ^ b) * 5 ^ c := by
    simpa [mul_assoc] using hqdj.trans h
  have h2 : q ∣ 2 → q = 2 := fun hd => (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_two).mp hd
  have h3 : q ∣ 3 → q = 3 := fun hd => (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_three).mp hd
  have h5 : q ∣ 5 → q = 5 := fun hd => (Nat.prime_dvd_prime_iff_eq hqp Nat.prime_five).mp hd
  rcases hqp.dvd_mul.mp hqd with h1 | h1
  · rcases hqp.dvd_mul.mp h1 with h2' | h3'
    · have := h2 (hqp.dvd_of_dvd_pow h2')
      omega
    · have := h3 (hqp.dvd_of_dvd_pow h3')
      omega
  · have := h5 (hqp.dvd_of_dvd_pow h1)
    omega

lemma smooth5_of_smooth5b {j : ℕ} (h : smooth5b j = true) : Smooth5 j := by
  rw [smooth5b, Bool.and_eq_true, bne_iff_ne, ne_eq] at h
  obtain ⟨hj0, hmod⟩ := h
  rw [beq_iff_eq] at hmod
  exact smooth5_of_dvd_pow (j := j) (a := 14) (b := 9) (c := 6) (Nat.dvd_of_mod_eq_zero hmod)

/-- Witness table: for each prime `5 ≤ q ≤ 1000`, the smallest even 5-smooth `j` with
`q - j` and `q + j` prime. -/
private def jt : List (ℕ × ℕ) := [
 (5, 2),
 (7, 4),
 (11, 6),
 (13, 6),
 (17, 6),
 (19, 12),
 (23, 6),
 (29, 12),
 (31, 12),
 (37, 6),
 (41, 12),
 (43, 24),
 (47, 6),
 (53, 6),
 (59, 12),
 (61, 18),
 (67, 6),
 (71, 12),
 (73, 6),
 (79, 18),
 (83, 24),
 (89, 18),
 (97, 30),
 (101, 12),
 (103, 6),
 (107, 6),
 (109, 30),
 (113, 24),
 (127, 24),
 (131, 18),
 (137, 30),
 (139, 12),
 (149, 18),
 (151, 12),
 (157, 6),
 (163, 36),
 (167, 30),
 (173, 6),
 (179, 12),
 (181, 18),
 (191, 60),
 (193, 30),
 (197, 30),
 (199, 72),
 (211, 12),
 (223, 60),
 (227, 30),
 (229, 48),
 (233, 6),
 (239, 12),
 (241, 30),
 (251, 12),
 (257, 6),
 (263, 6),
 (269, 12),
 (271, 60),
 (277, 6),
 (281, 12),
 (283, 54),
 (293, 24),
 (307, 24),
 (311, 48),
 (313, 36),
 (317, 36),
 (331, 18),
 (337, 30),
 (347, 36),
 (349, 18),
 (353, 6),
 (359, 90),
 (367, 30),
 (373, 6),
 (379, 30),
 (383, 36),
 (389, 30),
 (397, 24),
 (401, 18),
 (409, 12),
 (419, 30),
 (421, 12),
 (431, 12),
 (433, 24),
 (439, 18),
 (443, 24),
 (449, 18),
 (457, 90),
 (461, 18),
 (463, 24),
 (467, 24),
 (479, 12),
 (487, 54),
 (491, 12),
 (499, 120),
 (503, 54),
 (509, 48),
 (521, 72),
 (523, 24),
 (541, 120),
 (547, 24),
 (557, 36),
 (563, 6),
 (569, 48),
 (571, 30),
 (577, 30),
 (587, 30),
 (593, 6),
 (599, 120),
 (601, 30),
 (607, 6),
 (613, 6),
 (617, 24),
 (619, 12),
 (631, 12),
 (641, 120),
 (643, 30),
 (647, 6),
 (653, 6),
 (659, 18),
 (661, 30),
 (673, 54),
 (677, 24),
 (683, 36),
 (691, 18),
 (701, 18),
 (709, 18),
 (719, 120),
 (727, 96),
 (733, 6),
 (739, 12),
 (743, 96),
 (751, 18),
 (757, 30),
 (761, 60),
 (769, 18),
 (773, 54),
 (787, 36),
 (797, 24),
 (809, 12),
 (811, 72),
 (821, 60),
 (823, 36),
 (827, 30),
 (829, 90),
 (839, 18),
 (853, 24),
 (857, 30),
 (859, 48),
 (863, 24),
 (877, 90),
 (881, 60),
 (883, 24),
 (887, 24),
 (907, 30),
 (911, 30),
 (919, 90),
 (929, 18),
 (937, 30),
 (941, 12),
 (947, 6),
 (953, 24),
 (967, 30),
 (971, 60),
 (977, 6),
 (983, 30),
 (991, 72),
 (997, 90)
]

private def jf (q : ℕ) : ℕ := ((jt.find? (fun p => p.1 == q)).map (·.2)).getD 0

set_option maxRecDepth 100000 in
lemma key : ∀ q ∈ List.range 1001, isPrimeB q = true → 5 ≤ q →
    (2 ≤ jf q ∧ jf q ≤ q ∧ 2 ∣ jf q ∧ isPrimeB (q - jf q) = true ∧
      isPrimeB (q + jf q) = true ∧ smooth5b (jf q) = true) := by
  decide

/-- Finite part: every prime `5 ≤ q ≤ 1000` is the centre of a 3-prime progression with
5-smooth even gap. -/
def H1 : Prop := ∀ q : ℕ, Nat.Prime q → 5 ≤ q → q ≤ 1000 →
  ∃ j : ℕ, 2 ≤ j ∧ j ≤ q ∧ 2 ∣ j ∧ Nat.Prime (q - j) ∧ Nat.Prime (q + j) ∧ Smooth5 j

/-- Residual tail: the same claim for primes above `1000`. -/
def H2 : Prop := ∀ q : ℕ, Nat.Prime q → 1000 < q →
  ∃ j : ℕ, 2 ≤ j ∧ j ≤ q ∧ 2 ∣ j ∧ Nat.Prime (q - j) ∧ Nat.Prime (q + j) ∧ Smooth5 j

lemma H1_proof : H1 := by
  intro q hq h5 hq1
  have hpr : isPrimeB q = true := isPrimeB_complete hq
  have hmem : q ∈ List.range 1001 := List.mem_range.mpr (by omega)
  obtain ⟨hj2, hjq, hdvd, hp1, hp2, hsm⟩ := key q hmem hpr h5
  exact ⟨jf q, hj2, hjq, hdvd, isPrimeB_sound (by omega) hp1, isPrimeB_sound (by omega) hp2,
    smooth5_of_smooth5b hsm⟩

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a209266.main := by
  intro h1 h2 n hn
  have hinf : Set.Infinite {q : ℕ | Nat.Prime q} := Nat.infinite_setOfPred_prime
  have hqprime : Nat.Prime (p n) := Nat.nth_mem_of_infinite hinf (n - 1)
  have hp3 : p 3 = 5 := by
    have hcnt : Nat.count Nat.Prime 5 = 2 := by decide
    simpa [p, hcnt] using Nat.nth_count (p := Nat.Prime) (n := 5) (by norm_num)
  have hmono : p 3 ≤ p n := Nat.nth_monotone hinf (show 3 - 1 ≤ n - 1 by omega)
  have hq5 : 5 ≤ p n := hp3 ▸ hmono
  have key' : ∀ j : ℕ, 2 ≤ j → j ≤ p n → 2 ∣ j → Nat.Prime (p n - j) →
      Nat.Prime (p n + j) → Smooth5 j → 0 < a n := by
    intro j hj2 hjq hdvd hm hp hsm
    rw [a, Finset.card_pos]
    exact ⟨j, by simp only [Finset.mem_filter, Finset.mem_Icc]; exact ⟨⟨hj2, hjq⟩, hdvd, hm, hp, hsm⟩⟩
  by_cases hle : p n ≤ 1000
  · obtain ⟨j, hj2, hjq, hdvd, hm, hp, hsm⟩ := h1 (p n) hqprime hq5 hle
    exact key' j hj2 hjq hdvd hm hp hsm
  · obtain ⟨j, hj2, hjq, hdvd, hm, hp, hsm⟩ := h2 (p n) hqprime (by omega)
    exact key' j hj2 hjq hdvd hm hp hsm

end OMA.R_oeis_a209266_R2
