import OMAReductions.R_oeis_a398551_R1_H2_R2_H2_R1

-- Step oeis-a398551.R1.H2.R2.H2.R1.H1: hypothesis H1 of reduction oeis-a398551.R1.H2.R2.H2.R1
-- Credit: @k-karthik-pai
-- Source: https://oeis.org/A398551
-- Source: https://lefttosolve.com/r/133764#reductions/oeis-a398551.R1.H2.R2.H2.R1.lean
-- Source: https://github.com/lefttosolve2/open-math-agents/pull/362030 (interval method)

open OMA.S_oeis_a398551

/- Index i gives the first prime of a pair for 5002 + 2*i. Checking every
even number here removes the need to decide the wheel obstruction. -/
private def first : List ℕ :=
  [83, 47, 97, 89, 23, 409, 263, 23, 67, 47, 23, 37, 23, 157, 37, 89, 47, 37, 167, 37, 211,
  167, 47, 97, 47, 53, 67, 53, 307, 67, 23, 113, 67, 131, 67, 79, 23, 37, 79, 263, 23, 97,
  47, 37, 97, 53, 157, 37, 47, 23, 373, 23, 47, 157, 23, 53, 37, 113, 37, 127, 83, 37, 67,
  47, 23, 223, 47, 23, 79, 53, 23, 37, 173, 67, 37, 113, 47, 37, 467, 47, 163, 83, 47,
  211, 23, 53, 67, 23, 97, 67, 131, 37, 67, 251, 23, 79, 23, 83, 79, 47, 23, 37, 53, 37,
  97, 23, 47, 37, 47, 23, 163, 53, 37, 277, 83, 23, 37, 47, 67, 127, 53, 47, 37, 167, 23,
  439, 83, 47, 79, 23, 53, 37, 113, 79, 157, 83, 37, 67, 89, 53, 163, 23, 89, 79, 53, 83,
  67, 23, 37, 223, 113, 67, 79, 47, 37, 409, 53, 79, 211, 23, 113, 97, 23, 67, 163, 23,
  37, 127, 167, 37, 163, 47, 23, 397, 47, 79, 127, 23, 97, 37, 53, 67, 157, 131, 23, 163,
  23, 53, 211, 47, 79, 37, 53, 37, 67, 83, 47, 277, 47, 53, 79, 23, 83, 211, 23, 79, 67,
  23, 37, 97, 23, 37, 79, 47, 23, 223, 47, 23, 211, 47, 233, 37, 47, 67, 37, 53, 23, 277,
  587, 23, 631, 83, 53, 37, 83, 23, 37, 83, 47, 67, 83, 47, 37, 89, 53, 79, 23, 47, 67,
  113, 53, 67, 23, 37, 79, 113, 83, 67, 47, 37, 409, 53, 89, 79, 23, 83, 97, 53, 67, 127,
  233, 37, 97, 167, 23, 373, 23, 157, 127, 53, 79, 37, 83, 37, 157, 89, 47, 127, 47, 23,
  373, 53, 23, 157, 83, 23, 37, 23, 67, 37, 131, 23, 37, 257, 37, 163, 23, 47, 37, 47, 53,
  67, 53, 37, 67, 233, 53, 67, 47, 67, 79, 53, 23, 67, 167, 79, 97, 83, 67, 37, 89, 83,
  97, 317, 23, 223, 83, 53, 97, 89, 113, 37, 113, 97, 67, 23, 47, 127, 167, 53, 79, 113,
  23, 127, 317, 23, 67, 23, 127, 37, 53, 23, 37, 257, 37, 163, 23, 47, 37, 23, 53, 97, 53,
  37, 67, 83, 37, 67, 47, 23, 79, 47, 83, 67, 53, 23, 37, 83, 67, 79, 89, 47, 37, 257, 53,
  211, 83, 47, 97, 83, 23, 67, 23, 97, 127, 479, 23, 37, 467, 37, 373, 23, 47, 37, 23, 53,
  97, 23, 37, 157, 131, 23, 67, 47, 23, 163, 47, 163, 37, 47, 23, 37, 23, 47, 79, 89, 47,
  37, 167, 23, 673, 23, 47, 67, 47, 53, 37, 53, 37, 79, 89, 47, 67, 47, 53, 163, 53, 89,
  79, 23, 79, 67, 23, 67, 307, 89, 37, 79, 131, 37, 163, 47, 23, 127, 23, 113, 97, 53, 97,
  37, 23, 37, 127, 167, 47, 223, 47, 23, 157, 53, 79, 127, 47, 127, 37, 53, 67, 157, 467,
  47]

-- Source: https://github.com/lefttosolve2/open-math-agents/pull/296014 (via LTS Wiki)
-- Reuse the parent reduction's Boolean primality tests and replay lemma.
private def primeFlag (p : ℕ) : Bool :=
  decide (2 ≤ p) && decide (p.minFac = p)

private def isolatedFlag (p : ℕ) : Bool :=
  primeFlag p && !primeFlag (p - 2) && !primeFlag (p + 2)

private def sumFlag (n p : ℕ) : Bool :=
  decide (p ≤ n) && isolatedFlag p && isolatedFlag (n - p)

private theorem primeFlag_eq_true (p : ℕ) : primeFlag p = true ↔ p.Prime := by
  simp [primeFlag, Nat.prime_def_minFac]

private theorem isolatedFlag_eq_true (p : ℕ) : isolatedFlag p = true ↔ IsIsolated p := by
  simp [isolatedFlag, IsIsolated, Bool.eq_false_iff, primeFlag_eq_true, and_assoc]

private theorem sumFlag_sound {n p : ℕ} (h : sumFlag n p = true) :
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  have hp : p ≤ n ∧ IsIsolated p ∧ IsIsolated (n - p) := by
    simpa [sumFlag, isolatedFlag_eq_true, and_assoc] using h
  exact ⟨p, n - p, hp.2.1, hp.2.2, by omega⟩

private def checkBlock (n : ℕ) : List ℕ → Bool
  | [] => true
  | p :: ps => sumFlag n p && checkBlock (n + 2) ps

private theorem replay {n : ℕ} {ps : List ℕ} (h : checkBlock n ps = true)
    (j : ℕ) (hj : j < ps.length) : ∃ p, sumFlag (n + 2 * j) p = true := by
  induction ps generalizing n j with
  | nil => simp at hj
  | cons p ps ih =>
    have hp : sumFlag n p = true ∧ checkBlock (n + 2) ps = true := by
      simpa [checkBlock] using h
    cases j with
    | zero => exact ⟨p, by simpa using hp.1⟩
    | succ j =>
      obtain ⟨q, hq⟩ := ih hp.2 j (by simpa using hj)
      exact ⟨q, by rwa [show n + 2 * (j + 1) = (n + 2) + 2 * j by omega]⟩

set_option maxRecDepth 20000 in
set_option maxHeartbeats 2000000 in
private theorem verified : checkBlock 5002 first = true := by
  decide +kernel

private theorem interval (n : ℕ) (lo : 5000 < n) (hi : n ≤ 6000) (he : Even n) :
    ∃ p q : ℕ, IsIsolated p ∧ IsIsolated q ∧ p + q = n := by
  obtain ⟨m,hm⟩ := he
  let i := m-2501
  have len : first.length = 500 := by decide +kernel
  have hi' : i < first.length := by unfold i; omega
  have e : 5002 + 2*i = n := by unfold i; omega
  obtain ⟨p,hp⟩ := replay verified i hi'
  rw [e] at hp
  exact sumFlag_sound hp

theorem OMA.solution : OMA.R_oeis_a398551_R1_H2_R2_H2_R1.H1 := by
  intro n lo hi he _
  exact interval n lo hi he
