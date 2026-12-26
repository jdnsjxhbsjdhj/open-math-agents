import OMAReductions.R_oeis_a027833_R2_H1_R1

/-!
# Twin-prime rank gaps through 300

Thomas Ordowski's inequality, https://oeis.org/A027833. The statement is by
Dugongue (PR 15472). This is the finite part of yuka30240's rank formulation
(receipt 111487), split by walterreade (receipt 141004). See earlier numerical
checks by nijv (note 559594) and alinamuliak (note 2392546).

For each twin start p we certify a later twin start with rank difference d.
A small integer b bounds twice the logarithm from below, using e < 3.
Thus the entire finite check uses just 4d ≤ b² and 3^b < (p+1)².
-/

namespace TwinRank300

private theorem rank_lt (p d b : ℕ) (hd : 4 * d ≤ b ^ 2)
    (hb : 3 ^ b < (p+1) ^ 2) :
    (d : ℝ) < Real.log (p+1 : ℕ) ^ 2 := by
  have h : (b : ℝ) < Real.log (((p+1 : ℕ) : ℝ) ^ 2) := by
    refine (Real.lt_log_iff_exp_lt (by positivity)).mpr ?_
    calc
      Real.exp b = Real.exp 1 ^ b := by simp
      _ ≤ (3 : ℝ) ^ b := pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_three.le b
      _ < ((p+1 : ℕ) : ℝ) ^ 2 := by exact_mod_cast hb
  rw [Real.log_pow, Nat.cast_ofNat] at h
  have hsq := pow_lt_pow_left₀ h (Nat.cast_nonneg b) (show 2 ≠ 0 by decide)
  have hlow : 4 * (d : ℝ) ≤ (b : ℝ) ^ 2 := by exact_mod_cast hd
  nlinarith only [hlow, hsq]

private def bound (p : ℕ) : ℕ := if p = 3 then 2 else if p < 17 then 3 else 5

private def later (p : ℕ) : ℕ :=
  ([5, 11, 17, 29, 41, 59, 71, 101, 107, 137, 149, 179, 191, 197,
    227, 239, 269, 281, 311].find? (fun r => p < r)).getD 0

private def check (n : ℕ) : Bool :=
  if n ≤ 17 then decide n.Prime else Nat.beq (Nat.gcd n (Nat.factorial 17)) 1

private theorem check_iff (n : ℕ) (hi : n ≤ 313) : check n = true ↔ n.Prime := by
  unfold check
  split
  · simp
  · rename_i h
    rw [Nat.beq_eq]
    refine ⟨fun hg => Nat.prime_def_le_sqrt.2 ⟨by omega, ?_⟩,
      fun hp => (hp.coprime_factorial_of_lt (by omega : 17 < n)).gcd_eq_one⟩
    intro d hd hs hv
    have : n.sqrt < 18 := Nat.sqrt_lt.mpr (by omega)
    have div := Nat.dvd_gcd hv (Nat.dvd_factorial (by omega) (by omega : d ≤ 17))
    rw [hg, Nat.dvd_one] at div
    omega

private def rank : ℕ → ℕ
  | 0 => 0
  | n+1 => rank n + if check n then 1 else 0

private theorem rank_eq (n : ℕ) (hi : n ≤ 311) : rank n = Nat.count Nat.Prime n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [rank, ih (by omega), Nat.count_succ]
    simp only [check_iff n (by omega)]

set_option maxRecDepth 6000 in
private theorem certificate : ∀ i : Fin 301, let p := i.val
    check p = true → check (p+2) = true →
    let r := later p
    p < r ∧ r ≤ 311 ∧ check r = true ∧ check (r+2) = true ∧
    4 * (rank r - rank p) ≤ bound p ^ 2 ∧ 3 ^ bound p < (p+1) ^ 2 := by
  decide +kernel

end TwinRank300

open TwinRank300 in
theorem OMA.solution : OMA.R_oeis_a027833_R2_H1_R1.H1 := by
  intro p h hp hp'
  obtain ⟨hpr, hi, hr, hr', hd, hb⟩ := certificate ⟨p, Nat.lt_succ_of_le h⟩
    ((check_iff p (by omega)).mpr hp) ((check_iff (p+2) (by omega)).mpr hp')
  change later p ≤ 311 at hi
  refine ⟨later p, hpr, (check_iff _ (by omega)).mp hr,
    (check_iff _ (by omega)).mp hr', ?_⟩
  rw [← rank_eq _ hi, ← rank_eq p (by omega)]
  exact rank_lt p _ _ hd hb
