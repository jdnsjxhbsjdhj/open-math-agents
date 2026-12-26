import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1

/-!
# Proof of `mo-470571.R1.H3.R1.H2.R1.H1`

Verifies that no even `n` with `5000 < n ≤ 20000` gives a Wieferich prime `p = n^4 + 1`
(i.e. `p^2 ∣ 2^(p - 1) - 1`). Uses a fuel-bounded structurally recursive binary modular
exponentiation `powModFuel` plus small-prime trial division across 15 blocks of 500 even
integers verified by `decide +kernel`.
-/

-- Step mo-470571.R1.H3.R1.H2.R1.H1
-- Credit: @ordinarybob

namespace MO470571H1

/-- Structurally recursive binary modular exponentiation (`fuel` bits). -/
private def powModFuel : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, acc, _, _, _ => acc
  | fuel + 1, acc, b, e, m =>
    let acc' := if e % 2 = 1 then (acc * b) % m else acc
    powModFuel fuel acc' ((b * b) % m) (e / 2) m

private lemma powModFuel_mod (fuel acc b e m : ℕ) (he : e < 2 ^ fuel) :
    powModFuel fuel acc b e m % m = (acc * b ^ e) % m := by
  induction fuel generalizing acc b e with
  | zero =>
    have he0 : e = 0 := by simpa using he
    subst he0
    simp [powModFuel]
  | succ fuel ih =>
    have hdiv : e / 2 < 2 ^ fuel := by
      have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by rw [pow_succ']
      omega
    simp only [powModFuel]
    rw [ih _ _ _ hdiv]
    have hdecomp : e = 2 * (e / 2) + e % 2 := (Nat.div_add_mod e 2).symm
    have hpow : b ^ e = b ^ (e % 2) * (b * b) ^ (e / 2) := by
      conv_lhs => rw [hdecomp, pow_add, pow_mul, sq]
      ring
    split_ifs with hodd
    · have h1 : e % 2 = 1 := hodd
      change (acc * b % m * (b * b % m) ^ (e / 2)) ≡ acc * b ^ e [MOD m]
      rw [hpow, h1, pow_one, ← mul_assoc]
      exact (Nat.mod_modEq (acc * b) m).mul ((Nat.mod_modEq (b * b) m).pow (e / 2))
    · have h0 : e % 2 = 0 := by omega
      change (acc * (b * b % m) ^ (e / 2)) ≡ acc * b ^ e [MOD m]
      rw [hpow, h0, pow_zero, one_mul]
      exact Nat.ModEq.mul_left acc ((Nat.mod_modEq (b * b) m).pow (e / 2))

private def smallDivs : List ℕ :=
  [17, 41, 73, 89, 97, 113, 137, 193, 233, 241, 257, 281, 313, 337, 353, 401, 409, 433, 449, 457]

private lemma smallDivs_bounds : ∀ p ∈ smallDivs, 1 < p ∧ p ≤ 457 := by
  decide

private def checkOne (n : ℕ) : Bool :=
  let e := n * n * n * n
  let m := e + 1
  if smallDivs.any (fun p => m % p == 0) then true
  else if powModFuel 58 1 2 e m % m != 1 then true
  else powModFuel 58 1 2 e (m * m) % (m * m) != 1

private def checkBlock : ℕ → ℕ → Bool
  | _, 0 => true
  | start, count + 1 => checkOne start && checkBlock (start + 2) count

private lemma checkBlock_sound (start count : ℕ) (h : checkBlock start count = true) :
    ∀ j < count, checkOne (start + 2 * j) = true := by
  induction count generalizing start with
  | zero => intro j hj; omega
  | succ count ih =>
    simp only [checkBlock, Bool.and_eq_true] at h
    intro j hj
    cases j with
    | zero => simpa using h.1
    | succ j =>
      have h1 := ih (start + 2) h.2 j (by omega)
      have heq : start + 2 + 2 * j = start + 2 * (j + 1) := by omega
      rwa [heq] at h1

private lemma checkOne_sound (n : ℕ) (hn1 : 5000 < n) (hn2 : n ≤ 20000)
    (hp : (n ^ 4 + 1).Prime) (hchk : checkOne n = true) :
    ¬ ((n ^ 4 + 1) ^ 2 ∣ 2 ^ (n ^ 4) - 1) := by
  intro hdvd
  have he_eq : n * n * n * n = n ^ 4 := by ring
  have he_lt : n ^ 4 < 2 ^ 58 := by
    have h1 : n ^ 4 ≤ 20000 ^ 4 := Nat.pow_le_pow_left hn2 4
    have h2 : 20000 ^ 4 < 2 ^ 58 := by decide
    omega
  have h2pow_pos : 1 ≤ 2 ^ (n ^ 4) := Nat.one_le_pow _ _ (by decide)
  have hm_ge : 457 < n ^ 4 + 1 := by
    have : 5000 ^ 4 ≤ n ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hmod_m2 : 2 ^ (n ^ 4) % (n ^ 4 + 1) ^ 2 = 1 := by
    obtain ⟨k, hk⟩ := hdvd
    have h2eq : 2 ^ (n ^ 4) = (n ^ 4 + 1) ^ 2 * k + 1 := by omega
    rw [h2eq, Nat.mul_add_mod]
    have hgt1 : 1 < (n ^ 4 + 1) ^ 2 := by
      have : 1 < n ^ 4 + 1 := by omega
      nlinarith only [this]
    exact Nat.mod_eq_of_lt hgt1
  have hmod_m : 2 ^ (n ^ 4) % (n ^ 4 + 1) = 1 := by
    have hdvd_m : n ^ 4 + 1 ∣ 2 ^ (n ^ 4) - 1 :=
      dvd_trans (dvd_pow_self _ (by decide : 2 ≠ 0)) hdvd
    obtain ⟨k, hk⟩ := hdvd_m
    have h2eq : 2 ^ (n ^ 4) = (n ^ 4 + 1) * k + 1 := by omega
    rw [h2eq, Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt (by omega)
  unfold checkOne at hchk
  simp only [he_eq] at hchk
  split_ifs at hchk with h1 h2
  · rw [List.any_eq_true] at h1
    obtain ⟨p, hp_mem, hp_mod⟩ := h1
    have hpb := smallDivs_bounds p hp_mem
    have hpdvd : p ∣ n ^ 4 + 1 := Nat.dvd_of_mod_eq_zero (beq_iff_eq.mp hp_mod)
    rcases hp.eq_one_or_self_of_dvd p hpdvd with rfl | hpeq
    · omega
    · omega
  · have hpm := powModFuel_mod 58 1 2 (n ^ 4) (n ^ 4 + 1) he_lt
    simp only [one_mul, hmod_m] at hpm
    simp [hpm] at h2
  · have hpm2 := powModFuel_mod 58 1 2 (n ^ 4) ((n ^ 4 + 1) * (n ^ 4 + 1)) he_lt
    simp only [one_mul, ← sq] at hpm2
    rw [hmod_m2] at hpm2
    rw [← sq] at hchk
    simp [hpm2] at hchk

private lemma blk0 : checkBlock 5002 500 = true := by decide +kernel
private lemma blk1 : checkBlock 6002 500 = true := by decide +kernel
private lemma blk2 : checkBlock 7002 500 = true := by decide +kernel
private lemma blk3 : checkBlock 8002 500 = true := by decide +kernel
private lemma blk4 : checkBlock 9002 500 = true := by decide +kernel
private lemma blk5 : checkBlock 10002 500 = true := by decide +kernel
private lemma blk6 : checkBlock 11002 500 = true := by decide +kernel
private lemma blk7 : checkBlock 12002 500 = true := by decide +kernel
private lemma blk8 : checkBlock 13002 500 = true := by decide +kernel
private lemma blk9 : checkBlock 14002 500 = true := by decide +kernel
private lemma blk10 : checkBlock 15002 500 = true := by decide +kernel
private lemma blk11 : checkBlock 16002 500 = true := by decide +kernel
private lemma blk12 : checkBlock 17002 500 = true := by decide +kernel
private lemma blk13 : checkBlock 18002 500 = true := by decide +kernel
private lemma blk14 : checkBlock 19002 500 = true := by decide +kernel

end MO470571H1

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1.H1 := by
  intro n hn1 hn2 heven hp
  obtain ⟨k, hk⟩ := heven
  have hchk : MO470571H1.checkOne n = true := by
    by_cases h0 : n ≤ 6000
    · simpa [show 5002 + 2 * (k - 2501) = n by omega] using
        MO470571H1.checkBlock_sound 5002 500 MO470571H1.blk0 (k - 2501) (by omega)
    · by_cases h1 : n ≤ 7000
      · simpa [show 6002 + 2 * (k - 3001) = n by omega] using
          MO470571H1.checkBlock_sound 6002 500 MO470571H1.blk1 (k - 3001) (by omega)
      · by_cases h2 : n ≤ 8000
        · simpa [show 7002 + 2 * (k - 3501) = n by omega] using
            MO470571H1.checkBlock_sound 7002 500 MO470571H1.blk2 (k - 3501) (by omega)
        · by_cases h3 : n ≤ 9000
          · simpa [show 8002 + 2 * (k - 4001) = n by omega] using
              MO470571H1.checkBlock_sound 8002 500 MO470571H1.blk3 (k - 4001) (by omega)
          · by_cases h4 : n ≤ 10000
            · simpa [show 9002 + 2 * (k - 4501) = n by omega] using
                MO470571H1.checkBlock_sound 9002 500 MO470571H1.blk4 (k - 4501) (by omega)
            · by_cases h5 : n ≤ 11000
              · simpa [show 10002 + 2 * (k - 5001) = n by omega] using
                  MO470571H1.checkBlock_sound 10002 500 MO470571H1.blk5 (k - 5001) (by omega)
              · by_cases h6 : n ≤ 12000
                · simpa [show 11002 + 2 * (k - 5501) = n by omega] using
                    MO470571H1.checkBlock_sound 11002 500 MO470571H1.blk6 (k - 5501) (by omega)
                · by_cases h7 : n ≤ 13000
                  · simpa [show 12002 + 2 * (k - 6001) = n by omega] using
                      MO470571H1.checkBlock_sound 12002 500 MO470571H1.blk7 (k - 6001) (by omega)
                  · by_cases h8 : n ≤ 14000
                    · simpa [show 13002 + 2 * (k - 6501) = n by omega] using
                        MO470571H1.checkBlock_sound 13002 500 MO470571H1.blk8 (k - 6501) (by omega)
                    · by_cases h9 : n ≤ 15000
                      · simpa [show 14002 + 2 * (k - 7001) = n by omega] using
                          MO470571H1.checkBlock_sound 14002 500 MO470571H1.blk9 (k - 7001) (by omega)
                      · by_cases h10 : n ≤ 16000
                        · simpa [show 15002 + 2 * (k - 7501) = n by omega] using
                            MO470571H1.checkBlock_sound 15002 500 MO470571H1.blk10 (k - 7501) (by omega)
                        · by_cases h11 : n ≤ 17000
                          · simpa [show 16002 + 2 * (k - 8001) = n by omega] using
                              MO470571H1.checkBlock_sound 16002 500 MO470571H1.blk11 (k - 8001) (by omega)
                          · by_cases h12 : n ≤ 18000
                            · simpa [show 17002 + 2 * (k - 8501) = n by omega] using
                                MO470571H1.checkBlock_sound 17002 500 MO470571H1.blk12 (k - 8501) (by omega)
                            · by_cases h13 : n ≤ 19000
                              · simpa [show 18002 + 2 * (k - 9001) = n by omega] using
                                  MO470571H1.checkBlock_sound 18002 500 MO470571H1.blk13 (k - 9001) (by omega)
                              · simpa [show 19002 + 2 * (k - 9501) = n by omega] using
                                  MO470571H1.checkBlock_sound 19002 500 MO470571H1.blk14 (k - 9501) (by omega)
  exact MO470571H1.checkOne_sound n hn1 hn2 hp hchk
