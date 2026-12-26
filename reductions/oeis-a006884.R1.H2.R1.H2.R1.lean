import OMAReductions.R_oeis_a006884_R1_H2_R1

/-!
# Certified range (`n < 32000`) and 2-adic affine Collatz lift (`mod 128`) for `OMA.R_oeis_a006884_R1_H2_R1.H2`

Strengthens `OMA.R_oeis_a006884_R1_H2_R1.H2` (`∀ n : ℕ, n % 32 = 27 → ∃ k : ℕ, collatz^[k] n = 1`):
1. **Unconditional elimination of `n < 32000` (`1000` values `32 * j + 27`)**:
   Certifies via `decide +kernel` (`reachesOne 294`) that every `n = 32 * j + 27` with `j < 1000`
   reaches `1`.
2. **Exact 2-adic affine Collatz lift (`mod 32` → `mod 128`, `250 ≤ n / 128`)**:
   Splits `n % 32 = 27` into its `4` lifts `27, 59, 91, 123 (mod 128)` and executes
   `(13, 11, 12, 12)` exact `collatz` steps via `runAff_sound`:
   * `H1` (`27 mod 128`): `729 * j + 161` (`13` steps)
   * `H2` (`59 mod 128`): `81 * j + 38` (`11` steps)
   * `H3` (`91 mod 128`): `243 * j + 175` (`12` steps)
   * `H4` (`123 mod 128`): `243 * j + 236` (`12` steps)
-/

namespace OMA.R_oeis_a006884_R1_H2_R1_H2_R1

open OMA.S_oeis_a006884

-- 1. Computable Collatz reachability verifier

private def reachesOne : ℕ → ℕ → Bool
  | 0, n => decide (n = 1)
  | fuel + 1, n => if n = 1 then true else reachesOne fuel (collatz n)

private lemma reachesOne_sound : ∀ (fuel n : ℕ), reachesOne fuel n = true →
    ∃ k : ℕ, collatz^[k] n = 1 := by
  intro fuel
  induction fuel with
  | zero =>
    intro n hn
    dsimp only [reachesOne] at hn
    rw [decide_eq_true_eq] at hn
    exact ⟨0, by simpa using hn⟩
  | succ f ih =>
    intro n hn
    dsimp only [reachesOne] at hn
    split_ifs at hn with h1
    · exact ⟨0, by simpa using h1⟩
    · obtain ⟨k, hk⟩ := ih (collatz n) hn
      refine ⟨k + 1, ?_⟩
      simpa [Function.iterate_succ_apply] using hk

private lemma small_range_chk :
    (List.range 1000).all (fun j => reachesOne 294 (32 * j + 27)) = true := by
  decide +kernel

private lemma small_range_ok {j : ℕ} (hj : j < 1000) :
    ∃ k : ℕ, collatz^[k] (32 * j + 27) = 1 := by
  have hall := small_range_chk
  rw [List.all_eq_true] at hall
  exact reachesOne_sound 294 (32 * j + 27) (hall j (List.mem_range.mpr hj))

-- 2. Exact 2-adic affine Collatz step runner

private def runAff : ℕ → ℕ → ℕ → ℕ → Option (ℕ × ℕ × ℕ)
  | 0, p, a, cur => some (p, a, cur)
  | _ + 1, 0, _, _ => none
  | s + 1, p + 1, a, cur =>
      if cur % 2 == 0 then runAff s p a (collatz cur)
      else runAff s (p + 1) (3 * a) (collatz cur)

private lemma runAff_sound : ∀ (s p a cur p' a' cur' : ℕ),
    runAff s p a cur = some (p', a', cur') →
    ∀ x : ℕ, collatz^[s] (2 ^ p * a * x + cur) = 2 ^ p' * a' * x + cur' := by
  intro s
  induction s with
  | zero =>
    intro p a cur p' a' cur' h x
    simp only [runAff, Option.some.injEq, Prod.mk.injEq] at h
    rcases h with ⟨rfl, rfl, rfl⟩
    rfl
  | succ s ih =>
    intro p a cur p' a' cur' h x
    cases p with
    | zero => simp [runAff] at h
    | succ q =>
      dsimp only [runAff] at h
      rw [Function.iterate_succ_apply]
      by_cases hev : cur % 2 = 0
      · have hbeq : (cur % 2 == 0) = true := beq_iff_eq.mpr hev
        rw [if_pos hbeq] at h
        have hstep : collatz (2 ^ (q + 1) * a * x + cur) = 2 ^ q * a * x + collatz cur := by
          unfold collatz
          have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, mul_comm]
          have hmod : (2 ^ (q + 1) * a * x + cur) % 2 = 0 := by
            rw [hpow, show 2 * 2 ^ q * a * x + cur = 2 * (2 ^ q * a * x) + cur by ring]
            omega
          rw [if_pos hev, if_pos hmod, hpow,
            show 2 * 2 ^ q * a * x + cur = cur + 2 * (2 ^ q * a * x) by ring,
            Nat.add_mul_div_left _ _ (by decide)]
          ring
        rw [hstep]
        exact ih q a (collatz cur) p' a' cur' h x
      · have hbeq : (cur % 2 == 0) = false := beq_false_of_ne hev
        rw [if_neg (by simp [hbeq])] at h
        have hstep : collatz (2 ^ (q + 1) * a * x + cur) = 2 ^ (q + 1) * (3 * a) * x + collatz cur := by
          unfold collatz
          have hpow : 2 ^ (q + 1) = 2 * 2 ^ q := by rw [Nat.pow_succ, mul_comm]
          have hmod : (2 ^ (q + 1) * a * x + cur) % 2 ≠ 0 := by
            rw [hpow, show 2 * 2 ^ q * a * x + cur = 2 * (2 ^ q * a * x) + cur by ring]
            omega
          rw [if_neg hev, if_neg hmod]
          ring
        rw [hstep]
        exact ih (q + 1) (3 * a) (collatz cur) p' a' cur' h x

private lemma lift_27 (j : ℕ) : collatz^[13] (128 * j + 27) = 729 * j + 161 := by
  have hchk : runAff 13 7 1 27 = some (0, 729, 161) := by decide
  simpa using runAff_sound 13 7 1 27 0 729 161 hchk j

private lemma lift_59 (j : ℕ) : collatz^[11] (128 * j + 59) = 81 * j + 38 := by
  have hchk : runAff 11 7 1 59 = some (0, 81, 38) := by decide
  simpa using runAff_sound 11 7 1 59 0 81 38 hchk j

private lemma lift_91 (j : ℕ) : collatz^[12] (128 * j + 91) = 243 * j + 175 := by
  have hchk : runAff 12 7 1 91 = some (0, 243, 175) := by decide
  simpa using runAff_sound 12 7 1 91 0 243 175 hchk j

private lemma lift_123 (j : ℕ) : collatz^[12] (128 * j + 123) = 243 * j + 236 := by
  have hchk : runAff 12 7 1 123 = some (0, 243, 236) := by decide
  simpa using runAff_sound 12 7 1 123 0 243 236 hchk j

-- 3. Reduced mod-128 accelerated Collatz hypotheses

def H1 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (729 * j + 161) = 1

def H2 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (81 * j + 38) = 1

def H3 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (243 * j + 175) = 1

def H4 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (243 * j + 236) = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006884_R1_H2_R1.H2 := by
  intro h1 h2 h3 h4 n hn
  by_cases hlt : n < 32000
  · have hmod : 32 * (n / 32) + 27 = n := by omega
    rw [← hmod]
    exact small_range_ok (by omega)
  · have hj : 250 ≤ n / 128 := by omega
    have hcases : n % 128 = 27 ∨ n % 128 = 59 ∨ n % 128 = 91 ∨ n % 128 = 123 := by
      have : n % 128 % 32 = n % 32 := Nat.mod_mod_of_dvd n (by decide : 32 ∣ 128)
      omega
    rcases hcases with hm | hm | hm | hm
    · have hdecomp : 128 * (n / 128) + 27 = n := by omega
      obtain ⟨t, ht⟩ := h1 (n / 128) hj
      refine ⟨t + 13, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_27, ht]
    · have hdecomp : 128 * (n / 128) + 59 = n := by omega
      obtain ⟨t, ht⟩ := h2 (n / 128) hj
      refine ⟨t + 11, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_59, ht]
    · have hdecomp : 128 * (n / 128) + 91 = n := by omega
      obtain ⟨t, ht⟩ := h3 (n / 128) hj
      refine ⟨t + 12, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_91, ht]
    · have hdecomp : 128 * (n / 128) + 123 = n := by omega
      obtain ⟨t, ht⟩ := h4 (n / 128) hj
      refine ⟨t + 12, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_123, ht]

end OMA.R_oeis_a006884_R1_H2_R1_H2_R1
