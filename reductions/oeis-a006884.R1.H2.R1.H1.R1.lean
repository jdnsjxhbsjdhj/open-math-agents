import OMAReductions.R_oeis_a006884_R1_H2_R1

/-!
# Certified range (`n < 32000`) and 2-adic affine Collatz lift (`mod 128`) for `OMA.R_oeis_a006884_R1_H2_R1.H1`

Strengthens `OMA.R_oeis_a006884_R1_H2_R1.H1` (`∀ n : ℕ, n % 32 = 11 → ∃ k : ℕ, collatz^[k] n = 1`):
1. **Unconditional elimination of `n < 32000` (`1000` values `32 * j + 11`)**:
   Certifies via `decide +kernel` (`reachesOne 283`) that every `n = 32 * j + 11` with `j < 1000`
   reaches `1`.
2. **Exact 2-adic affine Collatz lift (`mod 32` → `mod 128`, `250 ≤ n / 128`)**:
   Splits `n % 32 = 11` into its `4` lifts `11, 43, 75, 107 (mod 128)` and executes
   `(11, 11, 10, 12)` exact `collatz` steps via `runAff_sound`:
   * `H1` (`11 mod 128`): `81 * j + 8` (`11` steps)
   * `H2` (`43 mod 128`): `81 * j + 28` (`11` steps)
   * `H3` (`75 mod 128`): `27 * j + 16` (`10` steps)
   * `H4` (`107 mod 128`): `243 * j + 206` (`12` steps)
-/

namespace OMA.R_oeis_a006884_R1_H2_R1_H1_R1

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
    (List.range 1000).all (fun j => reachesOne 283 (32 * j + 11)) = true := by
  decide +kernel

private lemma small_range_ok {j : ℕ} (hj : j < 1000) :
    ∃ k : ℕ, collatz^[k] (32 * j + 11) = 1 := by
  have hall := small_range_chk
  rw [List.all_eq_true] at hall
  exact reachesOne_sound 283 (32 * j + 11) (hall j (List.mem_range.mpr hj))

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

private lemma lift_11 (j : ℕ) : collatz^[11] (128 * j + 11) = 81 * j + 8 := by
  have hchk : runAff 11 7 1 11 = some (0, 81, 8) := by decide
  simpa using runAff_sound 11 7 1 11 0 81 8 hchk j

private lemma lift_43 (j : ℕ) : collatz^[11] (128 * j + 43) = 81 * j + 28 := by
  have hchk : runAff 11 7 1 43 = some (0, 81, 28) := by decide
  simpa using runAff_sound 11 7 1 43 0 81 28 hchk j

private lemma lift_75 (j : ℕ) : collatz^[10] (128 * j + 75) = 27 * j + 16 := by
  have hchk : runAff 10 7 1 75 = some (0, 27, 16) := by decide
  simpa using runAff_sound 10 7 1 75 0 27 16 hchk j

private lemma lift_107 (j : ℕ) : collatz^[12] (128 * j + 107) = 243 * j + 206 := by
  have hchk : runAff 12 7 1 107 = some (0, 243, 206) := by decide
  simpa using runAff_sound 12 7 1 107 0 243 206 hchk j

-- 3. Reduced mod-128 accelerated Collatz hypotheses

def H1 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (81 * j + 8) = 1

def H2 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (81 * j + 28) = 1

def H3 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (27 * j + 16) = 1

def H4 : Prop :=
  ∀ j : ℕ, 250 ≤ j → ∃ t : ℕ, collatz^[t] (243 * j + 206) = 1

theorem main : H1 → H2 → H3 → H4 → OMA.R_oeis_a006884_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n hn
  by_cases hlt : n < 32000
  · have hmod : 32 * (n / 32) + 11 = n := by omega
    rw [← hmod]
    exact small_range_ok (by omega)
  · have hj : 250 ≤ n / 128 := by omega
    have hcases : n % 128 = 11 ∨ n % 128 = 43 ∨ n % 128 = 75 ∨ n % 128 = 107 := by
      have : n % 128 % 32 = n % 32 := Nat.mod_mod_of_dvd n (by decide : 32 ∣ 128)
      omega
    rcases hcases with hm | hm | hm | hm
    · have hdecomp : 128 * (n / 128) + 11 = n := by omega
      obtain ⟨t, ht⟩ := h1 (n / 128) hj
      refine ⟨t + 11, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_11, ht]
    · have hdecomp : 128 * (n / 128) + 43 = n := by omega
      obtain ⟨t, ht⟩ := h2 (n / 128) hj
      refine ⟨t + 11, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_43, ht]
    · have hdecomp : 128 * (n / 128) + 75 = n := by omega
      obtain ⟨t, ht⟩ := h3 (n / 128) hj
      refine ⟨t + 10, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_75, ht]
    · have hdecomp : 128 * (n / 128) + 107 = n := by omega
      obtain ⟨t, ht⟩ := h4 (n / 128) hj
      refine ⟨t + 12, ?_⟩
      rw [Function.iterate_add_apply, ← hdecomp, lift_107, ht]

end OMA.R_oeis_a006884_R1_H2_R1_H1_R1
