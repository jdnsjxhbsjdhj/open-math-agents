import OMAStatements.S_oeis_a245688

/-!
# A245688 with the even Fibonacci index gaps separated

When the smallest Fibonacci number is 5, the Lucas square identity settles
gap 2 and excludes every even gap 2r with 2 ≤ r ≤ j, where j is the middle
Fibonacci index. This extends the fixed-gap calculations in desk notes
#997515 and #998278 by dannyward630.
-/

open OMA.S_oeis_a245688

namespace OMA.R_oeis_a245688_R3

private theorem fib_step (n : ℕ) : (Nat.fib (n + 2) : ℤ) = (Nat.fib (n + 1) : ℤ) + (Nat.fib n : ℤ) := by
  rw [Nat.fib_add_two, Nat.cast_add, add_comm]

private theorem fib_pair_add (j r : ℕ) :
    (Nat.fib (j + r) : ℤ) = (Nat.fib j : ℤ) * ((Nat.fib (r + 1) : ℤ) - (Nat.fib r : ℤ)) + (Nat.fib (j + 1) : ℤ) * (Nat.fib r : ℤ) ∧
    (Nat.fib (j + r + 1) : ℤ) = (Nat.fib j : ℤ) * (Nat.fib r : ℤ) + (Nat.fib (j + 1) : ℤ) * (Nat.fib (r + 1) : ℤ) := by
  induction r with
  | zero => simp
  | succ r ih =>
    obtain ⟨h₁, h₂⟩ := ih
    constructor
    · change (Nat.fib (j + r + 1) : ℤ) =
        (Nat.fib j : ℤ) * ((Nat.fib (r + 2) : ℤ) - (Nat.fib (r + 1) : ℤ)) + (Nat.fib (j + 1) : ℤ) * (Nat.fib (r + 1) : ℤ)
      rw [h₂, fib_step r]
      ring
    · change (Nat.fib (j + r + 2) : ℤ) =
        (Nat.fib j : ℤ) * (Nat.fib (r + 1) : ℤ) + (Nat.fib (j + 1) : ℤ) * (Nat.fib (r + 2) : ℤ)
      rw [fib_step (j + r), h₁, h₂, fib_step r]
      ring

private theorem fib_pair_double (r : ℕ) :
    (Nat.fib (2 * r) : ℤ) = 2 * (Nat.fib r : ℤ) * (Nat.fib (r + 1) : ℤ) - (Nat.fib r : ℤ) ^ 2 ∧
    (Nat.fib (2 * r + 1) : ℤ) = (Nat.fib r : ℤ) ^ 2 + (Nat.fib (r + 1) : ℤ) ^ 2 := by
  rw [show 2 * r = r + r by omega]
  obtain ⟨h₁, h₂⟩ := fib_pair_add r r
  constructor
  · rw [h₁]
    ring
  · rw [h₂]
    ring

private theorem cast_lucas_step (n : ℕ) :
    (lucas (n + 2) : ℤ) = (lucas (n + 1) : ℤ) + lucas n := by
  change ((lucas (n + 1) + lucas n : ℕ) : ℤ) = _
  simp only [Nat.cast_add]

private theorem lucas_pair (n : ℕ) :
    (lucas n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ∧
    (lucas (n + 1) : ℤ) = 2 * (Nat.fib (n + 2) : ℤ) - (Nat.fib (n + 1) : ℤ) := by
  induction n with
  | zero => decide
  | succ n ih =>
    refine ⟨ih.2, ?_⟩
    change (lucas (n + 2) : ℤ) = 2 * (Nat.fib (n + 3) : ℤ) - (Nat.fib (n + 2) : ℤ)
    rw [cast_lucas_step n, ih.1, ih.2, fib_step (n + 1), fib_step n]
    ring

private theorem lucas_fib (n : ℕ) : (lucas n : ℤ) = 2 * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) :=
  (lucas_pair n).1

private theorem fib_cassini (n : ℕ) :
    (Nat.fib (n + 1) : ℤ) ^ 2 - (Nat.fib n : ℤ) * (Nat.fib (n + 1) : ℤ) - (Nat.fib n : ℤ) ^ 2 = (-1 : ℤ) ^ n := by
  induction n with
  | zero => decide
  | succ n ih =>
    rw [pow_succ, fib_step n]
    linear_combination -ih

theorem lucas_fibonacci_gap (j r : ℕ) :
    (lucas (j + r) : ℤ) ^ 2 - 5 * (Nat.fib j : ℤ) * Nat.fib (j + 2 * r) =
      (-1 : ℤ) ^ j * (lucas r : ℤ) ^ 2 := by
  rw [lucas_fib (j + r), lucas_fib r, (fib_pair_add j r).1, (fib_pair_add j r).2,
    (fib_pair_add j (2 * r)).1, (fib_pair_double r).1, (fib_pair_double r).2,
    ← fib_cassini j]
  ring

private theorem lucas_double (r : ℕ) :
    (lucas (2 * r) : ℤ) = (lucas r : ℤ) ^ 2 - 2 * (-1 : ℤ) ^ r := by
  rw [lucas_fib (2 * r), lucas_fib r, (fib_pair_double r).1, (fib_pair_double r).2,
    ← fib_cassini r]
  ring

private theorem lucas_mono {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) : lucas a ≤ lucas b := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
  induction k with
  | zero => simp
  | succ k ih =>
    refine (ih (by omega)).trans ?_
    obtain ⟨z, hz⟩ : ∃ z, a + k = z + 1 := ⟨a + k - 1, by omega⟩
    have hs : lucas (z + 1) ≤ lucas (z + 2) := by
      change lucas (z + 1) ≤ lucas (z + 1) + lucas z
      omega
    rwa [show a + (k + 1) = z + 2 by omega, hz]

private theorem sign_cases (k : ℕ) : (-1 : ℤ) ^ k = 1 ∨ (-1 : ℤ) ^ k = -1 := by
  induction k with
  | zero => simp
  | succ k ih => rcases ih with h | h <;> norm_num [pow_succ, h]

theorem no_even_gap_of_half_gap_le {n j r : ℕ} (hr : 2 ≤ r) (hj : r ≤ j) :
    n ^ 2 + 1 ≠ 5 * Nat.fib j * Nat.fib (j + 2 * r) := by
  intro h
  let b : ℤ := lucas r
  let c : ℤ := lucas (j + r)
  have hb : 3 ≤ b := by
    have hmono := lucas_mono (a := 2) (by decide) hr
    change 3 ≤ lucas r at hmono
    change 3 ≤ (lucas r : ℤ)
    exact_mod_cast hmono
  have hc' : (lucas (2 * r) : ℤ) ≤ c := by
    have hmono := lucas_mono (a := 2 * r) (by omega) (b := j + r) (by omega)
    change (lucas (2 * r) : ℤ) ≤ (lucas (j + r) : ℤ)
    exact_mod_cast hmono
  have hbound : b ^ 2 ≤ c + 2 := by
    rw [lucas_double] at hc'
    change b ^ 2 - 2 * (-1 : ℤ) ^ r ≤ c at hc'
    rcases sign_cases r with hs | hs <;> rw [hs] at hc' <;> omega
  have hbig : 9 ≤ b ^ 2 := by
    have hh := mul_nonneg (show 0 ≤ b - 3 by omega) (show 0 ≤ b + 3 by omega)
    nlinarith only [hh]
  have hc : 1 ≤ c := by omega
  have hgap : b ^ 2 + 1 < 2 * c - 1 := by omega
  have hprod : (n : ℤ) ^ 2 + 1 = 5 * (Nat.fib j : ℤ) * Nat.fib (j + 2 * r) := by
    exact_mod_cast h
  have rel : c ^ 2 - ((n : ℤ) ^ 2 + 1) = (-1 : ℤ) ^ j * b ^ 2 := by
    rw [hprod]
    exact lucas_fibonacci_gap j r
  have hnear : (c - 1) ^ 2 < (n : ℤ) ^ 2 ∧ (n : ℤ) ^ 2 < (c + 1) ^ 2 ∧
      (n : ℤ) ^ 2 ≠ c ^ 2 := by
    rcases sign_cases j with hs | hs <;> rw [hs] at rel
    all_goals
      refine ⟨by nlinarith only [rel, hgap, hbig, hc],
        by nlinarith only [rel, hgap, hbig, hc], fun he => ?_⟩
      nlinarith only [rel, hbig, he]
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
  have hp : (2 : ℕ) ≠ 0 := by decide
  have hl := (pow_lt_pow_iff_left₀ (by omega : 0 ≤ c - 1) hn hp).mp hnear.1
  have hu := (pow_lt_pow_iff_left₀ hn (by omega : 0 ≤ c + 1) hp).mp hnear.2.1
  exact hnear.2.2 (congrArg (fun x : ℤ => x ^ 2) (by omega))

theorem even_lucas_of_gap_two {n j : ℕ} (hj : 3 ≤ j)
    (h : n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib (j + 2)) : ∃ k, n = lucas (2 * k) := by
  let c : ℤ := lucas (j + 1)
  have hc : 3 ≤ c := by
    have hm := lucas_mono (a := 2) (by decide) (b := j + 1) (by omega)
    change 3 ≤ lucas (j + 1) at hm
    change 3 ≤ (lucas (j + 1) : ℤ)
    exact_mod_cast hm
  have hprod : (n : ℤ) ^ 2 + 1 = 5 * (Nat.fib j : ℤ) * Nat.fib (j + 2) := by
    exact_mod_cast h
  have hrel : c ^ 2 - ((n : ℤ) ^ 2 + 1) = (-1 : ℤ) ^ j := by
    rw [hprod]
    simpa [lucas] using lucas_fibonacci_gap j 1
  have hn : 0 ≤ (n : ℤ) := Int.natCast_nonneg n
  have hp : (2 : ℕ) ≠ 0 := by decide
  obtain he | ho : j = 2 * (j / 2) ∨ j = 2 * (j / 2) + 1 := by omega
  · have hs : (-1 : ℤ) ^ j = 1 := by rw [he, pow_mul]; norm_num
    rw [hs] at hrel
    have hl : (c - 1) ^ 2 < (n : ℤ) ^ 2 := by nlinarith only [hrel, hc]
    have hu : (n : ℤ) ^ 2 < c ^ 2 := by linarith only [hrel]
    have hlow := (pow_lt_pow_iff_left₀ (by omega : 0 ≤ c - 1) hn hp).mp hl
    have hhigh := (pow_lt_pow_iff_left₀ hn (by omega : 0 ≤ c) hp).mp hu
    omega
  · have hs : (-1 : ℤ) ^ j = -1 := by rw [ho, pow_add, pow_mul]; norm_num
    rw [hs] at hrel
    have heq : (n : ℤ) = c :=
      (pow_left_inj₀ hn (by omega : 0 ≤ c) hp).mp (by linarith only [hrel])
    refine ⟨j / 2 + 1, ?_⟩
    rw [show 2 * (j / 2 + 1) = j + 1 by omega]
    change (n : ℤ) = (lucas (j + 1) : ℤ) at heq
    exact_mod_cast heq


/-- Triples whose smallest Fibonacci factor differs from 5. -/
def H1 : Prop :=
  ∀ n i j k : ℕ, 0 < n → 1 < Nat.fib i → Nat.fib i < Nat.fib j →
    Nat.fib j < Nat.fib k → n ^ 2 + 1 = Nat.fib i * Nat.fib j * Nat.fib k →
    i ≠ 5 → n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- Triples with smallest factor 5 and an odd gap above the middle index. -/
def H2 : Prop :=
  ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → (k - j) % 2 = 1 →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

/-- Triples with smallest factor 5 and an even gap exceeding twice the middle index. -/
def H3 : Prop :=
  ∀ n j k : ℕ, 0 < n → 5 < Nat.fib j → Nat.fib j < Nat.fib k →
    n ^ 2 + 1 = 5 * Nat.fib j * Nat.fib k → (k - j) % 2 = 0 → 3 * j < k →
    n ≠ 99 → n ≠ 15075 → ∃ m, n = lucas (2 * m)

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a245688.main := by
  intro h1 h2 h3 n ⟨hn, i, j, k, hi, hij, hjk, hprod⟩ h99 h15075
  by_cases h5 : i = 5
  · subst i
    have five : Nat.fib 5 = 5 := by decide
    rw [five] at hij hprod
    have hj : 5 < j := by
      by_contra! h
      have hf := Nat.fib_mono h
      rw [five] at hf
      omega
    have hjk' : j < k := by
      by_contra! h
      exact (not_lt_of_ge (Nat.fib_mono h)) hjk
    let r := (k - j) / 2
    obtain ho | he : k = j + 2 * r + 1 ∨ k = j + 2 * r := by
      dsimp [r]
      omega
    · exact h2 n j k hn hij hjk hprod (by omega) h99 h15075
    · by_cases hb : j < r
      · exact h3 n j k hn hij hjk hprod (by omega) (by omega) h99 h15075
      · by_cases hr : r = 1
        · have hk : k = j + 2 := by omega
          exact even_lucas_of_gap_two (n := n) (j := j) (by omega) (by simpa only [hk] using hprod)
        · exact (no_even_gap_of_half_gap_le (n := n) (j := j) (r := r)
            (by omega) (by omega) (by rwa [← he])).elim
  · exact h1 n i j k hn hi hij hjk hprod h5 h99 h15075

end OMA.R_oeis_a245688_R3
