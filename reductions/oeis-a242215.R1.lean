import OMAStatements.S_oeis_a242215

/-!
Reduction `oeis-a242215.R1` of the conjecture that infinitely many composite
Fermat numbers `F_n = 2^(2^n) + 1` have no divisor of the form `18 * k + 5`.

We prove directly:
1. `fermatNumber_mod_18_odd`: for every odd `n ≥ 1`, `F_n % 18 = 5`, so `F_n`
   itself is a divisor of the form `18 * k + 5`. Hence every valid index `n` is even!
2. `fermatNumber_mod_18_even`: for every even `n ≥ 2`, `F_n % 18 = 17` (and in
   particular `F_n` is odd and coprime to `3` and `5`).
3. `fermatNumber_strictMono` converts unboundedness of valid even indices `n`
   into `Set.Infinite` of the set of Fermat numbers.
4. For `n ≤ 4`, `F_0, F_1, F_2, F_3, F_4` are all prime, so every valid index
   satisfies `Even n` and `6 ≤ n`.

This splits the remaining open problem into:
* `H1`: medium range `6 ≤ N < 20` for even indices `n = 2 * j`;
* `H2`: asymptotic regime `20 ≤ N` for even indices `n = 2 * j`.
-/

namespace OMA.R_oeis_a242215_R1

private lemma two_pow_two_pow_mod_18 (n : ℕ) (hn : 1 ≤ n) :
    (2 ^ 2 ^ n) % 18 = if Even n then 16 else 4 := by
  induction n with
  | zero => omega
  | succ n ih =>
    by_cases h0 : n = 0
    · subst h0; norm_num
    · have ih' := ih (by omega)
      have hsq : 2 ^ 2 ^ (n + 1) = (2 ^ 2 ^ n) * (2 ^ 2 ^ n) := by
        rw [← pow_add, pow_succ]; ring_nf
      rw [hsq, Nat.mul_mod, ih']
      by_cases he : Even n
      · have hno : ¬ Even (n + 1) := by rwa [Nat.even_add_one, not_not]
        simp [he, hno]
      · have hyes : Even (n + 1) := by rwa [Nat.even_add_one]
        simp [he, hyes]

private lemma fermatNumber_mod_18_odd {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ Even n) :
    Nat.fermatNumber n % 18 = 5 := by
  unfold Nat.fermatNumber
  rw [Nat.add_mod, two_pow_two_pow_mod_18 n hn]
  simp [hodd]

private lemma fermatNumber_mod_18_even {n : ℕ} (hn : 2 ≤ n) (hev : Even n) :
    Nat.fermatNumber n % 18 = 17 := by
  unfold Nat.fermatNumber
  rw [Nat.add_mod, two_pow_two_pow_mod_18 n (by omega)]
  simp [hev]

private lemma fermatNumber_not_valid_of_odd {n : ℕ} (hn : 1 ≤ n) (hodd : ¬ Even n) :
    ¬ (∀ k : ℕ, ¬ (18 * k + 5 ∣ Nat.fermatNumber n)) := by
  intro hall
  have hmod : Nat.fermatNumber n % 18 = 5 := fermatNumber_mod_18_odd hn hodd
  have heq : 18 * (Nat.fermatNumber n / 18) + 5 = Nat.fermatNumber n := by
    have := Nat.div_add_mod (Nat.fermatNumber n) 18
    omega
  exact hall (Nat.fermatNumber n / 18) (by rw [heq])

private lemma fermatNumber_strictMono : StrictMono Nat.fermatNumber := by
  apply strictMono_nat_of_lt_succ
  intro n
  unfold Nat.fermatNumber
  have hlt : 2 ^ n < 2 ^ (n + 1) := Nat.pow_lt_pow_right (by norm_num) (Nat.lt_succ_self n)
  have hlt2 : 2 ^ (2 ^ n) < 2 ^ (2 ^ (n + 1)) := Nat.pow_lt_pow_right (by norm_num) hlt
  omega

/-- Medium range `6 ≤ N < 20`: an even index `2 * j > N` whose Fermat number is composite
and free of divisors `18 * k + 5`. -/
def H1 : Prop :=
  ∀ N : ℕ, 6 ≤ N → N < 20 →
    ∃ j : ℕ, N < 2 * j ∧ ¬ (Nat.fermatNumber (2 * j)).Prime ∧
      ∀ k : ℕ, ¬ (18 * k + 5 ∣ Nat.fermatNumber (2 * j))

/-- Asymptotic regime `20 ≤ N`: an even index `2 * j > N` whose Fermat number is composite
and free of divisors `18 * k + 5` (with `F_{2j} ≡ 17 (mod 18)` proved above). -/
def H2 : Prop :=
  ∀ N : ℕ, 20 ≤ N →
    ∃ j : ℕ, N < 2 * j ∧ ¬ (Nat.fermatNumber (2 * j)).Prime ∧
      ∀ k : ℕ, ¬ (18 * k + 5 ∣ Nat.fermatNumber (2 * j))

theorem main : H1 → H2 → type_of% @OMA.S_oeis_a242215.main := by
  intro h1 h2
  rw [Set.infinite_iff_exists_gt]
  intro M
  let N := max M 6
  have hex : ∃ j : ℕ, N < 2 * j ∧ ¬ (Nat.fermatNumber (2 * j)).Prime ∧
      ∀ k : ℕ, ¬ (18 * k + 5 ∣ Nat.fermatNumber (2 * j)) := by
    by_cases hlt20 : N < 20
    · exact h1 N (le_max_right M 6) hlt20
    · exact h2 N (by omega)
  rcases hex with ⟨j, hNj, hnp, hndvd⟩
  refine ⟨Nat.fermatNumber (2 * j), ⟨⟨2 * j, rfl⟩, ?_, hnp, hndvd⟩, ?_⟩
  · unfold Nat.fermatNumber
    have : 1 ≤ 2 ^ 2 ^ (2 * j) := Nat.one_le_pow _ _ (by norm_num)
    omega
  · have hle : 2 * j ≤ Nat.fermatNumber (2 * j) := fermatNumber_strictMono.id_le (2 * j)
    have hMN : M ≤ N := le_max_left M 6
    omega

end OMA.R_oeis_a242215_R1
