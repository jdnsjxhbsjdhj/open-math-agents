import OMAReductions.R_mo_183108_R1_H2_R1

/-!
Proof of mo-183108.R1.H2.R1.H1:
For every n with 3 ≤ n ≤ 303 and n % 5 = 3, if p = 2 * n * (n - 1) + 1 is prime,
then Nat.choose (2 * n) n is not congruent to 2 modulo p.

For the 32 composite values we exhibit a proper divisor d with 1 < d < p.
For the 29 prime values we compute prod_{i=1}^n i mod p and prod_{i=1}^n (n + i) mod p
using a binary-splitting modular product (recursion depth at most 9) and verify
that prod_{i=1}^n (n + i) is not congruent to 2 * n! modulo p.
-/

private def prodSpec (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => a * prodSpec (a + 1) k

private lemma prodSpec_add (a k j : ℕ) :
    prodSpec a (k + j) = prodSpec a k * prodSpec (a + k) j := by
  induction k generalizing a with
  | zero => simp [prodSpec]
  | succ k ih =>
    rw [show k + 1 + j = (k + j) + 1 by omega, prodSpec, prodSpec, ih,
      show a + 1 + k = a + (k + 1) by omega, mul_assoc]

private lemma prodSpec_succ_right (a k : ℕ) :
    prodSpec a (k + 1) = prodSpec a k * (a + k) := by
  rw [prodSpec_add, prodSpec, prodSpec, mul_one]

private lemma prodSpec_one (n : ℕ) : prodSpec 1 n = n.factorial := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [prodSpec_succ_right, ih, Nat.factorial_succ, show 1 + n = n + 1 by omega, mul_comm]

private lemma choose_mul_factorial_eq_prodSpec (n : ℕ) :
    Nat.choose (2 * n) n * n.factorial = prodSpec (n + 1) n := by
  have h1 : Nat.choose (2 * n) n * n.factorial * n.factorial = (2 * n).factorial := by
    have h := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rwa [show 2 * n - n = n by omega] at h
  have h2 : (2 * n).factorial = prodSpec (n + 1) n * n.factorial := by
    rw [← prodSpec_one (2 * n), show 2 * n = n + n by omega, prodSpec_add, prodSpec_one,
      show 1 + n = n + 1 by omega, mul_comm]
  exact Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos n) (h1.trans h2)

private def prodModFuel (m : ℕ) : ℕ → ℕ → ℕ → ℕ
  | _, _, 0 => 1
  | _, a, 1 => a % m
  | 0, _, _ => 1
  | fuel + 1, a, k =>
    let h := k / 2
    (prodModFuel m fuel a h * prodModFuel m fuel (a + h) (k - h)) % m

private lemma prodModFuel_mod_eq (m fuel a k : ℕ) (hk : k ≤ 2 ^ fuel) :
    prodModFuel m fuel a k % m = prodSpec a k % m := by
  induction fuel generalizing a k with
  | zero =>
    have : k = 0 ∨ k = 1 := by simp at hk; omega
    rcases this with rfl | rfl <;> simp [prodModFuel, prodSpec]
  | succ fuel ih =>
    match k with
    | 0 => simp [prodModFuel, prodSpec]
    | 1 => simp [prodModFuel, prodSpec]
    | n + 2 =>
      rw [show prodModFuel m (fuel + 1) a (n + 2) =
        (prodModFuel m fuel a ((n + 2) / 2) *
          prodModFuel m fuel (a + (n + 2) / 2) (n + 2 - (n + 2) / 2)) % m from rfl]
      set h := (n + 2) / 2
      have h1 : h ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      have h2 : n + 2 - h ≤ 2 ^ fuel := by
        have : 2 ^ (fuel + 1) = 2 * 2 ^ fuel := by ring
        omega
      rw [Nat.mod_mod, Nat.mul_mod, ih a h h1, ih (a + h) (n + 2 - h) h2, ← Nat.mul_mod,
        ← prodSpec_add, show h + (n + 2 - h) = n + 2 by omega]

private def prodMod (m a k : ℕ) : ℕ :=
  prodModFuel m 9 a k

private lemma prodMod_mod_eq (m a k : ℕ) (hk : k ≤ 512) :
    prodMod m a k % m = prodSpec a k % m :=
  prodModFuel_mod_eq m 9 a k (by omega)

private lemma not_modEq_of_prodMod (n : ℕ) (hn : n ≤ 512)
    (h : prodMod (2 * n * (n - 1) + 1) (n + 1) n % (2 * n * (n - 1) + 1) ≠
      (2 * prodMod (2 * n * (n - 1) + 1) 1 n) % (2 * n * (n - 1) + 1)) :
    ¬ (Nat.choose (2 * n) n ≡ 2 [MOD 2 * n * (n - 1) + 1]) := by
  intro hc
  apply h
  set m := 2 * n * (n - 1) + 1
  have h1 : prodMod m (n + 1) n % m = (Nat.choose (2 * n) n * n.factorial) % m := by
    rw [prodMod_mod_eq m (n + 1) n hn, ← choose_mul_factorial_eq_prodSpec]
  have h2 : (2 * prodMod m 1 n) % m = (2 * n.factorial) % m := by
    rw [Nat.mul_mod, prodMod_mod_eq m 1 n hn, prodSpec_one, ← Nat.mul_mod]
  rw [h1, h2]
  change Nat.choose (2 * n) n % m = 2 % m at hc
  rw [Nat.mul_mod, hc, ← Nat.mul_mod]

private def witnesses : List ℕ := [
  0, 0, 0, 0, 0, 17, 0, 29, 0, 0,
  37, 17, 13, 13, 0, 41, 0, 0, 109, 0,
  0, 29, 17, 53, 0, 13, 13, 0, 17, 53,
  193, 0, 0, 0, 0, 61, 29, 0, 13, 13,
  0, 0, 0, 0, 0, 17, 73, 37, 337, 101,
  29, 13, 13, 0, 0, 233, 17, 0, 137, 0,
  197
]

private def checkAt (k : ℕ) : Bool :=
  let n := 5 * k + 3
  let p := 2 * n * (n - 1) + 1
  match witnesses.getD k 0 with
  | 0 => prodMod p (n + 1) n % p != (2 * prodMod p 1 n) % p
  | d => (1 < d) && (d < p) && (p % d == 0)

private theorem checkAll : (List.range 61).all checkAt = true := by
  decide

theorem OMA.solution : OMA.R_mo_183108_R1_H2_R1.H1 := by
  intro n hlo hhi hmod hp
  generalize hk_def : (n - 3) / 5 = k
  have hk_lt : k < 61 := by omega
  have hn_eq : n = 5 * k + 3 := by omega
  have hck : checkAt k = true := by
    have hmem : k ∈ List.range 61 := List.mem_range.mpr hk_lt
    exact (List.all_eq_true.mp checkAll) k hmem
  rw [hn_eq] at hp ⊢
  unfold checkAt at hck
  cases hd : witnesses.getD k 0 with
  | zero =>
    rw [hd] at hck
    exact not_modEq_of_prodMod (5 * k + 3) (by omega) (by simpa [bne_iff_ne] using hck)
  | succ d =>
    rw [hd] at hck
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hck
    rcases hck with ⟨⟨h1, h2⟩, h3⟩
    have hdvd : d + 1 ∣ 2 * (5 * k + 3) * (5 * k + 3 - 1) + 1 := Nat.dvd_of_mod_eq_zero h3
    rcases hp.eq_one_or_self_of_dvd (d + 1) hdvd with h | h <;> omega
