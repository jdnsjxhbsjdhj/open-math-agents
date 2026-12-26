import OMAReductions.R_oeis_a083125_R1_H2_R1

-- Step oeis-a083125.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a083125.R1.H2.R1
-- Credit: @mattdax

/-
Use the free outer digit pairs to record a number below N. Rounding their
width up to a multiple of the totient makes the contribution of every inner
pair uniform modulo u. The width of the correction depends only on u, so
the two mirrored copies of the free field cost just a quadratic factor.
-/

-- Credit: @leendertvang-dot for the suggestion to reserve inner pairs.
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/reductions/oeis-a083125.R1.H2.R1.lean#L10-L19 (via LTS Wiki)
-- Credit: @seionwon for the repeated blocks, factorization and parts of
-- the palindrome and modular correction arguments adapted below.

namespace PalindromePacking

open OMA.S_oeis_a083125

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L5-L9 (via LTS Wiki)
private lemma coprime_ten_of_not_dvd {u : ℕ} (h2 : ¬ 2 ∣ u) (h5 : ¬ 5 ∣ u) :
    Nat.Coprime u 10 := by
  have hc2 : Nat.Coprime u 2 := (Nat.prime_two.coprime_iff_not_dvd.mpr h2).symm
  have hc5 : Nat.Coprime u 5 := (Nat.prime_five.coprime_iff_not_dvd.mpr h5).symm
  exact hc2.mul_right hc5

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L11-L35 (via LTS Wiki)
private lemma factor_2_5 : ∀ k : ℕ, 0 < k → ¬ 10 ∣ k →
    ∃ a b u : ℕ, 0 < u ∧ k = 2 ^ a * 5 ^ b * u ∧ Nat.Coprime u 10 := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro hk h10
    by_cases h2 : 2 ∣ k
    · obtain ⟨m, hm⟩ := h2
      have hmpos : 0 < m := by omega
      have hmlt : m < k := by omega
      have hm10 : ¬ 10 ∣ m := fun h => h10 (dvd_trans h ⟨2, by omega⟩)
      obtain ⟨a, b, u, hu, hmeq, hcop⟩ := ih m hmlt hmpos hm10
      refine ⟨a + 1, b, u, hu, ?_, hcop⟩
      rw [hm, hmeq, pow_succ]
      ring
    · by_cases h5 : 5 ∣ k
      · obtain ⟨m, hm⟩ := h5
        have hmpos : 0 < m := by omega
        have hmlt : m < k := by omega
        have hm10 : ¬ 10 ∣ m := fun h => h10 (dvd_trans h ⟨5, by omega⟩)
        obtain ⟨a, b, u, hu, hmeq, hcop⟩ := ih m hmlt hmpos hm10
        refine ⟨a, b + 1, u, hu, ?_, hcop⟩
        rw [hm, hmeq, pow_succ]
        ring
      · exact ⟨0, 0, k, hk, by simp, coprime_ten_of_not_dvd h2 h5⟩

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L37-L41 (via LTS Wiki)
private lemma ofDigits_replicate_zero (n : ℕ) :
    Nat.ofDigits 10 (List.replicate n 0) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, Nat.ofDigits_cons, ih]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L43-L45 (via LTS Wiki)
private lemma ofDigits_append_zeros (l : List ℕ) (n : ℕ) :
    Nat.ofDigits 10 (l ++ List.replicate n 0) = Nat.ofDigits 10 l := by
  rw [Nat.ofDigits_append, ofDigits_replicate_zero, mul_zero, add_zero]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L47-L49 (via LTS Wiki)
private lemma ofDigits_zeros_append (n : ℕ) (l : List ℕ) :
    Nat.ofDigits 10 (List.replicate n 0 ++ l) = 10 ^ n * Nat.ofDigits 10 l := by
  rw [Nat.ofDigits_append, ofDigits_replicate_zero, zero_add, List.length_replicate]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L51-L52 (via LTS Wiki)
private def block (phi : ℕ) : List ℕ :=
  1 :: List.replicate (phi - 1) 0

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L54-L56 (via LTS Wiki)
private def repBlocks (phi : ℕ) : ℕ → List ℕ
  | 0 => []
  | r + 1 => block phi ++ repBlocks phi r

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L58-L60 (via LTS Wiki)
private lemma block_length {phi : ℕ} (hphi : 1 ≤ phi) : (block phi).length = phi := by
  simp [block]
  omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L62-L68 (via LTS Wiki)
private lemma repBlocks_length {phi : ℕ} (hphi : 1 ≤ phi) (r : ℕ) :
    (repBlocks phi r).length = r * phi := by
  induction r with
  | zero => simp [repBlocks]
  | succ r ih =>
    simp [repBlocks, block_length hphi, ih]
    ring

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L70-L72 (via LTS Wiki)
private lemma block_lt_ten {phi d : ℕ} (hd : d ∈ block phi) : d < 10 := by
  simp only [block, List.mem_cons, List.mem_replicate] at hd
  rcases hd with rfl | ⟨_, rfl⟩ <;> omega

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L74-L81 (via LTS Wiki)
private lemma repBlocks_lt_ten {phi r d : ℕ} (hd : d ∈ repBlocks phi r) : d < 10 := by
  induction r with
  | zero => simp [repBlocks] at hd
  | succ r ih =>
    simp only [repBlocks, List.mem_append] at hd
    rcases hd with h | h
    · exact block_lt_ten h
    · exact ih h

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L83-L84 (via LTS Wiki)
private lemma ofDigits_block (phi : ℕ) : Nat.ofDigits 10 (block phi) = 1 := by
  simp [block, Nat.ofDigits_cons]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L86-L90 (via LTS Wiki)
private lemma ofDigits_block_reverse (phi : ℕ) :
    Nat.ofDigits 10 (block phi).reverse = 10 ^ (phi - 1) := by
  have hrev : (block phi).reverse = List.replicate (phi - 1) 0 ++ [1] := by
    simp [block]
  rw [hrev, ofDigits_zeros_append, Nat.ofDigits_singleton, mul_one]

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L92-L95 (via LTS Wiki)
private lemma pow_mul_modEq_one {u phi : ℕ} (h10 : 10 ^ phi ≡ 1 [MOD u]) (m : ℕ) :
    10 ^ (m * phi) ≡ 1 [MOD u] := by
  rw [mul_comm, pow_mul]
  simpa using h10.pow m

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L97-L106 (via LTS Wiki)
private lemma ofDigits_repBlocks_modEq {u phi : ℕ} (hphi : 1 ≤ phi)
    (h10 : 10 ^ phi ≡ 1 [MOD u]) (r : ℕ) :
    Nat.ofDigits 10 (repBlocks phi r) ≡ r [MOD u] := by
  induction r with
  | zero => simp [repBlocks, Nat.ModEq]
  | succ r ih =>
    simp only [repBlocks, Nat.ofDigits_append, ofDigits_block, block_length hphi]
    have h1 := h10.mul ih
    have h2 := Nat.ModEq.add_left 1 h1
    simpa [Nat.add_comm] using h2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L108-L125 (via LTS Wiki)
private lemma ofDigits_repBlocks_rev_modEq {u phi : ℕ} (hphi : 1 ≤ phi)
    (h10 : 10 ^ phi ≡ 1 [MOD u]) (r : ℕ) :
    10 * Nat.ofDigits 10 (repBlocks phi r).reverse ≡ r [MOD u] := by
  induction r with
  | zero => simp [repBlocks, Nat.ModEq]
  | succ r ih =>
    simp only [repBlocks, List.reverse_append, Nat.ofDigits_append, List.length_reverse,
      repBlocks_length hphi, ofDigits_block_reverse, mul_add]
    have hpow : 10 * (10 ^ (r * phi) * 10 ^ (phi - 1)) = 10 ^ (r * phi) * 10 ^ phi := by
      have : 10 * 10 ^ (phi - 1) = 10 ^ phi := by
        conv_rhs => rw [show phi = (phi - 1) + 1 by omega, pow_succ']
      calc 10 * (10 ^ (r * phi) * 10 ^ (phi - 1))
          = 10 ^ (r * phi) * (10 * 10 ^ (phi - 1)) := by ring
        _ = 10 ^ (r * phi) * 10 ^ phi := by rw [this]
    rw [hpow]
    have hmul : 10 ^ (r * phi) * 10 ^ phi ≡ 1 * 1 [MOD u] :=
      (pow_mul_modEq_one h10 r).mul h10
    simpa using ih.add hmul

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L127-L138 (via LTS Wiki)
private lemma digits_len_le_of_lt_pow : ∀ (D k : ℕ), k < 10 ^ D → (Nat.digits 10 k).length ≤ D
  | 0, k, h => by
    have hk : k = 0 := by omega
    subst hk; simp
  | D + 1, k, h => by
    by_cases hk : k = 0
    · subst hk; simp
    · rw [Nat.digits_eq_cons_digits_div (by decide) hk, List.length_cons]
      have hdiv : k / 10 < 10 ^ D := by
        rw [Nat.div_lt_iff_lt_mul (by decide : 0 < 10)]
        simpa [pow_succ] using h
      exact Nat.succ_le_succ (digits_len_le_of_lt_pow D (k / 10) hdiv)

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L140-L142 (via LTS Wiki)
private lemma lt_ten_pow (n : ℕ) : n < 10 ^ n := by
  calc n < 2 ^ n := Nat.lt_two_pow_self
    _ ≤ 10 ^ n := Nat.pow_le_pow_left (by decide) n

private def extra (u : ℕ) : ℕ := u * (u + 1) * Nat.totient u

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L276-L282 (via LTS Wiki)
/-- Choose the number of matching pairs, with a bound independent of C. -/
private lemma correction {u : ℕ} (hu : 0 < u) (hcop : Nat.Coprime u 10) (C : ℕ) :
    ∃ r ≤ u * (u + 1), C + 2 * r ≡ 0 [MOD u] := by
  have hu_odd : u % 2 = 1 := by
    have h2 : ¬ 2 ∣ u := fun h => by
      have hg : 2 ∣ Nat.gcd u 10 := Nat.dvd_gcd h (by decide)
      rw [hcop.gcd_eq_one] at hg
      omega
    omega
  let r : ℕ := (u - C % u) * ((u + 1) / 2)
  refine ⟨r, Nat.mul_le_mul (Nat.sub_le _ _) (Nat.div_le_self _ _), ?_⟩
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L402-L416 (via LTS Wiki)
  have h2half : 2 * ((u + 1) / 2) = u + 1 := by omega
  have h2r : 2 * r = (u - C % u) * (u + 1) := by
    dsimp [r]
    calc 2 * ((u - C % u) * ((u + 1) / 2)) = (u - C % u) * (2 * ((u + 1) / 2)) := by ring
      _ = (u - C % u) * (u + 1) := by rw [h2half]
  have hCmod : C = u * (C / u) + C % u := (Nat.div_add_mod C u).symm
  have hC_le : C % u ≤ u := le_of_lt (Nat.mod_lt C hu)
  have htot : C + 2 * r = u * (C / u + (u - C % u) + 1) := by
    rw [h2r]
    zify [hC_le]
    have : (C : ℤ) = (u : ℤ) * (C / u : ℤ) + (C % u : ℤ) := by exact_mod_cast hCmod
    linarith
  rw [Nat.ModEq, htot]
  simp

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L225-L257 (via LTS Wiki)
/-- Complete a prescribed low field of D digits to a palindrome divisible
by u. It increases the doubled field width by at most a constant. -/
private lemma complete {u D k : ℕ} (hu : 0 < u) (hcop : Nat.Coprime u 10)
    (hDpos : 0 < D) (hD : 10 ^ D ≡ 1 [MOD u]) (hk : 0 < k) (h10 : ¬ 10 ∣ k)
    (hk_lt_pow : k < 10 ^ D) :
    ∃ P Q : ℕ, P = k + 10 ^ D * Q ∧ u ∣ P ∧ IsPalindrome P ∧
      P < 10 ^ (2 * D + 2 * extra u + 1) := by
  let phi := Nat.totient u
  have hphi : 1 ≤ phi := Nat.totient_pos.mpr hu
  have h10phi : 10 ^ phi ≡ 1 [MOD u] := Nat.ModEq.pow_totient hcop.symm
  let kd : List ℕ := Nat.digits 10 k
  have hkd_len : kd.length ≤ D := digits_len_le_of_lt_pow D k hk_lt_pow
  let low : List ℕ := kd ++ List.replicate (D - kd.length) 0
  have hlow_len : low.length = D := by simp [low]; omega
  have hlow_val : Nat.ofDigits 10 low = k := by
    dsimp [low, kd]
    rw [ofDigits_append_zeros, Nat.ofDigits_digits]
  have hlow_lt : ∀ x ∈ low, x < 10 := by
    intro x hx
    simp only [low, List.mem_append, List.mem_replicate] at hx
    rcases hx with h | ⟨_, rfl⟩
    · exact Nat.digits_lt_base (by decide) h
    · omega
  have hkd_cons : kd = (k % 10) :: Nat.digits 10 (k / 10) :=
    Nat.digits_eq_cons_digits_div (by decide) (by omega)
  have hk_mod10 : k % 10 ≠ 0 := fun h => h10 (Nat.dvd_of_mod_eq_zero h)
  let high : List ℕ := low.reverse
  have hhigh_len : high.length = D := by simp [high, hlow_len]
  have hhigh_lt : ∀ x ∈ high, x < 10 := fun x hx => hlow_lt x (List.mem_reverse.mp hx)
  have hhigh_ne : high ≠ [] := by
    intro h
    have : high.length = 0 := by simp [h]
    omega
  have hhigh_last : high.getLast hhigh_ne = k % 10 := by
    have hlow_ne : low ≠ [] := by
      intro h
      have : low.length = 0 := by simp [h]
      omega
    have hlow_head : low.head hlow_ne = k % 10 := by
      simp [low, hkd_cons]
    have : high.getLast hhigh_ne = low.head hlow_ne := by
      simp [high]
    rw [this, hlow_head]
  let H := Nat.ofDigits 10 high
  obtain ⟨r, hr, hCr⟩ := correction hu hcop (k + 10 * H)
  let left := repBlocks phi r
  have hleft_len : left.length = r * phi := repBlocks_length hphi r
  let L : List ℕ := low ++ left ++ [0] ++ left.reverse ++ high
  have hL_rev : L.reverse = L := by
    dsimp [L, high]
    simp [List.append_assoc]
  have hL_lt : ∀ x ∈ L, x < 10 := by
    intro x hx
    simp only [L, List.mem_append, List.mem_cons, List.not_mem_nil, or_false, List.mem_reverse] at hx
    rcases hx with (((h | h) | rfl) | h) | h
    · exact hlow_lt x h
    · exact repBlocks_lt_ten h
    · omega
    · exact repBlocks_lt_ten h
    · exact hhigh_lt x h
  have hlen : L.length = 2 * D + 2 * (r * phi) + 1 := by
    simp only [L, List.length_append, List.length_reverse, List.length_cons, List.length_nil,
      hlow_len, hhigh_len, hleft_len]
    omega
  have hL_ne : L ≠ [] := by
    intro h
    rw [h, List.length_nil] at hlen
    omega
  -- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L309-L322 (via LTS Wiki)
  have hL_last : L.getLast hL_ne ≠ 0 := by
    have : L.getLast hL_ne = high.getLast hhigh_ne := by
      dsimp [L]
      exact List.getLast_append_of_ne_nil _ hhigh_ne
    rw [this, hhigh_last]
    exact hk_mod10
  let P : ℕ := Nat.ofDigits 10 L
  have hP_pal : IsPalindrome P := by
    unfold IsPalindrome
    have hdig : Nat.digits 10 P = L := by
      apply Nat.digits_ofDigits 10 (by decide) L hL_lt
      intro hne
      exact hL_last
    rw [hdig, hL_rev]
  let Q := Nat.ofDigits 10 (left ++ (0 :: (left.reverse ++ high)))
  have hsplit : P = k + 10 ^ D * Q := by
    dsimp [P, L]
    rw [show low ++ left ++ [0] ++ left.reverse ++ high =
      low ++ (left ++ (0 :: (left.reverse ++ high))) by simp [List.append_assoc],
      Nat.ofDigits_append, hlow_val, hlow_len]
  refine ⟨P, Q, hsplit, ?_, hP_pal, ?_⟩
  · have hpower := pow_mul_modEq_one h10phi r
    have hright : 10 * (Nat.ofDigits 10 left.reverse + 10 ^ (r * phi) * H) ≡
        r + 10 * H [MOD u] := by
      rw [mul_add]
      simpa only [one_mul] using
        (ofDigits_repBlocks_rev_modEq hphi h10phi r).add ((hpower.mul_right H).mul_left 10)
    have hQ : Q ≡ r + (r + 10 * H) [MOD u] := by
      dsimp [Q]
      rw [Nat.ofDigits_append, Nat.ofDigits_cons, Nat.ofDigits_append, List.length_reverse,
        hleft_len, zero_add]
      simpa only [one_mul] using (ofDigits_repBlocks_modEq hphi h10phi r).add (hpower.mul hright)
    have hP_mod : P ≡ k + 10 * H + 2 * r [MOD u] := by
      rw [hsplit, show k + 10 * H + 2 * r = k + 1 * (r + (r + 10 * H)) by ring]
      exact (Nat.ModEq.refl k).add (hD.mul hQ)
    exact Nat.dvd_of_mod_eq_zero (by simpa [Nat.ModEq] using hP_mod.trans hCr)
  · have hrlen : r * phi ≤ extra u := Nat.mul_le_mul_right phi hr
    have hP : P < 10 ^ L.length := Nat.ofDigits_lt_base_pow_length (by decide) hL_lt
    exact lt_of_lt_of_le hP (Nat.pow_le_pow_right (by decide) (by omega))

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/a9d43f3c4508fc0ba564b18dc12dba7e2f2249ba/proofs/oeis-a083125.R2.H2.lean#L151-L157 (via LTS Wiki)
/-- The fixed part of the suffix forces the quotient to end in 00...01. -/
private lemma extract {u k a b d E P Q : ℕ} (hd : 0 < d)
    (hkeq : k = 2 ^ a * 5 ^ b * u) (hcop : Nat.Coprime u 10)
    (hE : d + a + b ≤ E) (hsplit : P = k + 10 ^ E * Q) (huP : u ∣ P) :
    ∃ x : ℕ, 0 < x ∧ x % 10 ^ d = 1 ∧ x * k = P := by
  have hab_dvd_10ab : 2 ^ a * 5 ^ b ∣ 10 ^ (a + b) := by
    have h1 : 2 ^ a ∣ 2 ^ (a + b) := pow_dvd_pow 2 (Nat.le_add_right a b)
    have h2 : 5 ^ b ∣ 5 ^ (a + b) := pow_dvd_pow 5 (Nat.le_add_left b a)
    have h10ab : 10 ^ (a + b) = 2 ^ (a + b) * 5 ^ (a + b) := by
      rw [show (10 : ℕ) = 2 * 5 from rfl, mul_pow]
    rw [h10ab]
    exact mul_dvd_mul h1 h2
  have huk : u ∣ k := by rw [hkeq]; exact dvd_mul_left _ _
  have huQ : u ∣ Q := by
    rw [hsplit] at huP
    exact (hcop.pow_right E).dvd_of_dvd_mul_left ((Nat.dvd_add_right huk).mp huP)
  have ha : 10 ^ d * (2 ^ a * 5 ^ b) ∣ 10 ^ E := by
    apply dvd_trans (mul_dvd_mul_left (10 ^ d) hab_dvd_10ab)
    rw [← pow_add]
    exact pow_dvd_pow 10 (by omega)
  have hx : 10 ^ d * k ∣ 10 ^ E * Q := by
    rw [hkeq, ← mul_assoc]
    exact mul_dvd_mul ha huQ
  obtain ⟨w, hw⟩ := hx
  refine ⟨1 + 10 ^ d * w, by omega, ?_, ?_⟩
  · rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (one_lt_pow₀ (by decide) hd.ne')]
  · rw [hsplit, hw]
    ring

private lemma rounded {u : ℕ} (hu : 0 < u) (hcop : Nat.Coprime u 10) (T : ℕ) :
    ∃ D : ℕ, T ≤ D ∧ D ≤ T + Nat.totient u ∧ 10 ^ D ≡ 1 [MOD u] := by
  let phi := Nat.totient u
  have hphi : 0 < phi := Nat.totient_pos.mpr hu
  have h10phi : 10 ^ phi ≡ 1 [MOD u] := Nat.ModEq.pow_totient hcop.symm
  refine ⟨(T / phi + 1) * phi, ?_, ?_, pow_mul_modEq_one h10phi _⟩
  · rw [Nat.add_mul, one_mul, Nat.mul_comm (T / phi)]
    have h := Nat.div_add_mod T phi
    have h' := Nat.mod_lt T hphi
    omega
  · rw [Nat.add_mul, one_mul, Nat.mul_comm (T / phi)]
    exact Nat.add_le_add_right (Nat.mul_div_le T phi) phi

end PalindromePacking

open PalindromePacking OMA.S_oeis_a083125

theorem OMA.solution : OMA.R_oeis_a083125_R1_H2_R1.H1 := by
  intro k hk h10 d hd
  obtain ⟨a, b, u, hu, hkeq, hcop⟩ := factor_2_5 k hk h10
  let E := d + a + b + k
  have hE : d + a + b ≤ E := Nat.le_add_right _ _
  have hEpos : 0 < E := by omega
  have hkE : k < 10 ^ E := lt_of_le_of_lt (Nat.le_add_left _ _) (lt_ten_pow E)
  let K := 2 * (E + 1 + Nat.totient u) + 2 * extra u + 1
  refine ⟨10 ^ K, by positivity, ?_⟩
  intro N
  by_cases hN : N = 0
  · exact ⟨∅, by simp [hN]⟩
  let L := Nat.log 10 N
  have hL : 10 ^ L ≤ N := Nat.pow_log_le_self 10 hN
  have hNpow : N < 10 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide) N
  obtain ⟨D, hDlo, hDhi, hD⟩ := rounded hu hcop (E + (L + 1))
  have hbound : 10 ^ (2 * D + 2 * extra u + 1) ≤ 10 ^ K * N ^ 2 := by
    calc 10 ^ (2 * D + 2 * extra u + 1)
        ≤ 10 ^ (K + L * 2) := Nat.pow_le_pow_right (by decide) (by dsimp [K]; omega)
      _ = 10 ^ K * (10 ^ L) ^ 2 := by rw [pow_add, pow_mul]
      _ ≤ 10 ^ K * N ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hL 2)
  -- The fixed suffix k and the free code i both survive in the product.
  have hex : ∀ i : Fin N, ∃ x : ℕ, (x * k) % 10 ^ D = k + 10 ^ E * i.val ∧
      0 < x ∧ x ≤ 10 ^ K * N ^ 2 ∧ x % 10 ^ d = 1 ∧ IsPalindrome (x * k) := by
    intro i
    let y := k + 10 ^ E * i.val
    have hy : 0 < y := Nat.add_pos_left hk _
    have hy10 : ¬ 10 ∣ y := by
      have hm : 10 ∣ 10 ^ E * i.val := dvd_mul_of_dvd_left (dvd_pow_self _ hEpos.ne') _
      exact fun h => h10 ((Nat.dvd_add_left hm).mp h)
    have hyD : y < 10 ^ D := by
      calc y < 10 ^ E * (i.val + 1) := by
              rw [mul_add, mul_one]
              dsimp [y]
              omega
        _ ≤ 10 ^ E * 10 ^ (L + 1) := Nat.mul_le_mul_left _ (i.isLt.trans hNpow)
        _ = 10 ^ (E + (L + 1)) := (pow_add _ _ _).symm
        _ ≤ 10 ^ D := Nat.pow_le_pow_right (by decide) hDlo
    obtain ⟨P, Q, hsplit, huP, hpal, hsize⟩ :=
      PalindromePacking.complete hu hcop (by omega) hD hy hy10 hyD
    have hfixed : P = k + 10 ^ E * (i.val + 10 ^ (D - E) * Q) := by
      rw [hsplit, mul_add, ← mul_assoc, ← pow_add, Nat.add_sub_of_le (show E ≤ D by omega)]
      exact Nat.add_assoc _ _ _
    obtain ⟨x, hx, hmod, hxk⟩ := PalindromePacking.extract hd hkeq hcop hE hfixed huP
    refine ⟨x, ?_, hx, ?_, hmod, by rwa [hxk]⟩
    · rw [hxk, hsplit, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hyD]
    · exact (Nat.le_mul_of_pos_right x hk).trans (by rw [hxk]; exact hsize.le.trans hbound)
  choose f hf using hex
  have hinj : Function.Injective f := by
    intro i j hij
    have heq := (hf i).1
    rw [hij, (hf j).1] at heq
    exact Fin.ext (Nat.eq_of_mul_eq_mul_left (show 0 < 10 ^ E by positivity) (Nat.add_left_cancel heq.symm))
  refine ⟨Finset.univ.image f, ?_, ?_⟩
  · simp [Finset.card_image_of_injective _ hinj]
  · intro x hx
    obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
    exact (hf i).2
