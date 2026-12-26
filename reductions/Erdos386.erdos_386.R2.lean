import FormalConjectures.ErdosProblems.«386»

/-
# A periodic residue criterion with a uniform gap for Erdős 386

Fix a column k and a block of primes with product P. For each prime in
the block, look for a borrow in n minus k. It suffices to look up to the
first power exceeding k. Also exclude rows with two initial borrows at
any prime up to k. These tests are periodic in n, with moduli depending
only on k and the block. H2 sums one complete period from each
chosen lower cutoff. The weight of a retained row is the simple
inverse power (k! P / (n-k)^k)^2.

An exact hit scores at least one. Conversely, on rows n ≥ 16 k² the
total score of any finite collection of non-hits is at most 64/75.
The key is to inject them into distinct integer quotients ≥ 2 and
compare with the tail of the reciprocal square series. In particular,
the criterion can be used in either direction, including to disprove
infinitude by upper bounds for the weighted periodic sums.

The first hypothesis concerns only the first two borrows. It is motivated
by the proof of Granville and Ramaré, Explicit bounds on exponential sums
and the scarcity of squarefree binomial coefficients, Theorem 2,
Propositions 3.1 and 3.3 and Section 5b. The second is an extremal
question about the remaining periodic sum. Neither is proved here.
-/

-- Credit: @Ethant35

namespace OMA.R_Erdos386_erdos_386_R2
open Finset Nat Filter

def H1 : Prop := ∃ N : ℕ, ∀ n k : ℕ, N ≤ n → 2 ≤ k → 2 * k ≤ n →
  (∀ p : ℕ, p.Prime → p ≤ k → k % p ≤ n % p ∨ k % (p ^ 2) ≤ n % (p ^ 2)) →
  16 * k ^ 2 ≤ n

def H2 : Prop := ∀ N : ℕ, ∃ k a b : ℕ, 2 ≤ k ∧ a < b ∧
  let P := ∏ j ∈ Ico a b, nth Nat.Prime j
  let u := max N (2 * k)
  let S := (Ico u (u + k.factorial ^ 2 * P)).filter fun n =>
    (∀ p ∈ Icc 2 k, p.Prime → k % p ≤ n % p ∨ k % (p ^ 2) ≤ n % (p ^ 2)) ∧
    (∀ j ∈ Ico a b, let p := nth Nat.Prime j
      ∃ i ∈ Icc 1 (Nat.log p k + 1), n % p ^ i < k % p ^ i)
  (7 : ℝ) / 8 < ∑ n ∈ S, ((k.factorial : ℝ) * P / (↑(n - k) : ℝ) ^ k) ^ 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/reductions/Erdos386.erdos_386.variants.two.R3.lean#L11-L23 (via LTS Wiki)
lemma squarefree_prime_index_prod (s : Finset ℕ) :
    Squarefree (∏ i ∈ s, nth Nat.Prime i) := by
  have hinj : Function.Injective (nth Nat.Prime) :=
    (nth_strictMono infinite_setOfPred_prime).injective
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    refine (Nat.squarefree_mul (Nat.Coprime.prod_right ?_)).2
      ⟨(Nat.prime_iff.mp (Nat.prime_nth_prime a)).squarefree, ih⟩
    intro b hb
    exact (Nat.coprime_primes (Nat.prime_nth_prime a) (Nat.prime_nth_prime b)).2
      (fun h => ha (hinj h ▸ hb))

lemma borrow_iff {n k d : ℕ} (hk : k ≤ n) (hd : 0 < d) :
    n % d < k % d ↔ d ≤ k % d + (n - k) % d := by
  have h : n % d = (k % d + (n - k) % d) % d := by
    rw [← Nat.add_mod, Nat.add_sub_of_le hk]
  have h₁ := Nat.mod_lt k hd
  have h₂ := Nat.mod_lt (n - k) hd
  rw [h]
  by_cases hh : d ≤ k % d + (n - k) % d
  · rw [Nat.mod_eq_sub_mod hh, Nat.mod_eq_of_lt (by omega :
      k % d + (n - k) % d - d < d)]
    omega
  · rw [Nat.mod_eq_of_lt (lt_of_not_ge hh)]
    omega

lemma short_borrow {n k p : ℕ} (hp : p.Prime) (hk : k ≤ n) :
    p ∣ n.choose k ↔ ∃ i ∈ Icc 1 (Nat.log p k + 1), n % p ^ i < k % p ^ i := by
  rw [hp.dvd_iff_one_le_factorization (Nat.choose_pos hk).ne',
    Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n + Nat.log p k + 2 by omega),
    Nat.one_le_iff_ne_zero, ← Nat.pos_iff_ne_zero, Finset.card_pos]
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨hi0, hc⟩ := mem_filter.mp hi
    have hlow := (mem_Ico.mp hi0).1
    have hi' := (borrow_iff hk (pow_pos hp.pos i)).2 hc
    by_cases hb : i ≤ Nat.log p k + 1
    · exact ⟨i, mem_Icc.mpr ⟨hlow, hb⟩, hi'⟩
    · refine ⟨Nat.log p k + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, ?_⟩
      have hlt := Nat.lt_pow_succ_log_self hp.one_lt k
      have hm := Nat.mod_mod_of_dvd n (Nat.pow_dvd_pow p (show Nat.log p k + 1 ≤ i by omega))
      rw [← hm, Nat.mod_eq_of_lt hlt]
      exact lt_of_le_of_lt (Nat.mod_le _ _) (lt_of_lt_of_le hi' (Nat.mod_le _ _))
  · rintro ⟨i, hi, hc⟩
    obtain ⟨h1, h2⟩ := mem_Icc.mp hi
    exact ⟨i, mem_filter.mpr ⟨mem_Ico.mpr ⟨h1, by omega⟩,
      (borrow_iff hk (pow_pos hp.pos i)).1 hc⟩⟩

lemma no_double_borrow {n k : ℕ} (hk : k ≤ n) (hs : Squarefree (n.choose k))
    (p : ℕ) (hp : p.Prime) :
    k % p ≤ n % p ∨ k % (p ^ 2) ≤ n % (p ^ 2) := by
  by_contra! h
  have hfac := (Nat.squarefree_iff_factorization_le_one (Nat.choose_pos hk).ne').mp hs p
  rw [Nat.factorization_choose hp hk (show Nat.log p n < Nat.log p n + 3 by omega)] at hfac
  apply (not_lt_of_ge hfac)
  apply Finset.one_lt_card.mpr
  refine ⟨1, mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl, by omega⟩, ?_⟩,
    2, mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega, by omega⟩, ?_⟩, by omega⟩
  · simpa only [pow_one] using (borrow_iff hk hp.pos).1 h.1
  · exact (borrow_iff hk (pow_pos hp.pos 2)).1 h.2

lemma block_dvd {n k a b : ℕ} (hk : k ≤ n)
    (h : ∀ j ∈ Ico a b, let p := nth Nat.Prime j
      ∃ i ∈ Icc 1 (Nat.log p k + 1), n % p ^ i < k % p ^ i) :
    (∏ j ∈ Ico a b, nth Nat.Prime j) ∣ n.choose k := by
  have hinj := (nth_strictMono infinite_setOfPred_prime).injective
  rw [← prod_image (f := fun p : ℕ => p) (s := Ico a b) hinj.injOn]
  apply Finset.prod_primes_dvd
  · intro p hp
    obtain ⟨i, _, rfl⟩ := mem_image.mp hp
    exact Nat.prime_iff.mp (prime_nth_prime i)
  · intro p hp
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hp
    exact (short_borrow (prime_nth_prime i) hk).mpr (h i hi)

lemma choose_strict_row {k a b : ℕ} (hk : 2 ≤ k) (ha : k ≤ a) (hab : a < b) :
    a.choose k < b.choose k := by
  obtain _ | k := k
  · omega
  have h := Nat.choose_pos (show k ≤ a by omega)
  refine lt_of_lt_of_le ?_ (Nat.choose_le_choose (k + 1) (show a + 1 ≤ b by omega))
  rw [Nat.choose_succ_succ']
  omega

lemma power_comparison {k n : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (h : 16 * k ^ 2 ≤ n) :
    (n : ℝ) ^ k ≤ (16 / 15 : ℝ) * (↑(n - k) : ℝ) ^ k := by
  have hn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have h' : 16 * (k : ℝ) ^ 2 ≤ (n : ℝ) := by exact_mod_cast h
  have hkn' : 2 * (k : ℝ) ≤ n := by exact_mod_cast hkn
  have hx : (-2 : ℝ) ≤ -((k : ℝ) / n) := by
    rw [le_neg, div_le_iff₀ hn]
    linarith
  have hy : (15 / 16 : ℝ) ≤ 1 + (k : ℝ) * -((k : ℝ) / n) := by
    field_simp
    nlinarith
  have hz := hy.trans (one_add_mul_le_pow hx k)
  have he : 1 + -((k : ℝ) / n) = (↑(n - k) : ℝ) / n := by
    rw [Nat.cast_sub (show k ≤ n by omega)]
    field_simp
    ring
  rw [he, div_pow, le_div_iff₀ (pow_pos hn k)] at hz
  linarith

lemma bound_weight {k n P r : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n)
    (h : 16 * k ^ 2 ≤ n) (hr : 2 ≤ r) (he : P * r = n.choose k) :
    ((k.factorial : ℝ) * P / (↑(n - k) : ℝ) ^ k) ^ 2 ≤
      (16 / 15 : ℝ) ^ 2 * (1 / (r : ℝ) ^ 2) := by
  have hpow := Nat.descFactorial_le_pow n k
  rw [Nat.descFactorial_eq_factorial_mul_choose, ← he] at hpow
  have hc : (k.factorial : ℝ) * (P * (r : ℝ)) ≤ (n : ℝ) ^ k := by exact_mod_cast hpow
  have hd : 0 < (↑(n - k) : ℝ) ^ k := by
    have hn : 0 < n - k := by omega
    positivity
  have hr' : (0 : ℝ) < r := by exact_mod_cast (show 0 < r by omega)
  have hb : (k.factorial : ℝ) * P / (↑(n - k) : ℝ) ^ k ≤ (16 / 15 : ℝ) / r := by
    rw [div_le_div_iff₀ hd hr', mul_assoc]
    exact hc.trans (power_comparison hk hkn h)
  rw [← div_eq_mul_one_div, ← div_pow]
  exact pow_le_pow_left₀ (by positivity) hb 2

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/5671e9dd58a96a1b40500b760f969281298e08c2/proofs/arxiv-2605.04792.R1.H1.lean#L1845-L1878 (via LTS Wiki)
lemma sum_inv_sq_le_three_quarters (Y : ℕ) :
    ∑ k ∈ Finset.Icc 2 Y, (1 / ((k : ℝ) ^ 2)) ≤ 3 / 4 := by
  by_cases hY2 : Y < 2
  · have : Finset.Icc 2 Y = ∅ := Finset.Icc_eq_empty (by omega)
    rw [this, Finset.sum_empty]; norm_num
  · by_cases hY3 : Y = 2
    · rw [hY3]; norm_num
    · have h3le : 3 ≤ Y := by omega
      have hsplit : Finset.Icc 2 Y = insert 2 (Finset.Icc 3 Y) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_insert (by simp)]
      have htele : ∑ k ∈ Finset.Icc 3 Y, (1 / ((k : ℝ) ^ 2)) ≤
          ∑ k ∈ Finset.Icc 3 Y, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk3 : (3 : ℝ) ≤ k := by exact_mod_cast (Finset.mem_Icc.mp hk).1
        have hk0 : (0 : ℝ) < k := by linarith
        have hk1 : (0 : ℝ) < (k : ℝ) - 1 := by linarith
        rw [div_sub_div _ _ hk1.ne' hk0.ne']
        have : (1 : ℝ) * k - (k - 1) * 1 = 1 := by ring
        rw [this]
        exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
      have hsum_tele : ∑ k ∈ Finset.Icc 3 Y, ((1 : ℝ) / ((k : ℝ) - 1) - 1 / (k : ℝ)) =
          1 / 2 - 1 / (Y : ℝ) := by
        clear htele hsplit hY2 hY3
        induction Y, h3le using Nat.le_induction with
        | base => norm_num
        | succ m hm ih =>
          have hsub : Finset.Icc 3 (m + 1) = insert (m + 1) (Finset.Icc 3 m) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hsub, Finset.sum_insert (by simp), ih]
          push_cast
          ring
      have hYpos : (0 : ℝ) ≤ 1 / (Y : ℝ) := by positivity
      linarith

/-- An arbitrary finite sample of rows. No bound on the number of rows
or on the number of prime factors is needed. -/
lemma nonhit_score {k P : ℕ} (hk : 2 ≤ k) (S : Finset ℕ)
    (hS : ∀ n ∈ S, 2 * k ≤ n ∧ 16 * k ^ 2 ≤ n ∧ P ∣ n.choose k ∧ n.choose k ≠ P) :
    (∑ n ∈ S, ((k.factorial : ℝ) * P / (↑(n - k) : ℝ) ^ k) ^ 2) ≤
      (64 : ℝ) / 75 := by
  let q := fun n : ℕ => n.choose k / P
  have he : ∀ n ∈ S, P * q n = n.choose k := fun n hn => Nat.mul_div_cancel' (hS n hn).2.2.1
  have hq : ∀ n ∈ S, 2 ≤ q n := by
    intro n hn
    obtain ⟨hkn, _, _, hne⟩ := hS n hn
    have ht := he n hn
    have hpos := Nat.choose_pos (show k ≤ n by omega)
    by_contra! h
    rcases (show q n = 0 ∨ q n = 1 by omega) with hz | hz <;> simp [hz] at ht <;> omega
  have hi : Set.InjOn q S := by
    intro a ha b hb hab
    have hka : k ≤ a := by have := (hS a ha).1; omega
    have hkb : k ≤ b := by have := (hS b hb).1; omega
    have hsame : a.choose k = b.choose k := by rw [← he a ha, ← he b hb, hab]
    rcases lt_trichotomy a b with h | h | h
    · exact False.elim ((choose_strict_row hk hka h).ne hsame)
    · exact h
    · exact False.elim ((choose_strict_row hk hkb h).ne hsame.symm)
  have hsub : S.image q ⊆ Icc 2 (S.sup q) := by
    intro i hi'
    obtain ⟨n, hn, rfl⟩ := mem_image.mp hi'
    exact mem_Icc.mpr ⟨hq n hn, Finset.le_sup hn⟩
  have ht : (∑ n ∈ S, 1 / (q n : ℝ) ^ 2) ≤ 3 / 4 := by
    rw [← Finset.sum_image (f := fun i : ℕ => 1 / (i : ℝ) ^ 2) hi]
    exact le_trans (sum_le_sum_of_subset_of_nonneg hsub (by intros; positivity))
      (sum_inv_sq_le_three_quarters _)
  calc
    _ ≤ ∑ n ∈ S, (16 / 15 : ℝ) ^ 2 * (1 / (q n : ℝ) ^ 2) := by
      refine sum_le_sum fun n hn => ?_
      exact bound_weight hk (hS n hn).1 (hS n hn).2.1 (hq n hn) (he n hn)
    _ ≤ (64 : ℝ) / 75 := by rw [← mul_sum]; linarith

/-- Every genuine hit contributes at least one, unconditionally. -/
lemma hit_score {n k P : ℕ} (hk : 2 ≤ k) (hkn : 2 * k ≤ n) (he : n.choose k = P) :
    (1 : ℝ) ≤ ((k.factorial : ℝ) * P / (↑(n - k) : ℝ) ^ k) ^ 2 := by
  have hh := Nat.pow_sub_le_descFactorial n k
  rw [Nat.descFactorial_eq_factorial_mul_choose, he] at hh
  have hl := (Nat.pow_le_pow_left (show n - k ≤ n + 1 - k by omega) k).trans hh
  have hn : 0 < n - k := by omega
  apply one_le_pow₀
  rw [one_le_div (by positivity : (0 : ℝ) < (↑(n-k) : ℝ) ^ k)]
  exact_mod_cast hl

/-- The residue criterion is necessary as well as sufficient under H1.
This direction needs no analytic input. -/
lemma necessity (h : ∃ᶠ n : ℕ in atTop, ∃ k ≥ 2, k ≤ n - 2 ∧
    ∃ a b : ℕ, n.choose k = ∏ j ∈ Ico a b, nth Nat.Prime j) : H2 := by
  intro N
  obtain ⟨n, hn, u, hu, hun, a, b, he⟩ := frequently_atTop.mp h N
  let k := min u (n-u)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hkn : 2 * k ≤ n := by dsimp [k]; omega
  have he' : n.choose k = ∏ j ∈ Ico a b, nth Nat.Prime j := by
    rcases le_total u (n-u) with hle | hle
    · simpa only [k, min_eq_left hle] using he
    · rw [show k = n-u from min_eq_right hle, Nat.choose_symm (by omega), he]
  have hab : a < b := by
    by_contra! hba
    rw [Ico_eq_empty_of_le hba, prod_empty, Nat.choose_eq_one_iff] at he'
    omega
  refine ⟨k, a, b, hk, hab, ?_⟩
  intro P u S
  let D := k.factorial ^ 2 * P
  have hP : 0 < P := prod_pos fun j _ => (prime_nth_prime j).pos
  have hD : 0 < D := mul_pos (pow_pos (Nat.factorial_pos _) _) hP
  have hu' : u ≤ n := max_le hn hkn
  let m := u + (n-u) % D
  have hm : u ≤ m := Nat.le_add_right _ _
  have hmk : 2 * k ≤ m := (le_max_right _ _).trans hm
  have hmn : m ≤ n := by
    dsimp [m]
    have := Nat.mod_le (n-u) D
    omega
  have hmres : ∀ d : ℕ, d ∣ D → m % d = n % d := by
    intro d hd
    unfold m
    rw [← Nat.mod_mod_of_dvd _ hd, Nat.add_mod_mod, Nat.add_sub_of_le hu',
      Nat.mod_mod_of_dvd _ hd]
  have hSm : m ∈ S := by
    refine mem_filter.mpr ⟨mem_Ico.mpr ⟨hm, Nat.add_lt_add_left (Nat.mod_lt _ hD) _⟩, ?_, ?_⟩
    · intro p hp hp'
      have hfac := Nat.dvd_factorial hp'.pos (mem_Icc.mp hp).2
      have h2 : p ^ 2 ∣ D := dvd_mul_of_dvd_left (pow_dvd_pow_of_dvd hfac 2) _
      have h1 : p ∣ D := dvd_trans (dvd_pow_self _ (by decide : 2 ≠ (0 : ℕ))) h2
      rw [hmres p h1, hmres (p ^ 2) h2]
      have hs : Squarefree (n.choose k) := he'.symm ▸ squarefree_prime_index_prod (Ico a b)
      exact no_double_borrow (by omega) hs p hp'
    · intro j hj
      let p := nth Nat.Prime j
      have hpp : p.Prime := prime_nth_prime j
      have hd : p ∣ P := dvd_prod_of_mem _ hj
      have hd' : p ∣ n.choose k := by rw [he']; exact hd
      obtain ⟨i, hi, hbor⟩ := (short_borrow hpp (show k ≤ n by omega)).mp hd'
      refine ⟨i, hi, ?_⟩
      have hpow : p ^ Nat.log p k ∣ k.factorial :=
        Nat.dvd_factorial (pow_pos hpp.pos _) (Nat.pow_log_le_self p (by omega))
      have hdiv : p ^ i ∣ D := by
        refine dvd_trans (Nat.pow_dvd_pow p (mem_Icc.mp hi).2) ?_
        rw [pow_succ]
        exact Nat.mul_dvd_mul (dvd_trans hpow (dvd_pow_self _ (by decide : 2 ≠ (0 : ℕ)))) hd
      change m % p ^ i < k % p ^ i
      rw [hmres _ hdiv]
      exact hbor
  have hpos : 0 < m - k := by omega
  have hpowle : (↑(m - k) : ℝ) ^ k ≤ (↑(n - k) : ℝ) ^ k := by
    exact_mod_cast Nat.pow_le_pow_left (Nat.sub_le_sub_right hmn k) k
  calc
    (7 : ℝ) / 8 < 1 := by norm_num
    _ ≤ ((k.factorial : ℝ) * P / (↑(n - k) : ℝ) ^ k) ^ 2 := hit_score hk hkn he'
    _ ≤ ((k.factorial : ℝ) * P / (↑(m - k) : ℝ) ^ k) ^ 2 := by
      exact pow_le_pow_left₀ (by positivity)
        (div_le_div_of_nonneg_left (by positivity) (by positivity) hpowle) _
    _ ≤ _ := single_le_sum (f := fun r : ℕ =>
      ((k.factorial : ℝ) * P / (↑(r - k) : ℝ) ^ k) ^ 2) (fun _ _ => sq_nonneg _) hSm

theorem main : H1 → H2 → type_of% @Erdos386.erdos_386 := by
  rintro ⟨N₀, h₀⟩ h
  apply frequently_atTop.mpr
  intro M
  obtain ⟨k, a, b, hk, _, hmass⟩ := h (max M N₀)
  let P := ∏ j ∈ Ico a b, nth Nat.Prime j
  let u := max (max M N₀) (2 * k)
  let S := (Ico u (u + k.factorial ^ 2 * P)).filter fun n =>
    (∀ p ∈ Icc 2 k, p.Prime → k % p ≤ n % p ∨ k % (p ^ 2) ≤ n % (p ^ 2)) ∧
    (∀ j ∈ Ico a b, let p := nth Nat.Prime j
      ∃ i ∈ Icc 1 (Nat.log p k + 1), n % p ^ i < k % p ^ i)
  by_contra hno
  have HB : ∀ n ∈ S, 2 * k ≤ n ∧ 16 * k ^ 2 ≤ n ∧ P ∣ n.choose k ∧ n.choose k ≠ P := by
    intro n hn
    obtain ⟨hr, hfree, hborrow⟩ := mem_filter.mp hn
    have hlow := (mem_Ico.mp hr).1
    have hkn : 2 * k ≤ n := (le_max_right _ _).trans hlow
    have hn' : max M N₀ ≤ n := (le_max_left _ _).trans hlow
    refine ⟨hkn, h₀ n k ((le_max_right _ _).trans hn') hk hkn ?_,
      block_dvd (by omega) hborrow, fun he => ?_⟩
    · exact fun p hp hpk => hfree p (mem_Icc.mpr ⟨hp.two_le, hpk⟩) hp
    · exact hno ⟨n, (le_max_left _ _).trans hn', k, hk, by omega, a, b, he⟩
  have hh := nonhit_score (P := P) hk S HB
  exact (not_lt_of_ge (hh.trans (by norm_num : (64 : ℝ) / 75 ≤ 7 / 8))) hmass

end OMA.R_Erdos386_erdos_386_R2
