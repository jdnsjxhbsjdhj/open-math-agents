import OMAReductions.R_oeis_a281370_R1

-- Reduction oeis-a281370.R1.H1.R1 of step oeis-a281370.R1.H1
-- Credit: @justinehler

/-!
# Reduction of A280864 Surjectivity to Primes and Odd Squares (Sloane Theorems 3.1 and 3.4)

We reduce the surjectivity conjecture for Remy Sigrist's sequence A280864 (`oeis-a281370.R1.H1`:
every positive integer appears in `t`) to two density-zero target families from N. J. A. Sloane's
analysis (Properties of A280864, 2017):

- `H1`: Every prime appears in A280864 (Sloane, Theorem 3.1, first part).
- `H2`: Every odd square appears in A280864 (Sloane, Abstract and Theorem 3.4).

Inside `main` we formalize the full structural foundation of the greedy construction `next`/`terms`/`t`
and prove both halves of the reduction:

1. **Radical and squarefree arithmetic**: `rad n` is always positive and squarefree; for `d ≠ 0`,
   `Squarefree d` implies `rad d = d` and any prime-factor divisibility transfers to `d ∣ n`;
   `Nat.Coprime w (rad a / w)` whenever `w ∣ rad a`.
2. **Greedy construction API**: the candidate set in `next l` is always nonempty (witnessed by
   `m * p` for a fresh large prime `p`), giving positivity, divisibility, freshness, coprimality,
   and `sInf`-minimality of `next l`; `terms k` has length `k + 2`, is `Nodup`, has all positive
   entries, and aligns exactly with `t 1, ..., t (k + 2)`; `t` is injective on positive integers
   and eventually exceeds every bound `B`.
3. **Sloane Theorem 3.1 (primes imply all even integers)**: assuming `H1`, for any putative missing
   even integer `e ≥ 2` we pick a prime `p > e` whose first multiple `t n` occurs past the threshold
   where all terms exceed `e`. Minimality forces `t n = m * p`, splitting into Type I (`m = 1`,
   forcing `t (n + 1) = 2 * p`, then `w'' = p` and `m'' = 2`) and Type II (`m ≥ 2`, forcing
   `t (n + 1) = p`, then `w'' = p` and `m'' = 1`). In both cases `e` is a valid candidate for
   `t (n + 2)` strictly smaller than `t (n + 2)`, a contradiction.
4. **Sloane Radical Monotonicity (1.8) and Theorem 3.4 (odd squares imply all odd integers)**:
   whenever `1 ≤ a < b` share the same prime factors and `b` appears in `t`, minimality of `next`
   forces `a` to appear earlier. Applying this to `a = n` and `b = n * n` upgrades `H2` to every
   odd positive integer.
-/

namespace OMA.R_oeis_a281370_R1_H1_R1

open OMA.S_oeis_a281370

/-! ### Section 1: Radical and squarefree arithmetic -/

private lemma rad_pos (n : ℕ) : 0 < rad n := by
  unfold rad
  exact Finset.prod_pos fun p hp => (Nat.prime_of_mem_primeFactors hp).pos

private lemma rad_ne_zero (n : ℕ) : rad n ≠ 0 := (rad_pos n).ne'

private lemma prime_dvd_rad_iff_mem {p n : ℕ} (hp : p.Prime) :
    p ∣ rad n ↔ p ∈ n.primeFactors := by
  unfold rad
  constructor
  · intro h
    obtain ⟨q, hq, hpq⟩ := (hp.prime.dvd_finsetProd_iff id).mp h
    have hqp : q.Prime := Nat.prime_of_mem_primeFactors hq
    have heq : p = q := (Nat.prime_dvd_prime_iff_eq hp hqp).mp hpq
    simpa [heq] using hq
  · intro h
    exact Finset.dvd_prod_of_mem _ h

private lemma prime_dvd_rad_iff {p n : ℕ} (hp : p.Prime) (hn : n ≠ 0) :
    p ∣ rad n ↔ p ∣ n := by
  rw [prime_dvd_rad_iff_mem hp, Nat.mem_primeFactors]
  exact ⟨fun h => h.2.1, fun h => ⟨hp, h, hn⟩⟩

private lemma squarefree_mul_of_coprime {a b : ℕ} (ha : Squarefree a) (hb : Squarefree b)
    (hcop : Nat.Coprime a b) : Squarefree (a * b) := by
  intro x hx
  by_contra hxu
  have hx1 : x ≠ 1 := fun h => hxu (by simp [h])
  obtain ⟨p, hp, hpx⟩ := Nat.exists_prime_and_dvd hx1
  have hp2 : p * p ∣ a * b := (mul_dvd_mul hpx hpx).trans hx
  have hpab : p ∣ a * b := dvd_of_mul_left_dvd hp2
  rcases hp.dvd_mul.mp hpab with hpa | hpb
  · have hpb : ¬ p ∣ b := fun hpb => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hcop_pb : Nat.Coprime (p * p) b :=
      (hp.coprime_iff_not_dvd.mpr hpb).mul_left (hp.coprime_iff_not_dvd.mpr hpb)
    have hp2a : p * p ∣ a := hcop_pb.dvd_of_dvd_mul_right hp2
    exact hp.prime.not_isUnit (ha p hp2a)
  · have hpa : ¬ p ∣ a := fun hpa => hp.not_dvd_one (hcop.gcd_eq_one ▸ Nat.dvd_gcd hpa hpb)
    have hcop_pa : Nat.Coprime (p * p) a :=
      (hp.coprime_iff_not_dvd.mpr hpa).mul_left (hp.coprime_iff_not_dvd.mpr hpa)
    have hp2b : p * p ∣ b := hcop_pa.dvd_of_dvd_mul_left hp2
    exact hp.prime.not_isUnit (hb p hp2b)

private lemma squarefree_prod_primes (s : Finset ℕ) (hs : ∀ p ∈ s, p.Prime) :
    Squarefree (∏ p ∈ s, p) := by
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have hap : a.Prime := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Prime := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hndvd : ¬ a ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, haq⟩ := (hap.prime.dvd_finsetProd_iff id).mp hdvd
        have heq : a = q := (Nat.prime_dvd_prime_iff_eq hap (hs' q hqs)).mp haq
        exact ha (heq ▸ hqs)
      exact squarefree_mul_of_coprime hap.prime.squarefree (ih hs') (hap.coprime_iff_not_dvd.mpr hndvd)

private lemma rad_squarefree (n : ℕ) : Squarefree (rad n) := by
  unfold rad
  exact squarefree_prod_primes n.primeFactors fun p hp => Nat.prime_of_mem_primeFactors hp

private lemma prod_primes_dvd (s : Finset ℕ) {n : ℕ} (hs : ∀ p ∈ s, p.Prime ∧ p ∣ n) :
    (∏ p ∈ s, p) ∣ n := by
  induction s using Finset.induction with
  | empty =>
      simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      have ha' := hs a (Finset.mem_insert_self a s)
      have hs' : ∀ p ∈ s, p.Prime ∧ p ∣ n := fun p hp => hs p (Finset.mem_insert_of_mem hp)
      have hndvd : ¬ a ∣ ∏ p ∈ s, p := by
        intro hdvd
        obtain ⟨q, hqs, haq⟩ := (ha'.1.prime.dvd_finsetProd_iff id).mp hdvd
        have heq : a = q := (Nat.prime_dvd_prime_iff_eq ha'.1 (hs' q hqs).1).mp haq
        exact ha (heq ▸ hqs)
      exact (ha'.1.coprime_iff_not_dvd.mpr hndvd).mul_dvd_of_dvd_of_dvd ha'.2 (ih hs')

private lemma rad_dvd_self (n : ℕ) : rad n ∣ n := by
  unfold rad
  exact prod_primes_dvd n.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp, Nat.dvd_of_mem_primeFactors hp⟩

private lemma rad_eq_self_of_squarefree {d : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0) :
    rad d = d := by
  obtain ⟨q, hq⟩ := rad_dvd_self d
  by_cases hq1 : q = 1
  · simpa [hq1] using hq.symm
  · obtain ⟨p, hp, hpq⟩ := Nat.exists_prime_and_dvd hq1
    have hpd : p ∣ d := hq ▸ dvd_mul_of_dvd_right hpq (rad d)
    have hpr : p ∣ rad d := (prime_dvd_rad_iff hp hd0).mpr hpd
    have hp2 : p * p ∣ d := hq ▸ mul_dvd_mul hpr hpq
    exact False.elim (hp.prime.not_isUnit (hd p hp2))

private lemma squarefree_dvd_of_prime_dvd {d n : ℕ} (hd : Squarefree d) (hd0 : d ≠ 0)
    (h : ∀ p, p.Prime → p ∣ d → p ∣ n) : d ∣ n := by
  rw [← rad_eq_self_of_squarefree hd hd0]
  unfold rad
  exact prod_primes_dvd d.primeFactors fun p hp =>
    ⟨Nat.prime_of_mem_primeFactors hp,
      h p (Nat.prime_of_mem_primeFactors hp) (Nat.dvd_of_mem_primeFactors hp)⟩

private lemma coprime_div_of_squarefree {a w : ℕ} (ha : Squarefree a) (hw : w ∣ a) :
    Nat.Coprime w (a / w) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  have hpw : p ∣ w := hpg.trans (Nat.gcd_dvd_left w (a / w))
  have hpd : p ∣ a / w := hpg.trans (Nat.gcd_dvd_right w (a / w))
  have hp2 : p * p ∣ a := by
    calc
      p * p ∣ w * (a / w) := mul_dvd_mul hpw hpd
      _ = a := Nat.mul_div_cancel' hw
  exact hp.prime.not_isUnit (ha p hp2)

private lemma rad_prime {p : ℕ} (hp : p.Prime) : rad p = p :=
  rad_eq_self_of_squarefree hp.prime.squarefree hp.ne_zero

private lemma rad_mul_prime {m p : ℕ} (hm : Squarefree m) (hm0 : m ≠ 0) (hp : p.Prime)
    (hpm : ¬ p ∣ m) : rad (m * p) = m * p := by
  have hcop : Nat.Coprime m p := (hp.coprime_iff_not_dvd.mpr hpm).symm
  exact rad_eq_self_of_squarefree (squarefree_mul_of_coprime hm hp.prime.squarefree hcop)
    (mul_ne_zero hm0 hp.ne_zero)

private lemma rad_two_mul_prime {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) : rad (2 * p) = 2 * p := by
  have h2p : ¬ p ∣ 2 := fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
  exact rad_mul_prime Nat.prime_two.prime.squarefree (by decide) hp h2p

private lemma coprime_of_no_common_prime {a b : ℕ} (h : ∀ p, p.Prime → p ∣ a → ¬ p ∣ b) :
    Nat.Coprime a b := by
  rw [Nat.coprime_iff_gcd_eq_one]
  by_contra hg
  obtain ⟨p, hp, hpg⟩ := Nat.exists_prime_and_dvd hg
  exact h p hp (hpg.trans (Nat.gcd_dvd_left a b)) (hpg.trans (Nat.gcd_dvd_right a b))

private lemma gcd_mul_prime_of_dvd_of_not_dvd {m p a : ℕ} (hma : m ∣ a) (hp : p.Prime)
    (hpa : ¬ p ∣ a) : Nat.gcd (m * p) a = m := by
  apply Nat.dvd_antisymm
  · have hda : Nat.gcd (m * p) a ∣ a := Nat.gcd_dvd_right (m * p) a
    have hdmp : Nat.gcd (m * p) a ∣ m * p := Nat.gcd_dvd_left (m * p) a
    have hnd : ¬ p ∣ Nat.gcd (m * p) a := fun h => hpa (h.trans hda)
    have hcop : Nat.Coprime (Nat.gcd (m * p) a) p := (hp.coprime_iff_not_dvd.mpr hnd).symm
    exact hcop.dvd_of_dvd_mul_right hdmp
  · exact Nat.dvd_gcd (dvd_mul_right m p) hma

/-! ### Section 2: Greedy construction API for `next`, `terms`, and `t` -/

private lemma exists_list_upper_bound (l : List ℕ) : ∃ B : ℕ, ∀ x ∈ l, x ≤ B := by
  induction l with
  | nil =>
      exact ⟨0, by simp⟩
  | cons a tl ih =>
      obtain ⟨B, hB⟩ := ih
      refine ⟨max a B, ?_⟩
      intro x hx
      simp only [List.mem_cons] at hx
      rcases hx with rfl | hxtl
      · exact le_max_left _ _
      · exact (hB x hxtl).trans (le_max_right _ _)

private lemma next_set_nonempty (l : List ℕ) :
    {k : ℕ | 0 < k ∧
      (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ k ∧
      k ∉ l ∧
      Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) k}.Nonempty := by
  set r0 := rad (l.getD 0 1)
  set r1 := rad (l.getD 1 1)
  set w := Nat.gcd r0 r1
  set m := r0 / w
  have hr0 : 0 < r0 := rad_pos _
  have hw_dvd : w ∣ r0 := Nat.gcd_dvd_left r0 r1
  have hw_pos : 0 < w := Nat.gcd_pos_of_pos_left r1 hr0
  have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hr0 hw_dvd) hw_pos
  have hcop_wm : Nat.Coprime w m := coprime_div_of_squarefree (rad_squarefree _) hw_dvd
  obtain ⟨B, hB⟩ := exists_list_upper_bound l
  obtain ⟨p, hp_ge, hp_prime⟩ := Nat.exists_infinite_primes (max w B + 1)
  have hwp : w < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left w B)) hp_ge
  have hBp : B < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right w B)) hp_ge
  refine ⟨m * p, Nat.mul_pos hm_pos hp_prime.pos, dvd_mul_right m p, ?_, ?_⟩
  · intro hmem
    have hle : m * p ≤ B := hB (m * p) hmem
    have hple : p ≤ m * p := Nat.le_mul_of_pos_left p hm_pos
    omega
  · have hndvd : ¬ p ∣ w := fun h => by
      have := Nat.le_of_dvd hw_pos h
      omega
    exact hcop_wm.mul_right (hp_prime.coprime_iff_not_dvd.mpr hndvd).symm

private lemma next_spec (l : List ℕ) :
    0 < next l ∧
      (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ next l ∧
      next l ∉ l ∧
      Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) (next l) := by
  exact Nat.sInf_mem (next_set_nonempty l)

private lemma next_le (l : List ℕ) {k : ℕ}
    (hk0 : 0 < k)
    (hkm : (rad (l.getD 0 1) / Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) ∣ k)
    (hkl : k ∉ l)
    (hkw : Nat.Coprime (Nat.gcd (rad (l.getD 0 1)) (rad (l.getD 1 1))) k) :
    next l ≤ k := by
  exact Nat.sInf_le ⟨hk0, hkm, hkl, hkw⟩

private lemma terms_length (k : ℕ) : (terms k).length = k + 2 := by
  induction k with
  | zero =>
      simp [terms]
  | succ k ih =>
      simp [terms, ih]

private lemma terms_nodup (k : ℕ) : (terms k).Nodup := by
  induction k with
  | zero =>
      simp [terms]
  | succ k ih =>
      exact List.nodup_cons.mpr ⟨(next_spec (terms k)).2.2.1, ih⟩

private lemma terms_pos (k : ℕ) : ∀ x ∈ terms k, 0 < x := by
  induction k with
  | zero =>
      intro x hx
      simp [terms] at hx
      omega
  | succ k ih =>
      intro x hx
      simp only [terms, List.mem_cons] at hx
      rcases hx with rfl | hx'
      · exact (next_spec (terms k)).1
      · exact ih x hx'

private lemma terms_reverse_getD_le {k k' i : ℕ} (hk : k ≤ k') (hi : i < k + 2) :
    (terms k').reverse.getD i 0 = (terms k).reverse.getD i 0 := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hk
  clear hk
  induction d with
  | zero =>
      simp
  | succ d ih =>
      have hlen : (terms (k + d)).reverse.length = k + d + 2 := by
        rw [List.length_reverse, terms_length]
      have hrev : (terms (k + d + 1)).reverse =
          (terms (k + d)).reverse ++ [next (terms (k + d))] := by
        simp [terms]
      have hadd : k + (d + 1) = k + d + 1 := by omega
      rw [hadd, hrev, List.getD_append _ _ _ _ (by omega), ih]

private lemma t_eq_terms_reverse_getD {n k : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k + 2) :
    t n = (terms k).reverse.getD (n - 1) 0 := by
  unfold t
  rcases le_total n k with hle | hle
  · exact (terms_reverse_getD_le hle (by omega)).symm
  · exact terms_reverse_getD_le hle (by omega)

private lemma t_one : t 1 = 1 := by
  rw [t_eq_terms_reverse_getD (k := 0) (by omega) (by omega)]
  simp [terms]

private lemma t_two : t 2 = 2 := by
  rw [t_eq_terms_reverse_getD (k := 0) (by omega) (by omega)]
  simp [terms]

private lemma t_add_three (k : ℕ) : t (k + 3) = next (terms k) := by
  rw [t_eq_terms_reverse_getD (k := k + 1) (by omega) (by omega)]
  have hlen : (terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  have hrev : (terms (k + 1)).reverse = (terms k).reverse ++ [next (terms k)] := by
    simp [terms]
  rw [hrev, List.getD_append_right _ _ _ _ (by omega)]
  have hsub : k + 3 - 1 - (terms k).reverse.length = 0 := by omega
  rw [hsub]
  rfl

private lemma terms_getD_zero (k : ℕ) : (terms k).getD 0 1 = t (k + 2) := by
  cases k with
  | zero =>
      simpa [terms] using t_two.symm
  | succ k =>
      simpa [terms] using (t_add_three k).symm

private lemma terms_getD_one (k : ℕ) : (terms k).getD 1 1 = t (k + 1) := by
  cases k with
  | zero =>
      simpa [terms] using t_one.symm
  | succ k =>
      simpa [terms] using terms_getD_zero k

private lemma mem_terms_iff {k x : ℕ} :
    x ∈ terms k ↔ ∃ i : ℕ, 1 ≤ i ∧ i ≤ k + 2 ∧ t i = x := by
  rw [← List.mem_reverse, List.mem_iff_getElem]
  have hlen : (terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  constructor
  · rintro ⟨j, hj, rfl⟩
    refine ⟨j + 1, by omega, by omega, ?_⟩
    rw [t_eq_terms_reverse_getD (k := k) (by omega) (by omega)]
    simpa [Nat.add_sub_cancel] using (List.getD_eq_getElem (terms k).reverse 0 hj)
  · rintro ⟨i, hi1, hi2, rfl⟩
    refine ⟨i - 1, by omega, ?_⟩
    rw [t_eq_terms_reverse_getD (k := k) hi1 hi2]
    exact (List.getD_eq_getElem (terms k).reverse 0 (by omega)).symm

private lemma t_pos {n : ℕ} (hn : 1 ≤ n) : 0 < t n := by
  exact terms_pos n (t n) (mem_terms_iff.mpr ⟨n, hn, by omega, rfl⟩)

private lemma t_ne_zero {n : ℕ} (hn : 1 ≤ n) : t n ≠ 0 := (t_pos hn).ne'

private lemma t_inj {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (heq : t i = t j) : i = j := by
  set k := max i j
  have hlen : (terms k).reverse.length = k + 2 := by
    rw [List.length_reverse, terms_length]
  have hi_lt : i - 1 < (terms k).reverse.length := by omega
  have hj_lt : j - 1 < (terms k).reverse.length := by omega
  have hget : (terms k).reverse[i - 1]'hi_lt = (terms k).reverse[j - 1]'hj_lt := by
    rw [← List.getD_eq_getElem _ 0 hi_lt, ← List.getD_eq_getElem _ 0 hj_lt,
      ← t_eq_terms_reverse_getD hi (by omega), ← t_eq_terms_reverse_getD hj (by omega)]
    exact heq
  have hnodup : (terms k).reverse.Nodup := List.nodup_reverse.mpr (terms_nodup k)
  have hsub : i - 1 = j - 1 := hnodup.getElem_inj_iff.mp hget
  omega

private lemma t_eventually_gt (B : ℕ) : ∃ N : ℕ, 3 ≤ N ∧ ∀ m : ℕ, N ≤ m → B < t m := by
  induction B with
  | zero =>
      exact ⟨3, le_rfl, fun m hm => t_pos (by omega)⟩
  | succ B ih =>
      obtain ⟨N, hN3, hNgt⟩ := ih
      by_cases hex : ∃ m0 : ℕ, 1 ≤ m0 ∧ t m0 = B + 1
      · obtain ⟨m0, hm0, htm0⟩ := hex
        refine ⟨max N (m0 + 1), le_trans hN3 (le_max_left _ _), ?_⟩
        intro m hm
        have hBm : B < t m := hNgt m (le_trans (le_max_left _ _) hm)
        have hne : t m ≠ B + 1 := by
          intro hEq
          have := t_inj (by omega) hm0 (hEq.trans htm0.symm)
          have : m0 + 1 ≤ m := le_trans (le_max_right _ _) hm
          omega
        omega
      · refine ⟨N, hN3, ?_⟩
        intro m hm
        have hBm : B < t m := hNgt m hm
        have hne : t m ≠ B + 1 := fun hEq => hex ⟨m, by omega, hEq⟩
        omega

/-! ### Section 3: Sloane Theorem 3.1 (every prime appears implies every even integer appears) -/

private lemma even_appears_of_primes
    (h1 : ∀ p : ℕ, Nat.Prime p → ∃ m : ℕ, 1 ≤ m ∧ t m = p)
    {e : ℕ} (he1 : 1 ≤ e) (heven : Even e) :
    ∃ m : ℕ, 1 ≤ m ∧ t m = e := by
  by_contra hmiss
  have hnot_eq : ∀ m : ℕ, 1 ≤ m → t m ≠ e := fun m hm hEq => hmiss ⟨m, hm, hEq⟩
  have h2dvd : 2 ∣ e := even_iff_two_dvd.mp heven
  have he2 : 2 ≤ e := Nat.le_of_dvd (by omega) h2dvd
  obtain ⟨N, hN3, hNgt⟩ := t_eventually_gt e
  obtain ⟨BN, hBN⟩ := exists_list_upper_bound (terms N)
  obtain ⟨p, hp_ge, hp⟩ := Nat.exists_infinite_primes (max e BN + 1)
  have hep : e < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_left e BN)) hp_ge
  have hBNp : BN < p := lt_of_lt_of_le (Nat.lt_succ_of_le (le_max_right e BN)) hp_ge
  have hp_ne2 : p ≠ 2 := by omega
  have hcop_pe : Nat.Coprime p e := by
    refine hp.coprime_iff_not_dvd.mpr fun h => ?_
    have := Nat.le_of_dvd (by omega) h
    omega
  have hnot_dvd_init : ∀ j : ℕ, 1 ≤ j → j ≤ N → ¬ p ∣ t j := by
    intro j hj1 hjN hdvd
    have hmem : t j ∈ terms N := mem_terms_iff.mpr ⟨j, hj1, by omega, rfl⟩
    have hle : t j ≤ BN := hBN (t j) hmem
    have hple : p ≤ t j := Nat.le_of_dvd (t_pos hj1) hdvd
    omega
  have hex_mul : ∃ j : ℕ, 1 ≤ j ∧ p ∣ t j := by
    obtain ⟨mp, hmp1, htmp⟩ := h1 p hp
    exact ⟨mp, hmp1, htmp ▸ dvd_refl p⟩
  classical
  set n := Nat.find hex_mul
  have hn_spec : 1 ≤ n ∧ p ∣ t n := Nat.find_spec hex_mul
  have hn_min : ∀ j : ℕ, j < n → 1 ≤ j → ¬ p ∣ t j := fun j hj hj1 hdiv =>
    Nat.find_min hex_mul hj ⟨hj1, hdiv⟩
  have hN_lt_n : N < n := by
    by_contra hle
    exact hnot_dvd_init n hn_spec.1 (Nat.le_of_not_lt hle) hn_spec.2
  set k := n - 3
  have hk_add : k + 3 = n := by omega
  have hnot_mem_k : ∀ x ∈ terms k, ¬ p ∣ x := by
    intro x hx
    obtain ⟨j, hj1, hjk, rfl⟩ := mem_terms_iff.mp hx
    exact hn_min j (by omega) hj1
  have hnot_dvd_a : ¬ p ∣ t (k + 2) := hn_min (k + 2) (by omega) (by omega)
  set a := t (k + 2)
  set b := t (k + 1)
  set w := Nat.gcd (rad a) (rad b)
  set m_req := rad a / w
  have ha0 : a ≠ 0 := t_ne_zero (by omega)
  have hra_pos : 0 < rad a := rad_pos a
  have hw_dvd : w ∣ rad a := Nat.gcd_dvd_left (rad a) (rad b)
  have hw_pos : 0 < w := Nat.gcd_pos_of_pos_left (rad b) hra_pos
  have hm_pos : 0 < m_req := Nat.div_pos (Nat.le_of_dvd hra_pos hw_dvd) hw_pos
  have hm_dvd : m_req ∣ rad a := Nat.div_dvd_of_dvd hw_dvd
  have hm_sqf : Squarefree m_req := (rad_squarefree a).squarefree_of_dvd hm_dvd
  have hcop_wm : Nat.Coprime w m_req := coprime_div_of_squarefree (rad_squarefree a) hw_dvd
  have hnot_p_ra : ¬ p ∣ rad a := fun h => hnot_dvd_a ((prime_dvd_rad_iff hp ha0).mp h)
  have hnot_p_w : ¬ p ∣ w := fun h => hnot_p_ra (h.trans hw_dvd)
  have hnot_p_m : ¬ p ∣ m_req := fun h => hnot_p_ra (h.trans hm_dvd)
  have hspec_k : 0 < t (k + 3) ∧ m_req ∣ t (k + 3) ∧ t (k + 3) ∉ terms k ∧ Nat.Coprime w (t (k + 3)) := by
    have h := next_spec (terms k)
    rw [← t_add_three k, terms_getD_zero k, terms_getD_one k] at h
    exact h
  have htn_eq : t (k + 3) = m_req * p := by
    apply le_antisymm
    · have hle_next : next (terms k) ≤ m_req * p := by
        apply next_le (terms k) (Nat.mul_pos hm_pos hp.pos)
        · rw [terms_getD_zero k, terms_getD_one k]
          exact dvd_mul_right m_req p
        · intro hmem
          exact hnot_mem_k (m_req * p) hmem (dvd_mul_left p m_req)
        · rw [terms_getD_zero k, terms_getD_one k]
          exact hcop_wm.mul_right (hp.coprime_iff_not_dvd.mpr hnot_p_w).symm
      rw [t_add_three k]
      exact hle_next
    · have hcop_mp : Nat.Coprime m_req p := (hp.coprime_iff_not_dvd.mpr hnot_p_m).symm
      have hp_tk3 : p ∣ t (k + 3) := by
        rw [hk_add]
        exact hn_spec.2
      have hdvd_both : m_req * p ∣ t (k + 3) :=
        hcop_mp.mul_dvd_of_dvd_of_dvd hspec_k.2.1 hp_tk3
      exact Nat.le_of_dvd hspec_k.1 hdvd_both
  have hrad_mp : rad (m_req * p) = m_req * p := rad_mul_prime hm_sqf hm_pos.ne' hp hnot_p_m
  have hw'_eq : Nat.gcd (rad (t (k + 3))) (rad (t (k + 2))) = m_req := by
    rw [htn_eq, hrad_mp]
    exact gcd_mul_prime_of_dvd_of_not_dvd hm_dvd hp hnot_p_ra
  have hm'_eq : rad (t (k + 3)) / Nat.gcd (rad (t (k + 3))) (rad (t (k + 2))) = p := by
    rw [hw'_eq, htn_eq, hrad_mp]
    exact Nat.mul_div_cancel_left p hm_pos
  have hk11 : k + 1 + 1 = k + 2 := by omega
  have hk12 : k + 1 + 2 = k + 3 := by omega
  have hk13 : k + 1 + 3 = k + 4 := by omega
  have hk21 : k + 2 + 1 = k + 3 := by omega
  have hk22 : k + 2 + 2 = k + 4 := by omega
  have hk23 : k + 2 + 3 = k + 5 := by omega
  have hspec_k1 : 0 < t (k + 4) ∧ p ∣ t (k + 4) ∧ t (k + 4) ∉ terms (k + 1) ∧
      Nat.Coprime m_req (t (k + 4)) := by
    have h := next_spec (terms (k + 1))
    rw [← t_add_three (k + 1), terms_getD_zero (k + 1), terms_getD_one (k + 1),
      hk13, hk12, hk11, hm'_eq, hw'_eq] at h
    exact h
  have he_not_mem_k2 : e ∉ terms (k + 2) := by
    intro hmem
    obtain ⟨j, hj1, _, hje⟩ := mem_terms_iff.mp hmem
    exact hnot_eq j hj1 hje
  have hgt_k5 : e < t (k + 5) := hNgt (k + 5) (by omega)
  by_cases hm1 : m_req = 1
  · have htn_p : t (k + 3) = p := by simpa [hm1] using htn_eq
    have htk4_le : t (k + 4) ≤ 2 * p := by
      have hle_next : next (terms (k + 1)) ≤ 2 * p := by
        apply next_le (terms (k + 1)) (by omega)
        · rw [terms_getD_zero (k + 1), terms_getD_one (k + 1), hk12, hk11, hm'_eq]
          exact dvd_mul_left p 2
        · intro hmem
          simp only [terms, List.mem_cons] at hmem
          rcases hmem with hEq | hmem'
          · rw [← t_add_three k, htn_p] at hEq
            have := hp.pos
            omega
          · exact hnot_mem_k (2 * p) hmem' (dvd_mul_left p 2)
        · rw [terms_getD_zero (k + 1), terms_getD_one (k + 1), hk12, hk11, hw'_eq, hm1]
          exact Nat.coprime_one_left (2 * p)
      rw [← hk13, t_add_three (k + 1)]
      exact hle_next
    have htk4_ne : t (k + 4) ≠ p := by
      intro hEq
      have hmem : p ∈ terms (k + 1) := by
        rw [← htn_p]
        exact mem_terms_iff.mpr ⟨k + 3, by omega, by omega, rfl⟩
      exact hspec_k1.2.2.1 (hEq ▸ hmem)
    have htk4_eq : t (k + 4) = 2 * p := by
      obtain ⟨d, hd⟩ := hspec_k1.2.1
      have hd_pos : 0 < d := by
        rcases Nat.eq_zero_or_pos d with rfl | hd0
        · simp [hd] at hspec_k1
        · exact hd0
      have hd_ne1 : d ≠ 1 := by
        intro h1d
        rw [h1d, mul_one] at hd
        exact htk4_ne hd
      have hd_le2 : d ≤ 2 := by
        have hpd : p * d ≤ p * 2 :=
          calc
            p * d = t (k + 4) := hd.symm
            _ ≤ 2 * p := htk4_le
            _ = p * 2 := mul_comm 2 p
        exact Nat.le_of_mul_le_mul_left hpd hp.pos
      have hd2 : d = 2 := by omega
      rw [hd, hd2, mul_comm]
    have htk5_le : t (k + 5) ≤ e := by
      have hw'' : Nat.gcd (rad (t (k + 4))) (rad (t (k + 3))) = p := by
        rw [htk4_eq, htn_p, rad_two_mul_prime hp hp_ne2, rad_prime hp]
        exact Nat.gcd_eq_right (dvd_mul_left p 2)
      have hm'' : rad (t (k + 4)) / Nat.gcd (rad (t (k + 4))) (rad (t (k + 3))) = 2 := by
        rw [hw'', htk4_eq, rad_two_mul_prime hp hp_ne2]
        exact Nat.mul_div_cancel 2 hp.pos
      have hle_next : next (terms (k + 2)) ≤ e := by
        apply next_le (terms (k + 2)) (by omega)
        · rw [terms_getD_zero (k + 2), terms_getD_one (k + 2), hk22, hk21, hm'']
          exact h2dvd
        · exact he_not_mem_k2
        · rw [terms_getD_zero (k + 2), terms_getD_one (k + 2), hk22, hk21, hw'']
          exact hcop_pe
      rw [← hk23, t_add_three (k + 2)]
      exact hle_next
    omega
  · have hm2 : 2 ≤ m_req := by omega
    have htk4_eq : t (k + 4) = p := by
      apply le_antisymm
      · have hle_next : next (terms (k + 1)) ≤ p := by
          apply next_le (terms (k + 1)) hp.pos
          · rw [terms_getD_zero (k + 1), terms_getD_one (k + 1), hk12, hk11, hm'_eq]
          · intro hmem
            simp only [terms, List.mem_cons] at hmem
            rcases hmem with hEq | hmem'
            · rw [← t_add_three k, htn_eq] at hEq
              have : 2 * p ≤ m_req * p := Nat.mul_le_mul_right p hm2
              have := hp.pos
              omega
            · exact hnot_mem_k p hmem' (dvd_refl p)
          · rw [terms_getD_zero (k + 1), terms_getD_one (k + 1), hk12, hk11, hw'_eq]
            exact (hp.coprime_iff_not_dvd.mpr hnot_p_m).symm
        rw [← hk13, t_add_three (k + 1)]
        exact hle_next
      · exact Nat.le_of_dvd hspec_k1.1 hspec_k1.2.1
    have htk5_le : t (k + 5) ≤ e := by
      have hw'' : Nat.gcd (rad (t (k + 4))) (rad (t (k + 3))) = p := by
        rw [htk4_eq, htn_eq, rad_prime hp, hrad_mp]
        exact Nat.gcd_eq_left (dvd_mul_left p m_req)
      have hm'' : rad (t (k + 4)) / Nat.gcd (rad (t (k + 4))) (rad (t (k + 3))) = 1 := by
        rw [hw'', htk4_eq, rad_prime hp]
        exact Nat.div_self hp.pos
      have hle_next : next (terms (k + 2)) ≤ e := by
        apply next_le (terms (k + 2)) (by omega)
        · rw [terms_getD_zero (k + 2), terms_getD_one (k + 2), hk22, hk21, hm'']
          exact one_dvd e
        · exact he_not_mem_k2
        · rw [terms_getD_zero (k + 2), terms_getD_one (k + 2), hk22, hk21, hw'']
          exact hcop_pe
      rw [← hk23, t_add_three (k + 2)]
      exact hle_next
    omega

/-! ### Section 4: Sloane Radical Monotonicity (1.8) and Theorem 3.4 -/

private lemma rad_mono_appears {a b m : ℕ} (ha : 1 ≤ a) (hab : a < b)
    (hsame : ∀ p : ℕ, p.Prime → (p ∣ a ↔ p ∣ b)) (hm : 1 ≤ m) (hbm : t m = b) :
    ∃ j : ℕ, 1 ≤ j ∧ t j = a := by
  rcases Nat.lt_or_ge m 3 with hm3 | hm3
  · have hm12 : m = 1 ∨ m = 2 := by omega
    rcases hm12 with rfl | rfl
    · rw [t_one] at hbm
      omega
    · rw [t_two] at hbm
      have ha1 : a = 1 := by omega
      exact ⟨1, le_rfl, ha1 ▸ t_one⟩
  · set k := m - 3
    have hk_add : k + 3 = m := by omega
    have hb_next : next (terms k) = b := by
      rw [← t_add_three k, hk_add, hbm]
    have hspec := next_spec (terms k)
    rw [hb_next] at hspec
    set r0 := rad ((terms k).getD 0 1)
    set r1 := rad ((terms k).getD 1 1)
    set w := Nat.gcd r0 r1
    set m_req := r0 / w
    have hr0_pos : 0 < r0 := rad_pos _
    have hw_dvd : w ∣ r0 := Nat.gcd_dvd_left r0 r1
    have hw_pos : 0 < w := Nat.gcd_pos_of_pos_left r1 hr0_pos
    have hm_pos : 0 < m_req := Nat.div_pos (Nat.le_of_dvd hr0_pos hw_dvd) hw_pos
    have hm_sqf : Squarefree m_req := (rad_squarefree _).squarefree_of_dvd (Nat.div_dvd_of_dvd hw_dvd)
    have hma : m_req ∣ a := by
      apply squarefree_dvd_of_prime_dvd hm_sqf hm_pos.ne'
      intro p hp hpm
      exact (hsame p hp).mpr (hpm.trans hspec.2.1)
    have hwa : Nat.Coprime w a := by
      apply coprime_of_no_common_prime
      intro p hp hpw hpa
      have hpb : p ∣ b := (hsame p hp).mp hpa
      exact hp.not_dvd_one (hspec.2.2.2.gcd_eq_one ▸ Nat.dvd_gcd hpw hpb)
    by_cases hmem : a ∈ terms k
    · obtain ⟨j, hj1, _, hja⟩ := mem_terms_iff.mp hmem
      exact ⟨j, hj1, hja⟩
    · have hle : b ≤ a := hb_next ▸ next_le (terms k) (by omega) hma hmem hwa
      omega

private lemma odd_appears_of_odd_squares
    (h2 : ∀ k : ℕ, Odd k → ∃ m : ℕ, 1 ≤ m ∧ t m = k * k)
    {n : ℕ} (hn : 1 ≤ n) (hodd : Odd n) :
    ∃ m : ℕ, 1 ≤ m ∧ t m = n := by
  by_cases hn1 : n = 1
  · exact ⟨1, le_rfl, hn1 ▸ t_one⟩
  · obtain ⟨m, hm1, htm⟩ := h2 n hodd
    have hn2 : 2 ≤ n := by omega
    have hlt : n < n * n := by nlinarith
    have hsame : ∀ p : ℕ, p.Prime → (p ∣ n ↔ p ∣ n * n) := by
      intro p hp
      exact ⟨fun h => dvd_mul_of_dvd_left h n, fun h => (hp.dvd_mul.mp h).elim id id⟩
    exact rad_mono_appears hn hlt hsame hm1 htm

/-! ### Section 5: Reduction hypotheses and main theorem -/

/-- **Every prime appears in A280864.** (Sloane, Properties of A280864, Theorem 3.1, part 1.) -/
def H1 : Prop := ∀ p : ℕ, Nat.Prime p → ∃ m : ℕ, 1 ≤ m ∧ t m = p

/-- **Every odd square appears in A280864.** (Sloane, Properties of A280864, Theorem 3.4.) -/
def H2 : Prop := ∀ k : ℕ, Odd k → ∃ m : ℕ, 1 ≤ m ∧ t m = k * k

theorem main : H1 → H2 → OMA.R_oeis_a281370_R1.H1 := by
  intro h1 h2 n hn
  rcases Nat.even_or_odd n with heven | hodd
  · exact even_appears_of_primes h1 hn heven
  · exact odd_appears_of_odd_squares h2 hn hodd

end OMA.R_oeis_a281370_R1_H1_R1
