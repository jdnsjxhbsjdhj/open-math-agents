-- Proof of OEIS A337455 R2.H2: uniform joint local upper bound on (ω(m), ω(m+h)).
-- Source: Mertens/harmonic helpers adapted from proofs/oeis-a337455.R2.H1.lean (@longvvy).
import OMAReductions.R_oeis_a337455_R2

section Helpers

open Finset

/-! ### Part 1: Elementary Mertens, harmonic, and divisor-sum bounds -/

private lemma prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (s : Finset ι) (f : ι → ℕ) (n : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ n) :
    ∏ i ∈ s, f i ∣ n := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have ha_dvd := hdvd a (mem_insert_self a s)
    have hs_dvd := ih
      (fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij)
      (fun i hi => hdvd i (mem_insert_of_mem hi))
    have hc : Nat.Coprime (f a) (∏ i ∈ s, f i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hc.mul_dvd_of_dvd_of_dvd ha_dvd hs_dvd

private def primesUpTo (y : ℕ) : Finset ℕ := (Icc 2 y).filter Nat.Prime

private noncomputable def M (y : ℕ) : ℝ := ∑ p ∈ primesUpTo y, (1 : ℝ) / (p : ℝ)

private lemma sum_inv_odd_sq_le (K : ℕ) :
    ∑ k ∈ Icc 1 K, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤ 1 / 4 := by
  have hterm : ∀ k ∈ Icc 1 K,
      (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) ≤
        (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by
    intro k hk
    have hk1 : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast (mem_Icc.mp hk).1
    have hdiff : (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) =
        1 / (4 * (k : ℝ) * ((k : ℝ) + 1)) := by
      field_simp; ring
    rw [hdiff, div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith
  have hval : ∀ n : ℕ,
      ∑ k ∈ Icc 1 n, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) = 1 - 1 / ((n : ℝ) + 1) := by
    intro n
    induction n with
    | zero => simp
    | succ m ihm =>
      have hs : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hs, sum_insert (by simp), ihm]; push_cast; ring
  calc ∑ k ∈ Icc 1 K, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2)
      ≤ ∑ k ∈ Icc 1 K, (1 / 4 : ℝ) * (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := sum_le_sum hterm
    _ = (1 / 4 : ℝ) * ∑ k ∈ Icc 1 K, (1 / (k : ℝ) - 1 / ((k : ℝ) + 1)) := by rw [← mul_sum]
    _ = (1 / 4 : ℝ) * (1 - 1 / ((K : ℝ) + 1)) := by rw [hval K]
    _ ≤ 1 / 4 := by
        have : (0 : ℝ) ≤ 1 / ((K : ℝ) + 1) := by positivity
        linarith

private lemma log_succ_le_harmonic (y : ℕ) :
    Real.log ((y + 1 : ℕ) : ℝ) ≤ ∑ n ∈ Icc 1 y, (1 : ℝ) / (n : ℝ) := by
  induction y with
  | zero => simp
  | succ y ih =>
    have hsplit : Icc 1 (y + 1) = insert (y + 1) (Icc 1 y) := by
      ext a; simp only [mem_Icc, mem_insert]; omega
    rw [hsplit, sum_insert (by simp)]
    have hstep : Real.log ((y + 2 : ℕ) : ℝ) - Real.log ((y + 1 : ℕ) : ℝ) ≤
        1 / ((y + 1 : ℕ) : ℝ) := by
      rw [← Real.log_div (by positivity) (by positivity)]
      have h1 : ((y + 2 : ℕ) : ℝ) / ((y + 1 : ℕ) : ℝ) = 1 + 1 / ((y + 1 : ℕ) : ℝ) := by
        push_cast; field_simp; ring
      rw [h1]
      linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 1 + 1 / ((y + 1 : ℕ) : ℝ) by positivity)]
    linarith

private lemma harmonic_le_log_add_one (y : ℕ) (hy : 1 ≤ y) :
    ∑ n ∈ Icc 1 y, (1 : ℝ) / (n : ℝ) ≤ Real.log (y : ℝ) + 1 := by
  induction y with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; norm_num
    · have hm1 : 1 ≤ m := by omega
      have hsplit : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext a; simp only [mem_Icc, mem_insert]; omega
      rw [hsplit, sum_insert (by simp)]
      have hstep : (1 : ℝ) / ((m + 1 : ℕ) : ℝ) ≤
          Real.log ((m + 1 : ℕ) : ℝ) - Real.log (m : ℝ) := by
        rw [← Real.log_div (by positivity) (by positivity)]
        have hpos : (0 : ℝ) < (m : ℝ) / ((m + 1 : ℕ) : ℝ) := by positivity
        have hlog := Real.log_le_sub_one_of_pos hpos
        rw [Real.log_div (by positivity) (by positivity)] at hlog
        have heq : 1 - (m : ℝ) / ((m + 1 : ℕ) : ℝ) = 1 / ((m + 1 : ℕ) : ℝ) := by
          push_cast; field_simp; ring
        rw [Real.log_div (by positivity) (by positivity)]; linarith
      linarith [ih hm1]

private lemma sum_inv_prime_sq_le (y : ℕ) :
    ∑ p ∈ primesUpTo y, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 2 := by
  classical
  let oddP := (primesUpTo y).filter (fun p => p ≠ 2)
  let g : ℕ → ℕ := fun p => (p - 1) / 2
  have hodd_le : ∑ p ∈ oddP, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / 4 := by
    have hinj : Set.InjOn g (oddP : Set ℕ) := by
      intro a ha b hb hab
      have ha_pr : a.Prime := (mem_filter.mp (mem_filter.mp ha).1).2
      have hb_pr : b.Prime := (mem_filter.mp (mem_filter.mp hb).1).2
      rcases ha_pr.odd_of_ne_two (mem_filter.mp ha).2 with ⟨ka, rfl⟩
      rcases hb_pr.odd_of_ne_two (mem_filter.mp hb).2 with ⟨kb, rfl⟩
      dsimp only [g] at hab; omega
    have hsub : oddP.image g ⊆ Icc 1 y := by
      intro k hk
      rcases mem_image.mp hk with ⟨p, hp, rfl⟩
      have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
      have hp_le : p ≤ y := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hp3 : 3 ≤ p := by have := hp_pr.two_le; have := (mem_filter.mp hp).2; omega
      dsimp only [g]; exact mem_Icc.mpr ⟨by omega, by omega⟩
    have hrewrite : ∑ k ∈ oddP.image g, (1 : ℝ) / ((2 * (k : ℝ) + 1) ^ 2) =
        ∑ p ∈ oddP, (1 : ℝ) / ((p : ℝ) ^ 2) := by
      rw [Finset.sum_image hinj]
      refine sum_congr rfl fun p hp => ?_
      have hp_pr : p.Prime := (mem_filter.mp (mem_filter.mp hp).1).2
      rcases hp_pr.odd_of_ne_two (mem_filter.mp hp).2 with ⟨k, rfl⟩
      have hk : g (2 * k + 1) = k := by dsimp only [g]; omega
      rw [hk]; push_cast; ring
    rw [← hrewrite]
    exact le_trans (Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity)
      (sum_inv_odd_sq_le y)
  by_cases h2 : 2 ∈ primesUpTo y
  · have hpart : primesUpTo y = insert 2 oddP := by
      ext p; simp only [oddP, mem_insert, mem_filter]
      constructor
      · intro hp; by_cases hp2 : p = 2; exact Or.inl hp2; exact Or.inr ⟨hp, hp2⟩
      · rintro (rfl | ⟨hp, _⟩); exact h2; exact hp
    rw [hpart, sum_insert (by simp [oddP])]; norm_num at hodd_le ⊢; linarith
  · have heq : primesUpTo y = oddP := by
      ext p; simp only [oddP, mem_filter, iff_self_and]; intro hp hp2; exact h2 (hp2 ▸ hp)
    rw [heq]; linarith

private lemma prod_primesUpTo_le (n : ℕ) : ∏ p ∈ primesUpTo n, p ≤ 4 ^ n := by
  induction n using Nat.strong_induction_on with
  | h n ih =>
    rcases n with _ | _ | _ | k
    · simp [primesUpTo]
    · simp [primesUpTo]
    · decide
    · set n := k + 3
      rcases Nat.even_or_odd n with ⟨m, hm⟩ | ⟨m, hm⟩
      · have hne : ¬ n.Prime := by
          intro hp
          rcases hp.eq_one_or_self_of_dvd 2 ⟨m, by omega⟩ with h | h <;> omega
        have heq : primesUpTo n = primesUpTo (n - 1) := by
          ext p; simp only [primesUpTo, mem_filter, mem_Icc]
          constructor
          · rintro ⟨⟨h1, h2⟩, hp⟩
            refine ⟨⟨h1, ?_⟩, hp⟩
            by_cases hpn : p = n; exact absurd (hpn ▸ hp) hne; omega
          · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
        rw [heq]
        exact le_trans (ih (n - 1) (by omega)) (Nat.pow_le_pow_right (by norm_num) (by omega))
      · have hsplit : primesUpTo (2 * m + 1) =
            primesUpTo (m + 1) ∪ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)) := by
          refine (Finset.union_sdiff_of_subset ?_).symm
          intro p hp; simp only [primesUpTo, mem_filter, mem_Icc] at hp ⊢
          exact ⟨⟨hp.1.1, by omega⟩, hp.2⟩
        rw [hm, hsplit, Finset.prod_union disjoint_sdiff]
        have h1 := ih (m + 1) (by omega)
        have h2 : ∏ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)), p ≤ 4 ^ m := by
          have hdvd_each : ∀ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)),
              p ∣ Nat.choose (2 * m + 1) m := by
            intro p hp; rw [mem_sdiff] at hp
            have hp_pr := (mem_filter.mp hp.1).2
            have hp_le := (mem_Icc.mp (mem_filter.mp hp.1).1).2
            have hp_gt : m + 1 < p := by
              by_contra hle; push Not at hle
              exact hp.2 (mem_filter.mpr ⟨mem_Icc.mpr ⟨hp_pr.two_le, hle⟩, hp_pr⟩)
            have hfact := Nat.choose_mul_factorial_mul_factorial (show m ≤ 2 * m + 1 by omega)
            rw [show 2 * m + 1 - m = m + 1 by omega] at hfact
            have hp_dvd_top := hp_pr.dvd_factorial.mpr hp_le
            rw [← hfact] at hp_dvd_top
            have hc1 := hp_pr.coprime_iff_not_dvd.mpr (fun hd => by have := (hp_pr.dvd_factorial (n := m)).mp hd; omega)
            have hc2 := hp_pr.coprime_iff_not_dvd.mpr (fun hd => by have := (hp_pr.dvd_factorial (n := m + 1)).mp hd; omega)
            exact hc1.dvd_of_dvd_mul_right (hc2.dvd_of_dvd_mul_right hp_dvd_top)
          have hprod_dvd := prod_dvd_of_pairwise_coprime _ _ _
            (fun p hp q hq hpq =>
              (Nat.coprime_primes (mem_filter.mp (mem_sdiff.mp hp).1).2
                (mem_filter.mp (mem_sdiff.mp hq).1).2).mpr hpq) hdvd_each
          have hchoose_le : Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
            have hsum := Nat.sum_range_choose (2 * m + 1)
            have hsym : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
              have := Nat.choose_symm (show m ≤ 2 * m + 1 by omega)
              rwa [show 2 * m + 1 - m = m + 1 by omega] at this
            have hpair : Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) ≤
                ∑ i ∈ range (2 * m + 2), Nat.choose (2 * m + 1) i := by
              have hsub2 : ({m, m + 1} : Finset ℕ) ⊆ range (2 * m + 2) := by
                intro i hi; simp only [mem_insert, mem_singleton] at hi; rw [mem_range]; omega
              simpa [Finset.sum_pair (by omega : m ≠ m + 1)] using
                Finset.sum_le_sum_of_subset_of_nonneg (f := fun i => Nat.choose (2 * m + 1) i)
                  hsub2 (fun _ _ _ => Nat.zero_le _)
            rw [hsym, hsum] at hpair
            have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
              rw [pow_succ', show (4 : ℕ) ^ m = (2 ^ 2) ^ m by rfl, ← pow_mul]
            omega
          exact le_trans (Nat.le_of_dvd (Nat.choose_pos (by omega)) hprod_dvd) hchoose_le
        calc (∏ p ∈ primesUpTo (m + 1), p) *
              (∏ p ∈ (primesUpTo (2 * m + 1) \ primesUpTo (m + 1)), p)
            ≤ 4 ^ (m + 1) * 4 ^ m := Nat.mul_le_mul h1 h2
          _ = 4 ^ (2 * m + 1) := by rw [← pow_add]; ring_nf

private lemma sum_log_primesUpTo_le (n : ℕ) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) ≤ 2 * (n : ℝ) := by
  have hpos : ∀ p ∈ primesUpTo n, (p : ℝ) ≠ 0 :=
    fun p hp => Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_filter.mp hp).2.pos)
  rw [← Real.log_prod hpos]
  have hprod_pos : (0 : ℝ) < ∏ p ∈ primesUpTo n, (p : ℝ) :=
    prod_pos fun p hp => Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
  have hle : ∏ p ∈ primesUpTo n, (p : ℝ) ≤ (4 : ℝ) ^ n := by
    rw [← Nat.cast_prod]; exact_mod_cast prod_primesUpTo_le n
  have hlog : Real.log (∏ p ∈ primesUpTo n, (p : ℝ)) ≤ (n : ℝ) * Real.log 4 :=
    (Real.log_le_log hprod_pos hle).trans_eq (Real.log_pow 4 n)
  have hlog4 : Real.log (4 : ℝ) ≤ 2 := by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    have hlog2 : Real.log (2 : ℝ) ≤ 1 := by
      rw [Real.log_le_iff_le_exp (by norm_num)]
      linarith [Real.add_one_le_exp (1 : ℝ)]
    push_cast; linarith
  nlinarith [Nat.cast_nonneg (α := ℝ) n]

private lemma chebyshev_S_le (n : ℕ) (hn : 1 ≤ n) :
    ∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (n : ℝ) + 2 := by
  have hdvd_each : ∀ p ∈ primesUpTo n, p ^ (n / p) ∣ n.factorial := by
    intro p hp
    have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
    have hsub : (Icc 1 (n / p)).image (fun k => k * p) ⊆ Icc 1 n := by
      intro m hm; rcases mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [mem_Icc] at hk ⊢
      exact ⟨Nat.mul_pos hk.1 hp_pos, (Nat.le_div_iff_mul_le hp_pos).mp hk.2⟩
    have hprod_dvd : ∏ m ∈ (Icc 1 (n / p)).image (fun k => k * p), m ∣ ∏ m ∈ Icc 1 n, m :=
      Finset.prod_dvd_prod_of_subset _ _ _ hsub
    have hfact : ∏ m ∈ Icc 1 n, m = n.factorial := by
      clear hp hp_pos hsub hprod_dvd hn
      induction n with
      | zero => simp
      | succ k ih =>
        have hs : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        rw [hs, prod_insert (by simp), ih, Nat.factorial_succ]
    rw [hfact, Finset.prod_image (fun _ _ _ _ hab => Nat.eq_of_mul_eq_mul_right hp_pos hab),
      Finset.prod_mul_distrib, Finset.prod_const, Nat.card_Icc,
      Nat.add_sub_cancel (n / p) 1] at hprod_dvd
    exact dvd_trans (dvd_mul_left _ _) hprod_dvd
  have hprod_dvd := prod_dvd_of_pairwise_coprime _ _ _
    (fun p hp q hq hpq =>
      ((Nat.coprime_primes (mem_filter.mp hp).2 (mem_filter.mp hq).2).mpr hpq).pow _ _) hdvd_each
  have hprod_le := le_trans (Nat.le_of_dvd (Nat.factorial_pos n) hprod_dvd) (Nat.factorial_le_pow n)
  have hprod_pos : (0 : ℝ) < ∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n / p)) :=
    prod_pos fun p hp => pow_pos (Nat.cast_pos.mpr (mem_filter.mp hp).2.pos) _
  have hprod_le_r : ∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n / p)) ≤ (n : ℝ) ^ n := by
    have : (∏ p ∈ primesUpTo n, ((p : ℝ) ^ (n / p))) =
        ((∏ p ∈ primesUpTo n, p ^ (n / p) : ℕ) : ℝ) := by
      rw [Nat.cast_prod]; refine prod_congr rfl fun p _ => by push_cast; rfl
    rw [this]; exact_mod_cast hprod_le
  have hlog := Real.log_le_log hprod_pos hprod_le_r
  rw [Real.log_prod (fun p hp => pow_ne_zero _
    (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (mem_filter.mp hp).2.pos))), Real.log_pow] at hlog
  simp_rw [Real.log_pow] at hlog
  have hlower : (n : ℝ) * (∑ p ∈ primesUpTo n, Real.log (p : ℝ) / (p : ℝ)) -
      (∑ p ∈ primesUpTo n, Real.log (p : ℝ)) ≤
      ∑ p ∈ primesUpTo n, ((n / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun p hp => ?_
    have hp_pos : 0 < p := (mem_filter.mp hp).2.pos
    have hp_r : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hp_pos
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    have hdiv : (n : ℝ) / (p : ℝ) - 1 ≤ ((n / p : ℕ) : ℝ) := by
      have hlt : (n : ℝ) < ((p * (n / p + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.lt_mul_div_succ n hp_pos
      push_cast at hlt; rw [sub_le_iff_le_add, div_le_iff₀ hp_r]; linarith
    have heq : (n : ℝ) * (Real.log (p : ℝ) / (p : ℝ)) - Real.log (p : ℝ) =
        ((n : ℝ) / (p : ℝ) - 1) * Real.log (p : ℝ) := by ring
    rw [heq]; exact mul_le_mul_of_nonneg_right hdiv hlogp_nn
  have htheta := sum_log_primesUpTo_le n
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  nlinarith

private lemma M_le_log_log (y : ℕ) (hy : 2 ≤ y) :
    M y ≤ Real.log (Real.log (y : ℝ)) + 10 := by
  let S : ℕ → ℝ := fun k => ∑ p ∈ primesUpTo k, Real.log (p : ℝ) / (p : ℝ)
  have hS_step : ∀ k : ℕ, 2 ≤ k →
      S k - S (k - 1) = if k.Prime then Real.log (k : ℝ) / (k : ℝ) else 0 := by
    intro k hk
    by_cases hkp : k.Prime
    · have hpart : primesUpTo k = insert k (primesUpTo (k - 1)) := by
        ext p; simp only [primesUpTo, mem_insert, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          by_cases hpk : p = k; exact Or.inl hpk; exact Or.inr ⟨⟨h1, by omega⟩, hp⟩
        · rintro (rfl | ⟨⟨h1, h2⟩, hp⟩)
          · exact ⟨⟨hk, le_rfl⟩, hkp⟩
          · exact ⟨⟨h1, by omega⟩, hp⟩
      have hnot : k ∉ primesUpTo (k - 1) := by simp only [primesUpTo, mem_filter, mem_Icc]; omega
      simp only [S, hpart, sum_insert hnot, hkp, ↓reduceIte]; ring
    · have heq : primesUpTo k = primesUpTo (k - 1) := by
        ext p; simp only [primesUpTo, mem_filter, mem_Icc]
        constructor
        · rintro ⟨⟨h1, h2⟩, hp⟩
          refine ⟨⟨h1, ?_⟩, hp⟩
          by_cases hpk : p = k; exact absurd (hpk ▸ hp) hkp; omega
        · rintro ⟨⟨h1, h2⟩, hp⟩; exact ⟨⟨h1, by omega⟩, hp⟩
      simp only [S, heq, hkp, ↓reduceIte, sub_self]
  have hM_eq : M y = ∑ k ∈ Icc 2 y, (S k - S (k - 1)) / Real.log (k : ℝ) := by
    rw [M, primesUpTo, Finset.sum_filter]
    refine sum_congr rfl fun k hk => ?_
    rw [hS_step k (mem_Icc.mp hk).1]
    split_ifs with hkp
    · have hlog_pos : 0 < Real.log (k : ℝ) :=
        Real.log_pos (by exact_mod_cast (show 1 < k by have := (mem_Icc.mp hk).1; omega))
      field_simp [ne_of_gt hlog_pos]
    · simp
  have habel : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 2 n, (S k - S (k - 1)) / Real.log (k : ℝ) =
        S n / Real.log (n : ℝ) +
          ∑ k ∈ Icc 2 (n - 1), S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) := by
    intro n hn
    induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1; have hS1 : S 1 = 0 := by simp [S, primesUpTo]
        simp [hS1]
      · have hm2 : 2 ≤ m := by omega
        have hs1 : Icc 2 (m + 1) = insert (m + 1) (Icc 2 m) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        have hs2 : Icc 2 m = insert m (Icc 2 (m - 1)) := by
          ext a; simp only [mem_Icc, mem_insert]; omega
        rw [hs1, sum_insert (by simp only [mem_Icc]; omega), ih hm2,
          show m + 1 - 1 = m by omega, hs2, sum_insert (by simp only [mem_Icc]; omega)]; ring
  rw [hM_eq, habel y hy]
  have hS_bound : ∀ k : ℕ, 2 ≤ k → S k ≤ Real.log (k : ℝ) + 2 :=
    fun k hk => chebyshev_S_le k (by omega)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_lt : Real.log (2 : ℝ) < 1 := by
    rw [Real.log_lt_iff_lt_exp (by norm_num)]
    linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
  have hlogy_ge : Real.log 2 ≤ Real.log (y : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hy)
  have hlogy_pos : (0 : ℝ) < Real.log (y : ℝ) := by linarith
  have hterm1 : S y / Real.log (y : ℝ) ≤ 1 + 2 * (1 / Real.log 2) := by
    have h2 : S y / Real.log (y : ℝ) ≤ (Real.log (y : ℝ) + 2) / Real.log (y : ℝ) :=
      div_le_div_of_nonneg_right (hS_bound y hy) hlogy_pos.le
    have h3 : (Real.log (y : ℝ) + 2) / Real.log (y : ℝ) = 1 + 2 / Real.log (y : ℝ) := by
      field_simp [ne_of_gt hlogy_pos]
    have h4 : 2 / Real.log (y : ℝ) ≤ 2 / Real.log 2 :=
      div_le_div_of_nonneg_left (by norm_num) (by linarith) hlogy_ge
    have h5 : 2 / Real.log (2 : ℝ) = 2 * (1 / Real.log 2) := by ring
    linarith
  have hsum_le :
      ∑ k ∈ Icc 2 (y - 1), S k * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        ∑ k ∈ Icc 2 (y - 1),
          ((Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) +
            2 * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ))) := by
    refine sum_le_sum fun k hk => ?_
    have hk2 : 2 ≤ k := (mem_Icc.mp hk).1
    have hlogk_pos : 0 < Real.log (k : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k by omega))
    have hlogk1_pos : 0 < Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_pos (by exact_mod_cast (show 1 < k + 1 by omega))
    have hlog_mono : Real.log (k : ℝ) ≤ Real.log ((k + 1 : ℕ) : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast (show k ≤ k + 1 by omega))
    have hdiff_nn : 0 ≤ 1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ) := by
      linarith [one_div_le_one_div_of_le hlogk_pos hlog_mono]
    have h1 := mul_le_mul_of_nonneg_right (hS_bound k hk2) hdiff_nn
    have hlog_part : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) ≤
        Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ)) := by
      have heq : Real.log (k : ℝ) * (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
          1 - Real.log (k : ℝ) / Real.log ((k + 1 : ℕ) : ℝ) := by
        field_simp [ne_of_gt hlogk_pos, ne_of_gt hlogk1_pos]
      rw [heq]
      have hlog_u := Real.log_le_sub_one_of_pos (div_pos hlogk_pos hlogk1_pos)
      rw [Real.log_div (ne_of_gt hlogk_pos) (ne_of_gt hlogk1_pos)] at hlog_u
      linarith
    linarith
  have htele1 : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 2 (n - 1), (Real.log (Real.log ((k + 1 : ℕ) : ℝ)) - Real.log (Real.log (k : ℝ))) =
        Real.log (Real.log (n : ℝ)) - Real.log (Real.log 2) := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [show m + 1 - 1 = m by omega,
          show Icc 2 m = insert m (Icc 2 (m - 1)) by ext a; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp only [mem_Icc]; omega), ih (by omega)]; ring
  have htele2 : ∀ n : ℕ, 2 ≤ n →
      ∑ k ∈ Icc 2 (n - 1), (1 / Real.log (k : ℝ) - 1 / Real.log ((k + 1 : ℕ) : ℝ)) =
        1 / Real.log 2 - 1 / Real.log (n : ℝ) := by
    intro n hn; induction n with
    | zero => omega
    | succ m ih =>
      by_cases hm1 : m = 1
      · subst hm1; simp
      · rw [show m + 1 - 1 = m by omega,
          show Icc 2 m = insert m (Icc 2 (m - 1)) by ext a; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp only [mem_Icc]; omega), ih (by omega)]; ring
  rw [Finset.sum_add_distrib, ← Finset.mul_sum, htele1 y hy, htele2 y hy] at hsum_le
  have hll2 : -1 ≤ Real.log (Real.log 2) := by
    have : Real.exp (-1 : ℝ) ≤ Real.log 2 := by
      have he : (2 : ℝ) < Real.exp 1 := by linarith [Real.add_one_lt_exp (show (1 : ℝ) ≠ 0 by norm_num)]
      have hinv : Real.exp (-1 : ℝ) ≤ 1 / 2 := by
        rw [Real.exp_neg, one_div]; exact inv_anti₀ (by norm_num) he.le
      linarith
    exact (Real.le_log_iff_exp_le (by linarith)).mpr this
  have hinv_l2 : 1 / Real.log 2 ≤ 2 := by
    rw [div_le_iff₀ (by linarith)]; linarith
  have hinv_ly_nn : 0 ≤ 1 / Real.log (y : ℝ) := by positivity
  linarith

private lemma nat_div_totient_eq_prod (n : ℕ) (hn : n ≠ 0) :
    (n : ℝ) / (Nat.totient n : ℝ) = ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
  have hphi_pos : (0 : ℝ) < (Nat.totient n : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
  have htot := Nat.totient_eq_div_primeFactors_mul n
  have hprod_ne : (∏ p ∈ n.primeFactors, (p : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
  have hdiv_dvd : (∏ p ∈ n.primeFactors, p) ∣ n := Nat.prod_primeFactors_dvd n
  have htot_r : (Nat.totient n : ℝ) =
      (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) := by
    have hmul : (Nat.totient n : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
        (n : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
      have hnat : Nat.totient n * ∏ p ∈ n.primeFactors, p =
          n * ∏ p ∈ n.primeFactors, (p - 1) := by
        rw [htot]
        have h1 : (n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, p = n :=
          Nat.div_mul_cancel hdiv_dvd
        calc (n / ∏ p ∈ n.primeFactors, p) * (∏ p ∈ n.primeFactors, (p - 1)) *
              (∏ p ∈ n.primeFactors, p)
            = ((n / ∏ p ∈ n.primeFactors, p) * ∏ p ∈ n.primeFactors, p) *
              (∏ p ∈ n.primeFactors, (p - 1)) := by ring
          _ = n * ∏ p ∈ n.primeFactors, (p - 1) := by rw [h1]
      have hcast := congrArg (fun k : ℕ => (k : ℝ)) hnat
      push_cast at hcast
      have hcast' : (n.totient : ℝ) * (∏ p ∈ n.primeFactors, (p : ℝ)) =
          (n : ℝ) * (∏ p ∈ n.primeFactors, ((p : ℝ) - 1)) := by
        convert hcast using 2
        · refine prod_congr rfl fun p hp => ?_
          simpa using (Nat.cast_sub (R := ℝ) (Nat.prime_of_mem_primeFactors hp).one_le).symm
      exact hcast'
    have heq_p : (∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ))) *
        (∏ p ∈ n.primeFactors, (p : ℝ)) = ∏ p ∈ n.primeFactors, ((p : ℝ) - 1) := by
      rw [← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.prime_of_mem_primeFactors hp).ne_zero
      field_simp [hp0]
    exact mul_right_cancel₀ hprod_ne (by rw [hmul, mul_assoc, heq_p])
  have hfac_ne : ∏ p ∈ n.primeFactors, (1 - (1 : ℝ) / (p : ℝ)) ≠ 0 :=
    prod_ne_zero_iff.mpr fun p hp => by
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      linarith
  rw [Finset.prod_inv_distrib, htot_r]
  field_simp [hfac_ne, (Nat.cast_ne_zero.mpr hn : (n : ℝ) ≠ 0)]

private lemma sum_inv_coprime_ge (M q : ℕ) (hM : 1 ≤ M) (hq : 1 ≤ q) :
    ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log ((M + 1 : ℕ) : ℝ) ≤
      ∑ a ∈ (Icc 1 M).filter (fun a => Nat.Coprime a q), (1 : ℝ) / (a : ℝ) := by
  classical
  let Q := q.primeFactors
  let smooth := (Icc 1 M).filter (fun t => t.primeFactors ⊆ Q)
  let cop := (Icc 1 M).filter (fun a => Nat.Coprime a q)
  have hcover : ∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ) ≤
      (∑ t ∈ smooth, (1 : ℝ) / (t : ℝ)) * (∑ a ∈ cop, (1 : ℝ) / (a : ℝ)) := by
    rw [Finset.sum_mul_sum, ← Finset.sum_product']
    let split : ℕ → ℕ × ℕ := fun n =>
      (∏ p ∈ n.primeFactors.filter (· ∈ Q), p ^ n.factorization p,
       ∏ p ∈ n.primeFactors.filter (· ∉ Q), p ^ n.factorization p)
    have hmul : ∀ n ∈ Icc 1 M, (split n).1 * (split n).2 = n := by
      intro n hn
      have hn0 : n ≠ 0 := Nat.ne_of_gt (mem_Icc.mp hn).1
      dsimp only [split]
      rw [Finset.prod_filter_mul_prod_filter_not]
      exact Nat.prod_factorization_pow_eq_self hn0
    have hmem : ∀ n ∈ Icc 1 M, split n ∈ smooth ×ˢ cop := by
      intro n hn
      have hn_pos : 0 < n := (mem_Icc.mp hn).1
      have hn_le : n ≤ M := (mem_Icc.mp hn).2
      have hprod_eq := hmul n hn
      have h1_pos : 0 < (split n).1 := prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have h2_pos : 0 < (split n).2 := prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have h1_le : (split n).1 ≤ M := le_trans (Nat.le_of_dvd hn_pos ⟨(split n).2, hprod_eq.symm⟩) hn_le
      have h2_le : (split n).2 ≤ M := le_trans (Nat.le_of_dvd hn_pos ⟨(split n).1, by rw [mul_comm, hprod_eq]⟩) hn_le
      have h1_sm : (split n).1.primeFactors ⊆ Q := by
        intro p hp
        have hp_pr := Nat.prime_of_mem_primeFactors hp
        have hp_dvd : p ∣ ∏ r ∈ n.primeFactors with r ∈ Q, r ^ n.factorization r :=
          Nat.dvd_of_mem_primeFactors hp
        obtain ⟨r, hr, hpr⟩ := (hp_pr.prime.dvd_finset_prod_iff _).mp hp_dvd
        have hr_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hr).1
        have hpeq : p = r := (Nat.prime_dvd_prime_iff_eq hp_pr hr_pr).mp (hp_pr.dvd_of_dvd_pow hpr)
        exact hpeq ▸ (mem_filter.mp hr).2
      have h2_cop : Nat.Coprime (split n).2 q := by
        dsimp only [split]
        refine Nat.Coprime.prod_left fun p hp => ?_
        have hp_pr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hp_notQ : p ∉ Q := (mem_filter.mp hp).2
        have hnd : ¬ p ∣ q := fun hd => hp_notQ (hp_pr.mem_primeFactors hd (by omega))
        exact (hp_pr.coprime_iff_not_dvd.mpr hnd).pow_left _
      exact mem_product.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1_pos, h1_le⟩, h1_sm⟩,
        mem_filter.mpr ⟨mem_Icc.mpr ⟨h2_pos, h2_le⟩, h2_cop⟩⟩
    have hinj : Set.InjOn split (Icc 1 M : Set ℕ) := by
      intro a ha b hb hab
      rw [← hmul a ha, ← hmul b hb, hab]
    have hval : ∀ n ∈ Icc 1 M,
        (1 : ℝ) / ((split n).1 : ℝ) * ((1 : ℝ) / ((split n).2 : ℝ)) = (1 : ℝ) / (n : ℝ) := by
      intro n hn
      have := hmul n hn
      rw [show (n : ℝ) = ((split n).1 : ℝ) * ((split n).2 : ℝ) by exact_mod_cast this.symm]
      ring
    calc ∑ n ∈ Icc 1 M, (1 : ℝ) / (n : ℝ)
        = ∑ n ∈ Icc 1 M, (1 : ℝ) / ((split n).1 : ℝ) * ((1 : ℝ) / ((split n).2 : ℝ)) :=
          sum_congr rfl fun n hn => (hval n hn).symm
      _ = ∑ u ∈ (Icc 1 M).image split, (1 : ℝ) / (u.1 : ℝ) * ((1 : ℝ) / (u.2 : ℝ)) := by
          rw [Finset.sum_image hinj]
      _ ≤ ∑ u ∈ smooth ×ˢ cop, (1 : ℝ) / (u.1 : ℝ) * ((1 : ℝ) / (u.2 : ℝ)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
            rcases mem_image.mp hu with ⟨n, hn, rfl⟩; exact hmem n hn)
            (fun _ _ _ => by positivity)
  have hsmooth_le : ∑ t ∈ smooth, (1 : ℝ) / (t : ℝ) ≤ (q : ℝ) / (Nat.totient q : ℝ) := by
    rw [nat_div_totient_eq_prod q (by omega)]
    have hgeom : ∀ p ∈ Q,
        ∑ k ∈ range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
      intro p hp
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
      rw [geom_sum_eq (ne_of_lt hr1)]
      have hneg : (((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
          (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hneg, div_eq_mul_inv]
      have h1mu : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
      have hpow_nn : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (M + 1) := by positivity
      calc (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) * (1 - (1 : ℝ) / (p : ℝ))⁻¹
          ≤ 1 * (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by gcongr; linarith
        _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := one_mul _
    refine le_trans ?_ (prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) hgeom)
    rw [Finset.prod_sum]
    let Φ : ℕ → ∀ p ∈ Q, ℕ := fun t p _ => t.factorization p
    have hΦ_mem : ∀ t ∈ smooth, Φ t ∈ Q.pi (fun _ => range (M + 1)) := by
      intro t ht; rw [mem_pi]; intro p hp; rw [mem_range]
      have ht_pos : 0 < t := (mem_Icc.mp (mem_filter.mp ht).1).1
      have ht_le : t ≤ M := (mem_Icc.mp (mem_filter.mp ht).1).2
      have hpow : 2 ^ t.factorization p ≤ M :=
        le_trans (Nat.pow_le_pow_left (Nat.prime_of_mem_primeFactors hp).two_le _)
          (le_trans (Nat.le_of_dvd ht_pos (Nat.ordProj_dvd t p)) ht_le)
      exact lt_of_lt_of_le Nat.lt_two_pow_self (le_trans hpow (Nat.le_succ M))
    have hΦ_inj : Set.InjOn Φ (smooth : Set ℕ) := by
      intro a ha b hb hab
      have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp ha).1).1
      have hb0 : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hb).1).1
      apply Nat.factorization_inj ha0 hb0; ext p
      by_cases hp : p ∈ Q
      · exact congrFun (congrFun hab p) hp
      · have hpa : p ∉ a.primeFactors := fun h => hp ((mem_filter.mp ha).2 h)
        have hpb : p ∉ b.primeFactors := fun h => hp ((mem_filter.mp hb).2 h)
        have fa : a.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpa)
        have fb : b.factorization p = 0 := Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpb)
        rw [fa, fb]
    have hΦ_val : ∀ t ∈ smooth,
        ∏ p ∈ Q.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ t p.1 p.2) = (1 : ℝ) / (t : ℝ) := by
      intro t ht
      have ht0 : t ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp ht).1).1
      have hpn : ∏ p ∈ Q, p ^ t.factorization p = t := by
        rw [← Finset.prod_subset (mem_filter.mp ht).2]
        · exact Nat.prod_factorization_pow_eq_self ht0
        · intro p _ hpnot
          have : t.factorization p = 0 := Finsupp.notMem_support_iff.mp
            (by simpa [Nat.support_factorization] using hpnot)
          simp [this]
      change ∏ p ∈ Q.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ t.factorization p.1 = (1 : ℝ) / (t : ℝ)
      rw [Finset.prod_attach Q (fun p => ((1 : ℝ) / (p : ℝ)) ^ t.factorization p)]
      simp only [one_div, inv_pow, Finset.prod_inv_distrib]
      congr 1
      have hc : (∏ p ∈ Q, (p : ℝ) ^ t.factorization p) = ((∏ p ∈ Q, p ^ t.factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]; refine prod_congr rfl fun p _ => by push_cast; rfl
      rw [hc, hpn]
    calc ∑ t ∈ smooth, (1 : ℝ) / (t : ℝ)
        = ∑ t ∈ smooth, ∏ p ∈ Q.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (Φ t p.1 p.2) :=
          sum_congr rfl fun t ht => (hΦ_val t ht).symm
      _ = ∑ g ∈ smooth.image Φ, ∏ p ∈ Q.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (g p.1 p.2) := by
          rw [Finset.sum_image hΦ_inj]
      _ ≤ ∑ g ∈ Q.pi (fun _ => range (M + 1)),
            ∏ p ∈ Q.attach, ((1 : ℝ) / (p.1 : ℝ)) ^ (g p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by
            rcases mem_image.mp hg with ⟨t, ht, rfl⟩; exact hΦ_mem t ht)
            (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
  have hphi_pos : (0 : ℝ) < (Nat.totient q : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr (by omega))
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr (by omega)
  have hcop_nn : 0 ≤ ∑ a ∈ cop, (1 : ℝ) / (a : ℝ) := sum_nonneg fun _ _ => by positivity
  have hcomb : Real.log ((M + 1 : ℕ) : ℝ) ≤
      ((q : ℝ) / (Nat.totient q : ℝ)) * ∑ a ∈ cop, (1 : ℝ) / (a : ℝ) :=
    le_trans (log_succ_le_harmonic M)
      (le_trans hcover (mul_le_mul_of_nonneg_right hsmooth_le hcop_nn))
  have hmul := mul_le_mul_of_nonneg_left hcomb (div_nonneg hphi_pos.le hq_pos.le)
  calc ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log ((M + 1 : ℕ) : ℝ)
      ≤ ((Nat.totient q : ℝ) / (q : ℝ)) *
          (((q : ℝ) / (Nat.totient q : ℝ)) * ∑ a ∈ cop, (1 : ℝ) / (a : ℝ)) := hmul
    _ = ∑ a ∈ cop, (1 : ℝ) / (a : ℝ) := by field_simp [ne_of_gt hphi_pos, ne_of_gt hq_pos]

private lemma sum_two_pow_omega_le (D : ℕ) (hD : 1 ≤ D) :
    ∑ d ∈ Icc 1 D, (2 : ℝ) ^ d.primeFactors.card ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := by
  have hdiv : ∀ d ∈ Icc 1 D, (2 : ℝ) ^ d.primeFactors.card ≤ (d.divisors.card : ℝ) := by
    intro d hd
    have hsub : d.primeFactors.powerset.image (fun s => ∏ p ∈ s, p) ⊆ d.divisors := by
      intro u hu; rcases mem_image.mp hu with ⟨s, hs, rfl⟩
      have hs' := mem_powerset.mp hs
      rw [Nat.mem_divisors]
      refine ⟨prod_dvd_of_pairwise_coprime s id d
        (fun p hp q hq hpq => (Nat.coprime_primes (Nat.prime_of_mem_primeFactors (hs' hp))
          (Nat.prime_of_mem_primeFactors (hs' hq))).mpr hpq)
        (fun p hp => Nat.dvd_of_mem_primeFactors (hs' hp)), Nat.ne_of_gt (mem_Icc.mp hd).1⟩
    have hinj : Set.InjOn (fun s : Finset ℕ => ∏ p ∈ s, p) (d.primeFactors.powerset : Set (Finset ℕ)) := by
      intro s hs t ht hst
      have hs' := mem_powerset.mp hs
      have ht' := mem_powerset.mp ht
      ext p
      constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors (hs' hp)
        have hdvd : p ∣ ∏ q ∈ t, q := by simpa only [id_eq] using (show (∏ r ∈ s, r) = ∏ r ∈ t, r from hst) ▸ Finset.dvd_prod_of_mem id hp
        obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finset_prod_iff _).mp hdvd
        exact ((Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (ht' hq))).mp hpq) ▸ hq
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors (ht' hp)
        have hdvd : p ∣ ∏ q ∈ s, q := by simpa only [id_eq] using (show (∏ r ∈ t, r) = ∏ r ∈ s, r from hst.symm) ▸ Finset.dvd_prod_of_mem id hp
        obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finset_prod_iff _).mp hdvd
        exact ((Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (hs' hq))).mp hpq) ▸ hq
    have hcard := card_le_card hsub
    rw [card_image_of_injOn hinj, card_powerset] at hcard
    exact_mod_cast hcard
  have hsum_div : ∑ d ∈ Icc 1 D, (d.divisors.card : ℝ) ≤ (D : ℝ) * ∑ a ∈ Icc 1 D, (1 : ℝ) / (a : ℝ) := by
    have hswap : ∑ d ∈ Icc 1 D, d.divisors.card =
        ∑ a ∈ Icc 1 D, ((Icc 1 D).filter (fun d => a ∣ d)).card := by
      have hl : ∑ d ∈ Icc 1 D, d.divisors.card =
          ((Icc 1 D ×ˢ Icc 1 D).filter (fun u => u.2 ∣ u.1)).card := by
        rw [Finset.card_filter, Finset.sum_product]
        refine sum_congr rfl fun d hd => ?_
        rw [← Finset.card_filter]
        congr 1; ext a
        simp only [mem_filter, Nat.mem_divisors, mem_Icc]
        constructor
        · rintro ⟨ha, hd0⟩
          have hd_pos : 0 < d := (mem_Icc.mp hd).1
          exact ⟨⟨Nat.pos_of_dvd_of_pos ha hd_pos, le_trans (Nat.le_of_dvd hd_pos ha) (mem_Icc.mp hd).2⟩, ha⟩
        · rintro ⟨_, ha⟩; exact ⟨ha, Nat.ne_of_gt (mem_Icc.mp hd).1⟩
      have hr : ∑ a ∈ Icc 1 D, ((Icc 1 D).filter (fun d => a ∣ d)).card =
          ((Icc 1 D ×ˢ Icc 1 D).filter (fun u => u.2 ∣ u.1)).card := by
        rw [Finset.card_filter, Finset.sum_product_right]
        refine sum_congr rfl fun a _ => Finset.card_filter _ _
      exact hl.trans hr.symm
    have hcast : ∑ d ∈ Icc 1 D, (d.divisors.card : ℝ) =
        ∑ a ∈ Icc 1 D, (((Icc 1 D).filter (fun d => a ∣ d)).card : ℝ) := by exact_mod_cast hswap
    rw [hcast, Finset.mul_sum]
    refine sum_le_sum fun a ha => ?_
    have ha_pos : 0 < a := (mem_Icc.mp ha).1
    have hcard_le : ((Icc 1 D).filter (fun d => a ∣ d)).card ≤ D / a := by
      have hsub : (Icc 1 D).filter (fun d => a ∣ d) ⊆ (Icc 1 (D / a)).image (fun k => k * a) := by
        intro d hd; obtain ⟨k, rfl⟩ := (mem_filter.mp hd).2
        have ⟨h1, h2⟩ := mem_Icc.mp (mem_filter.mp hd).1
        refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, mul_comm k a⟩
        · by_contra hk0
          have hk_eq : k = 0 := by omega
          rw [hk_eq, mul_zero] at h1; exact not_le_of_gt Nat.zero_lt_one h1
        · exact (Nat.le_div_iff_mul_le ha_pos).mpr (by rw [mul_comm]; exact h2)
      exact le_trans (card_le_card hsub) (by rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right ha_pos h), Nat.card_Icc]; exact Nat.sub_le_of_le_add (by omega))
    have hdiv_r : ((D / a : ℕ) : ℝ) ≤ (D : ℝ) / (a : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr ha_pos)]
      exact_mod_cast Nat.div_mul_le_self D a
    calc (((Icc 1 D).filter (fun d => a ∣ d)).card : ℝ)
        ≤ ((D / a : ℕ) : ℝ) := by exact_mod_cast hcard_le
      _ ≤ (D : ℝ) / (a : ℝ) := hdiv_r
      _ = (D : ℝ) * ((1 : ℝ) / (a : ℝ)) := by ring
  exact le_trans (sum_le_sum hdiv)
    (le_trans hsum_div (mul_le_mul_of_nonneg_left (harmonic_le_log_add_one D hD) (Nat.cast_nonneg D)))

/-! ### Part 2: Elementary Selberg upper-bound sieve on pairs `(m, m + h)` -/

private lemma sum_powerset_neg_one_pow (t : Finset ℕ) :
    ∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card = if t = ∅ then 1 else 0 := by
  induction t using Finset.induction_on with
  | empty => simp
  | @insert a t ha ih =>
    rw [if_neg (Finset.insert_ne_empty a t), Finset.powerset_insert, Finset.sum_union]
    · rw [Finset.sum_image]
      · have hneg : ∑ s ∈ t.powerset, (-1 : ℝ) ^ (insert a s).card =
            - ∑ s ∈ t.powerset, (-1 : ℝ) ^ s.card := by
          rw [← Finset.sum_neg_distrib]
          refine sum_congr rfl fun s hs => ?_
          rw [Finset.card_insert_of_notMem (fun h => ha (mem_powerset.mp hs h)), pow_succ]; ring
        rw [hneg]; ring
      · intro s₁ hs₁ s₂ hs₂ h
        have h1 : a ∉ s₁ := fun x => ha (mem_powerset.mp hs₁ x)
        have h2 : a ∉ s₂ := fun x => ha (mem_powerset.mp hs₂ x)
        simpa [Finset.erase_insert h1, Finset.erase_insert h2] using congrArg (·.erase a) h
    · rw [Finset.disjoint_left]; intro u hu1 hu2
      rcases mem_image.mp hu2 with ⟨s, _, rfl⟩
      exact ha (mem_powerset.mp hu1 (mem_insert_self a s))

private lemma sum_interval_neg_one_pow (c k : Finset ℕ) (hck : c ⊆ k) :
    ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card =
      if c = k then (-1 : ℝ) ^ c.card else 0 := by
  have heq : ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card =
      (-1 : ℝ) ^ c.card * ∑ s ∈ (k \ c).powerset, (-1 : ℝ) ^ s.card := by
    rw [Finset.mul_sum]
    refine Finset.sum_bij (fun d _ => d \ c) ?_ ?_ ?_ ?_
    · intro d hd
      exact mem_powerset.mpr (Finset.sdiff_subset_sdiff (mem_powerset.mp (mem_filter.mp hd).1) Subset.rfl)
    · intro d₁ hd₁ d₂ hd₂ h
      have h1 : c ⊆ d₁ := (mem_filter.mp hd₁).2
      have h2 : c ⊆ d₂ := (mem_filter.mp hd₂).2
      rw [← Finset.union_sdiff_of_subset h1, ← Finset.union_sdiff_of_subset h2, h]
    · intro s hs
      have hs' := mem_powerset.mp hs
      refine ⟨c ∪ s, mem_filter.mpr ⟨mem_powerset.mpr (Finset.union_subset hck (hs'.trans sdiff_subset)),
        Finset.subset_union_left⟩, ?_⟩
      ext x; simp only [mem_sdiff, mem_union]
      constructor
      · rintro ⟨hx1 | hx2, hnc⟩; exact absurd hx1 hnc; exact hx2
      · intro hx; exact ⟨Or.inr hx, (mem_sdiff.mp (hs' hx)).2⟩
    · intro d hd
      have hcd : c ⊆ d := (mem_filter.mp hd).2
      have hcard : d.card = c.card + (d \ c).card := by
        rw [← Finset.card_union_of_disjoint disjoint_sdiff, Finset.union_sdiff_of_subset hcd]
      rw [hcard, pow_add]
  rw [heq, sum_powerset_neg_one_pow]
  by_cases h : c = k
  · subst h; simp
  · have hne : k \ c ≠ ∅ := by
      intro hemp; exact h (Subset.antisymm hck (Finset.sdiff_eq_empty_iff_subset.mp hemp))
    simp [h, hne]

private lemma selberg_weights_props (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p) (D : ℕ) (hD : 1 ≤ D) :
    let subD := P.powerset.filter (fun s => ∏ p ∈ s, p ≤ D)
    let g : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (2 : ℝ) / (p : ℝ)
    let h : Finset ℕ → ℝ := fun s => ∏ p ∈ s, ((p : ℝ) - 2) / 2
    let G := ∑ c ∈ subD, 1 / h c
    0 < G ∧ ∃ lam : Finset ℕ → ℝ,
      lam ∅ = 1 ∧
      (∀ d ∈ subD, |lam d| ≤ 1) ∧
      ∑ d₁ ∈ subD, ∑ d₂ ∈ subD, lam d₁ * lam d₂ * g (d₁ ∪ d₂) = 1 / G := by
  intro subD g h G
  have hh_pos : ∀ s ⊆ P, 0 < h s := fun s hs =>
    prod_pos fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (hs hp)).2
      linarith
  have hg_pos : ∀ s ⊆ P, 0 < g s := fun s hs =>
    prod_pos fun p hp => by
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (hs hp)).2
      positivity
  have hemp_mem : ∅ ∈ subD := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa using hD⟩
  have hG_pos : 0 < G := by
    refine lt_of_lt_of_le (show (0 : ℝ) < 1 / h ∅ by simp [h]) ?_
    exact Finset.single_le_sum (fun c hc => div_nonneg (by norm_num) (hh_pos c (mem_powerset.mp (mem_filter.mp hc).1)).le) hemp_mem
  let lam : Finset ℕ → ℝ := fun d =>
    ((-1 : ℝ) ^ d.card / G) * (1 / g d) * ∑ c ∈ subD.filter (fun c => d ⊆ c), 1 / h c
  refine ⟨hG_pos, lam, ?_, ?_, ?_⟩
  · have hfilt : subD.filter (fun c => ∅ ⊆ c) = subD := Finset.filter_eq_self.mpr fun _ _ => empty_subset _
    simp only [lam, hfilt, card_empty, pow_zero, g, prod_empty, div_one, one_mul, mul_one]
    exact one_div_mul_cancel hG_pos.ne'
  · intro d hd
    have hdP : d ⊆ P := mem_powerset.mp (mem_filter.mp hd).1
    have hd_prod : ∏ p ∈ d, p ≤ D := (mem_filter.mp hd).2
    have hsum_nn : 0 ≤ ∑ c ∈ subD.filter (fun c => d ⊆ c), 1 / h c :=
      sum_nonneg fun c hc => div_nonneg (by norm_num) (hh_pos c (mem_powerset.mp (mem_filter.mp (mem_filter.mp hc).1).1)).le
    have hgd_pos : 0 < g d := hg_pos d hdP
    have hhd_pos : 0 < h d := hh_pos d hdP
    have hgh_id : ∀ s ⊆ P, (g s * h s)⁻¹ = ∑ a ∈ s.powerset, 1 / h a := by
      intro s hs
      have hprod : ∑ a ∈ s.powerset, 1 / h a = ∏ p ∈ s, (1 + 2 / ((p : ℝ) - 2)) := by
        have hpow : ∀ a ∈ s.powerset, 1 / h a = ∏ p ∈ a, (2 / ((p : ℝ) - 2)) := by
          intro a _; dsimp only [h]; rw [one_div, ← Finset.prod_inv_distrib]
          refine prod_congr rfl fun p _ => by rw [inv_div]
        rw [Finset.sum_congr rfl hpow]
        clear hpow hs hgd_pos hhd_pos hsum_nn hd_prod hdP hd
        induction s using Finset.induction_on with
        | empty => simp
        | @insert p s hp ih =>
          rw [Finset.prod_insert hp, Finset.powerset_insert, Finset.sum_union]
          · rw [Finset.sum_image]
            · rw [ih, add_mul, one_mul]
              congr 1; rw [← ih, Finset.mul_sum]; refine sum_congr rfl fun t ht => ?_
              rw [Finset.prod_insert (fun x => hp (mem_powerset.mp ht x))]
            · intro t₁ ht₁ t₂ ht₂ heq
              simpa [Finset.erase_insert (fun x => hp (mem_powerset.mp ht₁ x)),
                Finset.erase_insert (fun x => hp (mem_powerset.mp ht₂ x))] using congrArg (·.erase p) heq
          · rw [Finset.disjoint_left]; intro u hu1 hu2
            rcases mem_image.mp hu2 with ⟨t, _, rfl⟩
            exact hp (mem_powerset.mp hu1 (mem_insert_self p t))
      rw [hprod]; dsimp only [g, h]; rw [← Finset.prod_mul_distrib, ← Finset.prod_inv_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (hs hp)).2
      have hne2 : (p : ℝ) - 2 ≠ 0 := by linarith
      have hnep : (p : ℝ) ≠ 0 := by linarith
      field_simp [hne2, hnep]; ring
    have hkey : (g d * h d)⁻¹ * (∑ k ∈ subD.filter (fun k => Disjoint k d ∧ (∏ p ∈ d, p) * (∏ p ∈ k, p) ≤ D), 1 / h k) ≤ G := by
      rw [hgh_id d hdP, Finset.sum_mul]
      let K0 := subD.filter (fun k => Disjoint k d ∧ (∏ p ∈ d, p) * (∏ p ∈ k, p) ≤ D)
      have hmap : ∑ a ∈ d.powerset, ∑ k ∈ K0, (1 / h a) * (1 / h k) ≤
          ∑ c ∈ subD, 1 / h c := by
        rw [← Finset.sum_product']
        let f : Finset ℕ × Finset ℕ → Finset ℕ := fun u => u.1 ∪ u.2
        have hdisj : ∀ u ∈ d.powerset ×ˢ K0, Disjoint u.1 u.2 := fun u hu =>
          Disjoint.mono_left (mem_powerset.mp (mem_product.mp hu).1) (mem_filter.mp (mem_product.mp hu).2).2.1.symm
        have hinj : Set.InjOn f ((d.powerset ×ˢ K0 : Finset _) : Set _) := by
          intro u hu v hv huv
          have hud : u.1 ⊆ d := mem_powerset.mp (mem_product.mp hu).1
          have hvd : v.1 ⊆ d := mem_powerset.mp (mem_product.mp hv).1
          have hku : Disjoint u.2 d := (mem_filter.mp (mem_product.mp hu).2).2.1
          have hkv : Disjoint v.2 d := (mem_filter.mp (mem_product.mp hv).2).2.1
          have h1 : u.1 = v.1 := by
            ext x; have hx := Finset.ext_iff.mp huv x
            simp only [f, mem_union] at hx
            constructor
            · intro hxu; rcases hx.mp (Or.inl hxu) with hxv | hxv
              · exact hxv
              · exact absurd (hud hxu) (Finset.disjoint_left.mp hkv hxv)
            · intro hxv; rcases hx.mpr (Or.inl hxv) with hxu | hxu
              · exact hxu
              · exact absurd (hvd hxv) (Finset.disjoint_left.mp hku hxu)
          have h2 : u.2 = v.2 := by
            ext x; have hx := Finset.ext_iff.mp huv x
            simp only [f, mem_union] at hx
            constructor
            · intro hxu; rcases hx.mp (Or.inr hxu) with hxv | hxv
              · exact absurd (hvd hxv) (Finset.disjoint_left.mp hku hxu)
              · exact hxv
            · intro hxv; rcases hx.mpr (Or.inr hxv) with hxu | hxu
              · exact absurd (hud hxu) (Finset.disjoint_left.mp hkv hxv)
              · exact hxu
          exact Prod.ext h1 h2
        have hmem : ∀ u ∈ d.powerset ×ˢ K0, f u ∈ subD := by
          intro u hu
          have ha : u.1 ⊆ d := mem_powerset.mp (mem_product.mp hu).1
          have hk : u.2 ∈ subD := (mem_filter.mp (mem_product.mp hu).2).1
          have hkd : (∏ p ∈ d, p) * (∏ p ∈ u.2, p) ≤ D := (mem_filter.mp (mem_product.mp hu).2).2.2
          refine mem_filter.mpr ⟨mem_powerset.mpr (Finset.union_subset (ha.trans hdP) (mem_powerset.mp (mem_filter.mp hk).1)), ?_⟩
          rw [Finset.prod_union (hdisj u hu)]
          exact le_trans (Nat.mul_le_mul_right _ (Finset.prod_le_prod_of_subset_of_one_le' ha (fun p hp _ => (hP p (hdP hp)).1.pos))) hkd
        have hval : ∀ u ∈ d.powerset ×ˢ K0, (1 / h u.1) * (1 / h u.2) = 1 / h (f u) := by
          intro u hu; dsimp only [h, f]; rw [Finset.prod_union (hdisj u hu)]; ring
        calc ∑ u ∈ d.powerset ×ˢ K0, (1 / h u.1) * (1 / h u.2)
            = ∑ u ∈ d.powerset ×ˢ K0, 1 / h (f u) := sum_congr rfl hval
          _ = ∑ c ∈ (d.powerset ×ˢ K0).image f, 1 / h c := by rw [Finset.sum_image hinj]
          _ ≤ ∑ c ∈ subD, 1 / h c :=
              Finset.sum_le_sum_of_subset_of_nonneg (fun c hc => by
                rcases mem_image.mp hc with ⟨u, hu, rfl⟩; exact hmem u hu)
                (fun c hc _ => div_nonneg (by norm_num) (hh_pos c (mem_powerset.mp (mem_filter.mp hc).1)).le)
      simpa only [Finset.mul_sum] using hmap
    have hsplit_c : ∑ c ∈ subD.filter (fun c => d ⊆ c), 1 / h c =
        (1 / h d) * ∑ k ∈ subD.filter (fun k => Disjoint k d ∧ (∏ p ∈ d, p) * (∏ p ∈ k, p) ≤ D), 1 / h k := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun c _ => c \ d) ?_ ?_ ?_ ?_
      · intro c hc
        have hc_sub := (mem_filter.mp hc).1
        have hdc := (mem_filter.mp hc).2
        refine mem_filter.mpr ⟨mem_filter.mpr ⟨mem_powerset.mpr (sdiff_subset.trans (mem_powerset.mp (mem_filter.mp hc_sub).1)),
          le_trans (Finset.prod_le_prod_of_subset_of_one_le' sdiff_subset (fun p hp _ => (hP p (mem_powerset.mp (mem_filter.mp hc_sub).1 hp)).1.pos)) (mem_filter.mp hc_sub).2⟩,
          disjoint_sdiff_self_left, ?_⟩
        rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hdc]
        exact (mem_filter.mp hc_sub).2
      · intro c₁ hc₁ c₂ hc₂ heq
        rw [← Finset.union_sdiff_of_subset (mem_filter.mp hc₁).2,
          ← Finset.union_sdiff_of_subset (mem_filter.mp hc₂).2, heq]
      · intro k hk
        have hk_sub := (mem_filter.mp hk).1
        have hdis := (mem_filter.mp hk).2.1
        have hle := (mem_filter.mp hk).2.2
        refine ⟨d ∪ k, mem_filter.mpr ⟨mem_filter.mpr
          ⟨mem_powerset.mpr (Finset.union_subset hdP (mem_powerset.mp (mem_filter.mp hk_sub).1)),
            by rwa [Finset.prod_union hdis.symm]⟩, Finset.subset_union_left⟩, ?_⟩
        ext x; simp only [mem_sdiff, mem_union]
        constructor
        · rintro ⟨hxd | hxk, hnd⟩; exact absurd hxd hnd; exact hxk
        · intro hxk; exact ⟨Or.inr hxk, Finset.disjoint_left.mp hdis hxk⟩
      · intro c hc
        have hdc := (mem_filter.mp hc).2
        dsimp only [h]
        have heq : ∏ p ∈ c, ((p : ℝ) - 2) / 2 =
            (∏ p ∈ d, ((p : ℝ) - 2) / 2) * (∏ p ∈ c \ d, ((p : ℝ) - 2) / 2) := by
          rw [← Finset.prod_union disjoint_sdiff_self_right, Finset.union_sdiff_of_subset hdc]
        rw [heq]; ring
    have habs : |lam d| = (1 / G) * ((g d * h d)⁻¹ *
        ∑ k ∈ subD.filter (fun k => Disjoint k d ∧ (∏ p ∈ d, p) * (∏ p ∈ k, p) ≤ D), 1 / h k) := by
      dsimp only [lam]
      rw [hsplit_c, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow,
        abs_of_pos hG_pos, abs_of_pos (div_pos one_pos hgd_pos),
        abs_of_nonneg (mul_nonneg (div_nonneg one_pos.le hhd_pos.le)
          (sum_nonneg fun k hk => div_nonneg one_pos.le (hh_pos k (mem_powerset.mp (mem_filter.mp (mem_filter.mp hk).1).1)).le))]
      ring
    rw [habs]
    calc (1 / G) * ((g d * h d)⁻¹ *
          ∑ k ∈ subD.filter (fun k => Disjoint k d ∧ (∏ p ∈ d, p) * (∏ p ∈ k, p) ≤ D), 1 / h k)
        ≤ (1 / G) * G := mul_le_mul_of_nonneg_left hkey (div_nonneg one_pos.le hG_pos.le)
      _ = 1 := one_div_mul_cancel hG_pos.ne'
  · have hg_union : ∀ d₁ ∈ subD, ∀ d₂ ∈ subD,
        g (d₁ ∪ d₂) = g d₁ * g d₂ * ∑ c ∈ (d₁ ∩ d₂).powerset, h c := by
      intro d₁ hd₁ d₂ hd₂
      have h1P : d₁ ⊆ P := mem_powerset.mp (mem_filter.mp hd₁).1
      have h2P : d₂ ⊆ P := mem_powerset.mp (mem_filter.mp hd₂).1
      have hprod_id : ∑ c ∈ (d₁ ∩ d₂).powerset, h c = (g (d₁ ∩ d₂))⁻¹ := by
        have hps : ∑ c ∈ (d₁ ∩ d₂).powerset, h c = ∏ p ∈ d₁ ∩ d₂, (1 + ((p : ℝ) - 2) / 2) := by
          dsimp only [h]
          clear h1P h2P hd₁ hd₂
          induction (d₁ ∩ d₂) using Finset.induction_on with
          | empty => simp
          | @insert p s hp ih =>
            rw [Finset.prod_insert hp, Finset.powerset_insert, Finset.sum_union]
            · rw [Finset.sum_image]
              · rw [ih, add_mul, one_mul]
                congr 1; rw [← ih, Finset.mul_sum]; refine sum_congr rfl fun t ht => ?_
                rw [Finset.prod_insert (fun x => hp (mem_powerset.mp ht x))]
              · intro t₁ ht₁ t₂ ht₂ heq
                simpa [Finset.erase_insert (fun x => hp (mem_powerset.mp ht₁ x)),
                  Finset.erase_insert (fun x => hp (mem_powerset.mp ht₂ x))] using congrArg (·.erase p) heq
            · rw [Finset.disjoint_left]; intro u hu1 hu2
              rcases mem_image.mp hu2 with ⟨t, _, rfl⟩
              exact hp (mem_powerset.mp hu1 (mem_insert_self p t))
        rw [hps]; dsimp only [g]; rw [← Finset.prod_inv_distrib]
        refine prod_congr rfl fun p hp => ?_
        have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (hP p (h1P (mem_inter.mp hp).1)).2
        field_simp; ring
      rw [hprod_id]
      have hgu : g (d₁ ∪ d₂) * g (d₁ ∩ d₂) = g d₁ * g d₂ := by
        dsimp only [g]; exact Finset.prod_union_inter
      have hg_inter_ne : g (d₁ ∩ d₂) ≠ 0 := (hg_pos _ (inter_subset_left.trans h1P)).ne'
      rw [← hgu]; field_simp [hg_inter_ne]
    have hdiag : ∑ d₁ ∈ subD, ∑ d₂ ∈ subD, lam d₁ * lam d₂ * g (d₁ ∪ d₂) =
        ∑ c ∈ subD, h c * (∑ d ∈ subD.filter (fun d => c ⊆ d), lam d * g d) ^ 2 := by
      have hstep1 : ∑ d₁ ∈ subD, ∑ d₂ ∈ subD, lam d₁ * lam d₂ * g (d₁ ∪ d₂) =
          ∑ d₁ ∈ subD, ∑ d₂ ∈ subD, ∑ c ∈ subD,
            if c ⊆ d₁ ∧ c ⊆ d₂ then h c * ((lam d₁ * g d₁) * (lam d₂ * g d₂)) else 0 := by
        refine sum_congr rfl fun d₁ hd₁ => sum_congr rfl fun d₂ hd₂ => ?_
        rw [hg_union d₁ hd₁ d₂ hd₂, Finset.mul_sum]
        have hsub_eq : (d₁ ∩ d₂).powerset = subD.filter (fun c => c ⊆ d₁ ∧ c ⊆ d₂) := by
          ext c; simp only [mem_powerset, subset_inter_iff, mem_filter, subD]
          constructor
          · intro ⟨h1, h2⟩
            refine ⟨⟨h1.trans (mem_powerset.mp (mem_filter.mp hd₁).1),
              le_trans (Finset.prod_le_prod_of_subset_of_one_le' h1 (fun p hp _ => (hP p (mem_powerset.mp (mem_filter.mp hd₁).1 hp)).1.pos))
                (mem_filter.mp hd₁).2⟩, h1, h2⟩
          · rintro ⟨_, h1, h2⟩; exact ⟨h1, h2⟩
        rw [← Finset.sum_filter, ← hsub_eq, Finset.mul_sum]
        refine sum_congr rfl fun c _ => by ring
      rw [hstep1]
      trans ∑ c ∈ subD, h c * (∑ d₁ ∈ subD.filter (fun d => c ⊆ d), lam d₁ * g d₁) *
          (∑ d₂ ∈ subD.filter (fun d => c ⊆ d), lam d₂ * g d₂)
      · rw [Finset.sum_comm]
        conv_lhs => arg 2; ext d₂; rw [Finset.sum_comm]
        rw [Finset.sum_comm]
        refine sum_congr rfl fun c _ => ?_
        rw [show (∑ d₂ ∈ subD.filter (fun d => c ⊆ d), lam d₂ * g d₂) =
            ∑ d₂ ∈ subD, if c ⊆ d₂ then lam d₂ * g d₂ else 0 from Finset.sum_filter _ _]
        rw [Finset.mul_sum]
        refine sum_congr rfl fun d₂ _ => ?_
        by_cases h2 : c ⊆ d₂
        · rw [if_pos h2]
          rw [Finset.mul_sum, Finset.sum_mul]
          refine sum_congr rfl fun d₁ _ => by by_cases h1 : c ⊆ d₁ <;> simp [h1, h2]; ring
        · rw [if_neg h2]; simp [h2]

      · refine sum_congr rfl fun c _ => by ring
    have hinner : ∀ c ∈ subD,
        ∑ d ∈ subD.filter (fun d => c ⊆ d), lam d * g d = (-1 : ℝ) ^ c.card / (G * h c) := by
      intro c hc
      have hterm : ∀ d ∈ subD.filter (fun d => c ⊆ d),
          lam d * g d = (1 / G) * ∑ k ∈ subD.filter (fun k => d ⊆ k), (-1 : ℝ) ^ d.card / h k := by
        intro d hd
        have hd_sub := (mem_filter.mp hd).1
        have hgd_ne : g d ≠ 0 := (hg_pos d (mem_powerset.mp (mem_filter.mp hd_sub).1)).ne'
        dsimp only [lam]
        rw [mul_assoc, Finset.sum_mul, Finset.mul_sum, Finset.mul_sum]
        refine sum_congr rfl fun k _ => by field_simp [hgd_ne]
      rw [Finset.sum_congr rfl hterm, ← Finset.mul_sum]
      have hswap : ∑ d ∈ subD.filter (fun d => c ⊆ d),
            ∑ k ∈ subD.filter (fun k => d ⊆ k), (-1 : ℝ) ^ d.card / h k =
          ∑ k ∈ subD.filter (fun k => c ⊆ k),
            (1 / h k) * ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card := by
        have hl : ∑ d ∈ subD.filter (fun d => c ⊆ d),
              ∑ k ∈ subD.filter (fun k => d ⊆ k), (-1 : ℝ) ^ d.card / h k =
            ∑ d ∈ subD, ∑ k ∈ subD, if c ⊆ d ∧ d ⊆ k then (-1 : ℝ) ^ d.card / h k else 0 := by
          rw [Finset.sum_filter]
          refine sum_congr rfl fun d _ => ?_
          by_cases hcd : c ⊆ d
          · rw [if_pos hcd, Finset.sum_filter]
            refine sum_congr rfl fun k _ => by simp [hcd]
          · rw [if_neg hcd]; simp [hcd]
        rw [hl, Finset.sum_comm]
        rw [show (∑ k ∈ subD.filter (fun k => c ⊆ k), (1 / h k) * ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card) =
            ∑ k ∈ subD, if c ⊆ k then (1 / h k) * ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card else 0 from Finset.sum_filter _ _]
        refine sum_congr rfl fun k hk => ?_
        by_cases hck : c ⊆ k
        · rw [if_pos hck, Finset.mul_sum]
          have hsub_eq : k.powerset.filter (fun d => c ⊆ d) = subD.filter (fun d => c ⊆ d ∧ d ⊆ k) := by
            ext d; simp only [mem_filter, mem_powerset, subD]
            constructor
            · rintro ⟨hdk, hcd⟩
              exact ⟨⟨hdk.trans (mem_powerset.mp (mem_filter.mp hk).1),
                le_trans (Finset.prod_le_prod_of_subset_of_one_le' hdk
                  (fun p hp _ => (hP p (mem_powerset.mp (mem_filter.mp hk).1 hp)).1.pos))
                  (mem_filter.mp hk).2⟩, hcd, hdk⟩
            · rintro ⟨_, hcd, hdk⟩; exact ⟨hdk, hcd⟩
          rw [← Finset.sum_filter, ← hsub_eq]
          refine sum_congr rfl fun d _ => by ring
        · rw [if_neg hck]
          refine Finset.sum_eq_zero fun d _ => if_neg (fun ⟨h1, h2⟩ => hck (h1.trans h2))
      rw [hswap]
      have hcoll : ∑ k ∈ subD.filter (fun k => c ⊆ k),
            (1 / h k) * ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card =
          (-1 : ℝ) ^ c.card / h c := by
        have hstep : ∀ k ∈ subD.filter (fun k => c ⊆ k),
            (1 / h k) * ∑ d ∈ k.powerset.filter (fun d => c ⊆ d), (-1 : ℝ) ^ d.card =
              if k = c then (-1 : ℝ) ^ c.card / h c else 0 := by
          intro k hk
          rw [sum_interval_neg_one_pow c k (mem_filter.mp hk).2]
          by_cases hkc : k = c
          · subst hkc; simp [div_eq_mul_inv, mul_comm]
          · have hck : c ≠ k := fun heq => hkc heq.symm
            simp [hkc, hck]
        rw [Finset.sum_congr rfl hstep, Finset.sum_ite_eq']
        rw [if_pos (mem_filter.mpr ⟨hc, Subset.rfl⟩)]
      rw [hcoll]; ring
    rw [hdiag]
    have hfin : ∑ c ∈ subD, h c * (∑ d ∈ subD.filter (fun d => c ⊆ d), lam d * g d) ^ 2 =
        (1 / G ^ 2) * ∑ c ∈ subD, 1 / h c := by
      rw [Finset.mul_sum]
      refine sum_congr rfl fun c hc => ?_
      rw [hinner c hc]
      have hhc_ne : h c ≠ 0 := (hh_pos c (mem_powerset.mp (mem_filter.mp hc).1)).ne'
      have hsq : ((-1 : ℝ) ^ c.card) ^ 2 = 1 := by rw [← pow_mul, mul_comm, pow_mul]; norm_num
      field_simp [hG_pos.ne', hhc_ne]; rw [hsq]
    rw [hfin]
    change (1 / G ^ 2) * G = 1 / G
    field_simp [hG_pos.ne']

end Helpers

/-! ### Part 2b: CRT pair count, Selberg pair bound, and G(D) lower bound -/

section Helpers2

open Finset

private lemma card_congr_Ioc_sub_le (x q r : ℕ) (hq : 0 < q) :
    |(((Ioc x (2 * x)).filter (fun m => m % q = r % q)).card : ℝ) - (x : ℝ) / (q : ℝ)| ≤ 1 := by
  let S := (Ioc x (2 * x)).filter (fun m => m % q = r % q)
  have hupper : S.card ≤ x / q + 1 := by
    by_cases hemp : S.Nonempty
    · obtain ⟨a0, ha0⟩ := hemp
      have hmin : ∃ mmin ∈ S, ∀ m ∈ S, mmin ≤ m := S.exists_min_image id ⟨a0, ha0⟩
      obtain ⟨mmin, hmin_mem, hmin_le⟩ := hmin
      have hsub2 : S.image (fun m => (m - mmin) / q) ⊆ Icc 0 (x / q) := by
        intro t ht; rcases mem_image.mp ht with ⟨m, hm, rfl⟩
        have ⟨hm1, hm2⟩ := mem_Ioc.mp (mem_filter.mp hm).1
        have ⟨h01, h02⟩ := mem_Ioc.mp (mem_filter.mp hmin_mem).1
        rw [mem_Icc]
        exact ⟨Nat.zero_le _, Nat.div_le_div_right (by omega)⟩
      have hinj2 : Set.InjOn (fun m => (m - mmin) / q) (S : Set ℕ) := by
        intro a ha b hb hab
        have hma : mmin ≤ a := hmin_le a ha
        have hmb : mmin ≤ b := hmin_le b hb
        have hmod_a : a % q = mmin % q := (mem_filter.mp ha).2.trans (mem_filter.mp hmin_mem).2.symm
        have hmod_b : b % q = mmin % q := (mem_filter.mp hb).2.trans (mem_filter.mp hmin_mem).2.symm
        have hda : q ∣ a - mmin := by
          refine ⟨a / q - mmin / q, ?_⟩
          have h1 := Nat.div_add_mod a q; have h2 := Nat.div_add_mod mmin q
          rw [Nat.mul_sub_left_distrib]; omega
        have hdb : q ∣ b - mmin := by
          refine ⟨b / q - mmin / q, ?_⟩
          have h1 := Nat.div_add_mod b q; have h2 := Nat.div_add_mod mmin q
          rw [Nat.mul_sub_left_distrib]; omega
        have heq_sub : a - mmin = b - mmin := by
          have h1 := Nat.mul_div_cancel' hda; have h2 := Nat.mul_div_cancel' hdb
          rw [← h1, ← h2]
          exact congrArg (q * ·) (by omega)
        omega
      have hc := card_le_card hsub2
      rw [card_image_of_injOn hinj2, Nat.card_Icc] at hc
      omega
    · have : S = ∅ := not_nonempty_iff_eq_empty.mp hemp
      simp [this]
  have hlower : x / q ≤ S.card := by
    let target := r % q
    let f : ℕ → ℕ := fun k => (x + 1 + (target + q - (x + 1) % q) % q) + k * q
    have hsub : (range (x / q)).image f ⊆ S := by
      intro m hm; rcases mem_image.mp hm with ⟨k, hk, rfl⟩
      rw [mem_range] at hk
      have hshift_lt : (target + q - (x + 1) % q) % q < q := Nat.mod_lt _ hq
      have hmod_f : f k % q = target := by
        dsimp only [f]
        have h1 : (x + 1 + (target + q - (x + 1) % q) % q + k * q) % q =
            ((x + 1) % q + (target + q - (x + 1) % q) % q) % q := by
          simp [Nat.add_mod, Nat.mul_mod]
        rw [h1]
        have h2 : (x + 1) % q < q := Nat.mod_lt _ hq
        have h3 : target < q := Nat.mod_lt _ hq
        have h4 : (x + 1) % q + (target + q - (x + 1) % q) = target + q := by omega
        rw [Nat.add_mod_mod, h4, Nat.add_mod_right, Nat.mod_eq_of_lt h3]
      have hge : x < f k := by dsimp only [f]; omega
      have hle : f k ≤ 2 * x := by
        dsimp only [f]
        have hk1 : k + 1 ≤ x / q := by omega
        have hmul : (k + 1) * q ≤ x := le_trans (Nat.mul_le_mul_right q hk1) (by rw [mul_comm]; exact Nat.mul_div_le x q)
        rw [add_mul, one_mul] at hmul
        omega
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨hge, hle⟩, hmod_f⟩
    have hinj : Set.InjOn f (range (x / q) : Set ℕ) := by
      intro a _ b _ hab; dsimp only [f] at hab
      exact Nat.eq_of_mul_eq_mul_right hq (by omega)
    have hc := card_le_card hsub
    rwa [card_image_of_injOn hinj, card_range] at hc
  have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq
  have hdiv_le : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
    rw [le_div_iff₀ hq_r]; exact_mod_cast Nat.div_mul_le_self x q
  have hdiv_gt : (x : ℝ) / (q : ℝ) - 1 < ((x / q : ℕ) : ℝ) := by
    rw [sub_lt_iff_lt_add, div_lt_iff₀ hq_r]
    have := Nat.lt_mul_div_succ x hq
    have hc : (x : ℝ) < (q : ℝ) * (((x / q : ℕ) : ℝ) + 1) := by exact_mod_cast this
    linarith
  have hup_r : (S.card : ℝ) ≤ ((x / q : ℕ) : ℝ) + 1 := by exact_mod_cast hupper
  have hlo_r : ((x / q : ℕ) : ℝ) ≤ (S.card : ℝ) := by exact_mod_cast hlower
  rw [abs_le]; constructor <;> linarith

private lemma pair_congr_exists (d e h : ℕ) (hd : 0 < d) (he : 0 < e) (hg : Nat.gcd d e ∣ h) :
    ∃ c : ℕ, c < Nat.lcm d e ∧
      ∀ m : ℕ, (d ∣ m ∧ e ∣ m + h) ↔ m % Nat.lcm d e = c := by
  let g := Nat.gcd d e
  let d0 := d / g
  let e0 := e / g
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_left e hd
  have hd_eq : g * d0 = d := Nat.mul_div_cancel' (Nat.gcd_dvd_left d e)
  have he_eq : g * e0 = e := Nat.mul_div_cancel' (Nat.gcd_dvd_right d e)
  have hcop : Nat.Coprime d0 e0 := by
    have := Nat.coprime_div_gcd_div_gcd hg_pos
    exact this
  have he0_pos : 0 < e0 := by
    exact Nat.pos_of_ne_zero fun he0_z => by rw [he0_z, mul_zero] at he_eq; exact he.ne' he_eq.symm
  have hlcm_eq : Nat.lcm d e = d * e0 := by
    have h1 : g * Nat.lcm d e = d * e := Nat.gcd_mul_lcm d e
    have h2 : g * Nat.lcm d e = g * (d * e0) := by
      rw [h1, ← he_eq]; ring
    exact Nat.eq_of_mul_eq_mul_left hg_pos h2
  obtain ⟨h0, hh0⟩ := hg
  haveI : NeZero e0 := ⟨Nat.ne_of_gt he0_pos⟩
  have hunit : IsUnit ((d0 : ZMod e0)) := (ZMod.isUnit_iff_coprime d0 e0).mpr hcop
  let t0 : ℕ := ((- (h0 : ZMod e0)) * ((hunit.unit⁻¹ : (ZMod e0)ˣ) : ZMod e0)).val
  have ht0_lt : t0 < e0 := ZMod.val_lt _
  have ht0_eq : (d0 : ZMod e0) * (t0 : ZMod e0) + (h0 : ZMod e0) = 0 := by
    simp only [t0, ZMod.natCast_zmod_val]
    have hmul : (d0 : ZMod e0) * ((hunit.unit⁻¹ : (ZMod e0)ˣ) : ZMod e0) = 1 := by
      change (hunit.unit : ZMod e0) * (hunit.unit⁻¹ : (ZMod e0)ˣ) = 1
      exact Units.mul_inv hunit.unit
    calc (d0 : ZMod e0) * (-(h0 : ZMod e0) * (hunit.unit⁻¹ : (ZMod e0)ˣ)) + (h0 : ZMod e0)
        = -(h0 : ZMod e0) * ((d0 : ZMod e0) * (hunit.unit⁻¹ : (ZMod e0)ˣ)) + (h0 : ZMod e0) := by ring
      _ = -(h0 : ZMod e0) * 1 + (h0 : ZMod e0) := by rw [hmul]
      _ = 0 := by ring
  let c := d * t0
  have hc_lt : c < Nat.lcm d e := by
    rw [hlcm_eq]; exact Nat.mul_lt_mul_of_pos_left ht0_lt hd
  refine ⟨c, hc_lt, fun m => ?_⟩
  have hdvd_iff : ∀ t : ℕ, e ∣ d * t + h ↔ e0 ∣ d0 * t + h0 := by
    intro t
    have hrew : d * t + h = g * (d0 * t + h0) := by rw [← hd_eq, hh0]; ring
    rw [hrew, ← he_eq]
    exact mul_dvd_mul_iff_left (Nat.ne_of_gt hg_pos)
  constructor
  · rintro ⟨⟨t, rfl⟩, hme⟩
    have ht_dvd : e0 ∣ d0 * t + h0 := (hdvd_iff t).mp hme
    have ht_z : (d0 : ZMod e0) * (t : ZMod e0) + (h0 : ZMod e0) = 0 := by
      have := (ZMod.natCast_eq_zero_iff (d0 * t + h0) e0).mpr ht_dvd
      push_cast at this; exact this
    have hdiff_z : (d0 : ZMod e0) * ((t : ZMod e0) - (t0 : ZMod e0)) = 0 := by
      linear_combination ht_z - ht0_eq
    have ht_eq_z : (t : ZMod e0) = (t0 : ZMod e0) := by
      have h1 := congrArg (fun z => ((hunit.unit⁻¹ : (ZMod e0)ˣ) : ZMod e0) * z) hdiff_z
      simp only [mul_zero] at h1
      have hmul : ((hunit.unit⁻¹ : (ZMod e0)ˣ) : ZMod e0) * (d0 : ZMod e0) = 1 := by
        change ((hunit.unit⁻¹ : (ZMod e0)ˣ) : ZMod e0) * (hunit.unit : ZMod e0) = 1
        exact Units.inv_mul hunit.unit
      rw [← mul_assoc, hmul, one_mul] at h1
      exact sub_eq_zero.mp h1
    have ht_mod : t % e0 = t0 := by
      have h1 := congrArg ZMod.val ht_eq_z
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt ht0_lt] at h1
      exact h1
    rw [hlcm_eq, Nat.mul_mod_mul_left, ht_mod]
  · intro hmod
    have hmd : d ∣ m := by
      have h1 : d ∣ Nat.lcm d e := Nat.dvd_lcm_left d e
      have h2 : d ∣ c := dvd_mul_right d t0
      have h3 : m = Nat.lcm d e * (m / Nat.lcm d e) + m % Nat.lcm d e := (Nat.div_add_mod m _).symm
      rw [h3, hmod]; exact dvd_add (dvd_mul_of_dvd_left h1 _) h2
    obtain ⟨t, rfl⟩ := hmd
    refine ⟨dvd_mul_right d t, (hdvd_iff t).mpr ?_⟩
    rw [hlcm_eq, Nat.mul_mod_mul_left] at hmod
    have ht_mod : t % e0 = t0 := Nat.eq_of_mul_eq_mul_left hd hmod
    have ht_z : (t : ZMod e0) = (t0 : ZMod e0) := by
      rw [← ZMod.natCast_mod t e0, ht_mod]
    rw [← ZMod.natCast_eq_zero_iff]; push_cast; rw [ht_z]; exact ht0_eq

private lemma crt_residues_pair (d e h : ℕ) (hd : 0 < d) (he : 0 < e) (hh : 0 < h)
    (hg : Nat.gcd d e ∣ h) (u : Finset ℕ)
    (hu : ∀ p ∈ u, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ d * e * h) :
    let q := Nat.lcm d e * ∏ p ∈ u, p
    ∃ R : Finset ℕ, R.card = 2 ^ u.card ∧ (∀ r ∈ R, r < q) ∧
      ∀ m : ℕ, (d ∣ m ∧ e ∣ m + h ∧ (∏ p ∈ u, p) ∣ m * (m + h)) ↔ m % q ∈ R := by
  induction u using Finset.induction_on with
  | empty =>
    obtain ⟨c, hc_lt, hc_iff⟩ := pair_congr_exists d e h hd he hg
    refine ⟨{c}, by simp, by simp [hc_lt], fun m => ?_⟩
    simp only [prod_empty, mul_one, one_dvd, and_true, mem_singleton]
    exact hc_iff m
  | @insert p s hps ih =>
    have hs_prop : ∀ q ∈ s, q.Prime ∧ 3 ≤ q ∧ ¬ q ∣ d * e * h :=
      fun q hq => hu q (mem_insert_of_mem hq)
    have ⟨hp_pr, hp3, hp_nd⟩ := hu p (mem_insert_self p s)
    have hp_nd_h : ¬ p ∣ h := fun hdvd => hp_nd (dvd_mul_of_dvd_right hdvd _)
    have hp_nd_d : ¬ p ∣ d := fun hdvd => hp_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left hdvd _) _)
    have hp_nd_e : ¬ p ∣ e := fun hdvd => hp_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hdvd _) _)
    obtain ⟨R, hRcard, hRlt, hRiff⟩ := ih hs_prop
    let qs := Nat.lcm d e * ∏ q ∈ s, q
    have hqs_pos : 0 < qs := Nat.mul_pos (Nat.lcm_pos hd he) (prod_pos fun q hq => (hs_prop q hq).1.pos)
    have hcop_pq : Nat.Coprime p qs := by
      refine Nat.Coprime.mul_right ?_ ?_
      · have hnd_lcm : ¬ p ∣ Nat.lcm d e := by
          intro hdvd
          have hdvd_mul := dvd_trans hdvd (Nat.lcm_dvd_mul d e)
          rcases hp_pr.dvd_mul.mp hdvd_mul with h1 | h2
          · exact hp_nd_d h1
          · exact hp_nd_e h2
        exact hp_pr.coprime_iff_not_dvd.mpr hnd_lcm
      · refine Nat.Coprime.prod_right fun q hq => ?_
        exact (Nat.coprime_primes hp_pr (hs_prop q hq).1).mpr (fun heq => hps (heq ▸ hq))
    let r2 : ℕ := (p - h % p) % p
    have hr2_ne0 : r2 ≠ 0 := by
      intro h0
      have hmod_lt : h % p < p := Nat.mod_lt h hp_pr.pos
      have hmod_ne : h % p ≠ 0 := fun hz => hp_nd_h (Nat.dvd_of_mod_eq_zero hz)
      have hsub_pos : 0 < p - h % p := by omega
      have hsub_lt : p - h % p < p := by omega
      dsimp only [r2] at h0
      rw [Nat.mod_eq_of_lt hsub_lt] at h0; omega
    have hr2_lt : r2 < p := Nat.mod_lt _ hp_pr.pos
    have hmod_p_iff : ∀ m : ℕ, p ∣ m * (m + h) ↔ m % p = 0 ∨ m % p = r2 := by
      intro m
      rw [hp_pr.dvd_mul]
      constructor
      · rintro (h1 | h2)
        · exact Or.inl (Nat.mod_eq_zero_of_dvd h1)
        · right
          have hz : (m + h) % p = 0 := Nat.mod_eq_zero_of_dvd h2
          rw [Nat.add_mod] at hz
          have hm_lt : m % p < p := Nat.mod_lt m hp_pr.pos
          have hh_lt : h % p < p := Nat.mod_lt h hp_pr.pos
          have hh_ne : h % p ≠ 0 := fun h' => hp_nd_h (Nat.dvd_of_mod_eq_zero h')
          dsimp only [r2]
          by_cases hm0 : m % p = 0
          · rw [hm0, zero_add, Nat.mod_eq_of_lt hh_lt] at hz; exact absurd hz hh_ne
          · have hm_lt : m % p < p := Nat.mod_lt m hp_pr.pos
            have heq : m % p = p - h % p := by
              have hzm : (m % p + h % p) % p = 0 := hz
              by_cases hsum : m % p + h % p < p
              · rw [Nat.mod_eq_of_lt hsum] at hzm; omega
              · have hsub : m % p + h % p - p < p := by omega
                have := Nat.mod_eq_sub_mod (show p ≤ m % p + h % p by omega)
                rw [this, Nat.mod_eq_of_lt hsub] at hzm; omega
            rw [heq, Nat.mod_eq_of_lt (show p - h % p < p by omega)]
      · rintro (h1 | h2)
        · exact Or.inl (Nat.dvd_of_mod_eq_zero h1)
        · right
          have hh_lt : h % p < p := Nat.mod_lt h hp_pr.pos
          have hh_ne : h % p ≠ 0 := fun h' => hp_nd_h (Nat.dvd_of_mod_eq_zero h')
          dsimp only [r2] at h2
          rw [Nat.mod_eq_of_lt (show p - h % p < p by omega)] at h2
          apply Nat.dvd_of_mod_eq_zero
          rw [Nat.add_mod, h2, show p - h % p + h % p = p by omega, Nat.mod_self]
    let crtFn : ℕ × ℕ → ℕ := fun ab => (Nat.chineseRemainder hcop_pq.symm ab.1 ab.2).val
    let R' := (R ×ˢ ({0, r2} : Finset ℕ)).image crtFn
    have hq_eq : Nat.lcm d e * ∏ q ∈ insert p s, q = qs * p := by
      rw [Finset.prod_insert hps]; dsimp only [qs]; ring
    have hcrt_lt : ∀ ab ∈ R ×ˢ ({0, r2} : Finset ℕ), crtFn ab < qs * p := by
      intro ab _
      exact Nat.chineseRemainder_lt_mul hcop_pq.symm ab.1 ab.2 (Nat.ne_of_gt hqs_pos) hp_pr.ne_zero
    have hcrt_mod_qs : ∀ ab : ℕ × ℕ, crtFn ab % qs = ab.1 % qs := fun ab =>
      (Nat.chineseRemainder hcop_pq.symm ab.1 ab.2).property.1
    have hcrt_mod_p : ∀ ab : ℕ × ℕ, crtFn ab % p = ab.2 % p := fun ab =>
      (Nat.chineseRemainder hcop_pq.symm ab.1 ab.2).property.2
    have hinj : Set.InjOn crtFn ((R ×ˢ ({0, r2} : Finset ℕ) : Finset _) : Set _) := by
      intro x hx y hy hxy
      have h1 : x.1 % qs = y.1 % qs := by rw [← hcrt_mod_qs x, ← hcrt_mod_qs y, hxy]
      have h2 : x.2 % p = y.2 % p := by rw [← hcrt_mod_p x, ← hcrt_mod_p y, hxy]
      have hx1 : x.1 < qs := hRlt x.1 (mem_product.mp hx).1
      have hy1 : y.1 < qs := hRlt y.1 (mem_product.mp hy).1
      have hx2 : x.2 < p := by
        rcases mem_insert.mp (mem_product.mp hx).2 with h' | h'
        · rw [h']; exact hp_pr.pos
        · rw [mem_singleton.mp h']; exact hr2_lt
      have hy2 : y.2 < p := by
        rcases mem_insert.mp (mem_product.mp hy).2 with h' | h'
        · rw [h']; exact hp_pr.pos
        · rw [mem_singleton.mp h']; exact hr2_lt
      rw [Nat.mod_eq_of_lt hx1, Nat.mod_eq_of_lt hy1] at h1
      rw [Nat.mod_eq_of_lt hx2, Nat.mod_eq_of_lt hy2] at h2
      exact Prod.ext h1 h2
    refine ⟨R', ?_, ?_, ?_⟩
    · rw [card_image_of_injOn hinj, card_product, hRcard,
        Finset.card_pair hr2_ne0.symm, Finset.card_insert_of_notMem hps, pow_succ]
    · intro r hr; rcases mem_image.mp hr with ⟨ab, hab, rfl⟩
      rw [hq_eq]; exact hcrt_lt ab hab
    · intro m
      rw [hq_eq, Finset.prod_insert hps]
      have hcop_ps : Nat.Coprime p (∏ q ∈ s, q) :=
        Nat.Coprime.prod_right fun q hq =>
          (Nat.coprime_primes hp_pr (hs_prop q hq).1).mpr (fun heq => hps (heq ▸ hq))
      have hdvd_iff : p * (∏ q ∈ s, q) ∣ m * (m + h) ↔ p ∣ m * (m + h) ∧ (∏ q ∈ s, q) ∣ m * (m + h) :=
        ⟨fun hd => ⟨dvd_of_mul_right_dvd hd, dvd_of_mul_left_dvd hd⟩,
         fun ⟨h1, h2⟩ => hcop_ps.mul_dvd_of_dvd_of_dvd h1 h2⟩
      rw [hdvd_iff]
      constructor
      · rintro ⟨hmd, hme, hmp, hms⟩
        have hr1 : m % qs ∈ R := (hRiff m).mp ⟨hmd, hme, hms⟩
        have hr2 : m % p ∈ ({0, r2} : Finset ℕ) := by
          rcases (hmod_p_iff m).mp hmp with h' | h' <;> simp [h']
        refine mem_image.mpr ⟨(m % qs, m % p), mem_product.mpr ⟨hr1, hr2⟩, ?_⟩
        have hlt1 : crtFn (m % qs, m % p) < qs * p := hcrt_lt _ (mem_product.mpr ⟨hr1, hr2⟩)
        have hlt2 : m % (qs * p) < qs * p := Nat.mod_lt m (Nat.mul_pos hqs_pos hp_pr.pos)
        have hm_qs : crtFn (m % qs, m % p) % qs = m % qs := by rw [hcrt_mod_qs, Nat.mod_mod]
        have hm_p : crtFn (m % qs, m % p) % p = m % p := by rw [hcrt_mod_p, Nat.mod_mod]
        have hm_eq1 : (m % (qs * p)) % qs = m % qs := Nat.mod_mod_of_dvd m (dvd_mul_right qs p)
        have hm_eq2 : (m % (qs * p)) % p = m % p := Nat.mod_mod_of_dvd m (dvd_mul_left p qs)
        have h1_mod : crtFn (m % qs, m % p) ≡ m % (qs * p) [MOD qs] := by
          change crtFn (m % qs, m % p) % qs = m % (qs * p) % qs; exact hm_qs.trans hm_eq1.symm
        have h2_mod : crtFn (m % qs, m % p) ≡ m % (qs * p) [MOD p] := by
          change crtFn (m % qs, m % p) % p = m % (qs * p) % p; exact hm_p.trans hm_eq2.symm
        have hmod_eq : crtFn (m % qs, m % p) ≡ m % (qs * p) [MOD qs * p] :=
          Nat.modEq_and_modEq_iff_modEq_mul hcop_pq.symm |>.mp ⟨h1_mod, h2_mod⟩
        change crtFn (m % qs, m % p) % (qs * p) = m % (qs * p) % (qs * p) at hmod_eq
        rwa [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hmod_eq
      · intro hmem
        rcases mem_image.mp hmem with ⟨ab, hab, heq⟩
        have hab1 : ab.1 ∈ R := (mem_product.mp hab).1
        have hab2 : ab.2 ∈ ({0, r2} : Finset ℕ) := (mem_product.mp hab).2
        have h1 : m % qs = ab.1 := by
          have := Nat.mod_mod_of_dvd m (dvd_mul_right qs p)
          rw [← this, ← heq, hcrt_mod_qs, Nat.mod_eq_of_lt (hRlt ab.1 hab1)]
        have h2 : m % p = ab.2 := by
          have hlt2 : ab.2 < p := by
            rcases mem_insert.mp hab2 with h' | h'
            · rw [h']; exact hp_pr.pos
            · rw [mem_singleton.mp h']; exact hr2_lt
          have := Nat.mod_mod_of_dvd m (dvd_mul_left p qs)
          rw [← this, ← heq, hcrt_mod_p, Nat.mod_eq_of_lt hlt2]
        have ⟨hmd, hme, hms⟩ := (hRiff m).mpr (h1 ▸ hab1)
        have hmp : p ∣ m * (m + h) := (hmod_p_iff m).mpr (by
          rw [h2]; rcases mem_insert.mp hab2 with h' | h'
          · exact Or.inl h'
          · exact Or.inr (mem_singleton.mp h'))
        exact ⟨hmd, hme, hmp, hms⟩

private lemma selberg_pair_bound (x D z d e h : ℕ)
    (hD : 1 ≤ D) (hd : 1 ≤ d) (he : 1 ≤ e) (hh : 1 ≤ h)
    (hg : Nat.gcd d e ∣ h) :
    let P := (primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h)
    let subD := P.powerset.filter (fun s => ∏ p ∈ s, p ≤ D)
    let hh_fn : Finset ℕ → ℝ := fun s => ∏ p ∈ s, ((p : ℝ) - 2) / 2
    let G := ∑ c ∈ subD, 1 / hh_fn c
    (((Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h ∧
        ∀ p ∈ P, ¬ p ∣ m * (m + h))).card : ℝ) ≤
      ((x : ℝ) / (Nat.lcm d e : ℝ)) / G + ((D : ℝ) * (Real.log (D : ℝ) + 1)) ^ 2 := by
  intro P subD hh_fn G
  have hP : ∀ p ∈ P, p.Prime ∧ 3 ≤ p := fun p hp =>
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.1⟩
  have hP_nd : ∀ p ∈ P, p.Prime ∧ 3 ≤ p ∧ ¬ p ∣ d * e * h := fun p hp =>
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2, (mem_filter.mp hp).2.1, (mem_filter.mp hp).2.2⟩
  let g_fn : Finset ℕ → ℝ := fun s => ∏ p ∈ s, (2 : ℝ) / (p : ℝ)
  obtain ⟨hG_pos, lam, hlam_empty, hlam_abs, hquad⟩ := selberg_weights_props P hP D hD
  let I := (Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h)
  let S := I.filter (fun m => ∀ p ∈ P, ¬ p ∣ m * (m + h))
  have hsift_eq : S.card = ((Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h ∧
      ∀ p ∈ P, ¬ p ∣ m * (m + h))).card := by
    congr 1; ext m; simp only [S, I, mem_filter]; tauto
  rw [← hsift_eq]
  -- Pointwise Selberg majorant
  let divSet : ℕ → Finset (Finset ℕ) := fun m => subD.filter (fun s => (∏ p ∈ s, p) ∣ m * (m + h))
  have hpt : ∀ m ∈ S, (1 : ℝ) ≤ (∑ s ∈ divSet m, lam s) ^ 2 := by
    intro m hm
    have hnd : ∀ p ∈ P, ¬ p ∣ m * (m + h) := (mem_filter.mp hm).2
    have hdiv_eq : divSet m = {∅} := by
      ext s; simp only [divSet, mem_filter, mem_singleton]
      constructor
      · intro ⟨hs, hdvd⟩
        by_contra hne
        obtain ⟨p, hp⟩ := Finset.nonempty_iff_ne_empty.mpr hne
        exact hnd p (mem_powerset.mp (mem_filter.mp hs).1 hp)
          (dvd_trans (Finset.dvd_prod_of_mem id hp) hdvd)
      · rintro rfl
        exact ⟨mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _), by simpa using hD⟩, by simp⟩
    rw [hdiv_eq, sum_singleton, hlam_empty]; norm_num
  have hsum_le : (S.card : ℝ) ≤ ∑ m ∈ I, (∑ s ∈ divSet m, lam s) ^ 2 := by
    calc (S.card : ℝ) = ∑ _m ∈ S, (1 : ℝ) := by simp
      _ ≤ ∑ m ∈ S, (∑ s ∈ divSet m, lam s) ^ 2 := sum_le_sum hpt
      _ ≤ ∑ m ∈ I, (∑ s ∈ divSet m, lam s) ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => sq_nonneg _)
  -- Expand square and swap summation
  have hexpand : ∑ m ∈ I, (∑ s ∈ divSet m, lam s) ^ 2 =
      ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, lam s₁ * lam s₂ *
        ((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) := by
    have h1 : ∀ m ∈ I, (∑ s ∈ divSet m, lam s) ^ 2 =
        ∑ s₁ ∈ subD, ∑ s₂ ∈ subD,
          if (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h) then lam s₁ * lam s₂ else 0 := by
      intro m _
      rw [sq, Finset.sum_mul_sum]
      dsimp only [divSet]
      rw [Finset.sum_filter]
      refine Finset.sum_congr rfl fun s₁ (hs₁ : s₁ ∈ subD) => ?_
      have hpull : (if (∏ p ∈ s₁, p) ∣ m * (m + h) then ∑ s₂ ∈ subD.filter (fun s => (∏ p ∈ s, p) ∣ m * (m + h)), lam s₁ * lam s₂ else 0) =
          ∑ s₂ ∈ subD, if (∏ p ∈ s₁, p) ∣ m * (m + h) ∧ (∏ p ∈ s₂, p) ∣ m * (m + h) then lam s₁ * lam s₂ else 0 := by
        by_cases h1 : (∏ p ∈ s₁, p) ∣ m * (m + h)
        · simp only [h1, ite_true, true_and, Finset.sum_filter]
        · simp [h1]
      rw [hpull]
      refine Finset.sum_congr rfl fun s₂ (hs₂ : s₂ ∈ subD) => ?_
      have hiff : ((∏ p ∈ s₁, p) ∣ m * (m + h) ∧ (∏ p ∈ s₂, p) ∣ m * (m + h)) ↔
          (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h) := by
        constructor
        · rintro ⟨hd1, hd2⟩
          refine prod_dvd_of_pairwise_coprime (s₁ ∪ s₂) id (m * (m + h)) ?_ ?_
          · intro p hp q hq hpq
            have hpP : p ∈ P := by
              rcases mem_union.mp hp with h' | h'
              · exact mem_powerset.mp (mem_filter.mp hs₁).1 h'
              · exact mem_powerset.mp (mem_filter.mp hs₂).1 h'
            have hqP : q ∈ P := by
              rcases mem_union.mp hq with h' | h'
              · exact mem_powerset.mp (mem_filter.mp hs₁).1 h'
              · exact mem_powerset.mp (mem_filter.mp hs₂).1 h'
            exact (Nat.coprime_primes (hP p hpP).1 (hP q hqP).1).mpr hpq
          · intro p hp
            rcases mem_union.mp hp with h' | h'
            · exact dvd_trans (Finset.dvd_prod_of_mem id h') hd1
            · exact dvd_trans (Finset.dvd_prod_of_mem id h') hd2
        · intro hd
          exact ⟨dvd_trans (Finset.prod_dvd_prod_of_subset s₁ (s₁ ∪ s₂) id subset_union_left) hd,
            dvd_trans (Finset.prod_dvd_prod_of_subset s₂ (s₁ ∪ s₂) id subset_union_right) hd⟩
      by_cases h1 : (∏ p ∈ s₁, p) ∣ m * (m + h)
      · by_cases h2 : (∏ p ∈ s₂, p) ∣ m * (m + h)
        · simp [h1, h2, hiff.mp ⟨h1, h2⟩]
        · have hn : ¬ (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h) := fun h' => h2 (hiff.mpr h').2
          simp [h1, h2, hn]
      · have hn : ¬ (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h) := fun h' => h1 (hiff.mpr h').1
        simp [h1, hn]
    rw [Finset.sum_congr rfl h1, Finset.sum_comm]
    refine sum_congr rfl fun s₁ _ => ?_
    rw [Finset.sum_comm]
    refine sum_congr rfl fun s₂ _ => ?_
    rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, nsmul_eq_mul, mul_comm]
  -- Apply CRT estimate to each term
  have hcrt_err : ∀ s₁ ∈ subD, ∀ s₂ ∈ subD,
      |((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) -
        ((x : ℝ) / (Nat.lcm d e : ℝ)) * g_fn (s₁ ∪ s₂)| ≤ (2 : ℝ) ^ (s₁ ∪ s₂).card := by
    intro s₁ hs₁ s₂ hs₂
    let u := s₁ ∪ s₂
    have huP : u ⊆ P := Finset.union_subset (mem_powerset.mp (mem_filter.mp hs₁).1)
      (mem_powerset.mp (mem_filter.mp hs₂).1)
    obtain ⟨R, hRcard, hRlt, hRiff⟩ := crt_residues_pair d e h hd he hh hg u (fun p hp => hP_nd p (huP hp))
    let q := Nat.lcm d e * ∏ p ∈ u, p
    have hq_pos : 0 < q := Nat.mul_pos (Nat.lcm_pos hd he) (prod_pos fun p hp => (hP p (huP hp)).1.pos)
    have hfilt_eq : I.filter (fun m => (∏ p ∈ u, p) ∣ m * (m + h)) =
        R.biUnion (fun r => (Ioc x (2 * x)).filter (fun m => m % q = r)) := by
      ext m; simp only [I, mem_filter, mem_biUnion]
      constructor
      · rintro ⟨⟨hm, hmd, hme⟩, hmu⟩
        exact ⟨m % q, (hRiff m).mp ⟨hmd, hme, hmu⟩, hm, rfl⟩
      · rintro ⟨r, hr, hm, hmr⟩
        have ⟨hmd, hme, hmu⟩ := (hRiff m).mpr (hmr.symm ▸ hr)
        exact ⟨⟨hm, hmd, hme⟩, hmu⟩
    have hdisj : (R : Set ℕ).PairwiseDisjoint (fun r => (Ioc x (2 * x)).filter (fun m => m % q = r)) := by
      intro r₁ _ r₂ _ hne
      change Disjoint _ _; rw [Finset.disjoint_left]; intro m h1 h2
      exact hne ((mem_filter.mp h1).2.symm.trans (mem_filter.mp h2).2)
    have hcard_sum : ((I.filter (fun m => (∏ p ∈ u, p) ∣ m * (m + h))).card : ℝ) =
        ∑ r ∈ R, (((Ioc x (2 * x)).filter (fun m => m % q = r)).card : ℝ) := by
      rw [hfilt_eq, Finset.card_biUnion hdisj, Nat.cast_sum]
    have hmain_eq : ((x : ℝ) / (Nat.lcm d e : ℝ)) * g_fn u =
        ∑ _r ∈ R, ((x : ℝ) / (q : ℝ)) := by
      rw [Finset.sum_const, nsmul_eq_mul, hRcard]
      dsimp only [g_fn, q]
      push_cast
      rw [Finset.prod_div_distrib, Finset.prod_const, ← Nat.cast_prod]
      have hlcm_ne : (Nat.lcm d e : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lcm_pos hd he))
      have hp_ne : (∏ p ∈ u, (p : ℝ)) ≠ 0 := prod_ne_zero_iff.mpr fun p hp =>
        Nat.cast_ne_zero.mpr (hP p (huP hp)).1.ne_zero
      field_simp [hlcm_ne, hp_ne]
    rw [hcard_sum, hmain_eq, ← Finset.sum_sub_distrib]
    calc |∑ r ∈ R, ((((Ioc x (2 * x)).filter (fun m => m % q = r)).card : ℝ) - (x : ℝ) / (q : ℝ))|
        ≤ ∑ r ∈ R, |(((Ioc x (2 * x)).filter (fun m => m % q = r)).card : ℝ) - (x : ℝ) / (q : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _r ∈ R, (1 : ℝ) := by
          refine sum_le_sum fun r hr => ?_
          have h := card_congr_Ioc_sub_le x q r hq_pos
          rwa [Nat.mod_eq_of_lt (hRlt r hr)] at h
      _ = (2 : ℝ) ^ u.card := by simp [hRcard]
  -- Combine main term + error term
  have hmain_err :
      ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, lam s₁ * lam s₂ *
        ((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) ≤
      ((x : ℝ) / (Nat.lcm d e : ℝ)) / G + (∑ s ∈ subD, (2 : ℝ) ^ s.card) ^ 2 := by
    have hsplit : ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, lam s₁ * lam s₂ *
          ((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) -
        ((x : ℝ) / (Nat.lcm d e : ℝ)) / G =
        ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, lam s₁ * lam s₂ *
          (((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) -
            ((x : ℝ) / (Nat.lcm d e : ℝ)) * g_fn (s₁ ∪ s₂)) := by
      have hq : ((x : ℝ) / (Nat.lcm d e : ℝ)) / G =
          ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, lam s₁ * lam s₂ *
            (((x : ℝ) / (Nat.lcm d e : ℝ)) * g_fn (s₁ ∪ s₂)) := by
        rw [show ((x : ℝ) / (Nat.lcm d e : ℝ)) / G = ((x : ℝ) / (Nat.lcm d e : ℝ)) * (1 / G) by ring,
          ← hquad, Finset.mul_sum]
        refine sum_congr rfl fun s₁ _ => ?_
        rw [Finset.mul_sum]
        refine sum_congr rfl fun s₂ _ => by ring
      rw [hq, ← Finset.sum_sub_distrib]
      refine sum_congr rfl fun s₁ _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine sum_congr rfl fun s₂ _ => by ring
    have herr_le : ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, lam s₁ * lam s₂ *
          (((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) -
            ((x : ℝ) / (Nat.lcm d e : ℝ)) * g_fn (s₁ ∪ s₂)) ≤
        (∑ s ∈ subD, (2 : ℝ) ^ s.card) ^ 2 := by
      calc _ ≤ ∑ s₁ ∈ subD, ∑ s₂ ∈ subD,
            |lam s₁ * lam s₂ *
              (((I.filter (fun m => (∏ p ∈ s₁ ∪ s₂, p) ∣ m * (m + h))).card : ℝ) -
                ((x : ℝ) / (Nat.lcm d e : ℝ)) * g_fn (s₁ ∪ s₂))| :=
            sum_le_sum fun s₁ _ => sum_le_sum fun s₂ _ => le_abs_self _
        _ ≤ ∑ s₁ ∈ subD, ∑ s₂ ∈ subD, (2 : ℝ) ^ s₁.card * (2 : ℝ) ^ s₂.card := by
            refine sum_le_sum fun s₁ hs₁ => sum_le_sum fun s₂ hs₂ => ?_
            rw [abs_mul, abs_mul]
            have h1 := hlam_abs s₁ hs₁
            have h2 := hlam_abs s₂ hs₂
            have h3 := hcrt_err s₁ hs₁ s₂ hs₂
            have h2u : (2 : ℝ) ^ (s₁ ∪ s₂).card ≤ (2 : ℝ) ^ s₁.card * (2 : ℝ) ^ s₂.card := by
              rw [← pow_add]
              exact pow_le_pow_right₀ (by norm_num) (Finset.card_union_le s₁ s₂)
            have hlam_prod : |lam s₁| * |lam s₂| ≤ 1 := by
              nlinarith [abs_nonneg (lam s₁), abs_nonneg (lam s₂)]
            calc |lam s₁| * |lam s₂| * |_ - _|
                ≤ 1 * (2 : ℝ) ^ (s₁ ∪ s₂).card := by
                  exact mul_le_mul hlam_prod h3 (abs_nonneg _) (by positivity)
              _ ≤ (2 : ℝ) ^ s₁.card * (2 : ℝ) ^ s₂.card := by linarith
        _ = (∑ s ∈ subD, (2 : ℝ) ^ s.card) ^ 2 := by rw [sq, Finset.sum_mul_sum]
    linarith
  have hsubD_le : ∑ s ∈ subD, (2 : ℝ) ^ s.card ≤ (D : ℝ) * (Real.log (D : ℝ) + 1) := by
    refine le_trans ?_ (sum_two_pow_omega_le D hD)
    let f : Finset ℕ → ℕ := fun s => ∏ p ∈ s, p
    have hmem : ∀ s ∈ subD, f s ∈ Icc 1 D := fun s hs =>
      mem_Icc.mpr ⟨prod_pos fun p hp => (hP p (mem_powerset.mp (mem_filter.mp hs).1 hp)).1.pos,
        (mem_filter.mp hs).2⟩
    have hpf : ∀ s ∈ subD, (f s).primeFactors = s := by
      intro s hs
      have hsP := mem_powerset.mp (mem_filter.mp hs).1
      ext p; constructor
      · intro hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finset_prod_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
        exact ((Nat.prime_dvd_prime_iff_eq hpr (hP q (hsP hq)).1).mp hpq) ▸ hq
      · intro hp
        have hpr := (hP p (hsP hp)).1
        exact hpr.mem_primeFactors (Finset.dvd_prod_of_mem id hp)
          (Nat.ne_of_gt (prod_pos fun q hq => (hP q (hsP hq)).1.pos))
    have hinj : Set.InjOn f (subD : Set (Finset ℕ)) := fun s₁ hs₁ s₂ hs₂ heq => by
      rw [← hpf s₁ hs₁, ← hpf s₂ hs₂, heq]
    calc ∑ s ∈ subD, (2 : ℝ) ^ s.card
        = ∑ s ∈ subD, (2 : ℝ) ^ (f s).primeFactors.card :=
          sum_congr rfl fun s hs => by rw [hpf s hs]
      _ = ∑ u ∈ subD.image f, (2 : ℝ) ^ u.primeFactors.card := by rw [Finset.sum_image hinj]
      _ ≤ ∑ u ∈ Icc 1 D, (2 : ℝ) ^ u.primeFactors.card :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun u hu => by
            rcases mem_image.mp hu with ⟨s, hs, rfl⟩; exact hmem s hs) (fun _ _ _ => by positivity)
  have hsq_le : (∑ s ∈ subD, (2 : ℝ) ^ s.card) ^ 2 ≤ ((D : ℝ) * (Real.log (D : ℝ) + 1)) ^ 2 :=
    pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hsubD_le 2
  linarith

private lemma G_lower_bound (D z M q : ℕ) (hM : 1 ≤ M) (hMD : M ≤ D) (hMz : M ≤ z)
    (hq : 1 ≤ q) (h2q : 2 ∣ q) :
    let P := (primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ q)
    let subD := P.powerset.filter (fun s => ∏ p ∈ s, p ≤ D)
    let hh_fn : Finset ℕ → ℝ := fun s => ∏ p ∈ s, ((p : ℝ) - 2) / 2
    (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log ((M.sqrt + 1 : ℕ) : ℝ)) ^ 2 ≤
      ∑ c ∈ subD, 1 / hh_fn c := by
  intro P subD hh_fn
  let K := M.sqrt
  have hK : 1 ≤ K := Nat.sqrt_pos.mpr (by omega)
  have hK_sq : K * K ≤ M := Nat.sqrt_le M
  let S0 := (Icc 1 K).filter (fun a => Nat.Coprime a q)
  have h1 := sum_inv_coprime_ge K q hK hq
  have hsq : (((Nat.totient q : ℝ) / (q : ℝ)) * Real.log ((K + 1 : ℕ) : ℝ)) ^ 2 ≤
      (∑ a ∈ S0, (1 : ℝ) / (a : ℝ)) ^ 2 := by
    have hl_nn : 0 ≤ ((Nat.totient q : ℝ) / (q : ℝ)) * Real.log ((K + 1 : ℕ) : ℝ) :=
      mul_nonneg (by positivity) (Real.log_nonneg (by exact_mod_cast (show 1 ≤ K + 1 by omega)))
    exact pow_le_pow_left₀ hl_nn h1 2
  refine le_trans hsq ?_
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  let rad : ℕ × ℕ → Finset ℕ := fun ab => (ab.1 * ab.2).primeFactors
  have hrad_mem : ∀ ab ∈ S0 ×ˢ S0, rad ab ∈ subD := by
    intro ab hab
    have ha := mem_filter.mp (mem_product.mp hab).1
    have hb := mem_filter.mp (mem_product.mp hab).2
    have ha_pos : 0 < ab.1 := (mem_Icc.mp ha.1).1
    have hb_pos : 0 < ab.2 := (mem_Icc.mp hb.1).1
    have hprod_le : ab.1 * ab.2 ≤ M := le_trans (Nat.mul_le_mul (mem_Icc.mp ha.1).2 (mem_Icc.mp hb.1).2) hK_sq
    refine mem_filter.mpr ⟨mem_powerset.mpr ?_, ?_⟩
    · intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      have hpd := Nat.dvd_of_mem_primeFactors hp
      have hp_nd : ¬ p ∣ q := by
        intro hd
        rcases hpr.dvd_mul.mp hpd with hpa | hpb
        · exact hpr.not_dvd_one (ha.2.gcd_eq_one ▸ Nat.dvd_gcd hpa hd)
        · exact hpr.not_dvd_one (hb.2.gcd_eq_one ▸ Nat.dvd_gcd hpb hd)
      have hp3 : 3 ≤ p := by
        have hp2 := hpr.two_le; by_contra hlt; have hp_eq : p = 2 := by omega
        exact hp_nd (hp_eq ▸ h2q)
      have hp_le : p ≤ z := by
        rcases hpr.dvd_mul.mp hpd with hpa | hpb
        · exact le_trans (Nat.le_of_dvd ha_pos hpa) (le_trans (mem_Icc.mp ha.1).2 (le_trans (Nat.sqrt_le_self M) hMz))
        · exact le_trans (Nat.le_of_dvd hb_pos hpb) (le_trans (mem_Icc.mp hb.1).2 (le_trans (Nat.sqrt_le_self M) hMz))
      exact mem_filter.mpr ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, hp_le⟩, hpr⟩, hp3, hp_nd⟩
    · exact le_trans (Nat.le_of_dvd (Nat.mul_pos ha_pos hb_pos) (Nat.prod_primeFactors_dvd (ab.1 * ab.2)))
        (le_trans hprod_le hMD)
  have hfiber : ∑ ab ∈ S0 ×ˢ S0, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) =
      ∑ c ∈ subD, ∑ ab ∈ (S0 ×ˢ S0).filter (fun ab => rad ab = c),
        (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
    rw [← Finset.sum_fiberwise_of_maps_to hrad_mem]
  have hterm : ∀ c ∈ subD,
      ∑ ab ∈ (S0 ×ˢ S0).filter (fun ab => rad ab = c), (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) ≤
        1 / hh_fn c := by
    intro c hc
    have hcP : c ⊆ P := mem_powerset.mp (mem_filter.mp hc).1
    have h1_term : ∀ p ∈ c,
        ∑ e ∈ (range (M + 1) ×ˢ range (M + 1)).filter (fun e => 1 ≤ e.1 + e.2),
          (1 : ℝ) / ((p : ℝ) ^ (e.1 + e.2)) ≤ 2 / ((p : ℝ) - 2) := by
      intro p hp
      have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp (hcP hp)).2.1
      have hgeom : ∑ k ∈ range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ k ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        have hr1 : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
        rw [geom_sum_eq (ne_of_lt hr1)]
        have hneg : (((1 : ℝ) / (p : ℝ)) ^ (M + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
            (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
          rw [← neg_div_neg_eq]; congr 1 <;> ring
        rw [hneg, div_eq_mul_inv]
        calc (1 - ((1 : ℝ) / (p : ℝ)) ^ (M + 1)) * (1 - (1 : ℝ) / (p : ℝ))⁻¹
            ≤ 1 * (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
              have : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by linarith
              have : (0 : ℝ) ≤ ((1 : ℝ) / (p : ℝ)) ^ (M + 1) := by positivity
              gcongr; linarith
          _ = (1 - (1 : ℝ) / (p : ℝ))⁻¹ := one_mul _
      have hsq_eq : ∑ e ∈ (range (M + 1) ×ˢ range (M + 1)).filter (fun e => 1 ≤ e.1 + e.2),
            (1 : ℝ) / ((p : ℝ) ^ (e.1 + e.2)) =
          (∑ k ∈ range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ k) ^ 2 - 1 := by
        have h0 : ((0, 0) : ℕ × ℕ) ∈ range (M + 1) ×ˢ range (M + 1) := by simp
        have hpart : range (M + 1) ×ˢ range (M + 1) =
            insert (0, 0) ((range (M + 1) ×ˢ range (M + 1)).filter (fun e => 1 ≤ e.1 + e.2)) := by
          ext ⟨a, b⟩; simp only [mem_product, mem_range, mem_insert, mem_filter, Prod.mk.injEq]; omega
        have hfull : (∑ k ∈ range (M + 1), ((1 : ℝ) / (p : ℝ)) ^ k) ^ 2 =
            ∑ e ∈ range (M + 1) ×ˢ range (M + 1), (1 : ℝ) / ((p : ℝ) ^ (e.1 + e.2)) := by
          rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
          refine sum_congr rfl fun e _ => by rw [pow_add, one_div_pow, one_div_pow, one_div_mul_one_div]
        have hnot0 : ((0, 0) : ℕ × ℕ) ∉ (range (M + 1) ×ˢ range (M + 1)).filter (fun e => 1 ≤ e.1 + e.2) := by
          simp
        conv_rhs => rw [hfull, hpart, Finset.sum_insert hnot0]
        simp only [add_zero, pow_zero, div_one]; ring
      have hinv_sq : ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 2 - 1 ≤ 2 / ((p : ℝ) - 2) := by
        have h1 : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
        rw [h1]
        have h2 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [h2, div_le_div_iff₀ (pow_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith) 2) (by linarith)]
        nlinarith
      rw [hsq_eq]
      exact le_trans (sub_le_sub_right (pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hgeom 2) 1) hinv_sq
    let E := (range (M + 1) ×ˢ range (M + 1)).filter (fun e => 1 ≤ e.1 + e.2)
    have hprod_bound : ∏ p ∈ c, ∑ e ∈ E, (1 : ℝ) / ((p : ℝ) ^ (e.1 + e.2)) ≤ 1 / hh_fn c := by
      dsimp only [hh_fn]; rw [one_div, ← Finset.prod_inv_distrib]
      calc ∏ p ∈ c, ∑ e ∈ E, (1 : ℝ) / ((p : ℝ) ^ (e.1 + e.2))
          ≤ ∏ p ∈ c, (2 / ((p : ℝ) - 2)) :=
            prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) h1_term
        _ = ∏ p ∈ c, (((p : ℝ) - 2) / 2)⁻¹ := prod_congr rfl fun p _ => by rw [inv_div]
    refine le_trans ?_ hprod_bound
    rw [Finset.prod_sum]
    let Φ : ℕ × ℕ → ∀ p ∈ c, ℕ × ℕ := fun ab p _ => (ab.1.factorization p, ab.2.factorization p)
    let F := (S0 ×ˢ S0).filter (fun ab => rad ab = c)
    have hΦ_mem : ∀ ab ∈ F, Φ ab ∈ c.pi (fun _ => E) := by
      intro ab hab; rw [mem_pi]; intro p hp
      have ha_pos : 0 < ab.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).1).1).1
      have hb_pos : 0 < ab.2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).2).1).1
      have ha_le : ab.1 ≤ M := le_trans (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).1).1).2 (Nat.sqrt_le_self M)
      have hb_le : ab.2 ≤ M := le_trans (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).2).1).2 (Nat.sqrt_le_self M)
      have hpr := (mem_filter.mp (mem_filter.mp (hcP hp)).1).2
      have hfa : ab.1.factorization p < M + 1 := lt_of_lt_of_le Nat.lt_two_pow_self
        (le_trans (Nat.pow_le_pow_left hpr.two_le _) (le_trans (Nat.le_of_dvd ha_pos (Nat.ordProj_dvd _ _)) (le_trans ha_le (Nat.le_succ M))))
      have hfb : ab.2.factorization p < M + 1 := lt_of_lt_of_le Nat.lt_two_pow_self
        (le_trans (Nat.pow_le_pow_left hpr.two_le _) (le_trans (Nat.le_of_dvd hb_pos (Nat.ordProj_dvd _ _)) (le_trans hb_le (Nat.le_succ M))))
      have hsum_pos : 1 ≤ ab.1.factorization p + ab.2.factorization p := by
        have hp_rad : p ∈ (ab.1 * ab.2).primeFactors := by rwa [show (ab.1 * ab.2).primeFactors = c from (mem_filter.mp hab).2]
        have hpos := hpr.factorization_pos_of_dvd (Nat.mul_ne_zero (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt hb_pos))
          (Nat.dvd_of_mem_primeFactors hp_rad)
        rw [Nat.factorization_mul (Nat.ne_of_gt ha_pos) (Nat.ne_of_gt hb_pos), Finsupp.add_apply] at hpos
        omega
      exact mem_filter.mpr ⟨mem_product.mpr ⟨mem_range.mpr hfa, mem_range.mpr hfb⟩, hsum_pos⟩
    have hΦ_inj : Set.InjOn Φ (F : Set (ℕ × ℕ)) := by
      intro x hx y hy hxy
      have h1_pos : x.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).1).1).1
      have h2_pos : x.2 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hx).1).2).1).1
      have h3_pos : y.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).1).1).1
      have h4_pos : y.2 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hy).1).2).1).1
      have hrx : (x.1 * x.2).primeFactors = c := (mem_filter.mp hx).2
      have hry : (y.1 * y.2).primeFactors = c := (mem_filter.mp hy).2
      have hfa : x.1.factorization = y.1.factorization := by
        ext p; by_cases hp : p ∈ c
        · exact congrArg Prod.fst (congrFun (congrFun hxy p) hp)
        · have hx0 : x.1.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
            rw [Nat.support_factorization]; intro h'; exact hp (hrx ▸ (Nat.prime_of_mem_primeFactors h').mem_primeFactors
              (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h') _) (Nat.mul_ne_zero h1_pos h2_pos)))
          have hy0 : y.1.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
            rw [Nat.support_factorization]; intro h'; exact hp (hry ▸ (Nat.prime_of_mem_primeFactors h').mem_primeFactors
              (dvd_mul_of_dvd_left (Nat.dvd_of_mem_primeFactors h') _) (Nat.mul_ne_zero h3_pos h4_pos)))
          rw [hx0, hy0]
      have hfb : x.2.factorization = y.2.factorization := by
        ext p; by_cases hp : p ∈ c
        · exact congrArg Prod.snd (congrFun (congrFun hxy p) hp)
        · have hx0 : x.2.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
            rw [Nat.support_factorization]; intro h'; exact hp (hrx ▸ (Nat.prime_of_mem_primeFactors h').mem_primeFactors
              (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h') _) (Nat.mul_ne_zero h1_pos h2_pos)))
          have hy0 : y.2.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
            rw [Nat.support_factorization]; intro h'; exact hp (hry ▸ (Nat.prime_of_mem_primeFactors h').mem_primeFactors
              (dvd_mul_of_dvd_right (Nat.dvd_of_mem_primeFactors h') _) (Nat.mul_ne_zero h3_pos h4_pos)))
          rw [hx0, hy0]
      exact Prod.ext (Nat.factorization_inj h1_pos h3_pos hfa) (Nat.factorization_inj h2_pos h4_pos hfb)
    have hΦ_val : ∀ ab ∈ F,
        ∏ p ∈ c.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((Φ ab p.1 p.2).1 + (Φ ab p.1 p.2).2)) =
          (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ)) := by
      intro ab hab
      have ha0 : ab.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).1).1).1
      have hb0 : ab.2 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp (mem_filter.mp hab).1).2).1).1
      have hrad : (ab.1 * ab.2).primeFactors = c := (mem_filter.mp hab).2
      change ∏ p ∈ c.attach, (1 : ℝ) / ((p.1 : ℝ) ^ (ab.1.factorization p.1 + ab.2.factorization p.1)) = _
      rw [Finset.prod_attach c (fun p => (1 : ℝ) / ((p : ℝ) ^ (ab.1.factorization p + ab.2.factorization p)))]
      simp only [one_div, Finset.prod_inv_distrib]
      congr 1
      have hfac_eq : ∀ p ∈ c, ab.1.factorization p + ab.2.factorization p = (ab.1 * ab.2).factorization p := by
        intro p _; rw [Nat.factorization_mul ha0 hb0, Finsupp.add_apply]
      have hcast : (∏ p ∈ c, (p : ℝ) ^ (ab.1.factorization p + ab.2.factorization p)) =
          ((∏ p ∈ c, p ^ (ab.1 * ab.2).factorization p : ℕ) : ℝ) := by
        rw [Nat.cast_prod]
        refine prod_congr rfl fun p hp => by rw [hfac_eq p hp]; push_cast; rfl
      rw [hcast, ← hrad]; exact_mod_cast (by simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (Nat.mul_ne_zero ha0 hb0))
    calc ∑ ab ∈ F, (1 : ℝ) / ((ab.1 : ℝ) * (ab.2 : ℝ))
        = ∑ ab ∈ F, ∏ p ∈ c.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((Φ ab p.1 p.2).1 + (Φ ab p.1 p.2).2)) :=
          sum_congr rfl fun ab hab => (hΦ_val ab hab).symm
      _ = ∑ g ∈ F.image Φ, ∏ p ∈ c.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((g p.1 p.2).1 + (g p.1 p.2).2)) := by
          rw [Finset.sum_image hΦ_inj]
      _ ≤ ∑ g ∈ c.pi (fun _ => E), ∏ p ∈ c.attach, (1 : ℝ) / ((p.1 : ℝ) ^ ((g p.1 p.2).1 + (g p.1 p.2).2)) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by
            rcases mem_image.mp hg with ⟨ab, hab, rfl⟩; exact hΦ_mem ab hab)
            (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
  have hrew_s : (∑ x ∈ S0 ×ˢ S0, (1 : ℝ) / (x.1 : ℝ) * (1 / (x.2 : ℝ))) = ∑ x ∈ S0 ×ˢ S0, (1 : ℝ) / ((x.1 : ℝ) * (x.2 : ℝ)) := sum_congr rfl fun _ _ => by ring
  rw [hrew_s, hfiber]
  exact sum_le_sum hterm

end Helpers2
/-! ### Part 3: Poisson peak, multinomial smooth sums, Rankin bounds, and bad sets -/

section Helpers3
open scoped Classical

open Finset

private lemma exp_half_lt : Real.exp (1 / 2 : ℝ) < 1.65 := by
  have h1 : Real.exp (1 : ℝ) < 2.72 := by linarith [Real.exp_one_lt_d9]
  have hsq : (Real.exp (1 / 2 : ℝ)) ^ 2 = Real.exp 1 := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 2 : ℝ) := Real.exp_pos _
  nlinarith

private lemma exp_quarter_lt : Real.exp (1 / 4 : ℝ) < 1.3 := by
  have h1 := exp_half_lt
  have hsq : (Real.exp (1 / 4 : ℝ)) ^ 2 = Real.exp (1 / 2 : ℝ) := by
    rw [sq, ← Real.exp_add]; norm_num
  have hpos : 0 < Real.exp (1 / 4 : ℝ) := Real.exp_pos _
  nlinarith

private lemma exp_sub_one_le_two_mul {u : ℝ} (h0 : 0 ≤ u) (h1 : u ≤ 1 / 2) :
    Real.exp u - 1 ≤ 2 * u := by
  have hpos : 0 < 1 - u := by linarith
  have hle : 1 - u ≤ Real.exp (-u) := by linarith [Real.add_one_le_exp (-u)]
  have hexp : Real.exp u ≤ 1 / (1 - u) := by
    rw [le_div_iff₀ hpos]
    have := mul_le_mul_of_nonneg_left hle (Real.exp_pos u).le
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at this
    linarith
  have hrat : 1 / (1 - u) - 1 ≤ 2 * u := by
    rw [sub_le_iff_le_add, div_le_iff₀ hpos]
    nlinarith
  linarith

private lemma poisson_term_le (lam : ℝ) (hlam : 1 ≤ lam) (t : ℕ) :
    lam ^ t / (t.factorial : ℝ) ≤ 6 * Real.exp lam / Real.sqrt lam := by
  have hlam_pos : 0 < lam := by linarith
  have hsqrt_pos : 0 < Real.sqrt lam := Real.sqrt_pos.mpr hlam_pos
  have hle_exp : ∀ k : ℕ, lam ^ k / (k.factorial : ℝ) ≤ Real.exp lam := fun k =>
    Real.pow_div_factorial_le_exp lam hlam_pos.le k
  by_cases hsmall : lam < 4
  · have hsqrt_le : Real.sqrt lam ≤ 2 := by
      have := Real.sq_sqrt hlam_pos.le; nlinarith [Real.sqrt_nonneg lam, hsmall]
    calc lam ^ t / (t.factorial : ℝ)
        ≤ Real.exp lam := hle_exp t
      _ = Real.exp lam * Real.sqrt lam / Real.sqrt lam := by field_simp [hsqrt_pos.ne']
      _ ≤ 6 * Real.exp lam / Real.sqrt lam := by
          apply div_le_div_of_nonneg_right _ hsqrt_pos.le; nlinarith [Real.exp_pos lam, hsqrt_le]
  · push Not at hsmall
    -- Find maximum at m = ⌊lam⌋₊
    let m := ⌊lam⌋₊
    have hm_le : (m : ℝ) ≤ lam := Nat.floor_le hlam_pos.le
    have hlam_lt : lam < (m : ℝ) + 1 := Nat.lt_floor_add_one lam
    have hm_ge4 : 4 ≤ m := Nat.le_floor (by norm_num; linarith)
    have hm_pos : 0 < m := by omega
    have hm_r_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm_pos
    have hmax_le : ∀ k : ℕ, k ≤ m → lam ^ k / (k.factorial : ℝ) ≤ lam ^ m / (m.factorial : ℝ) := by
      intro k hk
      have haux : ∀ d : ℕ, k + d ≤ m → lam ^ k / (k.factorial : ℝ) ≤ lam ^ (k + d) / ((k + d).factorial : ℝ) := by
        intro d; induction d with
        | zero => intro _; simp
        | succ d ih =>
          intro hdm
          have hstep : lam ^ (k + d) / ((k + d).factorial : ℝ) ≤
              lam ^ (k + d + 1) / ((k + d + 1).factorial : ℝ) := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
            have hle : ((k + d + 1 : ℕ) : ℝ) ≤ lam :=
              le_trans (by exact_mod_cast (show k + d + 1 ≤ m by omega)) hm_le
            have hk_pos : (0 : ℝ) < ((k + d + 1 : ℕ) : ℝ) := by positivity
            have hkf_pos : (0 : ℝ) < ((k + d).factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos _)
            rw [div_le_div_iff₀ hkf_pos (mul_pos hk_pos hkf_pos)]
            have : lam ^ (k + d) * ((k + d + 1 : ℕ) : ℝ) ≤ lam ^ (k + d) * lam :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg hlam_pos.le _)
            nlinarith
          exact le_trans (ih (by omega)) hstep
      obtain ⟨d, hd⟩ := Nat.exists_eq_add_of_le hk
      rw [hd]; exact haux d (by omega)
    have hterm_max : lam ^ t / (t.factorial : ℝ) ≤ lam ^ m / (m.factorial : ℝ) := by
      rcases le_or_gt t m with htm | hmt
      · exact hmax_le t htm
      · induction t, hmt using Nat.le_induction with
        | base =>
          have hstep : lam ^ (m + 1) / ((m + 1).factorial : ℝ) ≤ lam ^ m / (m.factorial : ℝ) := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
            have hk_pos : (0 : ℝ) < ((m + 1 : ℕ) : ℝ) := by positivity
            have hkf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
            rw [div_le_div_iff₀ (mul_pos hk_pos hkf_pos) hkf_pos]
            have : lam ^ m * lam ≤ lam ^ m * ((m + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left (by push_cast; linarith) (pow_nonneg hlam_pos.le m)
            nlinarith
          exact hstep
        | succ k hk ih =>
          have hstep : lam ^ (k + 1) / ((k + 1).factorial : ℝ) ≤ lam ^ k / (k.factorial : ℝ) := by
            rw [pow_succ, Nat.factorial_succ, Nat.cast_mul]
            have hle : lam ≤ ((k + 1 : ℕ) : ℝ) := by
              have : (m : ℝ) + 1 ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (show m + 1 ≤ k + 1 by omega)
              linarith
            have hk_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
            have hkf_pos : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
            rw [div_le_div_iff₀ (mul_pos hk_pos hkf_pos) hkf_pos]
            have : lam ^ k * lam ≤ lam ^ k * ((k + 1 : ℕ) : ℝ) :=
              mul_le_mul_of_nonneg_left hle (pow_nonneg hlam_pos.le k)
            nlinarith
          exact le_trans hstep ih
    -- Compare lam^m / m! against s = ⌊√lam⌋₊ consecutive terms
    let s := ⌊Real.sqrt lam⌋₊
    have hs_le : (s : ℝ) ≤ Real.sqrt lam := Nat.floor_le hsqrt_pos.le
    have hsqrt_lt : Real.sqrt lam < (s : ℝ) + 1 := Nat.lt_floor_add_one _
    have hs_ge2 : 2 ≤ s := by
      apply Nat.le_floor
      by_contra hlt; push Not at hlt
      have hsq : Real.sqrt lam * Real.sqrt lam = lam := Real.mul_self_sqrt hlam_pos.le
      have : Real.sqrt lam * Real.sqrt lam < 2 * 2 :=
        mul_lt_mul'' hlt hlt (Real.sqrt_nonneg lam) (Real.sqrt_nonneg lam)
      linarith
    have hratio : ∀ j ∈ range s,
        Real.exp (-1 : ℝ) * (lam ^ m / (m.factorial : ℝ)) ≤
          lam ^ (m + j) / ((m + j).factorial : ℝ) := by
      intro j hj
      rw [mem_range] at hj
      have hfac_eq : ∀ n : ℕ, ((m + n).factorial : ℝ) =
          (m.factorial : ℝ) * ∏ i ∈ range n, ((m + i + 1 : ℕ) : ℝ) := by
        intro n; induction n with
        | zero => simp
        | succ n ih =>
          rw [show m + (n + 1) = (m + n) + 1 by omega, Nat.factorial_succ, Nat.cast_mul, ih,
            Finset.prod_range_succ]; ring
      have hprod_le : ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ) ≤
          Real.exp 1 * lam ^ j := by
        have hstep : ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ) / (m : ℝ) ≤
            ∏ i ∈ range j, Real.exp (((i + 1 : ℕ) : ℝ) / (m : ℝ)) := by
          refine prod_le_prod (fun _ _ => by positivity) fun i _ => ?_
          have heq : ((m + i + 1 : ℕ) : ℝ) / (m : ℝ) = ((i + 1 : ℕ) : ℝ) / (m : ℝ) + 1 := by
            push_cast; field_simp [hm_r_pos.ne']; ring
          rw [heq]; exact Real.add_one_le_exp _
        rw [Finset.prod_div_distrib, Finset.prod_const, card_range, ← Real.exp_sum] at hstep
        have hsum_le : ∑ i ∈ range j, ((i + 1 : ℕ) : ℝ) / (m : ℝ) ≤ 1 := by
          rw [← Finset.sum_div]
          have htri : ∑ i ∈ range j, ((i + 1 : ℕ) : ℝ) = (j : ℝ) * ((j : ℝ) + 1) / 2 := by
            clear hstep hj
            induction j with
            | zero => simp
            | succ k ih => rw [Finset.sum_range_succ, ih]; push_cast; ring
          rw [htri, div_le_one (by positivity)]
          have hj_le : (j : ℝ) + 1 ≤ (s : ℝ) := by exact_mod_cast (show j + 1 ≤ s by omega)
          have hs_sq : (s : ℝ) ^ 2 ≤ lam := by
            have := pow_le_pow_left₀ (Nat.cast_nonneg s) hs_le 2
            rwa [Real.sq_sqrt hlam_pos.le] at this
          have hm_half : lam / 2 ≤ (m : ℝ) := by
            have : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_ge4
            linarith
          nlinarith
        have hexp_le : Real.exp (∑ i ∈ range j, ((i + 1 : ℕ) : ℝ) / (m : ℝ)) ≤ Real.exp 1 :=
          Real.exp_le_exp.mpr hsum_le
        have h1 : ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ) ≤ Real.exp 1 * (m : ℝ) ^ j := by
          have := (div_le_iff₀ (pow_pos hm_r_pos j)).mp (le_trans hstep hexp_le)
          exact this
        exact le_trans h1 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hm_r_pos.le hm_le j) (Real.exp_pos 1).le)
      rw [hfac_eq j, pow_add]
      have hmf_pos : (0 : ℝ) < (m.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos m)
      have hpr_pos : (0 : ℝ) < ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ) :=
        prod_pos fun i _ => by positivity
      rw [mul_div_assoc', div_le_div_iff₀ hmf_pos (mul_pos hmf_pos hpr_pos)]
      have hmul : Real.exp (-1 : ℝ) * ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ) ≤ lam ^ j := by
        have := mul_le_mul_of_nonneg_left hprod_le (Real.exp_pos (-1)).le
        rw [← mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, one_mul] at this
        exact this
      have := mul_le_mul_of_nonneg_left hmul (mul_nonneg (pow_nonneg hlam_pos.le m) hmf_pos.le)
      calc Real.exp (-1 : ℝ) * lam ^ m * (m.factorial * ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ))
          = (lam ^ m * m.factorial) * (Real.exp (-1 : ℝ) * ∏ i ∈ range j, ((m + i + 1 : ℕ) : ℝ)) := by ring
        _ ≤ (lam ^ m * m.factorial) * lam ^ j := this
        _ = lam ^ m * lam ^ j * m.factorial := by ring
    have hsum_le_exp : ∑ j ∈ range s, lam ^ (m + j) / ((m + j).factorial : ℝ) ≤ Real.exp lam := by
      have hsub : (range s).image (fun j => m + j) ⊆ range (m + s) := by
        intro k hk; rcases mem_image.mp hk with ⟨j, hj, rfl⟩
        rw [mem_range] at hj ⊢; omega
      have h1 : ∑ j ∈ range s, lam ^ (m + j) / ((m + j).factorial : ℝ) ≤
          ∑ k ∈ range (m + s), lam ^ k / (k.factorial : ℝ) := by
        have hsum_img : ∑ j ∈ range s, lam ^ (m + j) / ((m + j).factorial : ℝ) =
            ∑ k ∈ (range s).image (fun j => m + j), lam ^ k / (k.factorial : ℝ) :=
          (Finset.sum_image (f := fun k => lam ^ k / (k.factorial : ℝ)) (g := fun j => m + j) (fun a _ b _ h => by dsimp only at h; omega)).symm
        rw [hsum_img]
        exact Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      exact le_trans h1 (Real.sum_le_exp_of_nonneg hlam_pos.le (m + s))
    have hs_ge_half : Real.sqrt lam / 2 ≤ (s : ℝ) := by
      have : (2 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs_ge2
      linarith
    have hcomb : (s : ℝ) * (Real.exp (-1 : ℝ) * (lam ^ m / (m.factorial : ℝ))) ≤ Real.exp lam := by
      calc (s : ℝ) * (Real.exp (-1 : ℝ) * (lam ^ m / (m.factorial : ℝ)))
          = ∑ _j ∈ range s, Real.exp (-1 : ℝ) * (lam ^ m / (m.factorial : ℝ)) := by
            rw [Finset.sum_const, card_range, nsmul_eq_mul]
        _ ≤ ∑ j ∈ range s, lam ^ (m + j) / ((m + j).factorial : ℝ) := sum_le_sum hratio
        _ ≤ Real.exp lam := hsum_le_exp
    have he1 : Real.exp 1 ≤ 3 := by linarith [Real.exp_one_lt_d9]
    have hfinal : lam ^ m / (m.factorial : ℝ) ≤ 2 * Real.exp 1 * Real.exp lam / Real.sqrt lam := by
      have h1 : Real.exp (-1 : ℝ) * (lam ^ m / (m.factorial : ℝ)) ≤ Real.exp lam / (s : ℝ) :=
        (le_div_iff₀ (by positivity)).mpr (by linarith)
      have h2 : lam ^ m / (m.factorial : ℝ) ≤ Real.exp 1 * Real.exp lam / (s : ℝ) := by
        have := mul_le_mul_of_nonneg_left h1 (Real.exp_pos 1).le
        rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul] at this
        rwa [← mul_div_assoc] at this
      have h3 : Real.exp 1 * Real.exp lam / (s : ℝ) ≤ Real.exp 1 * Real.exp lam / (Real.sqrt lam / 2) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hs_ge_half
      calc lam ^ m / (m.factorial : ℝ)
          ≤ Real.exp 1 * Real.exp lam / (Real.sqrt lam / 2) := le_trans h2 h3
        _ = 2 * Real.exp 1 * Real.exp lam / Real.sqrt lam := by ring
    exact le_trans hterm_max (le_trans hfinal (div_le_div_of_nonneg_right
      (by nlinarith [Real.exp_pos lam]) hsqrt_pos.le))

private lemma multinomial_prod_le (P : Finset ℕ) (w : ℕ → ℝ) (hw : ∀ p ∈ P, 0 ≤ w p) (t : ℕ) :
    ∑ S ∈ P.powersetCard t, ∏ p ∈ S, w p ≤ (∑ p ∈ P, w p) ^ t / (t.factorial : ℝ) := by
  induction t generalizing P with
  | zero => simp
  | succ t ih =>
    have hdouble : ((t + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (t + 1), ∏ p ∈ S, w p =
        ∑ p ∈ P, w p * ∑ T ∈ (P.erase p).powersetCard t, ∏ q ∈ T, w q := by
      have hl : ((t + 1 : ℕ) : ℝ) * ∑ S ∈ P.powersetCard (t + 1), ∏ p ∈ S, w p =
          ∑ S ∈ P.powersetCard (t + 1), ∑ p ∈ S, w p * ∏ q ∈ S.erase p, w q := by
        rw [Finset.mul_sum]
        refine sum_congr rfl fun S hS => ?_
        have hcard : S.card = t + 1 := (mem_powersetCard.mp hS).2
        calc ((t + 1 : ℕ) : ℝ) * ∏ p ∈ S, w p
            = ∑ _p ∈ S, ∏ q ∈ S, w q := by rw [Finset.sum_const, nsmul_eq_mul, hcard]
          _ = ∑ p ∈ S, w p * ∏ q ∈ S.erase p, w q :=
              sum_congr rfl fun p hp => (Finset.mul_prod_erase S w hp).symm
      have hr : ∑ p ∈ P, w p * ∑ T ∈ (P.erase p).powersetCard t, ∏ q ∈ T, w q =
          ∑ p ∈ P, ∑ T ∈ P.powersetCard t,
            if p ∉ T then w p * ∏ q ∈ T, w q else 0 := by
        refine sum_congr rfl fun p _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_filter]
        congr 1; ext T
        simp only [mem_powersetCard, mem_filter, subset_erase]; tauto
      rw [hl]
      trans ∑ S ∈ P.powersetCard (t + 1), ∑ p ∈ P,
          if p ∈ S then w p * ∏ q ∈ S.erase p, w q else 0
      · refine sum_congr rfl fun S hS => ?_
        rw [← Finset.sum_filter, Finset.filter_mem_eq_inter,
          Finset.inter_eq_right.mpr (mem_powersetCard.mp hS).1]
      rw [Finset.sum_comm, hr]
      refine sum_congr rfl fun p hp => ?_
      rw [← Finset.sum_filter, ← Finset.sum_filter]
      refine Finset.sum_bij (fun S _ => S.erase p) ?_ ?_ ?_ ?_
      · intro S hS
        have h1 := mem_powersetCard.mp (mem_filter.mp hS).1
        have h2 := (mem_filter.mp hS).2
        exact mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨(Finset.erase_subset p S).trans h1.1, by rw [Finset.card_erase_of_mem h2, h1.2]; omega⟩,
          Finset.notMem_erase p S⟩
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← Finset.insert_erase (mem_filter.mp hS₁).2,
          ← Finset.insert_erase (mem_filter.mp hS₂).2, heq]
      · intro T hT
        have h1 := mem_powersetCard.mp (mem_filter.mp hT).1
        have h2 := (mem_filter.mp hT).2
        refine ⟨insert p T, mem_filter.mpr ⟨mem_powersetCard.mpr
          ⟨Finset.insert_subset hp h1.1, by rw [Finset.card_insert_of_notMem h2, h1.2]⟩,
          mem_insert_self p T⟩, Finset.erase_insert h2⟩
      · intro _ _; rfl
    have hbound : ∑ p ∈ P, w p * ∑ T ∈ (P.erase p).powersetCard t, ∏ q ∈ T, w q ≤
        (∑ p ∈ P, w p) ^ (t + 1) / (t.factorial : ℝ) := by
      calc ∑ p ∈ P, w p * ∑ T ∈ (P.erase p).powersetCard t, ∏ q ∈ T, w q
          ≤ ∑ p ∈ P, w p * ((∑ q ∈ P.erase p, w q) ^ t / (t.factorial : ℝ)) :=
            sum_le_sum fun p hp => mul_le_mul_of_nonneg_left
              (ih (P.erase p) (fun q hq => hw q (Finset.mem_of_mem_erase hq))) (hw p hp)
        _ ≤ ∑ p ∈ P, w p * ((∑ q ∈ P, w q) ^ t / (t.factorial : ℝ)) := by
            refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_left ?_ (hw p hp)
            exact div_le_div_of_nonneg_right
              (pow_le_pow_left₀ (sum_nonneg fun q hq => hw q (Finset.mem_of_mem_erase hq))
                (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset p P) (fun q hq _ => hw q hq)) t)
              (Nat.cast_nonneg _)
        _ = (∑ p ∈ P, w p) ^ (t + 1) / (t.factorial : ℝ) := by
            rw [← Finset.sum_mul, pow_succ']; ring
    have ht1_pos : (0 : ℝ) < ((t + 1 : ℕ) : ℝ) := by positivity
    have hfact : (((t + 1).factorial : ℕ) : ℝ) = ((t + 1 : ℕ) : ℝ) * (t.factorial : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfact, ← div_div, div_right_comm]
    have hle : ((t + 1 : ℕ) : ℝ) * ∑ S ∈ powersetCard (t + 1) P, ∏ p ∈ S, w p ≤ (∑ p ∈ P, w p) ^ (t + 1) / (t.factorial : ℝ) := hdouble.symm ▸ hbound
    exact (le_div_iff₀' ht1_pos).mpr hle

private lemma multinomial_smooth_sum_le (P : Finset ℕ) (hP : ∀ p ∈ P, p.Prime)
    (M t : ℕ) (f : ℕ → ℕ → ℝ) (hf : ∀ p ∈ P, ∀ e : ℕ, 0 ≤ f p e) :
    ∑ d ∈ (Icc 1 M).filter (fun d => d.primeFactors ⊆ P ∧ d.primeFactors.card = t),
      ∏ p ∈ d.primeFactors, f p (d.factorization p) ≤
        (∑ p ∈ P, ∑ e ∈ Icc 1 M, f p e) ^ t / (t.factorial : ℝ) := by
  let F := (Icc 1 M).filter (fun d => d.primeFactors ⊆ P ∧ d.primeFactors.card = t)
  have hmaps : ∀ d ∈ F, d.primeFactors ∈ P.powersetCard t := fun d hd =>
    mem_powersetCard.mpr (mem_filter.mp hd).2
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  have hfib : ∀ S ∈ P.powersetCard t,
      ∑ d ∈ F.filter (fun d => d.primeFactors = S), ∏ p ∈ d.primeFactors, f p (d.factorization p) ≤
        ∏ p ∈ S, ∑ e ∈ Icc 1 M, f p e := by
    intro S hS
    have hSP : S ⊆ P := (mem_powersetCard.mp hS).1
    rw [Finset.prod_sum]
    let Φ : ℕ → ∀ p ∈ S, ℕ := fun d p _ => d.factorization p
    let FS := F.filter (fun d => d.primeFactors = S)
    have hΦ_mem : ∀ d ∈ FS, Φ d ∈ S.pi (fun _ => Icc 1 M) := by
      intro d hd; rw [mem_pi]; intro p hp
      have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).1
      have hd_le : d ≤ M := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hd).1).1).2
      have hpr := hP p (hSP hp)
      have hp_mem : p ∈ d.primeFactors := (mem_filter.mp hd).2.symm ▸ hp
      have hpos : 1 ≤ d.factorization p := hpr.factorization_pos_of_dvd (Nat.ne_of_gt hd_pos)
        (Nat.dvd_of_mem_primeFactors hp_mem)
      have hle : d.factorization p ≤ M := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
        (le_trans (Nat.pow_le_pow_left hpr.two_le _) (le_trans (Nat.le_of_dvd hd_pos (Nat.ordProj_dvd d p)) hd_le))
      exact mem_Icc.mpr ⟨hpos, hle⟩
    have hΦ_inj : Set.InjOn Φ (FS : Set ℕ) := by
      intro a ha b hb hab
      have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_filter.mp ha).1).1).1
      have hb0 : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_filter.mp hb).1).1).1
      apply Nat.factorization_inj ha0 hb0; ext p
      by_cases hp : p ∈ S
      · exact congrFun (congrFun hab p) hp
      · have hpa : p ∉ a.primeFactors := by rwa [(mem_filter.mp ha).2]
        have hpb : p ∉ b.primeFactors := by rwa [(mem_filter.mp hb).2]
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpa),
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpb)]
    have hval : ∀ d ∈ FS,
        ∏ p ∈ S.attach, f p.1 (Φ d p.1 p.2) = ∏ p ∈ d.primeFactors, f p (d.factorization p) := by
      intro d hd
      change ∏ p ∈ S.attach, f p.1 (d.factorization p.1) = _
      rw [Finset.prod_attach S (fun p => f p (d.factorization p)), (mem_filter.mp hd).2]
    calc ∑ d ∈ FS, ∏ p ∈ d.primeFactors, f p (d.factorization p)
        = ∑ d ∈ FS, ∏ p ∈ S.attach, f p.1 (Φ d p.1 p.2) := sum_congr rfl fun d hd => (hval d hd).symm
      _ = ∑ g ∈ FS.image Φ, ∏ p ∈ S.attach, f p.1 (g p.1 p.2) := by rw [Finset.sum_image hΦ_inj]
      _ ≤ ∑ g ∈ S.pi (fun _ => Icc 1 M), ∏ p ∈ S.attach, f p.1 (g p.1 p.2) :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by
            rcases mem_image.mp hg with ⟨d, hd, rfl⟩; exact hΦ_mem d hd)
            (fun _ _ _ => prod_nonneg fun p _ => hf p.1 (hSP p.2) _)
  exact le_trans (sum_le_sum hfib)
    (multinomial_prod_le P (fun p => ∑ e ∈ Icc 1 M, f p e)
      (fun p hp => sum_nonneg fun e _ => hf p hp e) t)

private lemma sum_two_m_add_one_mul_pow_le {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) (N : ℕ) :
    ∑ m ∈ Icc 1 N, (2 * (m : ℝ) + 1) * q ^ m ≤ q * (3 - q) / (1 - q) ^ 2 := by
  have h1 : (1 - q) ^ 2 * ∑ m ∈ Icc 1 N, (2 * (m : ℝ) + 1) * q ^ m ≤ q * (3 - q) := by
    have hclosed : ∀ n : ℕ, (1 - q) ^ 2 * ∑ m ∈ Icc 1 n, (2 * (m : ℝ) + 1) * q ^ m =
        q * (3 - q) - q ^ (n + 1) * (2 * (n : ℝ) * (1 - q) + 3 - q) := by
      intro n; induction n with
      | zero => simp
      | succ k ih =>
        rw [show Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) by ext a; simp only [mem_Icc, mem_insert]; omega,
          sum_insert (by simp only [mem_Icc]; omega), mul_add, ih]
        push_cast; ring
    rw [hclosed N]
    have hnn : 0 ≤ q ^ (N + 1) * (2 * (N : ℝ) * (1 - q) + 3 - q) :=
      mul_nonneg (pow_nonneg hq0 _) (by nlinarith [Nat.cast_nonneg (α := ℝ) N])
    linarith
  exact (le_div_iff₀ (by positivity)).mpr (by linarith)

private lemma rankin_h_sum_le (h M z₁ z₂ : ℕ) (δ₁ δ₂ : ℝ) (hh : 1 ≤ h)
    (hδ₁ : 0 ≤ δ₁) (hδ₂ : 0 ≤ δ₂)
    (h1 : ∀ p ∈ primesUpTo z₁, (p : ℝ) ^ δ₁ ≤ Real.exp (1 / 4 : ℝ))
    (h2 : ∀ p ∈ primesUpTo z₂, (p : ℝ) ^ δ₂ ≤ Real.exp (1 / 4 : ℝ)) :
    let G₁ := (Icc 1 M).filter (fun g => g.primeFactors ⊆ h.primeFactors ∩ primesUpTo z₁)
    let G₂ := (Icc 1 M).filter (fun g => g.primeFactors ⊆ h.primeFactors ∩ primesUpTo z₂)
    ∑ g₁ ∈ G₁, ∑ g₂ ∈ G₂,
      ((g₁ : ℝ) ^ δ₁ * (g₂ : ℝ) ^ δ₂) / (Nat.lcm g₁ g₂ : ℝ) ≤
        100 * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 25 := by
  intro G₁ G₂
  have hh0 : h ≠ 0 := by omega
  let H := h.primeFactors
  let E := range (M + 1) ×ˢ range (M + 1)
  have hp_bound : ∀ p ∈ H,
      ∑ ab ∈ E, (Real.exp (1 / 2 : ℝ) / (p : ℝ)) ^ max ab.1 ab.2 ≤
        if p = 2 then 100 else ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25 := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    let q := Real.exp (1 / 2 : ℝ) / (p : ℝ)
    have hq_nn : 0 ≤ q := by positivity
    have hq_lt1 : q < 1 := by
      rw [div_lt_one (by linarith)]; linarith [exp_half_lt]
    have hcard_max : ∀ m : ℕ,
        (E.filter (fun ab => max ab.1 ab.2 = m)).card ≤ 2 * m + 1 := by
      intro m
      have hsub : E.filter (fun ab => max ab.1 ab.2 = m) ⊆
          ((range (m + 1)).image (fun b => (m, b))) ∪ ((range m).image (fun a => (a, m))) := by
        intro ⟨a, b⟩ hab
        have hm := (mem_filter.mp hab).2
        by_cases ha : a = m
        · exact mem_union_left _ (mem_image.mpr ⟨b, mem_range.mpr (by omega), by simp [ha]⟩)
        · exact mem_union_right _ (mem_image.mpr ⟨a, mem_range.mpr (by omega), by
            have : b = m := by omega
            simp [this]⟩)
      have hc := card_le_card hsub
      have hc2 := card_union_le ((range (m + 1)).image (fun b => (m, b))) ((range m).image (fun a => (a, m)))
      have hc3 : ((range (m + 1)).image (fun b => (m, b))).card ≤ m + 1 :=
        le_trans card_image_le (by simp)
      have hc4 : ((range m).image (fun a => (a, m))).card ≤ m :=
        le_trans card_image_le (by simp)
      omega
    have hsum_le : ∑ ab ∈ E, q ^ max ab.1 ab.2 ≤ 1 + q * (3 - q) / (1 - q) ^ 2 := by
      have hmaps : ∀ ab ∈ E, max ab.1 ab.2 ∈ range (M + 1) := by
        intro ab hab; rw [mem_range]
        have ⟨h1, h2⟩ := mem_product.mp hab; rw [mem_range] at h1 h2; omega
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hsplit : range (M + 1) = insert 0 (Icc 1 M) := by
        ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
      rw [hsplit, sum_insert (by simp)]
      have h0 : ∑ ab ∈ E.filter (fun ab => max ab.1 ab.2 = 0), q ^ max ab.1 ab.2 ≤ 1 := by
        have hsub0 : E.filter (fun ab => max ab.1 ab.2 = 0) ⊆ {(0, 0)} := by
          intro ⟨a, b⟩ hab; rw [mem_singleton]; have := (mem_filter.mp hab).2; ext <;> omega
        calc ∑ ab ∈ E.filter (fun ab => max ab.1 ab.2 = 0), q ^ max ab.1 ab.2
            ≤ ∑ ab ∈ ({(0, 0)} : Finset (ℕ × ℕ)), q ^ max ab.1 ab.2 :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub0 fun _ _ _ => by positivity
          _ = 1 := by simp
      have htail : ∑ m ∈ Icc 1 M, ∑ ab ∈ E.filter (fun ab => max ab.1 ab.2 = m), q ^ max ab.1 ab.2 ≤
          q * (3 - q) / (1 - q) ^ 2 := by
        refine le_trans ?_ (sum_two_m_add_one_mul_pow_le hq_nn hq_lt1 M)
        refine sum_le_sum fun m _ => ?_
        have hcongr : ∑ ab ∈ E.filter (fun ab => max ab.1 ab.2 = m), q ^ max ab.1 ab.2 =
            ((E.filter (fun ab => max ab.1 ab.2 = m)).card : ℝ) * q ^ m := by
          calc _ = ∑ _ab ∈ E.filter (fun ab => max ab.1 ab.2 = m), q ^ m :=
                  sum_congr rfl fun ab hab => by rw [(mem_filter.mp hab).2]
            _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
        rw [hcongr]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hcard_max m) (pow_nonneg hq_nn m)
      linarith
    split_ifs with hp_eq2
    · subst hp_eq2
      have hq_le : q ≤ 0.825 := by dsimp only [q]; push_cast; linarith [exp_half_lt]
      have hrat : q * (3 - q) / (1 - q) ^ 2 ≤ 99 := by
        rw [div_le_iff₀ (pow_pos (by linarith) 2)]; nlinarith
      exact le_trans hsum_le (by linarith)
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by
        have := hpr.two_le; exact_mod_cast (show 3 ≤ p by omega)
      have hq_le : q ≤ 0.55 := by
        dsimp only [q]; rw [div_le_iff₀ (by linarith)]; nlinarith [exp_half_lt]
      have hrat : q * (3 - q) / (1 - q) ^ 2 ≤ 25 / (p : ℝ) := by
        have h1 : (3 - q) / (1 - q) ^ 2 ≤ 15 := by
          rw [div_le_iff₀ (by positivity)]; nlinarith
        have h2 : q * (3 - q) / (1 - q) ^ 2 = q * ((3 - q) / (1 - q) ^ 2) := by ring
        rw [h2]
        calc q * ((3 - q) / (1 - q) ^ 2)
            ≤ q * 15 := mul_le_mul_of_nonneg_left h1 hq_nn
          _ = 15 * Real.exp (1 / 2 : ℝ) / (p : ℝ) := by dsimp only [q]; ring
          _ ≤ 25 / (p : ℝ) := div_le_div_of_nonneg_right (by linarith [exp_half_lt]) (by linarith)
      have hbern : 1 + 25 / (p : ℝ) ≤ ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25 := by
        have hinv : (1 - (1 : ℝ) / (p : ℝ))⁻¹ = 1 + 1 / ((p : ℝ) - 1) := by
          field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        rw [hinv]
        have hb := one_add_mul_le_pow (show (-2 : ℝ) ≤ 1 / ((p : ℝ) - 1) by linarith [div_nonneg (show (0 : ℝ) ≤ 1 by norm_num) (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]) 25
        have hmono : 25 / (p : ℝ) ≤ (25 : ℝ) * (1 / ((p : ℝ) - 1)) := by
          rw [mul_one_div, div_le_div_iff₀ (by linarith) (by linarith)]; linarith
        linarith
      linarith
  have hprod_bound : ∏ p ∈ H, ∑ ab ∈ E, (Real.exp (1 / 2 : ℝ) / (p : ℝ)) ^ max ab.1 ab.2 ≤
      100 * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 25 := by
    rw [nat_div_totient_eq_prod h hh0, ← Finset.prod_pow]
    have h1 : ∏ p ∈ H, ∑ ab ∈ E, (Real.exp (1 / 2 : ℝ) / (p : ℝ)) ^ max ab.1 ab.2 ≤
        ∏ p ∈ H, (if p = 2 then (100 : ℝ) else ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25) :=
      prod_le_prod (fun _ _ => sum_nonneg fun _ _ => by positivity) hp_bound
    refine le_trans h1 ?_
    by_cases h2 : 2 ∈ H
    · rw [← Finset.mul_prod_erase H _ h2, if_pos rfl]
      have hrest : ∏ p ∈ H.erase 2, (if p = 2 then (100 : ℝ) else ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25) =
          ∏ p ∈ H.erase 2, ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25 :=
        prod_congr rfl fun p hp => if_neg (Finset.ne_of_mem_erase hp)
      rw [hrest]
      refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
      rw [← Finset.mul_prod_erase H (fun p => ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25) h2]
      have hge1 : (1 : ℝ) ≤ ((1 - (1 : ℝ) / (2 : ℝ))⁻¹) ^ 25 := by norm_num
      have hnn : 0 ≤ ∏ p ∈ H.erase 2, ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25 :=
        prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors (Finset.mem_of_mem_erase hp)).two_le
          have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          positivity
      nlinarith
    · have heq : ∏ p ∈ H, (if p = 2 then (100 : ℝ) else ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25) =
          ∏ p ∈ H, ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25 :=
        prod_congr rfl fun p hp => if_neg (fun (h' : p = 2) => h2 (h' ▸ hp))
      rw [heq]
      have hnn : 0 ≤ ∏ p ∈ H, ((1 - (1 : ℝ) / (p : ℝ))⁻¹) ^ 25 :=
        prod_nonneg fun p hp => by
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
          have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          positivity
      linarith
  refine le_trans ?_ hprod_bound
  rw [Finset.prod_sum, ← Finset.sum_product']
  let Φ : ℕ × ℕ → ∀ p ∈ H, ℕ × ℕ := fun g p _ => (g.1.factorization p, g.2.factorization p)
  have hΦ_mem : ∀ g ∈ G₁ ×ˢ G₂, Φ g ∈ H.pi (fun _ => E) := by
    intro g hg; rw [mem_pi]; intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have h1p := mem_Icc.mp (mem_filter.mp (mem_product.mp hg).1).1
    have h2p := mem_Icc.mp (mem_filter.mp (mem_product.mp hg).2).1
    have hf1 : g.1.factorization p < M + 1 := lt_of_lt_of_le Nat.lt_two_pow_self
      (le_trans (Nat.pow_le_pow_left hpr.two_le _) (le_trans (Nat.le_of_dvd h1p.1 (Nat.ordProj_dvd _ _)) (le_trans h1p.2 (Nat.le_succ M))))
    have hf2 : g.2.factorization p < M + 1 := lt_of_lt_of_le Nat.lt_two_pow_self
      (le_trans (Nat.pow_le_pow_left hpr.two_le _) (le_trans (Nat.le_of_dvd h2p.1 (Nat.ordProj_dvd _ _)) (le_trans h2p.2 (Nat.le_succ M))))
    exact mem_product.mpr ⟨mem_range.mpr hf1, mem_range.mpr hf2⟩
  have hΦ_inj : Set.InjOn Φ ((G₁ ×ˢ G₂ : Finset _) : Set _) := by
    intro x hx y hy hxy
    have hx1 : x.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hx).1).1).1
    have hx2 : x.2 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hx).2).1).1
    have hy1 : y.1 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hy).1).1).1
    have hy2 : y.2 ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hy).2).1).1
    have hfa : x.1.factorization = y.1.factorization := by
      ext p; by_cases hp : p ∈ H
      · exact congrArg Prod.fst (congrFun (congrFun hxy p) hp)
      · have hpx : p ∉ x.1.primeFactors := fun h' => hp ((mem_filter.mp (mem_product.mp hx).1).2 h' |> Finset.mem_inter.mp |>.1)
        have hpy : p ∉ y.1.primeFactors := fun h' => hp ((mem_filter.mp (mem_product.mp hy).1).2 h' |> Finset.mem_inter.mp |>.1)
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpx),
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpy)]
    have hfb : x.2.factorization = y.2.factorization := by
      ext p; by_cases hp : p ∈ H
      · exact congrArg Prod.snd (congrFun (congrFun hxy p) hp)
      · have hpx : p ∉ x.2.primeFactors := fun h' => hp ((mem_filter.mp (mem_product.mp hx).2).2 h' |> Finset.mem_inter.mp |>.1)
        have hpy : p ∉ y.2.primeFactors := fun h' => hp ((mem_filter.mp (mem_product.mp hy).2).2 h' |> Finset.mem_inter.mp |>.1)
        rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpx),
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpy)]
    exact Prod.ext (Nat.factorization_inj hx1 hy1 hfa) (Nat.factorization_inj hx2 hy2 hfb)
  have hval : ∀ g ∈ G₁ ×ˢ G₂,
      ((g.1 : ℝ) ^ δ₁ * (g.2 : ℝ) ^ δ₂) / (Nat.lcm g.1 g.2 : ℝ) ≤
        ∏ p ∈ H.attach, (Real.exp (1 / 2 : ℝ) / (p.1 : ℝ)) ^ max (Φ g p.1 p.2).1 (Φ g p.1 p.2).2 := by
    intro g hg
    have hg1_pos : 0 < g.1 := (mem_Icc.mp (mem_filter.mp (mem_product.mp hg).1).1).1
    have hg2_pos : 0 < g.2 := (mem_Icc.mp (mem_filter.mp (mem_product.mp hg).2).1).1
    have hg1_sub := (mem_filter.mp (mem_product.mp hg).1).2
    have hg2_sub := (mem_filter.mp (mem_product.mp hg).2).2
    have hprod_g1 : g.1 = ∏ p ∈ H, p ^ g.1.factorization p := by
      symm
      calc ∏ p ∈ H, p ^ g.1.factorization p
          = ∏ p ∈ g.1.primeFactors, p ^ g.1.factorization p := by
            rw [← Finset.prod_subset (hg1_sub.trans Finset.inter_subset_left)]
            intro p _ hp; simp [Finsupp.notMem_support_iff.mp (show p ∉ g.1.factorization.support by simpa only [Nat.support_factorization] using hp)]
        _ = g.1 := by
            simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hg1_pos)
    have hprod_g2 : g.2 = ∏ p ∈ H, p ^ g.2.factorization p := by
      symm
      calc ∏ p ∈ H, p ^ g.2.factorization p
          = ∏ p ∈ g.2.primeFactors, p ^ g.2.factorization p := by
            rw [← Finset.prod_subset (hg2_sub.trans Finset.inter_subset_left)]
            intro p _ hp; simp [Finsupp.notMem_support_iff.mp (show p ∉ g.2.factorization.support by simpa only [Nat.support_factorization] using hp)]
        _ = g.2 := by
            simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self (Nat.ne_of_gt hg2_pos)
    have hprod_lcm : Nat.lcm g.1 g.2 = ∏ p ∈ H, p ^ max (g.1.factorization p) (g.2.factorization p) := by
      have hlcm0 : Nat.lcm g.1 g.2 ≠ 0 := Nat.ne_of_gt (Nat.lcm_pos hg1_pos hg2_pos)
      have hsub : (Nat.lcm g.1 g.2).primeFactors ⊆ H := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        have hpd := dvd_trans (Nat.dvd_of_mem_primeFactors hp) (Nat.lcm_dvd_mul g.1 g.2)
        rcases hpr.dvd_mul.mp hpd with hd1 | hd2
        · exact (Finset.mem_inter.mp (hg1_sub (hpr.mem_primeFactors hd1 (Nat.ne_of_gt hg1_pos)))).1
        · exact (Finset.mem_inter.mp (hg2_sub (hpr.mem_primeFactors hd2 (Nat.ne_of_gt hg2_pos)))).1
      symm
      rw [← Finset.prod_subset hsub]
      · refine (prod_congr rfl fun p _ => ?_).trans (Nat.prod_factorization_pow_eq_self hlcm0)
        rw [Nat.factorization_lcm (Nat.ne_of_gt hg1_pos) (Nat.ne_of_gt hg2_pos), Finsupp.sup_apply]
      · intro p _ hp
        have hf0 : (Nat.lcm g.1 g.2).factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hp)
        rw [Nat.factorization_lcm (Nat.ne_of_gt hg1_pos) (Nat.ne_of_gt hg2_pos), Finsupp.sup_apply] at hf0
        have : max (g.1.factorization p) (g.2.factorization p) = 0 := hf0
        simp [this]
    have hg1_rpow : (g.1 : ℝ) ^ δ₁ = ∏ p ∈ H, ((p : ℝ) ^ δ₁) ^ g.1.factorization p := by
      conv_lhs => rw [hprod_g1]
      rw [Nat.cast_prod, ← Real.finset_prod_rpow _ _ (fun _ _ => by positivity)]
      refine prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    have hg2_rpow : (g.2 : ℝ) ^ δ₂ = ∏ p ∈ H, ((p : ℝ) ^ δ₂) ^ g.2.factorization p := by
      conv_lhs => rw [hprod_g2]
      rw [Nat.cast_prod, ← Real.finset_prod_rpow _ _ (fun _ _ => by positivity)]
      refine prod_congr rfl fun p _ => ?_
      rw [Nat.cast_pow, ← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p),
        mul_comm, Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast]
    have hlcm_r : (Nat.lcm g.1 g.2 : ℝ) = ∏ p ∈ H, (p : ℝ) ^ max (g.1.factorization p) (g.2.factorization p) := by
      rw [hprod_lcm, Nat.cast_prod]; refine prod_congr rfl fun p _ => by push_cast; rfl
    change _ ≤ ∏ p ∈ H.attach, (Real.exp (1 / 2 : ℝ) / (p.1 : ℝ)) ^ max (g.1.factorization p.1) (g.2.factorization p.1)
    rw [Finset.prod_attach H (fun p => (Real.exp (1 / 2 : ℝ) / (p : ℝ)) ^ max (g.1.factorization p) (g.2.factorization p)),
      hg1_rpow, hg2_rpow, hlcm_r, ← Finset.prod_mul_distrib, ← Finset.prod_div_distrib]
    refine prod_le_prod (fun _ _ => by positivity) fun p _ => ?_
    rw [div_pow]
    refine div_le_div_of_nonneg_right ?_ (by positivity)
    have hpa : ((p : ℝ) ^ δ₁) ^ g.1.factorization p ≤ (Real.exp (1 / 4 : ℝ)) ^ max (g.1.factorization p) (g.2.factorization p) := by
      by_cases ha0 : g.1.factorization p = 0
      · rw [ha0, pow_zero]; exact one_le_pow₀ (Real.one_le_exp (by norm_num))
      · have hp_mem : p ∈ g.1.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr ha0
        have hpz : p ∈ primesUpTo z₁ := (Finset.mem_inter.mp (hg1_sub hp_mem)).2
        exact le_trans (pow_le_pow_left₀ (by positivity) (h1 p hpz) _)
          (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) (le_max_left _ _))
    have hpb : ((p : ℝ) ^ δ₂) ^ g.2.factorization p ≤ (Real.exp (1 / 4 : ℝ)) ^ max (g.1.factorization p) (g.2.factorization p) := by
      by_cases hb0 : g.2.factorization p = 0
      · rw [hb0, pow_zero]; exact one_le_pow₀ (Real.one_le_exp (by norm_num))
      · have hp_mem : p ∈ g.2.primeFactors := by
          rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hb0
        have hpz : p ∈ primesUpTo z₂ := (Finset.mem_inter.mp (hg2_sub hp_mem)).2
        exact le_trans (pow_le_pow_left₀ (by positivity) (h2 p hpz) _)
          (pow_le_pow_right₀ (Real.one_le_exp (by norm_num)) (le_max_right _ _))
    calc ((p : ℝ) ^ δ₁) ^ g.1.factorization p * ((p : ℝ) ^ δ₂) ^ g.2.factorization p
        ≤ (Real.exp (1 / 4 : ℝ)) ^ max (g.1.factorization p) (g.2.factorization p) *
            (Real.exp (1 / 4 : ℝ)) ^ max (g.1.factorization p) (g.2.factorization p) :=
          mul_le_mul hpa hpb (by positivity) (by positivity)
      _ = (Real.exp (1 / 2 : ℝ)) ^ max (g.1.factorization p) (g.2.factorization p) := by
          rw [← mul_pow, ← Real.exp_add]; norm_num
  calc ∑ g ∈ G₁ ×ˢ G₂, ((g.1 : ℝ) ^ δ₁ * (g.2 : ℝ) ^ δ₂) / (Nat.lcm g.1 g.2 : ℝ)
      ≤ ∑ g ∈ G₁ ×ˢ G₂, ∏ p ∈ H.attach, (Real.exp (1 / 2 : ℝ) / (p.1 : ℝ)) ^ max (Φ g p.1 p.2).1 (Φ g p.1 p.2).2 :=
        sum_le_sum hval
    _ = ∑ f ∈ (G₁ ×ˢ G₂).image Φ, ∏ p ∈ H.attach, (Real.exp (1 / 2 : ℝ) / (p.1 : ℝ)) ^ max (f p.1 p.2).1 (f p.1 p.2).2 := by
        rw [Finset.sum_image hΦ_inj]
    _ ≤ ∑ f ∈ H.pi (fun _ => E), ∏ p ∈ H.attach, (Real.exp (1 / 2 : ℝ) / (p.1 : ℝ)) ^ max (f p.1 p.2).1 (f p.1 p.2).2 :=
        Finset.sum_le_sum_of_subset_of_nonneg (fun f hf => by
          rcases mem_image.mp hf with ⟨g, hg, rfl⟩; exact hΦ_mem g hg)
          (fun _ _ _ => prod_nonneg fun _ _ => by positivity)

private lemma sum_r_cube_exp_le (R₀ : ℕ) :
    ∑ r ∈ Icc 1 R₀, ((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64) ≤ 4000000000 := by
  have hterm : ∀ r ∈ Icc 1 R₀,
      ((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64) ≤
        26000000 * (Real.exp (-(1 : ℝ) / 128)) ^ r := by
    intro r _
    have hu_nn : (0 : ℝ) ≤ ((r : ℝ) + 3) / 128 := by positivity
    have hpow : (((r : ℝ) + 3) / 128) ^ 3 / 6 ≤ Real.exp (((r : ℝ) + 3) / 128) := by
      have := Real.pow_div_factorial_le_exp (((r : ℝ) + 3) / 128) hu_nn 3
      simpa [Nat.factorial] using this
    have hr3 : ((r : ℝ) + 3) ^ 3 ≤ 6 * 128 ^ 3 * Real.exp (((r : ℝ) + 3) / 128) := by
      have : ((r : ℝ) + 3) ^ 3 / 128 ^ 3 / 6 ≤ Real.exp (((r : ℝ) + 3) / 128) := by
        simpa [div_pow] using hpow
      linarith
    have he3 : Real.exp (3 / 128 : ℝ) ≤ 1.03 := by
      have hb := Real.exp_bound (show |(3 / 128 : ℝ)| ≤ 1 by norm_num) (show 0 < 2 by norm_num)
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial, Nat.cast_one, Nat.cast_mul,
        pow_zero, pow_one, div_one, zero_add, abs_of_nonneg (show (0 : ℝ) ≤ 3 / 128 by norm_num)] at hb
      have := (abs_le.mp hb).2; norm_num at this; linarith
    have hexp_eq : Real.exp (((r : ℝ) + 3) / 128) * Real.exp (-(r : ℝ) / 64) =
        Real.exp (3 / 128 : ℝ) * (Real.exp (-(1 : ℝ) / 128)) ^ r := by
      rw [← Real.exp_add, ← Real.exp_nat_mul, ← Real.exp_add]; congr 1; ring
    have hmul := mul_le_mul_of_nonneg_right hr3 (Real.exp_pos (-(r : ℝ) / 64)).le
    rw [mul_assoc, hexp_eq] at hmul
    have hcoeff : 6 * (128 : ℝ) ^ 3 * Real.exp (3 / 128 : ℝ) ≤ 26000000 := by linarith
    calc ((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64)
        ≤ 6 * 128 ^ 3 * (Real.exp (3 / 128 : ℝ) * (Real.exp (-(1 : ℝ) / 128)) ^ r) := hmul
      _ = (6 * 128 ^ 3 * Real.exp (3 / 128 : ℝ)) * (Real.exp (-(1 : ℝ) / 128)) ^ r := by ring
      _ ≤ 26000000 * (Real.exp (-(1 : ℝ) / 128)) ^ r :=
          mul_le_mul_of_nonneg_right hcoeff (by positivity)
  have hgeom : ∑ r ∈ Icc 1 R₀, (Real.exp (-(1 : ℝ) / 128)) ^ r ≤ 129 := by
    let q := Real.exp (-(1 : ℝ) / 128)
    have hq_le : q ≤ 128 / 129 := by
      dsimp only [q]
      rw [show -(1 : ℝ) / 128 = -(1 / 128 : ℝ) by ring, Real.exp_neg]
      have h1 : (129 / 128 : ℝ) ≤ Real.exp (1 / 128 : ℝ) := by
        linarith [Real.add_one_le_exp (1 / 128 : ℝ)]
      have hinv := inv_anti₀ (by norm_num : (0 : ℝ) < 129 / 128) h1
      linarith
    have hq_lt1 : q < 1 := by linarith
    have hsub : Icc 1 R₀ ⊆ range (R₀ + 1) := fun r hr => mem_range.mpr (by have := (mem_Icc.mp hr).2; omega)
    calc ∑ r ∈ Icc 1 R₀, q ^ r
        ≤ ∑ r ∈ range (R₀ + 1), q ^ r := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
      _ = (q ^ (R₀ + 1) - 1) / (q - 1) := geom_sum_eq hq_lt1.ne (R₀ + 1)
      _ = (1 - q ^ (R₀ + 1)) / (1 - q) := by rw [← neg_div_neg_eq]; simp only [neg_sub]
      _ ≤ 1 / (1 - q) := div_le_div_of_nonneg_right (by linarith [pow_nonneg (show (0 : ℝ) ≤ q by positivity) (R₀ + 1)]) (by linarith)
      _ ≤ 129 := by rw [div_le_iff₀ (by linarith)]; linarith
  calc ∑ r ∈ Icc 1 R₀, ((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64)
      ≤ ∑ r ∈ Icc 1 R₀, 26000000 * (Real.exp (-(1 : ℝ) / 128)) ^ r := sum_le_sum hterm
    _ = 26000000 * ∑ r ∈ Icc 1 R₀, (Real.exp (-(1 : ℝ) / 128)) ^ r := by rw [← Finset.mul_sum]
    _ ≤ 26000000 * 129 := mul_le_mul_of_nonneg_left hgeom (by norm_num)
    _ ≤ 4000000000 := by norm_num

private lemma bad_prime_power_bound (x h : ℕ) (hx : 16 ≤ x) (hh : h ≤ x) :
    (((Ioc x (2 * x)).filter (fun m => ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧
        (x : ℝ) ^ (1 / 16 : ℝ) < (p : ℝ) ^ e ∧ (p ^ e ∣ m ∨ p ^ e ∣ m + h))).card : ℝ) ≤
      100 * (x : ℝ) ^ (31 / 32 : ℝ) := by
  let Y : ℝ := (x : ℝ) ^ (1 / 16 : ℝ)
  let Bset := (Ioc x (2 * x)).filter (fun m => ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧
      Y < (p : ℝ) ^ e ∧ (p ^ e ∣ m ∨ p ^ e ∣ m + h))
  let pairs := ((Icc 2 (3 * x)) ×ˢ (Icc 2 (3 * x))).filter (fun pe =>
      pe.1.Prime ∧ Y < (pe.1 : ℝ) ^ pe.2 ∧ pe.1 ^ pe.2 ≤ 3 * x)
  have hsub : Bset ⊆ pairs.biUnion (fun pe =>
      (Ioc x (2 * x)).filter (fun m => pe.1 ^ pe.2 ∣ m ∨ pe.1 ^ pe.2 ∣ m + h)) := by
    intro m hm
    obtain ⟨hm_ioc, p, e, hp, he2, hY, hdvd⟩ := mem_filter.mp hm
    have ⟨hm1, hm2⟩ := mem_Ioc.mp hm_ioc
    have hpe_le : p ^ e ≤ 3 * x := by
      rcases hdvd with h1 | h2
      · exact le_trans (Nat.le_of_dvd (by omega) h1) (by omega)
      · exact le_trans (Nat.le_of_dvd (by omega) h2) (by omega)
    have hp_le : p ≤ 3 * x := le_trans (Nat.le_self_pow (by omega) p) hpe_le
    have he_le : e ≤ 3 * x := le_trans (Nat.le_of_lt Nat.lt_two_pow_self)
      (le_trans (Nat.pow_le_pow_left hp.two_le e) hpe_le)
    refine mem_biUnion.mpr ⟨(p, e), mem_filter.mpr ⟨mem_product.mpr
      ⟨mem_Icc.mpr ⟨hp.two_le, hp_le⟩, mem_Icc.mpr ⟨he2, he_le⟩⟩, hp, hY, hpe_le⟩,
      mem_filter.mpr ⟨hm_ioc, hdvd⟩⟩
  have hcount : ∀ pe ∈ pairs,
      (((Ioc x (2 * x)).filter (fun m => pe.1 ^ pe.2 ∣ m ∨ pe.1 ^ pe.2 ∣ m + h)).card : ℝ) ≤
        12 * (x : ℝ) / ((pe.1 : ℝ) ^ pe.2) := by
    intro ⟨p, e⟩ hpe
    have hpr := (mem_filter.mp hpe).2.1
    have hle := (mem_filter.mp hpe).2.2.2
    let q := p ^ e
    have hq_pos : 0 < q := pow_pos hpr.pos e
    have h1 : ((Ioc x (2 * x)).filter (fun m => q ∣ m)).card ≤ x / q + 1 := by
      have hc := card_congr_Ioc_sub_le x q 0 hq_pos
      have hfilt : (Ioc x (2 * x)).filter (fun m => q ∣ m) =
          (Ioc x (2 * x)).filter (fun m => m % q = 0 % q) := by
        ext m; rw [Finset.mem_filter, Finset.mem_filter, Nat.dvd_iff_mod_eq_zero, Nat.zero_mod]
      rw [hfilt]
      have hdiv_le : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
        rw [le_div_iff₀ (Nat.cast_pos.mpr hq_pos)]; exact_mod_cast Nat.div_mul_le_self x q
      have hreal : (((Ioc x (2 * x)).filter (fun m => m % q = 0 % q)).card : ℝ) ≤ (x : ℝ) / (q : ℝ) + 1 := by
        linarith [(abs_le.mp hc).2]
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hd_gt : (x : ℝ) / (q : ℝ) < ((x / q : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hq_r]; exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ x hq_pos : x < (x / q + 1) * q)
      have h1' : (((Ioc x (2 * x)).filter (fun m => m % q = 0 % q)).card : ℝ) <
          ((x / q + 2 : ℕ) : ℝ) := by push_cast; linarith
      have hnat_lt : ((Ioc x (2 * x)).filter (fun m => m % q = 0 % q)).card < x / q + 2 := by
        exact_mod_cast h1'
      omega
    have h2 : ((Ioc x (2 * x)).filter (fun m => q ∣ m + h)).card ≤ x / q + 1 := by
      have hfilt : (Ioc x (2 * x)).filter (fun m => q ∣ m + h) =
          (Ioc x (2 * x)).filter (fun m => m % q = (q - h % q) % q) := by
        ext m; simp only [mem_filter, and_congr_right_iff]; intro _
        rw [Nat.dvd_iff_mod_eq_zero, Nat.add_mod]
        have hm_lt := Nat.mod_lt m hq_pos
        have hh_lt := Nat.mod_lt h hq_pos
        by_cases hh0 : h % q = 0
        · rw [hh0, Nat.sub_zero, Nat.mod_self, add_zero, Nat.mod_mod]
        · have hh_lt : h % q < q := Nat.mod_lt h hq_pos
          have hh_pos : 0 < h % q := Nat.pos_of_ne_zero hh0
          rw [Nat.mod_eq_of_lt (show q - h % q < q by omega)]; constructor <;> intro hm
          · have hm_lt : m % q < q := Nat.mod_lt m hq_pos
            have hzm : (m % q + h % q) % q = 0 := hm
            by_cases hsum : m % q + h % q < q
            · rw [Nat.mod_eq_of_lt hsum] at hzm; omega
            · have := Nat.mod_eq_sub_mod (show q ≤ m % q + h % q by omega)
              rw [this, Nat.mod_eq_of_lt (by omega)] at hzm; omega
          · rw [Nat.add_mod, hm, Nat.mod_eq_of_lt (show q - h % q < q by omega), Nat.mod_eq_of_lt hh_lt, show q - h % q + h % q = q by omega, Nat.mod_self]
      rw [hfilt]
      have hc := card_congr_Ioc_sub_le x q (q - h % q) hq_pos
      have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
      have hd_gt : (x : ℝ) / (q : ℝ) < ((x / q : ℕ) : ℝ) + 1 := by
        rw [div_lt_iff₀ hq_r]; exact_mod_cast (by rw [mul_comm]; exact Nat.lt_mul_div_succ x hq_pos : x < (x / q + 1) * q)
      have hnat : ((Ioc x (2 * x)).filter (fun m => m % q = (q - h % q) % q)).card < x / q + 2 := by
        exact_mod_cast (show (((Ioc x (2 * x)).filter (fun m => m % q = (q - h % q) % q)).card : ℝ) <
          ((x / q : ℕ) : ℝ) + 2 by linarith [(abs_le.mp hc).2])
      omega
    have hu : ((Ioc x (2 * x)).filter (fun m => q ∣ m ∨ q ∣ m + h)).card ≤ 2 * (x / q + 1) := by
      have : (Ioc x (2 * x)).filter (fun m => q ∣ m ∨ q ∣ m + h) =
          (Ioc x (2 * x)).filter (fun m => q ∣ m) ∪ (Ioc x (2 * x)).filter (fun m => q ∣ m + h) := by
        ext m; simp only [mem_filter, mem_union]; tauto
      rw [this]; exact le_trans (card_union_le _ _) (by omega)
    have hq_r : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_pos
    have h1_le : (1 : ℝ) ≤ 3 * (x : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_r]; dsimp only [q]; push_cast; rw [one_mul]; exact_mod_cast hle
    have hdiv_le : ((x / q : ℕ) : ℝ) ≤ (x : ℝ) / (q : ℝ) := by
      rw [le_div_iff₀ hq_r]; exact_mod_cast Nat.div_mul_le_self x q
    have hu_r : (((Ioc x (2 * x)).filter (fun m => q ∣ m ∨ q ∣ m + h)).card : ℝ) ≤
        2 * (((x / q : ℕ) : ℝ) + 1) := by exact_mod_cast hu
    have hcast : (q : ℝ) = (p : ℝ) ^ e := by dsimp only [q]; push_cast; rfl
    have h2 : 2 * (((x / q : ℕ) : ℝ) + 1) ≤ 12 * (x : ℝ) / (q : ℝ) := by
      have hsum : ((x / q : ℕ) : ℝ) + 1 ≤ 4 * ((x : ℝ) / (q : ℝ)) := by
        have : 3 * (x : ℝ) / (q : ℝ) = 3 * ((x : ℝ) / (q : ℝ)) := by ring
        linarith
      have hmul : 2 * (((x / q : ℕ) : ℝ) + 1) ≤ 8 * ((x : ℝ) / (q : ℝ)) := by linarith
      have h8 : 8 * ((x : ℝ) / (q : ℝ)) ≤ 12 * ((x : ℝ) / (q : ℝ)) := by
        have : (0 : ℝ) ≤ (x : ℝ) / (q : ℝ) := by positivity
        linarith
      have h12 : 12 * ((x : ℝ) / (q : ℝ)) = 12 * (x : ℝ) / (q : ℝ) := by ring
      linarith
    rw [← hcast]; exact le_trans hu_r h2
  -- Sum 1 / p^e over pairs: split into p ≤ x^(1/32) and p > x^(1/32)
  have hsum_pe : ∑ pe ∈ pairs, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) ≤ 6 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by
    let S_lo := pairs.filter (fun pe => (pe.1 : ℝ) ≤ (x : ℝ) ^ (1 / 32 : ℝ))
    let S_hi := pairs.filter (fun pe => (x : ℝ) ^ (1 / 32 : ℝ) < (pe.1 : ℝ))
    have hpart : ∑ pe ∈ pairs, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) =
        (∑ pe ∈ S_lo, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2)) + (∑ pe ∈ S_hi, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2)) := by
      rw [← Finset.sum_filter_add_sum_filter_not pairs (fun pe => (pe.1 : ℝ) ≤ (x : ℝ) ^ (1 / 32 : ℝ))]
      congr 1; refine sum_congr (by ext pe; simp only [S_hi, mem_filter]; constructor <;> rintro ⟨h1, h2⟩ <;> exact ⟨h1, by linarith⟩) fun _ _ => rfl
    rw [hpart]
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlo : ∑ pe ∈ S_lo, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) ≤ 2 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by
      -- For each p ≤ x^(1/32), the smallest valid e satisfies p^e > Y = x^(1/16), so sum ≤ 2/Y
      let K : ℕ := ⌊(x : ℝ) ^ (1 / 32 : ℝ)⌋₊
      have hmaps : ∀ pe ∈ S_lo, pe.1 ∈ Icc 2 K := fun pe hpe => by
        have h1 := mem_filter.mp hpe
        have h2 := mem_product.mp (mem_filter.mp h1.1).1
        exact mem_Icc.mpr ⟨(mem_Icc.mp h2.1).1, Nat.le_floor h1.2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ p ∈ Icc 2 K,
          ∑ pe ∈ S_lo.filter (fun pe => pe.1 = p), (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) ≤ 2 / Y := by
        intro p hp
        let Fp := S_lo.filter (fun pe => pe.1 = p)
        by_cases hne : Fp.Nonempty
        · obtain ⟨⟨p0, e0⟩, hmin_mem, hmin_le⟩ := Fp.exists_min_image Prod.snd hne
          have hp0 : p0 = p := (mem_filter.mp hmin_mem).2
          have hY_lt : Y < (p : ℝ) ^ e0 := by
            have := (mem_filter.mp (mem_filter.mp (mem_filter.mp hmin_mem).1).1).2.2.1
            rwa [hp0] at this
          have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_Icc.mp hp).1
          have hsub : Fp.image Prod.snd ⊆ (range (3 * x + 1)).image (fun j => e0 + j) := by
            intro e he; rcases mem_image.mp he with ⟨pe, hpe, rfl⟩
            have hge : e0 ≤ pe.2 := hmin_le pe hpe
            have hle : pe.2 ≤ 3 * x := (mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hpe).1).1).1).2).2
            exact mem_image.mpr ⟨pe.2 - e0, mem_range.mpr (by omega), by omega⟩
          have h1 : ∑ pe ∈ Fp, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) =
              ∑ e ∈ Fp.image Prod.snd, (1 : ℝ) / ((p : ℝ) ^ e) := by
            rw [Finset.sum_image]
            · refine sum_congr rfl fun pe hpe => by rw [(mem_filter.mp hpe).2]
            · intro a ha b hb hab
              exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
          rw [h1]
          calc ∑ e ∈ Fp.image Prod.snd, (1 : ℝ) / ((p : ℝ) ^ e)
              ≤ ∑ e ∈ (range (3 * x + 1)).image (fun j => e0 + j), (1 : ℝ) / ((p : ℝ) ^ e) :=
                Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
            _ = ∑ j ∈ range (3 * x + 1), (1 : ℝ) / ((p : ℝ) ^ (e0 + j)) := by
                rw [Finset.sum_image (fun a _ b _ h => by omega)]
            _ = (1 / (p : ℝ) ^ e0) * ∑ j ∈ range (3 * x + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
                rw [Finset.mul_sum]; refine sum_congr rfl fun j _ => by rw [pow_add]; ring
            _ ≤ (1 / Y) * 2 := by
                refine mul_le_mul (one_div_le_one_div_of_le (by positivity) hY_lt.le) ?_
                  (sum_nonneg fun _ _ => by positivity) (by positivity)
                have hr1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
                rw [geom_sum_eq (by linarith)]
                have hneg : (((1 : ℝ) / (p : ℝ)) ^ (3 * x + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                    (1 - ((1 : ℝ) / (p : ℝ)) ^ (3 * x + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                  rw [← neg_div_neg_eq]; congr 1 <;> ring
                rw [hneg, div_le_iff₀ (by linarith)]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity) (3 * x + 1)]
            _ = 2 / Y := by ring
        · have : Fp = ∅ := not_nonempty_iff_eq_empty.mp hne
          simp [Fp, this]; positivity
      have hK_le : (K : ℝ) ≤ (x : ℝ) ^ (1 / 32 : ℝ) := Nat.floor_le (by positivity)
      have hY_eq : (x : ℝ) ^ (1 / 32 : ℝ) / Y = (x : ℝ) ^ (-(1 : ℝ) / 32) := by
        dsimp only [Y]; rw [← Real.rpow_sub hx_pos]; congr 1; norm_num
      calc ∑ p ∈ Icc 2 K, ∑ pe ∈ S_lo.filter (fun pe => pe.1 = p), (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2)
          ≤ ∑ _p ∈ Icc 2 K, 2 / Y := sum_le_sum hfib
        _ = ((Icc 2 K).card : ℝ) * (2 / Y) := by rw [Finset.sum_const, nsmul_eq_mul]
        _ ≤ (K : ℝ) * (2 / Y) := mul_le_mul_of_nonneg_right (by exact_mod_cast (show (Icc 2 K).card ≤ K by rw [Nat.card_Icc]; omega)) (by positivity)
        _ ≤ (x : ℝ) ^ (1 / 32 : ℝ) * (2 / Y) := mul_le_mul_of_nonneg_right hK_le (by positivity)
        _ = 2 * ((x : ℝ) ^ (1 / 32 : ℝ) / Y) := by ring
        _ = 2 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by rw [hY_eq]
    have hhi : ∑ pe ∈ S_hi, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) ≤ 4 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by
      let L0 : ℕ := ⌊(x : ℝ) ^ (1 / 32 : ℝ)⌋₊
      have hmaps : ∀ pe ∈ S_hi, pe.1 ∈ Icc (L0 + 1) (3 * x) := fun pe hpe => by
        have h1 := mem_filter.mp hpe
        have h2 := mem_product.mp (mem_filter.mp h1.1).1
        exact mem_Icc.mpr ⟨by have := Nat.floor_lt (show (0 : ℝ) ≤ (x : ℝ) ^ (1 / 32 : ℝ) by positivity) |>.mpr h1.2; omega,
          (mem_Icc.mp h2.1).2⟩
      rw [← Finset.sum_fiberwise_of_maps_to hmaps]
      have hfib : ∀ p ∈ Icc (L0 + 1) (3 * x),
          ∑ pe ∈ S_hi.filter (fun pe => pe.1 = p), (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) ≤ 2 / ((p : ℝ) ^ 2) := by
        intro p hp
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by
          have : (x : ℝ) ^ (1 / 32 : ℝ) < (p : ℝ) := by
            have := (mem_Icc.mp hp).1
            exact (Nat.floor_lt (by positivity)).mp (by omega)
          have hx1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / 32 : ℝ) := Real.one_le_rpow (by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num)
          exact_mod_cast (by
            have : (1 : ℝ) < (p : ℝ) := by linarith
            have : 1 < p := by exact_mod_cast this
            omega : 2 ≤ p)
        let Fp := S_hi.filter (fun pe => pe.1 = p)
        have h1 : ∑ pe ∈ Fp, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) =
            ∑ e ∈ Fp.image Prod.snd, (1 : ℝ) / ((p : ℝ) ^ e) := by
          rw [Finset.sum_image]
          · refine sum_congr rfl fun pe hpe => by rw [(mem_filter.mp hpe).2]
          · intro a ha b hb hab
            exact Prod.ext ((mem_filter.mp ha).2.trans (mem_filter.mp hb).2.symm) hab
        have hsub : Fp.image Prod.snd ⊆ (range (3 * x + 1)).image (fun j => 2 + j) := by
          intro e he; rcases mem_image.mp he with ⟨pe, hpe, rfl⟩
          have ⟨he2, he_le⟩ := mem_Icc.mp (mem_product.mp (mem_filter.mp (mem_filter.mp (mem_filter.mp hpe).1).1).1).2
          exact mem_image.mpr ⟨pe.2 - 2, mem_range.mpr (by omega), by omega⟩
        rw [h1]
        calc ∑ e ∈ Fp.image Prod.snd, (1 : ℝ) / ((p : ℝ) ^ e)
            ≤ ∑ e ∈ (range (3 * x + 1)).image (fun j => 2 + j), (1 : ℝ) / ((p : ℝ) ^ e) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ => by positivity
          _ = (1 / (p : ℝ) ^ 2) * ∑ j ∈ range (3 * x + 1), ((1 : ℝ) / (p : ℝ)) ^ j := by
              rw [Finset.sum_image (fun a _ b _ h => by omega), Finset.mul_sum]
              refine sum_congr rfl fun j _ => by rw [pow_add]; ring
          _ ≤ (1 / (p : ℝ) ^ 2) * 2 := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              have hr1 : (1 : ℝ) / (p : ℝ) ≤ 1 / 2 := by rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
              rw [geom_sum_eq (by linarith)]
              have hneg : (((1 : ℝ) / (p : ℝ)) ^ (3 * x + 1) - 1) / ((1 : ℝ) / (p : ℝ) - 1) =
                  (1 - ((1 : ℝ) / (p : ℝ)) ^ (3 * x + 1)) / (1 - (1 : ℝ) / (p : ℝ)) := by
                rw [← neg_div_neg_eq]; congr 1 <;> ring
              rw [hneg, div_le_iff₀ (by linarith)]; linarith [pow_nonneg (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity) (3 * x + 1)]
          _ = 2 / (p : ℝ) ^ 2 := by ring
      have htele' : ∀ n : ℕ, ∑ p ∈ Icc (L0 + 1) n, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 1 / (L0 : ℝ) := by
        have hL0 : 1 ≤ L0 := Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 32))
        have hsum_t : ∀ m : ℕ,
            ∑ p ∈ Icc (L0 + 1) (L0 + m), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) =
              1 / (L0 : ℝ) - 1 / ((L0 + m : ℕ) : ℝ) := by
          intro m; induction m with
          | zero => simp
          | succ k ih =>
            rw [show L0 + (k + 1) = (L0 + k) + 1 by omega,
              show Icc (L0 + 1) (L0 + k + 1) = insert (L0 + k + 1) (Icc (L0 + 1) (L0 + k)) by
                ext j; simp only [mem_Icc, mem_insert]; omega,
              sum_insert (by simp only [mem_Icc]; omega), ih]
            push_cast; ring
        intro n
        by_cases hn : n ≤ L0
        · have : Icc (L0 + 1) n = ∅ := by ext j; simp only [mem_Icc, notMem_empty, iff_false]; omega
          rw [this, sum_empty]; positivity
        · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (show L0 ≤ n by omega)
          calc ∑ p ∈ Icc (L0 + 1) (L0 + m), (1 : ℝ) / ((p : ℝ) ^ 2)
              ≤ ∑ p ∈ Icc (L0 + 1) (L0 + m), (1 / ((p : ℝ) - 1) - 1 / (p : ℝ)) :=
                sum_le_sum fun p hp => by
                  have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 2 ≤ p by have := (mem_Icc.mp hp).1; omega)
                  have hd : 1 / ((p : ℝ) - 1) - 1 / (p : ℝ) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
                    field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]; ring
                  rw [hd, div_le_div_iff₀ (pow_pos (by linarith) 2) (mul_pos (by linarith) (by linarith))]; nlinarith
            _ = 1 / (L0 : ℝ) - 1 / ((L0 + m : ℕ) : ℝ) := hsum_t m
            _ ≤ 1 / (L0 : ℝ) := by linarith [show (0 : ℝ) ≤ 1 / ((L0 + m : ℕ) : ℝ) by positivity]
      have hL0_pos : 1 ≤ L0 := Nat.le_floor (by simpa using Real.one_le_rpow (show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast (show 1 ≤ x by omega)) (by norm_num : (0 : ℝ) ≤ 1 / 32))
      have hinv_le : 1 / (L0 : ℝ) ≤ 2 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by
        have h1 : (x : ℝ) ^ (1 / 32 : ℝ) / 2 ≤ (L0 : ℝ) := by
          have := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 32 : ℝ))
          have : (1 : ℝ) ≤ (L0 : ℝ) := by exact_mod_cast hL0_pos
          linarith
        have h2 := one_div_le_one_div_of_le (by positivity) h1
        have heq : 1 / ((x : ℝ) ^ (1 / 32 : ℝ) / 2) = 2 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by
          rw [show -(1 : ℝ) / 32 = -((1 : ℝ) / 32) by ring, Real.rpow_neg hx_pos.le]; ring
        linarith
      calc ∑ p ∈ Icc (L0 + 1) (3 * x), ∑ pe ∈ S_hi.filter (fun pe => pe.1 = p), (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2)
          ≤ ∑ p ∈ Icc (L0 + 1) (3 * x), 2 / (p : ℝ) ^ 2 := sum_le_sum hfib
        _ = 2 * ∑ p ∈ Icc (L0 + 1) (3 * x), (1 : ℝ) / ((p : ℝ) ^ 2) := by
            rw [Finset.mul_sum]; refine sum_congr rfl fun p _ => by ring
        _ ≤ 2 * (1 / (L0 : ℝ)) := mul_le_mul_of_nonneg_left (htele' (3 * x)) (by norm_num)
        _ ≤ 4 * (x : ℝ) ^ (-(1 : ℝ) / 32) := by linarith
    -- Adjust final constant (2 + 4 = 6, 12 * 6 = 72 ≤ 100)
    linarith
  have hcard_le : (Bset.card : ℝ) ≤ ∑ pe ∈ pairs, 12 * (x : ℝ) / ((pe.1 : ℝ) ^ pe.2) := by
    have h1 := card_le_card hsub
    have h3 : (Bset.card : ℝ) ≤ ∑ pe ∈ pairs,
        (((Ioc x (2 * x)).filter (fun m => pe.1 ^ pe.2 ∣ m ∨ pe.1 ^ pe.2 ∣ m + h)).card : ℝ) := by
      exact_mod_cast le_trans h1 Finset.card_biUnion_le
    exact le_trans h3 (sum_le_sum hcount)
  have hx_mul : (x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 32) = (x : ℝ) ^ (31 / 32 : ℝ) := by
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    conv_lhs => arg 1; rw [← Real.rpow_one (x : ℝ)]
    rw [← Real.rpow_add hx_pos]; congr 1; norm_num
  calc (Bset.card : ℝ)
      ≤ 12 * (x : ℝ) * ∑ pe ∈ pairs, (1 : ℝ) / ((pe.1 : ℝ) ^ pe.2) := by
        rw [Finset.mul_sum]
        exact le_trans hcard_le (sum_le_sum fun pe _ => by ring_nf; exact le_rfl)
    _ ≤ 12 * (x : ℝ) * (6 * (x : ℝ) ^ (-(1 : ℝ) / 32)) :=
        mul_le_mul_of_nonneg_left hsum_pe (by positivity)
    _ = 72 * ((x : ℝ) * (x : ℝ) ^ (-(1 : ℝ) / 32)) := by ring
    _ = 72 * (x : ℝ) ^ (31 / 32 : ℝ) := by rw [hx_mul]
    _ ≤ 100 * (x : ℝ) ^ (31 / 32 : ℝ) := by nlinarith [Real.rpow_nonneg (Nat.cast_nonneg x) (31 / 32 : ℝ)]

end Helpers3
/-! ### Part 4: Smooth-tail bound, prime decomposition, and main theorem -/

section Helpers4
open scoped Classical

open Finset

private lemma Lambda_bound_all (x r : ℕ) (hx : 10000 ≤ x) (hr1 : 1 ≤ r)
    (hr_hi : (r : ℝ) ≤ Real.log (x : ℝ) / 4) :
    let δ : ℝ := if 16 ≤ r then (r : ℝ) / (4 * Real.log (x : ℝ)) else 0
    let z : ℕ := ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊
    let w : ℕ → ℝ := fun p => if p = 2 then 1 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2
    ∑ p ∈ primesUpTo z, w p * ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ - 1)) ≤
      Real.log (Real.log (x : ℝ)) + 30 := by
  intro δ z w
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx_ge1 : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast (show 1 ≤ x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  have hδ_nn : 0 ≤ δ := by dsimp only [δ]; split_ifs <;> positivity
  have hδ_le : δ ≤ (r : ℝ) / (4 * Real.log (x : ℝ)) := by
    dsimp only [δ]; split_ifs; exact le_rfl; positivity
  have hxr_ge2 : (2 : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) := by
    rw [Real.rpow_def_of_pos hx_pos]
    have h4 : (4 : ℝ) ≤ Real.log (x : ℝ) / (r : ℝ) := by
      rw [le_div_iff₀ (by positivity)]; linarith
    have : (4 : ℝ) ≤ Real.log (x : ℝ) * (1 / (r : ℝ)) := by ring_nf at h4 ⊢; linarith
    linarith [Real.add_one_le_exp (Real.log (x : ℝ) * (1 / (r : ℝ)))]
  have hz_ge2 : 2 ≤ z := Nat.le_floor hxr_ge2
  have hz_le_x : z ≤ x := by
    have h1 : (x : ℝ) ^ (1 / (r : ℝ)) ≤ (x : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (x : ℝ)]
      refine Real.rpow_le_rpow_of_exponent_le hx_ge1 ?_
      rw [div_le_one (by positivity)]; exact_mod_cast hr1
    exact Nat.floor_le_of_le h1
  have hp_pow_δ : ∀ p ∈ primesUpTo z, (p : ℝ) ^ δ ≤ Real.exp (1 / 4 : ℝ) := by
    intro p hp
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
    have hp_le_xr : (p : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) :=
      le_trans (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log (x : ℝ) / (r : ℝ) := by
      have := Real.log_le_log hp_pos hp_le_xr
      rw [Real.log_rpow hx_pos] at this; ring_nf at this ⊢; linarith
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast (mem_filter.mp hp).2.one_le)
    rw [Real.rpow_def_of_pos hp_pos]
    refine Real.exp_le_exp.mpr ?_
    calc Real.log (p : ℝ) * δ
        ≤ (Real.log (x : ℝ) / (r : ℝ)) * ((r : ℝ) / (4 * Real.log (x : ℝ))) :=
          mul_le_mul hlogp_le hδ_le hδ_nn (div_nonneg hlogx_pos.le (by positivity))
      _ = 1 / 4 := by field_simp [hlogx_pos.ne', (show (r : ℝ) ≠ 0 by positivity)]
  have hterm : ∀ p ∈ primesUpTo z,
      w p * ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ - 1)) ≤
        (1 : ℝ) / (p : ℝ) + 6 * δ * (Real.log (p : ℝ) / (p : ℝ)) +
          16 * ((1 : ℝ) / ((p : ℝ) ^ 2)) := by
    intro p hp
    have hpr := (mem_filter.mp hp).2
    have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr hpr.pos
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hpr.two_le
    let q : ℝ := (p : ℝ) ^ (δ - 1)
    have hq_nn : 0 ≤ q := by positivity
    have hq_eq : q = (p : ℝ) ^ δ / (p : ℝ) := by
      dsimp only [q]; rw [Real.rpow_sub hp_pos, Real.rpow_one]
    have hq_le_p : q ≤ 1.3 / (p : ℝ) := by
      rw [hq_eq]; exact div_le_div_of_nonneg_right (le_trans (hp_pow_δ p hp) exp_quarter_lt.le) hp_pos.le
    have hq_lt1 : q < 1 := by
      have : 1.3 / (p : ℝ) ≤ 1.3 / 2 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp2
      linarith
    have hgeom : ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ - 1)) ≤ q / (1 - q) := by
      have heq : ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ - 1)) =
          q * ∑ j ∈ range (3 * x), q ^ j := by
        rw [Finset.mul_sum]
        refine Finset.sum_bij (fun e _ => e - 1) ?_ ?_ ?_ ?_
        · intro e he; rw [mem_Icc] at he; rw [mem_range]; omega
        · intro a ha b hb hab; rw [mem_Icc] at ha hb; omega
        · intro j hj; rw [mem_range] at hj; exact ⟨j + 1, mem_Icc.mpr ⟨by omega, by omega⟩, by omega⟩
        · intro e he
          have he1 : 1 ≤ e := (mem_Icc.mp he).1
          rw [← pow_succ', show e - 1 + 1 = e by omega]
          dsimp only [q]
          rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, mul_comm]
      rw [heq, geom_sum_eq hq_lt1.ne]
      have hneg : (q ^ (3 * x) - 1) / (q - 1) = (1 - q ^ (3 * x)) / (1 - q) := by
        rw [← neg_div_neg_eq]; congr 1 <;> ring
      rw [hneg]
      calc q * ((1 - q ^ (3 * x)) / (1 - q))
          ≤ q * (1 / (1 - q)) := mul_le_mul_of_nonneg_left
            (div_le_div_of_nonneg_right (by linarith [pow_nonneg hq_nn (3 * x)]) (by linarith)) hq_nn
        _ = q / (1 - q) := by ring
    by_cases hp_eq2 : p = 2
    · subst hp_eq2
      have hq2 : q ≤ 0.65 := by linarith [show (1.3 : ℝ) / (2 : ℝ) = 0.65 by norm_num]
      have hrat2 : q / (1 - q) ≤ 2 := by rw [div_le_iff₀ (by linarith)]; linarith
      have hlog2_nn : 0 ≤ Real.log (2 : ℝ) := Real.log_nonneg (by norm_num)
      dsimp only [w]; rw [if_pos rfl, one_mul]
      have : (1 : ℝ) / (2 : ℝ) + 16 * ((1 : ℝ) / ((2 : ℝ) ^ 2)) = 4.5 := by norm_num
      push_cast; linarith [show 0 ≤ 6 * δ * (Real.log (2 : ℝ) / 2) by positivity]
    · have hp3 : (3 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 3 ≤ p by have := hpr.two_le; omega)
      have hq_half : q ≤ 1 / 2 := by
        have : 1.3 / (p : ℝ) ≤ 1.3 / 3 := div_le_div_of_nonneg_left (by norm_num) (by norm_num) hp3
        linarith
      have hgeom2 : q / (1 - q) ≤ q + 4 / (p : ℝ) ^ 2 := by
        have h1 : q / (1 - q) = q + q ^ 2 / (1 - q) := by field_simp [show 1 - q ≠ 0 by linarith]; ring
        have h2 : q ^ 2 / (1 - q) ≤ 2 * q ^ 2 := by rw [div_le_iff₀ (by linarith)]; nlinarith
        have h3 : 2 * q ^ 2 ≤ 4 / (p : ℝ) ^ 2 := by
          have : q ^ 2 ≤ (1.3 / (p : ℝ)) ^ 2 := pow_le_pow_left₀ hq_nn hq_le_p 2
          rw [div_pow] at this
          have h1 : (1.3 : ℝ) ^ 2 / (p : ℝ) ^ 2 ≤ 2 / (p : ℝ) ^ 2 :=
            div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (p : ℝ))
          have h2 : 2 * (2 / (p : ℝ) ^ 2) = 4 / (p : ℝ) ^ 2 := by ring
          linarith
        linarith
      have hq_lin : q ≤ 1 / (p : ℝ) + 2 * δ * (Real.log (p : ℝ) / (p : ℝ)) := by
        have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
        have hlogp_le : Real.log (p : ℝ) * δ ≤ 1 / 4 := by
          have hp_le_xr : (p : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) :=
            le_trans (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2) (Nat.floor_le (by positivity))
          have hlp := Real.log_le_log hp_pos hp_le_xr
          rw [Real.log_rpow hx_pos] at hlp
          calc Real.log (p : ℝ) * δ
              ≤ (Real.log (x : ℝ) * (1 / (r : ℝ))) * ((r : ℝ) / (4 * Real.log (x : ℝ))) :=
                mul_le_mul (by rwa [mul_comm] at hlp) hδ_le hδ_nn (by positivity)
            _ = 1 / 4 := by field_simp [hlogx_pos.ne', (show (r : ℝ) ≠ 0 by positivity)]
        have hexp : (p : ℝ) ^ δ - 1 ≤ 2 * (Real.log (p : ℝ) * δ) := by
          rw [Real.rpow_def_of_pos hp_pos]
          exact exp_sub_one_le_two_mul (mul_nonneg hlogp_nn hδ_nn) (by linarith)
        rw [hq_eq]
        have : ((p : ℝ) ^ δ - 1) / (p : ℝ) ≤ 2 * (Real.log (p : ℝ) * δ) / (p : ℝ) :=
          div_le_div_of_nonneg_right hexp hp_pos.le
        have heq1 : (p : ℝ) ^ δ / (p : ℝ) = 1 / (p : ℝ) + ((p : ℝ) ^ δ - 1) / (p : ℝ) := by ring
        have heq2 : 2 * (Real.log (p : ℝ) * δ) / (p : ℝ) = 2 * δ * (Real.log (p : ℝ) / (p : ℝ)) := by ring
        linarith
      have hw_le4 : w p ≤ 1 + 4 / (p : ℝ) := by
        dsimp only [w]; rw [if_neg hp_eq2]
        have h1 : ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 - 1 = (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 := by
          field_simp [show (p : ℝ) - 1 ≠ 0 by linarith]; ring
        have h2 : (2 * (p : ℝ) - 1) / ((p : ℝ) - 1) ^ 2 ≤ 4 / (p : ℝ) := by
          rw [div_le_div_iff₀ (pow_pos (show (0 : ℝ) < (p : ℝ) - 1 by linarith) 2) hp_pos]; nlinarith
        linarith
      have hw_le3 : w p ≤ 3 := by
        dsimp only [w]; rw [if_neg hp_eq2]
        have : (p : ℝ) / ((p : ℝ) - 1) ≤ 3 / 2 := by
          rw [div_le_div_iff₀ (by linarith) (by norm_num)]; linarith
        nlinarith [div_nonneg (Nat.cast_nonneg p) (show (0 : ℝ) ≤ (p : ℝ) - 1 by linarith)]
      have hw_nn : 0 ≤ w p := by dsimp only [w]; rw [if_neg hp_eq2]; positivity
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
      calc w p * ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ - 1))
          ≤ w p * (1 / (p : ℝ) + 2 * δ * (Real.log (p : ℝ) / (p : ℝ)) + 4 / (p : ℝ) ^ 2) :=
            mul_le_mul_of_nonneg_left (le_trans hgeom (le_trans hgeom2 (by linarith))) hw_nn
        _ = w p * (1 / (p : ℝ)) + w p * (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) +
              w p * (4 / (p : ℝ) ^ 2) := by ring
        _ ≤ (1 + 4 / (p : ℝ)) * (1 / (p : ℝ)) + 3 * (2 * δ * (Real.log (p : ℝ) / (p : ℝ))) +
              3 * (4 / (p : ℝ) ^ 2) := by
            have ha := mul_le_mul_of_nonneg_right hw_le4 (show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity)
            have hb := mul_le_mul_of_nonneg_right hw_le3 (show (0 : ℝ) ≤ 2 * δ * (Real.log (p : ℝ) / (p : ℝ)) by positivity)
            have hc := mul_le_mul_of_nonneg_right hw_le3 (show (0 : ℝ) ≤ 4 / (p : ℝ) ^ 2 by positivity)
            linarith
        _ = 1 / (p : ℝ) + 6 * δ * (Real.log (p : ℝ) / (p : ℝ)) + 16 * (1 / (p : ℝ) ^ 2) := by ring
  have hsum := sum_le_sum hterm
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hsum
  have h1 : M z ≤ Real.log (Real.log (x : ℝ)) + 10 := by
    refine le_trans (M_le_log_log z hz_ge2) ?_
    have hz_log : 0 < Real.log (z : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < z by omega))
    have hlog_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) :=
      Real.log_le_log (by positivity) (by exact_mod_cast hz_le_x)
    linarith [Real.log_le_log hz_log hlog_le]
  have h2 : 6 * δ * ∑ p ∈ primesUpTo z, Real.log (p : ℝ) / (p : ℝ) ≤ 3 := by
    have hcheb := chebyshev_S_le z (by omega)
    have hz_log_le : Real.log (z : ℝ) ≤ Real.log (x : ℝ) / (r : ℝ) := by
      have hz_le_xr : (z : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) := Nat.floor_le (by positivity)
      have := Real.log_le_log (by positivity) hz_le_xr
      rw [Real.log_rpow hx_pos] at this; ring_nf at this ⊢; linarith
    have hmul := mul_le_mul_of_nonneg_left (le_trans hcheb (by linarith : Real.log (z : ℝ) + 2 ≤ Real.log (x : ℝ) / (r : ℝ) + 2))
      (show 0 ≤ 6 * δ by positivity)
    have hstep : 6 * δ * (Real.log (x : ℝ) / (r : ℝ) + 2) ≤
        6 * ((r : ℝ) / (4 * Real.log (x : ℝ))) * (Real.log (x : ℝ) / (r : ℝ) + 2) :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hδ_le (by norm_num)) (by positivity)
    have hsimp : 6 * ((r : ℝ) / (4 * Real.log (x : ℝ))) * (Real.log (x : ℝ) / (r : ℝ) + 2) =
        3 / 2 + 3 * (r : ℝ) / Real.log (x : ℝ) := by
      field_simp [hlogx_pos.ne', (show (r : ℝ) ≠ 0 by positivity)]; ring
    have hfrac : 3 * (r : ℝ) / Real.log (x : ℝ) ≤ 3 / 4 := by
      rw [div_le_iff₀ hlogx_pos]; linarith
    linarith
  have h3 : 16 * ∑ p ∈ primesUpTo z, (1 : ℝ) / ((p : ℝ) ^ 2) ≤ 8 := by
    linarith [sum_inv_prime_sq_le z]
  change ∑ p ∈ primesUpTo z, w p * _ ≤ M z + _ + _ at hsum
  linarith

private lemma tail_smooth_bound (x R₀ : ℕ) (hx : 10000 ≤ x) (hR₀_lo : 16 ≤ R₀)
    (hR₀_ge : 200 * Real.log (Real.log (x : ℝ)) ≤ (R₀ : ℝ))
    (hR₀_hi : (R₀ : ℝ) ≤ Real.log (x : ℝ) / 4) :
    let z₀ : ℕ := ⌊(x : ℝ) ^ (1 / (R₀ : ℝ))⌋₊
    (((Ioc x (3 * x)).filter (fun n => ∃ d : ℕ, d ∣ n ∧
        (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo z₀)).card : ℝ) ≤
      5 * Real.exp 30 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by
  intro z₀
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
  let δ₀ : ℝ := (R₀ : ℝ) / (4 * Real.log (x : ℝ))
  have hδ₀_nn : 0 ≤ δ₀ := by positivity
  let Dset : Finset ℕ := (Icc 1 (3 * x)).filter (fun d : ℕ => (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧
      d.primeFactors ⊆ primesUpTo z₀)
  let Tset := (Ioc x (3 * x)).filter (fun n => ∃ d : ℕ, d ∣ n ∧
      (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo z₀)
  have hsub : Tset ⊆ Dset.biUnion (fun d => (Ioc x (3 * x)).filter (fun n => d ∣ n)) := by
    intro n hn
    obtain ⟨hn_ioc, d, hd_dvd, hdx, hd_sm⟩ := mem_filter.mp hn
    have ⟨hn1, hn2⟩ := mem_Ioc.mp hn_ioc
    have hd_pos : 0 < d := Nat.pos_of_ne_zero fun h0 => by rw [h0, zero_dvd_iff] at hd_dvd; omega
    have hd_le : d ≤ 3 * x := le_trans (Nat.le_of_dvd (by omega) hd_dvd) hn2
    exact mem_biUnion.mpr ⟨d, mem_filter.mpr ⟨mem_Icc.mpr ⟨hd_pos, hd_le⟩, hdx, hd_sm⟩,
      mem_filter.mpr ⟨hn_ioc, hd_dvd⟩⟩
  have hdiv_card : ∀ d ∈ Dset, (((Ioc x (3 * x)).filter (fun n => d ∣ n)).card : ℝ) ≤
      5 * (x : ℝ) / (d : ℝ) := by
    intro d hd
    have ⟨hd_pos, hd_le⟩ := mem_Icc.mp (mem_filter.mp hd).1
    have hsub_d : (Ioc x (3 * x)).filter (fun n => d ∣ n) ⊆
        (Icc 1 (3 * x / d)).image (fun k => k * d) := by
      intro n hn
      obtain ⟨hn_ioc, k, rfl⟩ := mem_filter.mp hn
      have ⟨hn1, hn2⟩ := mem_Ioc.mp hn_ioc
      refine mem_image.mpr ⟨k, mem_Icc.mpr ⟨?_, ?_⟩, mul_comm k d⟩
      · exact Nat.pos_of_ne_zero fun hk0 => by rw [hk0, mul_zero] at hn1; exact not_lt_of_ge (Nat.zero_le x) hn1
      · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hn2)
    have hc := le_trans (card_le_card hsub_d)
      (by rw [card_image_of_injective _ (fun _ _ h => Nat.eq_of_mul_eq_mul_right hd_pos h), Nat.card_Icc])
    have hdiv_le : ((3 * x / d : ℕ) : ℝ) ≤ 3 * (x : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ (Nat.cast_pos.mpr hd_pos)]; exact_mod_cast Nat.div_mul_le_self (3 * x) d
    have hcr : (((Ioc x (3 * x)).filter (fun n => d ∣ n)).card : ℝ) ≤ ((3 * x / d : ℕ) : ℝ) := by
      exact_mod_cast hc
    have h35 : 3 * (x : ℝ) / (d : ℝ) ≤ 5 * (x : ℝ) / (d : ℝ) :=
      div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg d)
    linarith
  have hrankin : ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ) ≤
      Real.exp (-(R₀ : ℝ) / 64) * ∑ d ∈ (Icc 1 (3 * x)).filter (fun d => d.primeFactors ⊆ primesUpTo z₀),
        (d : ℝ) ^ (δ₀ - 1) := by
    rw [Finset.mul_sum]
    calc ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ)
        ≤ ∑ d ∈ Dset, Real.exp (-(R₀ : ℝ) / 64) * (d : ℝ) ^ (δ₀ - 1) := by
          refine sum_le_sum fun d hd => ?_
          have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
          have hgt : (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) := (mem_filter.mp hd).2.1
          have hpow_ge : Real.exp ((R₀ : ℝ) / 64) ≤ (d : ℝ) ^ δ₀ := by
            have h1 := Real.rpow_le_rpow (by positivity) hgt.le hδ₀_nn
            rw [← Real.rpow_mul hx_pos.le] at h1
            have heq : (x : ℝ) ^ ((1 / 16 : ℝ) * δ₀) = Real.exp ((R₀ : ℝ) / 64) := by
              rw [Real.rpow_def_of_pos hx_pos]; congr 1
              dsimp only [δ₀]; field_simp [hlogx_pos.ne']; ring
            rwa [heq] at h1
          have h1 : (1 : ℝ) ≤ Real.exp (-(R₀ : ℝ) / 64) * (d : ℝ) ^ δ₀ := by
            have := mul_le_mul_of_nonneg_left hpow_ge (Real.exp_pos (-(R₀ : ℝ) / 64)).le
            rw [← Real.exp_add, show -(R₀ : ℝ) / 64 + (R₀ : ℝ) / 64 = 0 by ring, Real.exp_zero] at this
            exact this
          have hrp : (d : ℝ) ^ (δ₀ - 1) = (d : ℝ) ^ δ₀ / (d : ℝ) := by
            rw [Real.rpow_sub hd_pos, Real.rpow_one]
          rw [hrp, show Real.exp (-(R₀ : ℝ) / 64) * ((d : ℝ) ^ δ₀ / (d : ℝ)) =
            (Real.exp (-(R₀ : ℝ) / 64) * (d : ℝ) ^ δ₀) / (d : ℝ) by ring]
          exact div_le_div_of_nonneg_right h1 hd_pos.le
      _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (fun d hd =>
            mem_filter.mpr ⟨(mem_filter.mp hd).1, (mem_filter.mp hd).2.2⟩) (fun _ _ _ => by positivity)
  have heuler : ∑ d ∈ (Icc 1 (3 * x)).filter (fun d => d.primeFactors ⊆ primesUpTo z₀),
        (d : ℝ) ^ (δ₀ - 1) ≤ Real.exp (Real.log (Real.log (x : ℝ)) + 30) := by
    let P₀ := primesUpTo z₀
    have hprod_le : ∑ d ∈ (Icc 1 (3 * x)).filter (fun d => d.primeFactors ⊆ P₀),
          (d : ℝ) ^ (δ₀ - 1) ≤
        ∏ p ∈ P₀, (1 + ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1))) := by
      have hrew : ∀ p ∈ P₀, 1 + ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1)) =
          ∑ e ∈ range (3 * x + 1), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1)) := by
        intro p _
        have hs : range (3 * x + 1) = insert 0 (Icc 1 (3 * x)) := by
          ext k; simp only [mem_range, mem_insert, mem_Icc]; omega
        rw [hs, sum_insert (by simp)]; simp
      rw [Finset.prod_congr rfl hrew, Finset.prod_sum]
      let Φ : ℕ → ∀ p ∈ P₀, ℕ := fun d p _ => d.factorization p
      let F := (Icc 1 (3 * x)).filter (fun d => d.primeFactors ⊆ P₀)
      have hΦ_mem : ∀ d ∈ F, Φ d ∈ P₀.pi (fun _ => range (3 * x + 1)) := by
        intro d hd; rw [mem_pi]; intro p hp; rw [mem_range]
        have ⟨hd1, hd2⟩ := mem_Icc.mp (mem_filter.mp hd).1
        have hpr := (mem_filter.mp hp).2
        exact lt_of_lt_of_le Nat.lt_two_pow_self
          (le_trans (Nat.pow_le_pow_left hpr.two_le _) (le_trans (Nat.le_of_dvd hd1 (Nat.ordProj_dvd d p)) (le_trans hd2 (Nat.le_succ (3 * x)))))
      have hΦ_inj : Set.InjOn Φ (F : Set ℕ) := by
        intro a ha b hb hab
        have ha0 : a ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp ha).1).1
        have hb0 : b ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hb).1).1
        apply Nat.factorization_inj ha0 hb0; ext p
        by_cases hp : p ∈ P₀
        · exact congrFun (congrFun hab p) hp
        · have hpa : p ∉ a.primeFactors := fun h' => hp ((mem_filter.mp ha).2 h')
          have hpb : p ∉ b.primeFactors := fun h' => hp ((mem_filter.mp hb).2 h')
          rw [Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpa),
            Finsupp.notMem_support_iff.mp (by simpa [Nat.support_factorization] using hpb)]
      have hval : ∀ d ∈ F,
          ∏ p ∈ P₀.attach, (p.1 : ℝ) ^ (((Φ d p.1 p.2 : ℕ) : ℝ) * (δ₀ - 1)) = (d : ℝ) ^ (δ₀ - 1) := by
        intro d hd
        have hd0 : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
        change ∏ p ∈ P₀.attach, (p.1 : ℝ) ^ ((d.factorization p.1 : ℝ) * (δ₀ - 1)) = _
        rw [Finset.prod_attach P₀ (fun p => (p : ℝ) ^ ((d.factorization p : ℝ) * (δ₀ - 1)))]
        have hpn : ∏ p ∈ P₀, p ^ d.factorization p = d := by
          calc ∏ p ∈ P₀, p ^ d.factorization p
              = ∏ p ∈ d.primeFactors, p ^ d.factorization p := by
                rw [← Finset.prod_subset (mem_filter.mp hd).2]
                intro p _ hp; simp [Finsupp.notMem_support_iff.mp (show p ∉ d.factorization.support by simpa only [Nat.support_factorization] using hp)]
            _ = d := by
                simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hd0
        have hcast : (d : ℝ) ^ (δ₀ - 1) = (∏ p ∈ P₀, ((p : ℝ) ^ d.factorization p)) ^ (δ₀ - 1) := by
          congr 1; conv_lhs => rw [← hpn]
          rw [Nat.cast_prod]; refine prod_congr rfl fun p _ => by push_cast; rfl
        rw [hcast, ← Real.finset_prod_rpow _ _ (fun _ _ => by positivity)]
        refine prod_congr rfl fun p _ => by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      calc ∑ d ∈ F, (d : ℝ) ^ (δ₀ - 1)
          = ∑ d ∈ F, ∏ p ∈ P₀.attach, (p.1 : ℝ) ^ (((Φ d p.1 p.2 : ℕ) : ℝ) * (δ₀ - 1)) :=
            sum_congr rfl fun d hd => (hval d hd).symm
        _ = ∑ g ∈ F.image Φ, ∏ p ∈ P₀.attach, (p.1 : ℝ) ^ (((g p.1 p.2 : ℕ) : ℝ) * (δ₀ - 1)) := by
            rw [Finset.sum_image hΦ_inj]
        _ ≤ ∑ g ∈ P₀.pi (fun _ => range (3 * x + 1)),
              ∏ p ∈ P₀.attach, (p.1 : ℝ) ^ (((g p.1 p.2 : ℕ) : ℝ) * (δ₀ - 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg (fun g hg => by
              rcases mem_image.mp hg with ⟨d, hd, rfl⟩; exact hΦ_mem d hd)
              (fun _ _ _ => prod_nonneg fun _ _ => by positivity)
    have hexp_le : ∏ p ∈ P₀, (1 + ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1))) ≤
        Real.exp (∑ p ∈ P₀, ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1))) := by
      rw [Real.exp_sum]
      exact prod_le_prod (fun _ _ => by positivity) fun p _ => by linarith [Real.add_one_le_exp (∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1)))]
    have hlam := Lambda_bound_all x R₀ hx (by omega) hR₀_hi
    dsimp only at hlam
    rw [if_pos hR₀_lo] at hlam
    have hsum_le : ∑ p ∈ P₀, ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1)) ≤
        ∑ p ∈ P₀, (if p = 2 then 1 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2) *
          ∑ e ∈ Icc 1 (3 * x), (p : ℝ) ^ ((e : ℝ) * (δ₀ - 1)) := by
      refine sum_le_sum fun p hp => ?_
      have hge1 : (1 : ℝ) ≤ if p = 2 then 1 else ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 := by
        split_ifs
        · exact le_rfl
        · have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (mem_filter.mp hp).2.two_le
          have : (1 : ℝ) ≤ (p : ℝ) / ((p : ℝ) - 1) := by rw [le_div_iff₀ (by linarith)]; linarith
          nlinarith
      nlinarith [sum_nonneg fun e (_ : e ∈ Icc 1 (3 * x)) => (Real.rpow_nonneg (Nat.cast_nonneg p) ((e : ℝ) * (δ₀ - 1)))]
    exact le_trans hprod_le (le_trans hexp_le (Real.exp_le_exp.mpr (le_trans hsum_le hlam)))
  have hcard_le : (Tset.card : ℝ) ≤ 5 * (x : ℝ) * ∑ d ∈ Dset, (1 : ℝ) / (d : ℝ) := by
    have h1 : (Tset.card : ℝ) ≤ ∑ d ∈ Dset, (((Ioc x (3 * x)).filter (fun n => d ∣ n)).card : ℝ) := by
      exact_mod_cast le_trans (card_le_card hsub) Finset.card_biUnion_le
    rw [Finset.mul_sum]
    exact le_trans h1 (sum_le_sum fun d hd => by
      calc (((Ioc x (3 * x)).filter (fun n => d ∣ n)).card : ℝ)
          ≤ 5 * (x : ℝ) / (d : ℝ) := hdiv_card d hd
        _ = 5 * (x : ℝ) * ((1 : ℝ) / (d : ℝ)) := by ring)
  have hexp_fin : Real.exp (-(R₀ : ℝ) / 64) * Real.exp (Real.log (Real.log (x : ℝ)) + 30) ≤
      Real.exp 30 / (Real.log (x : ℝ)) ^ 2 := by
    rw [← Real.exp_add]
    have hexp_le : -(R₀ : ℝ) / 64 + (Real.log (Real.log (x : ℝ)) + 30) ≤ 30 - 2 * Real.log (Real.log (x : ℝ)) := by
      linarith
    refine le_trans (Real.exp_le_exp.mpr hexp_le) ?_
    rw [Real.exp_sub, show (2 : ℝ) * Real.log (Real.log (x : ℝ)) = ((2 : ℕ) : ℝ) * Real.log (Real.log (x : ℝ)) by norm_num,
      Real.exp_nat_mul, Real.exp_log (Real.log_pos (by exact_mod_cast (show 1 < x by omega)))]
  calc (Tset.card : ℝ)
      ≤ 5 * (x : ℝ) * (Real.exp (-(R₀ : ℝ) / 64) * Real.exp (Real.log (Real.log (x : ℝ)) + 30)) :=
        le_trans hcard_le (mul_le_mul_of_nonneg_left (le_trans hrankin
          (mul_le_mul_of_nonneg_left heuler (Real.exp_pos _).le)) (by positivity))
    _ ≤ 5 * (x : ℝ) * (Real.exp 30 / (Real.log (x : ℝ)) ^ 2) :=
        mul_le_mul_of_nonneg_left hexp_fin (by positivity)
    _ = 5 * Real.exp 30 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 := by ring

private lemma decompose_one (x R₀ n : ℕ) (hx : 16 ≤ x) (hR₀ : 16 ≤ R₀)
    (h3 : (3 : ℝ) < (x : ℝ) ^ (1 / ((R₀ : ℝ) + 1)))
    (hn : n ∈ Ioc x (3 * x))
    (hnot_bad : ¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ (x : ℝ) ^ (1 / 16 : ℝ) < (p : ℝ) ^ e ∧ p ^ e ∣ n)
    (hnot_tail : ¬ ∃ d : ℕ, d ∣ n ∧ (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧
        d.primeFactors ⊆ primesUpTo ⌊(x : ℝ) ^ (1 / (R₀ : ℝ))⌋₊) :
    ∃ r d : ℕ, 1 ≤ r ∧ r ≤ R₀ ∧ 1 ≤ d ∧ (d : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) ∧ d ∣ n ∧
      Nat.Coprime d (n / d) ∧
      (16 ≤ r → (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊) ∧
      (∀ p ∈ (n / d).primeFactors, (x : ℝ) ^ (1 / ((r : ℝ) + 1)) < (p : ℝ)) ∧
      (n / d).primeFactors.card ≤ r + 2 := by
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
  have ⟨hn_gt, hn_le⟩ := mem_Ioc.mp hn
  have hn0 : n ≠ 0 := by omega
  let ps : List ℕ := n.primeFactors.sort (· ≤ ·)
  have hlen : ps.length = n.primeFactors.card := Finset.length_sort _
  have hsorted : ps.Pairwise (· < ·) := by
    have hs := Finset.pairwise_sort n.primeFactors (· ≤ ·)
    have hnd := Finset.sort_nodup (r := (· ≤ ·)) n.primeFactors
    exact List.pairwise_iff_getElem.mpr fun i j hi hj hij =>
      lt_of_le_of_ne (List.pairwise_iff_getElem.mp hs i j hi hj hij)
        ((List.nodup_iff_injective_getElem.mp hnd).ne (Fin.ne_of_lt (show (⟨i, hi⟩ : Fin ps.length) < ⟨j, hj⟩ from hij)))
  have hmem_ps : ∀ p, p ∈ ps ↔ p ∈ n.primeFactors := fun p => Finset.mem_sort _
  let pref : ℕ → ℕ := fun i => ∏ p ∈ (ps.take i).toFinset, p ^ n.factorization p
  have hpref_pos : ∀ i, 0 < pref i := fun i => prod_pos fun p hp => by
    have hp_mem : p ∈ n.primeFactors := (hmem_ps p).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
    exact pow_pos (Nat.prime_of_mem_primeFactors hp_mem).pos _
  have hpref_zero : pref 0 = 1 := by simp [pref]
  have hpref_full : pref ps.length = n := by
    dsimp only [pref]
    rw [List.take_length]
    have hset : ps.toFinset = n.primeFactors := by ext p; simp [hmem_ps]
    rw [hset]
    exact Nat.prod_factorization_pow_eq_self hn0
  have hpref_dvd : ∀ i, pref i ∣ n := fun i => by
    have hsub : (ps.take i).toFinset ⊆ n.primeFactors := fun p hp =>
      (hmem_ps p).mp (List.mem_of_mem_take (List.mem_toFinset.mp hp))
    exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ _ hsub)
      (dvd_of_eq (Nat.prod_factorization_pow_eq_self hn0))
  have hpref_step : ∀ i (hi : i < ps.length),
      pref (i + 1) = pref i * ps[i] ^ n.factorization ps[i] := by
    intro i hi
    have htake : ps.take (i + 1) = ps.take i ++ [ps[i]] := List.take_succ_eq_append_getElem hi
    have hnot : ps[i] ∉ (ps.take i).toFinset := by
      rw [List.mem_toFinset, List.mem_iff_getElem]
      rintro ⟨j, hj, hjeq⟩
      have hj_lt : j < i := by
        rw [List.length_take] at hj; omega
      have hget : (ps.take i)[j] = ps[j] := List.getElem_take
      rw [hget] at hjeq
      exact absurd hjeq (ne_of_lt (List.pairwise_iff_getElem.mp hsorted j i (by omega) hi hj_lt))
    dsimp only [pref]
    rw [htake, List.toFinset_append, show [ps[i]].toFinset = {ps[i]} by simp, Finset.union_comm,
      ← Finset.insert_eq, Finset.prod_insert hnot, mul_comm]
  let valid := (range (ps.length + 1)).filter (fun i => (pref i : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ))
  have h0_mem : 0 ∈ valid := mem_filter.mpr ⟨mem_range.mpr (by omega), by
    rw [hpref_zero]; push_cast; exact Real.one_le_rpow hx_gt1.le (by norm_num)⟩
  let j := valid.max' ⟨0, h0_mem⟩
  have hj_mem : j ∈ valid := Finset.max'_mem valid ⟨0, h0_mem⟩
  have hj_le_x8 : (pref j : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := (mem_filter.mp hj_mem).2
  have hj_lt_len : j < ps.length := by
    have h1 : j ≤ ps.length := by have := mem_range.mp (mem_filter.mp hj_mem).1; omega
    by_contra hge
    have hjeq : j = ps.length := by omega
    rw [hjeq, hpref_full] at hj_le_x8
    have hx8_lt : (x : ℝ) ^ (1 / 8 : ℝ) < (x : ℝ) := by
      conv_rhs => rw [← Real.rpow_one (x : ℝ)]
      exact Real.rpow_lt_rpow_of_exponent_lt hx_gt1 (by norm_num)
    have : (x : ℝ) < (n : ℝ) := by exact_mod_cast hn_gt
    linarith
  let d := pref j
  let p₀ := ps[j]
  have hp₀_mem : p₀ ∈ n.primeFactors := (hmem_ps p₀).mp (List.getElem_mem hj_lt_len)
  have hp₀_pr : p₀.Prime := Nat.prime_of_mem_primeFactors hp₀_mem
  have hp₀_gt1 : (1 : ℝ) < (p₀ : ℝ) := by exact_mod_cast hp₀_pr.one_lt
  have hlogp₀_pos : 0 < Real.log (p₀ : ℝ) := Real.log_pos hp₀_gt1
  have hstep_gt : (x : ℝ) ^ (1 / 8 : ℝ) < (d : ℝ) * (p₀ : ℝ) ^ n.factorization p₀ := by
    by_contra hle; push Not at hle
    have hmem1 : j + 1 ∈ valid := mem_filter.mpr ⟨mem_range.mpr (by omega), by
      have := hpref_step j hj_lt_len
      rw [this]; push_cast; exact hle⟩
    have := Finset.le_max' valid (j + 1) hmem1
    omega
  let r : ℕ := if (x : ℝ) ^ (1 / 2 : ℝ) < (p₀ : ℝ) then 1
               else ⌊Real.log (x : ℝ) / Real.log (p₀ : ℝ)⌋₊
  have hr1 : 1 ≤ r := by
    dsimp only [r]; split_ifs with h
    · exact le_rfl
    · push Not at h
      have hlog := Real.log_le_log (by positivity) h
      rw [Real.log_rpow hx_pos] at hlog
      have h2 : (2 : ℝ) ≤ Real.log (x : ℝ) / Real.log (p₀ : ℝ) := by
        rw [le_div_iff₀ hlogp₀_pos]; linarith
      exact le_trans (by norm_num : 1 ≤ 2) (Nat.le_floor h2)
  have hp₀_gt_xr1 : (x : ℝ) ^ (1 / ((r : ℝ) + 1)) < (p₀ : ℝ) := by
    dsimp only [r]; split_ifs with h
    · simpa only [Nat.cast_one, one_add_one_eq_two, one_div] using h
    · have hlt : Real.log (x : ℝ) / Real.log (p₀ : ℝ) < (⌊Real.log (x : ℝ) / Real.log (p₀ : ℝ)⌋₊ : ℝ) + 1 :=
        Nat.lt_floor_add_one _
      have h1 : Real.log (x : ℝ) * (1 / ((⌊Real.log (x : ℝ) / Real.log (p₀ : ℝ)⌋₊ : ℝ) + 1)) < Real.log (p₀ : ℝ) := by
        have hpos : (0 : ℝ) < (⌊Real.log (x : ℝ) / Real.log (p₀ : ℝ)⌋₊ : ℝ) + 1 := by positivity
        rw [mul_one_div, div_lt_iff₀ hpos]
        have := (div_lt_iff₀ hlogp₀_pos).mp hlt
        linarith
      rw [Real.rpow_def_of_pos hx_pos]
      calc Real.exp (Real.log (x : ℝ) * (1 / ((⌊Real.log (x : ℝ) / Real.log (p₀ : ℝ)⌋₊ : ℝ) + 1)))
          < Real.exp (Real.log (p₀ : ℝ)) := Real.exp_lt_exp.mpr h1
        _ = (p₀ : ℝ) := Real.exp_log (by positivity)
  have hp₀_le_xr : ∀ (_ : 2 ≤ r), (p₀ : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) := by
    intro hr2
    have hnot : ¬ (x : ℝ) ^ (1 / 2 : ℝ) < (p₀ : ℝ) := by
      intro h; dsimp only [r] at hr2; rw [if_pos h] at hr2; omega
    have hreq : r = ⌊Real.log (x : ℝ) / Real.log (p₀ : ℝ)⌋₊ := by dsimp only [r]; rw [if_neg hnot]
    have hle : (r : ℝ) ≤ Real.log (x : ℝ) / Real.log (p₀ : ℝ) := by
      rw [hreq]; exact Nat.floor_le (div_nonneg hlogx_pos.le hlogp₀_pos.le)
    have h1 : Real.log (p₀ : ℝ) ≤ Real.log (x : ℝ) * (1 / (r : ℝ)) := by
      rw [mul_one_div, le_div_iff₀ (by positivity)]
      have := (le_div_iff₀ hlogp₀_pos).mp hle
      linarith
    rw [Real.rpow_def_of_pos hx_pos]
    calc (p₀ : ℝ) = Real.exp (Real.log (p₀ : ℝ)) := (Real.exp_log (by positivity)).symm
      _ ≤ Real.exp (Real.log (x : ℝ) * (1 / (r : ℝ))) := Real.exp_le_exp.mpr h1
  have hd_props : 16 ≤ r → (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧
      d.primeFactors ⊆ primesUpTo ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊ := by
    intro hr16
    have hp₀_le := hp₀_le_xr (by omega)
    have hpow_le : (p₀ : ℝ) ^ n.factorization p₀ ≤ (x : ℝ) ^ (1 / 16 : ℝ) := by
      by_cases he1 : n.factorization p₀ = 1
      · rw [he1, pow_one]
        refine le_trans hp₀_le (Real.rpow_le_rpow_of_exponent_le hx_gt1.le ?_)
        exact one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hr16)
      · have he0 : 0 < n.factorization p₀ := hp₀_pr.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hp₀_mem)
        have he2 : 2 ≤ n.factorization p₀ := by omega
        by_contra hgt; push Not at hgt
        exact hnot_bad ⟨p₀, n.factorization p₀, hp₀_pr, he2, hgt, Nat.ordProj_dvd n p₀⟩
    have hd_gt : (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) := by
      have hsq : (x : ℝ) ^ (1 / 16 : ℝ) * (x : ℝ) ^ (1 / 16 : ℝ) = (x : ℝ) ^ (1 / 8 : ℝ) := by
        rw [← Real.rpow_add hx_pos]; congr 1; norm_num
      nlinarith [Real.rpow_pos_of_pos hx_pos (1 / 16 : ℝ)]
    have hd_sm : d.primeFactors ⊆ primesUpTo ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊ := by
      intro p hp
      have hpr := Nat.prime_of_mem_primeFactors hp
      obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finset_prod_iff _).mp (Nat.dvd_of_mem_primeFactors hp)
      have hq_mem : q ∈ n.primeFactors := (hmem_ps q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq))
      have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hq_mem)).mp
        (hpr.dvd_of_dvd_pow hpq)
      subst hpeq
      have hq_lt_j : ∃ i, ∃ (_ : i < ps.length), i < j ∧ ps[i] = p := by
        obtain ⟨i, hi, hieq⟩ := List.mem_iff_getElem.mp (List.mem_toFinset.mp hq)
        have : i < j := by rw [List.length_take] at hi; omega
        have hi_len : i < ps.length := lt_trans this hj_lt_len
        exact ⟨i, hi_len, this, by rwa [List.getElem_take] at hieq⟩
      obtain ⟨i, hi_len, hij, rfl⟩ := hq_lt_j
      have hlt : ps[i] < p₀ := List.pairwise_iff_getElem.mp hsorted i j (by omega) hj_lt_len hij
      have hle_xr : (ps[i] : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) := le_trans (by exact_mod_cast hlt.le) hp₀_le
      exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, Nat.le_floor hle_xr⟩, hpr⟩
    exact ⟨hd_gt, hd_sm⟩
  have hr_le_R₀ : r ≤ R₀ := by
    by_contra hgt; push Not at hgt
    have ⟨hd_gt, hd_sm⟩ := hd_props (by omega)
    have hsub_z : primesUpTo ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊ ⊆ primesUpTo ⌊(x : ℝ) ^ (1 / (R₀ : ℝ))⌋₊ := by
      intro p hp
      refine mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp (mem_filter.mp hp).1).1, ?_⟩, (mem_filter.mp hp).2⟩
      exact le_trans (mem_Icc.mp (mem_filter.mp hp).1).2 (Nat.floor_mono
        (Real.rpow_le_rpow_of_exponent_le hx_gt1.le (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast hgt.le))))
    exact hnot_tail ⟨d, hpref_dvd j, hd_gt, hd_sm.trans hsub_z⟩
  have hnd_pf_gt : ∀ p ∈ (n / d).primeFactors, (x : ℝ) ^ (1 / ((r : ℝ) + 1)) < (p : ℝ) := by
    intro p hp
    have hpr := Nat.prime_of_mem_primeFactors hp
    have hpd_nd : p ∣ n / d := Nat.dvd_of_mem_primeFactors hp
    have hp_n : p ∈ n.primeFactors := hpr.mem_primeFactors (dvd_trans hpd_nd (Nat.div_dvd_of_dvd (hpref_dvd j))) hn0
    obtain ⟨i, hi, rfl⟩ := List.mem_iff_getElem.mp ((hmem_ps p).mpr hp_n)
    have hge_j : j ≤ i := by
      by_contra hlt; push Not at hlt
      have hmem_take : ps[i] ∈ (ps.take j).toFinset := by
        rw [List.mem_toFinset, List.mem_iff_getElem]
        exact ⟨i, by rw [List.length_take]; omega, List.getElem_take⟩
      have hpow_dvd_d : ps[i] ^ n.factorization ps[i] ∣ d := Finset.dvd_prod_of_mem _ hmem_take
      have hcop_val : ¬ ps[i] ∣ n / d := by
        intro hdvd
        have hmul_dvd : ps[i] ^ (n.factorization ps[i] + 1) ∣ n := by
          rw [pow_succ]; conv_rhs => rw [← Nat.mul_div_cancel' (hpref_dvd j)]
          exact Nat.mul_dvd_mul hpow_dvd_d hdvd
        have := (Nat.Prime.pow_dvd_iff_le_factorization hpr hn0).mp hmul_dvd
        omega
      exact hcop_val hpd_nd
    have hle_p : p₀ ≤ ps[i] := by
      rcases eq_or_lt_of_le hge_j with rfl | hlt
      · exact le_rfl
      · exact (List.pairwise_iff_getElem.mp hsorted j i hj_lt_len hi hlt).le
    exact lt_of_lt_of_le hp₀_gt_xr1 (by exact_mod_cast hle_p)
  have hnd_card : (n / d).primeFactors.card ≤ r + 2 := by
    let b := (n / d).primeFactors.card
    have hnd_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) (hpref_dvd j)) (hpref_pos j)
    have hnd_le : n / d ≤ 3 * x := le_trans (Nat.div_le_self n d) hn_le
    have hprod_ge : ((x : ℝ) ^ (1 / ((r : ℝ) + 1))) ^ b ≤ (3 * x : ℝ) := by
      calc ((x : ℝ) ^ (1 / ((r : ℝ) + 1))) ^ b
          = ∏ _p ∈ (n / d).primeFactors, (x : ℝ) ^ (1 / ((r : ℝ) + 1)) := by
            rw [Finset.prod_const]
        _ ≤ ∏ p ∈ (n / d).primeFactors, (p : ℝ) :=
            prod_le_prod (fun _ _ => by positivity) (fun p hp => (hnd_pf_gt p hp).le)
        _ = ((∏ p ∈ (n / d).primeFactors, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
        _ ≤ (3 * x : ℝ) := by
            exact_mod_cast le_trans (Nat.le_of_dvd hnd_pos (Nat.prod_primeFactors_dvd (n / d))) hnd_le
    have h3_r : (3 : ℝ) < (x : ℝ) ^ (1 / ((r : ℝ) + 1)) :=
      lt_of_lt_of_le h3 (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
        (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show r + 1 ≤ R₀ + 1 by omega))))
    have hlt_pow : ((x : ℝ) ^ (1 / ((r : ℝ) + 1))) ^ b < ((x : ℝ) ^ (1 / ((r : ℝ) + 1))) ^ (r + 2) := by
      have heq : ((x : ℝ) ^ (1 / ((r : ℝ) + 1))) ^ (r + 2) =
          (x : ℝ) ^ (1 / ((r : ℝ) + 1)) * (x : ℝ) := by
        rw [pow_succ', ← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le,
          show (1 : ℝ) / ((r : ℝ) + 1) * ((r + 1 : ℕ) : ℝ) = 1 by push_cast; field_simp,
          Real.rpow_one]
      rw [heq]; nlinarith
    have hlt_b : b < r + 2 := by
      by_contra hge; push Not at hge
      have h1 : (1 : ℝ) ≤ (x : ℝ) ^ (1 / ((r : ℝ) + 1)) := Real.one_le_rpow hx_gt1.le (by positivity)
      exact absurd (pow_le_pow_right₀ h1 hge) (not_le_of_gt hlt_pow)
    omega
  have hcop_d_nd : Nat.Coprime d (n / d) := by
    by_contra hnc
    obtain ⟨p, hpr, hpd, hpnd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hnc
    have hp_d : p ∈ d.primeFactors := hpr.mem_primeFactors hpd (Nat.ne_of_gt (hpref_pos j))
    obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finset_prod_iff _).mp (Nat.dvd_of_mem_primeFactors hp_d)
    have hq_mem : q ∈ n.primeFactors := (hmem_ps q).mp (List.mem_of_mem_take (List.mem_toFinset.mp hq))
    have hpeq : p = q := (Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors hq_mem)).mp
      (hpr.dvd_of_dvd_pow hpq)
    subst hpeq
    have hpow_dvd_d : p ^ n.factorization p ∣ d := Finset.dvd_prod_of_mem _ hq
    have hmul_dvd : p ^ (n.factorization p + 1) ∣ n := by
      rw [pow_succ]; conv_rhs => rw [← Nat.mul_div_cancel' (hpref_dvd j)]
      exact Nat.mul_dvd_mul hpow_dvd_d hpnd
    have := (Nat.Prime.pow_dvd_iff_le_factorization hpr hn0).mp hmul_dvd
    omega
  exact ⟨r, d, hr1, hr_le_R₀, hpref_pos j, hj_le_x8, hpref_dvd j, hcop_d_nd, hd_props, hnd_pf_gt, hnd_card⟩

end Helpers4


open Finset
open scoped Classical

private lemma exists_h2_threshold (A : ℕ) :
    ∃ x₀ : ℕ, ∀ x ≥ x₀,
      100000 ≤ x ∧
      16 ≤ Real.log (Real.log (x : ℝ)) ∧
      200 * Real.log (Real.log (x : ℝ)) + 2 ≤ Real.log (x : ℝ) / 4 ∧
      (3 : ℝ) < (x : ℝ) ^ (1 / (200 * Real.log (Real.log (x : ℝ)) + 3)) ∧
      Real.log (x : ℝ) / (4 * (200 * Real.log (Real.log (x : ℝ)) + 3)) ≥ 4 ∧
      (2 * A * ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt + 1) : ℕ) ≤ x ∧
      (2 * A * ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt + 1) + 1 : ℝ) ^ 2 ≤
        10 * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * Real.log (Real.log (x : ℝ)) ∧
      100 * (x : ℝ) ^ (31 / 32 : ℝ) ≤ (x : ℝ) / Real.log (Real.log (x : ℝ)) ∧
      5 * Real.exp 30 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) / Real.log (Real.log (x : ℝ)) ∧
      (200 * Real.log (Real.log (x : ℝ)) + 5) ^ 4 * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ) + 1) ^ 2 ≤
        (x : ℝ) / Real.log (Real.log (x : ℝ)) := by
  have hL_top : Filter.Tendsto (fun x : ℕ => Real.log (Real.log (x : ℝ))) Filter.atTop Filter.atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hlog_div : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ) / (200 * Real.log (Real.log (x : ℝ)) + 4))
      Filter.atTop Filter.atTop := by
    have h1 : Filter.Tendsto (fun t : ℝ => t / (200 * Real.log t + 4)) Filter.atTop Filter.atTop := by
      have hlog_o : Filter.Tendsto (fun t : ℝ => Real.log t / t) Filter.atTop (nhds 0) := by
        simpa using Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)
      have hden : Filter.Tendsto (fun t : ℝ => (200 * Real.log t + 4) / t) Filter.atTop (nhds 0) := by
        have h2 : Filter.Tendsto (fun t : ℝ => 4 / t) Filter.atTop (nhds 0) :=
          tendsto_const_nhds.div_atTop Filter.tendsto_id
        have h3 := (hlog_o.const_mul 200).add h2
        rw [mul_zero, add_zero] at h3
        refine h3.congr' (Filter.Eventually.of_forall fun t => by ring)
      have hpos : ∀ᶠ t : ℝ in Filter.atTop, 0 < (200 * Real.log t + 4) / t := by
        filter_upwards [Filter.eventually_ge_atTop (Real.exp 1)] with t ht
        have hlt : 1 ≤ Real.log t := (Real.le_log_iff_exp_le (lt_of_lt_of_le (Real.exp_pos 1) ht)).mpr ht
        exact div_pos (by linarith) (lt_of_lt_of_le (Real.exp_pos 1) ht)
      exact (Filter.Tendsto.inv_tendsto_nhdsGT_zero (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hden hpos)).congr'
        (Filter.Eventually.of_forall fun t => by simp [Pi.inv_apply, inv_div])
    exact h1.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  have hev_x : ∀ᶠ x : ℕ in Filter.atTop,
      100000 ≤ x ∧
      16 ≤ Real.log (Real.log (x : ℝ)) ∧
      200 * Real.log (Real.log (x : ℝ)) + 2 ≤ Real.log (x : ℝ) / 4 ∧
      (3 : ℝ) < (x : ℝ) ^ (1 / (200 * Real.log (Real.log (x : ℝ)) + 3)) ∧
      Real.log (x : ℝ) / (4 * (200 * Real.log (Real.log (x : ℝ)) + 3)) ≥ 4 ∧
      (2 * A * ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt + 1) : ℕ) ≤ x ∧
      (2 * A * ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt + 1) + 1 : ℝ) ^ 2 ≤
        10 * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * Real.log (Real.log (x : ℝ)) ∧
      100 * (x : ℝ) ^ (31 / 32 : ℝ) ≤ (x : ℝ) / Real.log (Real.log (x : ℝ)) ∧
      5 * Real.exp 30 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 ≤ (x : ℝ) / Real.log (Real.log (x : ℝ)) ∧
      (200 * Real.log (Real.log (x : ℝ)) + 5) ^ 4 * (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ) + 1) ^ 2 ≤
        (x : ℝ) / Real.log (Real.log (x : ℝ)) := by
    have hev1 : ∀ᶠ x : ℕ in Filter.atTop, 100000 ≤ x := Filter.eventually_ge_atTop 100000
    have hev2 : ∀ᶠ x : ℕ in Filter.atTop, 16 ≤ Real.log (Real.log (x : ℝ)) :=
      hL_top.eventually_ge_atTop 16
    have hev3 : ∀ᶠ x : ℕ in Filter.atTop, 16 ≤ Real.log (x : ℝ) / (200 * Real.log (Real.log (x : ℝ)) + 4) :=
      hlog_div.eventually_ge_atTop 16
    have hev4 : ∀ᶠ x : ℕ in Filter.atTop, 5 * Real.exp 30 ≤ Real.log (x : ℝ) :=
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually_ge_atTop (5 * Real.exp 30)
    have hev5 : ∀ᶠ x : ℕ in Filter.atTop, (100 * Real.log (Real.log (x : ℝ))) ^ 32 ≤ (x : ℝ) := by
      have h : Filter.Tendsto (fun x : ℕ => (Real.log (x : ℝ)) ^ 32 / (x : ℝ)) Filter.atTop (nhds 0) := by
        have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 32 (by norm_num)).comp tendsto_natCast_atTop_atTop
        exact this.congr fun x => by simp
      filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ) < (100 : ℝ) ^ (-32 : ℤ) by positivity)),
        hev1, hev2] with x hx_s hx1 hx2
      have hll : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
        Real.log_le_self (by linarith [Real.log_pos (by exact_mod_cast (show 1 < x by omega) : (1 : ℝ) < (x : ℝ))])
      have h1 : (Real.log (x : ℝ)) ^ 32 < (100 : ℝ) ^ (-32 : ℤ) * (x : ℝ) :=
        (div_lt_iff₀ (by positivity)).mp hx_s
      have h2 : (100 * Real.log (x : ℝ)) ^ 32 ≤ (x : ℝ) := by
        rw [mul_pow]
        have : (100 : ℝ) ^ 32 * (100 : ℝ) ^ (-32 : ℤ) = 1 := by norm_num
        nlinarith [pow_pos (by norm_num : (0 : ℝ) < 100) 32]
      exact le_trans (pow_le_pow_left₀ (by positivity) (by linarith) 32) h2
    have hev6 : ∀ᶠ x : ℕ in Filter.atTop,
        (200 * Real.log (x : ℝ) + 5) ^ 4 * (Real.log (x : ℝ) + 1) ^ 3 ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
      have h : Filter.Tendsto (fun t : ℝ => t ^ 7 / Real.exp (t / 4)) Filter.atTop (nhds 0) := by
        have := Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 7
        have hcomp := this.comp (Filter.tendsto_id.atTop_div_const (by norm_num : (0 : ℝ) < 4))
        have hmul := hcomp.const_mul ((4 : ℝ) ^ 7)
        rw [mul_zero] at hmul
        refine hmul.congr' (Filter.Eventually.of_forall fun t => ?_)
        dsimp only [Function.comp_def, id_eq]
        rw [div_pow, show -(t / 4) = -(t / 4) from rfl, Real.exp_neg]; field_simp
      have hcomp := h.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
      filter_upwards [hcomp.eventually (Iio_mem_nhds (show (0 : ℝ) < (1 : ℝ) / (206 ^ 4 * 2 ^ 3) by positivity)),
        hev1, hev2] with x hxs hx1 hx2
      have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
        have := Real.log_le_self (show (0 : ℝ) ≤ Real.log (x : ℝ) by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (x : ℝ) by exact_mod_cast (show 1 ≤ x by linarith))])
        have : 16 ≤ Real.log (x : ℝ) := by linarith
        linarith
      have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
      have hexp : Real.exp (Real.log (x : ℝ) / 4) = (x : ℝ) ^ (1 / 4 : ℝ) := by
        rw [Real.rpow_def_of_pos hx_pos]; congr 1; ring
      dsimp only [Function.comp_def] at hxs
      have hlt := (div_lt_iff₀ (Real.exp_pos _)).mp hxs
      rw [hexp] at hlt
      have h1 : (200 * Real.log (x : ℝ) + 5) ^ 4 ≤ (206 * Real.log (x : ℝ)) ^ 4 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 4
      have h2 : (Real.log (x : ℝ) + 1) ^ 3 ≤ (2 * Real.log (x : ℝ)) ^ 3 :=
        pow_le_pow_left₀ (by positivity) (by linarith) 3
      calc (200 * Real.log (x : ℝ) + 5) ^ 4 * (Real.log (x : ℝ) + 1) ^ 3
          ≤ (206 * Real.log (x : ℝ)) ^ 4 * (2 * Real.log (x : ℝ)) ^ 3 :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = (206 ^ 4 * 2 ^ 3) * (Real.log (x : ℝ)) ^ 7 := by ring
        _ ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by nlinarith
    have hev7 : ∀ᶠ x : ℕ in Filter.atTop, (2 * A + 1 : ℝ) * (Real.log (x : ℝ) + 1) ≤ (x : ℝ) := by
      have h : Filter.Tendsto (fun x : ℕ => Real.log (x : ℝ) / (x : ℝ)) Filter.atTop (nhds 0) := by
        have := (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by norm_num)).comp tendsto_natCast_atTop_atTop
        exact this.congr fun x => by simp
      filter_upwards [h.eventually (Iio_mem_nhds (show (0 : ℝ) < 1 / (2 * (2 * (A : ℝ) + 1)) by positivity)),
        hev1, hev2] with x hxs hx1 hx2
      have hlogx_ge1 : (1 : ℝ) ≤ Real.log (x : ℝ) := by
        have hpos_lx : (0 : ℝ) < Real.log (x : ℝ) := Real.log_pos (by exact_mod_cast (show 1 < x by omega))
        linarith [Real.log_le_self hpos_lx.le]
      have hlt := (div_lt_iff₀ (show (0 : ℝ) < (x : ℝ) by positivity)).mp hxs
      have h2A : (0 : ℝ) < 2 * (A : ℝ) + 1 := by positivity
      have hlog_pos : (0 : ℝ) < Real.log (x : ℝ) := by linarith
      have hmul : (2 * (A : ℝ) + 1) * (2 * Real.log (x : ℝ)) < (x : ℝ) := by
        have := mul_lt_mul_of_pos_left hlt (show (0 : ℝ) < 2 * (2 * (A : ℝ) + 1) by positivity)
        field_simp [h2A.ne'] at this; linarith
      nlinarith
    filter_upwards [hev1, hev2, hev3, hev4, hev5, hev6, hev7] with x hx1 hx2 hx3 hx4 hx5 hx6 hx7
    have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
    have hlogx_ge16 : 16 ≤ Real.log (x : ℝ) := by
      have := (le_div_iff₀ (by linarith : 0 < 200 * Real.log (Real.log (x : ℝ)) + 4)).mp hx3
      linarith
    have hlog_ll : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) :=
      Real.log_le_self (by linarith)
    refine ⟨hx1, hx2, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · have := (le_div_iff₀ (by linarith : 0 < 200 * Real.log (Real.log (x : ℝ)) + 4)).mp hx3
      linarith
    · rw [Real.rpow_def_of_pos hx_pos]
      have hge16 : (16 : ℝ) ≤ Real.log (x : ℝ) * (1 / (200 * Real.log (Real.log (x : ℝ)) + 3)) := by
        have := (le_div_iff₀ (by linarith : 0 < 200 * Real.log (Real.log (x : ℝ)) + 4)).mp hx3
        rw [mul_one_div, le_div_iff₀ (by linarith)]; linarith
      linarith [Real.add_one_le_exp (Real.log (x : ℝ) * (1 / (200 * Real.log (Real.log (x : ℝ)) + 3)))]
    · have := (le_div_iff₀ (by linarith : 0 < 200 * Real.log (Real.log (x : ℝ)) + 4)).mp hx3
      rw [ge_iff_le, le_div_iff₀ (by linarith)]; linarith
    · have hsqrt : ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt : ℝ) ≤ Real.log (Real.log (x : ℝ)) := by
        calc _ ≤ (⌊Real.log (Real.log (x : ℝ))⌋₊ : ℝ) := by exact_mod_cast Nat.sqrt_le_self _
          _ ≤ Real.log (Real.log (x : ℝ)) := Nat.floor_le (by linarith)
      have hreal : ((2 * A * ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt + 1) : ℕ) : ℝ) ≤ (x : ℝ) := by
        push_cast; nlinarith
      exact_mod_cast hreal
    · have hsq : ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt : ℝ) ^ 2 ≤ Real.log (Real.log (x : ℝ)) := by
        have h1 : (⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt ^ 2 ≤ ⌊Real.log (Real.log (x : ℝ))⌋₊ := by
          rw [sq]; exact Nat.sqrt_le _
        exact le_trans (by exact_mod_cast h1) (Nat.floor_le (by linarith))
      have h1 : ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt : ℝ) + 1 ≤ 2 * Real.sqrt (Real.log (Real.log (x : ℝ))) := by
        have hsr : ((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt : ℝ) ≤ Real.sqrt (Real.log (Real.log (x : ℝ))) := by
          rw [← Real.sqrt_sq (Nat.cast_nonneg _)]; exact Real.sqrt_le_sqrt hsq
        have hsr1 : 1 ≤ Real.sqrt (Real.log (Real.log (x : ℝ))) := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ Real.log (Real.log (x : ℝ)) by linarith)
          nlinarith [Real.sqrt_nonneg (Real.log (Real.log (x : ℝ))), hx2]
        linarith
      have h2 : (2 * A : ℝ) * (((⌊Real.log (Real.log (x : ℝ))⌋₊).sqrt : ℝ) + 1) + 1 ≤
          (2 * (A : ℝ) + 1) * (2 * Real.sqrt (Real.log (Real.log (x : ℝ)))) := by
        have hsr1 : 1 ≤ Real.sqrt (Real.log (Real.log (x : ℝ))) := by
          have := Real.sq_sqrt (show (0 : ℝ) ≤ Real.log (Real.log (x : ℝ)) by linarith)
          nlinarith [Real.sqrt_nonneg (Real.log (Real.log (x : ℝ))), hx2]
        nlinarith
      have h3 := pow_le_pow_left₀ (by positivity) h2 2
      rw [mul_pow, mul_pow, Real.sq_sqrt (by linarith)] at h3
      push_cast; nlinarith [h3]
    · rw [le_div_iff₀ (by linarith)]
      have h1 : (100 * Real.log (Real.log (x : ℝ))) ≤ (x : ℝ) ^ (1 / 32 : ℝ) := by
        have := Real.rpow_le_rpow (by positivity) hx5 (show (0 : ℝ) ≤ 1 / 32 by norm_num)
        rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)] at this
        simpa using this
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.rpow_nonneg hx_pos.le (31 / 32 : ℝ))
      rw [← Real.rpow_add hx_pos] at h2
      norm_num at h2; linarith
    · rw [div_le_div_iff₀ (by positivity) (by linarith)]
      have h1 : 5 * Real.exp 30 * Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) * Real.log (x : ℝ) :=
        mul_le_mul hx4 hlog_ll (by linarith) (by linarith)
      have hx_nn : (0 : ℝ) ≤ (x : ℝ) := by positivity
      calc 5 * Real.exp 30 * (x : ℝ) * Real.log (Real.log (x : ℝ))
          = (x : ℝ) * (5 * Real.exp 30 * Real.log (Real.log (x : ℝ))) := by ring
        _ ≤ (x : ℝ) * (Real.log (x : ℝ) * Real.log (x : ℝ)) := mul_le_mul_of_nonneg_left h1 hx_nn
        _ = (x : ℝ) * Real.log (x : ℝ) ^ 2 := by ring
    · rw [le_div_iff₀ (by linarith)]
      have h1 : (200 * Real.log (Real.log (x : ℝ)) + 5) ^ 4 * (Real.log (x : ℝ) + 1) ^ 2 *
          Real.log (Real.log (x : ℝ)) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
        refine le_trans ?_ hx6
        have ha : (200 * Real.log (Real.log (x : ℝ)) + 5) ^ 4 ≤ (200 * Real.log (x : ℝ) + 5) ^ 4 :=
          pow_le_pow_left₀ (by positivity) (by linarith) 4
        have hb : (Real.log (x : ℝ) + 1) ^ 2 * Real.log (Real.log (x : ℝ)) ≤ (Real.log (x : ℝ) + 1) ^ 3 := by
          have : Real.log (Real.log (x : ℝ)) ≤ Real.log (x : ℝ) + 1 := by linarith
          nlinarith [sq_nonneg (Real.log (x : ℝ) + 1)]
        calc (200 * Real.log (Real.log (x : ℝ)) + 5) ^ 4 * (Real.log (x : ℝ) + 1) ^ 2 *
              Real.log (Real.log (x : ℝ))
            = (200 * Real.log (Real.log (x : ℝ)) + 5) ^ 4 *
              ((Real.log (x : ℝ) + 1) ^ 2 * Real.log (Real.log (x : ℝ))) := by ring
          _ ≤ (200 * Real.log (x : ℝ) + 5) ^ 4 * (Real.log (x : ℝ) + 1) ^ 3 :=
              mul_le_mul ha hb (by positivity) (by positivity)
      have h2 := mul_le_mul_of_nonneg_right h1 (Real.rpow_nonneg hx_pos.le (3 / 4 : ℝ))
      rw [← Real.rpow_add hx_pos] at h2
      norm_num at h2; linarith
  obtain ⟨x₀, hx₀⟩ := Filter.eventually_atTop.mp hev_x
  exact Filter.eventually_atTop.mp hev_x

set_option maxHeartbeats 800000 in
private lemma h2_slice_bound (x h k l R₀ : ℕ)
    (hx10000 : 10000 ≤ x)
    (hx_pos : (0 : ℝ) < (x : ℝ))
    (hx_gt1 : (1 : ℝ) < (x : ℝ))
    (hlogx_pos : 0 < Real.log (x : ℝ))
    (hL_pos : 0 < Real.log (Real.log (x : ℝ)))
    (hL16 : 16 ≤ Real.log (Real.log (x : ℝ)))
    (hlog_min : Real.log (x : ℝ) / (4 * (200 * Real.log (Real.log (x : ℝ)) + 3)) ≥ 4)
    (hR₀_ge : 200 * Real.log (Real.log (x : ℝ)) ≤ (R₀ : ℝ))
    (hR₀_lt : (R₀ : ℝ) < 200 * Real.log (Real.log (x : ℝ)) + 1)
    (hR₀_lo : 16 ≤ R₀)
    (hR₀_hi : (R₀ : ℝ) ≤ Real.log (x : ℝ) / 4)
    (h3_R₀ : (3 : ℝ) < (x : ℝ) ^ (1 / ((R₀ : ℝ) + 1)))
    (hh_pos : 0 < h)
    (hh_even : Even h) :
    let L := Real.log (Real.log (x : ℝ))
    let D : ℕ := ⌊(x : ℝ) ^ (1 / 4 : ℝ)⌋₊
    let M8 : ℕ := ⌊(x : ℝ) ^ (1 / 8 : ℝ)⌋₊
    let z_fn : ℕ → ℕ := fun r => ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊
    let validD : ℕ → Finset ℕ := fun r => (Icc 1 M8).filter (fun d =>
      if 16 ≤ r then (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo (z_fn r) else True)
    let piece : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun r s a b d e =>
      let mr := max r s + 1
      let z := z_fn mr
      let P := (primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h)
      (Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h ∧
        (∀ p ∈ P, ¬ p ∣ m * (m + h)) ∧
        d.primeFactors.card + a = k ∧ e.primeFactors.card + b = l)
    let errPer := ((D : ℝ) * (Real.log (D : ℝ) + 1)) ^ 2
    ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀, ∀ a ∈ Icc 0 (r + 2), ∀ b ∈ Icc 0 (s + 2),
      ∑ d ∈ validD r, ∑ e ∈ validD s,
        ((if Nat.gcd d e ∣ h then piece r s a b d e else ∅).card : ℝ) ≤
      ((M8 : ℝ) ^ 2 * errPer) +
        (6400 * 36 * Real.exp 60 * 100 * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
          Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) *
          ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 27 := by
  intro L D M8 z_fn validD piece errPer
  have hD_ge1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hx_gt1.le (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hM8_le : (M8 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  let K : ℕ := 27
  let δ_fn : ℕ → ℝ := fun r => if 16 ≤ r then (r : ℝ) / (4 * Real.log (x : ℝ)) else 0
  intro r hr s hs a _ b _
  have ⟨hr1, hrR⟩ := mem_Icc.mp hr
  have ⟨hs1, hsR⟩ := mem_Icc.mp hs
  let mr := max r s + 1
  let z := z_fn mr
  let M_sieve := min D z
  have hmr_le : (mr : ℝ) ≤ (R₀ : ℝ) + 1 := by exact_mod_cast (show mr ≤ R₀ + 1 by omega)
  have hlog_sqrtM : Real.log (x : ℝ) / (8 * (mr : ℝ)) ≤ Real.log ((M_sieve.sqrt + 1 : ℕ) : ℝ) := by
    let mr4 : ℕ := max 4 mr
    have hM_ge : (x : ℝ) ^ (1 / (mr4 : ℝ)) / 2 ≤ (M_sieve : ℝ) := by
      have hz_ge : (x : ℝ) ^ (1 / (mr4 : ℝ)) / 2 ≤ (z : ℝ) := by
        have hle_mr : (x : ℝ) ^ (1 / (mr4 : ℝ)) ≤ (x : ℝ) ^ (1 / (mr : ℝ)) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast le_max_right 4 mr))
        have hgt : (3 : ℝ) < (x : ℝ) ^ (1 / (mr : ℝ)) :=
          lt_of_lt_of_le h3_R₀ (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by positivity) hmr_le))
        have hfl := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / (mr : ℝ)))
        have hgt4 : (3 : ℝ) < (x : ℝ) ^ (1 / (mr4 : ℝ)) :=
          lt_of_lt_of_le h3_R₀ (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show mr4 ≤ R₀ + 1 by omega))))
        linarith
      have hD_ge : (x : ℝ) ^ (1 / (mr4 : ℝ)) / 2 ≤ (D : ℝ) := by
        have hle_4 : (x : ℝ) ^ (1 / (mr4 : ℝ)) ≤ (x : ℝ) ^ (1 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast le_max_left 4 mr))
        have hfl : (x : ℝ) ^ (1 / 4 : ℝ) < (D : ℝ) + 1 := Nat.lt_floor_add_one ((x : ℝ) ^ (1 / 4 : ℝ))
        have hgt4 : (3 : ℝ) < (x : ℝ) ^ (1 / (mr4 : ℝ)) :=
          lt_of_lt_of_le h3_R₀ (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show mr4 ≤ R₀ + 1 by omega))))
        linarith
      dsimp only [M_sieve]
      rw [Nat.cast_min]
      exact le_min hD_ge hz_ge
    have hsqrt_ge : Real.sqrt (M_sieve : ℝ) ≤ ((M_sieve.sqrt + 1 : ℕ) : ℝ) := by
      have : M_sieve ≤ (M_sieve.sqrt + 1) ^ 2 := by
        have := Nat.lt_succ_sqrt M_sieve; nlinarith
      have hr : (M_sieve : ℝ) ≤ (((M_sieve.sqrt + 1 : ℕ) : ℝ)) ^ 2 := by exact_mod_cast this
      rw [← Real.sqrt_sq (Nat.cast_nonneg (α := ℝ) (M_sieve.sqrt + 1))]; exact Real.sqrt_le_sqrt hr
    have hlog1 : Real.log ((x : ℝ) ^ (1 / (mr4 : ℝ)) / 2) / 2 ≤ Real.log ((M_sieve.sqrt + 1 : ℕ) : ℝ) := by
      have hpos : 0 < (x : ℝ) ^ (1 / (mr4 : ℝ)) / 2 := by positivity
      have hl := Real.log_le_log (Real.sqrt_pos.mpr hpos) (le_trans (Real.sqrt_le_sqrt hM_ge) hsqrt_ge)
      rwa [Real.log_sqrt hpos.le] at hl
    have hmr4_le : (mr4 : ℝ) ≤ 2 * (mr : ℝ) := by
      have hmr2 : 2 ≤ mr := by omega
      exact_mod_cast (show mr4 ≤ 2 * mr by omega)
    have hlog2 : Real.log (x : ℝ) / (4 * (mr : ℝ)) ≤ Real.log ((x : ℝ) ^ (1 / (mr4 : ℝ)) / 2) := by
      rw [Real.log_div (by positivity) (by norm_num), Real.log_rpow hx_pos]
      have hlog2_le : Real.log (2 : ℝ) ≤ 1 := by
        rw [Real.log_le_iff_le_exp (by norm_num)]; linarith [Real.add_one_le_exp (1 : ℝ)]
      have hmr4_R : (mr4 : ℝ) ≤ (R₀ : ℝ) + 1 := by exact_mod_cast (show mr4 ≤ R₀ + 1 by omega)
      have hge4 : (4 : ℝ) ≤ Real.log (x : ℝ) / (mr4 : ℝ) := by
        have hden_pos : (0 : ℝ) < 4 * (200 * L + 3) := by linarith
        have hlm := (le_div_iff₀ hden_pos).mp hlog_min
        rw [le_div_iff₀ (by positivity)]; nlinarith
      have heq : 1 / (mr4 : ℝ) * Real.log (x : ℝ) = Real.log (x : ℝ) / (mr4 : ℝ) := by ring
      have hhalf : Real.log (x : ℝ) / (4 * (mr : ℝ)) ≤ Real.log (x : ℝ) / (2 * (mr4 : ℝ)) :=
        div_le_div_of_nonneg_left hlogx_pos.le (by positivity) (by linarith)
      rw [heq]
      have hdiff : Real.log (x : ℝ) / (mr4 : ℝ) - Real.log (x : ℝ) / (2 * (mr4 : ℝ)) = Real.log (x : ℝ) / (2 * (mr4 : ℝ)) := by ring
      have hhalf2 : (2 : ℝ) ≤ Real.log (x : ℝ) / (2 * (mr4 : ℝ)) := by
        have : Real.log (x : ℝ) / (2 * (mr4 : ℝ)) = (Real.log (x : ℝ) / (mr4 : ℝ)) / 2 := by ring
        linarith
      linarith
    have hdiv2 : (Real.log (x : ℝ) / (4 * (mr : ℝ))) / 2 = Real.log (x : ℝ) / (8 * (mr : ℝ)) := by ring
    linarith
  have hM_ge1 : 1 ≤ M_sieve := by
    have hD1 : 1 ≤ D := hD_ge1
    have hz1 : 1 ≤ z := Nat.le_floor (le_trans (by norm_num : ((1 : ℕ) : ℝ) ≤ 3)
      (le_trans h3_R₀.le (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
        (one_div_le_one_div_of_le (by positivity) hmr_le))))
    exact le_min hD1 hz1
  -- Apply Selberg sieve to each (d, e)
  have hde_bound : ∀ d ∈ validD r, ∀ e ∈ validD s,
      ((if Nat.gcd d e ∣ h then piece r s a b d e else ∅).card : ℝ) ≤
        errPer + (64 * ((mr : ℝ) ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
          (if Nat.gcd d e ∣ h ∧ d.primeFactors.card + a = k ∧ e.primeFactors.card + b = l then
            (((d * e * h : ℕ) : ℝ) / (Nat.totient (d * e * h) : ℝ)) ^ 2 / (Nat.lcm d e : ℝ)
          else 0) := by
    intro d hd e he
    by_cases hgd : Nat.gcd d e ∣ h
    · rw [if_pos hgd]
      by_cases hkl : d.primeFactors.card + a = k ∧ e.primeFactors.card + b = l
      · rw [if_pos ⟨hgd, hkl⟩]
        have hd_pos : 1 ≤ d := (mem_Icc.mp (mem_filter.mp hd).1).1
        have he_pos : 1 ≤ e := (mem_Icc.mp (mem_filter.mp he).1).1
        have hsub_s : piece r s a b d e ⊆
            (Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h ∧
              ∀ p ∈ (primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h), ¬ p ∣ m * (m + h)) := by
          intro m hm; obtain ⟨h1, h2, h3, h4, _, _⟩ := mem_filter.mp hm
          exact mem_filter.mpr ⟨h1, h2, h3, h4⟩
        have hs := selberg_pair_bound x D z d e h hD_ge1 hd_pos he_pos hh_pos hgd
        have hq_pos : 1 ≤ d * e * h := Nat.mul_pos (Nat.mul_pos hd_pos he_pos) hh_pos
        have h2q : 2 ∣ d * e * h := dvd_mul_of_dvd_right (even_iff_two_dvd.mp hh_even) _
        have hGl := G_lower_bound D z M_sieve (d * e * h) hM_ge1 (Nat.min_le_left _ _) (Nat.min_le_right _ _) hq_pos h2q
        have hphi_pos : (0 : ℝ) < (Nat.totient (d * e * h) : ℝ) :=
          Nat.cast_pos.mpr (Nat.totient_pos.mpr hq_pos)
        have hq_r : (0 : ℝ) < ((d * e * h : ℕ) : ℝ) := Nat.cast_pos.mpr hq_pos
        have hG_lb : (((Nat.totient (d * e * h) : ℝ) / ((d * e * h : ℕ) : ℝ)) *
            (Real.log (x : ℝ) / (8 * (mr : ℝ)))) ^ 2 ≤
            ∑ c ∈ ((primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h)).powerset.filter (fun u => ∏ p ∈ u, p ≤ D),
              1 / (∏ p ∈ c, ((p : ℝ) - 2) / 2) := by
          refine le_trans ?_ hGl
          exact pow_le_pow_left₀ (by positivity)
            (mul_le_mul_of_nonneg_left hlog_sqrtM (by positivity)) 2
        have hG_pos : 0 < (((Nat.totient (d * e * h) : ℝ) / ((d * e * h : ℕ) : ℝ)) *
            (Real.log (x : ℝ) / (8 * (mr : ℝ)))) ^ 2 := by positivity
        have hmain : ((x : ℝ) / (Nat.lcm d e : ℝ)) /
            (∑ c ∈ ((primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h)).powerset.filter (fun u => ∏ p ∈ u, p ≤ D),
              1 / (∏ p ∈ c, ((p : ℝ) - 2) / 2)) ≤
            (64 * ((mr : ℝ) ^ 2) * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
              (((d * e * h : ℕ) : ℝ) / (Nat.totient (d * e * h) : ℝ)) ^ 2 / (Nat.lcm d e : ℝ) := by
          refine le_trans (div_le_div_of_nonneg_left (by positivity) hG_pos hG_lb) ?_
          apply le_of_eq
          field_simp [hphi_pos.ne', hq_r.ne', hlogx_pos.ne', (show (mr : ℝ) ≠ 0 by positivity),
            (Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.lcm_pos hd_pos he_pos)) : (Nat.lcm d e : ℝ) ≠ 0)]
          ring
        have hcard_r : ((piece r s a b d e).card : ℝ) ≤
            (((Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h ∧ ∀ p ∈ (primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h), ¬ p ∣ m * (m + h))).card : ℝ) := by
          exact_mod_cast card_le_card hsub_s
        have hmul_eq : 64 * (mr : ℝ) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 *
            (((d * e * h : ℕ) : ℝ) / (Nat.totient (d * e * h) : ℝ)) ^ 2 / (Nat.lcm d e : ℝ) =
            64 * (mr : ℝ) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 *
              ((((d * e * h : ℕ) : ℝ) / (Nat.totient (d * e * h) : ℝ)) ^ 2 / (Nat.lcm d e : ℝ)) := by ring
        dsimp only [errPer]; linarith
      · have : piece r s a b d e = ∅ := by
          ext m; simp only [piece, mem_filter, notMem_empty, iff_false]
          rintro ⟨_, _, _, _, h1, h2⟩; exact hkl ⟨h1, h2⟩
        rw [this, if_neg (fun ⟨_, h'⟩ => hkl h')]; simp; positivity
    · rw [if_neg hgd]; simp; positivity
  -- Sum error terms and main terms separately
  have hsum_err : ∑ _d ∈ validD r, ∑ _e ∈ validD s, errPer ≤ (M8 : ℝ) ^ 2 * errPer := by
    simp only [Finset.sum_const, nsmul_eq_mul]
    have hd_c : ((validD r).card : ℝ) ≤ (M8 : ℝ) := by
      exact_mod_cast le_trans (card_filter_le _ _) (by rw [Nat.card_Icc]; omega)
    have he_c : ((validD s).card : ℝ) ≤ (M8 : ℝ) := by
      exact_mod_cast le_trans (card_filter_le _ _) (by rw [Nat.card_Icc]; omega)
    calc ((validD r).card : ℝ) * (((validD s).card : ℝ) * errPer)
        = ((validD r).card : ℝ) * ((validD s).card : ℝ) * errPer := by ring
      _ ≤ (M8 : ℝ) * (M8 : ℝ) * errPer := mul_le_mul_of_nonneg_right (mul_le_mul hd_c he_c (Nat.cast_nonneg _) (Nat.cast_nonneg _)) (sq_nonneg _)
      _ = (M8 : ℝ) ^ 2 * errPer := by ring
  -- Main term factorization: d = g₁ * d', e = g₂ * e'
  let δr := δ_fn r
  let δs := δ_fn s
  let z_eff : ℕ → ℕ := fun r0 => if 16 ≤ r0 then z_fn r0 else M8
  let G₁ := (Icc 1 M8).filter (fun g => g.primeFactors ⊆ h.primeFactors ∩ primesUpTo (z_eff r))
  let G₂ := (Icc 1 M8).filter (fun g => g.primeFactors ⊆ h.primeFactors ∩ primesUpTo (z_eff s))
  let Pr := (primesUpTo (z_eff r)).filter (fun p => 3 ≤ p ∧ ¬ p ∣ h)
  let Ps := (primesUpTo (z_eff s)).filter (fun p => 3 ≤ p ∧ ¬ p ∣ h)
  have hmain_fac : ∑ d ∈ validD r, ∑ e ∈ validD s,
        (if Nat.gcd d e ∣ h ∧ d.primeFactors.card + a = k ∧ e.primeFactors.card + b = l then
          (((d * e * h : ℕ) : ℝ) / (Nat.totient (d * e * h) : ℝ)) ^ 2 / (Nat.lcm d e : ℝ)
        else 0) ≤
      2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) *
        ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2 *
        (∑ g₁ ∈ G₁, ∑ g₂ ∈ G₂,
          ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ) *
          (∑ d' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Pr ∧ u.primeFactors.card = k - a - g₁.primeFactors.card),
            ∏ p ∈ d'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((d'.factorization p : ℝ) * (δr - 1)))) *
          (∑ e' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Ps ∧ u.primeFactors.card = l - b - g₂.primeFactors.card),
            ∏ p ∈ e'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e'.factorization p : ℝ) * (δs - 1))))) := by
    let splitH : ℕ → ℕ × ℕ := fun u =>
      (∏ p ∈ u.primeFactors.filter (· ∈ h.primeFactors), p ^ u.factorization p,
       ∏ p ∈ u.primeFactors.filter (· ∉ h.primeFactors), p ^ u.factorization p)
    have hsplit_mul : ∀ u : ℕ, u ≠ 0 → (splitH u).1 * (splitH u).2 = u := fun u hu => by
      dsimp only [splitH]; rw [Finset.prod_filter_mul_prod_filter_not]
      simpa only [Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hu
    have hsplit_pf1 : ∀ u : ℕ, u ≠ 0 →
        (splitH u).1.primeFactors = u.primeFactors.filter (· ∈ h.primeFactors) := by
      intro u hu; ext p; constructor
      · intro hp; have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_d : p ∣ ∏ q ∈ u.primeFactors.filter (· ∈ h.primeFactors), q ^ u.factorization q := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hp_d
        exact ((Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp
          (hpr.dvd_of_dvd_pow hpq)) ▸ hq
      · intro hp; have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hne : (splitH u).1 ≠ 0 := Nat.ne_of_gt (prod_pos fun q hq =>
          pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos _)
        have hdvd : p ∣ (splitH u).1 := dvd_trans (dvd_pow_self p (Nat.ne_of_gt
          (hpr.factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1))))
          (Finset.dvd_prod_of_mem _ hp)
        exact hpr.mem_primeFactors hdvd hne
    have hsplit_pf2 : ∀ u : ℕ, u ≠ 0 →
        (splitH u).2.primeFactors = u.primeFactors.filter (· ∉ h.primeFactors) := by
      intro u hu; ext p; constructor
      · intro hp; have hpr := Nat.prime_of_mem_primeFactors hp
        have hp_d : p ∣ ∏ q ∈ u.primeFactors.filter (· ∉ h.primeFactors), q ^ u.factorization q := Nat.dvd_of_mem_primeFactors hp
        obtain ⟨q, hq, hpq⟩ := (hpr.prime.dvd_finsetProd_iff _).mp hp_d
        exact ((Nat.prime_dvd_prime_iff_eq hpr (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1)).mp
          (hpr.dvd_of_dvd_pow hpq)) ▸ hq
      · intro hp; have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hne : (splitH u).2 ≠ 0 := Nat.ne_of_gt (prod_pos fun q hq =>
          pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos _)
        have hdvd : p ∣ (splitH u).2 := dvd_trans (dvd_pow_self p (Nat.ne_of_gt
          (hpr.factorization_pos_of_dvd hu (Nat.dvd_of_mem_primeFactors (mem_filter.mp hp).1))))
          (Finset.dvd_prod_of_mem _ hp)
        exact hpr.mem_primeFactors hdvd hne
    have hsplit_card : ∀ u : ℕ, u ≠ 0 →
        (splitH u).1.primeFactors.card + (splitH u).2.primeFactors.card = u.primeFactors.card := by
      intro u hu; rw [hsplit_pf1 u hu, hsplit_pf2 u hu]
      exact Finset.card_filter_add_card_filter_not _
    have hsplit_mem : ∀ r0 d, d ∈ validD r0 →
        (splitH d).1 ∈ (Icc 1 M8).filter (fun g => g.primeFactors ⊆ h.primeFactors ∩ primesUpTo (z_eff r0)) ∧
        (splitH d).2 ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ (primesUpTo (z_eff r0)).filter (fun p => 3 ≤ p ∧ ¬ p ∣ h)) := by
      intro r0 d hd
      have hd_pos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      have hd_le : d ≤ M8 := (mem_Icc.mp (mem_filter.mp hd).1).2
      have hm := hsplit_mul d (Nat.ne_of_gt hd_pos)
      have h1_pos : 0 < (splitH d).1 := prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have h2_pos : 0 < (splitH d).2 := prod_pos fun p hp =>
        pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have h1_le : (splitH d).1 ≤ M8 := le_trans (Nat.le_of_dvd hd_pos ⟨(splitH d).2, hm.symm⟩) hd_le
      have h2_le : (splitH d).2 ≤ M8 := le_trans (Nat.le_of_dvd hd_pos ⟨(splitH d).1, by rw [mul_comm]; exact hm.symm⟩) hd_le
      have hpf_z : d.primeFactors ⊆ primesUpTo (z_eff r0) := by
        dsimp only [z_eff]; by_cases hr16 : 16 ≤ r0
        · rw [if_pos hr16]; have := (mem_filter.mp hd).2; rw [if_pos hr16] at this; exact this.2
        · rw [if_neg hr16]; intro p hp
          have hpr := Nat.prime_of_mem_primeFactors hp
          exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hpr.two_le, le_trans (Nat.le_of_dvd hd_pos (Nat.dvd_of_mem_primeFactors hp)) hd_le⟩, hpr⟩
      refine ⟨mem_filter.mpr ⟨mem_Icc.mpr ⟨h1_pos, h1_le⟩, ?_⟩, mem_filter.mpr ⟨mem_Icc.mpr ⟨h2_pos, h2_le⟩, ?_⟩⟩
      · rw [hsplit_pf1 d (Nat.ne_of_gt hd_pos)]
        intro p hp; exact Finset.mem_inter.mpr ⟨(mem_filter.mp hp).2, hpf_z (mem_filter.mp hp).1⟩
      · rw [hsplit_pf2 d (Nat.ne_of_gt hd_pos)]
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1
        have hnd : ¬ p ∣ h := fun hdvd => (mem_filter.mp hp).2 (hpr.mem_primeFactors hdvd (Nat.ne_of_gt hh_pos))
        have hp3 : 3 ≤ p := by
          have := hpr.two_le
          by_contra hlt
          have hp2 : p = 2 := by omega
          exact hnd (hp2 ▸ even_iff_two_dvd.mp hh_even)
        exact mem_filter.mpr ⟨hpf_z (mem_filter.mp hp).1, hp3, hnd⟩
    -- Pointwise term bound for each (d, e)
    have htot_split : ∀ d e : ℕ, d ≠ 0 → e ≠ 0 →
        ((d * e * h : ℕ) : ℝ) / (Nat.totient (d * e * h) : ℝ) ≤
          ((h : ℝ) / (Nat.totient h : ℝ)) *
            (((splitH d).2 : ℝ) / (Nat.totient (splitH d).2 : ℝ)) *
            (((splitH e).2 : ℝ) / (Nat.totient (splitH e).2 : ℝ)) := by
      intro d e hd0 he0
      have hd2_0 : (splitH d).2 ≠ 0 := Nat.ne_of_gt (prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
      have he2_0 : (splitH e).2 ≠ 0 := Nat.ne_of_gt (prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _)
      rw [nat_div_totient_eq_prod _ (Nat.mul_ne_zero (Nat.mul_ne_zero hd0 he0) (Nat.ne_of_gt hh_pos)),
        nat_div_totient_eq_prod h (Nat.ne_of_gt hh_pos),
        nat_div_totient_eq_prod (splitH d).2 hd2_0,
        nat_div_totient_eq_prod (splitH e).2 he2_0]
      have hsub : (d * e * h).primeFactors ⊆ h.primeFactors ∪ (splitH d).2.primeFactors ∪ (splitH e).2.primeFactors := by
        intro p hp
        have hpr := Nat.prime_of_mem_primeFactors hp
        rw [hsplit_pf2 d hd0, hsplit_pf2 e he0]
        by_cases hph : p ∈ h.primeFactors
        · exact mem_union_left _ (mem_union_left _ hph)
        · have hpd := Nat.dvd_of_mem_primeFactors hp
          rcases hpr.dvd_mul.mp hpd with hde | hh'
          · rcases hpr.dvd_mul.mp hde with hd' | he'
            · exact mem_union_left _ (mem_union_right _ (mem_filter.mpr ⟨hpr.mem_primeFactors hd' hd0, hph⟩))
            · exact mem_union_right _ (mem_filter.mpr ⟨hpr.mem_primeFactors he' he0, hph⟩)
          · exact absurd (hpr.mem_primeFactors hh' (Nat.ne_of_gt hh_pos)) hph
      have hge1 : ∀ p : ℕ, p.Prime → (1 : ℝ) ≤ (1 - (1 : ℝ) / (p : ℝ))⁻¹ := fun p hp => by
        have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp.two_le
        have : (0 : ℝ) < 1 - (1 : ℝ) / (p : ℝ) := by
          have : (1 : ℝ) / (p : ℝ) < 1 := by rw [div_lt_one (by linarith)]; linarith
          linarith
        exact (one_le_inv₀ this).mpr (by linarith [show (0 : ℝ) ≤ 1 / (p : ℝ) by positivity])
      have h1 : ∏ p ∈ (d * e * h).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
          ∏ p ∈ h.primeFactors ∪ (splitH d).2.primeFactors ∪ (splitH e).2.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ := by
        rw [← Finset.prod_sdiff hsub]
        have hrest : (1 : ℝ) ≤ ∏ p ∈ (h.primeFactors ∪ (splitH d).2.primeFactors ∪ (splitH e).2.primeFactors) \ (d * e * h).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          Finset.one_le_prod fun p hp => by
            have hpu := (mem_sdiff.mp hp).1
            rcases mem_union.mp hpu with hp1 | hp2
            · rcases mem_union.mp hp1 with hp' | hp'
              · exact hge1 p (Nat.prime_of_mem_primeFactors hp')
              · exact hge1 p (Nat.prime_of_mem_primeFactors hp')
            · exact hge1 p (Nat.prime_of_mem_primeFactors hp2)
        have hbase_nn : 0 ≤ ∏ p ∈ (d * e * h).primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          Finset.prod_nonneg fun p hp => by linarith [hge1 p (Nat.prime_of_mem_primeFactors hp)]
        nlinarith
      have h2 : ∏ p ∈ h.primeFactors ∪ (splitH d).2.primeFactors ∪ (splitH e).2.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
          (∏ p ∈ h.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
          (∏ p ∈ (splitH d).2.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) *
          (∏ p ∈ (splitH e).2.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹) := by
        have hstep : ∀ A B : Finset ℕ, (∀ p ∈ A, p.Prime) → (∀ p ∈ B, p.Prime) →
            ∏ p ∈ A ∪ B, (1 - (1 : ℝ) / (p : ℝ))⁻¹ ≤
              (∏ p ∈ A, (1 - (1 : ℝ) / (p : ℝ))⁻¹) * (∏ p ∈ B, (1 - (1 : ℝ) / (p : ℝ))⁻¹) := by
          intro A B hA hB
          rw [← Finset.prod_union_inter]
          have hgi : (1 : ℝ) ≤ ∏ p ∈ A ∩ B, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
            Finset.one_le_prod fun p hp => hge1 p (hA p (mem_inter.mp hp).1)
          have hu_nn : 0 ≤ ∏ p ∈ A ∪ B, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
            Finset.prod_nonneg fun p hp => by
              rcases mem_union.mp hp with h' | h'
              · linarith [hge1 p (hA p h')]
              · linarith [hge1 p (hB p h')]
          nlinarith
        have hb1 := hstep (h.primeFactors ∪ (splitH d).2.primeFactors) (splitH e).2.primeFactors
          (fun p hp => by rcases mem_union.mp hp with h' | h'
                          · exact Nat.prime_of_mem_primeFactors h'
                          · exact Nat.prime_of_mem_primeFactors h')
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
        have hb2 := hstep h.primeFactors (splitH d).2.primeFactors
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
          (fun p hp => Nat.prime_of_mem_primeFactors hp)
        have hnn3 : 0 ≤ ∏ p ∈ (splitH e).2.primeFactors, (1 - (1 : ℝ) / (p : ℝ))⁻¹ :=
          prod_nonneg fun p hp => by linarith [hge1 p (Nat.prime_of_mem_primeFactors hp)]
        exact le_trans hb1 (mul_le_mul_of_nonneg_right hb2 hnn3)
      exact le_trans h1 h2
    have hlcm_split : ∀ d e : ℕ, d ≠ 0 → e ≠ 0 → Nat.gcd d e ∣ h →
        Nat.lcm d e = Nat.lcm (splitH d).1 (splitH e).1 * (splitH d).2 * (splitH e).2 := by
      intro d e hd0 he0 hgd
      have hd1_pos : 0 < (splitH d).1 := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have hd2_pos : 0 < (splitH d).2 := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have he1_pos : 0 < (splitH e).1 := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have he2_pos : 0 < (splitH e).2 := prod_pos fun p hp => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hp).1).pos _
      have hl12_pos : 0 < Nat.lcm (splitH d).1 (splitH e).1 := Nat.lcm_pos hd1_pos he1_pos
      apply Nat.factorization_inj (Nat.ne_of_gt (Nat.lcm_pos (Nat.pos_of_ne_zero hd0) (Nat.pos_of_ne_zero he0)))
        (Nat.mul_ne_zero (Nat.mul_ne_zero (Nat.ne_of_gt hl12_pos) (Nat.ne_of_gt hd2_pos)) (Nat.ne_of_gt he2_pos))
      ext p
      rw [Nat.factorization_lcm hd0 he0, Finsupp.sup_apply,
        Nat.factorization_mul (Nat.mul_ne_zero (Nat.ne_of_gt hl12_pos) (Nat.ne_of_gt hd2_pos)) (Nat.ne_of_gt he2_pos),
        Nat.factorization_mul (Nat.ne_of_gt hl12_pos) (Nat.ne_of_gt hd2_pos),
        Nat.factorization_lcm (Nat.ne_of_gt hd1_pos) (Nat.ne_of_gt he1_pos)]
      simp only [Finsupp.add_apply, Finsupp.sup_apply]
      have hfd := congrArg (fun f => f p) (Nat.factorization_mul (Nat.ne_of_gt hd1_pos) (Nat.ne_of_gt hd2_pos))
      rw [hsplit_mul d hd0] at hfd; simp only [Finsupp.add_apply] at hfd
      have hfe := congrArg (fun f => f p) (Nat.factorization_mul (Nat.ne_of_gt he1_pos) (Nat.ne_of_gt he2_pos))
      rw [hsplit_mul e he0] at hfe; simp only [Finsupp.add_apply] at hfe
      by_cases hph : p ∈ h.primeFactors
      · have h2d0 : (splitH d).2.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization, hsplit_pf2 d hd0]; intro hm; exact (mem_filter.mp hm).2 hph)
        have h2e0 : (splitH e).2.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization, hsplit_pf2 e he0]; intro hm; exact (mem_filter.mp hm).2 hph)
        rw [h2d0] at hfd ⊢; rw [h2e0] at hfe ⊢; rw [hfd, hfe]; omega
      · have h1d0 : (splitH d).1.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization, hsplit_pf1 d hd0]; intro hm; exact hph (mem_filter.mp hm).2)
        have h1e0 : (splitH e).1.factorization p = 0 := Finsupp.notMem_support_iff.mp (by
          rw [Nat.support_factorization, hsplit_pf1 e he0]; intro hm; exact hph (mem_filter.mp hm).2)
        have hone0 : (splitH d).2.factorization p = 0 ∨ (splitH e).2.factorization p = 0 := by
          by_contra hboth; push Not at hboth
          have hd_mem : p ∈ (splitH d).2.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hboth.1
          have hpr := Nat.prime_of_mem_primeFactors hd_mem
          have hpd : p ∣ d := dvd_trans (Nat.dvd_of_mem_primeFactors hd_mem) ⟨(splitH d).1, by rw [mul_comm]; exact (hsplit_mul d hd0).symm⟩
          have he_mem : p ∈ (splitH e).2.primeFactors := by
            rw [← Nat.support_factorization]; exact Finsupp.mem_support_iff.mpr hboth.2
          have hpe : p ∣ e := dvd_trans (Nat.dvd_of_mem_primeFactors he_mem) ⟨(splitH e).1, by rw [mul_comm]; exact (hsplit_mul e he0).symm⟩
          exact hph (hpr.mem_primeFactors (dvd_trans (Nat.dvd_gcd hpd hpe) hgd) (Nat.ne_of_gt hh_pos))
        rw [h1d0] at hfd ⊢; rw [h1e0] at hfe ⊢; rcases hone0 with hz | hz
        · rw [hz] at hfd ⊢; rw [hfd, hfe]; omega
        · rw [hz] at hfe ⊢; rw [hfd, hfe]; omega
    have hrank_one : ∀ r0 d, d ∈ validD r0 →
        (1 : ℝ) ≤ Real.exp (1 / 4 : ℝ) * Real.exp (-(r0 : ℝ) / 64) * (d : ℝ) ^ (δ_fn r0) := by
      intro r0 d hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (mem_Icc.mp (mem_filter.mp hd).1).1
      dsimp only [δ_fn]
      by_cases hr16 : 16 ≤ r0
      · rw [if_pos hr16]
        have hgt : (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) := by
          have := (mem_filter.mp hd).2; rw [if_pos hr16] at this; exact this.1
        have h1 := Real.rpow_le_rpow (by positivity) hgt.le (show (0 : ℝ) ≤ (r0 : ℝ) / (4 * Real.log (x : ℝ)) by positivity)
        rw [← Real.rpow_mul hx_pos.le, Real.rpow_def_of_pos hx_pos,
          show Real.log (x : ℝ) * ((1 / 16 : ℝ) * ((r0 : ℝ) / (4 * Real.log (x : ℝ)))) = (r0 : ℝ) / 64 by
            field_simp [hlogx_pos.ne']; ring] at h1
        have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_pos (-(r0 : ℝ) / 64)).le
        rw [← Real.exp_add, show -(r0 : ℝ) / 64 + (r0 : ℝ) / 64 = 0 by ring, Real.exp_zero] at h2
        have he1 : (1 : ℝ) ≤ Real.exp (1 / 4 : ℝ) := Real.one_le_exp (by norm_num)
        nlinarith
      · rw [if_neg hr16, Real.rpow_zero, mul_one, ← Real.exp_add]
        exact Real.one_le_exp (by
          have : (r0 : ℝ) ≤ 15 := by exact_mod_cast (show r0 ≤ 15 by omega)
          linarith)
    have hfac_prod : ∀ (u : ℕ) (δ : ℝ), u ≠ 0 →
        (((u : ℝ) / (Nat.totient u : ℝ)) ^ 2) * (u : ℝ) ^ (δ - 1) =
          ∏ p ∈ u.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((u.factorization p : ℝ) * (δ - 1))) := by
      intro u δ hu
      rw [nat_div_totient_eq_prod u hu, ← Finset.prod_pow]
      have hur : (u : ℝ) ^ (δ - 1) = ∏ p ∈ u.primeFactors, (p : ℝ) ^ ((u.factorization p : ℝ) * (δ - 1)) := by
        have h1 : (u : ℝ) = ∏ p ∈ u.primeFactors, ((p : ℝ) ^ u.factorization p) := by
          conv_lhs => rw [show u = ∏ p ∈ u.primeFactors, p ^ u.factorization p by simpa only [Finsupp.prod, Nat.support_factorization] using (Nat.prod_factorization_pow_eq_self hu).symm]
          rw [Nat.cast_prod]; refine prod_congr rfl fun p _ => by push_cast; rfl
        rw [h1, ← Real.finsetProd_rpow _ _ (fun _ _ => by positivity)]
        refine prod_congr rfl fun p _ => by rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg p)]
      rw [hur, ← Finset.prod_mul_distrib]
      refine prod_congr rfl fun p hp => ?_
      have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (Nat.prime_of_mem_primeFactors hp).two_le
      congr 1; congr 1; field_simp [show (p : ℝ) ≠ 0 by linarith, show (p : ℝ) - 1 ≠ 0 by linarith]
    let F : ℕ → ℕ → Finset (ℕ × ℕ) := fun g₁ g₂ =>
      (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Pr ∧ u.primeFactors.card = k - a - g₁.primeFactors.card) ×ˢ
      (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Ps ∧ u.primeFactors.card = l - b - g₂.primeFactors.card)
    let target := (G₁ ×ˢ G₂).biUnion fun gg => (F gg.1 gg.2).image fun uv => (gg.1 * uv.1, gg.2 * uv.2)
    have heq_target : ∑ g₁ ∈ G₁, ∑ g₂ ∈ G₂,
          ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ) *
          (∑ d' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Pr ∧ u.primeFactors.card = k - a - g₁.primeFactors.card),
            ∏ p ∈ d'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((d'.factorization p : ℝ) * (δr - 1)))) *
          (∑ e' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Ps ∧ u.primeFactors.card = l - b - g₂.primeFactors.card),
            ∏ p ∈ e'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e'.factorization p : ℝ) * (δs - 1)))) =
        ∑ p ∈ (G₁ ×ˢ G₂).sigma (fun gg => F gg.1 gg.2),
          ((p.1.1 : ℝ) ^ δr * (p.1.2 : ℝ) ^ δs) / (Nat.lcm p.1.1 p.1.2 : ℝ) *
          (∏ q ∈ p.2.1.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ ((p.2.1.factorization q : ℝ) * (δr - 1)))) *
          (∏ q ∈ p.2.2.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ ((p.2.2.factorization q : ℝ) * (δs - 1)))) := by
      rw [Finset.sum_sigma, Finset.sum_product]
      refine sum_congr rfl fun g₁ _ => sum_congr rfl fun g₂ _ => ?_
      rw [mul_assoc, Finset.sum_mul_sum, Finset.mul_sum]
      conv_lhs => arg 2; ext i; rw [Finset.mul_sum]
      rw [← Finset.sum_product']
      refine sum_congr rfl fun uv _ => by ring
    rw [heq_target, ← Finset.sum_product']
    let Φ : ℕ × ℕ → Σ gg : ℕ × ℕ, ℕ × ℕ := fun de => ⟨((splitH de.1).1, (splitH de.2).1), ((splitH de.1).2, (splitH de.2).2)⟩
    let Sgood := (validD r ×ˢ validD s).filter (fun de => Nat.gcd de.1 de.2 ∣ h ∧ de.1.primeFactors.card + a = k ∧ de.2.primeFactors.card + b = l)
    have hSgood_eq : ∑ de ∈ validD r ×ˢ validD s,
          (if Nat.gcd de.1 de.2 ∣ h ∧ de.1.primeFactors.card + a = k ∧ de.2.primeFactors.card + b = l then
            (((de.1 * de.2 * h : ℕ) : ℝ) / (Nat.totient (de.1 * de.2 * h) : ℝ)) ^ 2 / (Nat.lcm de.1 de.2 : ℝ)
          else 0) =
        ∑ de ∈ Sgood, (((de.1 * de.2 * h : ℕ) : ℝ) / (Nat.totient (de.1 * de.2 * h) : ℝ)) ^ 2 / (Nat.lcm de.1 de.2 : ℝ) := by
      rw [Finset.sum_filter]
    rw [hSgood_eq]
    have hΦ_mem : ∀ de ∈ Sgood, Φ de ∈ (G₁ ×ˢ G₂).sigma (fun gg => F gg.1 gg.2) := by
      intro ⟨d, e⟩ hde
      have ⟨hmem, _, hkd, hke⟩ := mem_filter.mp hde
      have ⟨hd, he⟩ := mem_product.mp hmem
      have hd0 : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
      have he0 : e ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp he).1).1
      have ⟨hg1, hd2⟩ := hsplit_mem r d hd
      have ⟨hg2, he2⟩ := hsplit_mem s e he
      have hcd : (splitH d).2.primeFactors.card = k - a - (splitH d).1.primeFactors.card := by
        have hc := hsplit_card d hd0
        have hkd' : d.primeFactors.card + a = k := hkd
        omega
      have hce : (splitH e).2.primeFactors.card = l - b - (splitH e).1.primeFactors.card := by
        have hc := hsplit_card e he0
        have hke' : e.primeFactors.card + b = l := hke
        omega
      exact mem_sigma.mpr ⟨mem_product.mpr ⟨hg1, hg2⟩,
        mem_product.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp hd2).1, (mem_filter.mp hd2).2, hcd⟩,
          mem_filter.mpr ⟨(mem_filter.mp he2).1, (mem_filter.mp he2).2, hce⟩⟩⟩
    have hΦ_inj : Set.InjOn Φ (Sgood : Set (ℕ × ℕ)) := by
      intro ⟨d₁, e₁⟩ h₁ ⟨d₂, e₂⟩ h₂ hEq
      have ⟨hm₁, _, _, _⟩ := mem_filter.mp h₁
      have ⟨hm₂, _, _, _⟩ := mem_filter.mp h₂
      have hd1 : d₁ ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hm₁).1).1).1
      have he1 : e₁ ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hm₁).2).1).1
      have hd2 : d₂ ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hm₂).1).1).1
      have he2 : e₂ ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp (mem_product.mp hm₂).2).1).1
      have hg1 : (splitH d₁).1 = (splitH d₂).1 := by
        have := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.1.1) hEq; exact this
      have hg2 : (splitH e₁).1 = (splitH e₂).1 := by
        have := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.1.2) hEq; exact this
      have hu1 : (splitH d₁).2 = (splitH d₂).2 := by
        have := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.2.1) hEq; exact this
      have hu2 : (splitH e₁).2 = (splitH e₂).2 := by
        have := congrArg (fun z : Σ _ : ℕ × ℕ, ℕ × ℕ => z.2.2) hEq; exact this
      exact Prod.ext (by rw [← hsplit_mul d₁ hd1, ← hsplit_mul d₂ hd2, hg1, hu1])
        (by rw [← hsplit_mul e₁ he1, ← hsplit_mul e₂ he2, hg2, hu2])
    have hval_le : ∀ de ∈ Sgood,
        (((de.1 * de.2 * h : ℕ) : ℝ) / (Nat.totient (de.1 * de.2 * h) : ℝ)) ^ 2 / (Nat.lcm de.1 de.2 : ℝ) ≤
          (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2) *
            (((Φ de).1.1 : ℝ) ^ δr * ((Φ de).1.2 : ℝ) ^ δs) / (Nat.lcm (Φ de).1.1 (Φ de).1.2 : ℝ) *
            (∏ q ∈ (Φ de).2.1.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ (((Φ de).2.1.factorization q : ℝ) * (δr - 1)))) *
            (∏ q ∈ (Φ de).2.2.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ (((Φ de).2.2.factorization q : ℝ) * (δs - 1)))) := by
      intro ⟨d, e⟩ hde
      have ⟨hmem, hgd, _, _⟩ := mem_filter.mp hde
      have ⟨hd, he⟩ := mem_product.mp hmem
      have hd0 : d ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp hd).1).1
      have he0 : e ≠ 0 := Nat.ne_of_gt (mem_Icc.mp (mem_filter.mp he).1).1
      have hd2_0 : (splitH d).2 ≠ 0 := Nat.ne_of_gt (prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos _)
      have he2_0 : (splitH e).2 ≠ 0 := Nat.ne_of_gt (prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos _)
      have hd1_0 : (splitH d).1 ≠ 0 := Nat.ne_of_gt (prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos _)
      have he1_0 : (splitH e).1 ≠ 0 := Nat.ne_of_gt (prod_pos fun q hq => pow_pos (Nat.prime_of_mem_primeFactors (mem_filter.mp hq).1).pos _)
      have htot := pow_le_pow_left₀ (by positivity) (htot_split d e hd0 he0) 2
      have hlcm := hlcm_split d e hd0 he0 hgd
      have hr1_d := hrank_one r d hd
      have hr1_e := hrank_one s e he
      have he_half : Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ) ≤ 2 := by
        rw [← Real.exp_add]; norm_num; linarith [exp_half_lt]
      have hr_prod : (1 : ℝ) ≤ 2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) *
          (((splitH d).1 : ℝ) ^ δr * ((splitH d).2 : ℝ) ^ δr) *
          (((splitH e).1 : ℝ) ^ δs * ((splitH e).2 : ℝ) ^ δs) := by
        have hd_pow : (d : ℝ) ^ δr = ((splitH d).1 : ℝ) ^ δr * ((splitH d).2 : ℝ) ^ δr := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hsplit_mul d hd0]
        have he_pow : (e : ℝ) ^ δs = ((splitH e).1 : ℝ) ^ δs * ((splitH e).2 : ℝ) ^ δs := by
          rw [← Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ← Nat.cast_mul, hsplit_mul e he0]
        rw [← hd_pow, ← he_pow]
        have hmul := mul_le_mul hr1_d hr1_e (by norm_num) (by positivity)
        have hexp_eq : Real.exp (1 / 4 : ℝ) * Real.exp (-(r : ℝ) / 64) * (d : ℝ) ^ δr *
            (Real.exp (1 / 4 : ℝ) * Real.exp (-(s : ℝ) / 64) * (e : ℝ) ^ δs) =
            (Real.exp (1 / 4 : ℝ) * Real.exp (1 / 4 : ℝ)) * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) *
              (d : ℝ) ^ δr * (e : ℝ) ^ δs := by
          rw [show -(r : ℝ) / 64 - (s : ℝ) / 64 = -(r : ℝ) / 64 + -(s : ℝ) / 64 by ring, Real.exp_add]; ring
        rw [hexp_eq] at hmul
        nlinarith [show 0 ≤ Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * (d : ℝ) ^ δr * (e : ℝ) ^ δs by positivity]
      have hfp_d := hfac_prod (splitH d).2 δr hd2_0
      have hfp_e := hfac_prod (splitH e).2 δs he2_0
      change _ ≤ (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2) *
        (((splitH d).1 : ℝ) ^ δr * ((splitH e).1 : ℝ) ^ δs) / (Nat.lcm (splitH d).1 (splitH e).1 : ℝ) *
        (∏ q ∈ (splitH d).2.primeFactors, _) * (∏ q ∈ (splitH e).2.primeFactors, _)
      rw [← hfp_d, ← hfp_e, hlcm]; push_cast
      have hrpd : ((splitH d).2 : ℝ) ^ (δr - 1) = ((splitH d).2 : ℝ) ^ δr / ((splitH d).2 : ℝ) := by
        rw [Real.rpow_sub (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd2_0)), Real.rpow_one]
      have hrpe : ((splitH e).2 : ℝ) ^ (δs - 1) = ((splitH e).2 : ℝ) ^ δs / ((splitH e).2 : ℝ) := by
        rw [Real.rpow_sub (Nat.cast_pos.mpr (Nat.pos_of_ne_zero he2_0)), Real.rpow_one]
      rw [hrpd, hrpe]
      have hlcm_pos_r : (0 : ℝ) < (Nat.lcm (splitH d).1 (splitH e).1 : ℝ) :=
        Nat.cast_pos.mpr (Nat.lcm_pos (Nat.pos_of_ne_zero hd1_0) (Nat.pos_of_ne_zero he1_0))
      have hd2_pos_r : (0 : ℝ) < ((splitH d).2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hd2_0)
      have he2_pos_r : (0 : ℝ) < ((splitH e).2 : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero he2_0)
      have hstep1 := div_le_div_of_nonneg_right htot (mul_pos (mul_pos hlcm_pos_r hd2_pos_r) he2_pos_r).le
      have hstep2 := mul_le_mul_of_nonneg_right hr_prod (show 0 ≤ (((h : ℝ) / (Nat.totient h : ℝ)) *
        (((splitH d).2 : ℝ) / (Nat.totient (splitH d).2 : ℝ)) *
        (((splitH e).2 : ℝ) / (Nat.totient (splitH e).2 : ℝ))) ^ 2 /
        ((Nat.lcm (splitH d).1 (splitH e).1 : ℝ) * ((splitH d).2 : ℝ) * ((splitH e).2 : ℝ)) by positivity)
      have hrew : (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) *
          (((splitH d).1 : ℝ) ^ δr * ((splitH d).2 : ℝ) ^ δr) *
          (((splitH e).1 : ℝ) ^ δs * ((splitH e).2 : ℝ) ^ δs)) *
          ((((h : ℝ) / (Nat.totient h : ℝ)) *
            (((splitH d).2 : ℝ) / (Nat.totient (splitH d).2 : ℝ)) *
            (((splitH e).2 : ℝ) / (Nat.totient (splitH e).2 : ℝ))) ^ 2 /
          ((Nat.lcm (splitH d).1 (splitH e).1 : ℝ) * ((splitH d).2 : ℝ) * ((splitH e).2 : ℝ))) =
          (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2) *
            (((splitH d).1 : ℝ) ^ δr * ((splitH e).1 : ℝ) ^ δs) / (Nat.lcm (splitH d).1 (splitH e).1 : ℝ) *
            ((((splitH d).2 : ℝ) / (Nat.totient (splitH d).2 : ℝ)) ^ 2 * (((splitH d).2 : ℝ) ^ δr / ((splitH d).2 : ℝ))) *
            ((((splitH e).2 : ℝ) / (Nat.totient (splitH e).2 : ℝ)) ^ 2 * (((splitH e).2 : ℝ) ^ δs / ((splitH e).2 : ℝ))) := by
        field_simp [hlcm_pos_r.ne', hd2_pos_r.ne', he2_pos_r.ne']
      rw [one_mul, hrew] at hstep2; push_cast at hstep1; exact le_trans hstep1 hstep2
    calc ∑ de ∈ Sgood, (((de.1 * de.2 * h : ℕ) : ℝ) / (Nat.totient (de.1 * de.2 * h) : ℝ)) ^ 2 / (Nat.lcm de.1 de.2 : ℝ)
        ≤ ∑ de ∈ Sgood, (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2) *
            (((Φ de).1.1 : ℝ) ^ δr * ((Φ de).1.2 : ℝ) ^ δs) / (Nat.lcm (Φ de).1.1 (Φ de).1.2 : ℝ) *
            (∏ q ∈ (Φ de).2.1.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ (((Φ de).2.1.factorization q : ℝ) * (δr - 1)))) *
            (∏ q ∈ (Φ de).2.2.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ (((Φ de).2.2.factorization q : ℝ) * (δs - 1)))) :=
          sum_le_sum hval_le
      _ = (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2) *
          ∑ p ∈ Sgood.image Φ,
            (((p.1.1 : ℝ) ^ δr * (p.1.2 : ℝ) ^ δs) / (Nat.lcm p.1.1 p.1.2 : ℝ) *
            (∏ q ∈ p.2.1.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ ((p.2.1.factorization q : ℝ) * (δr - 1)))) *
            (∏ q ∈ p.2.2.primeFactors, (((q : ℝ) / ((q : ℝ) - 1)) ^ 2 * (q : ℝ) ^ ((p.2.2.factorization q : ℝ) * (δs - 1))))) := by
          rw [Finset.mul_sum, Finset.sum_image hΦ_inj]
          refine sum_congr rfl fun de _ => by ring
      _ ≤ (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2) * _ := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact Finset.sum_le_sum_of_subset_of_nonneg (fun p hp => by
            rcases mem_image.mp hp with ⟨de, hde, rfl⟩; exact hΦ_mem de hde)
            (fun _ _ _ => mul_nonneg (mul_nonneg (by positivity) (prod_nonneg fun _ _ => by positivity))
              (prod_nonneg fun _ _ => by positivity))
  have hG₁₂ := rankin_h_sum_le h M8 (z_eff r) (z_eff s) δr δs hh_pos (by dsimp [δr, δ_fn]; split_ifs <;> positivity)
    (by dsimp [δs, δ_fn]; split_ifs <;> positivity)
    (by intro p hp; dsimp only [δr, δ_fn]
        by_cases h16 : 16 ≤ r
        · rw [if_pos h16]
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ (x : ℝ) ^ (1 / (r : ℝ)) :=
            le_trans (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2 : (p : ℝ) ≤ (z_eff r : ℝ))
              (by dsimp only [z_eff]; rw [if_pos h16]; exact Nat.floor_le (by positivity))
          have hlp := Real.log_le_log hp_pos hp_le
          rw [Real.log_rpow hx_pos] at hlp
          rw [Real.rpow_def_of_pos hp_pos]
          exact Real.exp_le_exp.mpr (by
            calc Real.log (p : ℝ) * ((r : ℝ) / (4 * Real.log (x : ℝ)))
                ≤ (1 / (r : ℝ) * Real.log (x : ℝ)) * ((r : ℝ) / (4 * Real.log (x : ℝ))) :=
                  mul_le_mul_of_nonneg_right hlp (by positivity)
              _ = 1 / 4 := by field_simp [hlogx_pos.ne', (show (r : ℝ) ≠ 0 by positivity)])
        · rw [if_neg h16]; simp only [Real.rpow_zero]; exact Real.one_le_exp (by norm_num))
    (by intro p hp; dsimp only [δs, δ_fn]
        by_cases h16 : 16 ≤ s
        · rw [if_pos h16]
          have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (mem_filter.mp hp).2.pos
          have hp_le : (p : ℝ) ≤ (x : ℝ) ^ (1 / (s : ℝ)) :=
            le_trans (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hp).1).2 : (p : ℝ) ≤ (z_eff s : ℝ))
              (by dsimp only [z_eff]; rw [if_pos h16]; exact Nat.floor_le (by positivity))
          have hlp := Real.log_le_log hp_pos hp_le
          rw [Real.log_rpow hx_pos] at hlp
          rw [Real.rpow_def_of_pos hp_pos]
          exact Real.exp_le_exp.mpr (by
            calc Real.log (p : ℝ) * ((s : ℝ) / (4 * Real.log (x : ℝ)))
                ≤ (1 / (s : ℝ) * Real.log (x : ℝ)) * ((s : ℝ) / (4 * Real.log (x : ℝ))) :=
                  mul_le_mul_of_nonneg_right hlp (by positivity)
              _ = 1 / 4 := by field_simp [hlogx_pos.ne', (show (s : ℝ) ≠ 0 by positivity)])
        · rw [if_neg h16]; simp only [Real.rpow_zero]; exact Real.one_le_exp (by norm_num))
  have hlam_r : ∀ t : ℕ,
      ∑ d' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Pr ∧ u.primeFactors.card = t),
        ∏ p ∈ d'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((d'.factorization p : ℝ) * (δr - 1))) ≤
      6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L := by
    intro t
    have hm := multinomial_smooth_sum_le Pr (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2) M8 t
      (fun p e => ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e : ℝ) * (δr - 1)))
      (fun _ _ _ => by positivity)
    have hΛ_le : ∑ p ∈ Pr, ∑ e ∈ Icc 1 M8,
          ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e : ℝ) * (δr - 1)) ≤ L + 30 := by
      let reff := if 16 ≤ r then r else 8
      have hr_R : (r : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hrR
      have hb := Lambda_bound_all x reff hx10000 (by dsimp [reff]; split_ifs <;> omega)
        (by dsimp [reff]; split_ifs <;> push_cast <;> linarith : (reff : ℝ) ≤ Real.log (x : ℝ) / 4)
      have hδ_eq : (if 16 ≤ reff then (reff : ℝ) / (4 * Real.log (x : ℝ)) else 0) = δr := by
        dsimp only [reff, δr, δ_fn]; by_cases h16 : 16 ≤ r <;> simp [h16]
      have hz_eq : ⌊(x : ℝ) ^ (1 / (reff : ℝ))⌋₊ = z_eff r := by
        dsimp only [reff, z_eff, z_fn, M8]; by_cases h16 : 16 ≤ r <;> simp [h16]
      have hM8_le_3x : M8 ≤ 3 * x := by
        have : (M8 : ℝ) ≤ (x : ℝ) := le_trans hM8_le (by
          conv_rhs => rw [← Real.rpow_one (x : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num))
        have : M8 ≤ x := by exact_mod_cast this
        omega
      refine le_trans ?_ hb
      dsimp only at *; rw [hδ_eq, hz_eq]
      refine le_trans (sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      rw [← Finset.mul_sum]
      have hp3 : p ≠ 2 := by have := (mem_filter.mp hp).2.1; omega
      rw [if_neg hp3]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hM8_le_3x) fun _ _ _ => by positivity) (by positivity)
    have hp_le := poisson_term_le (L + 30) (by linarith) t
    have hpow_mono := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) hΛ_le t)
      (Nat.cast_nonneg t.factorial)
    have hexp_eq : Real.exp (L + 30) = Real.exp 30 * Real.log (x : ℝ) := by
      rw [Real.exp_add, Real.exp_log hlogx_pos]; ring
    have hsqrt_mono : Real.sqrt L ≤ Real.sqrt (L + 30) := Real.sqrt_le_sqrt (by linarith)
    rw [hexp_eq] at hp_le
    have hlast : 6 * (Real.exp 30 * Real.log (x : ℝ)) / Real.sqrt (L + 30) ≤
        6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L := by
      rw [← mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL_pos) hsqrt_mono
    exact le_trans hm (le_trans hpow_mono (le_trans hp_le hlast))
  have hlam_s : ∀ t : ℕ,
      ∑ e' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Ps ∧ u.primeFactors.card = t),
        ∏ p ∈ e'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e'.factorization p : ℝ) * (δs - 1))) ≤
      6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L := by
    intro t
    have hm := multinomial_smooth_sum_le Ps (fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2) M8 t
      (fun p e => ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e : ℝ) * (δs - 1)))
      (fun _ _ _ => by positivity)
    have hΛ_le : ∑ p ∈ Ps, ∑ e ∈ Icc 1 M8,
          ((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e : ℝ) * (δs - 1)) ≤ L + 30 := by
      let seff := if 16 ≤ s then s else 8
      have hs_R : (s : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast hsR
      have hb := Lambda_bound_all x seff hx10000 (by dsimp [seff]; split_ifs <;> omega)
        (by dsimp [seff]; split_ifs <;> push_cast <;> linarith : (seff : ℝ) ≤ Real.log (x : ℝ) / 4)
      have hδ_eq : (if 16 ≤ seff then (seff : ℝ) / (4 * Real.log (x : ℝ)) else 0) = δs := by
        dsimp only [seff, δs, δ_fn]; by_cases h16 : 16 ≤ s <;> simp [h16]
      have hz_eq : ⌊(x : ℝ) ^ (1 / (seff : ℝ))⌋₊ = z_eff s := by
        dsimp only [seff, z_eff, z_fn, M8]; by_cases h16 : 16 ≤ s <;> simp [h16]
      have hM8_le_3x : M8 ≤ 3 * x := by
        have : (M8 : ℝ) ≤ (x : ℝ) := le_trans hM8_le (by
          conv_rhs => rw [← Real.rpow_one (x : ℝ)]
          exact Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num))
        have : M8 ≤ x := by exact_mod_cast this
        omega
      refine le_trans ?_ hb
      dsimp only at *; rw [hδ_eq, hz_eq]
      refine le_trans (sum_le_sum fun p hp => ?_) (Finset.sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity)
      rw [← Finset.mul_sum]
      have hp3 : p ≠ 2 := by have := (mem_filter.mp hp).2.1; omega
      rw [if_neg hp3]
      refine mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg (Icc_subset_Icc_right hM8_le_3x) fun _ _ _ => by positivity) (by positivity)
    have hp_le := poisson_term_le (L + 30) (by linarith) t
    have hpow_mono := div_le_div_of_nonneg_right
      (pow_le_pow_left₀ (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) hΛ_le t)
      (Nat.cast_nonneg t.factorial)
    have hexp_eq : Real.exp (L + 30) = Real.exp 30 * Real.log (x : ℝ) := by
      rw [Real.exp_add, Real.exp_log hlogx_pos]; ring
    have hsqrt_mono : Real.sqrt L ≤ Real.sqrt (L + 30) := Real.sqrt_le_sqrt (by linarith)
    rw [hexp_eq] at hp_le
    have hlast : 6 * (Real.exp 30 * Real.log (x : ℝ)) / Real.sqrt (L + 30) ≤
        6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L := by
      rw [← mul_assoc]
      exact div_le_div_of_nonneg_left (by positivity) (Real.sqrt_pos.mpr hL_pos) hsqrt_mono
    exact le_trans hm (le_trans hpow_mono (le_trans hp_le hlast))
  have hprod_main := sum_le_sum fun d hd => sum_le_sum fun e he => hde_bound d hd e he
  simp_rw [Finset.sum_add_distrib, ← Finset.mul_sum] at hprod_main
  have hcomb_main :
      ∑ g₁ ∈ G₁, ∑ g₂ ∈ G₂,
        ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ) *
        (∑ d' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Pr ∧ u.primeFactors.card = k - a - g₁.primeFactors.card),
          ∏ p ∈ d'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((d'.factorization p : ℝ) * (δr - 1)))) *
        (∑ e' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Ps ∧ u.primeFactors.card = l - b - g₂.primeFactors.card),
          ∏ p ∈ e'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e'.factorization p : ℝ) * (δs - 1)))) ≤
      (100 * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 25) *
        ((6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L) ^ 2) := by
    have h1 : ∀ g₁ ∈ G₁, ∀ g₂ ∈ G₂,
        ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ) *
        (∑ d' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Pr ∧ u.primeFactors.card = k - a - g₁.primeFactors.card),
          ∏ p ∈ d'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((d'.factorization p : ℝ) * (δr - 1)))) *
        (∑ e' ∈ (Icc 1 M8).filter (fun u => u.primeFactors ⊆ Ps ∧ u.primeFactors.card = l - b - g₂.primeFactors.card),
          ∏ p ∈ e'.primeFactors, (((p : ℝ) / ((p : ℝ) - 1)) ^ 2 * (p : ℝ) ^ ((e'.factorization p : ℝ) * (δs - 1)))) ≤
        ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ) *
          ((6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L) ^ 2) := by
      intro g₁ _ g₂ _
      have hr1' := hlam_r (k - a - g₁.primeFactors.card)
      have hs1' := hlam_s (l - b - g₂.primeFactors.card)
      rw [sq, mul_assoc]
      exact mul_le_mul_of_nonneg_left
        (mul_le_mul hr1' hs1' (sum_nonneg fun _ _ => prod_nonneg fun _ _ => by positivity) (by positivity))
        (by positivity)
    calc _ ≤ ∑ g₁ ∈ G₁, ∑ g₂ ∈ G₂,
          ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ) *
            ((6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L) ^ 2) :=
          sum_le_sum fun g₁ hg₁ => sum_le_sum fun g₂ hg₂ => h1 g₁ hg₁ g₂ hg₂
      _ = (∑ g₁ ∈ G₁, ∑ g₂ ∈ G₂,
            ((g₁ : ℝ) ^ δr * (g₂ : ℝ) ^ δs) / (Nat.lcm g₁ g₂ : ℝ)) *
            ((6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L) ^ 2) := by
          rw [Finset.sum_mul]; refine sum_congr rfl fun _ _ => by rw [Finset.sum_mul]
      _ ≤ (100 * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 25) *
            ((6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L) ^ 2) :=
          mul_le_mul_of_nonneg_right hG₁₂ (by positivity)
  have halg : (64 * (mr : ℝ) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2) *
      (2 * Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) *
        ((h : ℝ) / (Nat.totient h : ℝ)) ^ 2 *
        ((100 * ((h : ℝ) / (Nat.totient h : ℝ)) ^ 25) *
          ((6 * Real.exp 30 * Real.log (x : ℝ) / Real.sqrt L) ^ 2))) =
      (128 * 36 * Real.exp 60 * 100 * (mr : ℝ) ^ 2 *
        Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) *
        ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
    have hsqL : (Real.sqrt L) ^ 2 = L := Real.sq_sqrt hL_pos.le
    have hexp60 : (Real.exp 30) ^ 2 = Real.exp 60 := by rw [sq, ← Real.exp_add]; norm_num
    dsimp only [K]
    simp only [div_pow, mul_pow, hsqL, hexp60]
    field_simp [hlogx_pos.ne', hL_pos.ne']; ring
  have htot := le_trans hmain_fac (mul_le_mul_of_nonneg_left hcomb_main (by positivity))
  have htot2 := mul_le_mul_of_nonneg_left htot (show 0 ≤ 64 * (mr : ℝ) ^ 2 * (x : ℝ) / (Real.log (x : ℝ)) ^ 2 by positivity)
  rw [halg] at htot2
  have h128 : (128 : ℝ) ≤ 6400 := by norm_num
  have hpos_r : 0 ≤ (36 * Real.exp 60 * 100 * (mr : ℝ) ^ 2 *
      Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) *
      ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by positivity
  linarith

set_option maxHeartbeats 800000 in
open Finset in
theorem OMA.solution : OMA.R_oeis_a337455_R2.H2 := by
  classical
  intro A
  let K : ℕ := 27
  let C_core : ℝ := (10 : ℝ) ^ 56
  let C : ℕ := 10 ^ 60 * (2 * A + 1) ^ 2
  obtain ⟨x₀, hx₀⟩ := exists_h2_threshold A
  refine ⟨K, C, x₀, ?_⟩
  intro x hx h hh_pos hh_le hh_even k hk l hl
  obtain ⟨hx100k, hL16, hR₀_log, h3_gt, hlog_min, hrad_le_x, hrad_sq, hbad_err, htail_err, hsieve_err⟩ := hx₀ x hx
  have hx_pos : (0 : ℝ) < (x : ℝ) := by positivity
  have hx_gt1 : (1 : ℝ) < (x : ℝ) := by exact_mod_cast (show 1 < x by omega)
  have hlogx_pos : 0 < Real.log (x : ℝ) := Real.log_pos hx_gt1
  have hL_pos : 0 < Real.log (Real.log (x : ℝ)) := by linarith
  let L := Real.log (Real.log (x : ℝ))
  let R₀ := ⌈200 * L⌉₊
  have hR₀_ge : 200 * L ≤ (R₀ : ℝ) := Nat.le_ceil _
  have hR₀_lt : (R₀ : ℝ) < 200 * L + 1 := Nat.ceil_lt_add_one (by positivity)
  have hR₀_lo : 16 ≤ R₀ := by
    have : (16 : ℝ) ≤ (R₀ : ℝ) := by linarith
    exact_mod_cast this
  have hR₀_hi : (R₀ : ℝ) ≤ Real.log (x : ℝ) / 4 := by linarith
  have h3_R₀ : (3 : ℝ) < (x : ℝ) ^ (1 / ((R₀ : ℝ) + 1)) :=
    lt_of_lt_of_le h3_gt (Real.rpow_le_rpow_of_exponent_le hx_gt1.le
      (one_div_le_one_div_of_le (by positivity) (by linarith)))
  have hh_le_x : h ≤ x := le_trans hh_le (by simpa only [mul_assoc] using hrad_le_x)
  let cell := (Ioc x (2 * x)).filter (fun m => m.primeFactors.card = k ∧ (m + h).primeFactors.card = l)
  -- Bad and tail sets
  let z₀ := ⌊(x : ℝ) ^ (1 / (R₀ : ℝ))⌋₊
  let Bad := (Ioc x (2 * x)).filter (fun m => ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧
      (x : ℝ) ^ (1 / 16 : ℝ) < (p : ℝ) ^ e ∧ (p ^ e ∣ m ∨ p ^ e ∣ m + h))
  let Tail1 := (Ioc x (3 * x)).filter (fun n => ∃ d : ℕ, d ∣ n ∧
      (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo z₀)
  let Tail := (Ioc x (2 * x)).filter (fun m => m ∈ Tail1 ∨ m + h ∈ Tail1)
  let Good := cell.filter (fun m => m ∉ Bad ∧ m ∉ Tail)
  have hsplit_cell : (cell.card : ℝ) ≤ (Good.card : ℝ) + (Bad.card : ℝ) + (Tail.card : ℝ) := by
    have hsub : cell ⊆ Good ∪ Bad ∪ Tail := by
      intro m hm
      by_cases hb : m ∈ Bad
      · exact mem_union_left _ (mem_union_right _ hb)
      · by_cases ht : m ∈ Tail
        · exact mem_union_right _ ht
        · exact mem_union_left _ (mem_union_left _ (mem_filter.mpr ⟨hm, hb, ht⟩))
    have hc := le_trans (card_le_card hsub) (le_trans (card_union_le _ _) (Nat.add_le_add_right (card_union_le _ _) _))
    exact_mod_cast hc
  have hBad_le : (Bad.card : ℝ) ≤ (x : ℝ) / L :=
    le_trans (bad_prime_power_bound x h (by omega) hh_le_x) hbad_err
  have hTail_le : (Tail.card : ℝ) ≤ 2 * (x : ℝ) / L := by
    have hsub1 : Tail.filter (fun m => m ∈ Tail1) ⊆ Tail1 := fun m hm => (mem_filter.mp hm).2
    have hsub2 : (Tail.filter (fun m => m + h ∈ Tail1)).image (· + h) ⊆ Tail1 := by
      intro n hn; rcases mem_image.mp hn with ⟨m, hm, rfl⟩; exact (mem_filter.mp hm).2
    have h1 : (Tail.filter (fun m => m ∈ Tail1)).card ≤ Tail1.card := card_le_card hsub1
    have h2 : (Tail.filter (fun m => m + h ∈ Tail1)).card ≤ Tail1.card := by
      have := card_le_card hsub2
      rwa [card_image_of_injective _ (fun _ _ hab => by omega)] at this
    have hu : Tail.card ≤ 2 * Tail1.card := by
      have : Tail = Tail.filter (fun m => m ∈ Tail1) ∪ Tail.filter (fun m => m + h ∈ Tail1) := by
        ext m; simp only [Tail, mem_filter, mem_union]; tauto
      rw [this]; exact le_trans (card_union_le _ _) (by omega)
    have ht1 : (Tail1.card : ℝ) ≤ (x : ℝ) / L :=
      le_trans (tail_smooth_bound x R₀ (by omega) hR₀_lo hR₀_ge hR₀_hi) htail_err
    have hur : (Tail.card : ℝ) ≤ 2 * (Tail1.card : ℝ) := by exact_mod_cast hu
    calc (Tail.card : ℝ) ≤ 2 * (Tail1.card : ℝ) := hur
      _ ≤ 2 * ((x : ℝ) / L) := by linarith
      _ = 2 * (x : ℝ) / L := by ring
  -- Main bound on Good
  let D : ℕ := ⌊(x : ℝ) ^ (1 / 4 : ℝ)⌋₊
  have hD_ge1 : 1 ≤ D := Nat.le_floor (by simpa using Real.one_le_rpow hx_gt1.le (by norm_num : (0 : ℝ) ≤ 1 / 4))
  have hD_le_x4 : (D : ℝ) ≤ (x : ℝ) ^ (1 / 4 : ℝ) := Nat.floor_le (by positivity)
  have hD_log : Real.log (D : ℝ) ≤ Real.log (x : ℝ) :=
    Real.log_le_log (by positivity) (le_trans hD_le_x4 (by
      conv_rhs => rw [← Real.rpow_one (x : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le hx_gt1.le (by norm_num)))
  let M8 : ℕ := ⌊(x : ℝ) ^ (1 / 8 : ℝ)⌋₊
  have hM8_le : (M8 : ℝ) ≤ (x : ℝ) ^ (1 / 8 : ℝ) := Nat.floor_le (by positivity)
  let δ_fn : ℕ → ℝ := fun r => if 16 ≤ r then (r : ℝ) / (4 * Real.log (x : ℝ)) else 0
  let z_fn : ℕ → ℕ := fun r => ⌊(x : ℝ) ^ (1 / (r : ℝ))⌋₊
  let validD : ℕ → Finset ℕ := fun r => (Icc 1 M8).filter (fun d =>
    if 16 ≤ r then (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo (z_fn r) else True)
  let piece : ℕ → ℕ → ℕ → ℕ → ℕ → ℕ → Finset ℕ := fun r s a b d e =>
    let mr := max r s + 1
    let z := z_fn mr
    let P := (primesUpTo z).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h)
    (Ioc x (2 * x)).filter (fun m => d ∣ m ∧ e ∣ m + h ∧
      (∀ p ∈ P, ¬ p ∣ m * (m + h)) ∧
      d.primeFactors.card + a = k ∧ e.primeFactors.card + b = l)
  have hGood_sub : Good ⊆ (Icc 1 R₀).biUnion fun r => (Icc 1 R₀).biUnion fun s =>
      (Icc 0 (r + 2)).biUnion fun a => (Icc 0 (s + 2)).biUnion fun b =>
      (validD r).biUnion fun d => (validD s).biUnion fun e =>
        if Nat.gcd d e ∣ h then piece r s a b d e else ∅ := by
    intro m hm
    obtain ⟨hm_cell, hnb, hnt⟩ := mem_filter.mp hm
    obtain ⟨hm_ioc, hmk, hml⟩ := mem_filter.mp hm_cell
    have ⟨hm1, hm2⟩ := mem_Ioc.mp hm_ioc
    have hnb1 : ¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ (x : ℝ) ^ (1 / 16 : ℝ) < (p : ℝ) ^ e ∧ p ^ e ∣ m :=
      fun ⟨p, e, h1, h2, h3, h4⟩ => hnb (mem_filter.mpr ⟨hm_ioc, p, e, h1, h2, h3, Or.inl h4⟩)
    have hnb2 : ¬ ∃ p e : ℕ, p.Prime ∧ 2 ≤ e ∧ (x : ℝ) ^ (1 / 16 : ℝ) < (p : ℝ) ^ e ∧ p ^ e ∣ m + h :=
      fun ⟨p, e, h1, h2, h3, h4⟩ => hnb (mem_filter.mpr ⟨hm_ioc, p, e, h1, h2, h3, Or.inr h4⟩)
    have hnt1 : ¬ ∃ d : ℕ, d ∣ m ∧ (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo z₀ :=
      fun hex => hnt (mem_filter.mpr ⟨hm_ioc, Or.inl (mem_filter.mpr ⟨mem_Ioc.mpr ⟨hm1, by omega⟩, hex⟩)⟩)
    have hnt2 : ¬ ∃ d : ℕ, d ∣ m + h ∧ (x : ℝ) ^ (1 / 16 : ℝ) < (d : ℝ) ∧ d.primeFactors ⊆ primesUpTo z₀ :=
      fun hex => hnt (mem_filter.mpr ⟨hm_ioc, Or.inr (mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega, by omega⟩, hex⟩)⟩)
    obtain ⟨r, d, hr1, hrR, hd1, hdx8, hdm, hcop_d, hd_p, hmd_gt, hmd_c⟩ :=
      decompose_one x R₀ m (by omega) hR₀_lo h3_R₀ (mem_Ioc.mpr ⟨hm1, by omega⟩) hnb1 hnt1
    obtain ⟨s, e, hs1, hsR, he1, hex8, hem, hcop_e, he_p, hne_gt, hne_c⟩ :=
      decompose_one x R₀ (m + h) (by omega) hR₀_lo h3_R₀ (mem_Ioc.mpr ⟨by omega, by omega⟩) hnb2 hnt2
    let a := (m / d).primeFactors.card
    let b := ((m + h) / e).primeFactors.card
    have hg_dvd : Nat.gcd d e ∣ h := by
      have h1 : Nat.gcd d e ∣ m := dvd_trans (Nat.gcd_dvd_left d e) hdm
      have h2 : Nat.gcd d e ∣ m + h := dvd_trans (Nat.gcd_dvd_right d e) hem
      exact (Nat.dvd_add_right h1).mp h2
    have hcard_d : d.primeFactors.card + a = k := by
      have hmul : d * (m / d) = m := Nat.mul_div_cancel' hdm
      have hmd0 : m / d ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega))
      have hdisj : Disjoint d.primeFactors (m / d).primeFactors := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have hpr := Nat.prime_of_mem_primeFactors hp1
        exact hpr.not_dvd_one (hcop_d.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2))
      rw [← hmk, ← hmul, Nat.primeFactors_mul (by omega) hmd0, Finset.card_union_of_disjoint hdisj]
    have hcard_e : e.primeFactors.card + b = l := by
      have hmul : e * ((m + h) / e) = m + h := Nat.mul_div_cancel' hem
      have hne0 : (m + h) / e ≠ 0 := Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hem) (by omega))
      have hdisj : Disjoint e.primeFactors ((m + h) / e).primeFactors := by
        rw [Finset.disjoint_left]; intro p hp1 hp2
        have hpr := Nat.prime_of_mem_primeFactors hp1
        exact hpr.not_dvd_one (hcop_e.gcd_eq_one ▸ Nat.dvd_gcd (Nat.dvd_of_mem_primeFactors hp1) (Nat.dvd_of_mem_primeFactors hp2))
      rw [← hml, ← hmul, Nat.primeFactors_mul (by omega) hne0, Finset.card_union_of_disjoint hdisj]
    have hd_mem : d ∈ validD r := mem_filter.mpr ⟨mem_Icc.mpr ⟨hd1, Nat.le_floor hdx8⟩, by
      split_ifs with hr16; exact hd_p hr16⟩
    have he_mem : e ∈ validD s := mem_filter.mpr ⟨mem_Icc.mpr ⟨he1, Nat.le_floor hex8⟩, by
      split_ifs with hs16; exact he_p hs16⟩
    have hsieve_nd : ∀ p ∈ (primesUpTo (z_fn (max r s + 1))).filter (fun p => 3 ≤ p ∧ ¬ p ∣ d * e * h),
        ¬ p ∣ m * (m + h) := by
      intro p hp hdvd
      have hpr := (mem_filter.mp (mem_filter.mp hp).1).2
      have hp_le := (mem_Icc.mp (mem_filter.mp (mem_filter.mp hp).1).1).2
      have hp_nd := (mem_filter.mp hp).2.2
      have hp_nd_d : ¬ p ∣ d := fun h' => hp_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_left h' _) _)
      have hp_nd_e : ¬ p ∣ e := fun h' => hp_nd (dvd_mul_of_dvd_left (dvd_mul_of_dvd_right h' _) _)
      have hp_le_xr : (p : ℝ) ≤ (x : ℝ) ^ (1 / ((max r s + 1 : ℕ) : ℝ)) :=
        le_trans (by exact_mod_cast hp_le) (Nat.floor_le (by positivity))
      rcases hpr.dvd_mul.mp hdvd with h1 | h2
      · rw [← Nat.mul_div_cancel' hdm] at h1
        have hp_md : p ∣ m / d := (hpr.dvd_mul.mp h1).resolve_left hp_nd_d
        have hgt_p := hmd_gt p (hpr.mem_primeFactors hp_md
          (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hdm) (by omega))))
        have hle_p : (x : ℝ) ^ (1 / ((max r s + 1 : ℕ) : ℝ)) ≤ (x : ℝ) ^ (1 / ((r : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show r + 1 ≤ max r s + 1 by omega)))
        exact not_le_of_gt hgt_p (le_trans hp_le_xr hle_p)
      · rw [← Nat.mul_div_cancel' hem] at h2
        have hp_ne : p ∣ (m + h) / e := (hpr.dvd_mul.mp h2).resolve_left hp_nd_e
        have hgt_p := hne_gt p (hpr.mem_primeFactors hp_ne
          (Nat.ne_of_gt (Nat.div_pos (Nat.le_of_dvd (by omega) hem) (by omega))))
        have hle_p : (x : ℝ) ^ (1 / ((max r s + 1 : ℕ) : ℝ)) ≤ (x : ℝ) ^ (1 / ((s : ℝ) + 1)) :=
          Real.rpow_le_rpow_of_exponent_le hx_gt1.le
            (one_div_le_one_div_of_le (by positivity) (by exact_mod_cast (show s + 1 ≤ max r s + 1 by omega)))
        exact not_le_of_gt hgt_p (le_trans hp_le_xr hle_p)
    refine mem_biUnion.mpr ⟨r, mem_Icc.mpr ⟨hr1, hrR⟩,
      mem_biUnion.mpr ⟨s, mem_Icc.mpr ⟨hs1, hsR⟩,
      mem_biUnion.mpr ⟨a, mem_Icc.mpr ⟨Nat.zero_le _, hmd_c⟩,
      mem_biUnion.mpr ⟨b, mem_Icc.mpr ⟨Nat.zero_le _, hne_c⟩,
      mem_biUnion.mpr ⟨d, hd_mem,
      mem_biUnion.mpr ⟨e, he_mem, ?_⟩⟩⟩⟩⟩⟩
    have hm_piece : m ∈ piece r s a b d e :=
      mem_filter.mpr ⟨hm_ioc, hdm, hem, hsieve_nd, hcard_d, hcard_e⟩
    have hif_eq : (if Nat.gcd d e ∣ h then piece r s a b d e else ∅) = piece r s a b d e :=
      if_pos hg_dvd
    exact hif_eq.symm ▸ hm_piece
  -- Bound each (r, s, a, b) slice using Selberg sieve + Rankin + Multinomial + Poisson
  have hGood_le : (Good.card : ℝ) ≤ (C_core / 2) * (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
    let errPer := ((D : ℝ) * (Real.log (D : ℝ) + 1)) ^ 2
    have hslice := h2_slice_bound x h k l R₀ (by omega) hx_pos hx_gt1 hlogx_pos hL_pos hL16 hlog_min hR₀_ge hR₀_lt hR₀_lo hR₀_hi h3_R₀ hh_pos hh_even
    have hcard_good : (Good.card : ℝ) ≤
        ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ a ∈ Icc 0 (r + 2), ∑ b ∈ Icc 0 (s + 2),
          ∑ d ∈ validD r, ∑ e ∈ validD s,
            ((if Nat.gcd d e ∣ h then piece r s a b d e else ∅).card : ℝ) := by
      have h1 := card_le_card hGood_sub
      have h2 : Good.card ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ a ∈ Icc 0 (r + 2), ∑ b ∈ Icc 0 (s + 2),
          ∑ d ∈ validD r, ∑ e ∈ validD s,
            (if Nat.gcd d e ∣ h then piece r s a b d e else ∅).card := by
        refine le_trans h1 ?_
        refine le_trans Finset.card_biUnion_le (sum_le_sum fun r _ => ?_)
        refine le_trans Finset.card_biUnion_le (sum_le_sum fun s _ => ?_)
        refine le_trans Finset.card_biUnion_le (sum_le_sum fun a _ => ?_)
        refine le_trans Finset.card_biUnion_le (sum_le_sum fun b _ => ?_)
        refine le_trans Finset.card_biUnion_le (sum_le_sum fun d _ => Finset.card_biUnion_le)
      exact_mod_cast h2
    have hsum_all := le_trans hcard_good (sum_le_sum fun r hr => sum_le_sum fun s hs =>
      sum_le_sum fun a ha => sum_le_sum fun b hb => hslice r hr s hs a ha b hb)
    simp_rw [Finset.sum_add_distrib] at hsum_all
    have herr_tot : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ _a ∈ Icc 0 (r + 2), ∑ _b ∈ Icc 0 (s + 2),
          ((M8 : ℝ) ^ 2 * errPer) ≤ (x : ℝ) / L := by
      have hcard_ab : ∀ r ∈ Icc 1 R₀, ((Icc 0 (r + 2)).card : ℝ) ≤ 200 * L + 5 := fun r hr => by
        have := (mem_Icc.mp hr).2
        have h1 : ((Icc 0 (r + 2)).card : ℝ) = (r : ℝ) + 3 := by rw [Nat.card_Icc]; push_cast; ring
        have h2 : (r : ℝ) ≤ (R₀ : ℝ) := by exact_mod_cast this
        linarith
      have hcard_R : ((Icc 1 R₀).card : ℝ) ≤ 200 * L + 5 := by
        have h1 : ((Icc 1 R₀).card : ℝ) = (R₀ : ℝ) := by rw [Nat.card_Icc]; exact_mod_cast (by omega : R₀ + 1 - 1 = R₀)
        linarith
      have he_nn : 0 ≤ (M8 : ℝ) ^ 2 * errPer := by positivity
      have hcnt : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ _a ∈ Icc 0 (r + 2), ∑ _b ∈ Icc 0 (s + 2),
            ((M8 : ℝ) ^ 2 * errPer) ≤ (200 * L + 5) ^ 4 * ((M8 : ℝ) ^ 2 * errPer) := by
        have h1 : ∀ r ∈ Icc 1 R₀, ∀ s ∈ Icc 1 R₀,
            ∑ _a ∈ Icc 0 (r + 2), ∑ _b ∈ Icc 0 (s + 2), ((M8 : ℝ) ^ 2 * errPer) ≤
              (200 * L + 5) ^ 2 * ((M8 : ℝ) ^ 2 * errPer) := by
          intro r hr s hs
          simp only [Finset.sum_const, nsmul_eq_mul]
          have ha := hcard_ab r hr; have hb := hcard_ab s hs
          calc ((Icc 0 (r + 2)).card : ℝ) * (((Icc 0 (s + 2)).card : ℝ) * ((M8 : ℝ) ^ 2 * errPer))
              = ((Icc 0 (r + 2)).card : ℝ) * ((Icc 0 (s + 2)).card : ℝ) * ((M8 : ℝ) ^ 2 * errPer) := by ring
            _ ≤ (200 * L + 5) * (200 * L + 5) * ((M8 : ℝ) ^ 2 * errPer) := mul_le_mul_of_nonneg_right (mul_le_mul ha hb (Nat.cast_nonneg _) (by linarith)) he_nn
            _ = (200 * L + 5) ^ 2 * ((M8 : ℝ) ^ 2 * errPer) := by ring
        calc _ ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, (200 * L + 5) ^ 2 * ((M8 : ℝ) ^ 2 * errPer) :=
              sum_le_sum fun r hr => sum_le_sum fun s hs => h1 r hr s hs
          _ = ((Icc 1 R₀).card : ℝ) ^ 2 * ((200 * L + 5) ^ 2 * ((M8 : ℝ) ^ 2 * errPer)) := by
              simp only [Finset.sum_const, nsmul_eq_mul]; ring
          _ ≤ (200 * L + 5) ^ 4 * ((M8 : ℝ) ^ 2 * errPer) := by
              have hsq := pow_le_pow_left₀ (Nat.cast_nonneg _) hcard_R 2
              calc ((Icc 1 R₀).card : ℝ) ^ 2 * ((200 * L + 5) ^ 2 * ((M8 : ℝ) ^ 2 * errPer))
                  ≤ (200 * L + 5) ^ 2 * ((200 * L + 5) ^ 2 * ((M8 : ℝ) ^ 2 * errPer)) := mul_le_mul_of_nonneg_right hsq (mul_nonneg (sq_nonneg _) he_nn)
                _ = (200 * L + 5) ^ 4 * ((M8 : ℝ) ^ 2 * errPer) := by ring
      have hM8D : (M8 : ℝ) ^ 2 * errPer ≤ (x : ℝ) ^ (3 / 4 : ℝ) * (Real.log (x : ℝ) + 1) ^ 2 := by
        have hM8sq : (M8 : ℝ) ^ 2 ≤ (x : ℝ) ^ (1 / 4 : ℝ) := by
          calc (M8 : ℝ) ^ 2 ≤ ((x : ℝ) ^ (1 / 8 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hM8_le 2
            _ = (x : ℝ) ^ (1 / 4 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
        have hDsq : errPer ≤ (x : ℝ) ^ (1 / 2 : ℝ) * (Real.log (x : ℝ) + 1) ^ 2 := by
          dsimp only [errPer]
          rw [mul_pow]
          have h1 : (D : ℝ) ^ 2 ≤ (x : ℝ) ^ (1 / 2 : ℝ) := by
            calc (D : ℝ) ^ 2 ≤ ((x : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hD_le_x4 2
              _ = (x : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_natCast, ← Real.rpow_mul hx_pos.le]; congr 1; norm_num
          have h2 : (Real.log (D : ℝ) + 1) ^ 2 ≤ (Real.log (x : ℝ) + 1) ^ 2 :=
            pow_le_pow_left₀ (by linarith [Real.log_nonneg (show (1 : ℝ) ≤ (D : ℝ) by exact_mod_cast hD_ge1)])
              (by linarith) 2
          exact mul_le_mul h1 h2 (by positivity) (by positivity)
        have hm := mul_le_mul hM8sq hDsq (by positivity) (by positivity)
        rw [← mul_assoc, ← Real.rpow_add hx_pos] at hm
        norm_num at hm; exact hm
      exact le_trans hcnt (le_trans (mul_le_mul_of_nonneg_left hM8D (by positivity))
        (by rw [← mul_assoc]; exact hsieve_err))
    have hmain_tot : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ _a ∈ Icc 0 (r + 2), ∑ _b ∈ Icc 0 (s + 2),
          (6400 * 36 * Real.exp 60 * 100 * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
            Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) *
            ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K ≤
        (C_core / 2 - 1) * ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
      have hconst_sum : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
            ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
            Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) ≤ 32 * (10 : ℝ) ^ 18 := by
        have hpt : ∀ r s : ℕ,
            ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) ≤
            (((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64)) * (((s : ℝ) + 3) ^ 3 * Real.exp (-(s : ℝ) / 64)) +
            (((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64)) * (((s : ℝ) + 3) ^ 3 * Real.exp (-(s : ℝ) / 64)) := by
          intro r s
          have hmax : (((max r s + 1 : ℕ) : ℝ) ^ 2) ≤ ((r : ℝ) + 3) ^ 2 + ((s : ℝ) + 3) ^ 2 := by
            by_cases hrs : r ≤ s
            · rw [max_eq_right hrs]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
            · rw [max_eq_left (by omega : s ≤ r)]; push_cast; nlinarith [Nat.cast_nonneg (α := ℝ) r, Nat.cast_nonneg (α := ℝ) s]
          have hs1 : (s : ℝ) + 3 ≤ ((s : ℝ) + 3) ^ 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) s]
          have hr1 : (r : ℝ) + 3 ≤ ((r : ℝ) + 3) ^ 3 := by nlinarith [Nat.cast_nonneg (α := ℝ) r]
          have hexp : Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64) = Real.exp (-(r : ℝ) / 64) * Real.exp (-(s : ℝ) / 64) := by
            rw [show -(r : ℝ) / 64 - (s : ℝ) / 64 = -(r : ℝ) / 64 + -(s : ℝ) / 64 by ring, Real.exp_add]
          rw [hexp]
          have hmul1 : ((r : ℝ) + 3) * ((s : ℝ) + 3) * ((r : ℝ) + 3) ^ 2 ≤ ((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) ^ 3 := by
            calc ((r : ℝ) + 3) * ((s : ℝ) + 3) * ((r : ℝ) + 3) ^ 2 = ((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) := by ring
              _ ≤ ((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) ^ 3 := mul_le_mul_of_nonneg_left hs1 (by positivity)
          have hmul2 : ((r : ℝ) + 3) * ((s : ℝ) + 3) * ((s : ℝ) + 3) ^ 2 ≤ ((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) ^ 3 := by
            calc ((r : ℝ) + 3) * ((s : ℝ) + 3) * ((s : ℝ) + 3) ^ 2 = ((r : ℝ) + 3) * ((s : ℝ) + 3) ^ 3 := by ring
              _ ≤ ((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) ^ 3 := mul_le_mul_of_nonneg_right hr1 (by positivity)
          have hcoef : ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2) ≤ 2 * (((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) ^ 3) := by
            calc ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2)
                ≤ ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((r : ℝ) + 3) ^ 2 + ((s : ℝ) + 3) ^ 2) := mul_le_mul_of_nonneg_left hmax (by positivity)
              _ = ((r : ℝ) + 3) * ((s : ℝ) + 3) * ((r : ℝ) + 3) ^ 2 + ((r : ℝ) + 3) * ((s : ℝ) + 3) * ((s : ℝ) + 3) ^ 2 := by ring
              _ ≤ 2 * (((r : ℝ) + 3) ^ 3 * ((s : ℝ) + 3) ^ 3) := by linarith
          have he_nn : 0 ≤ Real.exp (-(r : ℝ) / 64) * Real.exp (-(s : ℝ) / 64) := by positivity
          have hfin := mul_le_mul_of_nonneg_right hcoef he_nn
          linarith
        calc _ ≤ ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
              (2 * (((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64)) * (((s : ℝ) + 3) ^ 3 * Real.exp (-(s : ℝ) / 64))) :=
              sum_le_sum fun r _ => sum_le_sum fun s _ => by linarith [hpt r s]
          _ = 2 * (∑ r ∈ Icc 1 R₀, ((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64)) ^ 2 := by
              rw [sq, Finset.sum_mul_sum, Finset.mul_sum]
              refine sum_congr rfl fun r _ => by rw [Finset.mul_sum]; refine sum_congr rfl fun s _ => by ring
          _ ≤ 2 * (4000000000 : ℝ) ^ 2 := by
              have hS := sum_r_cube_exp_le R₀
              have hS_nn : 0 ≤ ∑ r ∈ Icc 1 R₀, ((r : ℝ) + 3) ^ 3 * Real.exp (-(r : ℝ) / 64) :=
                sum_nonneg fun _ _ => by positivity
              nlinarith [pow_le_pow_left₀ hS_nn hS 2]
          _ = 32 * (10 : ℝ) ^ 18 := by norm_num
      have hexp60_le : Real.exp 60 ≤ (2 : ℝ) ^ 90 := by
        have h1 : Real.exp 2 ≤ 8 := by
          have : Real.exp 1 < 2.72 := by linarith [Real.exp_one_lt_d9]
          have hsq : Real.exp 2 = (Real.exp 1) ^ 2 := by rw [sq, ← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1]
        have hpow : Real.exp 60 = (Real.exp 2) ^ 30 := by rw [← Real.exp_nat_mul]; norm_num
        rw [hpow]
        calc (Real.exp 2) ^ 30 ≤ (8 : ℝ) ^ 30 := pow_le_pow_left₀ (Real.exp_pos 2).le h1 30
          _ = (2 : ℝ) ^ 90 := by norm_num
      have hfactor : ∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀, ∑ _a ∈ Icc 0 (r + 2), ∑ _b ∈ Icc 0 (s + 2),
            (6400 * 36 * Real.exp 60 * 100 * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) *
              ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K =
          (6400 * 36 * 100 * Real.exp 60 *
            (∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
              ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64))) *
            ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
        simp only [Finset.sum_const, nsmul_eq_mul, Nat.card_Icc]
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine sum_congr rfl fun r _ => ?_
        rw [Finset.mul_sum, Finset.sum_mul, Finset.sum_mul]
        refine sum_congr rfl fun s _ => by push_cast; ring
      rw [hfactor]
      have hcoeff : 6400 * 36 * 100 * Real.exp 60 *
            (∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
              ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) ≤ C_core / 2 - 1 := by
        have h1 : 6400 * 36 * 100 * Real.exp 60 *
            (∑ r ∈ Icc 1 R₀, ∑ s ∈ Icc 1 R₀,
              ((r : ℝ) + 3) * ((s : ℝ) + 3) * (((max r s + 1 : ℕ) : ℝ) ^ 2) *
              Real.exp (-(r : ℝ) / 64 - (s : ℝ) / 64)) ≤
            6400 * 36 * 100 * ((2 : ℝ) ^ 90) * (32 * (10 : ℝ) ^ 18) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hexp60_le (by norm_num)) hconst_sum
            (sum_nonneg fun _ _ => sum_nonneg fun _ _ => by positivity) (by positivity)
        have h2 : 6400 * 36 * 100 * ((2 : ℝ) ^ 90) * (32 * (10 : ℝ) ^ 18) ≤ C_core / 2 - 1 := by
          dsimp only [C_core]; norm_num
        exact le_trans h1 h2
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hcoeff (by positivity)) (by positivity)
    have h1w : (1 : ℝ) ≤ ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
      have hphi_le : (Nat.totient h : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
      have hphi_pos : (0 : ℝ) < (Nat.totient h : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh_pos)
      exact one_le_pow₀ ((one_le_div hphi_pos).mpr hphi_le)
    have h1xL : (x : ℝ) / L ≤ (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K :=
      le_mul_of_one_le_right (by positivity) h1w
    calc (Good.card : ℝ)
        ≤ (x : ℝ) / L + (C_core / 2 - 1) * ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
          have := le_trans hsum_all (add_le_add herr_tot hmain_tot)
          linarith
      _ ≤ (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K + (C_core / 2 - 1) * ((x : ℝ) / L) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by linarith
      _ = C_core / 2 * (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by ring
  -- Combine cell ≤ Good + Bad + Tail and multiply by (2 * rad + 1)^2
  have hweight_ge1 : (1 : ℝ) ≤ (⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℝ) := by
    have hphi_le : (Nat.totient h : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
    have hphi_pos : (0 : ℝ) < (Nat.totient h : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh_pos)
    have h1 : (1 : ℝ) ≤ ((h : ℝ) / (Nat.totient h : ℝ)) ^ K :=
      one_le_pow₀ ((one_le_div hphi_pos).mpr hphi_le)
    exact le_trans h1 (Nat.le_ceil _)
  have hcell_le : (cell.card : ℝ) ≤ C_core * (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
    have h1 : (1 : ℝ) ≤ ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
      have hphi_le : (Nat.totient h : ℝ) ≤ (h : ℝ) := by exact_mod_cast Nat.totient_le h
      have hphi_pos : (0 : ℝ) < (Nat.totient h : ℝ) := Nat.cast_pos.mpr (Nat.totient_pos.mpr hh_pos)
      exact one_le_pow₀ ((one_le_div hphi_pos).mpr hphi_le)
    have hCge : (C_core / 2 + 3 : ℝ) ≤ C_core := by dsimp only [C_core]; norm_num
    have h1xL : (x : ℝ) / L ≤ (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K :=
      le_mul_of_one_le_right (by positivity) h1
    have hbt : (Bad.card : ℝ) + (Tail.card : ℝ) ≤ 3 * ((x : ℝ) / L) := by
      have hT2 : (Tail.card : ℝ) ≤ 2 * ((x : ℝ) / L) := by linarith [show 2 * (x : ℝ) / L = 2 * ((x : ℝ) / L) by ring]
      linarith
    have hbt2 : 3 * ((x : ℝ) / L) ≤ 3 * ((x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K) := by linarith
    calc (cell.card : ℝ)
        ≤ (Good.card : ℝ) + ((Bad.card : ℝ) + (Tail.card : ℝ)) := by linarith
      _ ≤ C_core / 2 * (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K + 3 * ((x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K) := by linarith
      _ = (C_core / 2 + 3) * ((x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K) := by ring
      _ ≤ C_core * ((x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K) := mul_le_mul_of_nonneg_right hCge (by positivity)
      _ = C_core * (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by ring
  have hfinal_r : ((cell.card * (2 * (A * ((⌊L⌋₊).sqrt + 1)) + 1) ^ 2 : ℕ) : ℝ) ≤
      ((C * x * ⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℕ) : ℝ) := by
    have hrad_r : ((2 * (A * ((⌊L⌋₊).sqrt + 1)) + 1 : ℕ) : ℝ) ^ 2 ≤
        10 * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * L := by
      have hL_eq : L = Real.log (Real.log (x : ℝ)) := rfl
      rw [hL_eq]
      convert hrad_sq using 2
      push_cast; ring
    have hw_le : ((h : ℝ) / (Nat.totient h : ℝ)) ^ K ≤ (⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℝ) :=
      Nat.le_ceil _
    have hC_eq : 10 * C_core * ((2 * A + 1 : ℕ) : ℝ) ^ 2 ≤ (C : ℝ) := by
      dsimp only [C, C_core]; push_cast
      calc 10 * (10 : ℝ) ^ 56 * (2 * (A : ℝ) + 1) ^ 2
          = (10 : ℝ) ^ 57 * (2 * (A : ℝ) + 1) ^ 2 := by ring
        _ ≤ (10 : ℝ) ^ 60 * (2 * (A : ℝ) + 1) ^ 2 := mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg _)
        _ = _ := by norm_num
    have hmain_r : (cell.card : ℝ) * ((2 * (A * ((⌊L⌋₊).sqrt + 1)) + 1 : ℕ) : ℝ) ^ 2 ≤
        (C : ℝ) * (x : ℝ) * (⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℝ) := by
      calc (cell.card : ℝ) * ((2 * (A * ((⌊L⌋₊).sqrt + 1)) + 1 : ℕ) : ℝ) ^ 2
          ≤ (C_core * (x : ℝ) / L * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K) *
              (10 * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * L) :=
            mul_le_mul hcell_le hrad_r (by positivity) (by positivity)
        _ = (10 * C_core) * ((2 * A + 1 : ℕ) : ℝ) ^ 2 * (x : ℝ) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
            field_simp [hL_pos.ne']; exact mul_div_cancel_right₀ C_core hL_pos.ne'
        _ ≤ (C : ℝ) * (x : ℝ) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K := by
            have := mul_le_mul_of_nonneg_right hC_eq (by positivity : 0 ≤ (x : ℝ) * ((h : ℝ) / (Nat.totient h : ℝ)) ^ K)
            linarith
        _ ≤ (C : ℝ) * (x : ℝ) * (⌈((h : ℝ) / (Nat.totient h : ℝ)) ^ K⌉₊ : ℝ) :=
            mul_le_mul_of_nonneg_left hw_le (by positivity)
    simpa only [Nat.cast_mul, Nat.cast_pow] using hmain_r
  exact_mod_cast hfinal_r
