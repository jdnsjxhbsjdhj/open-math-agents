import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1_H1_R1

/-! A divisor estimate and uniqueness of a power difference with prescribed gap. -/

open Finset Filter

private theorem divisorBound (m : ℕ) (hm : m ≠ 0) :
    ∃ C : ℕ, ∀ n : ℕ, n.divisors.card ^ m ≤ C * n := by
  obtain ⟨N,hN⟩ := eventually_atTop.1
    ((tendsto_pow_const_div_const_pow_of_one_lt m (show (1 : ℝ) < 2 by norm_num)).eventually
      (gt_mem_nhds (show (0 : ℝ) < 1 / 2 by norm_num)))
  let A := (N + 1) ^ m
  have ha : 1 ≤ A := by unfold A; exact Nat.one_le_pow _ _ (by omega)
  refine ⟨A ^ (2 ^ m), fun n => ?_⟩
  by_cases hn : n = 0
  · subst n
    simp [hm]
  let f := fun p : ℕ => if p < 2 ^ m then A else 1
  have small : (∏ p ∈ n.primeFactors, f p) ≤ A ^ (2 ^ m) := by
    unfold f
    rw [← prod_filter, prod_const]
    apply Nat.pow_le_pow_right ha
    exact (card_le_card (show n.primeFactors.filter (· < 2 ^ m) ⊆ range (2 ^ m)
      from fun p hp => mem_range.mpr (mem_filter.mp hp).2)).trans (card_range _).le
  rw [Nat.card_divisors hn, ← prod_pow]
  refine le_trans ?_ (Nat.mul_le_mul_right n small)
  conv_rhs => rhs; rw [Nat.prod_primeFactors_pow_factorization hn]
  rw [← prod_mul_distrib]
  apply prod_le_prod (fun _ _ => Nat.zero_le _)
  intro p hp
  have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
  generalize n.factorization p = e
  unfold f
  split
  · by_cases he : e < N
    · exact (Nat.pow_le_pow_left (by omega : e + 1 ≤ N + 1) m).trans
        (Nat.le_mul_of_pos_right _ (by positivity))
    have h := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ (e+1))).mp (hN (e+1) (by omega))
    rw [pow_succ (2 : ℝ) e] at h
    have h' : ((e+1 : ℕ) : ℝ) ^ m < 2 ^ e := by linarith
    have h'' : (e+1)^m < 2 ^ e := by exact_mod_cast h'
    exact h''.le.trans ((Nat.pow_le_pow_left hp2 e).trans (Nat.le_mul_of_pos_left _ ha))
  · rename_i h
    rw [one_mul]
    calc
      _ ≤ (2 ^ e) ^ m := Nat.pow_le_pow_left Nat.lt_two_pow_self m
      _ = (2 ^ m) ^ e := by rw [← pow_mul, ← pow_mul, mul_comm]
      _ ≤ _ := Nat.pow_le_pow_left (by omega) _

private theorem gapGrowth {a b d k : ℕ} (h : a < b) (hd : 0 < d) (hk : 2 ≤ k) :
    (a+d)^k + b^k < (b+d)^k + a^k := by
  induction k, hk using Nat.le_induction with
  | base => nlinarith
  | succ k hk ih =>
    have h₁ := Nat.mul_lt_mul_of_pos_left ih (show 0 < a+d by omega)
    have h₂ := Nat.mul_lt_mul_of_pos_left (Nat.pow_lt_pow_left
      (show b < b+d by omega) (show k ≠ 0 by omega)) (show 0 < b-a by omega)
    have h₃ := Nat.mul_le_mul_left d (Nat.pow_le_pow_left h.le k)
    have h₄ := Nat.sub_add_cancel h.le
    simp only [pow_succ]
    nlinarith [congrArg (fun x => x * (b+d)^k) h₄, congrArg (fun x => x * b^k) h₄]

private theorem gapUnique {a b c d k : ℕ} (hk : 2 ≤ k) (ha : b < a) (hc : d < c)
    (hg : a + d = c + b) (he : a^k + d^k = c^k + b^k) : a = c ∧ b = d := by
  obtain ⟨t,ht⟩ := Nat.exists_eq_add_of_le ha.le
  have ht' : c = d+t := by omega
  rw [ht, ht'] at he
  rcases lt_trichotomy b d with h|h|h
  · have := gapGrowth h (show 0 < t by omega) hk
    omega
  · omega
  · have := gapGrowth h (show 0 < t by omega) hk
    omega

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R1_H1_R1_H1_R1.H1 := by
  intro ε hε k hk _
  obtain ⟨m,hm⟩ := exists_nat_gt ((k : ℝ) / ε)
  have hmk := (div_lt_iff₀ hε).mp hm
  have hm0 : 0 < m := by exact_mod_cast (lt_trans (by positivity : (0 : ℝ) < k / ε) hm)
  obtain ⟨C,hC⟩ := divisorBound m hm0.ne'
  refine ⟨(C : ℝ) + 1, by positivity, ?_⟩
  intro B hB pairs diff z
  let S := pairs.filter fun p => diff p = z
  change (S.card : ℝ) ≤ _
  have info {a b : ℕ} (h : (a,b) ∈ S) :
      a ≤ B ∧ b ≤ B ∧ a ≠ b ∧ (↑(a^k) : ℤ) - ↑(b^k) = z := by
    simp only [S, pairs, diff, mem_filter, mem_product, mem_Icc] at h
    exact ⟨h.1.1.1.2,h.1.1.2.2,h.1.2,h.2⟩
  have sign {a b : ℕ} (h : (a,b) ∈ S) :
      (a < b ∧ z < 0) ∨ (b < a ∧ 0 < z) := by
    obtain ⟨_,_,hne,he⟩ := info h
    rcases lt_or_gt_of_ne hne with h|h <;>
      have := Nat.pow_lt_pow_left h (show k ≠ 0 by omega) <;> omega
  by_cases hs : S.Nonempty
  swap
  · rw [not_nonempty_iff_eq_empty.mp hs, card_empty, Nat.cast_zero]
    positivity
  obtain ⟨⟨a,b⟩,hab⟩ := hs
  obtain ⟨ha,hb,_,he⟩ := info hab
  have hz : z.natAbs ≠ 0 := by have := sign hab; omega
  have hBz : z.natAbs ≤ B^k := by
    have := Nat.pow_le_pow_left ha k
    have := Nat.pow_le_pow_left hb k
    omega
  have bound : S.card ≤ z.natAbs.divisors.card := by
    apply card_le_card_of_injOn (fun p => ((p.1 : ℤ) - p.2).natAbs)
    · rintro ⟨x,y⟩ h
      apply Nat.mem_divisors.mpr
      refine ⟨Int.natAbs_dvd_natAbs.mpr ?_, hz⟩
      rw [← (info h).2.2.2, Nat.cast_pow, Nat.cast_pow]
      exact sub_dvd_pow_sub_pow _ _ _
    · rintro ⟨x,y⟩ h ⟨u,v⟩ g eq
      have hx := (info h).2.2.2
      have hu := (info g).2.2.2
      change ((x : ℤ) - y).natAbs = ((u : ℤ) - v).natAbs at eq
      simp only [Prod.mk.injEq]
      rcases sign h with ⟨hxy,hs⟩|⟨hxy,hs⟩ <;>
        rcases sign g with ⟨huv,ht⟩|⟨huv,ht⟩
      · exact (gapUnique (by omega : 2 ≤ k) hxy huv (by omega) (by omega)).symm
      · omega
      · omega
      · exact gapUnique (by omega : 2 ≤ k) hxy huv (by omega) (by omega)
  have hn := (Nat.pow_le_pow_left bound m).trans
    ((hC _).trans (Nat.mul_le_mul_left C hBz))
  apply le_of_pow_le_pow_left₀ hm0.ne' (by positivity)
  rw [mul_pow, ← Real.rpow_mul_natCast (by positivity)]
  refine le_trans (show (S.card : ℝ)^m ≤ (C : ℝ) * B^k by exact_mod_cast hn) ?_
  apply mul_le_mul _ _ (by positivity) (by positivity)
  · exact (show (C : ℝ) ≤ C + 1 by linarith).trans
      (le_self_pow₀ (by simp) hm0.ne')
  · rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hB) (by linarith)
