import OMAReductions.R_Erdos951_erdos_951_variants_beurling_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos951_erdos_951_variants_beurling_R1_H2_R1.H1 := by
  classical
  intro a ha hm hu hn
  have ha' (i : ℕ) : 1 < a i := ha.trans_le (hm.monotone (Nat.zero_le i))
  have factor (l : ℕ →₀ ℕ) (i : ℕ) (hi : l i ≠ 0) :
      a i ^ l i ≤ beurlingInteger a l := by
    have h : ({i} : Finset ℕ) ⊆ l.support :=
      Finset.singleton_subset_iff.mpr (Finsupp.mem_support_iff.mpr hi)
    simpa only [Finset.prod_singleton, beurlingInteger, Finsupp.prod] using
      Finset.prod_le_prod_of_subset_of_one_le (f := fun j => a j ^ l j) h
        (fun j _ => pow_nonneg (by linarith [ha' j]) _)
        (fun j _ _ => one_le_pow₀ (ha' j).le)
  have finiteBound (M : ℕ) : {l : ℕ →₀ ℕ | beurlingInteger a l ≤ (M : ℝ)}.Finite := by
    obtain ⟨r, hr⟩ := hu M
    obtain ⟨s, hs⟩ := pow_unbounded_of_one_lt (M : ℝ) ha
    let B : ℕ →₀ ℕ := Finsupp.onFinset (Finset.range r) (fun i => if i < r then s else 0)
      (by intro i hi; simp only [Finset.mem_range]; by_contra h; simp [h] at hi)
    apply (Set.finite_Icc (0 : ℕ →₀ ℕ) B).subset
    intro l hl
    refine ⟨fun i => Nat.zero_le _, ?_⟩
    intro i
    by_cases hi : l i = 0
    · rw [hi]; exact Nat.zero_le _
    have h := (factor l i hi).trans (show beurlingInteger a l ≤ (M : ℝ) from hl)
    have hir : i < r := by
      apply hm.lt_iff_lt.mp
      exact lt_of_le_of_lt ((le_self_pow₀ (ha' i).le hi).trans h) hr
    change l i ≤ if i < r then s else 0
    rw [if_pos hir]
    exact (pow_le_pow_iff_right₀ ha).mp
      ((pow_le_pow_left₀ (by linarith : 0 ≤ a 0) (hm.monotone (Nat.zero_le i)) _).trans
        (h.trans hs.le))
  unfold Function.Injective at hn
  push Not at hn
  obtain ⟨p, q, he, hne⟩ := hn
  obtain ⟨d, hd⟩ : ∃ d, p d ≠ q d := by
    by_contra! h
    exact hne (Finsupp.ext h)
  let x := beurlingInteger a p
  have hx : 1 < x := by
    by_cases hp : p d = 0
    · unfold x
      rw [he]
      exact (one_lt_pow₀ (ha' d) (show q d ≠ 0 by omega)).trans_le (factor q d (by omega))
    exact (one_lt_pow₀ (ha' d) hp).trans_le (factor p d hp)
  have mul (l m : ℕ →₀ ℕ) :
      beurlingInteger a (l + m) = beurlingInteger a l * beurlingInteger a m := by
    simp [Finsupp.prod_add_index', pow_add]
  have power (l : ℕ →₀ ℕ) (n : ℕ) :
      beurlingInteger a (n • l) = beurlingInteger a l ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [succ_nsmul, mul, ih, pow_succ]
  obtain ⟨b, hb⟩ := pow_unbounded_of_one_lt x (by norm_num : (1 : ℝ) < 2)
  refine ⟨b, Nat.pos_of_ne_zero (by intro h; rw [h, pow_zero] at hb; linarith), fun N => ?_⟩
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((N : ℝ) + 1) hx
  let u := ⌈x ^ k⌉₊ - 1
  have hn' : N < ⌈x ^ k⌉₊ := Nat.lt_ceil.mpr (by linarith)
  have hu' : u + 1 = ⌈x ^ k⌉₊ := by unfold u; omega
  refine ⟨k, u, Nat.pos_of_ne_zero (by intro h; rw [h, pow_zero] at hk; linarith),
    by omega, ?_, ?_⟩
  · rw [hu', Nat.ceil_le, pow_mul]
    push_cast
    exact pow_le_pow_left₀ (by linarith) hb.le _
  let f := fun j : ℕ => j • p + (k - j) • q
  have hc : (Finset.range (k+1) : Set ℕ).ncard = k+1 := by simp
  rw [← hc] -- replace the count
  refine Set.ncard_le_ncard_of_injOn f ?_ ?_ ?_
  · intro j hj
    simp only [Finset.mem_coe, Finset.mem_range] at hj
    have hf : beurlingInteger a (f j) = x ^ k := by
      unfold f x
      rw [mul, power, power, ← he, ← pow_add, Nat.add_sub_of_le (by omega : j ≤ k)]
    simp only [Set.mem_setOf_eq, hf, hu']
    exact ⟨Nat.lt_ceil.mp (by omega), Nat.le_ceil _⟩
  · intro i hi j hj hij
    simp only [Finset.mem_coe, Finset.mem_range] at hi hj
    have e := congrArg (fun l : ℕ →₀ ℕ => l d) hij
    simp only [f, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul] at e
    have e' : ((i : ℤ) - j) * ((p d : ℤ) - q d) = 0 := by
      have ez := congrArg (fun n : ℕ => (n : ℤ)) e
      push_cast [Nat.cast_sub (by omega : i ≤ k), Nat.cast_sub (by omega : j ≤ k)] at ez
      linarith
    rcases mul_eq_zero.mp e' with h | h <;> omega
  · exact (finiteBound (u+1)).subset fun _ h => h.2
