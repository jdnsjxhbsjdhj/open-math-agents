import OMAReductions.R_Erdos535_erdos_535_variants_first_open_case_R2_H2_R1

/-! A cover by small prime multiplicities and the remaining factor count. -/

open Filter ArithmeticFunction
open scoped Omega

private theorem listBound (s : List ℕ) (q : ℕ) (h : ∀ p ∈ s, q ≤ p) :
    q ^ s.length ≤ s.prod := by
  induction s with
  | nil => simp
  | cons a s ih =>
    rw [List.length_cons, pow_succ', List.prod_cons]
    exact Nat.mul_le_mul (h a (by simp)) (ih fun p hp => h p (by simp [hp]))

private theorem smallCount (N Q : ℕ) :
    (Nat.smoothNumbersUpTo N Q).card ≤ (Nat.log 2 N + 1) ^ Q := by
  let L := Nat.log 2 N
  let code := fun n : ℕ => fun i : Fin Q =>
    (⟨n.primeFactorsList.count i.val % (L+1), Nat.mod_lt _ (by omega)⟩ : Fin (L+1))
  have get (n : ℕ) (hn : n ∈ Nat.smoothNumbersUpTo N Q) (i : Fin Q) :
      (code n i).val = n.primeFactorsList.count i.val := by
    obtain ⟨hle, hne, _⟩ := Nat.mem_smoothNumbersUpTo.mp hn
    apply Nat.mod_eq_of_lt
    apply Nat.lt_succ_of_le
    refine List.count_le_length.trans (Nat.le_log_of_pow_le (by decide : 1 < 2) ?_)
    exact (listBound _ 2 fun _ hp => (Nat.prime_of_mem_primeFactorsList hp).two_le).trans
      ((Nat.prod_primeFactorsList hne).le.trans hle)
  suffices (Nat.smoothNumbersUpTo N Q).card ≤
      (Finset.univ : Finset (Fin Q → Fin (L+1))).card by simpa [L] using this
  apply Finset.card_le_card_of_injOn code (fun _ _ => Finset.mem_univ _)
  intro a ha b hb e
  obtain ⟨_, ha0, haQ⟩ := Nat.mem_smoothNumbersUpTo.mp ha
  obtain ⟨_, hb0, hbQ⟩ := Nat.mem_smoothNumbersUpTo.mp hb
  have perm : a.primeFactorsList.Perm b.primeFactorsList := by
    apply List.perm_iff_count.mpr
    intro p
    by_cases hp : p < Q
    · exact (get a ha ⟨p,hp⟩).symm.trans
        ((congrArg Fin.val (congrFun e ⟨p,hp⟩)).trans (get b hb ⟨p,hp⟩))
    · rw [List.count_eq_zero_of_not_mem (fun h => hp (haQ p h)),
          List.count_eq_zero_of_not_mem (fun h => hp (hbQ p h))]
  simpa [Nat.prod_primeFactorsList ha0, Nat.prod_primeFactorsList hb0] using perm.prod_eq

private theorem growth (t : ℕ) (ht : 8 ≤ t) : (2*t+2)^2 ≤ 2 * 2^t := by
  induction t, ht using Nat.le_induction with
  | base => decide
  | succ t ht ih =>
    rw [pow_succ 2 t]
    nlinarith

theorem OMA.solution : OMA.R_Erdos535_erdos_535_variants_first_open_case_R2_H2_R1.H1 := by
  filter_upwards [eventually_ge_atTop ((2 : ℕ) ^ (2 ^ 16))] with N hN
  let L := Nat.log 2 N
  let m := Nat.log 2 L
  let t := m / 2
  let Q := 2 ^ t
  have hl : 2 ^ 16 ≤ L := Nat.le_log_of_pow_le (by decide) hN
  have hm : 16 ≤ m := Nat.le_log_of_pow_le (by decide) hl
  have ht : 8 ≤ t := by omega
  have hq : Q * Q ≤ L := by
    unfold Q
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show t+t ≤ m by omega)).trans
      (Nat.pow_log_le_self 2 (by omega : L ≠ 0))
  have hbits : (m+1)*m ≤ 2*Q := by
    refine le_trans ?_ (growth t ht)
    rw [sq]
    exact Nat.mul_le_mul (by omega) (by omega)
  let k := (m+1)*(Q+1) + L/t
  have cost : k*m ≤ L*8 := by
    have h₁ := Nat.mul_le_mul hbits (show Q+1 ≤ 2*Q by
      have : 0 < Q := by unfold Q; positivity
      omega)
    have h₂ := Nat.mul_le_mul_left (L/t) (show m ≤ 3*t by omega)
    have h₃ := Nat.div_mul_le_self L t
    unfold k
    nlinarith
  refine ⟨k, Nat.smoothNumbersUpTo N Q ×ˢ Finset.range (L/t+1), ?_, ?_, ?_, ?_⟩
  · change (2 ^ k) ^ m ≤ N ^ 8
    rw [← pow_mul]
    refine (Nat.pow_le_pow_right (by decide : 0 < 2) cost).trans ?_
    rw [pow_mul]
    apply Nat.pow_le_pow_left
    exact Nat.pow_log_le_self 2 (by exact (lt_of_lt_of_le (by positivity) hN).ne')
  · rw [Finset.card_product, Finset.card_range]
    have h : L+1 ≤ 2^(m+1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) L
    refine (Nat.mul_le_mul ((smallCount N Q).trans (Nat.pow_le_pow_left h Q))
      ((Nat.succ_le_succ (Nat.div_le_self L t)).trans h)).trans ?_
    rw [← pow_succ, ← pow_mul]
    exact Nat.pow_le_pow_right (by decide) (Nat.le_add_right _ _)
  · intro p hp
    obtain ⟨hs, hj⟩ := Finset.mem_product.mp hp
    exact ⟨Nat.pos_of_ne_zero (Nat.mem_smoothNumbersUpTo.mp hs).2.1,
      (Nat.le_of_lt_succ (Finset.mem_range.mp hj)).trans (Nat.le_add_left _ _)⟩
  intro a ha
  obtain ⟨ha0, haN⟩ := Finset.mem_Icc.mp ha
  let f := fun p : ℕ => decide (p < Q)
  let s := a.primeFactorsList.filter f
  let r := a.primeFactorsList.filter (fun p => !f p)
  have e : s.prod * r.prod = a := by
    rw [← List.prod_append]
    exact (List.filter_append_perm f a.primeFactorsList).prod_eq.trans
      (Nat.prod_primeFactorsList (by omega))
  have pos : 0 < s.prod * r.prod := e.symm ▸ ha0
  have hs := Nat.pos_of_ne_zero (left_ne_zero_of_mul pos.ne')
  have hr := Nat.pos_of_ne_zero (right_ne_zero_of_mul pos.ne')
  have sl := (Nat.le_of_dvd pos (dvd_mul_right s.prod r.prod)).trans (e.le.trans haN)
  have rl := (Nat.le_of_dvd pos (dvd_mul_left r.prod s.prod)).trans (e.le.trans haN)
  have ps := Nat.primeFactorsList_unique (rfl : s.prod = s.prod)
    (fun _ hp => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1)
  have pr := Nat.primeFactorsList_unique (rfl : r.prod = r.prod)
    (fun _ hp => Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1)
  refine ⟨(s.prod, r.length), Finset.mem_product.mpr ⟨?_, ?_⟩, r.prod,
    Finset.mem_Icc.mpr ⟨hr, rl⟩, e.symm, ?_⟩
  · refine Nat.mem_smoothNumbersUpTo.mpr ⟨sl, hs.ne', fun p hp => ?_⟩
    exact of_decide_eq_true (List.mem_filter.mp (ps.mem_iff.mpr hp)).2
  · apply Finset.mem_range.mpr
    apply Nat.lt_succ_of_le
    apply (Nat.le_div_iff_mul_le (by omega : 0 < t)).mpr
    rw [Nat.mul_comm]
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    rw [pow_mul]
    refine (listBound r Q ?_).trans rl
    intro p hp
    simpa [f] using (List.mem_filter.mp hp).2
  · exact pr.length_eq.symm
