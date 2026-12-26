import OMAReductions.R_Erdos535_erdos_535_R3_H2_R1

/-! Group by the multiplicities below a dyadic cutoff and the length above it. -/

open Filter

private lemma squareBound (q : ℕ) : (2*q+2)^2 ≤ 16 * 2^q := by
  induction q with
  | zero => decide
  | succ q ih =>
    by_cases h : q < 2
    · interval_cases q <;> decide
    rw [pow_succ 2 q]
    nlinarith [Nat.mul_le_mul (show 2 ≤ q by omega) (show 2 ≤ q by omega)]

theorem OMA.solution : OMA.R_Erdos535_erdos_535_R3_H2_R1.H1 := by
  classical
  refine ⟨35, ?_⟩
  filter_upwards [eventually_ge_atTop 16] with N hN
  intro A hA
  have npos : 0 < N := by omega
  by_cases ha : A.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp ha]
    refine ⟨1, 0, 0, ∅, by decide, by simp [Erdos535.AllBigOmega], by simp, by simp, ?_⟩
    simpa using (show 1 ≤ N ^ 35 from Nat.one_le_pow _ _ npos)
  let L := Nat.log 2 N
  let M := Nat.log 2 L
  have hl : 4 ≤ L := Nat.le_log_of_pow_le (by decide) hN
  have hm : 2 ≤ M := Nat.le_log_of_pow_le (by decide) hl
  let q := M / 2
  let D := 2^q
  let t := (M+1)*(D+1)
  have hq : 1 ≤ q := by omega
  have hd : 1 ≤ D := Nat.one_le_pow _ _ (by decide)
  have hD : D * D ≤ L := by
    unfold D
    rw [← pow_add]
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) (show q+q ≤ M by omega)).trans
      (Nat.pow_log_le_self 2 (by omega : L ≠ 0))
  have ht : t*M ≤ 32*L := by
    have hs : (M+1)*M ≤ 16*D := by
      apply le_trans _ (squareBound q)
      rw [sq]
      exact Nat.mul_le_mul (by omega) (by omega)
    calc
      t*M = (M+1)*M*(D+1) := by unfold t; ring
      _ ≤ (16*D)*(2*D) := Nat.mul_le_mul hs (by omega)
      _ = 32*(D*D) := by ring
      _ ≤ _ := Nat.mul_le_mul_left _ hD
  let P := fun p : ℕ => decide (p < D)
  let s := fun a : ℕ => a.primeFactorsList.filter P
  let b := fun a : ℕ => a.primeFactorsList.filter (fun p => !P p)
  have split (a : ℕ) (h : a ∈ A) : (s a).prod * (b a).prod = a := by
    rw [show (s a).prod * (b a).prod = a.primeFactorsList.prod from
      (List.prod_append.symm.trans (List.filter_append_perm P a.primeFactorsList).prod_eq)]
    exact Nat.prod_primeFactorsList (Nat.ne_of_gt (Finset.mem_Icc.mp (hA h)).1)
  have lengths (a : ℕ) (h : a ∈ A) : (s a).length ≤ L ∧ (b a).length ≤ L := by
    have he := Finset.mem_Icc.mp (hA h)
    have hh : a.primeFactorsList.length ≤ L := by
      apply Nat.le_log_of_pow_le (by decide)
      exact (List.pow_card_le_prod _ _ fun _ hp =>
        (Nat.prime_of_mem_primeFactorsList hp).two_le).trans
          ((Nat.prod_primeFactorsList (by omega : a ≠ 0)).le.trans he.2)
    exact ⟨(List.length_filter_le _ _).trans hh, (List.length_filter_le _ _).trans hh⟩
  let code : ℕ → (Fin D → Fin (L+1)) × Fin (L+1) := fun a =>
    (fun i => Fin.ofNat _ ((s a).count i.val), Fin.ofNat _ (b a).length)
  let T := A.image code
  let F := fun z => A.filter fun a => code a = z
  obtain ⟨z, hz, hmax⟩ := T.exists_max_image (fun z => (F z).card) (ha.image code)
  obtain ⟨x, hx, rfl⟩ := Finset.mem_image.mp hz
  have same (a : ℕ) (h : a ∈ F (code x)) :
      (s a).prod = (s x).prod ∧ (b a).length = (b x).length := by
    obtain ⟨ha', e⟩ := Finset.mem_filter.mp h
    constructor
    · apply List.Perm.prod_eq
      apply List.perm_iff_count.mpr
      intro p
      by_cases hp : p < D
      · have eq := congrArg (fun z => (z.1 (⟨p,hp⟩ : Fin D)).val) e
        change (s a).count p % (L+1) = (s x).count p % (L+1) at eq
        rw [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (List.count_le_length.trans (lengths a ha').1)),
          Nat.mod_eq_of_lt (Nat.lt_succ_of_le (List.count_le_length.trans (lengths x hx).1))] at eq
        exact eq
      · have hn (y : ℕ) : p ∉ s y := by simp [s, P, hp]
        rw [List.count_eq_zero_of_not_mem (hn a), List.count_eq_zero_of_not_mem (hn x)]
    · have eq := congrArg (fun z => z.2.val) e
      change (b a).length % (L+1) = (b x).length % (L+1) at eq
      rwa [Nat.mod_eq_of_lt (Nat.lt_succ_of_le (lengths a ha').2),
        Nat.mod_eq_of_lt (Nat.lt_succ_of_le (lengths x hx).2)] at eq
  let B := (F (code x)).image fun a => (b a).prod
  have recover (a : ℕ) (h : a ∈ F (code x)) : (s x).prod * (b a).prod = a := by
    rw [← (same a h).1]
    exact split a (Finset.mem_filter.mp h).1
  have xpos := (Finset.mem_Icc.mp (hA hx)).1
  have pos : 0 < (s x).prod * (b x).prod := by rw [split x hx]; exact xpos
  refine ⟨(s x).prod, (b x).length, t, B, Nat.pos_of_mul_pos_right pos, ?_, ?_, ?_, ?_⟩
  · intro y hy
    obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp hy
    constructor
    · have hp : 0 < (s x).prod * (b a).prod := by
        rw [recover a h]
        exact (Finset.mem_Icc.mp (hA (Finset.mem_filter.mp h).1)).1
      exact Nat.pos_of_mul_pos_left hp
    · rw [ArithmeticFunction.cardFactors_apply]
      exact (Nat.primeFactorsList_unique (l := b a) rfl (fun _ hp =>
        Nat.prime_of_mem_primeFactorsList (List.mem_filter.mp hp).1)).length_eq.symm.trans
          (same a h).2
  · intro y hy
    obtain ⟨a, h, rfl⟩ := Finset.mem_image.mp hy
    rw [recover a h]
    exact (Finset.mem_filter.mp h).1
  · have hb : B.card = (F (code x)).card := by
      apply Finset.card_image_of_injOn
      intro a ha' c hc e
      exact (recover a ha').symm.trans ((congrArg ((s x).prod * ·) e).trans (recover c hc))
    have hT : T.card ≤ 2^t := by
      apply (Finset.card_le_univ T).trans
      rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, Fintype.card_fin,
        ← pow_succ, show t = (M+1)*(D+1) from rfl, pow_mul]
      exact Nat.pow_le_pow_left (Nat.lt_pow_succ_log_self (by decide : 1 < 2) L) _
    rw [hb, mul_comm]
    exact (Finset.card_le_mul_card_image_of_maps_to (f := code) (t := T)
      (fun a h => Finset.mem_image_of_mem code h) _ hmax).trans (Nat.mul_le_mul_left _ hT)
  · have hk : q*(b x).length ≤ L := by
      apply Nat.le_log_of_pow_le (by decide)
      rw [pow_mul]
      apply (List.pow_card_le_prod (b x) D ?_).trans
      · exact (Nat.le_mul_of_pos_left _ (Nat.pos_of_mul_pos_right pos)).trans
          ((split x hx).le.trans (Finset.mem_Icc.mp (hA hx)).2)
      · intro p hp
        have := (List.mem_filter.mp hp).2
        simpa [P] using this
    have he : (t + (b x).length)*M ≤ L*35 := by
      rw [add_mul]
      have h := Nat.mul_le_mul_right (b x).length (show M ≤ 3*q by omega)
      rw [mul_comm (b x).length M]
      rw [mul_assoc 3 q _] at h
      omega
    exact (Nat.pow_le_pow_right (by decide : 0 < 2) he).trans (by
      rw [pow_mul]
      exact Nat.pow_le_pow_left (Nat.pow_log_le_self 2 npos.ne') _)
