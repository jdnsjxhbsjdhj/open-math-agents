import OMAStatements.S_ls_simulates_cp

namespace OMA.S_ls_simulates_cp

private lemma eval_varNonneg {n : ℕ} (k : Fin n) (x : Fin n → ℤ) :
    (varNonneg k).eval x = x k := by
  simp [LinIneq.eval, varNonneg]

private lemma eval_varLeOne {n : ℕ} (k : Fin n) (x : Fin n → ℤ) :
    (varLeOne k).eval x = 1 - x k := by
  simp [LinIneq.eval, varLeOne]
  omega

private lemma eval_negOneLin {n : ℕ} (x : Fin n → ℤ) :
    (negOneLin (n := n)).eval x = -1 := by
  simp [LinIneq.eval, negOneLin]

private lemma eval_smulLin {n : ℕ} (c : ℕ) (L : LinIneq n) (x : Fin n → ℤ) :
    (smulLin c L).eval x = (c : ℤ) * L.eval x := by
  simp only [LinIneq.eval, smulLin, mul_add, Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

private lemma eval_addLin {n : ℕ} (L₁ L₂ : LinIneq n) (x : Fin n → ℤ) :
    (addLin L₁ L₂).eval x = L₁.eval x + L₂.eval x := by
  simp only [LinIneq.eval, addLin, add_mul, Finset.sum_add_distrib]
  ring

private lemma eval_ofLin {n : ℕ} (L : LinIneq n) (x : Fin n → ℤ) :
    (ofLin L).eval x = L.eval x := by
  simp [QuadPoly.eval, LinIneq.eval, ofLin]

private lemma eval_boolSqPos {n : ℕ} (k : Fin n) (x : Fin n → ℤ) :
    (boolSqPos k).eval x = x k * x k - x k := by
  unfold QuadPoly.eval boolSqPos
  have hq : ∑ i : Fin n, ∑ j : Fin n,
      (if i = k ∧ j = k then (1 : ℤ) else 0) * x i * x j = x k * x k := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · intro i _ hik
      apply Finset.sum_eq_zero
      intro j _
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have ha : ∑ i : Fin n, (if i = k then (-1 : ℤ) else 0) * x i = -x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hq, ha]
  ring

private lemma eval_boolSqNeg {n : ℕ} (k : Fin n) (x : Fin n → ℤ) :
    (boolSqNeg k).eval x = x k - x k * x k := by
  unfold QuadPoly.eval boolSqNeg
  have hq : ∑ i : Fin n, ∑ j : Fin n,
      (if i = k ∧ j = k then (-1 : ℤ) else 0) * x i * x j = -(x k * x k) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.sum_eq_single k]
      · simp
      · intro j _ hjk
        simp [hjk]
      · intro hk
        exact absurd (Finset.mem_univ k) hk
    · intro i _ hik
      apply Finset.sum_eq_zero
      intro j _
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have ha : ∑ i : Fin n, (if i = k then (1 : ℤ) else 0) * x i = x k := by
    rw [Finset.sum_eq_single k]
    · simp
    · intro i _ hik
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hq, ha]
  ring

private lemma eval_smulQuad {n : ℕ} (c : ℕ) (Q : QuadPoly n) (x : Fin n → ℤ) :
    (smulQuad c Q).eval x = (c : ℤ) * Q.eval x := by
  simp only [QuadPoly.eval, smulQuad, mul_add, Finset.mul_sum]
  congr 1
  congr 1
  · apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  · apply Finset.sum_congr rfl
    intro i _
    ring

private lemma eval_addQuad {n : ℕ} (Q₁ Q₂ : QuadPoly n) (x : Fin n → ℤ) :
    (addQuad Q₁ Q₂).eval x = Q₁.eval x + Q₂.eval x := by
  unfold QuadPoly.eval addQuad
  have hq : ∑ i : Fin n, ∑ j : Fin n, (Q₁.q i j + Q₂.q i j) * x i * x j =
      (∑ i : Fin n, ∑ j : Fin n, Q₁.q i j * x i * x j) +
      (∑ i : Fin n, ∑ j : Fin n, Q₂.q i j * x i * x j) := by
    simp only [add_mul, Finset.sum_add_distrib]
  have ha : ∑ i : Fin n, (Q₁.a i + Q₂.a i) * x i =
      (∑ i : Fin n, Q₁.a i * x i) + (∑ i : Fin n, Q₂.a i * x i) := by
    simp only [add_mul, Finset.sum_add_distrib]
  rw [hq, ha]
  ring

private lemma eval_mulVar {n : ℕ} (k : Fin n) (L : LinIneq n) (x : Fin n → ℤ) :
    (mulVar k L).eval x = x k * L.eval x := by
  unfold QuadPoly.eval LinIneq.eval mulVar
  have hq : ∑ i : Fin n, ∑ j : Fin n, (if i = k then L.a j else 0) * x i * x j =
      x k * ∑ j : Fin n, L.a j * x j := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      simp only [↓reduceIte]
      ring
    · intro i _ hik
      apply Finset.sum_eq_zero
      intro j _
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have ha : ∑ i : Fin n, (if i = k then L.b else 0) * x i = x k * L.b := by
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]
      ring
    · intro i _ hik
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  rw [hq, ha]
  ring

private lemma eval_mulOneSubVar {n : ℕ} (k : Fin n) (L : LinIneq n) (x : Fin n → ℤ) :
    (mulOneSubVar k L).eval x = (1 - x k) * L.eval x := by
  unfold QuadPoly.eval LinIneq.eval mulOneSubVar
  have hq : ∑ i : Fin n, ∑ j : Fin n, (if i = k then -L.a j else 0) * x i * x j =
      -(x k * ∑ j : Fin n, L.a j * x j) := by
    rw [Finset.sum_eq_single k]
    · rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      simp only [↓reduceIte]
      ring
    · intro i _ hik
      apply Finset.sum_eq_zero
      intro j _
      simp [hik]
    · intro hk
      exact absurd (Finset.mem_univ k) hk
  have ha : ∑ i : Fin n, (L.a i - (if i = k then L.b else 0)) * x i =
      (∑ i : Fin n, L.a i * x i) - x k * L.b := by
    have hsplit : ∀ i : Fin n,
        (L.a i - (if i = k then L.b else 0)) * x i =
          L.a i * x i - (if i = k then L.b else 0) * x i := by
      intro i; ring
    simp_rw [hsplit, Finset.sum_sub_distrib]
    congr 1
    rw [Finset.sum_eq_single k]
    · simp only [↓reduceIte]; ring
    · intro i _ hik; simp [hik]
    · intro hk; exact absurd (Finset.mem_univ k) hk
  rw [hq, ha]
  ring

private lemma cp_sound {n : ℕ} (Φ : List (LinIneq n)) (x : Fin n → ℤ)
    (hx : IsZeroOne x) (hΦ : ∀ L ∈ Φ, 0 ≤ L.eval x) :
    ∀ π, CPValid Φ π → ∀ L ∈ π, 0 ≤ L.eval x := by
  intro π
  induction π with
  | nil =>
      intro _ L hL
      cases hL
  | cons L rest ih =>
      rintro ⟨hrest, hline⟩ M hM
      have ih' := ih hrest
      rcases List.mem_cons.mp hM with rfl | hMrest
      · rcases hline with hmem | ⟨k, rfl | rfl⟩ | ⟨c₁, c₂, L₁, h1, L₂, h2, rfl⟩ |
            ⟨d, hd, L', hL', ha, hb⟩
        · exact hΦ M hmem
        · rw [eval_varNonneg]
          rcases hx k with h0 | h1 <;> omega
        · rw [eval_varLeOne]
          rcases hx k with h0 | h1 <;> omega
        · rw [eval_addLin, eval_smulLin, eval_smulLin]
          have h1' := ih' L₁ h1
          have h2' := ih' L₂ h2
          have hc1 : (0 : ℤ) ≤ c₁ := Int.natCast_nonneg c₁
          have hc2 : (0 : ℤ) ≤ c₂ := Int.natCast_nonneg c₂
          nlinarith
        · have hL'eval : 0 ≤ L'.eval x := ih' L' hL'
          have hsum : ∑ i : Fin n, L'.a i * x i = (d : ℤ) * ∑ i : Fin n, M.a i * x i := by
            rw [Finset.mul_sum]
            apply Finset.sum_congr rfl
            intro i _
            rw [ha i]
            ring
          unfold LinIneq.eval at hL'eval ⊢
          rw [hsum] at hL'eval
          have hdpos : (0 : ℤ) < (d : ℤ) := Int.natCast_pos.mpr hd
          have hq : M.b = L'.b / (d : ℤ) := hb
          rw [hq]
          have hge : -(∑ i : Fin n, M.a i * x i) ≤ L'.b / (d : ℤ) :=
            (Int.le_ediv_iff_mul_le hdpos).mpr (by linarith)
          linarith
      · exact ih' M hMrest

private lemma ls_sound {n : ℕ} (Φ : List (LinIneq n)) (x : Fin n → ℤ)
    (hx : IsZeroOne x) (hΦ : ∀ L ∈ Φ, 0 ≤ L.eval x) :
    ∀ ρ, LSValid Φ ρ → ∀ Q ∈ ρ, 0 ≤ Q.eval x := by
  intro ρ
  induction ρ with
  | nil =>
      intro _ Q hQ
      cases hQ
  | cons Q rest ih =>
      rintro ⟨hrest, hline⟩ R hR
      have ih' := ih hrest
      rcases List.mem_cons.mp hR with rfl | hRrest
      · rcases hline with ⟨L, hL, rfl⟩ | ⟨k, rfl | rfl | rfl | rfl⟩ |
            ⟨c₁, c₂, Q₁, h1, Q₂, h2, rfl⟩ | ⟨k, L, hL, rfl | rfl⟩
        · rw [eval_ofLin]; exact hΦ L hL
        · rw [eval_ofLin, eval_varNonneg]; rcases hx k with h0 | h1 <;> omega
        · rw [eval_ofLin, eval_varLeOne]; rcases hx k with h0 | h1 <;> omega
        · rw [eval_boolSqPos]; rcases hx k with h | h <;> simp [h]
        · rw [eval_boolSqNeg]; rcases hx k with h | h <;> simp [h]
        · rw [eval_addQuad, eval_smulQuad, eval_smulQuad]
          have h1' := ih' Q₁ h1
          have h2' := ih' Q₂ h2
          have hc1 : (0 : ℤ) ≤ c₁ := Int.natCast_nonneg c₁
          have hc2 : (0 : ℤ) ≤ c₂ := Int.natCast_nonneg c₂
          nlinarith
        · rw [eval_mulVar]
          have hL' : 0 ≤ L.eval x := by
            have := ih' (ofLin L) hL
            rwa [eval_ofLin] at this
          rcases hx k with h0 | h1 <;> nlinarith
        · rw [eval_mulOneSubVar]
          have hL' : 0 ≤ L.eval x := by
            have := ih' (ofLin L) hL
            rwa [eval_ofLin] at this
          rcases hx k with h0 | h1 <;> nlinarith
      · exact ih' R hRrest

private lemma cp_line_mono {n : ℕ} {Φ prev₁ prev₂ : List (LinIneq n)} {L : LinIneq n}
    (hsub : ∀ M ∈ prev₁, M ∈ prev₂) (hv : CPLineValid Φ prev₁ L) : CPLineValid Φ prev₂ L := by
  rcases hv with h1 | h2 | ⟨c₁, c₂, L₁, h1, L₂, h2, h3⟩ | ⟨d, hd, L', hL', ha, hb⟩
  · exact Or.inl h1
  · exact Or.inr (Or.inl h2)
  · exact Or.inr (Or.inr (Or.inl ⟨c₁, c₂, L₁, hsub L₁ h1, L₂, hsub L₂ h2, h3⟩))
  · exact Or.inr (Or.inr (Or.inr ⟨d, hd, L', hsub L' hL', ha, hb⟩))

private lemma cpUnitSplit_to_cp {n : ℕ} (Φ π : List (LinIneq n))
    (hπ : CPUnitSplitValid Φ π) :
    ∃ π' : List (LinIneq n), CPValid Φ π' ∧ (∀ L ∈ π, L ∈ π') ∧ π'.length ≤ 2 * π.length := by
  induction π with
  | nil =>
      refine ⟨[], trivial, ?_, by simp⟩
      intro _ h
      cases h
  | cons L rest ih =>
      rcases hπ with ⟨hrest, hline⟩
      rcases ih hrest with ⟨π', hvalid, hsub, hlen⟩
      rcases hline with hmem | hbool | ⟨c₁, c₂, L₁, h1, L₂, h2, rfl⟩ | ⟨k, h1, h2⟩
      · refine ⟨L :: π', ⟨hvalid, Or.inl hmem⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · refine ⟨L :: π', ⟨hvalid, Or.inr (Or.inl hbool)⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · refine ⟨addLin (smulLin c₁ L₁) (smulLin c₂ L₂) :: π',
          ⟨hvalid, Or.inr (Or.inr (Or.inl ⟨c₁, c₂, L₁, hsub L₁ h1, L₂, hsub L₂ h2, rfl⟩))⟩,
          ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · let L1 := addLin L (varNonneg k)
        let L2 := addLin L (varLeOne k)
        let Lsum := addLin (smulLin 1 L1) (smulLin 1 L2)
        have hsum_valid : CPLineValid Φ π' Lsum :=
          Or.inr (Or.inr (Or.inl ⟨1, 1, L1, hsub L1 h1, L2, hsub L2 h2, rfl⟩))
        have hdiv_valid : CPLineValid Φ (Lsum :: π') L := by
          refine Or.inr (Or.inr (Or.inr ⟨2, by omega, Lsum, List.mem_cons_self, ?_, ?_⟩))
          · intro i
            simp only [Lsum, L1, L2, addLin, smulLin, varNonneg, varLeOne, Nat.cast_one, one_mul,
              Nat.cast_ofNat]
            split_ifs <;> ring
          · simp only [Lsum, L1, L2, addLin, smulLin, varNonneg, varLeOne, Nat.cast_one, one_mul,
              Nat.cast_ofNat]
            change L.b = (L.b + 0 + (L.b + 1)) / 2
            omega
        refine ⟨L :: Lsum :: π', ⟨⟨hvalid, hsum_valid⟩, hdiv_valid⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (hsub M hMr))
        · simp only [List.length_cons]; omega

private lemma ls_unit_split_identity {n : ℕ} (k : Fin n) (L : LinIneq n) :
    addQuad
      (smulQuad 1
        (addQuad
          (smulQuad 1 (mulOneSubVar k (addLin L (varNonneg k))))
          (smulQuad 1 (mulVar k (addLin L (varLeOne k))))))
      (smulQuad 2 (boolSqPos k)) = ofLin L := by
  cases L with
  | mk a b =>
      simp only [addQuad, smulQuad, mulOneSubVar, mulVar, addLin, varNonneg, varLeOne,
        boolSqPos, ofLin, Nat.cast_one, one_mul, Nat.cast_ofNat]
      congr 1
      · funext i j
        by_cases hik : i = k <;> by_cases hjk : j = k <;> simp [hik, hjk]
      · funext i
        by_cases hik : i = k <;> simp [hik]
        ring
      · ring

private lemma cpUnitSplit_to_ls {n : ℕ} (Φ π : List (LinIneq n))
    (hπ : CPUnitSplitValid Φ π) :
    ∃ ρ : List (QuadPoly n), LSValid Φ ρ ∧ (∀ L ∈ π, ofLin L ∈ ρ) ∧ ρ.length ≤ 5 * π.length := by
  induction π with
  | nil =>
      refine ⟨[], trivial, ?_, by simp⟩
      intro _ h
      cases h
  | cons L rest ih =>
      rcases hπ with ⟨hrest, hline⟩
      rcases ih hrest with ⟨ρ, hvalid, hsub, hlen⟩
      rcases hline with hmem | ⟨k, rfl | rfl⟩ | ⟨c₁, c₂, L₁, h1, L₂, h2, rfl⟩ | ⟨k, h1, h2⟩
      · refine ⟨ofLin L :: ρ, ⟨hvalid, Or.inl ⟨L, hmem, rfl⟩⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · refine ⟨ofLin (varNonneg k) :: ρ,
          ⟨hvalid, Or.inr (Or.inl ⟨k, Or.inl rfl⟩)⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · refine ⟨ofLin (varLeOne k) :: ρ,
          ⟨hvalid, Or.inr (Or.inl ⟨k, Or.inr (Or.inl rfl)⟩)⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · have hcomb : ofLin (addLin (smulLin c₁ L₁) (smulLin c₂ L₂)) =
            addQuad (smulQuad c₁ (ofLin L₁)) (smulQuad c₂ (ofLin L₂)) := by
          cases L₁; cases L₂
          simp [ofLin, addLin, smulLin, addQuad, smulQuad]
        refine ⟨ofLin (addLin (smulLin c₁ L₁) (smulLin c₂ L₂)) :: ρ,
          ⟨hvalid, Or.inr (Or.inr (Or.inl ⟨c₁, c₂, ofLin L₁, hsub L₁ h1, ofLin L₂, hsub L₂ h2, hcomb⟩))⟩,
          ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (hsub M hMr)
        · simp only [List.length_cons]; omega
      · let L1 := addLin L (varNonneg k)
        let L2 := addLin L (varLeOne k)
        let Q1 := mulOneSubVar k L1
        let Q2 := mulVar k L2
        let Q3 := boolSqPos k
        let Q4 := addQuad (smulQuad 1 Q1) (smulQuad 1 Q2)
        have hv1 : LSLineValid Φ ρ Q1 :=
          Or.inr (Or.inr (Or.inr ⟨k, L1, hsub L1 h1, Or.inr rfl⟩))
        have hv2 : LSLineValid Φ (Q1 :: ρ) Q2 :=
          Or.inr (Or.inr (Or.inr ⟨k, L2, List.mem_cons_of_mem _ (hsub L2 h2), Or.inl rfl⟩))
        have hv3 : LSLineValid Φ (Q2 :: Q1 :: ρ) Q3 :=
          Or.inr (Or.inl ⟨k, Or.inr (Or.inr (Or.inl rfl))⟩)
        have hv4 : LSLineValid Φ (Q3 :: Q2 :: Q1 :: ρ) Q4 :=
          Or.inr (Or.inr (Or.inl ⟨1, 1, Q1,
            List.mem_cons_of_mem _ (List.mem_cons_of_mem _ List.mem_cons_self),
            Q2, List.mem_cons_of_mem _ List.mem_cons_self, rfl⟩))
        have hv5 : LSLineValid Φ (Q4 :: Q3 :: Q2 :: Q1 :: ρ) (ofLin L) :=
          Or.inr (Or.inr (Or.inl ⟨1, 2, Q4, List.mem_cons_self,
            Q3, List.mem_cons_of_mem _ List.mem_cons_self,
            (ls_unit_split_identity k L).symm⟩))
        refine ⟨ofLin L :: Q4 :: Q3 :: Q2 :: Q1 :: ρ,
          ⟨⟨⟨⟨⟨hvalid, hv1⟩, hv2⟩, hv3⟩, hv4⟩, hv5⟩, ?_, ?_⟩
        · intro M hM
          rcases List.mem_cons.mp hM with rfl | hMr
          · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _
              (List.mem_cons_of_mem _ (List.mem_cons_of_mem _
                (List.mem_cons_of_mem _ (hsub M hMr)))))
        · simp only [List.length_cons]; omega

end OMA.S_ls_simulates_cp

theorem OMA.solution : type_of% @OMA.S_ls_simulates_cp.main := by
  refine ⟨?_, ?_⟩
  · intro n Φ ⟨x, hx, hΦ⟩
    refine ⟨?_, ?_⟩
    · intro π ⟨hvalid, hmem⟩
      have hge := OMA.S_ls_simulates_cp.cp_sound Φ x hx hΦ π hvalid
        OMA.S_ls_simulates_cp.negOneLin hmem
      rw [OMA.S_ls_simulates_cp.eval_negOneLin] at hge
      omega
    · intro ρ ⟨hvalid, hmem⟩
      have hge := OMA.S_ls_simulates_cp.ls_sound Φ x hx hΦ ρ hvalid
        OMA.S_ls_simulates_cp.negOneQuad hmem
      rw [OMA.S_ls_simulates_cp.negOneQuad, OMA.S_ls_simulates_cp.eval_ofLin,
        OMA.S_ls_simulates_cp.eval_negOneLin] at hge
      omega
  · intro n Φ π ⟨hvalid, hmem⟩
    refine ⟨?_, ?_⟩
    · rcases OMA.S_ls_simulates_cp.cpUnitSplit_to_cp Φ π hvalid with ⟨π', hv', hsub, hlen⟩
      exact ⟨π', ⟨hv', hsub _ hmem⟩, hlen⟩
    · rcases OMA.S_ls_simulates_cp.cpUnitSplit_to_ls Φ π hvalid with ⟨ρ, hv', hsub, hlen⟩
      exact ⟨ρ, ⟨hv', hsub _ hmem⟩, hlen⟩
