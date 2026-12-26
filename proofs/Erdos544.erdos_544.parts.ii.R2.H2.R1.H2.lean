import OMAReductions.R_Erdos544_erdos_544_parts_ii_R2_H2_R1

/-! Subquadratic Ramsey growth by counting independent sets. -/
open SimpleGraph Finset
namespace OMA
open scoped Classical

private lemma count {m n : ℕ} (G : SimpleGraph (Fin m)) (ht : G.CliqueFree 3)
    (ha : G.indepNum < n) (t : ℕ) :
    t * m ≤ (t * 2^t + n) * (2 * n) := by
  let I := univ.filter fun s : Finset (Fin m) => ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y
  let F := fun s : Finset (Fin m) => univ.filter fun x => ∀ y ∈ s, ¬ G.Adj x y
  let D := fun v => univ.filter (G.Adj v)
  have hi (s) : s ∈ I ↔ ∀ x ∈ s, ∀ y ∈ s, ¬ G.Adj x y := by simp [I]
  have hf (s x) : x ∈ F s ↔ ∀ y ∈ s, ¬ G.Adj x y := by simp [F]
  have hd (v x) : x ∈ D v ↔ G.Adj v x := by simp [D]
  have size (s) (hs : s ∈ I) : s.card ≤ n := by
    have h : G.IsIndepSet s := fun x hx y hy _ => (hi s).mp hs x hx y hy
    exact h.card_le_indepNum.trans ha.le
  have deg (v) : (D v).card ≤ n := by
    have h : G.IsIndepSet (D v) := by
      intro x hx y hy ne
      exact isIndepSet_neighborSet_of_triangleFree G ht v ((hd v x).mp hx) ((hd v y).mp hy) ne
    exact h.card_le_indepNum.trans ha.le
  have avail (v : Fin m) :
      #{s ∈ I | v ∈ F s} ≤ 2 * #{s ∈ I | v ∈ s} := by
    apply card_le_mul_card_image_of_maps_to (f := fun s => insert v s)
    · intro s hs
      obtain ⟨a,b⟩ := mem_filter.mp hs
      replace b := (hf s v).mp b
      refine mem_filter.mpr ⟨(hi _).mpr ?_, mem_insert_self ..⟩
      intro x hx y hy
      rcases mem_insert.mp hx with ex|ax <;> rcases mem_insert.mp hy with ey|ay <;> subst_vars
      · exact G.loopless.irrefl _
      · exact b _ ay
      · exact fun e => b _ ax e.symm
      · exact (hi s).mp a _ ax _ ay
    · intro u _
      refine le_trans (card_le_card (t := {u, u.erase v}) ?_) (card_le_two)
      intro s hs
      have e : insert v s = u := (mem_filter.mp hs).2
      subst u
      by_cases h : v ∈ s <;> simp [h]
  -- Removing all neighbors leaves v available. Each small fiber is
  -- encoded by a subset of the available neighbors of v.
  have localBound (v : Fin m) :
      t * I.card ≤ t * 2^t * #{s ∈ I | v ∈ F s} + ∑ s ∈ I, (D v ∩ F s).card := by
    let L := I.filter fun s => (D v ∩ F s).card ≤ t
    have small : L.card ≤ 2^t * #{s ∈ I | v ∈ F s} := by
      apply card_le_mul_card_image_of_maps_to (f := fun s => s \ D v)
      · intro s hs
        have a := (hi s).mp (mem_filter.mp hs).1
        exact mem_filter.mpr ⟨(hi _).mpr fun x hx y hy =>
          a x (mem_sdiff.mp hx).1 y (mem_sdiff.mp hy).1,
          (hf _ _).mpr fun y hy e => (mem_sdiff.mp hy).2 ((hd _ _).mpr e)⟩
      intro u _
      by_cases hu : (D v ∩ F u).card ≤ t
      · refine le_trans (card_le_card_of_injOn (fun s => s ∩ D v)
          (t := (D v ∩ F u).powerset) ?_ ?_) ?_
        · intro s hs
          obtain ⟨a,e⟩ := mem_filter.mp hs
          change s \ D v = u at e
          subst u
          apply mem_powerset.mpr
          intro x hx
          obtain ⟨b,c⟩ := mem_inter.mp hx
          exact mem_inter.mpr ⟨c, (hf _ _).mpr fun y hy =>
            (hi s).mp (mem_filter.mp a).1 x b y (mem_sdiff.mp hy).1⟩
        · intro s hs r hr eq
          have e : s \ D v = r \ D v :=
            (mem_filter.mp hs).2.trans (mem_filter.mp hr).2.symm
          change s ∩ D v = r ∩ D v at eq
          calc
            s = s \ D v ∪ s ∩ D v := (sdiff_union_inter ..).symm
            _ = r := by rw [e, eq, sdiff_union_inter]
        · rw [card_powerset]
          exact Nat.pow_le_pow_right (by decide) hu
      · suffices h : ∀ s ∈ L, s \ D v ≠ u by simp [filter_eq_empty_iff.mpr h]
        intro s hs e
        subst u
        apply hu
        refine (card_le_card ?_).trans (show (D v ∩ F s).card ≤ t from (mem_filter.mp hs).2)
        intro x hx
        obtain ⟨a,b⟩ := mem_inter.mp hx
        refine mem_inter.mpr ⟨a, (hf _ _).mpr ?_⟩
        intro y hy
        by_cases c : y ∈ D v
        · by_cases ne : x = y
          · subst y
            exact G.loopless.irrefl _
          exact isIndepSet_neighborSet_of_triangleFree G ht v ((hd _ _).mp a) ((hd _ _).mp c) ne
        exact (hf _ _).mp b y (mem_sdiff.mpr ⟨hy,c⟩)
    have big : t * (I \ L).card ≤ ∑ s ∈ I, (D v ∩ F s).card := by
      rw [mul_comm, ← smul_eq_mul, ← sum_const]
      apply le_trans _ (sum_le_sum_of_subset (sdiff_subset (t := L) (s := I)))
      apply sum_le_sum
      intro s hs
      obtain ⟨a,b⟩ := mem_sdiff.mp hs
      exact le_of_not_ge fun h => b (mem_filter.mpr ⟨a,h⟩)
    rw [← card_sdiff_add_card_eq_card (show L ⊆ I from filter_subset ..), mul_add, add_comm,
      mul_assoc t (2^t)]
    exact Nat.add_le_add (Nat.mul_le_mul_left _ small) big
  have incidence (B : Finset (Fin m) → Finset (Fin m)) :
      ∑ v, #{s ∈ I | v ∈ B s} = ∑ s ∈ I, (B s).card := by
    simp_rw [Finset.card_filter]
    rw [sum_comm]
    simp_rw [← Finset.card_filter]
    simp
  have fsum : ∑ s ∈ I, (F s).card ≤ 2 * (I.card * n) := by
    rw [← incidence]
    have h := sum_le_sum (s := univ) (fun v _ => avail v)
    rw [← mul_sum, incidence (fun s => s)] at h
    exact h.trans (Nat.mul_le_mul_left _ (by simpa using sum_le_sum size))
  have pairs (s) : ∑ v, (D v ∩ F s).card ≤ (F s).card * n := by
    have eq (v) : D v ∩ F s = (F s).filter fun x => G.Adj x v := by
      ext x
      simp [hd, adj_comm, and_comm]
    simp_rw [eq, Finset.card_filter]
    rw [sum_comm]
    simp_rw [← Finset.card_filter]
    simpa [D] using sum_le_sum (s := F s) (fun v _ => deg v)
  have h := sum_le_sum (s := univ) (fun v _ => localBound v)
  rw [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, sum_add_distrib,
    ← mul_sum, incidence, sum_comm (s := univ) (t := I)] at h
  have p := sum_le_sum (s := I) (fun s _ => pairs s)
  rw [← sum_mul] at p
  have pos : 0 < I.card := card_pos.mpr ⟨∅, (hi _).mpr (by simp)⟩
  apply Nat.le_of_mul_le_mul_right _ pos
  calc
    _ = m * (t * I.card) := by ring
    _ ≤ _ := h
    _ ≤ t * 2^t * (2 * (I.card * n)) + 2 * (I.card * n) * n :=
      Nat.add_le_add (Nat.mul_le_mul_left _ fsum) (p.trans (Nat.mul_le_mul_right _ fsum))
    _ = _ := by ring
end OMA

theorem OMA.solution : OMA.R_Erdos544_erdos_544_parts_ii_R2_H2_R1.H2 := by
  intro A
  let t := 8 * (A + 1)
  refine ⟨t * 2^t + A + 1, ?_⟩
  intro n hn
  by_contra! bad
  let m := classicalRamsey 3 n - 1
  have hm : m < classicalRamsey 3 n := by
    have := Nat.pos_of_mul_pos_left (Nat.zero_le _ |>.trans_lt bad)
    unfold m
    omega
  have hlt := hm
  unfold classicalRamsey graphRamsey at hlt
  have hnot := Nat.notMem_of_lt_sInf hlt
  simp only [Set.mem_ofPred_eq, not_forall, not_or] at hnot
  obtain ⟨G, hg, hi⟩ := hnot
  have ht : G.CliqueFree 3 := fun s hs =>
    hg ((not_cliqueFree_iff_top_isContained 3).mp fun h => h s hs)
  have ha : G.indepNum < n := by
    by_contra! h
    have hf : Gᶜ.CliqueFree n := fun s hs =>
      hi ((not_cliqueFree_iff_top_isContained n).mp fun a => a s hs)
    have hc : Gᶜ.CliqueFree Gᶜ.cliqueNum := hf.mono (by rw [cliqueNum_compl]; exact h)
    obtain ⟨s, hs⟩ := Gᶜ.exists_isNClique_cliqueNum
    exact hc s hs
  have b := (OMA.count G ht ha t).trans
    (Nat.mul_le_mul_right (2*n) (show t * 2^t + n ≤ 2*n by omega))
  change 8 * (A + 1) * m ≤ _ at b
  have e : classicalRamsey 3 n = m + 1 := by unfold m at *; omega
  rw [e, mul_add, mul_one] at bad
  nlinarith [show A < n by omega, Nat.mul_le_mul (show A < n by omega) (show 1 ≤ n by omega)]
