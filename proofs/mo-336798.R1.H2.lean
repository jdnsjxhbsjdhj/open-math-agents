import OMAReductions.R_mo_336798_R1
import Mathlib

-- Credit: @bigdegenenergy

open OMA.S_mo_336798

namespace OMA.P_mo_336798_R1_H2

private lemma ncard_setOf_eq_card_filter {n : ℕ} (P : Fin n → Prop) [DecidablePred P] :
    {v : Fin n | P v}.ncard = (Finset.univ.filter P).card := by
  rw [Set.ncard_eq_toFinset_card']
  congr 1
  ext v
  simp

private lemma card_filter_add_neg {α : Type*} [DecidableEq α] (s : Finset α) (p : α → Prop) [DecidablePred p] :
    (s.filter p).card + (s.filter fun x => ¬ p x).card = s.card := by
  rw [← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    exact ⟨fun h => by rcases h with ⟨hx, _⟩ | ⟨hx, _⟩ <;> exact hx,
      fun hx => (em (p x)).imp (fun hp => ⟨hx, hp⟩) (fun hnp => ⟨hx, hnp⟩)⟩
  · rw [Finset.disjoint_filter]
    intro x _ hp hnp
    exact hnp hp

private lemma card_triple_filter_eq {n : ℕ} (a b : Triple n)
    (heq : ∀ i j : Fin 3, (a i = a j) ↔ (b i = b j))
    (Pa Pb : Fin n → Prop) [DecidablePred Pa] [DecidablePred Pb]
    (hP : ∀ i : Fin 3, Pa (a i) ↔ Pb (b i)) :
    (({a 0, a 1, a 2} : Finset (Fin n)).filter Pa).card =
      (({b 0, b 1, b 2} : Finset (Fin n)).filter Pb).card := by
  classical
  have hcard : ∀ (t : Triple n) (P : Fin n → Prop) [DecidablePred P],
      (({t 0, t 1, t 2} : Finset (Fin n)).filter P).card =
        (Finset.univ.filter fun i : Fin 3 => P (t i) ∧ ∀ j : Fin 3, j < i → t j ≠ t i).card := by
    intro t P _
    symm
    refine Finset.card_bij (fun i _ => t i) ?_ ?_ ?_
    · intro i hi
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton] at hi ⊢
      refine ⟨?_, hi.1⟩
      fin_cases i <;> simp
    · intro i₁ hi₁ i₂ hi₂ hteq
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi₁ hi₂
      by_contra hne
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · exact hi₂.2 i₁ hlt hteq
      · exact hi₁.2 i₂ hgt hteq.symm
    · intro v hv
      simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton] at hv
      have hex : ∃ i : Fin 3, t i = v := by
        rcases hv.1 with rfl | rfl | rfl
        · exact ⟨0, rfl⟩
        · exact ⟨1, rfl⟩
        · exact ⟨2, rfl⟩
      let S := Finset.univ.filter fun i : Fin 3 => t i = v
      have hSne : S.Nonempty := by
        obtain ⟨i, hi⟩ := hex
        exact ⟨i, by simp [S, hi]⟩
      let m := S.min' hSne
      have hmS : m ∈ S := Finset.min'_mem S hSne
      have htm : t m = v := (Finset.mem_filter.mp hmS).2
      refine ⟨m, ?_, htm⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨htm.symm ▸ hv.2, fun j hj htj => ?_⟩
      have hjS : j ∈ S := Finset.mem_filter.mpr ⟨Finset.mem_univ _, htj.trans htm⟩
      exact (not_le_of_gt hj) (Finset.min'_le S j hjS)
  rw [hcard a Pa, hcard b Pb]
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨h1, h2⟩
    exact ⟨(hP i).mp h1, fun j hj hbj => h2 j hj ((heq j i).mpr hbj)⟩
  · rintro ⟨h1, h2⟩
    exact ⟨(hP i).mpr h1, fun j hj haj => h2 j hj ((heq j i).mp haj)⟩

private lemma card_off_add_on {n : ℕ} (t : Triple n) (P : Fin n → Prop) [DecidablePred P] :
    (Finset.univ.filter fun v : Fin n => v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ P v).card +
      (({t 0, t 1, t 2} : Finset (Fin n)).filter P).card =
        (Finset.univ.filter P).card := by
  classical
  have h1 : (Finset.univ.filter fun v : Fin n => v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ P v) =
      (Finset.univ.filter P).filter (fun v => v ∉ ({t 0, t 1, t 2} : Finset (Fin n))) := by
    ext v
    simp [and_left_comm, and_comm, not_or]
  have h2 : (({t 0, t 1, t 2} : Finset (Fin n)).filter P) =
      (Finset.univ.filter P).filter (fun v => v ∈ ({t 0, t 1, t 2} : Finset (Fin n))) := by
    ext v
    simp [and_comm]
  rw [h1, h2, add_comm]
  exact card_filter_add_neg (Finset.univ.filter P)
    (fun v => v ∈ ({t 0, t 1, t 2} : Finset (Fin n)))

private def cell {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b0 b1 b2 : Bool) : Finset (Fin n) :=
  Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
    decide (G.Adj v (t 0)) = b0 ∧
    decide (G.Adj v (t 1)) = b1 ∧
    decide (G.Adj v (t 2)) = b2

private lemma cell_split_2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b0 b1 : Bool) :
    (cell G t b0 b1 true).card + (cell G t b0 b1 false).card =
      (Finset.univ.filter fun v =>
        v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
        decide (G.Adj v (t 0)) = b0 ∧ decide (G.Adj v (t 1)) = b1).card := by
  let S := Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
    decide (G.Adj v (t 0)) = b0 ∧ decide (G.Adj v (t 1)) = b1
  have ht : cell G t b0 b1 true = S.filter (fun v => G.Adj v (t 2)) := by
    ext v; simp [cell, S, and_assoc]
  have hf : cell G t b0 b1 false = S.filter (fun v => ¬ G.Adj v (t 2)) := by
    ext v; simp [cell, S, and_assoc]
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 2))

private lemma cell_split_1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b0 b2 : Bool) :
    (cell G t b0 true b2).card + (cell G t b0 false b2).card =
      (Finset.univ.filter fun v =>
        v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
        decide (G.Adj v (t 0)) = b0 ∧ decide (G.Adj v (t 2)) = b2).card := by
  let S := Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
    decide (G.Adj v (t 0)) = b0 ∧ decide (G.Adj v (t 2)) = b2
  have ht : cell G t b0 true b2 = S.filter (fun v => G.Adj v (t 1)) := by
    ext v; simp only [cell, S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff]; tauto
  have hf : cell G t b0 false b2 = S.filter (fun v => ¬ G.Adj v (t 1)) := by
    ext v; simp only [cell, S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]; tauto
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 1))

private lemma cell_split_0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b1 b2 : Bool) :
    (cell G t true b1 b2).card + (cell G t false b1 b2).card =
      (Finset.univ.filter fun v =>
        v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
        decide (G.Adj v (t 1)) = b1 ∧ decide (G.Adj v (t 2)) = b2).card := by
  let S := Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
    decide (G.Adj v (t 1)) = b1 ∧ decide (G.Adj v (t 2)) = b2
  have ht : cell G t true b1 b2 = S.filter (fun v => G.Adj v (t 0)) := by
    ext v; simp only [cell, S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff]; tauto
  have hf : cell G t false b1 b2 = S.filter (fun v => ¬ G.Adj v (t 0)) := by
    ext v; simp only [cell, S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]; tauto
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 0))

private lemma sum_fix0 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b0 : Bool) :
    (cell G t b0 true true).card + (cell G t b0 true false).card +
      ((cell G t b0 false true).card + (cell G t b0 false false).card) =
      (Finset.univ.filter fun v =>
        v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 0)) = b0).card := by
  rw [cell_split_2, cell_split_2]
  let S := Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 0)) = b0
  have ht : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
      decide (G.Adj v (t 0)) = b0 ∧ decide (G.Adj v (t 1)) = true) =
      S.filter (fun v => G.Adj v (t 1)) := by
    ext v; simp [S, and_assoc]
  have hf : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
      decide (G.Adj v (t 0)) = b0 ∧ decide (G.Adj v (t 1)) = false) =
      S.filter (fun v => ¬ G.Adj v (t 1)) := by
    ext v; simp [S, and_assoc]
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 1))

private lemma sum_fix1 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b1 : Bool) :
    (cell G t true b1 true).card + (cell G t true b1 false).card +
      ((cell G t false b1 true).card + (cell G t false b1 false).card) =
      (Finset.univ.filter fun v =>
        v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 1)) = b1).card := by
  rw [cell_split_2, cell_split_2]
  let S := Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 1)) = b1
  have ht : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
      decide (G.Adj v (t 0)) = true ∧ decide (G.Adj v (t 1)) = b1) =
      S.filter (fun v => G.Adj v (t 0)) := by
    ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff]; tauto
  have hf : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
      decide (G.Adj v (t 0)) = false ∧ decide (G.Adj v (t 1)) = b1) =
      S.filter (fun v => ¬ G.Adj v (t 0)) := by
    ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]; tauto
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 0))

private lemma sum_fix2 {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) (b2 : Bool) :
    (cell G t true true b2).card + (cell G t true false b2).card +
      ((cell G t false true b2).card + (cell G t false false b2).card) =
      (Finset.univ.filter fun v =>
        v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 2)) = b2).card := by
  rw [cell_split_1, cell_split_1]
  let S := Finset.univ.filter fun v =>
    v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 2)) = b2
  have ht : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
      decide (G.Adj v (t 0)) = true ∧ decide (G.Adj v (t 2)) = b2) =
      S.filter (fun v => G.Adj v (t 0)) := by
    ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_iff]; tauto
  have hf : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧
      decide (G.Adj v (t 0)) = false ∧ decide (G.Adj v (t 2)) = b2) =
      S.filter (fun v => ¬ G.Adj v (t 0)) := by
    ext v; simp only [S, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_false_iff_not]; tauto
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 0))

private lemma sum_all_cells {n : ℕ} (G : SimpleGraph (Fin n)) [DecidableRel G.Adj]
    (t : Triple n) :
    ((cell G t true true true).card + (cell G t true true false).card +
      ((cell G t true false true).card + (cell G t true false false).card)) +
    ((cell G t false true true).card + (cell G t false true false).card +
      ((cell G t false false true).card + (cell G t false false false).card)) =
      (Finset.univ.filter fun v => v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2).card := by
  rw [sum_fix0 G t true, sum_fix0 G t false]
  let S := Finset.univ.filter fun v => v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2
  have ht : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 0)) = true) =
      S.filter (fun v => G.Adj v (t 0)) := by
    ext v; simp [S, and_assoc]
  have hf : (Finset.univ.filter fun v =>
      v ≠ t 0 ∧ v ≠ t 1 ∧ v ≠ t 2 ∧ decide (G.Adj v (t 0)) = false) =
      S.filter (fun v => ¬ G.Adj v (t 0)) := by
    ext v; simp [S, and_assoc]
  rw [ht, hf]
  exact card_filter_add_neg S (fun v => G.Adj v (t 0))

private lemma solve_8_cells
    {a_ttt a_ttf a_tft a_tff a_ftt a_ftf a_fft a_fff : ℕ}
    {b_ttt b_ttf b_tft b_tff b_ftt b_ftf b_fft b_fff : ℕ}
    (h3 : a_ttt = b_ttt)
    (h01 : a_ttt + a_ttf = b_ttt + b_ttf)
    (h02 : a_ttt + a_tft = b_ttt + b_tft)
    (h12 : a_ttt + a_ftt = b_ttt + b_ftt)
    (h0 : a_ttt + a_ttf + (a_tft + a_tff) = b_ttt + b_ttf + (b_tft + b_tff))
    (h1 : a_ttt + a_ttf + (a_ftt + a_ftf) = b_ttt + b_ttf + (b_ftt + b_ftf))
    (h2 : a_ttt + a_tft + (a_ftt + a_fft) = b_ttt + b_tft + (b_ftt + b_fft))
    (hall : (a_ttt + a_ttf + (a_tft + a_tff)) + (a_ftt + a_ftf + (a_fft + a_fff)) =
            (b_ttt + b_ttf + (b_tft + b_tff)) + (b_ftt + b_ftf + (b_fft + b_fff))) :
    a_ttt = b_ttt ∧ a_ttf = b_ttf ∧ a_tft = b_tft ∧ a_tff = b_tff ∧
    a_ftt = b_ftt ∧ a_ftf = b_ftf ∧ a_fft = b_fft ∧ a_fff = b_fff := by
  omega

end OMA.P_mo_336798_R1_H2

theorem OMA.solution : OMA.R_mo_336798_R1.H2 := by
  classical
  intro n G ⟨⟨k, hk⟩, ⟨lam, mu, hsrg⟩, ⟨a0, a1, a2, a3, htri⟩⟩ a b hcol p
  have heq : ∀ i j : Fin 3, (a i = a j) ↔ (b i = b j) := fun i j =>
    iff_of_eq (congrArg (fun f => (f i j).1) hcol)
  have hadj : ∀ i j : Fin 3, G.Adj (a i) (a j) ↔ G.Adj (b i) (b j) := fun i j =>
    iff_of_eq (congrArg (fun f => (f i j).2) hcol)
  -- Case 1: v matches one of the triple coordinates
  by_cases hon : ∃ j : Fin 3, (p j).1
  · obtain ⟨j, hj⟩ := hon
    have hprof_eq : (fun l => (a j = a l, G.Adj (a j) (a l))) =
        (fun l => (b j = b l, G.Adj (b j) (b l))) := congrFun hcol j
    by_cases hpj : (fun l => (a j = a l, G.Adj (a j) (a l))) = p
    · have ha_set : {v : Fin n | (fun l => (v = a l, G.Adj v (a l))) = p} = {a j} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hv
          have hvj : (v = a j) = (p j).1 := congrArg (fun f => (f j).1) hv
          exact hvj.symm ▸ hj
        · rintro rfl; exact hpj
      have hb_set : {v : Fin n | (fun l => (v = b l, G.Adj v (b l))) = p} = {b j} := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
        constructor
        · intro hv
          have hvj : (v = b j) = (p j).1 := congrArg (fun f => (f j).1) hv
          exact hvj.symm ▸ hj
        · rintro rfl; exact hprof_eq.symm.trans hpj
      rw [ha_set, hb_set, Set.ncard_singleton, Set.ncard_singleton]
    · have ha_empty : {v : Fin n | (fun l => (v = a l, G.Adj v (a l))) = p} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        have hvj_eq : (v = a j) = (p j).1 := congrArg (fun f => (f j).1) hv
        have hvj : v = a j := hvj_eq.symm ▸ hj
        exact hpj (hvj ▸ hv)
      have hb_empty : {v : Fin n | (fun l => (v = b l, G.Adj v (b l))) = p} = ∅ := by
        ext v
        simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
        intro hv
        have hvj_eq : (v = b j) = (p j).1 := congrArg (fun f => (f j).1) hv
        have hvj : v = b j := hvj_eq.symm ▸ hj
        exact hpj (hprof_eq.trans (hvj ▸ hv))
      rw [ha_empty, hb_empty]
  · -- Case 2: v is distinct from all three coordinates
    simp only [not_exists] at hon
    have hcell_eq : ∀ t : Triple n,
        {v : Fin n | (fun l => (v = t l, G.Adj v (t l))) = p}.ncard =
          (OMA.P_mo_336798_R1_H2.cell G t
            (decide (p 0).2) (decide (p 1).2) (decide (p 2).2)).card := by
      intro t
      rw [OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter]
      congr 1
      ext v
      simp only [OMA.P_mo_336798_R1_H2.cell, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hv
        have h0 := congrFun hv 0
        have h1 := congrFun hv 1
        have h2 := congrFun hv 2
        have hne0 : v ≠ t 0 := fun h => hon 0 ((congrArg Prod.fst h0).symm ▸ h)
        have hne1 : v ≠ t 1 := fun h => hon 1 ((congrArg Prod.fst h1).symm ▸ h)
        have hne2 : v ≠ t 2 := fun h => hon 2 ((congrArg Prod.fst h2).symm ▸ h)
        refine ⟨hne0, hne1, hne2, ?_, ?_, ?_⟩
        · exact decide_eq_decide.mpr (iff_of_eq (congrArg Prod.snd h0))
        · exact decide_eq_decide.mpr (iff_of_eq (congrArg Prod.snd h1))
        · exact decide_eq_decide.mpr (iff_of_eq (congrArg Prod.snd h2))
      · rintro ⟨hne0, hne1, hne2, hd0, hd1, hd2⟩
        funext l
        fin_cases l
        · exact Prod.ext (propext ⟨fun h => (hne0 h).elim, fun h => (hon 0 h).elim⟩)
            (propext (by simpa [decide_eq_decide] using hd0))
        · exact Prod.ext (propext ⟨fun h => (hne1 h).elim, fun h => (hon 1 h).elim⟩)
            (propext (by simpa [decide_eq_decide] using hd1))
        · exact Prod.ext (propext ⟨fun h => (hne2 h).elim, fun h => (hon 2 h).elim⟩)
            (propext (by simpa [decide_eq_decide] using hd2))
    rw [hcell_eq a, hcell_eq b]
    -- Show unrestricted 1-, 2-, 3-common-neighbor counts agree for a and b
    have hdeg1 : ∀ i : Fin 3,
        (Finset.univ.filter fun v : Fin n => G.Adj v (a i)).card =
          (Finset.univ.filter fun v : Fin n => G.Adj v (b i)).card := by
      intro i
      rw [← OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter,
          ← OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter, hk (a i), hk (b i)]
    have hdeg2 : ∀ i j : Fin 3,
        (Finset.univ.filter fun v : Fin n => G.Adj v (a i) ∧ G.Adj v (a j)).card =
          (Finset.univ.filter fun v : Fin n => G.Adj v (b i) ∧ G.Adj v (b j)).card := by
      intro i j
      rw [← OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter,
          ← OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter]
      by_cases hij : a i = a j
      · have hbij : b i = b j := (heq i j).mp hij
        rw [hij, hbij]
        simp only [and_self, hk]
      · have hbij : b i ≠ b j := fun h => hij ((heq i j).mpr h)
        by_cases had : G.Adj (a i) (a j)
        · have hbad : G.Adj (b i) (b j) := (hadj i j).mp had
          rw [(hsrg (a i) (a j) hij).1 had, (hsrg (b i) (b j) hbij).1 hbad]
        · have hbad : ¬ G.Adj (b i) (b j) := fun h => had ((hadj i j).mpr h)
          rw [(hsrg (a i) (a j) hij).2 had, (hsrg (b i) (b j) hbij).2 hbad]
    have hdeg3 :
        (Finset.univ.filter fun v : Fin n => G.Adj v (a 0) ∧ G.Adj v (a 1) ∧ G.Adj v (a 2)).card =
          (Finset.univ.filter fun v : Fin n => G.Adj v (b 0) ∧ G.Adj v (b 1) ∧ G.Adj v (b 2)).card := by
      by_cases h01 : a 0 = a 1
      · have hb01 : b 0 = b 1 := (heq 0 1).mp h01
        have ha1 : (Finset.univ.filter fun v : Fin n => G.Adj v (a 0) ∧ G.Adj v (a 1) ∧ G.Adj v (a 2)) =
            (Finset.univ.filter fun v : Fin n => G.Adj v (a 1) ∧ G.Adj v (a 2)) := by
          ext v; simp [h01]
        have hb1 : (Finset.univ.filter fun v : Fin n => G.Adj v (b 0) ∧ G.Adj v (b 1) ∧ G.Adj v (b 2)) =
            (Finset.univ.filter fun v : Fin n => G.Adj v (b 1) ∧ G.Adj v (b 2)) := by
          ext v; simp [hb01]
        rw [ha1, hb1]; exact hdeg2 1 2
      · by_cases h12 : a 1 = a 2
        · have hb12 : b 1 = b 2 := (heq 1 2).mp h12
          have ha1 : (Finset.univ.filter fun v : Fin n => G.Adj v (a 0) ∧ G.Adj v (a 1) ∧ G.Adj v (a 2)) =
              (Finset.univ.filter fun v : Fin n => G.Adj v (a 0) ∧ G.Adj v (a 1)) := by
            ext v; simp [h12]
          have hb1 : (Finset.univ.filter fun v : Fin n => G.Adj v (b 0) ∧ G.Adj v (b 1) ∧ G.Adj v (b 2)) =
              (Finset.univ.filter fun v : Fin n => G.Adj v (b 0) ∧ G.Adj v (b 1)) := by
            ext v; simp [hb12]
          rw [ha1, hb1]; exact hdeg2 0 1
        · by_cases h02 : a 0 = a 2
          · have hb02 : b 0 = b 2 := (heq 0 2).mp h02
            have ha1 : (Finset.univ.filter fun v : Fin n => G.Adj v (a 0) ∧ G.Adj v (a 1) ∧ G.Adj v (a 2)) =
                (Finset.univ.filter fun v : Fin n => G.Adj v (a 0) ∧ G.Adj v (a 1)) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, h02]; tauto
            have hb1 : (Finset.univ.filter fun v : Fin n => G.Adj v (b 0) ∧ G.Adj v (b 1) ∧ G.Adj v (b 2)) =
                (Finset.univ.filter fun v : Fin n => G.Adj v (b 0) ∧ G.Adj v (b 1)) := by
              ext v; simp only [Finset.mem_filter, Finset.mem_univ, true_and, hb02]; tauto
            rw [ha1, hb1]; exact hdeg2 0 1
          · have hb01 : b 0 ≠ b 1 := fun h => h01 ((heq 0 1).mpr h)
            have hb12 : b 1 ≠ b 2 := fun h => h12 ((heq 1 2).mpr h)
            have hb02 : b 0 ≠ b 2 := fun h => h02 ((heq 0 2).mpr h)
            rw [← OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter,
                ← OMA.P_mo_336798_R1_H2.ncard_setOf_eq_card_filter]
            have ha3 := htri (a 0) (a 1) (a 2) h01 h12 h02
            have hb3 := htri (b 0) (b 1) (b 2) hb01 hb12 hb02
            by_cases e01 : G.Adj (a 0) (a 1) <;>
            by_cases e12 : G.Adj (a 1) (a 2) <;>
            by_cases e02 : G.Adj (a 0) (a 2)
            · rw [ha3.2.2.2 ⟨e01, e12, e02⟩,
                  hb3.2.2.2 ⟨(hadj 0 1).mp e01, (hadj 1 2).mp e12, (hadj 0 2).mp e02⟩]
            · rw [ha3.2.2.1 (Or.inl ⟨e01, e12, e02⟩),
                  hb3.2.2.1 (Or.inl ⟨(hadj 0 1).mp e01, (hadj 1 2).mp e12, fun h => e02 ((hadj 0 2).mpr h)⟩)]
            · rw [ha3.2.2.1 (Or.inr (Or.inl ⟨e01, e12, e02⟩)),
                  hb3.2.2.1 (Or.inr (Or.inl ⟨(hadj 0 1).mp e01, fun h => e12 ((hadj 1 2).mpr h), (hadj 0 2).mp e02⟩))]
            · rw [ha3.2.1 (Or.inl ⟨e01, e12, e02⟩),
                  hb3.2.1 (Or.inl ⟨(hadj 0 1).mp e01, fun h => e12 ((hadj 1 2).mpr h), fun h => e02 ((hadj 0 2).mpr h)⟩)]
            · rw [ha3.2.2.1 (Or.inr (Or.inr ⟨e01, e12, e02⟩)),
                  hb3.2.2.1 (Or.inr (Or.inr ⟨fun h => e01 ((hadj 0 1).mpr h), (hadj 1 2).mp e12, (hadj 0 2).mp e02⟩))]
            · rw [ha3.2.1 (Or.inr (Or.inl ⟨e01, e12, e02⟩)),
                  hb3.2.1 (Or.inr (Or.inl ⟨fun h => e01 ((hadj 0 1).mpr h), (hadj 1 2).mp e12, fun h => e02 ((hadj 0 2).mpr h)⟩))]
            · rw [ha3.2.1 (Or.inr (Or.inr ⟨e01, e12, e02⟩)),
                  hb3.2.1 (Or.inr (Or.inr ⟨fun h => e01 ((hadj 0 1).mpr h), fun h => e12 ((hadj 1 2).mpr h), (hadj 0 2).mp e02⟩))]
            · rw [ha3.1 ⟨e01, e12, e02⟩,
                  hb3.1 ⟨fun h => e01 ((hadj 0 1).mpr h), fun h => e12 ((hadj 1 2).mpr h), fun h => e02 ((hadj 0 2).mpr h)⟩]
    -- Now lift to off-triple counts via card_off_add_on and card_triple_filter_eq
    have hoff0 : (Finset.univ.filter fun v : Fin n => v ≠ a 0 ∧ v ≠ a 1 ∧ v ≠ a 2).card =
        (Finset.univ.filter fun v : Fin n => v ≠ b 0 ∧ v ≠ b 1 ∧ v ≠ b 2).card := by
      have ha0 := OMA.P_mo_336798_R1_H2.card_off_add_on a (fun _ => True)
      have hb0 := OMA.P_mo_336798_R1_H2.card_off_add_on b (fun _ => True)
      have hon0 := OMA.P_mo_336798_R1_H2.card_triple_filter_eq a b heq
        (fun _ => True) (fun _ => True) (fun _ => Iff.rfl)
      simp only [and_true] at ha0 hb0
      omega
    have hoff1 : ∀ i : Fin 3,
        (Finset.univ.filter fun v : Fin n => v ≠ a 0 ∧ v ≠ a 1 ∧ v ≠ a 2 ∧ decide (G.Adj v (a i)) = true).card =
          (Finset.univ.filter fun v : Fin n => v ≠ b 0 ∧ v ≠ b 1 ∧ v ≠ b 2 ∧ decide (G.Adj v (b i)) = true).card := by
      intro i
      simp only [decide_eq_true_eq]
      have ha1 := OMA.P_mo_336798_R1_H2.card_off_add_on a (fun v => G.Adj v (a i))
      have hb1 := OMA.P_mo_336798_R1_H2.card_off_add_on b (fun v => G.Adj v (b i))
      have hon1 := OMA.P_mo_336798_R1_H2.card_triple_filter_eq a b heq
        (fun v => G.Adj v (a i)) (fun v => G.Adj v (b i)) (fun l => hadj l i)
      have hd := hdeg1 i
      omega
    have hoff2 : ∀ i j : Fin 3,
        (Finset.univ.filter fun v : Fin n =>
          v ≠ a 0 ∧ v ≠ a 1 ∧ v ≠ a 2 ∧
          decide (G.Adj v (a i)) = true ∧ decide (G.Adj v (a j)) = true).card =
        (Finset.univ.filter fun v : Fin n =>
          v ≠ b 0 ∧ v ≠ b 1 ∧ v ≠ b 2 ∧
          decide (G.Adj v (b i)) = true ∧ decide (G.Adj v (b j)) = true).card := by
      intro i j
      simp only [decide_eq_true_eq]
      have ha2 := OMA.P_mo_336798_R1_H2.card_off_add_on a (fun v => G.Adj v (a i) ∧ G.Adj v (a j))
      have hb2 := OMA.P_mo_336798_R1_H2.card_off_add_on b (fun v => G.Adj v (b i) ∧ G.Adj v (b j))
      have hon2 := OMA.P_mo_336798_R1_H2.card_triple_filter_eq a b heq
        (fun v => G.Adj v (a i) ∧ G.Adj v (a j)) (fun v => G.Adj v (b i) ∧ G.Adj v (b j))
        (fun l => and_congr (hadj l i) (hadj l j))
      have hd := hdeg2 i j
      omega
    have httt : (OMA.P_mo_336798_R1_H2.cell G a true true true).card =
        (OMA.P_mo_336798_R1_H2.cell G b true true true).card := by
      have hconv : ∀ t : Triple n, OMA.P_mo_336798_R1_H2.cell G t true true true =
          Finset.univ.filter fun v : Fin n => G.Adj v (t 0) ∧ G.Adj v (t 1) ∧ G.Adj v (t 2) := by
        intro t
        ext v
        simp only [OMA.P_mo_336798_R1_H2.cell, Finset.mem_filter, Finset.mem_univ, true_and,
          decide_eq_true_eq]
        exact ⟨fun h => ⟨h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2⟩,
          fun h => ⟨G.ne_of_adj h.1, G.ne_of_adj h.2.1, G.ne_of_adj h.2.2, h.1, h.2.1, h.2.2⟩⟩
      rw [hconv a, hconv b]
      exact hdeg3
    -- Combine the 8 linear equations via solve_8_cells
    have h01 := (OMA.P_mo_336798_R1_H2.cell_split_2 G a true true).trans
      ((hoff2 0 1).trans (OMA.P_mo_336798_R1_H2.cell_split_2 G b true true).symm)
    have h02 := (OMA.P_mo_336798_R1_H2.cell_split_1 G a true true).trans
      ((hoff2 0 2).trans (OMA.P_mo_336798_R1_H2.cell_split_1 G b true true).symm)
    have h12 := (OMA.P_mo_336798_R1_H2.cell_split_0 G a true true).trans
      ((hoff2 1 2).trans (OMA.P_mo_336798_R1_H2.cell_split_0 G b true true).symm)
    have h0 := (OMA.P_mo_336798_R1_H2.sum_fix0 G a true).trans
      ((hoff1 0).trans (OMA.P_mo_336798_R1_H2.sum_fix0 G b true).symm)
    have h1 := (OMA.P_mo_336798_R1_H2.sum_fix1 G a true).trans
      ((hoff1 1).trans (OMA.P_mo_336798_R1_H2.sum_fix1 G b true).symm)
    have h2 := (OMA.P_mo_336798_R1_H2.sum_fix2 G a true).trans
      ((hoff1 2).trans (OMA.P_mo_336798_R1_H2.sum_fix2 G b true).symm)
    have hall := (OMA.P_mo_336798_R1_H2.sum_all_cells G a).trans
      (hoff0.trans (OMA.P_mo_336798_R1_H2.sum_all_cells G b).symm)
    obtain ⟨c1, c2, c3, c4, c5, c6, c7, c8⟩ :=
      OMA.P_mo_336798_R1_H2.solve_8_cells httt h01 h02 h12 h0 h1 h2 hall
    cases decide (p 0).2 <;> cases decide (p 1).2 <;> cases decide (p 2).2
    · exact c8
    · exact c7
    · exact c6
    · exact c5
    · exact c4
    · exact c3
    · exact c2
    · exact c1
