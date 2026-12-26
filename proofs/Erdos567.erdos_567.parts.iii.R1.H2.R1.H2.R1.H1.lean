import OMAReductions.R_Erdos567_erdos_567_parts_iii_R1_H2_R1_H2_R1

/-! Remove high-degree host vertices using the common-neighbor bound,
then embed in reverse degeneracy order. -/

open SimpleGraph Finset
open scoped Classical
open OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1

private theorem fewLarge {V : Type} [Fintype V] (C : SimpleGraph V)
    (hr : ¬ ∃ v : Fin 4 → V, Function.Injective v ∧ C.Adj (v 0) (v 1) ∧
      C.Adj (v 1) (v 2) ∧ C.Adj (v 2) (v 3) ∧ C.Adj (v 3) (v 0))
    (d : ℕ) (hd : Fintype.card V < d*d) :
    (univ.filter (fun x => 2*d < (univ.filter (C.Adj x)).card)).card < d := by
  classical
  let A := fun x => univ.filter (C.Adj x)
  have common (x y : V) (h : x ≠ y) : (A x ∩ A y).card ≤ 1 := by
    apply card_le_one.mpr
    intro a ha b hb
    simp only [A,mem_inter,mem_filter,mem_univ,true_and] at ha hb
    by_contra hab
    apply hr
    refine ⟨![x,a,y,b],?_,ha.1,ha.2.symm,hb.2,hb.1.symm⟩
    intro i j e
    fin_cases i <;> fin_cases j <;> try rfl
    all_goals simp at e
    all_goals exact False.elim (by
      have := ha.1.ne
      have h₂ := ha.2.ne
      have h₃ := hb.1.ne
      have h₄ := hb.2.ne
      grind)
  by_contra! h
  obtain ⟨T,ht,he⟩ := exists_subset_card_eq h
  let R := fun x => A x \ (T.erase x).biUnion A
  have big (x : V) (hx : x ∈ T) : d ≤ (R x).card := by
    have small : (A x ∩ (T.erase x).biUnion A).card ≤ d := by
      rw [inter_biUnion]
      refine card_biUnion_le.trans ?_
      calc
        _ ≤ ∑ _y ∈ T.erase x, 1 := sum_le_sum fun y hy =>
          common x y (mem_erase.mp hy).1.symm
        _ ≤ d := by simpa [he] using (card_le_card (erase_subset x T)).trans he.le
    have hl : 2*d < (A x).card := (mem_filter.mp (ht hx)).2
    have eq := card_sdiff_add_card_inter (A x) ((T.erase x).biUnion A)
    unfold R
    omega
  have dis : (T : Set V).PairwiseDisjoint R := by
    intro x hx y hy hxy
    apply Finset.disjoint_left.mpr
    intro z hz hw
    exact (mem_sdiff.mp hz).2 (mem_biUnion.mpr
      ⟨y,mem_erase.mpr ⟨Ne.symm hxy,hy⟩,(mem_sdiff.mp hw).1⟩)
  apply hd.not_ge
  calc
    d*d = ∑ _x ∈ T, d := by simp [he]
    _ ≤ ∑ x ∈ T, (R x).card := sum_le_sum big
    _ = (T.biUnion R).card := (card_biUnion dis).symm
    _ ≤ _ := card_le_univ _

private theorem sparseVertex {n : ℕ} (H : SimpleGraph (Fin n))
    (S : Finset (Fin n)) (hs : S.Nonempty) :
    ∃ u ∈ S, (S.filter (H.Adj u)).card * (S.filter (H.Adj u)).card ≤
      2 * (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card := by
  classical
  let A := fun x => S.filter (H.Adj x)
  obtain ⟨u,hu,hmin⟩ := exists_min_image S (fun x => (A x).card) hs
  refine ⟨u,hu,?_⟩
  let E := univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)
  have hi : (S.sigma A).card ≤ (E ∪ E.image Prod.swap).card := by
    apply card_le_card_of_injOn (fun p => (p.1,p.2))
    · rintro ⟨x,y⟩ hp
      have h : H.Adj x y := (mem_filter.mp (mem_sigma.mp hp).2).2
      rcases lt_trichotomy x y with hl|eq|hg
      · exact mem_union_left _ (by simp [E,hl,h])
      · exact False.elim (h.ne eq)
      · exact mem_union_right _ (mem_image.mpr ⟨(y,x),by simp [E,hg,h.symm],rfl⟩)
    · rintro ⟨x,y⟩ _ ⟨z,w⟩ _ e
      simp at e
      obtain ⟨rfl,rfl⟩ := e
      rfl
  calc
    _ ≤ S.card * (A u).card := Nat.mul_le_mul_right _ (card_filter_le _ _)
    _ = ∑ _x ∈ S, (A u).card := by simp
    _ ≤ ∑ x ∈ S, (A x).card := sum_le_sum hmin
    _ = (S.sigma A).card := (card_sigma S A).symm
    _ ≤ _ := hi.trans ((card_union_le _ _).trans (by
      change E.card + _ ≤ 2 * E.card
      have := card_image_le (s := E) (f := Prod.swap)
      omega))

theorem OMA.solution : OMA.R_Erdos567_erdos_567_parts_iii_R1_H2_R1_H2_R1.H1 := by
  classical
  refine ⟨512,by decide,?_⟩
  intro n H hH V inst C hbudget hr
  by_cases hn : n = 0
  · subst n
    exact ⟨Fin.elim0,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  let m := (univ.filter (fun p : Fin n × Fin n => p.1 < p.2 ∧ H.Adj p.1 p.2)).card
  let N := Fintype.card V
  change 512*m ≤ N at hbudget
  have hnm : n ≤ 2*m := vertices_twice H hH
  have hN : 512 ≤ N := by omega
  obtain ⟨v₀⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card V from by omega)
  let d := N.sqrt + 1
  let L := univ.filter (fun x => 2*d < (univ.filter (C.Adj x)).card)
  have hL : L.card < d := fewLarge C hr d (Nat.lt_succ_sqrt N)
  have cost (b : ℕ) (hb : b*b ≤ 2*m) : n + b*(2*d) + L.card < N := by
    have h₁ : 16*b ≤ N.sqrt := by
      apply Nat.le_sqrt.mpr
      nlinarith
    have h₂ : 16 ≤ N.sqrt := Nat.le_sqrt.mpr (by omega)
    have h₃ := Nat.sqrt_le N
    unfold d at *
    nlinarith [Nat.mul_le_mul_right N.sqrt h₁, Nat.mul_le_mul_right N.sqrt h₂]
  have allS (S : Finset (Fin n)) : ∃ g : Fin n → V, Set.InjOn g S ∧
      (∀ v ∈ S, g v ∉ L) ∧ ∀ u ∈ S, ∀ v ∈ S, H.Adj u v → ¬ C.Adj (g u) (g v) := by
    induction S using Finset.strongInduction with
    | H S ih =>
      by_cases hs : S.Nonempty
      · obtain ⟨u,hu,hl⟩ := sparseVertex H S hs
        let U := S.erase u
        obtain ⟨g,hgi,hgood,hgp⟩ := ih U (erase_ssubset hu)
        let B := U.filter (H.Adj u)
        have hB : B.card ≤ (S.filter (H.Adj u)).card :=
          card_le_card (filter_subset_filter _ (erase_subset _ _))
        have hsmall := cost B.card ((Nat.mul_le_mul hB hB).trans hl)
        let F := U.image g ∪ B.biUnion (fun v => univ.filter (C.Adj (g v)))
        have hF : (F ∪ L).card < N := by
          have hcard1 : (U.image g).card ≤ n := card_image_le.trans (by simpa using U.card_le_univ)
          have hcard2 : (B.biUnion (fun v => univ.filter (C.Adj (g v)))).card ≤ B.card * (2*d) := by
            refine card_biUnion_le.trans ?_
            rw [← smul_eq_mul, ← sum_const]
            apply sum_le_sum
            intro v hv
            exact le_of_not_gt fun h => hgood v (mem_filter.mp hv).1
              (mem_filter.mpr ⟨mem_univ _,h⟩)
          exact lt_of_le_of_lt (card_union_le F L) (Nat.lt_of_le_of_lt
            (Nat.add_le_add ((card_union_le _ _).trans (Nat.add_le_add hcard1 hcard2)) le_rfl) hsmall)
        obtain ⟨x,hx,hxl⟩ : ∃ x : V, x ∉ F ∧ x ∉ L := by
          by_contra! bad
          have hf : F ∪ L = univ := eq_univ_of_forall fun x =>
            mem_union.mpr (or_iff_not_imp_left.mpr (bad x))
          simp [hf,N] at hF
        have hU (v : Fin n) (hv : v ∈ S) (hvu : v ≠ u) : v ∈ U := Finset.mem_erase.mpr ⟨hvu,hv⟩
        have hx1 (v : Fin n) (hv : v ∈ U) : x ≠ g v := by
          intro heq; apply hx
          exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨v,hv,heq.symm⟩)
        have hx2 (v : Fin n) (hv : v ∈ U) (ha : H.Adj u v) : ¬ C.Adj (g v) x := by
          intro hc; apply hx
          exact Finset.mem_union_right _ (Finset.mem_biUnion.mpr ⟨v,Finset.mem_filter.mpr ⟨hv,ha⟩,by simp [hc]⟩)
        let g' : Fin n → V := fun v => if v=u then x else g v
        refine ⟨g', ?_, ?_, ?_⟩
        · intro a ha b hb eq
          change a ∈ S at ha
          change b ∈ S at hb
          by_cases h₁ : a=u <;> by_cases h₂ : b=u
          · exact h₁.trans h₂.symm
          · exact False.elim (hx1 b (hU b hb h₂) (by simpa [g',h₁,h₂] using eq))
          · exact False.elim (hx1 a (hU a ha h₁) (by simpa [g',h₁,h₂] using eq.symm))
          · exact hgi (hU a ha h₁) (hU b hb h₂) (by simpa [g',h₁,h₂] using eq)
        · intro a ha
          by_cases e : a = u
          · simpa [g',e] using hxl
          · simpa [g',e] using hgood a (hU a ha e)
        · intro a ha b hb hab
          by_cases h₁ : a=u <;> by_cases h₂ : b=u
          · subst a; subst b; exact False.elim (H.irrefl hab)
          · subst a
            simpa [g',h₂,C.adj_comm] using hx2 b (hU b hb h₂) hab
          · subst b
            simpa [g',h₁] using hx2 a (hU a ha h₁) hab.symm
          · simpa [g',h₁,h₂] using hgp a (hU a ha h₁) b (hU b hb h₂) hab
      · rw [not_nonempty_iff_eq_empty.mp hs]
        exact ⟨fun _ => v₀,by simp,by simp,by simp⟩
  obtain ⟨g,hi,_,hp⟩ := allS univ
  exact ⟨g,fun a b e => hi (mem_univ a) (mem_univ b) e,
    fun a b => hp a (mem_univ a) b (mem_univ b)⟩
