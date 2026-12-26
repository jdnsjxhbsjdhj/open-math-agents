import OMAStatements.S_mo_60456

namespace OMA.P_mo_60456

open OMA.S_mo_60456

section Helpers

lemma parseTree_yield_ne_nil {NT T : Type} (t : ParseTree NT T) : t.yield ≠ [] := by
  cases t with
  | leaf _ _ => simp [ParseTree.yield]
  | node _ l r =>
    simp only [ParseTree.yield, ne_eq, List.append_eq_nil_iff, not_and]
    intro hl
    exact (parseTree_yield_ne_nil l hl).elim

lemma parseTree_yield_pos {NT T : Type} (t : ParseTree NT T) : 1 ≤ t.yield.length := by
  have h := parseTree_yield_ne_nil t
  cases hw : t.yield with
  | nil => exact (h hw).elim
  | cons _ _ => simp

lemma treeProb_nonneg {NT T : Type} (G : CNF_SCFG NT T) (t : ParseTree NT T) :
    0 ≤ treeProb G t := by
  induction t with
  | leaf A a => exact G.lex_nonneg A a
  | node A l r ihl ihr =>
    exact mul_nonneg (mul_nonneg (G.bin_nonneg A l.root r.root) ihl) ihr

lemma finsetMax0_nonneg {α : Type*} (s : Finset α) (f : α → ℝ) :
    0 ≤ finsetMax0 s f := by
  unfold finsetMax0
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    rw [Finset.fold_cons]
    exact le_trans ih (le_max_right _ _)

lemma le_finsetMax0 {α : Type*} {s : Finset α} {f : α → ℝ} {a : α} (ha : a ∈ s) :
    f a ≤ finsetMax0 s f := by
  unfold finsetMax0
  induction s using Finset.cons_induction with
  | empty => simp at ha
  | cons b s hb ih =>
    rw [Finset.fold_cons]
    rcases Finset.mem_cons.mp ha with rfl | has
    · exact le_max_left _ _
    · exact le_trans (ih has) (le_max_right _ _)

lemma finsetMax0_le {α : Type*} {s : Finset α} {f : α → ℝ} {c : ℝ}
    (hc : 0 ≤ c) (hf : ∀ a ∈ s, f a ≤ c) :
    finsetMax0 s f ≤ c := by
  unfold finsetMax0
  induction s using Finset.cons_induction with
  | empty => simpa using hc
  | cons a s ha ih =>
    rw [Finset.fold_cons]
    exact max_le (hf a (Finset.mem_cons_self a s))
      (ih (fun b hb => hf b (Finset.mem_cons_of_mem hb)))

lemma finsetMax0_attained {α : Type*} {s : Finset α} {f : α → ℝ}
    (hne : s.Nonempty) (hnn : ∀ a ∈ s, 0 ≤ f a) :
    ∃ a ∈ s, f a = finsetMax0 s f := by
  unfold finsetMax0
  induction s using Finset.cons_induction with
  | empty => simp at hne
  | cons b s hb ih =>
    rw [Finset.fold_cons]
    by_cases hs : s.Nonempty
    · obtain ⟨a, has, haeq⟩ := ih hs (fun x hx => hnn x (Finset.mem_cons_of_mem hx))
      rcases le_total (f b) (s.fold max 0 f) with hle | hle
      · refine ⟨a, Finset.mem_cons_of_mem has, ?_⟩
        rw [max_eq_right hle, haeq]
      · refine ⟨b, Finset.mem_cons_self b s, ?_⟩
        rw [max_eq_left hle]
    · rw [Finset.not_nonempty_iff_eq_empty] at hs
      subst hs
      refine ⟨b, Finset.mem_cons_self b ∅, ?_⟩
      simp only [Finset.fold_empty]
      exact (max_eq_left (hnn b (Finset.mem_cons_self b ∅))).symm

lemma finsetMax0_le_sum {α : Type*} {s : Finset α} {f : α → ℝ}
    (hnn : ∀ a ∈ s, 0 ≤ f a) :
    finsetMax0 s f ≤ ∑ a ∈ s, f a := by
  apply finsetMax0_le (Finset.sum_nonneg hnn)
  intro a ha
  exact Finset.single_le_sum hnn ha

end Helpers

section Part1_Viterbi

lemma insideProb_nonneg {NT T : Type} [Fintype NT] (G : CNF_SCFG NT T) :
    ∀ n : ℕ, ∀ (w : List T), w.length = n → ∀ A : NT, 0 ≤ insideProb G A w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen A
    match w with
    | [] => unfold insideProb; exact le_rfl
    | [a] => unfold insideProb; exact G.lex_nonneg A a
    | a :: b :: rest =>
      rw [insideProb.eq_def]
      refine Finset.sum_nonneg (fun k _ => Finset.sum_nonneg (fun B _ => Finset.sum_nonneg (fun C _ => ?_)))
      have hk := Finset.mem_Ico.mp k.2
      have hlen1 : ((a :: b :: rest).take k.1).length < n := by
        rw [← hlen, List.length_take]; simp only [List.length_cons] at hk ⊢; omega
      have hlen2 : ((a :: b :: rest).drop k.1).length < n := by
        rw [← hlen, List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
      exact mul_nonneg
        (mul_nonneg (G.bin_nonneg A B C) (ih _ hlen1 _ rfl B))
        (ih _ hlen2 _ rfl C)

lemma viterbiProb_nonneg {NT T : Type} [Fintype NT] (G : CNF_SCFG NT T) (A : NT) (w : List T) :
    0 ≤ viterbiProb G A w := by
  match w with
  | [] => unfold viterbiProb; exact le_rfl
  | [a] => unfold viterbiProb; exact G.lex_nonneg A a
  | _ :: _ :: _ =>
    rw [viterbiProb.eq_def]
    exact finsetMax0_nonneg _ _

lemma treeProb_le_viterbiProb {NT T : Type} [Fintype NT] (G : CNF_SCFG NT T) :
    ∀ n : ℕ, ∀ (t : ParseTree NT T), t.yield.length = n →
      treeProb G t ≤ viterbiProb G t.root t.yield := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro t hlen
    cases t with
    | leaf A a =>
      simp only [ParseTree.root, ParseTree.yield, treeProb]
      unfold viterbiProb
      exact le_rfl
    | node A l r =>
      have hlpos := parseTree_yield_pos l
      have hrpos := parseTree_yield_pos r
      have hwlen : (l.yield ++ r.yield).length = l.yield.length + r.yield.length :=
        List.length_append
      have hge2 : 2 ≤ (l.yield ++ r.yield).length := by omega
      obtain ⟨a, b, rest, hw⟩ : ∃ a b rest, l.yield ++ r.yield = a :: b :: rest := by
        match h : l.yield ++ r.yield with
        | [] => rw [h] at hge2; simp at hge2
        | [_] => rw [h] at hge2; simp at hge2
        | x :: y :: zs => exact ⟨x, y, zs, rfl⟩
      simp only [ParseTree.root, ParseTree.yield, treeProb]
      rw [hw, viterbiProb.eq_def]
      let k : {x // x ∈ Finset.Ico 1 (a :: b :: rest).length} :=
        ⟨l.yield.length, Finset.mem_Ico.mpr ⟨hlpos, by rw [← hw, hwlen]; omega⟩⟩
      have htake : (a :: b :: rest).take k.1 = l.yield := by
        change (a :: b :: rest).take l.yield.length = l.yield
        rw [← hw]; exact List.take_left
      have hdrop : (a :: b :: rest).drop k.1 = r.yield := by
        change (a :: b :: rest).drop l.yield.length = r.yield
        rw [← hw]; exact List.drop_left
      have ihl := ih l.yield.length (by rw [← hlen, ParseTree.yield, hwlen]; omega) l rfl
      have ihr := ih r.yield.length (by rw [← hlen, ParseTree.yield, hwlen]; omega) r rfl
      have hmul : G.binProb A l.root r.root * treeProb G l * treeProb G r ≤
          G.binProb A l.root r.root * viterbiProb G l.root ((a :: b :: rest).take k.1) *
            viterbiProb G r.root ((a :: b :: rest).drop k.1) := by
        rw [htake, hdrop]
        exact mul_le_mul
          (mul_le_mul_of_nonneg_left ihl (G.bin_nonneg A l.root r.root))
          ihr (treeProb_nonneg G r)
          (mul_nonneg (G.bin_nonneg A l.root r.root) (viterbiProb_nonneg G l.root l.yield))
      refine le_trans hmul ?_
      refine le_trans (le_finsetMax0 (s := (Finset.univ : Finset (NT × NT)))
        (f := fun p : NT × NT => G.binProb A p.1 p.2 *
          viterbiProb G p.1 ((a :: b :: rest).take k.1) *
          viterbiProb G p.2 ((a :: b :: rest).drop k.1))
        (a := (l.root, r.root)) (Finset.mem_univ _)) ?_
      dsimp only
      exact le_finsetMax0 (s := (Finset.Ico 1 (a :: b :: rest).length).attach)
        (f := fun k => finsetMax0 (Finset.univ : Finset (NT × NT)) fun p =>
          G.binProb A p.1 p.2 * viterbiProb G p.1 ((a :: b :: rest).take k.1) *
            viterbiProb G p.2 ((a :: b :: rest).drop k.1))
        (a := k) (Finset.mem_attach _ k)

lemma viterbiProb_attained {NT T : Type} [Fintype NT] [Nonempty NT] (G : CNF_SCFG NT T) :
    ∀ n : ℕ, ∀ (w : List T), w.length = n → w ≠ [] → ∀ A : NT,
      ∃ t : ParseTree NT T, t.root = A ∧ t.yield = w ∧ treeProb G t = viterbiProb G A w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen hne A
    match w with
    | [] => exact (hne rfl).elim
    | [a] =>
      refine ⟨ParseTree.leaf A a, rfl, rfl, ?_⟩
      simp only [treeProb]
      unfold viterbiProb
      rfl
    | a :: b :: rest =>
      rw [viterbiProb.eq_def]
      have hIco_ne : ((Finset.Ico 1 (a :: b :: rest).length).attach).Nonempty := by
        refine ⟨⟨1, Finset.mem_Ico.mpr ⟨le_rfl, by simp⟩⟩, Finset.mem_attach _ _⟩
      have houter_nn : ∀ k ∈ (Finset.Ico 1 (a :: b :: rest).length).attach,
          0 ≤ finsetMax0 (Finset.univ : Finset (NT × NT)) (fun p =>
            G.binProb A p.1 p.2 * viterbiProb G p.1 ((a :: b :: rest).take k.1) *
              viterbiProb G p.2 ((a :: b :: rest).drop k.1)) :=
        fun k _ => finsetMax0_nonneg _ _
      obtain ⟨k, _, hkeq⟩ := finsetMax0_attained hIco_ne houter_nn
      have hNT_ne : (Finset.univ : Finset (NT × NT)).Nonempty :=
        let ⟨x⟩ := ‹Nonempty NT›; ⟨(x, x), Finset.mem_univ _⟩
      have hinner_nn : ∀ p ∈ (Finset.univ : Finset (NT × NT)),
          0 ≤ G.binProb A p.1 p.2 * viterbiProb G p.1 ((a :: b :: rest).take k.1) *
            viterbiProb G p.2 ((a :: b :: rest).drop k.1) := fun p _ =>
        mul_nonneg (mul_nonneg (G.bin_nonneg A p.1 p.2) (viterbiProb_nonneg G p.1 _))
          (viterbiProb_nonneg G p.2 _)
      obtain ⟨⟨B, C⟩, _, hpeq⟩ := finsetMax0_attained hNT_ne hinner_nn
      have hk := Finset.mem_Ico.mp k.2
      have hlen1 : ((a :: b :: rest).take k.1).length < n := by
        rw [← hlen, List.length_take]; simp only [List.length_cons] at hk ⊢; omega
      have hlen2 : ((a :: b :: rest).drop k.1).length < n := by
        rw [← hlen, List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
      have hne1 : (a :: b :: rest).take k.1 ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_take] at this
        simp only [List.length_cons, List.length_nil] at hk this
        omega
      have hne2 : (a :: b :: rest).drop k.1 ≠ [] := by
        intro h0
        have := congrArg List.length h0
        rw [List.length_drop] at this
        simp only [List.length_cons, List.length_nil] at hk this
        omega
      obtain ⟨tl, htlr, htly, htlp⟩ := ih _ hlen1 _ rfl hne1 B
      obtain ⟨tr, htrr, htry, htrp⟩ := ih _ hlen2 _ rfl hne2 C
      refine ⟨ParseTree.node A tl tr, rfl, ?_, ?_⟩
      · simp only [ParseTree.yield, htly, htry, List.take_append_drop]
      · simp only [treeProb, htlr, htrr, htlp, htrp]
        rw [hpeq, hkeq]

lemma viterbiProb_le_insideProb {NT T : Type} [Fintype NT] (G : CNF_SCFG NT T) :
    ∀ n : ℕ, ∀ (w : List T), w.length = n → ∀ A : NT,
      viterbiProb G A w ≤ insideProb G A w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen A
    match w with
    | [] => unfold viterbiProb insideProb; exact le_rfl
    | [a] => unfold viterbiProb insideProb; exact le_rfl
    | a :: b :: rest =>
      rw [viterbiProb.eq_def, insideProb.eq_def]
      refine le_trans (finsetMax0_le_sum (fun k _ => finsetMax0_nonneg _ _)) ?_
      refine Finset.sum_le_sum (fun k _ => ?_)
      have hk := Finset.mem_Ico.mp k.2
      have hlen1 : ((a :: b :: rest).take k.1).length < n := by
        rw [← hlen, List.length_take]; simp only [List.length_cons] at hk ⊢; omega
      have hlen2 : ((a :: b :: rest).drop k.1).length < n := by
        rw [← hlen, List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
      have hinner_nn : ∀ p ∈ (Finset.univ : Finset (NT × NT)),
          0 ≤ G.binProb A p.1 p.2 * viterbiProb G p.1 ((a :: b :: rest).take k.1) *
            viterbiProb G p.2 ((a :: b :: rest).drop k.1) := fun p _ =>
        mul_nonneg (mul_nonneg (G.bin_nonneg A p.1 p.2) (viterbiProb_nonneg G p.1 _))
          (viterbiProb_nonneg G p.2 _)
      refine le_trans (finsetMax0_le_sum hinner_nn) ?_
      rw [Fintype.sum_prod_type]
      refine Finset.sum_le_sum (fun B _ => Finset.sum_le_sum (fun C _ => ?_))
      exact mul_le_mul
        (mul_le_mul_of_nonneg_left (ih _ hlen1 _ rfl B) (G.bin_nonneg A B C))
        (ih _ hlen2 _ rfl C)
        (viterbiProb_nonneg G C _)
        (mul_nonneg (G.bin_nonneg A B C) (insideProb_nonneg G _ _ rfl B))

end Part1_Viterbi

section Part2_InsideExactness

lemma mem_allParseTrees_iff {NT T : Type} [Fintype NT] [DecidableEq NT] [DecidableEq T] :
    ∀ n : ℕ, ∀ (w : List T), w.length = n → ∀ (A : NT) (t : ParseTree NT T),
      t ∈ allParseTrees A w ↔ t.root = A ∧ t.yield = w := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen A t
    match w with
    | [] =>
      unfold allParseTrees
      simp only [Finset.notMem_empty, false_iff, not_and]
      intro _; exact parseTree_yield_ne_nil t
    | [a] =>
      unfold allParseTrees
      simp only [Finset.mem_singleton]
      constructor
      · rintro rfl; exact ⟨rfl, rfl⟩
      · rintro ⟨hr, hy⟩
        cases t with
        | leaf B b =>
          simp only [ParseTree.root, ParseTree.yield, List.cons.injEq, and_true] at hr hy
          rw [hr, hy]
        | node B l r =>
          have hl := parseTree_yield_pos l
          have hr' := parseTree_yield_pos r
          have hleny := congrArg List.length hy
          simp only [ParseTree.yield, List.length_append, List.length_cons, List.length_nil] at hleny
          omega
    | a :: b :: rest =>
      rw [allParseTrees.eq_def]
      simp only [Finset.mem_biUnion, Finset.mem_attach, true_and, Finset.mem_univ, Finset.mem_image]
      constructor
      · rintro ⟨k, ⟨B, C⟩, l, hl, r, hr, rfl⟩
        have hk := Finset.mem_Ico.mp k.2
        have hlen1 : ((a :: b :: rest).take k.1).length < n := by
          rw [← hlen, List.length_take]; simp only [List.length_cons] at hk ⊢; omega
        have hlen2 : ((a :: b :: rest).drop k.1).length < n := by
          rw [← hlen, List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
        have hl' := (ih _ hlen1 _ rfl B l).mp hl
        have hr' := (ih _ hlen2 _ rfl C r).mp hr
        refine ⟨rfl, ?_⟩
        simp only [ParseTree.yield, hl'.2, hr'.2, List.take_append_drop]
      · rintro ⟨hr, hy⟩
        cases t with
        | leaf B x =>
          have hleny := congrArg List.length hy
          simp only [ParseTree.yield, List.length_cons, List.length_nil] at hleny
          omega
        | node B l r =>
          simp only [ParseTree.root] at hr
          subst hr
          have hlpos := parseTree_yield_pos l
          have hrpos := parseTree_yield_pos r
          have hleny := congrArg List.length hy
          simp only [ParseTree.yield, List.length_append] at hleny
          let k : {x // x ∈ Finset.Ico 1 (a :: b :: rest).length} :=
            ⟨l.yield.length, Finset.mem_Ico.mpr ⟨hlpos, by omega⟩⟩
          have htake : (a :: b :: rest).take k.1 = l.yield := by
            change (a :: b :: rest).take l.yield.length = l.yield
            rw [← hy]; exact List.take_left
          have hdrop : (a :: b :: rest).drop k.1 = r.yield := by
            change (a :: b :: rest).drop l.yield.length = r.yield
            rw [← hy]; exact List.drop_left
          have hk := Finset.mem_Ico.mp k.2
          have hlen1 : ((a :: b :: rest).take k.1).length < n := by
            rw [← hlen, List.length_take]; simp only [List.length_cons] at hk ⊢; omega
          have hlen2 : ((a :: b :: rest).drop k.1).length < n := by
            rw [← hlen, List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
          refine ⟨k, (l.root, r.root), l, (ih _ hlen1 _ rfl l.root l).mpr ⟨rfl, htake.symm⟩,
            r, (ih _ hlen2 _ rfl r.root r).mpr ⟨rfl, hdrop.symm⟩, rfl⟩

lemma insideProb_eq_sum_allParseTrees {NT T : Type} [Fintype NT] [DecidableEq NT] [DecidableEq T]
    (G : CNF_SCFG NT T) :
    ∀ n : ℕ, ∀ (w : List T), w.length = n → ∀ A : NT,
      insideProb G A w = ∑ t ∈ allParseTrees A w, treeProb G t := by
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro w hlen A
    match w with
    | [] => unfold insideProb allParseTrees; simp
    | [a] => unfold insideProb allParseTrees; simp [treeProb]
    | a :: b :: rest =>
      rw [insideProb.eq_def, allParseTrees.eq_def]
      -- Pairwise disjointness at each biUnion level
      have hdisj_k : Set.PairwiseDisjoint
          ((Finset.Ico 1 (a :: b :: rest).length).attach :
            Set {x // x ∈ Finset.Ico 1 (a :: b :: rest).length})
          (fun k => (Finset.univ : Finset (NT × NT)).biUnion fun p =>
            (allParseTrees p.1 ((a :: b :: rest).take k.1)).biUnion fun l =>
              (allParseTrees p.2 ((a :: b :: rest).drop k.1)).image fun r =>
                ParseTree.node A l r) := by
        intro k₁ _ k₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_biUnion, Finset.mem_univ, true_and, Finset.mem_image] at ht1 ht2
        rcases ht1 with ⟨p₁, l₁, hl₁, r₁, _, rfl⟩
        rcases ht2 with ⟨p₂, l₂, hl₂, r₂, _, heq⟩
        have hl_eq : l₂ = l₁ := by cases heq; rfl
        subst hl_eq
        have h1 := ((mem_allParseTrees_iff _ _ rfl p₁.1 l₂).mp hl₁).2
        have h2 := ((mem_allParseTrees_iff _ _ rfl p₂.1 l₂).mp hl₂).2
        have hlen1 := congrArg List.length h1
        have hlen2 := congrArg List.length h2
        have hk1 := Finset.mem_Ico.mp k₁.2
        have hk2 := Finset.mem_Ico.mp k₂.2
        rw [List.length_take] at hlen1 hlen2
        apply hne; apply Subtype.ext; omega
      rw [Finset.sum_biUnion hdisj_k]
      refine Finset.sum_congr rfl (fun k _ => ?_)
      have hk := Finset.mem_Ico.mp k.2
      have hlen1 : ((a :: b :: rest).take k.1).length < n := by
        rw [← hlen, List.length_take]; simp only [List.length_cons] at hk ⊢; omega
      have hlen2 : ((a :: b :: rest).drop k.1).length < n := by
        rw [← hlen, List.length_drop]; simp only [List.length_cons] at hk ⊢; omega
      have hdisj_p : Set.PairwiseDisjoint ((Finset.univ : Finset (NT × NT)) : Set (NT × NT))
          (fun p => (allParseTrees p.1 ((a :: b :: rest).take k.1)).biUnion fun l =>
            (allParseTrees p.2 ((a :: b :: rest).drop k.1)).image fun r =>
              ParseTree.node A l r) := by
        intro p₁ _ p₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_biUnion, Finset.mem_image] at ht1 ht2
        rcases ht1 with ⟨l₁, hl₁, r₁, hr₁, rfl⟩
        rcases ht2 with ⟨l₂, hl₂, r₂, hr₂, heq⟩
        have hl_eq : l₂ = l₁ := by cases heq; rfl
        have hr_eq : r₂ = r₁ := by cases heq; rfl
        subst hl_eq; subst hr_eq
        have h1l := ((mem_allParseTrees_iff _ _ rfl p₁.1 l₂).mp hl₁).1
        have h2l := ((mem_allParseTrees_iff _ _ rfl p₂.1 l₂).mp hl₂).1
        have h1r := ((mem_allParseTrees_iff _ _ rfl p₁.2 r₂).mp hr₁).1
        have h2r := ((mem_allParseTrees_iff _ _ rfl p₂.2 r₂).mp hr₂).1
        exact hne (Prod.ext (h1l.symm.trans h2l) (h1r.symm.trans h2r))
      rw [Finset.sum_biUnion hdisj_p, Fintype.sum_prod_type]
      refine Finset.sum_congr rfl (fun B _ => Finset.sum_congr rfl (fun C _ => ?_))
      have hdisj_l : Set.PairwiseDisjoint
          ((allParseTrees B ((a :: b :: rest).take k.1)) : Set (ParseTree NT T))
          (fun l => (allParseTrees C ((a :: b :: rest).drop k.1)).image fun r =>
            ParseTree.node A l r) := by
        intro l₁ _ l₂ _ hne
        dsimp only [Function.onFun]
        rw [Finset.disjoint_left]
        intro t ht1 ht2
        simp only [Finset.mem_image] at ht1 ht2
        rcases ht1 with ⟨r₁, _, rfl⟩
        rcases ht2 with ⟨r₂, _, heq⟩
        exact hne (by cases heq; rfl)
      rw [Finset.sum_biUnion hdisj_l]
      have hinner : ∀ l ∈ allParseTrees B ((a :: b :: rest).take k.1),
          (∑ t ∈ (allParseTrees C ((a :: b :: rest).drop k.1)).image (fun r => ParseTree.node A l r),
            treeProb G t) =
          G.binProb A B C * treeProb G l *
            ∑ r ∈ allParseTrees C ((a :: b :: rest).drop k.1), treeProb G r := by
        intro l hl
        have hlr : l.root = B := ((mem_allParseTrees_iff _ _ rfl B l).mp hl).1
        rw [Finset.sum_image (fun r₁ _ r₂ _ heq => by cases heq; rfl)]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun r hr => ?_)
        have hrr : r.root = C := ((mem_allParseTrees_iff _ _ rfl C r).mp hr).1
        simp only [treeProb, hlr, hrr]
      rw [Finset.sum_congr rfl hinner, ← Finset.sum_mul, ← Finset.mul_sum]
      rw [ih _ hlen1 _ rfl B, ih _ hlen2 _ rfl C]

end Part2_InsideExactness

section Part3_TotalAndPrefixMass

private lemma lengthMass_zero {NT T : Type} [Fintype NT] [Fintype T]
    (G : CNF_SCFG NT T) (A : NT) : lengthMass G A 0 = 0 := by
  unfold lengthMass
  refine Finset.sum_eq_zero (fun w _ => ?_)
  have hnil : List.ofFn w = [] := by simp
  rw [hnil]; unfold insideProb; rfl

private lemma lengthMass_one {NT T : Type} [Fintype NT] [Fintype T]
    (G : CNF_SCFG NT T) (A : NT) : lengthMass G A 1 = ∑ a : T, G.lexProb A a := by
  unfold lengthMass
  refine Finset.sum_bij (fun (w : Fin 1 → T) _ => w 0)
    (fun _ _ => Finset.mem_univ _)
    (fun w₁ _ w₂ _ h => funext fun i => by fin_cases i; exact h)
    (fun a _ => ⟨fun _ => a, Finset.mem_univ _, rfl⟩)
    (fun w _ => ?_)
  have hof : List.ofFn w = [w 0] := by simp [List.ofFn_succ]
  rw [hof]; unfold insideProb; rfl

private lemma lengthMass_ge_two {NT T : Type} [Fintype NT] [Fintype T]
    (G : CNF_SCFG NT T) (A : NT) (n : ℕ) (hn : 2 ≤ n) :
    lengthMass G A n =
      ∑ k ∈ Finset.Ico 1 n, ∑ B : NT, ∑ C : NT,
        G.binProb A B C * lengthMass G B k * lengthMass G C (n - k) := by
  unfold lengthMass
  have hterm : ∀ w : Fin n → T,
      insideProb G A (List.ofFn w) =
        ∑ k ∈ Finset.Ico 1 n, ∑ B : NT, ∑ C : NT,
          G.binProb A B C * insideProb G B ((List.ofFn w).take k) *
            insideProb G C ((List.ofFn w).drop k) := by
    intro w
    have hlen : (List.ofFn w).length = n := List.length_ofFn
    obtain ⟨a, b, rest, hw⟩ : ∃ a b rest, List.ofFn w = a :: b :: rest := by
      match h : List.ofFn w with
      | [] => rw [h] at hlen; simp at hlen; omega
      | [_] => rw [h] at hlen; simp at hlen; omega
      | x :: y :: zs => exact ⟨x, y, zs, rfl⟩
    rw [hw, insideProb.eq_def]
    have hlen' : (a :: b :: rest).length = n := hw ▸ hlen
    rw [Finset.sum_attach (Finset.Ico 1 (a :: b :: rest).length)
      (fun k => ∑ B : NT, ∑ C : NT,
        G.binProb A B C * insideProb G B ((a :: b :: rest).take k) *
          insideProb G C ((a :: b :: rest).drop k))]
    rw [hlen']
  simp_rw [hterm]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun k hk => ?_)
  have hk' := Finset.mem_Ico.mp hk
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun B _ => ?_)
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl (fun C _ => ?_)
  -- Bijection (Fin n → T) ≃ (Fin k → T) × (Fin (n - k) → T)
  let splitFn : (Fin n → T) → (Fin k → T) × (Fin (n - k) → T) :=
    fun w => (fun i => w ⟨i.1, by omega⟩, fun j => w ⟨k + j.1, by omega⟩)
  let joinFn : (Fin k → T) × (Fin (n - k) → T) → (Fin n → T) :=
    fun p i => if hi : i.1 < k then p.1 ⟨i.1, hi⟩ else p.2 ⟨i.1 - k, by omega⟩
  have hbij : (∑ w : Fin n → T,
      G.binProb A B C * insideProb G B ((List.ofFn w).take k) *
        insideProb G C ((List.ofFn w).drop k)) =
      ∑ p : (Fin k → T) × (Fin (n - k) → T),
        G.binProb A B C * insideProb G B (List.ofFn p.1) * insideProb G C (List.ofFn p.2) := by
    refine Finset.sum_bij (fun w _ => splitFn w)
      (fun _ _ => Finset.mem_univ _)
      (fun w₁ _ w₂ _ h => funext fun i => by
        by_cases hi : i.1 < k
        · have h1 := congrFun (congrArg Prod.fst h) ⟨i.1, hi⟩
          simpa [splitFn] using h1
        · have h2 := congrFun (congrArg Prod.snd h) ⟨i.1 - k, by omega⟩
          have heq : (⟨k + (i.1 - k), by omega⟩ : Fin n) = i := Fin.ext (by dsimp; omega)
          simpa [splitFn, heq] using h2)
      (fun p _ => ⟨joinFn p, Finset.mem_univ _, by
        ext i
        · simp [splitFn, joinFn, i.2]
        · have hnot : ¬ (k + i.1 < k) := by omega
          simp [splitFn, joinFn, hnot]⟩)
      (fun w _ => by
        have htake : (List.ofFn w).take k = List.ofFn (splitFn w).1 := by
          apply List.ext_getElem
          · simp; omega
          · intro i h1 h2
            simp [splitFn]
        have hdrop : (List.ofFn w).drop k = List.ofFn (splitFn w).2 := by
          apply List.ext_getElem
          · simp
          · intro i h1 h2
            simp [splitFn]
        rw [htake, hdrop])
  rw [hbij, Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum, ← Finset.sum_mul, ← Finset.mul_sum]

lemma lengthMass_nonneg {NT T : Type} [Fintype NT] [Fintype T]
    (G : CNF_SCFG NT T) (A : NT) (n : ℕ) : 0 ≤ lengthMass G A n :=
  Finset.sum_nonneg (fun w _ => insideProb_nonneg G _ _ rfl A)

lemma totalMassUpTo_bounds {NT T : Type} [Fintype NT] [Fintype T]
    (G : CNF_SCFG NT T) (hsub : IsSubstochastic G) :
    ∀ (N : ℕ) (A : NT), 0 ≤ totalMassUpTo G A N ∧ totalMassUpTo G A N ≤ 1 := by
  intro N
  induction N with
  | zero =>
    intro A
    unfold totalMassUpTo
    simp
  | succ m ih =>
    intro A
    refine ⟨Finset.sum_nonneg (fun n _ => lengthMass_nonneg G A n), ?_⟩
    unfold totalMassUpTo
    have hsplit : Finset.Icc 1 (m + 1) = insert 1 (Finset.Icc 2 (m + 1)) := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp), lengthMass_one]
    have hge2 : ∑ n ∈ Finset.Icc 2 (m + 1), lengthMass G A n =
        ∑ B : NT, ∑ C : NT, G.binProb A B C *
          ∑ n ∈ Finset.Icc 2 (m + 1), ∑ k ∈ Finset.Ico 1 n,
            lengthMass G B k * lengthMass G C (n - k) := by
      have hterm : ∀ n ∈ Finset.Icc 2 (m + 1),
          lengthMass G A n = ∑ B : NT, ∑ C : NT, G.binProb A B C *
            ∑ k ∈ Finset.Ico 1 n, lengthMass G B k * lengthMass G C (n - k) := by
        intro n hn
        rw [lengthMass_ge_two G A n (Finset.mem_Icc.mp hn).1]
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun B _ => ?_)
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl (fun C _ => ?_)
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl (fun k _ => by ring)
      rw [Finset.sum_congr rfl hterm, Finset.sum_comm]
      refine Finset.sum_congr rfl (fun B _ => ?_)
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl (fun C _ => ?_)
      rw [← Finset.mul_sum]
    have hconv : ∀ B C : NT,
        (∑ n ∈ Finset.Icc 2 (m + 1), ∑ k ∈ Finset.Ico 1 n,
          lengthMass G B k * lengthMass G C (n - k)) ≤
        totalMassUpTo G B m * totalMassUpTo G C m := by
      intro B C
      have h1 : (∑ n ∈ Finset.Icc 2 (m + 1), ∑ k ∈ Finset.Ico 1 n,
          lengthMass G B k * lengthMass G C (n - k)) =
          ∑ p ∈ (Finset.Icc 2 (m + 1)).biUnion (fun n => (Finset.Ico 1 n).image (fun k => (k, n - k))),
            lengthMass G B p.1 * lengthMass G C p.2 := by
        have hdisj : Set.PairwiseDisjoint (Finset.Icc 2 (m + 1) : Set ℕ)
            (fun n => (Finset.Ico 1 n).image (fun k => (k, n - k))) := by
          intro n₁ _ n₂ _ hne
          dsimp only [Function.onFun]
          rw [Finset.disjoint_left]
          intro p hp1 hp2
          rcases Finset.mem_image.mp hp1 with ⟨k₁, hk₁, rfl⟩
          rcases Finset.mem_image.mp hp2 with ⟨k₂, hk₂, heq⟩
          have hk1 := Finset.mem_Ico.mp hk₁
          have hk2 := Finset.mem_Ico.mp hk₂
          have hfst : k₂ = k₁ := congrArg Prod.fst heq
          have hsnd : n₂ - k₂ = n₁ - k₁ := congrArg Prod.snd heq
          omega
        rw [Finset.sum_biUnion hdisj]
        refine Finset.sum_congr rfl (fun n _ => ?_)
        rw [Finset.sum_image (fun k₁ _ k₂ _ heq => congrArg Prod.fst heq)]
      have hsub_prod : (Finset.Icc 2 (m + 1)).biUnion (fun n => (Finset.Ico 1 n).image (fun k => (k, n - k))) ⊆
          Finset.Icc 1 m ×ˢ Finset.Icc 1 m := by
        intro p hp
        rcases Finset.mem_biUnion.mp hp with ⟨n, hn, hp'⟩
        rcases Finset.mem_image.mp hp' with ⟨k, hk, rfl⟩
        have hn' := Finset.mem_Icc.mp hn
        have hk' := Finset.mem_Ico.mp hk
        exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr ⟨hk'.1, by omega⟩,
          Finset.mem_Icc.mpr ⟨by omega, by omega⟩⟩
      rw [h1]
      calc ∑ p ∈ (Finset.Icc 2 (m + 1)).biUnion (fun n => (Finset.Ico 1 n).image (fun k => (k, n - k))),
            lengthMass G B p.1 * lengthMass G C p.2
          ≤ ∑ p ∈ Finset.Icc 1 m ×ˢ Finset.Icc 1 m, lengthMass G B p.1 * lengthMass G C p.2 :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_prod
              (fun p _ _ => mul_nonneg (lengthMass_nonneg G B p.1) (lengthMass_nonneg G C p.2))
        _ = totalMassUpTo G B m * totalMassUpTo G C m := by
            unfold totalMassUpTo
            rw [Finset.sum_product, Finset.sum_mul]
            refine Finset.sum_congr rfl (fun k _ => by dsimp only; exact (Finset.mul_sum _ _ _).symm)
    rw [hge2]
    have hbin_le : (∑ B : NT, ∑ C : NT, G.binProb A B C *
        ∑ n ∈ Finset.Icc 2 (m + 1), ∑ k ∈ Finset.Ico 1 n,
          lengthMass G B k * lengthMass G C (n - k)) ≤
        ∑ B : NT, ∑ C : NT, G.binProb A B C := by
      refine Finset.sum_le_sum (fun B _ => Finset.sum_le_sum (fun C _ => ?_))
      have hprod_le : totalMassUpTo G B m * totalMassUpTo G C m ≤ 1 := by
        have hB := ih B
        have hC := ih C
        nlinarith
      have hle1 : (∑ n ∈ Finset.Icc 2 (m + 1), ∑ k ∈ Finset.Ico 1 n,
          lengthMass G B k * lengthMass G C (n - k)) ≤ 1 := le_trans (hconv B C) hprod_le
      calc G.binProb A B C *
            (∑ n ∈ Finset.Icc 2 (m + 1), ∑ k ∈ Finset.Ico 1 n,
              lengthMass G B k * lengthMass G C (n - k))
          ≤ G.binProb A B C * 1 := mul_le_mul_of_nonneg_left hle1 (G.bin_nonneg A B C)
        _ = G.binProb A B C := mul_one _
    linarith [hsub A, hbin_le]

lemma insideProb_le_one {NT T : Type} [Fintype NT] [Fintype T]
    (G : CNF_SCFG NT T) (hsub : IsSubstochastic G) (A : NT) (w : List T) :
    insideProb G A w ≤ 1 := by
  cases hw : w with
  | nil => unfold insideProb; norm_num
  | cons a rest =>
    let n := (a :: rest).length
    have hn : 1 ≤ n := by simp [n]
    let wf : Fin n → T := fun i => (a :: rest)[i.1]
    have hof : List.ofFn wf = a :: rest := by
      apply List.ext_getElem
      · simp [n]
      · intro i h1 h2; simp [wf]
    have hle_len : insideProb G A (a :: rest) ≤ lengthMass G A n := by
      rw [← hof]
      exact Finset.single_le_sum (fun u _ => insideProb_nonneg G _ _ rfl A) (Finset.mem_univ wf)
    have hle_tot : lengthMass G A n ≤ totalMassUpTo G A n :=
      Finset.single_le_sum (fun m _ => lengthMass_nonneg G A m) (Finset.mem_Icc.mpr ⟨hn, le_rfl⟩)
    exact le_trans (le_trans hle_len hle_tot) (totalMassUpTo_bounds G hsub n A).2

lemma prefixProbUpTo_props {NT T : Type} [Fintype NT] [Fintype T] [DecidableEq T]
    (G : CNF_SCFG NT T) (hsub : IsSubstochastic G)
    (A : NT) (p : List T) (a : T) (N : ℕ) :
    0 ≤ prefixProbUpTo G A p N ∧
    prefixProbUpTo G A p N ≤ 1 ∧
    prefixProbUpTo G A (p ++ [a]) N ≤ prefixProbUpTo G A p N := by
  refine ⟨?_, ?_, ?_⟩
  · unfold prefixProbUpTo
    refine Finset.sum_nonneg (fun n _ => Finset.sum_nonneg (fun w _ => ?_))
    split_ifs
    · exact insideProb_nonneg G _ _ rfl A
    · exact le_rfl
  · refine le_trans ?_ (totalMassUpTo_bounds G hsub N A).2
    unfold prefixProbUpTo totalMassUpTo lengthMass
    refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun w _ => ?_))
    split_ifs
    · exact le_rfl
    · exact insideProb_nonneg G _ _ rfl A
  · unfold prefixProbUpTo
    refine Finset.sum_le_sum (fun n _ => Finset.sum_le_sum (fun w _ => ?_))
    by_cases hpa : p ++ [a] <+: List.ofFn w
    · have hp : p <+: List.ofFn w := List.IsPrefix.trans (List.prefix_append p [a]) hpa
      rw [if_pos hpa, if_pos hp]
    · rw [if_neg hpa]
      split_ifs
      · exact insideProb_nonneg G _ _ rfl A
      · exact le_rfl

end Part3_TotalAndPrefixMass

section Part4_MLE

lemma mle_log_likelihood_le {ι : Type} [Fintype ι] (c q : ι → ℝ)
    (hc : ∀ i, 0 ≤ c i) (hN : 0 < ∑ i : ι, c i)
    (hq : ∀ i, 0 ≤ q i) (hqsum : ∑ i : ι, q i ≤ 1) (hqpos : ∀ i, 0 < c i → 0 < q i) :
    ∑ i : ι, c i * Real.log (q i) ≤
      ∑ i : ι, c i * Real.log (c i / ∑ j : ι, c j) := by
  set N : ℝ := ∑ j : ι, c j
  have hterm : ∀ i : ι, c i * Real.log (q i) - c i * Real.log (c i / N) ≤ N * q i - c i := by
    intro i
    rcases eq_or_lt_of_le (hc i) with hc0 | hcpos
    · rw [← hc0]
      simp only [zero_mul, sub_zero]
      exact mul_nonneg (le_of_lt hN) (hq i)
    · have hqi : 0 < q i := hqpos i hcpos
      have hpi : 0 < c i / N := div_pos hcpos hN
      have hratio : 0 < q i / (c i / N) := div_pos hqi hpi
      have hlog := Real.log_le_sub_one_of_pos hratio
      rw [Real.log_div (ne_of_gt hqi) (ne_of_gt hpi)] at hlog
      have hmul := mul_le_mul_of_nonneg_left hlog (le_of_lt hcpos)
      have hrhs : c i * (q i / (c i / N) - 1) = N * q i - c i := by
        have hci_ne : c i ≠ 0 := ne_of_gt hcpos
        have hN_ne : N ≠ 0 := ne_of_gt hN
        field_simp [hci_ne, hN_ne]
      linarith
  have hsum : (∑ i : ι, (c i * Real.log (q i) - c i * Real.log (c i / N))) ≤
      ∑ i : ι, (N * q i - c i) := Finset.sum_le_sum (fun i _ => hterm i)
  rw [Finset.sum_sub_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hNq : N * ∑ i : ι, q i ≤ N := by
    calc N * ∑ i : ι, q i ≤ N * 1 := mul_le_mul_of_nonneg_left hqsum (le_of_lt hN)
      _ = N := mul_one N
  linarith

end Part4_MLE

end OMA.P_mo_60456

open OMA.S_mo_60456 OMA.P_mo_60456

theorem OMA.solution : type_of% @OMA.S_mo_60456.main :=
  ⟨fun _ _ _ _ _ G A w hne =>
     ⟨viterbiProb_nonneg G A w,
      insideProb_nonneg G _ w rfl A,
      fun t hr hy => by rw [← hr, ← hy]; exact treeProb_le_viterbiProb G _ t rfl,
      fun hNT => @viterbiProb_attained _ _ _ hNT G _ w rfl hne A,
      viterbiProb_le_insideProb G _ w rfl A⟩,
   fun _ _ _ _ _ G A w =>
     ⟨fun t => mem_allParseTrees_iff _ w rfl A t,
      insideProb_eq_sum_allParseTrees G _ w rfl A⟩,
   fun _ _ _ _ _ G hsub =>
     ⟨fun A N => totalMassUpTo_bounds G hsub N A,
      fun A w => insideProb_le_one G hsub A w,
      fun A p a N => prefixProbUpTo_props G hsub A p a N⟩,
   fun _ _ c q hc hN hq hqsum hqpos => mle_log_likelihood_le c q hc hN hq hqsum hqpos⟩
