import OMAStatements.S_mo_427685

open FirstOrder FirstOrder.Language OMA.S_mo_427685

namespace OMA.P427685

variable {L : FirstOrder.Language.{0, 0}} {M N I I' : Type} [L.Structure M] [L.Structure N] [LinearOrder I] [LinearOrder I']

theorem elem_of_skolem (h : Skolem L M) (S : L.Substructure M) : S.IsElementary := by
  refine S.isElementary_of_exists fun n φ x a ha => ?_
  obtain ⟨t, ht⟩ := h n φ
  exact ⟨⟨t.realize (fun i => (x i : M)), t.realize_mem (fun i => (x i : M)) fun i => (x i).2⟩, ht _ a ha⟩

/-- formulas with arbitrary index variables -/
theorem same_on {c : I → M} {d : I' → N} (h : SameType L c d) {α : Type} [LinearOrder α] (φ : L.Formula α)
    {g : α → I} {g' : α → I'} (hg : StrictMonoOn g φ.freeVarFinset) (hg' : StrictMonoOn g' φ.freeVarFinset) :
    φ.Realize (c ∘ g) ↔ φ.Realize (d ∘ g') := by
  classical
  let e := φ.freeVarFinset.orderIsoOfFin rfl
  let ψ : L.Formula (Fin φ.freeVarFinset.card) := BoundedFormula.restrictFreeVar φ fun x => e.symm x
  have h1 : ψ.Realize (c ∘ fun k => g (e k)) ↔ φ.Realize (c ∘ g) :=
    BoundedFormula.realize_restrictFreeVar (c ∘ g) (fun a => by simp)
  have h2 : ψ.Realize (d ∘ fun k => g' (e k)) ↔ φ.Realize (d ∘ g') :=
    BoundedFormula.realize_restrictFreeVar (d ∘ g') (fun a => by simp)
  rw [← h1, ← h2]
  refine h _ ψ _ _ ?_ ?_
  · intro a b hab
    exact hg (e a).2 (e b).2 (e.strictMono hab)
  · intro a b hab
    exact hg' (e a).2 (e b).2 (e.strictMono hab)

theorem same {c : I → M} {d : I' → N} (h : SameType L c d) (φ : L.Formula I) {f : I → I'} (hf : StrictMono f) :
    φ.Realize c ↔ φ.Realize (d ∘ f) :=
  same_on h φ (g := id) (strictMono_id.strictMonoOn _) (hf.strictMonoOn _)

theorem mem_hull {c : I → M} {J : Set I} {x : M} :
    x ∈ hull L c J ↔ ∃ t : L.Term I, (t.varFinset : Set I) ⊆ J ∧ t.realize c = x := by
  classical
  constructor
  · intro hx
    obtain ⟨t, rfl⟩ := Substructure.mem_closure_iff_exists_term.1 hx
    have hc : ∀ y : c '' J, ∃ i, i ∈ J ∧ c i = y := fun y => y.2
    choose f hf hf' using hc
    refine ⟨t.relabel f, ?_, ?_⟩
    · intro i hi
      have : ∀ t : L.Term (c '' J), ∀ i ∈ (t.relabel f).varFinset, i ∈ J := by
        intro t
        induction t with
        | var a =>
          intro i hi
          rw [Term.relabel, Term.varFinset, Finset.mem_singleton] at hi
          rw [hi]; exact hf a
        | func F ts ih =>
          intro i hi
          rw [Term.relabel, Term.varFinset, Finset.mem_biUnion] at hi
          obtain ⟨k, -, hk⟩ := hi
          exact ih k i hk
      exact this t i hi
    · rw [Term.realize_relabel]
      congr 1
      funext y
      exact hf' y
  · rintro ⟨t, ht, rfl⟩
    have : ∀ t : L.Term I, (∀ i ∈ t.varFinset, i ∈ J) → t.realize c ∈ hull L c J := by
      intro t
      induction t with
      | var a =>
        intro h
        exact Substructure.subset_closure ⟨a, h a (by rw [Term.varFinset, Finset.mem_singleton]), rfl⟩
      | func F ts ih =>
        intro h
        refine Substructure.fun_mem _ _ _ fun k => ih k fun i hi => h i ?_
        rw [Term.varFinset, Finset.mem_biUnion]
        exact ⟨k, Finset.mem_univ _, hi⟩
    exact this t ht

theorem mem_hull_univ {c : I → M} {x : M} : x ∈ hull L c Set.univ ↔ ∃ t : L.Term I, t.realize c = x := by
  rw [mem_hull]
  exact ⟨fun ⟨t, _, h⟩ => ⟨t, h⟩, fun ⟨t, h⟩ => ⟨t, Set.subset_univ _, h⟩⟩

theorem embed {c : I → M} (hM : Skolem L M) {d : I' → N} (h : SameType L c d) {f : I → I'} (hf : StrictMono f) :
    ∃ j : hull L c Set.univ ↪ₑ[L] N,
      (∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j x = d (f i)) ∧ Set.range j = hull L d (Set.range f) ∧
      ∀ j' : hull L c Set.univ ↪ₑ[L] N, (∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j' x = d (f i)) → j' = j := by
  classical
  have hx : ∀ x : hull L c Set.univ, ∃ t : L.Term I, t.realize c = x := fun x => mem_hull_univ.1 x.2
  choose T hT using hx
  let j : hull L c Set.univ ↪ₑ[L] N :=
    { toFun := fun x => (T x).realize (d ∘ f)
      map_formula' := by
        intro n φ x
        rw [← elem_of_skolem hM _ φ x]
        have h1 := same h (BoundedFormula.subst φ fun k => T (x k)) hf
        have h2 : (BoundedFormula.subst φ fun k => T (x k)).Realize c default ↔
            φ.Realize fun k => (T (x k)).realize c := BoundedFormula.realize_subst
        have h3 : (BoundedFormula.subst φ fun k => T (x k)).Realize (d ∘ f) default ↔
            φ.Realize fun k => (T (x k)).realize (d ∘ f) := BoundedFormula.realize_subst
        have h4 : (fun k => (T (x k)).realize c) = ((↑) : _ → M) ∘ x := by
          funext k; exact hT (x k)
        rw [h4] at h2
        exact (h3.symm.trans h1.symm).trans h2 }
  have hj : ∀ (x : hull L c Set.univ) (t : L.Term I), t.realize c = (x : M) → j x = t.realize (d ∘ f) := by
    intro x t ht
    have h1 := same h (Term.equal (T x) t) hf
    rw [Formula.realize_equal, Formula.realize_equal] at h1
    exact h1.1 ((hT x).trans ht.symm)
  have hj1 : ∀ (x : hull L c Set.univ) (i : I), (x : M) = c i → j x = d (f i) := fun x i hi => hj x (Term.var i) hi.symm
  refine ⟨j, hj1, ?_, ?_⟩
  · ext y
    constructor
    · rintro ⟨x, rfl⟩
      exact (T x).realize_mem _ fun i => Substructure.subset_closure ⟨f i, ⟨i, rfl⟩, rfl⟩
    · intro hy
      obtain ⟨t, ht, rfl⟩ := mem_hull.1 hy
      have hs : ∀ i ∈ t.varFinset, ∃ k, f k = i := fun i hi => ht hi
      have : ∀ t : L.Term I', (∀ i ∈ t.varFinset, ∃ k, f k = i) → ∃ s : L.Term I, s.realize (d ∘ f) = t.realize d := by
        intro t
        induction t with
        | var a =>
          intro h
          obtain ⟨k, hk⟩ := h a (by rw [Term.varFinset, Finset.mem_singleton])
          exact ⟨Term.var k, congrArg d hk⟩
        | func F ts ih =>
          intro h
          have h5 : ∀ k, ∃ s : L.Term I, s.realize (d ∘ f) = (ts k).realize d := fun k => ih k fun i hi => h i (by
            rw [Term.varFinset, Finset.mem_biUnion]
            exact ⟨k, Finset.mem_univ _, hi⟩)
          choose s hs using h5
          refine ⟨Term.func F s, ?_⟩
          rw [Term.realize_func, Term.realize_func]
          congr 1
          funext k; exact hs k
      obtain ⟨s, hs⟩ := this t hs
      exact ⟨⟨s.realize c, mem_hull_univ.2 ⟨s, rfl⟩⟩, by rw [hj _ s rfl, hs]⟩
  · intro j' hj'
    ext x
    let v : I → hull L c Set.univ := fun i => ⟨c i, mem_hull_univ.2 ⟨Term.var i, rfl⟩⟩
    have h1 : x = (T x).realize v := by
      apply Subtype.ext
      rw [← hT x]
      exact (HomClass.realize_term (hull L c Set.univ).subtype (t := T x) (v := v))
    have h2 : j' ∘ v = d ∘ f := by
      funext i; exact hj' (v i) i rfl
    calc j' x = j' ((T x).realize v) := by rw [← h1]
      _ = (T x).realize (j' ∘ v) := (HomClass.realize_term j').symm
      _ = j x := by rw [h2]; rfl

theorem no_skip [SuccOrder I] [NoMaxOrder I] {c : I → M} (h : Indisc L c) (hc : Function.Injective c) (J : Set I) (i : I) :
    c i ∈ hull L c J ↔ i ∈ J := by
  classical
  refine ⟨fun hi => ?_, fun hi => Substructure.subset_closure ⟨i, hi, rfl⟩⟩
  by_contra hn
  obtain ⟨t, ht, ht'⟩ := mem_hull.1 hi
  let α : I → I := fun x => if x ≤ i then x else Order.succ x
  let β : I → I := fun x => if x < i then x else Order.succ x
  have hα : StrictMono α := by
    intro x y hxy
    show (if x ≤ i then x else Order.succ x) < (if y ≤ i then y else Order.succ y)
    split_ifs with h1 h2 h2
    · exact hxy
    · exact hxy.trans (Order.lt_succ y)
    · exact absurd (hxy.le.trans h2) h1
    · exact Order.succ_lt_succ hxy
  have hβ : StrictMono β := by
    intro x y hxy
    show (if x < i then x else Order.succ x) < (if y < i then y else Order.succ y)
    split_ifs with h1 h2 h2
    · exact hxy
    · exact hxy.trans (Order.lt_succ y)
    · exact absurd (hxy.trans h2) h1
    · exact Order.succ_lt_succ hxy
  have h1 := same h (Term.equal t (Term.var i)) hα
  have h2 := same h (Term.equal t (Term.var i)) hβ
  rw [Formula.realize_equal, Formula.realize_equal] at h1 h2
  have h3 : t.realize (c ∘ α) = c (α i) := h1.1 ht'
  have h4 : t.realize (c ∘ β) = c (β i) := h2.1 ht'
  have h5 : ∀ s : L.Term I, (∀ k ∈ s.varFinset, k ∈ J) → s.realize (c ∘ α) = s.realize (c ∘ β) := by
    intro s
    induction s with
    | var a =>
      intro hs
      have ha : a ∈ J := hs a (by rw [Term.varFinset, Finset.mem_singleton])
      have hne : a ≠ i := fun h => hn (h ▸ ha)
      show c (if a ≤ i then a else Order.succ a) = c (if a < i then a else Order.succ a)
      simp only [le_iff_lt_or_eq, hne, or_false]
    | func F ts ih =>
      intro hs
      rw [Term.realize_func, Term.realize_func]
      congr 1
      funext k
      refine ih k fun i hi => hs i ?_
      rw [Term.varFinset, Finset.mem_biUnion]
      exact ⟨k, Finset.mem_univ _, hi⟩
  rw [h5 t ht, h4] at h3
  have h6 := hc h3
  have h7 : β i = Order.succ i := if_neg (lt_irrefl i)
  have h8 : α i = i := if_pos (le_refl i)
  rw [h7, h8] at h6
  exact (Order.lt_succ i).ne' h6

/-! ### stretching -/

theorem same_sentence {c : I → M} {d : I' → N} (h : SameType L c d) (σ : L.Sentence) : M ⊨ σ ↔ N ⊨ σ := by
  have h1 := h 0 (Formula.relabel Empty.elim σ) Fin.elim0 Fin.elim0 (fun a => a.elim0) (fun a => a.elim0)
  rw [Formula.realize_relabel, Formula.realize_relabel] at h1
  have e1 : ((c ∘ Fin.elim0) ∘ Empty.elim : Empty → M) = default := Subsingleton.elim _ _
  have e2 : ((d ∘ Fin.elim0) ∘ Empty.elim : Empty → N) = default := Subsingleton.elim _ _
  rw [e1, e2] at h1
  exact h1

theorem skolem_transfer (hM : Skolem L M) (h : ∀ σ : L.Sentence, M ⊨ σ → N ⊨ σ) : Skolem L N := by
  intro n φ
  obtain ⟨t, ht⟩ := hM n φ
  refine ⟨t, ?_⟩
  let t' : L.Term (Empty ⊕ Fin (n + 1)) := t.relabel (Sum.inr ∘ Fin.castSucc)
  let σ : L.Sentence :=
    ((φ.ex).imp ((t'.bdEqual (Term.var (Sum.inr (Fin.last n)))) ⊓ φ).ex).alls
  have key : ∀ (K : Type) [L.Structure K], K ⊨ σ ↔ ∀ xs : Fin n → K,
      (∃ a : K, φ.Realize default (Fin.snoc xs a : Fin (n + 1) → K)) →
        φ.Realize default (Fin.snoc xs (t.realize xs) : Fin (n + 1) → K) := by
    intro K _
    have h1 : K ⊨ σ ↔ ∀ xs : Fin n → K,
        ((φ.ex).imp ((t'.bdEqual (Term.var (Sum.inr (Fin.last n)))) ⊓ φ).ex).Realize default xs :=
      BoundedFormula.realize_alls
    rw [h1]
    refine forall_congr' fun xs => ?_
    rw [BoundedFormula.realize_imp, BoundedFormula.realize_ex, BoundedFormula.realize_ex]
    refine imp_congr Iff.rfl ?_
    have h2 : ∀ b : K, t'.realize (Sum.elim default (Fin.snoc xs b : Fin (n + 1) → K)) = t.realize xs := by
      intro b
      rw [Term.realize_relabel]
      congr 1
      funext k
      simp
    constructor
    · rintro ⟨b, hb⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, h2] at hb
      obtain ⟨hb1, hb2⟩ := hb
      have hb3 : t.realize xs = b := by rw [hb1]; simp
      rw [hb3]; exact hb2
    · intro hb
      refine ⟨t.realize xs, ?_⟩
      rw [BoundedFormula.realize_inf, BoundedFormula.realize_bdEqual, h2]
      exact ⟨by simp, hb⟩
  have h1 : M ⊨ σ := (key M).2 fun xs ⟨a, ha⟩ => ht xs a ha
  have h2 := (key N).1 (h σ h1)
  exact fun x a ha => h2 x ⟨a, ha⟩

theorem exists_mono [Infinite I] [Nonempty I] (s : Finset I') : ∃ g : I' → I, StrictMonoOn g s := by
  classical
  obtain ⟨u, hu⟩ := Infinite.exists_subset_card_eq I s.card
  let e : s ≃o Fin s.card := (s.orderIsoOfFin rfl).symm
  let e' : Fin s.card ≃o u := u.orderIsoOfFin hu
  refine ⟨fun x => if hx : x ∈ s then e' (e ⟨x, hx⟩) else Classical.arbitrary I, ?_⟩
  intro x hx y hy hxy
  have hx' : x ∈ s := hx
  have hy' : y ∈ s := hy
  show (if hx : x ∈ s then (e' (e ⟨x, hx⟩) : I) else _) < (if hx : y ∈ s then (e' (e ⟨y, hx⟩) : I) else _)
  rw [dif_pos hx', dif_pos hy']
  exact e'.strictMono (e.strictMono hxy)

theorem stretch [Nonempty M] [Infinite I] {c : I → M} (hM : Skolem L M) (hc : Indisc L c) (I' : Type) [LinearOrder I'] :
    ∃ (N : Type) (_ : L.Structure N) (d : I' → N),
      Skolem L N ∧ L.ElementarilyEquivalent M N ∧ Indisc L d ∧ SameType L c d := by
  classical
  haveI : Nonempty I := inferInstance
  let P : L.Formula I' → Prop := fun φ => ∃ s : Finset I', ∀ g : I' → I, StrictMonoOn g s → φ.Realize (c ∘ g)
  have hP : ∀ φ : L.Formula I', P φ ∨ P (Formula.not φ) := by
    intro φ
    obtain ⟨g, hg⟩ := exists_mono (I := I) φ.freeVarFinset
    by_cases h : φ.Realize (c ∘ g)
    · exact Or.inl ⟨φ.freeVarFinset, fun g' hg' => (same_on hc φ hg hg').1 h⟩
    · refine Or.inr ⟨φ.freeVarFinset, fun g' hg' => ?_⟩
      rw [Formula.realize_not]
      exact fun h' => h ((same_on hc φ hg hg').2 h')
  let T : L[[I']].Theory := {σ | P (Formula.equivSentence.symm σ)}
  have hT : T.IsSatisfiable := by
    rw [Theory.isSatisfiable_iff_isFinitelySatisfiable]
    intro T0 hT0
    have h1 : ∀ σ : L[[I']].Sentence, ∃ s : Finset I', σ ∈ T0 → ∀ g : I' → I, StrictMonoOn g s →
        (Formula.equivSentence.symm σ).Realize (c ∘ g) := by
      intro σ
      by_cases hσ : σ ∈ T0
      · obtain ⟨s, hs⟩ := hT0 hσ
        exact ⟨s, fun _ => hs⟩
      · exact ⟨∅, fun h => absurd h hσ⟩
    choose s hs using h1
    obtain ⟨g, hg⟩ := exists_mono (I := I) (T0.biUnion s)
    letI := constantsOn.structure (c ∘ g)
    haveI : M ⊨ (T0 : L[[I']].Theory) := by
      refine ⟨fun σ hσ => ?_⟩
      have h2 := hs σ hσ g (hg.mono fun x hx => Finset.mem_coe.2 (Finset.mem_biUnion.2 ⟨σ, hσ, hx⟩))
      exact (Formula.realize_equivSentence_symm M σ (c ∘ g)).1 h2
    exact Theory.Model.isSatisfiable M
  obtain ⟨N⟩ := hT
  letI : L.Structure N := (L.lhomWithConstants I').reduct N
  let d : I' → N := fun i => (L.con i : N)
  have hd : ∀ φ : L.Formula I', P φ → φ.Realize d := by
    intro φ hφ
    have h1 : Formula.equivSentence φ ∈ T := by
      show P (Formula.equivSentence.symm (Formula.equivSentence φ))
      rwa [Equiv.symm_apply_apply]
    have h2 : (N : Type) ⊨ Formula.equivSentence φ := N.is_model.realize_of_mem _ h1
    exact (Formula.realize_equivSentence N φ).1 h2
  have hS : SameType L c d := by
    intro n φ a b ha hb
    have h1 : ∀ g : I' → I, StrictMonoOn g (Finset.univ.image b) →
        ((φ.relabel b).Realize (c ∘ g) ↔ φ.Realize (c ∘ a)) := by
      intro g hg
      rw [Formula.realize_relabel]
      refine hc n φ (g ∘ b) a ?_ ha
      intro x y hxy
      exact hg (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (hb hxy)
    have h2 : (φ.relabel b).Realize d ↔ φ.Realize (d ∘ b) := Formula.realize_relabel
    rw [← h2]
    constructor
    · intro h
      exact hd _ ⟨_, fun g hg => (h1 g hg).2 h⟩
    · intro h
      by_contra hn
      have h3 := hd (Formula.not (φ.relabel b)) ⟨_, fun g hg => by
        rw [Formula.realize_not]
        exact fun h' => hn ((h1 g hg).1 h')⟩
      rw [Formula.realize_not] at h3
      exact h3 h
  refine ⟨N, inferInstance, d, skolem_transfer hM fun σ => (same_sentence hS σ).1, ?_, ?_, hS⟩
  · exact elementarilyEquivalent_iff.2 fun σ => same_sentence hS σ
  · intro n φ a b ha hb
    obtain ⟨g, hg⟩ := exists_mono (I := I) (Finset.univ.image a)
    have h1 : StrictMono (g ∘ a) := by
      intro x y hxy
      exact hg (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _)))
        (Finset.mem_coe.2 (Finset.mem_image_of_mem _ (Finset.mem_univ _))) (ha hxy)
    exact (hS n φ _ a h1 ha).symm.trans (hS n φ _ b h1 hb)

theorem shift (hM : Skolem L M) {e : ℕ → M} (he : Function.Injective e) (h : Indisc L e) :
    ∃ j : hull L e Set.univ ↪ₑ[L] hull L e Set.univ,
      (∀ (x : hull L e Set.univ) (n : ℕ), (x : M) = e n → (j x : M) = e (n + 1)) ∧
      (∀ x : hull L e Set.univ, (x : M) ∈ hull L e {n | 1 ≤ n} ↔ x ∈ Set.range j) ∧ e 0 ∉ hull L e {n | 1 ≤ n} := by
  obtain ⟨j, h1, h2, -⟩ := embed hM h (f := fun n => n + 1) (fun a b hab => Nat.succ_lt_succ hab)
  have hr : Set.range (fun n : ℕ => n + 1) = {n | 1 ≤ n} := by
    ext n
    constructor
    · rintro ⟨m, rfl⟩; exact Nat.succ_le_succ (Nat.zero_le m)
    · intro hn; exact ⟨n - 1, Nat.sub_add_cancel hn⟩
  rw [hr] at h2
  have h3 : ∀ x, j x ∈ hull L e Set.univ := by
    intro x
    have : j x ∈ (hull L e {n | 1 ≤ n} : Set M) := h2 ▸ ⟨x, rfl⟩
    exact Substructure.closure_mono (Set.image_mono (Set.subset_univ _)) this
  refine ⟨⟨fun x => ⟨j x, h3 x⟩, ?_⟩, h1, ?_, ?_⟩
  · intro n φ x
    rw [← elem_of_skolem hM _ φ]
    exact j.map_formula φ x
  · intro x
    have h4 : (x : M) ∈ hull L e {n | 1 ≤ n} ↔ (x : M) ∈ Set.range j := by rw [h2]; rfl
    rw [h4]
    constructor
    · rintro ⟨y, hy⟩; exact ⟨y, Subtype.ext hy⟩
    · rintro ⟨y, hy⟩; exact ⟨y, congrArg Subtype.val hy⟩
  · rw [no_skip h he]
    exact Nat.not_succ_le_zero 0

end OMA.P427685

open OMA.P427685 in
theorem OMA.solution : type_of% @OMA.S_mo_427685.main := by
  intro L M _ _ I _ c hM hc
  refine ⟨fun J => elem_of_skolem hM _, ?_, ?_, ?_, ?_⟩
  · intro N _ I' _ d _ h f hf
    exact embed hM h hf
  · intro _ I' _
    exact stretch hM hc I'
  · intro _ _ hi J i
    exact no_skip hc hi J i
  · intro e he h
    exact shift hM he h
