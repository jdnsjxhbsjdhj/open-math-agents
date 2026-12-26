import OMAStatements.S_mo_361513
open OMA.S_mo_361513
noncomputable section
open scoped Classical
variable {Y : Type} [TopologicalSpace Y] (y : Y) {l m n : ℕ}

private lemma hit (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (i : Fin m) :
    plug e t s (e i) = s i := by
  have h : ∃ k, e k = e i := ⟨i,rfl⟩
  unfold plug
  rw [dif_pos h, e.injective h.choose_spec]

private lemma miss (e : Fin m ↪ Fin n) (t : Box n) (s : Box m) (j : Fin n)
    (h : ¬ ∃ k, e k = j) : plug e t s j = t j := by
  unfold plug
  rw [dif_neg h]

private lemma cont {Z : Type} [TopologicalSpace Z] (e : Fin m ↪ Fin n)
    {t : Z → Box n} {s : Z → Box m} (ht : Continuous t) (hs : Continuous s) :
    Continuous (fun z => plug e (t z) (s z)) := by
  apply continuous_pi
  intro j
  by_cases h : ∃ k, e k = j
  · obtain ⟨i,rfl⟩ := h
    simp only [hit]
    exact (continuous_apply i).comp hs
  · simp only [miss e _ _ j h]
    exact (continuous_apply j).comp ht

private def cut (e : Fin m ↪ Fin n) (x : Pair y n) : Loops y m :=
  ⟨⟨fun s => x.2.val (plug e x.1 s), x.2.val.continuous.comp
    (cont e (t := fun _ => x.1) (s := id) continuous_const continuous_id)⟩, by
    rintro t ⟨i,hi⟩
    exact x.2.property _ ⟨e i, by rw [hit]; exact hi⟩⟩

private def part (e : Fin m ↪ Fin n) (x : Pair y n) : Pair y m :=
  (x.1 ∘ e, cut y e x)

private lemma cpart (e : Fin m ↪ Fin n) : Continuous (part y e) := by
  apply Continuous.prodMk
  · exact continuous_pi fun i => (continuous_apply (e i)).comp continuous_fst
  · apply Continuous.subtype_mk
    apply ContinuousMap.continuous_of_continuous_uncurry
    change Continuous (fun z : Pair y n × Box m => z.1.2.val (plug e z.1.1 z.2))
    exact (continuous_subtype_val.comp (continuous_snd.comp continuous_fst)).eval
      (cont e (continuous_fst.comp continuous_fst) continuous_snd)

private lemma inside (e : Fin m ↪ Fin n) (x : Pair y n) (h : wedge y x) :
    wedge y (part y e x) := by
  rcases h with ⟨j,hj⟩ | h
  · by_cases hh : ∃ k, e k = j
    · obtain ⟨i,rfl⟩ := hh
      exact Or.inl ⟨i,hj⟩
    · right
      intro s
      exact x.2.property (plug e x.1 s) ⟨j, by rw [miss e _ _ j hh]; exact hj⟩
  · exact Or.inr fun s => h (plug e x.1 s)

private def diag : Diagram y := fun _ _ e =>
  ⟨Quot.map (part y e) (fun x z h => ⟨inside y e x h.1, inside y e z h.2⟩),
   continuous_quot_map _ (cpart y e)⟩

private lemma collapse (x : Pair y n) (hx : wedge y x) : x.2.val x.1 = y :=
  hx.elim (x.2.property x.1) (fun h => h x.1)

private def aug (n : ℕ) : C(Level y n,Y) :=
  ⟨Quot.lift (fun x : Pair y n => x.2.val x.1)
    (fun x z h => (collapse y x h.1).trans (collapse y z h.2).symm),
    continuous_quot_lift _ ((continuous_subtype_val.comp continuous_snd).eval continuous_fst)⟩

private lemma act (e : Fin m ↪ Fin n) (x : Level y n) :
    aug y m (diag y m n e x) = aug y n x := by
  induction x using Quot.ind with
  | _ z =>
    change z.2.val (plug e z.1 (z.1 ∘ e)) = z.2.val z.1
    congr 1
    funext j
    by_cases h : ∃ k, e k = j
    · obtain ⟨k,rfl⟩ := h
      exact hit e _ _ k
    · exact miss e _ _ j h

private lemma combine (e : Fin l ↪ Fin m) (a : Fin m ↪ Fin n) (t : Box n) (s : Box l) :
    plug a t (plug e (t ∘ a) s) = plug (e.trans a) t s := by
  funext j
  by_cases h : ∃ k, a k = j
  · obtain ⟨k,rfl⟩ := h
    rw [hit]
    by_cases q : ∃ i, e i = k
    · obtain ⟨i,rfl⟩ := q
      exact (hit e _ _ i).trans (hit (e.trans a) _ _ i).symm
    · rw [miss e _ _ k q, miss (e.trans a)]
      · rfl
      · rintro ⟨i,hi⟩
        exact q ⟨i,a.injective hi⟩
  · rw [miss a _ _ j h, miss (e.trans a)]
    rintro ⟨i,hi⟩
    exact h ⟨e i,hi⟩

theorem OMA.solution : type_of% @OMA.S_mo_361513.main := by
  intro X _ b
  refine ⟨diag b, fun _ _ e x => ⟨cut b e x, fun _ => rfl, rfl⟩, ?_, ?_, ?_⟩
  · intro n x
    induction x using Quot.ind with
    | _ z =>
      change point b (part b (Function.Embedding.refl _) z) = point b z
      apply congrArg (point b)
      refine Prod.ext rfl ?_
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      change z.2.val (plug (Function.Embedding.refl _) z.1 s) = z.2.val s
      apply congrArg z.2.val
      exact funext fun i => hit (Function.Embedding.refl _) _ _ i
  · intro l m n e a x
    induction x using Quot.ind with
    | _ z =>
      change point b (part b e (part b a z)) = point b (part b (e.trans a) z)
      apply congrArg (point b)
      refine Prod.ext rfl ?_
      apply Subtype.ext
      apply ContinuousMap.ext
      intro s
      exact congrArg z.2.val (combine e a z.1 s)
  · let f : Pieces b → X := fun w => aug b _ w.2.2
    have hf : Continuous f := continuous_sigma fun p => (aug b _).continuous.comp continuous_snd
    have hg : ∀ x z, Glue b (diag b) x z → f x = f z := by
      intro x z h
      cases h with
      | face e _ _ _ _ _ t => exact (act b e t).symm
    exact ⟨⟨Quot.lift f hg, continuous_quot_lift hg hf⟩, fun _ _ _ => rfl⟩
end
