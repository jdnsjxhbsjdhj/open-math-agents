import OMAStatements.S_mo_377914

namespace OMA.S_mo_377914

/-- Reduced word of a product of chart generators. -/
def W {n : ℕ} (i : Fin (n + 1)) (l : List (Fin (n + 1))) : List (Fin (n + 1) × Bool) :=
  l.flatMap (fun a => [(a, true), (i, false)])

lemma W_reduced {n : ℕ} (i : Fin (n + 1)) :
    ∀ l : List (Fin (n + 1)), (∀ a ∈ l, a ≠ i) → FreeGroup.IsReduced (W i l)
  | [], _ => FreeGroup.IsReduced.nil
  | [a], h => by
      have ha : a ≠ i := h a (by simp)
      simp [W, FreeGroup.IsReduced, ha]
  | a :: b :: t, h => by
      have ha : a ≠ i := h a (by simp)
      have hb : b ≠ i := h b (by simp)
      have ih := W_reduced i (b :: t) (fun x hx => h x (List.mem_cons_of_mem _ hx))
      have e : W i (a :: b :: t) = (a, true) :: (i, false) :: W i (b :: t) := by simp [W]
      have e' : W i (b :: t) = (b, true) :: (i, false) :: W i t := by simp [W]
      rw [e]
      rw [e'] at ih ⊢
      unfold FreeGroup.IsReduced at ih ⊢
      rw [List.isChain_cons_cons, List.isChain_cons_cons]
      refine ⟨fun h' => absurd h' ha, fun h' => absurd h'.symm hb, ih⟩

lemma chart_word {n : ℕ} {i : Fin (n + 1)} {g : F n} (hg : g ∈ chart n i) :
    ∃ l : List (Fin (n + 1)), (∀ a ∈ l, a ≠ i) ∧ g.toWord = W i l := by
  induction hg using Submonoid.closure_induction with
  | mem x hx =>
      obtain ⟨j, hj, rfl⟩ := hx
      refine ⟨[j], by simpa using hj, ?_⟩
      have h1 : FreeGroup.of j * (FreeGroup.of i)⁻¹ = FreeGroup.mk (W i [j]) := by
        simp [W, FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
      rw [h1, FreeGroup.toWord_mk, (W_reduced i [j] (by simpa using hj)).reduce_eq]
  | one => exact ⟨[], by simp, by simp [W]⟩
  | mul x y _ _ ihx ihy =>
      obtain ⟨l, hl, el⟩ := ihx
      obtain ⟨m, hm, em⟩ := ihy
      have h : ∀ a ∈ l ++ m, a ≠ i := by
        intro a ha
        rcases List.mem_append.1 ha with h | h
        exacts [hl a h, hm a h]
      refine ⟨l ++ m, h, ?_⟩
      have e : W i l ++ W i m = W i (l ++ m) := by simp [W]
      rw [FreeGroup.toWord_mul, el, em, e, (W_reduced i _ h).reduce_eq]

lemma gen_mem {n : ℕ} {i a : Fin (n + 1)} :
    FreeGroup.of a * (FreeGroup.of i)⁻¹ ∈ chart n i := by
  by_cases h : a = i
  · subst h; simp
  · exact Submonoid.subset_closure ⟨a, h, rfl⟩

lemma eq_mk {n : ℕ} (g : F n) (L : List (Fin (n + 1) × Bool)) (h : g = FreeGroup.mk L)
    (hr : FreeGroup.IsReduced L) : g.toWord = L := by
  rw [h, FreeGroup.toWord_mk, hr.reduce_eq]

lemma mk_word {n : ℕ} {g : F n} {L : List (Fin (n + 1) × Bool)} (h : g.toWord = L) :
    g = FreeGroup.mk L := by
  rw [← h, FreeGroup.mk_toWord]

/-- Sections of O(1) over one chart: the reduced word is a chart word followed by one letter. -/
lemma sec_word {n : ℕ} {i : Fin (n + 1)} {g : F n} (hg : g * (FreeGroup.of i)⁻¹ ∈ chart n i) :
    ∃ (l : List (Fin (n + 1))) (a : Fin (n + 1)), g.toWord = W i l ++ [(a, true)] := by
  obtain ⟨l, hl, el⟩ := chart_word hg
  have hg' : g = FreeGroup.mk (W i l) * FreeGroup.of i := by
    rw [← mk_word el]; group
  rcases List.eq_nil_or_concat l with rfl | ⟨t, a, rfl⟩
  · refine ⟨[], i, ?_⟩
    have : g = FreeGroup.of i := by
      rw [hg']; simp [W, ← FreeGroup.one_eq_mk]
    rw [this, FreeGroup.toWord_of]; simp [W]
  · refine ⟨t, a, ?_⟩
    have ht : ∀ x ∈ t, x ≠ i := fun x hx => hl x (by simp [hx])
    have ha : a ≠ i := hl a (by simp)
    have e : W i (t.concat a) = W i t ++ [(a, true), (i, false)] := by simp [W]
    have hgg : g = FreeGroup.mk (W i t ++ [(a, true)]) := by
      have h2 : FreeGroup.mk (W i t ++ [(a, true), (i, false)]) =
          FreeGroup.mk (W i t ++ [(a, true)]) * (FreeGroup.of i)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
      rw [hg', e, h2]; group
    refine eq_mk g _ hgg ?_
    have hr := W_reduced i (t.concat a) (by simpa [or_imp, forall_and] using ⟨ht, ha⟩)
    rw [e] at hr
    rw [show W i t ++ [(a, true), (i, false)] = (W i t ++ [(a, true)]) ++ [(i, false)] by simp] at hr
    exact List.IsChain.left_of_append hr

lemma head_W {n : ℕ} (i x : Fin (n + 1)) (t : List (Fin (n + 1))) :
    W i (x :: t) = (x, true) :: (i, false) :: W i t := by simp [W]

lemma set0 {n : ℕ} {g : F n} {i j : Fin (n + 1)} (hij : i ≠ j)
    (hi : g ∈ chart n i) (hj : g ∈ chart n j) : g = 1 := by
  obtain ⟨l, _, el⟩ := chart_word hi
  obtain ⟨m, _, em⟩ := chart_word hj
  have e : W i l = W j m := el ▸ em
  cases l with
  | nil => exact FreeGroup.toWord_eq_nil_iff.1 (by simpa [W] using el)
  | cons x t =>
    cases m with
    | nil => simp [W] at e
    | cons y s =>
      rw [head_W, head_W] at e
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at e
      exact absurd e.2.1 hij

lemma set1 {n : ℕ} {g : F n} {i j : Fin (n + 1)} (hij : i ≠ j)
    (hi : g * (FreeGroup.of i)⁻¹ ∈ chart n i) (hj : g * (FreeGroup.of j)⁻¹ ∈ chart n j) :
    ∃ a, g = FreeGroup.of a := by
  obtain ⟨l, a, el⟩ := sec_word hi
  obtain ⟨m, b, em⟩ := sec_word hj
  have e : W i l ++ [(a, true)] = W j m ++ [(b, true)] := el ▸ em
  cases l with
  | nil =>
    refine ⟨a, ?_⟩
    have h := mk_word el
    rw [h]; simp [W, FreeGroup.of]
  | cons x t =>
    cases m with
    | nil =>
      have h := congrArg List.length e
      simp [W] at h
    | cons y s =>
      rw [head_W, head_W] at e
      simp only [List.cons_append, List.cons.injEq, Prod.mk.injEq, and_true] at e
      exact absurd e.2.1 hij

lemma neg_word {n : ℕ} {i : Fin (n + 1)} {g : F n} (hg : FreeGroup.of i * g ∈ chart n i) :
    ∃ t, g.toWord = (i, false) :: t := by
  obtain ⟨l, hl, el⟩ := chart_word hg
  have hg' : g = (FreeGroup.of i)⁻¹ * FreeGroup.mk (W i l) := by
    rw [← mk_word el]; group
  refine ⟨W i l, eq_mk g _ ?_ ?_⟩
  · rw [hg']
    simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
  · cases l with
    | nil => simp [W, FreeGroup.IsReduced]
    | cons x t =>
      have hx : x ≠ i := hl x (by simp)
      have hr := W_reduced i (x :: t) hl
      rw [head_W] at hr ⊢
      unfold FreeGroup.IsReduced at hr ⊢
      rw [List.isChain_cons_cons]
      exact ⟨fun h => absurd h.symm hx, hr⟩

lemma conj_word {n : ℕ} {i : Fin (n + 1)} {g : F n}
    (hg : FreeGroup.of i * g * (FreeGroup.of i)⁻¹ ∈ chart n i) :
    g = 1 ∨ ∃ t, g.toWord = (i, false) :: t := by
  obtain ⟨l, hl, el⟩ := chart_word hg
  have hg' : g = (FreeGroup.of i)⁻¹ * FreeGroup.mk (W i l) * FreeGroup.of i := by
    rw [← mk_word el]; group
  rcases List.eq_nil_or_concat l with rfl | ⟨t, a, rfl⟩
  · left
    rw [hg']; simp [W, ← FreeGroup.one_eq_mk]
  · right
    have ht : ∀ x ∈ t, x ≠ i := fun x hx => hl x (by simp [hx])
    have ha : a ≠ i := hl a (by simp)
    have e : W i (t.concat a) = W i t ++ [(a, true), (i, false)] := by simp [W]
    refine ⟨W i t ++ [(a, true)], eq_mk g _ ?_ ?_⟩
    · have h2 : FreeGroup.mk (W i t ++ [(a, true), (i, false)]) =
          FreeGroup.mk (W i t ++ [(a, true)]) * (FreeGroup.of i)⁻¹ := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
      have h3 : FreeGroup.mk ((i, false) :: (W i t ++ [(a, true)])) =
          (FreeGroup.of i)⁻¹ * FreeGroup.mk (W i t ++ [(a, true)]) := by
        simp [FreeGroup.of, FreeGroup.inv_mk, FreeGroup.invRev, FreeGroup.mul_mk]
      rw [h3, hg', e, h2]; group
    · have hr := W_reduced i (t.concat a) (by simpa [or_imp, forall_and] using ⟨ht, ha⟩)
      rw [e] at hr
      have hr' : FreeGroup.IsReduced (W i t ++ [(a, true)]) := by
        rw [show W i t ++ [(a, true), (i, false)] = (W i t ++ [(a, true)]) ++ [(i, false)] by simp]
          at hr
        exact List.IsChain.left_of_append hr
      cases t with
      | nil =>
        unfold FreeGroup.IsReduced
        simp [W, ha.symm]
      | cons x s =>
        have hx : x ≠ i := ht x (by simp)
        rw [head_W] at hr' ⊢
        simp only [List.cons_append] at hr' ⊢
        unfold FreeGroup.IsReduced at hr' ⊢
        rw [List.isChain_cons_cons]
        exact ⟨fun h => absurd h.symm hx, hr'⟩

lemma iInf_supp {G ι k : Type*} [Field k] (S : ι → Set G) (T : Set G) (h : (⋂ i, S i) = T) :
    (⨅ i, Finsupp.supported k k (S i)) = Finsupp.supported k k T := by
  rw [← h, Finsupp.supported_iInter]

end OMA.S_mo_377914

open OMA.S_mo_377914 in
theorem OMA.solution : type_of% @OMA.S_mo_377914.main := by
  intro k _ n hn
  have h01 : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · apply iInf_supp
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h; exact set0 h01 (h _) (h _)
    · rintro rfl i; exact one_mem _
  · apply iInf_supp
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_range]
    constructor
    · intro h
      obtain ⟨a, ha⟩ := set1 h01 (h _) (h _)
      exact ⟨a, ha.symm⟩
    · rintro ⟨a, rfl⟩ i; exact gen_mem
  · rw [← Finsupp.supported_empty (M := k) (R := k)]
    apply iInf_supp
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    intro h
    obtain ⟨s, hs⟩ := neg_word (h 0)
    obtain ⟨t, ht⟩ := neg_word (h (Fin.last n))
    rw [hs] at ht
    simp only [List.cons.injEq, Prod.mk.injEq, and_true] at ht
    exact h01 ht.1
  · apply iInf_supp
    ext g
    simp only [Set.mem_iInter, Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · intro h
      rcases conj_word (h 0) with h0 | ⟨s, hs⟩
      · exact h0
      rcases conj_word (h (Fin.last n)) with h1 | ⟨t, ht⟩
      · exact h1
      rw [hs] at ht
      simp only [List.cons.injEq, Prod.mk.injEq, and_true] at ht
      exact absurd ht.1 h01
    · rintro rfl i; simp
  · have hinj : Function.Injective (FreeGroup.of : Fin (n + 1) → F n) := FreeGroup.of_injective
    rw [(Finsupp.supportedEquivFinsupp (R := k) (M := k) _).finrank_eq,
      Module.finrank_finsupp_self, ← Nat.card_eq_fintype_card, Nat.card_range_of_injective hinj,
      Nat.card_eq_fintype_card, Fintype.card_fin]
