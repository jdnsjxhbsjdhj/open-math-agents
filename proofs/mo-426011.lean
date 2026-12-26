import OMAStatements.S_mo_426011

namespace OMA.S_mo_426011

theorem modOut_iff {k M : Type} [Ring k] [AddCommGroup M] [Module k M] (A N : Submodule k M) :
    Subsingleton (ModOut k A N) ↔ A ≤ N := by
  rw [Submodule.Quotient.subsingleton_iff, Submodule.submoduleOf, Submodule.comap_subtype_eq_top]

section
variable (k : Type) [Field k] {p q : ℕ}

theorem h0_eq (T : Finset (Fin p ⊕ Fin q)) (d : ℤ) (a b : Fin p ⊕ Fin q) (ha : a ∈ T)
    (hb : b ∈ T) (hab : a ≠ b) : H0 k T d = sec k ∅ ⊓ wt k d := by
  unfold H0
  congr 1
  apply le_antisymm
  · intro f hf e he i _
    simp only [Submodule.mem_iInf] at hf
    by_cases hi : i = a
    · exact hf b hb he i (by rw [Finset.mem_singleton, hi]; exact hab)
    · exact hf a ha he i (by rw [Finset.mem_singleton]; exact hi)
  · refine le_iInf fun i => le_iInf fun _ => Finsupp.supported_mono ?_
    intro e he j _
    exact he j (by simp)

theorem htop_iff (T : Finset (Fin p ⊕ Fin q)) (d : ℤ) :
    Subsingleton (Htop k T d) ↔
      ¬ ∃ e : E p q, weight e = d ∧ (∀ i, i ∉ T → 0 ≤ e i) ∧ ∀ i ∈ T, e i < 0 := by
  refine (modOut_iff _ _).trans ?_
  constructor
  · rintro h ⟨e, h1, h2, h3⟩
    have hm : Finsupp.single e (1 : k) ∈ sec k T ⊓ wt k d :=
      ⟨Finsupp.single_mem_supported k _ h2, Finsupp.single_mem_supported k _ h1⟩
    have hle : (⨆ i ∈ T, sec k (T.erase i) ⊓ wt k d) ≤
        Finsupp.supported k k {e : E p q | ∃ i ∈ T, 0 ≤ e i} := by
      refine iSup_le fun i => iSup_le fun hi => inf_le_left.trans (Finsupp.supported_mono ?_)
      intro e he
      exact ⟨i, hi, he i (Finset.notMem_erase i T)⟩
    have := hle (h hm)
    rw [Finsupp.mem_supported] at this
    obtain ⟨i, hi, hi2⟩ := this (show e ∈ ((Finsupp.single e (1 : k)).support : Set _) by simp)
    exact absurd hi2 (not_le.2 (h3 i hi))
  · intro h f hf
    rw [← Finsupp.sum_single f]
    refine Submodule.sum_mem _ fun e he => ?_
    have h1 : ∀ i, i ∉ T → 0 ≤ e i := hf.1 he
    have h2 : weight e = d := hf.2 he
    have h3 : ∃ i ∈ T, 0 ≤ e i := by
      by_contra hc
      push Not at hc
      exact h ⟨e, h2, h1, hc⟩
    obtain ⟨i, hi, hi2⟩ := h3
    refine Submodule.mem_iSup_of_mem i (Submodule.mem_iSup_of_mem hi ⟨?_, ?_⟩)
    · refine Finsupp.single_mem_supported k _ fun j hj => ?_
      by_cases hji : j = i
      · rw [hji]; exact hi2
      · exact h1 j fun hjT => hj (Finset.mem_erase.2 ⟨hji, hjT⟩)
    · exact Finsupp.single_mem_supported k _ h2
end

theorem mem_plus {p q : ℕ} (i : Fin p) : Sum.inl i ∈ plus p q := by simp [plus]
theorem mem_minus {p q : ℕ} (i : Fin q) : Sum.inr i ∈ minus p q := by simp [minus]
theorem not_plus {p q : ℕ} (i : Fin q) : Sum.inr i ∉ plus p q := by simp [plus]
theorem not_minus {p q : ℕ} (i : Fin p) : Sum.inl i ∉ minus p q := by simp [minus]

theorem sum_single' {n : ℕ} (hn : 0 < n) (c : ℤ) :
    ∑ i : Fin n, (if i = ⟨0, hn⟩ then c else 0) = c := by simp

theorem top_plus (k : Type) [Field k] {p q : ℕ} (hp : 2 ≤ p) (d : ℤ) :
    Subsingleton (Htop k (plus p q) d) ↔ -(p : ℤ) < d := by
  rw [htop_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine h ⟨Sum.elim (fun i => -1 + if i = ⟨0, by omega⟩ then d + p else 0) 0, ?_, ?_, ?_⟩
    · simp only [weight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero,
        Finset.sum_add_distrib, sum_single' (by omega : 0 < p)]
      simp
    · rintro (i | i) hi
      · exact absurd (mem_plus i) hi
      · simp
    · rintro (i | i) hi
      · simp only [Sum.elim_inl]; split_ifs <;> omega
      · exact absurd hi (not_plus i)
  · rintro h ⟨e, h1, h2, h3⟩
    have a1 : ∑ i : Fin p, e (Sum.inl i) ≤ ∑ _i : Fin p, (-1 : ℤ) :=
      Finset.sum_le_sum fun i _ => by have := h3 _ (mem_plus i); omega
    have a2 : 0 ≤ ∑ j : Fin q, e (Sum.inr j) := Finset.sum_nonneg fun j _ => h2 _ (not_plus j)
    simp at a1
    unfold weight at h1
    omega

theorem top_minus (k : Type) [Field k] {p q : ℕ} (hq : 2 ≤ q) (d : ℤ) :
    Subsingleton (Htop k (minus p q) d) ↔ d < q := by
  rw [htop_iff]
  constructor
  · intro h
    by_contra hc
    push Not at hc
    refine h ⟨Sum.elim 0 (fun i => -1 + if i = ⟨0, by omega⟩ then q - d else 0), ?_, ?_, ?_⟩
    · simp only [weight, Sum.elim_inl, Sum.elim_inr, Pi.zero_apply, Finset.sum_const_zero,
        Finset.sum_add_distrib, sum_single' (by omega : 0 < q)]
      simp
    · rintro (i | i) hi
      · simp
      · exact absurd (mem_minus i) hi
    · rintro (i | i) hi
      · exact absurd hi (not_minus i)
      · simp only [Sum.elim_inr]; split_ifs <;> omega
  · rintro h ⟨e, h1, h2, h3⟩
    have a1 : ∑ i : Fin q, e (Sum.inr i) ≤ ∑ _i : Fin q, (-1 : ℤ) :=
      Finset.sum_le_sum fun i _ => by have := h3 _ (mem_minus i); omega
    have a2 : 0 ≤ ∑ j : Fin p, e (Sum.inl j) := Finset.sum_nonneg fun j _ => h2 _ (not_minus j)
    simp at a1
    unfold weight at h1
    omega
end OMA.S_mo_426011

open OMA.S_mo_426011 in
theorem OMA.solution : type_of% @OMA.S_mo_426011.main := by
  intro k _ p q hp hq
  refine ⟨fun d => ⟨?_, ?_⟩, fun d => ⟨top_plus k hp d, top_minus k hq d⟩, fun I => ?_⟩
  · exact h0_eq k _ d (Sum.inl ⟨0, by omega⟩) (Sum.inl ⟨1, by omega⟩) (mem_plus _) (mem_plus _)
      (by simp)
  · exact h0_eq k _ d (Sum.inr ⟨0, by omega⟩) (Sum.inr ⟨1, by omega⟩) (mem_minus _) (mem_minus _)
      (by simp)
  · simp only [top_plus k hp, top_minus k hq]
    constructor
    · intro h
      rcases I.eq_empty_or_nonempty with rfl | ⟨a, ha⟩
      · exact ⟨0, Set.empty_subset _⟩
      · obtain ⟨c, hc, hm⟩ := Int.exists_least_of_bdd (P := fun z => z ∈ I)
          ⟨a - p, fun z hz => by have := h a ha z hz; omega⟩ ⟨a, ha⟩
        refine ⟨c, fun z hz => ⟨hm z hz, ?_⟩⟩
        have h1 := h c hc z hz
        have h2 := h z hz c hc
        push_cast
        omega
    · rintro ⟨c, hc⟩ a ha b hb
      have h1 := hc ha
      have h2 := hc hb
      simp only [Set.mem_Ico] at h1 h2
      push_cast at h1 h2
      omega
