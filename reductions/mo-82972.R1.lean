import OMAStatements.S_mo_82972

-- Credit: @bigdegenenergy
namespace OMA.R_mo_82972_R1

open FirstOrder
open OMA.S_mo_82972 hiding main

universe u v

/-- The singleton spectrum, obtained from a small model of the membership theory of `ZFSet`. -/
def H1 : Prop :=
  ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
    ∀ n : ℕ, HasMaximalAntichainOfSize E n ↔ n = 1

/-- The remaining finite spectra: there must be at least one size other than one. -/
def H2 : Prop :=
  ∀ F : Finset ℕ, 1 ∈ F → 0 ∉ F → (∃ n ∈ F, 1 < n) →
    ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
      ∀ n : ℕ, HasMaximalAntichainOfSize E n ↔ n ∈ F

section Formulas

variable {α β : Type}
variable {P Q : (M : Type u) → (M → M → Prop) → (α → M) → Prop}
variable {P' Q' : (M : Type v) → (M → M → Prop) → (α → M) → Prop}

private lemma mem_formula (i j : α) :
    ∃ φ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; φ.Realize w) ↔ E (w i) (w j)) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; φ.Realize w) ↔ E (w i) (w j)) := by
  refine ⟨Language.Relations.formula₂ MemSymbol.mem (.var i) (.var j), ?_, ?_⟩
  all_goals
    intro M E w
    letI := setStructure E
    exact Language.Formula.realize_rel₂

private lemma eq_formula (i j : α) :
    ∃ φ : setLanguage.Formula α,
      (∀ (M : Type u) (E : M → M → Prop) (w : α → M), (letI := setStructure E; φ.Realize w) ↔ w i = w j) ∧
      (∀ (M : Type v) (E : M → M → Prop) (w : α → M), (letI := setStructure E; φ.Realize w) ↔ w i = w j) := by
  refine ⟨Language.Term.equal (.var i) (.var j), ?_, ?_⟩
  all_goals
    intro M E w
    letI := setStructure E
    exact Language.Formula.realize_equal

private lemma input_formula {n : ℕ} (φ : setLanguage.Formula (Fin n)) (f : Fin n → α) :
    ∃ ψ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (w ∘ f)) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (w ∘ f)) := by
  refine ⟨φ.relabel f, ?_, ?_⟩
  all_goals
    intro M E w
    letI := setStructure E
    exact Language.Formula.realize_relabel

private lemma and_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w ∧ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w ∧ Q' M E w) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p ⊓ q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_inf.trans ((hp M E w).and (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_inf.trans ((hp' M E w).and (hq' M E w))

private lemma or_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w ∨ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w ∨ Q' M E w) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p ⊔ q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_sup.trans ((hp M E w).or (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_sup.trans ((hp' M E w).or (hq' M E w))

private lemma imp_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P M E w → Q M E w)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P' M E w → Q' M E w)) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p.imp q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_imp.trans (imp_congr (hp M E w) (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_imp.trans (imp_congr (hp' M E w) (hq' M E w))

private lemma iff_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w))
    (hQ : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ Q' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P M E w ↔ Q M E w)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ (P' M E w ↔ Q' M E w)) := by
  obtain ⟨p, hp, hp'⟩ := hP
  obtain ⟨q, hq, hq'⟩ := hQ
  refine ⟨p.iff q, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iff.trans (iff_congr (hp M E w) (hq M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iff.trans (iff_congr (hp' M E w) (hq' M E w))

private lemma not_formula
    (hP : ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ P' M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ¬ P M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ¬ P' M E w) := by
  obtain ⟨p, hp, hp'⟩ := hP
  refine ⟨p.not, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_not.trans (not_congr (hp M E w))
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_not.trans (not_congr (hp' M E w))

variable {R : (M : Type u) → (M → M → Prop) → (α → M) → (β → M) → Prop}
variable {R' : (M : Type v) → (M → M → Prop) → (α → M) → (β → M) → Prop}

private lemma alls_formula [Finite β]
    (h : ∃ φ : setLanguage.Formula (α ⊕ β),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R M E (w ∘ Sum.inl) (w ∘ Sum.inr)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R' M E (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, R M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, R' M E w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iAlls β, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iAlls]
    exact forall_congr' fun x => by simpa [Function.comp_def] using hp M E (Sum.elim w x)
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iAlls]
    exact forall_congr' fun x => by simpa [Function.comp_def] using hp' M E (Sum.elim w x)

private lemma exs_formula [Finite β]
    (h : ∃ φ : setLanguage.Formula (α ⊕ β),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R M E (w ∘ Sum.inl) (w ∘ Sum.inr)) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ R' M E (w ∘ Sum.inl) (w ∘ Sum.inr))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, R M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, R' M E w x) := by
  obtain ⟨p, hp, hp'⟩ := h
  refine ⟨p.iExs β, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iExs]
    exact exists_congr fun x => by simpa [Function.comp_def] using hp M E (Sum.elim w x)
  · intro M E w
    letI := setStructure E
    rw [Language.Formula.realize_iExs]
    exact exists_congr fun x => by simpa [Function.comp_def] using hp' M E (Sum.elim w x)

variable {T : (M : Type u) → (M → M → Prop) → (α → M) → M → Prop}
variable {T' : (M : Type v) → (M → M → Prop) → (α → M) → M → Prop}

private lemma all_formula
    (h : ∃ φ : setLanguage.Formula (α ⊕ Unit),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T M E (w ∘ Sum.inl) (w (.inr ()))) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T' M E (w ∘ Sum.inl) (w (.inr ())))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, T M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ x, T' M E w x) := by
  obtain ⟨φ, hp, hp'⟩ := alls_formula (R := fun M E w x => T M E w (x ()))
    (R' := fun M E w x => T' M E w (x ())) h
  refine ⟨φ, ?_, ?_⟩
  · intro M E w
    exact (hp M E w).trans ⟨fun h x => h (fun _ => x), fun h x => h (x ())⟩
  · intro M E w
    exact (hp' M E w).trans ⟨fun h x => h (fun _ => x), fun h x => h (x ())⟩

private lemma ex_formula
    (h : ∃ φ : setLanguage.Formula (α ⊕ Unit),
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T M E (w ∘ Sum.inl) (w (.inr ()))) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ T' M E (w ∘ Sum.inl) (w (.inr ())))) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, T M E w x) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ x, T' M E w x) := by
  obtain ⟨φ, hp, hp'⟩ := exs_formula (R := fun M E w x => T M E w (x ()))
    (R' := fun M E w x => T' M E w (x ())) h
  refine ⟨φ, ?_, ?_⟩
  · intro M E w
    exact (hp M E w).trans ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩
  · intro M E w
    exact (hp' M E w).trans ⟨fun ⟨x, hx⟩ => ⟨x (), hx⟩, fun ⟨x, hx⟩ => ⟨fun _ => x, hx⟩⟩

private lemma finall_formula [Finite β]
    {B : β → (M : Type u) → (M → M → Prop) → (α → M) → Prop}
    {B' : β → (M : Type v) → (M → M → Prop) → (α → M) → Prop}
    (h : ∀ i, ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B' i M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ i, B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∀ i, B' i M E w) := by
  choose φ hp hp' using h
  refine ⟨Language.Formula.iInf φ, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iInf.trans (forall_congr' fun i => hp i M E w)
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iInf.trans (forall_congr' fun i => hp' i M E w)

private lemma finex_formula [Finite β]
    {B : β → (M : Type u) → (M → M → Prop) → (α → M) → Prop}
    {B' : β → (M : Type v) → (M → M → Prop) → (α → M) → Prop}
    (h : ∀ i, ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ B' i M E w)) :
    ∃ φ : setLanguage.Formula α,
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ i, B i M E w) ∧
      (∀ M E w, (letI := setStructure E; φ.Realize w) ↔ ∃ i, B' i M E w) := by
  choose φ hp hp' using h
  refine ⟨Language.Formula.iSup φ, ?_, ?_⟩
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iSup.trans (exists_congr fun i => hp i M E w)
  · intro M E w
    letI := setStructure E
    exact Language.Formula.realize_iSup.trans (exists_congr fun i => hp' i M E w)

end Formulas

open Language

private lemma incomparable_pairs {n : ℕ} {M : Type u} (E : M → M → Prop) (A : Fin n → M) :
    (∀ i j, i ≠ j → ¬ CardLE E (A i) (A j)) ↔
    ∀ p : {p : Fin n × Fin n // p.1 ≠ p.2}, ¬ CardLE E (A p.1.1) (A p.1.2) :=
  ⟨fun h p => h _ _ p.property, fun h i j hij => h ⟨(i,j),hij⟩⟩

set_option maxHeartbeats 2000000 in
/-- One sentence for each standard finite size; tuple quantification uses `Fin n`. -/
private lemma spectrum_sentence (n : ℕ) :
    ∃ σ : setLanguage.Sentence,
      (∀ (M : Type u) (E : M → M → Prop), (letI := setStructure E; M ⊨ σ) ↔ HasMaximalAntichainOfSize E n) ∧
      (∀ (M : Type v) (E : M → M → Prop), (letI := setStructure E; M ⊨ σ) ↔ HasMaximalAntichainOfSize E n) := by
  suffices h : ∃ σ : setLanguage.Formula Empty, (∀ (M : Type u) E (w : Empty → M),
      (letI := setStructure E; σ.Realize w) ↔ HasMaximalAntichainOfSize E n) ∧
      (∀ (M : Type v) E (w : Empty → M),
      (letI := setStructure E; σ.Realize w) ↔ HasMaximalAntichainOfSize E n) by
    obtain ⟨σ, h, h'⟩ := h
    exact ⟨σ, fun M E => h M E _, fun M E => h' M E _⟩
  simp only [HasMaximalAntichainOfSize]
  simp_rw [incomparable_pairs]
  simp only [CardLE, IsInjection, IsFunctionOn, Related, IsOrderedPair, IsPair, ExistsUnique]
  apply exs_formula (β := Fin n)
  repeat' first
    | apply and_formula
    | apply or_formula
    | apply not_formula
    | apply iff_formula
    | apply imp_formula
    | apply all_formula
    | apply ex_formula
    | (apply finall_formula; intro)
    | (apply finex_formula; intro)
    | apply mem_formula
    | apply eq_formula

private lemma input_cons_formula {α : Type} {n : ℕ}
    (φ : setLanguage.Formula (Fin (n + 1))) (i : α) (f : Fin n → α) :
    ∃ ψ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (w ∘ f))) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (w ∘ f))) := by
  simpa only [Fin.comp_cons] using (input_formula.{u,v} φ (Fin.cons i f))

private lemma input_cons₂_formula {α : Type} {n : ℕ}
    (φ : setLanguage.Formula (Fin (n + 2))) (i j : α) (f : Fin n → α) :
    ∃ ψ : setLanguage.Formula α,
      (∀ (M : Type u) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f)))) ∧
      (∀ (M : Type v) E (w : α → M), (letI := setStructure E; ψ.Realize w) ↔
        Satisfies E φ (Fin.cons (w i) (Fin.cons (w j) (w ∘ f)))) := by
  simpa only [Fin.comp_cons] using (input_formula.{u,v} φ (Fin.cons i (Fin.cons j f)))

set_option maxHeartbeats 2000000 in
private lemma zf_theory :
    ∃ Z : setLanguage.Theory,
      (∀ (M : Type u) (E : M → M → Prop), (letI := setStructure E; M ⊨ Z) ↔ ModelsZF E) ∧
      (∀ (M : Type v) (E : M → M → Prop), (letI := setStructure E; M ⊨ Z) ↔ ModelsZF E) := by
  let P := fun (M : Type u) (E : M → M → Prop) =>
    Extensionality E ∧ EmptySet E ∧ Pairing E ∧ OMA.S_mo_82972.Union E ∧ PowerSet E ∧
      Infinity E ∧ Foundation E
  let P' := fun (M : Type v) (E : M → M → Prop) =>
    Extensionality E ∧ EmptySet E ∧ Pairing E ∧ OMA.S_mo_82972.Union E ∧ PowerSet E ∧
      Infinity E ∧ Foundation E
  have basic : ∃ σ : setLanguage.Formula Empty,
      (∀ (M : Type u) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔ P M E) ∧
      (∀ (M : Type v) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔ P' M E) := by
    simp only [P, P', Extensionality, EmptySet, Pairing, OMA.S_mo_82972.Union, PowerSet,
      Infinity, Foundation, IsEmptySet, IsPair, IsSubset, IsInductive, IsSuccessor]
    repeat' first
      | apply and_formula
      | apply or_formula
      | apply not_formula
      | apply iff_formula
      | apply imp_formula
      | apply all_formula
      | apply ex_formula
      | apply mem_formula
      | apply eq_formula
  have sep (n : ℕ) (φ : setLanguage.Formula (Fin (n + 1))) :
      ∃ σ : setLanguage.Formula Empty,
        (∀ (M : Type u) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (x : Fin n → M) a, ∃ b, ∀ y, E y b ↔ E y a ∧ Satisfies E φ (Fin.cons y x)) ∧
        (∀ (M : Type v) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (x : Fin n → M) a, ∃ b, ∀ y, E y b ↔ E y a ∧ Satisfies E φ (Fin.cons y x)) := by
    apply alls_formula (β := Fin n)
    apply all_formula
    apply ex_formula
    apply all_formula
    apply iff_formula
    · exact mem_formula _ _
    apply and_formula
    · exact mem_formula _ _
    exact input_cons_formula φ (.inr ()) (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
  have repl (n : ℕ) (φ : setLanguage.Formula (Fin (n + 2))) :
      ∃ σ : setLanguage.Formula Empty,
        (∀ (M : Type u) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (p : Fin n → M) a, (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y p))) →
            ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y p))) ∧
        (∀ (M : Type v) E (w : Empty → M), (letI := setStructure E; σ.Realize w) ↔
          ∀ (p : Fin n → M) a, (∀ x, E x a → ∃! y, Satisfies E φ (Fin.cons x (Fin.cons y p))) →
            ∃ b, ∀ y, E y b ↔ ∃ x, E x a ∧ Satisfies E φ (Fin.cons x (Fin.cons y p))) := by
    simp only [ExistsUnique]
    apply alls_formula (β := Fin n)
    repeat' first
      | apply and_formula
      | apply iff_formula
      | apply imp_formula
      | apply all_formula
      | apply ex_formula
      | apply mem_formula
      | apply eq_formula
    · exact input_cons₂_formula φ (.inl (.inr ())) (.inr ())
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
    · exact input_cons₂_formula φ (.inl (.inl (.inr ()))) (.inr ())
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
    · exact input_cons₂_formula φ (.inr ()) (.inl (.inr ()))
        (Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inl ∘ Sum.inr)
  obtain ⟨base, hb, hb'⟩ := basic
  choose s hs hs' using sep
  choose r hr hr' using repl
  let Se : setLanguage.Theory := Set.range fun t : Σ n, setLanguage.Formula (Fin (n + 1)) => s t.1 t.2
  let Re : setLanguage.Theory := Set.range fun t : Σ n, setLanguage.Formula (Fin (n + 2)) => r t.1 t.2
  refine ⟨{base} ∪ (Se ∪ Re), ?_, ?_⟩
  all_goals
    intro M E
    letI := setStructure E
    rw [Theory.model_union_iff, Theory.model_singleton_iff, Theory.model_union_iff]
    have hS : (M ⊨ Se) ↔ ∀ n φ, M ⊨ s n φ := by
      constructor
      · intro h n φ
        exact h.realize_of_mem _ ⟨⟨n, φ⟩, rfl⟩
      · exact fun h => ⟨fun _ ⟨⟨n, φ⟩, eq⟩ => eq ▸ h n φ⟩
    have hR : (M ⊨ Re) ↔ ∀ n φ, M ⊨ r n φ := by
      constructor
      · intro h n φ
        exact h.realize_of_mem _ ⟨⟨n, φ⟩, rfl⟩
      · exact fun h => ⟨fun _ ⟨⟨n, φ⟩, eq⟩ => eq ▸ h n φ⟩
    rw [hS, hR]
    first
    | simpa only [Sentence.Realize, hb, hs, hr, ModelsZF, Separation, Replacement, P, and_assoc]
    | simpa only [Sentence.Realize, hb', hs', hr', ModelsZF, Separation, Replacement, P', and_assoc]

/-- In this one-relation language every structure is induced by its membership relation. -/
private lemma membership_structure (M : Type u) [s : setLanguage.Structure M] :
    ∃ E : M → M → Prop, setStructure E = s := by
  refine ⟨fun x y => s.RelMap MemSymbol.mem ![x,y], ?_⟩
  cases s with
  | mk f r =>
    unfold setStructure
    congr 1
    · funext n i w
      exact Empty.elim i
    · funext n i w
      change MemSymbol n at i
      cases i
      change r MemSymbol.mem ![w 0, w 1] = r MemSymbol.mem w
      apply congrArg (r MemSymbol.mem)
      funext j
      fin_cases j <;> rfl

/-- Compactness combines the singleton and the other finite spectra. -/
theorem main : H1 → H2 → type_of% @OMA.S_mo_82972.main := by
  classical
  intro h1 h2 S hOne hZero
  obtain ⟨Z, hZ, _⟩ := zf_theory.{0, 1}
  choose a ha ha' using fun n => spectrum_sentence.{0, 1} n
  let σ : ℕ → setLanguage.Sentence := fun n => if n ∈ S then a n else (a n).not
  let T : ℕ → setLanguage.Theory := fun n => Z ∪ {σ n}
  let U : setLanguage.Theory := ⋃ n, T n
  have hSat : U.IsSatisfiable := by
    apply (Theory.isSatisfiable_iUnion_iff_isSatisfiable_iUnion_finset T).2
    intro t
    let F : Finset ℕ := insert 1 (t.filter fun n => n ∈ S)
    have hAgree (n : ℕ) (hn : n ∈ t) : n ∈ F ↔ n ∈ S := by
      simp [F, hn, or_iff_right_of_imp (fun e : n = 1 => e ▸ hOne)]
    have h0 : 0 ∉ F := by simp [F, hZero]
    have hF : ∃ (M : Type) (E : M → M → Prop), ModelsZF E ∧
        ∀ n, HasMaximalAntichainOfSize E n ↔ n ∈ F := by
      by_cases h : ∃ n ∈ F, 1 < n
      · exact h2 F (by simp [F]) h0 h
      · obtain ⟨M, E, hM, hspec⟩ := h1
        refine ⟨M, E, hM, fun n => (hspec n).trans ?_⟩
        constructor
        · rintro rfl
          simp [F]
        · intro hn
          have hnot : ¬ 1 < n := fun hn' => h ⟨n, hn, hn'⟩
          by_contra hne
          have : n = 0 := by omega
          exact h0 (this ▸ hn)
    obtain ⟨M, E, hM, hspec⟩ := hF
    letI := setStructure E
    letI : Nonempty M := by
      obtain ⟨m, _⟩ := hM.2.1
      exact ⟨m⟩
    let V : setLanguage.Theory := ⋃ n ∈ t, T n
    haveI : M ⊨ V := ⟨by
      intro ψ hψ
      simp only [V, T, Set.mem_iUnion, Set.mem_union, Set.mem_singleton_iff, exists_prop] at hψ
      obtain ⟨n, hn, hz | rfl⟩ := hψ
      · letI : M ⊨ Z := (hZ M E).2 hM
        exact Theory.realize_sentence_of_mem Z hz
      · have hiff := (ha n M E).trans ((hspec n).trans (hAgree n hn))
        by_cases hns : n ∈ S
        · simpa [σ, hns] using hiff.mpr hns
        · have hneg : ¬ M ⊨ a n := fun h => hns (hiff.mp h)
          simpa [σ, hns, Sentence.realize_not] using hneg⟩
    exact Theory.Model.isSatisfiable M
  obtain ⟨M⟩ := hSat
  obtain ⟨E, hE⟩ := membership_structure M
  refine ⟨M, E, (hZ M E).mp ?_, fun n => ?_⟩
  · rw [hE]
    exact ⟨fun ψ hψ => Theory.realize_sentence_of_mem U
      (Set.mem_iUnion.2 ⟨0, Or.inl hψ⟩)⟩
  · have hn : M ⊨ σ n := Theory.realize_sentence_of_mem U
      (Set.mem_iUnion.2 ⟨n, Or.inr rfl⟩)
    have h := ha n M E
    rw [hE] at h
    by_cases hs : n ∈ S
    · exact ⟨fun _ => hs, fun _ => h.mp (by simpa [σ, hs] using hn)⟩
    · have hnot : ¬ M ⊨ a n := by simpa [σ, hs, Sentence.realize_not] using hn
      exact ⟨fun ht => (hnot (h.mpr ht)).elim, fun ht => (hs ht).elim⟩

end OMA.R_mo_82972_R1
