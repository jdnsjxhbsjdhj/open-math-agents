import OMAStatements.S_mo_437462

open FirstOrder FirstOrder.Language OMA.S_mo_437462

namespace OMA.P_mo_437462

variable {M : Type} [LE.Structure M]

abbrev E (x y : M) : Prop := Structure.RelMap (L := LE) MemRel.mem ![x, y]

/-- Interpretation of the universe constants by the sequence c. -/
abbrev interp (c : ℕ → M) : (constantsOn ℕ).Structure M := constantsOn.structure c

section
variable (c : ℕ → M)

lemma realize_memF {α : Type} {k : ℕ} (a b : LU.Term (α ⊕ Fin k)) (v : α → M) (xs : Fin k → M) :
    letI := interp c
    (memF a b).Realize v xs ↔ E (a.realize (Sum.elim v xs)) (b.realize (Sum.elim v xs)) := by
  letI := interp c
  show (Relations.boundedFormula₂ (ι.onRelation MemRel.mem) a b).Realize v xs ↔ _
  rw [BoundedFormula.realize_rel₂]
  rfl

lemma realize_univ {α : Type} (n : ℕ) (v : α → M) :
    letI := interp c
    (univ n : LU.Term α).realize v = c n := by
  letI := interp c
  rfl

lemma realize_ι_term {α : Type} (t : LE.Term α) (v : α → M) :
    letI := interp c
    (ι.onTerm t).realize v = t.realize v := by
  letI := interp c
  exact LHom.realize_onTerm ι t v

lemma term_sub (u : M) {α : Type} (t : LE.Term α) (v : α → Sub u) :
    (t.realize v).1 = t.realize (fun a => (v a).1) := by
  cases t with
  | var a => rfl
  | func f _ => exact Empty.elim f

lemma realize_rel (n : ℕ) {k : ℕ} (φ : LE.BoundedFormula Empty k) :
    letI := interp c
    ∀ xs : Fin k → Sub (c n),
      (rel n φ).Realize (default : Empty → M) (fun i => (xs i).1) ↔
        φ.Realize (default : Empty → Sub (c n)) xs := by
  letI := interp c
  induction φ with
  | falsum => intro xs; exact Iff.rfl
  | equal t₁ t₂ =>
    intro xs
    have h : ∀ t : LE.Term (Empty ⊕ Fin _),
        (ι.onTerm t).realize (Sum.elim (default : Empty → M) (fun i => (xs i).1)) =
          (t.realize (Sum.elim (default : Empty → Sub (c n)) xs)).1 := by
      intro t
      rw [realize_ι_term, term_sub]
      congr 1
      funext a
      cases a with
      | inl e => exact e.elim
      | inr i => rfl
    simp only [rel, BoundedFormula.Realize]
    rw [h, h]
    exact Subtype.coe_inj
  | rel R ts =>
    intro xs
    have h : ∀ t : LE.Term (Empty ⊕ Fin _),
        (ι.onTerm t).realize (Sum.elim (default : Empty → M) (fun i => (xs i).1)) =
          (t.realize (Sum.elim (default : Empty → Sub (c n)) xs)).1 := by
      intro t
      rw [realize_ι_term, term_sub]
      congr 1
      funext a
      cases a with
      | inl e => exact e.elim
      | inr i => rfl
    simp only [rel, BoundedFormula.Realize, h]
    exact Iff.rfl
  | imp f g ihf ihg =>
    intro xs
    simp only [rel, BoundedFormula.realize_imp]
    rw [ihf, ihg]
  | @all k f ih =>
    intro xs
    have snoc : ∀ a : Sub (c n),
        (Fin.snoc (fun i => (xs i).1) a.1 : Fin (k + 1) → M) =
          fun i => ((Fin.snoc xs a : Fin (k + 1) → Sub (c n)) i).1 := by
      intro a
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    simp only [rel, BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memF]
    have last : ∀ a : M,
        (Term.realize (L := LU) (Sum.elim (default : Empty → M)
          (Fin.snoc (fun i => (xs i).1) a : Fin (k + 1) → M))
          (Term.var (Sum.inr (Fin.last k)))) = a := by
      intro a
      simp
    simp only [last, realize_univ]
    constructor
    · intro h a
      have h1 := h a.1 a.2
      rw [snoc a] at h1
      exact (ih _).1 h1
    · intro h a ha
      rw [snoc ⟨a, ha⟩]
      exact (ih _).2 (h ⟨a, ha⟩)

lemma realize_gall (n : ℕ) : ∀ (k : ℕ) (ψ : LU.BoundedFormula Empty k),
    letI := interp c
    (∀ xs : Fin k → Sub (c n), ψ.Realize (default : Empty → M) (fun i => (xs i).1)) →
      M ⊨ gall n k ψ := by
  letI := interp c
  intro k
  induction k with
  | zero =>
    intro ψ h
    have h1 := h default
    have e : (fun i : Fin 0 => ((default : Fin 0 → Sub (c n)) i).1) = default :=
      Subsingleton.elim _ _
    rw [e] at h1
    exact h1
  | succ k ih =>
    intro ψ h
    refine ih _ (fun xs => ?_)
    rw [BoundedFormula.realize_all]
    intro a
    rw [BoundedFormula.realize_imp, realize_memF]
    intro ha
    have ha' : E a (c n) := by
      simpa [realize_univ] using ha
    have e : (Fin.snoc (fun i => (xs i).1) a : Fin (k + 1) → M) =
        fun i => ((Fin.snoc xs ⟨a, ha'⟩ : Fin (k + 1) → Sub (c n)) i).1 := by
      funext i
      refine Fin.lastCases ?_ (fun j => ?_) i <;> simp
    rw [e]
    exact h _

end

/-- A model satisfying reflection interprets the universes so that any finite part holds. -/
lemma expand (T : LE.Theory) (M : Type) [LE.Structure M] [Nonempty M] (hT : M ⊨ T)
    (hR : Reflects M) (F : Finset (Σ k, LE.BoundedFormula Empty k)) :
    ∃ c : ℕ → M,
      letI := interp c
      (∀ σ ∈ ι.onTheory T, M ⊨ σ) ∧
      (∀ n, ∀ p ∈ F, M ⊨ reflAx n p.1 p.2) ∧
      (∀ n, M ⊨ chainAx n) ∧ (∀ n, M ⊨ transAx n) := by
  choose next hmem htr hrefl using hR F
  let c : ℕ → M := fun n => Nat.rec (next (Classical.arbitrary M)) (fun _ u => next u) n
  have hc : ∀ n, ∃ a, c n = next a := by
    intro n
    cases n with
    | zero => exact ⟨_, rfl⟩
    | succ n => exact ⟨c n, rfl⟩
  refine ⟨c, ?_⟩
  letI := interp c
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro σ hσ
    obtain ⟨τ, hτ, rfl⟩ := hσ
    exact (LHom.realize_onSentence M ι τ).2 (hT.realize_of_mem τ hτ)
  · intro n p hp
    apply realize_gall c n p.1
    intro xs
    rw [BoundedFormula.realize_iff, realize_rel c n p.2 xs, LHom.realize_onBoundedFormula]
    obtain ⟨a, ha⟩ := hc n
    have h := hrefl a p hp
    rw [← ha] at h
    exact h xs
  · intro n
    show (memF (univ n) (univ (n + 1))).Realize (default : Empty → M) default
    rw [realize_memF]
    exact hmem (c n)
  · intro n
    show M ⊨ transAx n
    unfold transAx Sentence.Realize Formula.Realize
    simp only [BoundedFormula.realize_all, BoundedFormula.realize_imp, realize_memF]
    intro x y hx hy
    obtain ⟨a, ha⟩ := hc n
    have hx' : E x (c n) := by
      simpa [realize_univ, Fin.snoc] using hx
    have hy' : E y x := by
      simpa [Fin.snoc] using hy
    have h := htr a x y hy'
    rw [← ha] at h
    simpa [realize_univ, Fin.snoc] using h hx'

end OMA.P_mo_437462

theorem OMA.solution : type_of% @OMA.S_mo_437462.main := by
  intro T hR
  have cons : ∀ σ : LE.Sentence, feferman T ⊨ᵇ ι.onSentence σ ↔ T ⊨ᵇ σ := by
    intro σ
    constructor
    · intro h
      obtain ⟨T0, hT0, h0⟩ := Theory.models_iff_finset_models.1 h
      rw [Theory.models_sentence_iff]
      intro M
      classical
      have choice : ∀ τ : LU.Sentence, ∃ p : Σ k, LE.BoundedFormula Empty k,
          (∃ n : ℕ, reflAx n p.1 p.2 = τ) ∨ ¬ ∃ n k φ, reflAx n k φ = τ := by
        intro τ
        by_cases hτ : ∃ n k φ, reflAx n k φ = τ
        · obtain ⟨n, k, φ, e⟩ := hτ
          exact ⟨⟨k, φ⟩, Or.inl ⟨n, e⟩⟩
        · exact ⟨⟨0, .falsum⟩, Or.inr hτ⟩
      choose pick hpick using choice
      obtain ⟨c, h1, h2, h3, h4⟩ := OMA.P_mo_437462.expand T M M.is_model
        (hR M M.is_model) (T0.image pick)
      letI := OMA.P_mo_437462.interp c
      have hM : M ⊨ (T0 : LU.Theory) := by
        refine ⟨fun τ hτ => ?_⟩
        have hτ0 : τ ∈ T0 := hτ
        by_cases hr : ∃ n k φ, reflAx n k φ = τ
        · rcases hpick τ with ⟨n, e⟩ | hn
          · have := h2 n (pick τ) (Finset.mem_image_of_mem pick hτ0)
            rwa [e] at this
          · exact absurd hr hn
        · rcases hT0 hτ with ((hA | hB) | hC) | hD
          · exact h1 τ hA
          · obtain ⟨p, e⟩ := hB
            exact absurd ⟨p.1, p.2.1, p.2.2, e⟩ hr
          · obtain ⟨n, e⟩ := hC
            exact e ▸ h3 n
          · obtain ⟨n, e⟩ := hD
            exact e ▸ h4 n
      have hs : M ⊨ ι.onSentence σ :=
        h0.realize_sentence (Theory.ModelType.of (T0 : LU.Theory) M)
      exact (LHom.realize_onSentence M ι σ).1 hs
    · intro h
      rw [Theory.models_sentence_iff]
      intro N
      letI : LE.Structure N := ι.reduct N
      have : ι.IsExpansionOn N := LHom.isExpansionOn_reduct ι N
      have hN : N ⊨ T := by
        refine ⟨fun τ hτ => ?_⟩
        have : N ⊨ ι.onSentence τ :=
          N.is_model.realize_of_mem _ (Or.inl (Or.inl (Or.inl ⟨τ, hτ, rfl⟩)))
        exact (LHom.realize_onSentence N ι τ).1 this
      exact (LHom.realize_onSentence N ι σ).2
        (h.realize_sentence (Theory.ModelType.of T N))
  refine ⟨cons, fun hsat => ?_⟩
  by_contra hns
  have h1 : feferman T ⊨ᵇ ι.onSentence (⊥ : LE.Sentence) := by
    rw [Theory.models_sentence_iff]
    intro N
    exact absurd ⟨N⟩ hns
  have h2 := (cons ⊥).1 h1
  obtain ⟨M⟩ := hsat
  exact h2.realize_sentence M
