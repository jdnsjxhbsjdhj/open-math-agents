import OMAStatements.S_mo_223486
import Mathlib
open FirstOrder FirstOrder.Language Filter OMA.S_mo_223486

namespace OMA_Helpers

lemma collect {I B : Type} [Min B] (C : B → Prop) (s : B → Set I)
    (h₀ : ∃ b, C b) (hc : ∀ a b, C a → C b → C (a ⊓ b))
    (hs : ∀ a b, s (a ⊓ b) ⊆ s a ∩ s b)
    (hne : ∀ b, C b → (s b).Nonempty) :
    ∃ U : Ultrafilter I, ∀ b, C b → s b ∈ U := by
  let t : Subtype C → Set I := fun b => s b.val
  have : Nonempty (Subtype C) := nonempty_subtype.mpr h₀
  have hd : Directed (· ⊇ ·) t := by
    intro a b
    exact ⟨⟨_, hc _ _ a.property b.property⟩,
      fun _ h => (hs _ _ h).1, fun _ h => (hs _ _ h).2⟩
  have hb := hasBasis_iInf_principal hd
  have := hb.neBot_iff.mpr fun {i} _ => hne i.val i.property
  obtain ⟨U, hU⟩ := Ultrafilter.exists_le (⨅ i, 𝓟 (t i))
  exact ⟨U, fun b h => hU (hb.mem_iff.mpr ⟨⟨b,h⟩, trivial, Set.Subset.rfl⟩)⟩

lemma closeFormula {P : Type} (φ : lang.Formula P) :
    ∃ σ : lang.Sentence, ∀ (N : Type) [lang.Structure N] [Nonempty N],
      N ⊨ σ ↔ ∃ v : P → N, φ.Realize v := by
  classical
  let ψ : lang.Formula φ.freeVarFinset := φ.restrictFreeVar id
  refine ⟨Formula.iExs _ (ψ.relabel Sum.inr), ?_⟩
  intro N _ _
  simp only [Sentence.Realize, Formula.realize_iExs, Formula.realize_relabel,
    Sum.elim_comp_inr]
  constructor
  · rintro ⟨v,hv⟩
    let w := Function.extend (@Subtype.val P (· ∈ φ.freeVarFinset)) v
      (fun _ => Classical.choice (inferInstance : Nonempty N))
    refine ⟨w, ?_⟩
    exact (BoundedFormula.realize_restrictFreeVar (φ := φ) (f := id) (v := v)
      w (fun a => (Subtype.val_injective.extend_apply v _ a).symm)).mp hv
  · rintro ⟨v,hv⟩
    exact ⟨v ∘ Subtype.val, (BoundedFormula.realize_restrictFreeVar
      (φ := φ) (f := id) v (fun _ => rfl)).mpr hv⟩

lemma into {I : Type} (T : I → Type) [∀ i, lang.Structure (T i)]
    [∀ i, Nonempty (T i)] (P : Type) [lang.Structure P] [Nonempty P]
    (h : ∀ σ : lang.Sentence, (∀ i, T i ⊨ σ) → P ⊨ σ) :
    IntoProduct (L := lang) T P := by
  classical
  let s := fun φ : lang.Formula P => {a : TargetIndex I T P | φ.Realize a.2}
  have hn : ∀ φ : lang.Formula P, φ.Realize id → (s φ).Nonempty := by
    intro φ hφ
    obtain ⟨σ, hσ⟩ := closeFormula φ
    by_contra he
    apply (Sentence.realize_not P).mp (h σ.not ?_) ((hσ P).mpr ⟨id,hφ⟩)
    intro i
    apply (Sentence.realize_not _).mpr
    intro hi
    obtain ⟨v,hv⟩ := (hσ (T i)).mp hi
    exact he ⟨⟨i,v⟩,hv⟩
  obtain ⟨W,hW⟩ := collect (fun φ : lang.Formula P => φ.Realize id) s
    ⟨⊤, by simp⟩ (fun _ _ ha hb => Formula.realize_inf.mpr ⟨ha,hb⟩)
    (fun _ _ _ hab => Formula.realize_inf.mp hab) hn
  let D := fun a : TargetIndex I T P => T a.1
  let f : P → (W : Filter _).Product D := fun p => ↑(fun a : TargetIndex I T P => a.2 p)
  have hf : ∀ φ : lang.Formula P, φ.Realize id → φ.Realize f := by
    intro φ hφ
    exact (Ultraproduct.realize_formula_cast (u := W) (M := D) φ
      (fun p a => a.2 p)).mpr (hW φ hφ)
  refine ⟨W, ⟨⟨f, ?_⟩⟩⟩
  intro n φ x
  rw [← Formula.realize_relabel]
  have he : (φ.relabel x).Realize id ↔ φ.Realize x := Formula.realize_relabel
  refine ⟨fun hx => ?_, fun hx => hf _ (he.mpr hx)⟩
  by_contra hn
  exact Formula.realize_not.mp (hf _ (Formula.realize_not.mpr (mt he.mp hn))) hx

end OMA_Helpers
open OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_223486.main := by
  classical
  intro M J _ E A V _
  constructor
  · intro h
    let C := fun σ : lang.Sentence => ∀ X : Set M, Expansion E A X ⊨ σ
    let s := fun σ : lang.Sentence => {j : J | ∀ X : Set (V j), Level E A V j X ⊨ σ}
    obtain ⟨U,hU⟩ := collect C s ⟨⊤, fun _ => by simp⟩
      (fun _ _ ha hb X => (Sentence.realize_inf _).mpr ⟨ha X,hb X⟩)
      (fun _ _ _ hab => ⟨fun X => ((Sentence.realize_inf _).mp (hab X)).1,
        fun X => ((Sentence.realize_inf _).mp (hab X)).2⟩) h
    refine ⟨U, fun X => into _ _ ?_⟩
    intro σ hσ
    apply (Ultraproduct.sentence_realize σ).mpr
    exact Filter.mem_of_superset (hU σ hσ) fun j hj => hj (X j)
  · rintro ⟨U,hU⟩ σ hσ
    by_contra! h
    choose X hX using h
    obtain ⟨W,⟨f⟩⟩ := hU X
    have hp := (f.map_sentence σ).mpr ((Ultraproduct.sentence_realize σ).mpr
      (Eventually.of_forall fun a => hσ a.1))
    obtain ⟨j,hj⟩ := ((Ultraproduct.sentence_realize σ).mp hp).exists
    exact hX j hj
