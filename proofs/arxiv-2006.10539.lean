import OMAStatements.S_arxiv_2006_10539
import Mathlib

open OMA.S_arxiv_2006_10539 in
theorem OMA.solution : type_of% @OMA.S_arxiv_2006_10539.main := by
  intro W α κ R trans M T agree fs definable
  have fd (F : Set W) (hF : F.Finite) : ∃ φ : Formula κ, ∀ u, φ.truth R M u ↔ u ∈ F := by
    induction F, hF using Set.Finite.induction_on with
    | empty => exact ⟨.bot, by simp [Formula.truth]⟩
    | @insert a s _ _ ih =>
      obtain ⟨φ, hφ⟩ := ih
      obtain ⟨D, hD⟩ := definable a
      exact ⟨.imp (.imp D .bot) φ, fun u => by simp [Formula.truth, hφ, hD]; tauto⟩
  have cl (S : Set W) (hs : ∀ u v, u ∈ S → R u v → v ∈ S) (σ : α → Formula κ)
      (V : α → W → Prop) (h : ∀ p, ∀ u ∈ S, (σ p).truth R M u ↔ V p u) (B : Formula α) :
      ∀ u ∈ S, (B.subst σ).truth R M u ↔ B.truth R V u := by
    induction B <;> intro u hu <;> simp_all [Formula.subst, Formula.truth]
    rename_i ih
    exact forall_congr' fun v => imp_congr_right fun r => ih v (hs u v hu r)
  ext A
  constructor
  · intro hA V w
    obtain ⟨S, hS, hs, hw⟩ : ∃ S : Set W, S.Finite ∧ (∀ u v, u ∈ S → R u v → v ∈ S) ∧ w ∈ S :=
      ⟨insert w {v | R w v}, (fs w).insert w,
        by rintro u v (rfl | h) h'; exacts [Or.inr h', Or.inr (trans h h')], Or.inl rfl⟩
    choose σ hσ using fun p => fd _ (hS.inter_of_left {u | V p u})
    exact (cl S hs σ V (fun p u hu => by simp [hσ, hu]) A w hw).1 ((agree _).1 (hA σ) w)
  · intro hA σ
    exact (agree _).2 fun w => (cl _ (fun _ v _ _ => Set.mem_univ v) σ _ (fun _ _ _ => Iff.rfl) A
      w (Set.mem_univ w)).2 (hA _ w)
