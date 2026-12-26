import OMAReductions.R_Constant14_c14_le_7910_R1_H2_R2_H2_R2

/-! The backward search rules characterize provability in ZFC. -/
-- Credit: @bigdegenenergy

namespace OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

private abbrev Context := Sequent ℒₛₑₜ

private def negPremise (a : SetTheorySentence) : Proposition ℒₛₑₜ := Rewriting.emb (∼a)

private def Closed (C : Context → Prop) : Prop :=
  (∀ Γ, (⊤ : Proposition ℒₛₑₜ) ∈ Γ → C Γ) ∧
  (∀ Γ k (r : Language.Set.Rel k) (v : Fin k → Semiterm ℒₛₑₜ ℕ 0),
    Semiformula.rel r v ∈ Γ → Semiformula.nrel r v ∈ Γ → C Γ) ∧
  (∀ Γ φ ψ, φ ⋎ ψ ∈ Γ → C (Γ + ⦃φ, ψ⦄) → C Γ) ∧
  (∀ Γ φ ψ, φ ⋏ ψ ∈ Γ → C (Γ + ⦃φ⦄) → C (Γ + ⦃ψ⦄) → C Γ) ∧
  (∀ Γ (φ : Semiproposition ℒₛₑₜ 1),
    (∀¹ φ) ∈ Γ → C (Γ⁺ + ⦃φ.free⦄) → C Γ) ∧
  (∀ Γ (φ : Semiproposition ℒₛₑₜ 1) (t : Semiterm ℒₛₑₜ ℕ 0),
    (∃¹ φ) ∈ Γ → C (Γ + ⦃φ/[t]⦄) → C Γ) ∧
  (∀ Γ φ, C (Γ + ⦃φ⦄) → C (Γ + ⦃∼φ⦄) → C Γ) ∧
  (∀ Γ (a : SetTheorySentence), a ∈ 𝗭𝗙𝗖 → C (Γ + ⦃negPremise a⦄) → C Γ)

private def search (Γ : Context) : Prop := ∀ C : Context → Prop, Closed C → C Γ

/-- Provability by backward search with weakening built into the rules.
Cuts use the entire context on both branches. Theory premises are added one at a time. -/
private inductive Search : Context → Prop
  | truth {Γ} : (⊤ : Proposition ℒₛₑₜ) ∈ Γ → Search Γ
  | identity {Γ k} (r : Language.Set.Rel k) (v : Fin k → Semiterm ℒₛₑₜ ℕ 0) :
      Semiformula.rel r v ∈ Γ → Semiformula.nrel r v ∈ Γ → Search Γ
  | disj {Γ φ ψ} : φ ⋎ ψ ∈ Γ → Search (Γ + ⦃φ, ψ⦄) → Search Γ
  | conj {Γ φ ψ} : φ ⋏ ψ ∈ Γ → Search (Γ + ⦃φ⦄) → Search (Γ + ⦃ψ⦄) → Search Γ
  | all {Γ} {φ : Semiproposition ℒₛₑₜ 1} :
      (∀¹ φ) ∈ Γ → Search (Γ⁺ + ⦃φ.free⦄) → Search Γ
  | exs {Γ} {φ : Semiproposition ℒₛₑₜ 1} (t : Semiterm ℒₛₑₜ ℕ 0) :
      (∃¹ φ) ∈ Γ → Search (Γ + ⦃φ/[t]⦄) → Search Γ
  | cut {Γ} (φ : Proposition ℒₛₑₜ) :
      Search (Γ + ⦃φ⦄) → Search (Γ + ⦃∼φ⦄) → Search Γ
  | premise {Γ} (a : SetTheorySentence) :
      a ∈ 𝗭𝗙𝗖 → Search (Γ + ⦃negPremise a⦄) → Search Γ

private theorem subset_add {Γ Δ : Context} (h : Γ ⊆ Δ) (Λ : Context) :
    Γ + Λ ⊆ Δ + Λ := by
  intro x hx
  rcases Multiset.mem_add.mp hx with hΓ | hΛ
  · exact Multiset.mem_add.mpr (Or.inl (h hΓ))
  · exact Multiset.mem_add.mpr (Or.inr hΛ)

private theorem shift_subset {Γ Δ : Context} (h : Γ ⊆ Δ) : Γ⁺ ⊆ Δ⁺ := by
  exact Multiset.map_subset_map h

private theorem sub_left (Γ Δ : Context) : Γ ⊆ Γ + Δ :=
  fun _ h => Multiset.mem_add.mpr (Or.inl h)

private theorem sub_right (Γ Δ : Context) : Δ ⊆ Γ + Δ :=
  fun _ h => Multiset.mem_add.mpr (Or.inr h)

private theorem Search.weaken {Γ Δ : Context} (d : Search Γ) (h : Γ ⊆ Δ) : Search Δ := by
  induction d generalizing Δ with
  | truth hφ => exact .truth (h hφ)
  | identity r v h₁ h₂ => exact .identity r v (h h₁) (h h₂)
  | disj hφ _ ih => exact .disj (h hφ) (ih (subset_add h _))
  | conj hφ _ _ ih₁ ih₂ => exact .conj (h hφ) (ih₁ (subset_add h _)) (ih₂ (subset_add h _))
  | all hφ _ ih => exact .all (h hφ) (ih (subset_add (shift_subset h) _))
  | exs t hφ _ ih => exact .exs t (h hφ) (ih (subset_add h _))
  | cut φ _ _ ih₁ ih₂ => exact .cut φ (ih₁ (subset_add h _)) (ih₂ (subset_add h _))
  | premise a ha _ ih => exact .premise a ha (ih (subset_add h _))

private theorem search_of_derivation {Γ : Context} (d : Derivation Γ) : Search Γ := by
  induction d with
  | identity r v => exact .identity r v (by simp [Multiset.atom]) (by simp [Multiset.atom])
  | verum => exact .truth (by simp [Multiset.atom])
  | contraction _ h ih => exact ih.weaken h
  | @cut Γ φ Δ _ _ ih₁ ih₂ =>
    exact .cut φ (ih₁.weaken (subset_add (sub_left Γ Δ) _))
      (ih₂.weaken (subset_add (sub_right Γ Δ) _))
  | @or Γ φ ψ _ ih =>
    exact .disj (by simp [Multiset.atom]) (ih.weaken (subset_add (sub_left Γ _) _))
  | @and Γ φ ψ _ _ ih₁ ih₂ =>
    exact .conj (by simp [Multiset.atom])
      (ih₁.weaken (subset_add (sub_left Γ _) _)) (ih₂.weaken (subset_add (sub_left Γ _) _))
  | @all Γ φ _ ih =>
    exact .all (by simp [Multiset.atom]) (ih.weaken (subset_add (shift_subset (sub_left Γ _)) _))
  | @exs Γ φ t _ ih =>
    exact .exs t (by simp [Multiset.atom]) (ih.weaken (subset_add (sub_left Γ _) _))

private theorem discharge (A : Multiset SetTheorySentence) (hA : ∀ a ∈ A, a ∈ 𝗭𝗙𝗖)
    (Γ : Context) (d : Search (Γ + A.map negPremise)) : Search Γ := by
  induction A using Multiset.induction generalizing Γ with
  | empty => simpa using d
  | @cons a A ih =>
    apply Search.premise a (hA a (by simp))
    have hEq : (Γ + ⦃negPremise a⦄) + A.map negPremise = Γ + (a ::ₘ A).map negPremise := by
      simp [Multiset.atom, add_assoc, Multiset.singleton_add]
    exact ih (fun b hb => hA b (by simp [hb])) _ (hEq ▸ d)

private theorem search_of_provable {σ : SetTheorySentence}
    (h : Entailment.Provable 𝗭𝗙𝗖 σ) : Search ⦃Rewriting.emb σ⦄ := by
  rcases h with ⟨⟨A, hA, d⟩⟩
  apply discharge A hA
  have heq : (⦃σ⦄ + ∼A).map
      (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ) =
      (⦃Rewriting.emb σ⦄ : Context) + A.map negPremise := by
    change (⦃σ⦄ + A.map (∼·)).map (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ) = _
    simp only [Multiset.map_add, Multiset.atom, Multiset.map_singleton, Multiset.map_map]
    rfl
  exact search_of_derivation (heq ▸ d)


private theorem shift_q {n : ℕ} :
    (Rew.shift : SyntacticRew ℒₛₑₜ n n).q = Rew.shift := by
  apply DFunLike.ext
  intro t
  cases t with
  | bvar i => cases i using Fin.cases <;> rfl
  | fvar i => rfl
  | func f _ => exact Empty.elim f

private theorem emb_q {n : ℕ} :
    (Rew.emb : Rew ℒₛₑₜ Empty n ℕ n).q = Rew.emb := by
  apply DFunLike.ext
  intro t
  cases t with
  | bvar i => cases i using Fin.cases <;> rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

private theorem shift_term {n : ℕ} (t : Semiterm ℒₛₑₜ Empty n) :
    (Rew.shift : SyntacticRew ℒₛₑₜ n n) ((Rew.emb : Rew ℒₛₑₜ Empty n ℕ n) t) =
    (Rew.emb : Rew ℒₛₑₜ Empty n ℕ n) t := by
  cases t with
  | bvar i => rfl
  | fvar i => exact Empty.elim i
  | func f _ => exact Empty.elim f

private theorem shift_emb {n : ℕ} (φ : SetTheorySemisentence n) :
    Rewriting.shift (Rewriting.emb φ : Semiproposition ℒₛₑₜ n) = Rewriting.emb φ := by
  change Semiformula.rewAux Rew.shift (Semiformula.rewAux Rew.emb φ) =
    Semiformula.rewAux Rew.emb φ
  induction φ with
  | verum => rfl
  | falsum => rfl
  | rel r v =>
    exact congrArg (Semiformula.rel r) (funext fun i => shift_term (v i))
  | nrel r v =>
    exact congrArg (Semiformula.nrel r) (funext fun i => shift_term (v i))
  | and φ ψ ih₁ ih₂ => exact congrArg₂ Semiformula.and ih₁ ih₂
  | or φ ψ ih₁ ih₂ => exact congrArg₂ Semiformula.or ih₁ ih₂
  | all φ ih => simp only [Semiformula.rewAux, shift_q, emb_q, ih]
  | exs φ ih => simp only [Semiformula.rewAux, shift_q, emb_q, ih]

private theorem shifts_premises (A : Multiset SetTheorySentence) :
    (A.map negPremise)⁺ = A.map negPremise := by
  rw [Rewriting.shifts, Multiset.map_map]
  congr 1
  funext a
  exact shift_emb (∼a)

private theorem combine_mem {A B : Multiset SetTheorySentence}
    (hA : ∀ a ∈ A, a ∈ 𝗭𝗙𝗖) (hB : ∀ a ∈ B, a ∈ 𝗭𝗙𝗖) :
    ∀ a ∈ A + B, a ∈ 𝗭𝗙𝗖 := by
  intro a ha
  exact (Multiset.mem_add.mp ha).elim (hA a) (hB a)

private theorem derivation_of_search {Γ : Context} (d : Search Γ) :
    ∃ A : Multiset SetTheorySentence, (∀ a ∈ A, a ∈ 𝗭𝗙𝗖) ∧
      Nonempty (Derivation (Γ + A.map negPremise)) := by
  induction d with
  | truth h =>
    refine ⟨0, by simp, ⟨Derivation.contraction Derivation.verum ?_⟩⟩
    simpa [Multiset.atom] using h
  | identity r v h₁ h₂ =>
    refine ⟨0, by simp, ⟨Derivation.contraction (Derivation.identity r v) ?_⟩⟩
    intro x hx
    simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx
    rcases hx with rfl | rfl
    · exact Multiset.mem_add.mpr (Or.inl h₁)
    · exact Multiset.mem_add.mpr (Or.inl h₂)
  | @disj Γ φ ψ h _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    have d' : Derivation ((Γ + A.map negPremise) + ⦃φ, ψ⦄) := by
      simpa only [add_assoc, add_comm (⦃φ, ψ⦄ : Context)] using d
    refine ⟨A, hA, ⟨Derivation.contraction (Derivation.or d') ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = φ ⋎ ψ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @conj Γ φ ψ h _ _ ih₁ ih₂ =>
    obtain ⟨A, hA, ⟨d₁⟩⟩ := ih₁
    obtain ⟨B, hB, ⟨d₂⟩⟩ := ih₂
    let Δ := Γ + (A + B).map negPremise
    have h₁ : (Γ + ⦃φ⦄) + A.map negPremise ⊆ Δ + ⦃φ⦄ := by
      intro x hx
      simp only [Δ, Multiset.map_add, Multiset.mem_add] at hx ⊢
      tauto
    have h₂ : (Γ + ⦃ψ⦄) + B.map negPremise ⊆ Δ + ⦃ψ⦄ := by
      intro x hx
      simp only [Δ, Multiset.map_add, Multiset.mem_add] at hx ⊢
      tauto
    have dh := Derivation.and (Derivation.contraction d₁ h₁) (Derivation.contraction d₂ h₂)
    refine ⟨A + B, combine_mem hA hB, ⟨Derivation.contraction dh ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = φ ⋏ ψ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @all Γ φ h _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    have d' : Derivation ((Γ + A.map negPremise)⁺ + ⦃φ.free⦄) := by
      have hShift : (Γ + A.map negPremise)⁺ = Γ⁺ + A.map negPremise := by
        exact (Multiset.map_add _ _ _).trans (congrArg (Γ⁺ + ·) (shifts_premises A))
      rw [hShift]
      simpa only [add_assoc, add_comm (⦃φ.free⦄ : Context)] using d
    refine ⟨A, hA, ⟨Derivation.contraction (Derivation.all d') ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = ∀¹ φ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @exs Γ φ t h _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    have d' : Derivation ((Γ + A.map negPremise) + ⦃φ/[t]⦄) := by
      simpa only [add_assoc, add_comm (⦃φ/[t]⦄ : Context)] using d
    refine ⟨A, hA, ⟨Derivation.contraction (Derivation.exs d') ?_⟩⟩
    intro x hx
    rcases Multiset.mem_add.mp hx with hΓ | hφ
    · exact hΓ
    · have e : x = ∃¹ φ := by simpa [Multiset.atom] using hφ
      subst x
      exact Multiset.mem_add.mpr (Or.inl h)
  | @cut Γ φ _ _ ih₁ ih₂ =>
    obtain ⟨A, hA, ⟨d₁⟩⟩ := ih₁
    obtain ⟨B, hB, ⟨d₂⟩⟩ := ih₂
    have d₁' : Derivation ((Γ + A.map negPremise) + ⦃φ⦄) := by
      simpa only [add_assoc, add_comm (⦃φ⦄ : Context)] using d₁
    have d₂' : Derivation ((Γ + B.map negPremise) + ⦃∼φ⦄) := by
      simpa only [add_assoc, add_comm (⦃∼φ⦄ : Context)] using d₂
    refine ⟨A + B, combine_mem hA hB, ⟨Derivation.contraction (Derivation.cut d₁' d₂') ?_⟩⟩
    intro x hx
    simp only [Multiset.map_add, Multiset.mem_add] at hx ⊢
    tauto
  | @premise Γ a ha _ ih =>
    obtain ⟨A, hA, ⟨d⟩⟩ := ih
    refine ⟨⦃a⦄ + A, combine_mem (by simpa [Multiset.atom] using ha) hA, ⟨?_⟩⟩
    simpa [Multiset.atom, add_assoc] using d

private theorem search_iff_provable (σ : SetTheorySentence) :
    Search ⦃Rewriting.emb σ⦄ ↔ Entailment.Provable 𝗭𝗙𝗖 σ := by
  refine ⟨?_, search_of_provable⟩
  intro d
  obtain ⟨A, hA, ⟨d⟩⟩ := derivation_of_search d
  refine ⟨⟨A, hA, ?_⟩⟩
  change Derivation ((⦃σ⦄ + A.map (∼·)).map
    (Rewriting.emb : SetTheorySentence → Proposition ℒₛₑₜ))
  rw [Multiset.map_add, Multiset.map_map]
  exact d

private theorem search_of_closure {Γ : Context} (h : search Γ) : Search Γ :=
  h Search ⟨fun _ => Search.truth, fun _ _ => Search.identity,
    fun _ _ _ => Search.disj, fun _ _ _ => Search.conj, fun _ _ => Search.all,
    fun _ _ => Search.exs, fun _ => Search.cut, fun _ => Search.premise⟩

private theorem closure_of_search {Γ : Context} (d : Search Γ) : search Γ := by
  intro C hc
  rcases hc with ⟨top, ident, disj, conj, all, exs, cut, premise⟩
  induction d with
  | truth h => exact top _ h
  | identity r v h₁ h₂ => exact ident _ _ r v h₁ h₂
  | disj h _ ih => exact disj _ _ _ h ih
  | conj h _ _ ih₁ ih₂ => exact conj _ _ _ h ih₁ ih₂
  | all h _ ih => exact all _ _ h ih
  | exs t h _ ih => exact exs _ _ t h ih
  | cut φ _ _ ih₁ ih₂ => exact cut _ φ ih₁ ih₂
  | premise a ha _ ih => exact premise _ a ha ih

end OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory

theorem OMA.solution : OMA.R_Constant14_c14_le_7910_R1_H2_R2_H2_R2.H2 := by
  intro σ
  change OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2.search ⦃Rewriting.emb σ⦄ ↔ Entailment.Provable 𝗭𝗙𝗖 σ
  exact ⟨fun h => (OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2.search_iff_provable σ).mp (OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2.search_of_closure h),
    fun h => OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2.closure_of_search ((OMA.P_Constant14_c14_le_7910_R1_H2_R2_H2_R2_H2.search_iff_provable σ).mpr h)⟩
