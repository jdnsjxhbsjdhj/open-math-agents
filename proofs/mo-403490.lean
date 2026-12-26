import OMAStatements.S_mo_403490
import Mathlib

open OMA.S_mo_403490

private theorem sat_lift : ∀ {k : ℕ} (ρ : ℕ → ℕ) (φ : AForm k), sat ρ (liftForm φ) ↔ sat ρ φ
  | _, _, .eq _ _ => Iff.rfl
  | _, _, .bot => Iff.rfl
  | _, ρ, .not φ => not_congr (sat_lift ρ φ)
  | _, ρ, .and φ ψ => and_congr (sat_lift ρ φ) (sat_lift ρ ψ)
  | _, ρ, .or φ ψ => or_congr (sat_lift ρ φ) (sat_lift ρ ψ)
  | _, ρ, .imp φ ψ => imp_congr (sat_lift ρ φ) (sat_lift ρ ψ)
  | _, ρ, .all φ => forall_congr' fun n => sat_lift (consEnv n ρ) φ
  | _, ρ, .ex φ => exists_congr fun n => sat_lift (consEnv n ρ) φ
  | _, ρ, .truth φ => sat_lift ρ φ

private theorem comp_unique (T : ∀ k : ℕ, (ℕ → ℕ) → AForm k → Prop)
    (hT : IsCompositionalHierarchy T) :
    ∀ {k : ℕ} (ρ : ℕ → ℕ) (φ : AForm k), T k ρ φ ↔ sat ρ φ
  | k, ρ, .eq s t => (hT k).1 ρ s t
  | k, ρ, .bot => iff_of_false ((hT k).2.1 ρ) id
  | k, ρ, .not φ => ((hT k).2.2.1 ρ φ).trans (not_congr (comp_unique T hT ρ φ))
  | k, ρ, .and φ ψ => ((hT k).2.2.2.1 ρ φ ψ).trans (and_congr (comp_unique T hT ρ φ) (comp_unique T hT ρ ψ))
  | k, ρ, .or φ ψ => ((hT k).2.2.2.2.1 ρ φ ψ).trans (or_congr (comp_unique T hT ρ φ) (comp_unique T hT ρ ψ))
  | k, ρ, .imp φ ψ => ((hT k).2.2.2.2.2.1 ρ φ ψ).trans (imp_congr (comp_unique T hT ρ φ) (comp_unique T hT ρ ψ))
  | k, ρ, .all φ => ((hT k).2.2.2.2.2.2.1 ρ φ).trans (forall_congr' fun n => comp_unique T hT (consEnv n ρ) φ)
  | k, ρ, .ex φ => ((hT k).2.2.2.2.2.2.2.1 ρ φ).trans (exists_congr fun n => comp_unique T hT (consEnv n ρ) φ)
  | m + 1, ρ, .truth φ => ((hT (m + 1)).2.2.2.2.2.2.2.2 m rfl ρ φ).trans (comp_unique T hT ρ φ)

theorem OMA.solution : type_of% @OMA.S_mo_403490.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro k
    refine ⟨fun _ _ _ => Iff.rfl, fun _ => id, fun _ _ => Iff.rfl, fun _ _ _ => Iff.rfl,
      fun _ _ _ => Iff.rfl, fun _ _ _ => Iff.rfl, fun _ _ => Iff.rfl, fun _ _ => Iff.rfl, ?_⟩
    rintro m rfl _ _; exact Iff.rfl
  · intro T hT k ρ φ
    exact comp_unique T hT ρ φ
  · intro k ρ φ
    exact sat_lift ρ φ
  · intro k ρ φ h0 hstep n
    induction n with
    | zero => exact h0
    | succ n ih => exact hstep n ih
  · intro k T himp ρ φ ψ h1 h2
    exact (himp ρ φ ψ).mp h1 h2
  · intro k ρ φ
    exact ⟨fun h => (sat_lift ρ φ).mpr h, fun h => (sat_lift ρ φ).mp h⟩
