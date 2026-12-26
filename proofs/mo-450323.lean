import OMAStatements.S_mo_450323

namespace OMA.P_mo_450323

open OMA.S_mo_450323 Judgement
open Nat.Partrec (Code)

/-! ### A model: all terms are natural numbers, identity types are truth values -/

open Classical in
noncomputable def val (ρ : ℕ → ℕ) : Tm → ℕ
  | .var i => ρ i
  | .zero => 0
  | .succ a => val ρ a + 1
  | .run c _ => if (c.eval 0).Dom then 0 else 1
  | .refl _ => 0

def holds (ρ : ℕ → ℕ) : Ty → Prop
  | .N => True
  | .Id _ a b => val ρ a = val ρ b

def Sat (ρ : ℕ → ℕ) (Γ : List Ty) : Prop := ∀ (i : ℕ) (A : Ty), Γ[i]? = some A → holds ρ (A.lift (i + 1))

def Sem : Judgement → Prop
  | ctx _ => True
  | ty _ _ => True
  | tm Γ _ A => ∀ ρ, Sat ρ Γ → holds ρ A
  | tyEq Γ A B => ∀ ρ, Sat ρ Γ → (holds ρ A ↔ holds ρ B)
  | tmEq Γ a b _ => ∀ ρ, Sat ρ Γ → val ρ a = val ρ b

lemma halts_iff (c : Code) : (c.eval 0).Dom ↔ ∃ k, (Code.evaln k c 0).isSome = true := by
  constructor
  · intro h
    obtain ⟨k, hk⟩ := Code.evaln_complete.1 (Part.get_mem h)
    exact ⟨k, Option.isSome_iff_exists.2 ⟨_, hk⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨x, hx⟩ := Option.isSome_iff_exists.1 hk
    exact Part.dom_iff_mem.2 ⟨x, Code.evaln_sound hx⟩

lemma sound {ext : Bool} {J : Judgement} (h : Der ext J) : Sem J := by
  induction h with
  | nil => trivial
  | cons => trivial
  | nat => trivial
  | id => trivial
  | var _ hi _ => exact fun ρ hρ => hρ _ _ hi
  | zero => exact fun _ _ => trivial
  | succ => exact fun _ _ => trivial
  | run => exact fun _ _ => trivial
  | refl => exact fun _ _ => rfl
  | conv _ _ h1 h2 => exact fun ρ hρ => (h2 ρ hρ).1 (h1 ρ hρ)
  | tyRefl => exact fun _ _ => Iff.rfl
  | tySymm _ h => exact fun ρ hρ => (h ρ hρ).symm
  | tyTrans _ _ h1 h2 => exact fun ρ hρ => (h1 ρ hρ).trans (h2 ρ hρ)
  | idCongr _ _ _ _ h1 h2 =>
    intro ρ hρ
    change val ρ _ = val ρ _ ↔ val ρ _ = val ρ _
    rw [h1 ρ hρ, h2 ρ hρ]
  | tmRefl => exact fun _ _ => rfl
  | tmSymm _ h => exact fun ρ hρ => (h ρ hρ).symm
  | tmTrans _ _ h1 h2 => exact fun ρ hρ => (h1 ρ hρ).trans (h2 ρ hρ)
  | eqConv _ _ h _ => exact h
  | succCongr _ h => exact fun ρ hρ => congrArg (· + 1) (h ρ hρ)
  | runCongr => exact fun _ _ => rfl
  | reflCongr => exact fun _ _ => rfl
  | runStep => exact fun _ _ => rfl
  | runStop c k _ hk _ => exact fun ρ _ => if_pos ((halts_iff c).2 ⟨k, hk⟩)
  | reflection _ _ h => exact h

lemma sat_nil (ρ : ℕ → ℕ) : Sat ρ [] := fun i A h => by simp at h

lemma num_nat (ext : Bool) (k : ℕ) : Der ext (tm [] (num k) .N) := by
  induction k with
  | zero => exact .zero .nil
  | succ k ih => exact .succ ih

lemma run_chain (ext : Bool) (c : Code) (k : ℕ) :
    Der ext (tmEq [] (.run c .zero) (.run c (num k)) .N) := by
  induction k with
  | zero => exact .tmRefl (.run c (.zero .nil))
  | succ k ih => exact .tmTrans ih (.runStep c (num_nat ext k))

lemma halts (ext : Bool) (c : Code) :
    Der ext (tm [] (.refl .zero) (.Id .N (.run c .zero) .zero)) ↔ (c.eval 0).Dom := by
  constructor
  · intro h
    have h1 : val (fun _ => 0) (.run c .zero) = 0 := sound h _ (sat_nil _)
    by_contra hc
    simp [val, hc] at h1
  · intro h
    obtain ⟨k, hk⟩ := (halts_iff c).1 h
    have h0 : Der ext (tm [] .zero .N) := .zero .nil
    exact .conv (.refl h0) (.idCongr (.tyRefl (.nat .nil))
      (.tmSymm (.tmTrans (run_chain ext c k) (.runStop c k .nil hk))) (.tmRefl h0))

lemma type_iff (ext : Bool) (c : Code) :
    Der ext (ty [] (.Id (.Id .N (.run c .zero) .zero) (.refl .zero) (.refl .zero))) ↔ (c.eval 0).Dom := by
  rw [← halts ext]
  constructor
  · intro h
    cases h with
    | id _ h _ => exact h
  · intro h
    have h0 : Der ext (tm [] .zero .N) := .zero .nil
    exact .id (.id (.nat .nil) (.run c h0) h0) h h

theorem solution : type_of% @OMA.S_mo_450323.main := by
  intro ext
  refine ⟨halts ext, ?_, ?_, ?_⟩
  · intro h
    exact ComputablePred.halting_problem 0 (h.of_eq (halts ext))
  · intro h
    exact ComputablePred.halting_problem 0 (h.of_eq (type_iff ext))
  · intro t h
    have h1 : val (fun _ => 0) .zero = val (fun _ => 0) (.succ .zero) := sound h _ (sat_nil _)
    simp [val] at h1

end OMA.P_mo_450323

theorem OMA.solution : type_of% @OMA.S_mo_450323.main := OMA.P_mo_450323.solution
