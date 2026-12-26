import OMAStatements.S_mo_439113
import Mathlib

namespace OMA_Helpers
open Function OMA.S_mo_439113

variable {M : Type} {E : M → M → Prop}

/-- A predicate on assignments given by a formula. -/
def D (E : M → M → Prop) (P : (ℕ → M) → Prop) : Prop := ∃ φ, ∀ e, Sat E φ e ↔ P e

lemma D_mem (i k : ℕ) : D E fun e => E (e i) (e k) := ⟨.mem i k, fun _ => Iff.rfl⟩
lemma D_eq (i k : ℕ) : D E fun e => e i = e k := ⟨.eq i k, fun _ => Iff.rfl⟩
lemma D_not {P : (ℕ → M) → Prop} (h : D E P) : D E fun e => ¬ P e := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.neg φ, fun e => by simp [Sat, h]⟩
lemma D_and {P Q : (ℕ → M) → Prop} (h : D E P) (h' : D E Q) : D E fun e => P e ∧ Q e := by
  obtain ⟨φ, h⟩ := h
  obtain ⟨ψ, h'⟩ := h'
  exact ⟨.and φ ψ, fun e => by simp [Sat, h, h']⟩
lemma D_congr {P Q : (ℕ → M) → Prop} (h : D E P) (h' : ∀ e, P e ↔ Q e) : D E Q := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ, fun e => (h e).trans (h' e)⟩
lemma D_or {P Q : (ℕ → M) → Prop} (h : D E P) (h' : D E Q) : D E fun e => P e ∨ Q e :=
  D_congr (D_not (D_and (D_not h) (D_not h'))) fun e => by tauto
lemma D_imp {P Q : (ℕ → M) → Prop} (h : D E P) (h' : D E Q) : D E fun e => P e → Q e :=
  D_congr (D_not (D_and h (D_not h'))) fun e => by tauto
lemma D_iff {P Q : (ℕ → M) → Prop} (h : D E P) (h' : D E Q) : D E fun e => (P e ↔ Q e) :=
  D_congr (D_and (D_imp h h') (D_imp h' h)) fun e => by tauto
lemma D_all (m : ℕ) {P : M → (ℕ → M) → Prop} (h : D E fun e => P (e m) e)
    (hf : ∀ x y e, P x (update e m y) ↔ P x e := by
      intros; simp (disch := omega) only [update_of_ne]) : D E fun e => ∀ x, P x e := by
  obtain ⟨φ, h⟩ := h
  exact ⟨.all m φ, fun e => by simp [Sat, h, hf]⟩
lemma D_ex (m : ℕ) {P : M → (ℕ → M) → Prop} (h : D E fun e => P (e m) e)
    (hf : ∀ x y e, P x (update e m y) ↔ P x e := by
      intros; simp (disch := omega) only [update_of_ne]) : D E fun e => ∃ x, P x e :=
  D_congr (D_not (D_all m (P := fun x e => ¬ P x e) (D_not h) fun x y e => not_congr (hf x y e)))
    fun e => by simp

lemma D_IsP (a b c : ℕ) : D E fun e => IsP E (e a) (e b) (e c) := by
  unfold IsP
  refine D_all (a+b+c+1) ?_
  exact D_iff (D_mem _ _) (D_or (D_eq _ _) (D_eq _ _))

lemma D_OP (a b c : ℕ) : D E fun e => OP E (e a) (e b) (e c) := by
  unfold OP
  refine D_ex (a+b+c+1) ?_
  refine D_ex (a+b+c+2) ?_
  exact D_and (D_IsP _ _ _) (D_and (D_IsP _ _ _) (D_IsP _ _ _))

lemma D_In (a b c : ℕ) : D E fun e => In E (e a) (e b) (e c) := by
  unfold In
  refine D_ex (a+b+c+1) ?_
  exact D_and (D_OP _ _ _) (D_mem _ _)

lemma D_Ord (a : ℕ) : D E fun e => OMA.S_mo_439113.Ord E (e a) := by
  unfold OMA.S_mo_439113.Ord
  refine D_and ?_ ?_
  · refine D_all (a+1) ?_
    refine D_imp (D_mem _ _) ?_
    refine D_all (a+2) ?_
    exact D_imp (D_mem _ _) (D_mem _ _)
  · refine D_all (a+1) ?_
    refine D_all (a+2) ?_
    exact D_imp (D_mem _ _) (D_imp (D_mem _ _) (D_or (D_mem _ _) (D_or (D_eq _ _) (D_mem _ _))))

lemma D_InStage (a b : ℕ) : D E fun e => InStage E (e a) (e b) := by
  unfold InStage
  refine D_ex (a+b+1) ?_
  refine D_ex (a+b+2) ?_
  refine D_and (D_mem _ _) (D_and ?_ (D_and ?_ ?_))
  · refine D_all (a+b+3) ?_
    refine D_imp (D_mem _ _) ?_
    refine D_all (a+b+4) ?_
    exact D_imp (D_mem _ _) (D_mem _ _)
  · refine D_all (a+b+3) ?_
    refine D_imp (D_mem _ _) ?_
    refine D_ex (a+b+4) ?_
    exact D_and (D_mem _ _) (D_In _ _ _)
  · refine D_all (a+b+3) ?_
    refine D_all (a+b+4) ?_
    refine D_all (a+b+5) ?_
    refine D_all (a+b+6) ?_
    exact D_imp (D_mem _ _) (D_imp (D_mem _ _) (D_imp (D_In _ _ _) (D_imp (D_In _ _ _)
      (D_mem _ _))))

lemma D_HasChoice (a : ℕ) : D E fun e => HasChoice E (e a) := by
  unfold HasChoice
  refine D_ex (a+1) ?_
  refine D_all (a+2) ?_
  refine D_imp (D_mem _ _) (D_imp ?_ ?_)
  · exact D_ex (a+3) (D_mem _ _)
  · refine D_ex (a+3) ?_
    refine D_and (D_mem _ _) ?_
    refine D_all (a+4) ?_
    exact D_iff (D_In _ _ _) (D_eq _ _)

lemma D_ChoiceAt (a : ℕ) : D E fun e => ChoiceAt E (e a) := by
  unfold ChoiceAt
  refine D_all (a+1) ?_
  refine D_imp ?_ (D_HasChoice _)
  refine D_all (a+2) ?_
  exact D_imp (D_mem _ _) (D_InStage _ _)

lemma D_below (a : ℕ) : D E fun e => ∀ β, E β (e a) → ChoiceAt E β := by
  refine D_all (a+1) ?_
  exact D_imp (D_mem _ _) (D_ChoiceAt _)

lemma D.elem {P : (ℕ → M) → Prop} (h : D E P) {j : M → M} (hj : Elementary E j) (e : ℕ → M) :
    P (j ∘ e) ↔ P e := by
  obtain ⟨φ, h⟩ := h
  rw [← h, ← h]
  exact hj φ e

lemma irrefl (h : ZF E) (a : M) : ¬ E a a := by
  intro ha
  obtain ⟨p, hp⟩ := h.pairing a a
  obtain ⟨x, hx, hy⟩ := h.foundation p ⟨a, (hp a).2 (Or.inl rfl)⟩
  have hxa : x = a := by simpa using (hp x).1 hx
  subst hxa
  exact hy x ha hx

lemma inter_mem (h : ZF E) {a b c : M} (ha : OMA.S_mo_439113.Ord E a)
    (hb : OMA.S_mo_439113.Ord E b)
    (hc : ∀ q, E q c ↔ E q a ∧ E q b) : c = a ∨ E c a := by
  obtain ⟨d, hd⟩ := h.separation (.neg (.mem 0 1)) (fun _ => b) 0 a
  have hd' : ∀ q, E q d ↔ E q a ∧ ¬ E q b := by
    intro q
    simpa [Sat] using hd q
  by_cases hne : ∃ x, E x d
  · right
    obtain ⟨x, hx, hm⟩ := h.foundation d hne
    obtain ⟨hxa, hxb⟩ := (hd' x).1 hx
    have : c = x := by
      refine h.ext _ _ fun y => ⟨fun hy => ?_, fun hy => ?_⟩
      · obtain ⟨hya, hyb⟩ := (hc y).1 hy
        rcases ha.2 y x hya hxa with h1 | h1 | h1
        · exact h1
        · exact absurd (h1 ▸ hyb) hxb
        · exact absurd (hb.1 y hyb x h1) hxb
      · have hya := ha.1 x hxa y hy
        refine (hc y).2 ⟨hya, ?_⟩
        by_contra hyb
        exact hm y hy ((hd' y).2 ⟨hya, hyb⟩)
    rwa [this]
  · left
    refine h.ext _ _ fun y => ⟨fun hy => ((hc y).1 hy).1, fun hy => (hc y).2 ⟨hy, ?_⟩⟩
    by_contra hyb
    exact hne ⟨y, (hd' y).2 ⟨hy, hyb⟩⟩

lemma tri (h : ZF E) {a b : M} (ha : OMA.S_mo_439113.Ord E a) (hb : OMA.S_mo_439113.Ord E b) :
    E a b ∨ a = b ∨ E b a := by
  obtain ⟨c, hc⟩ := h.separation (.mem 0 1) (fun _ => b) 0 a
  have hc' : ∀ q, E q c ↔ E q a ∧ E q b := by
    intro q
    simpa [Sat] using hc q
  rcases inter_mem h ha hb hc' with h1 | h1 <;>
    rcases inter_mem h hb ha (fun q => (hc' q).trans and_comm) with h2 | h2
  · exact Or.inr (Or.inl (h1.symm.trans h2))
  · exact Or.inl (h1 ▸ h2)
  · exact Or.inr (Or.inr (h2 ▸ h1))
  · exact absurd ((hc' c).2 ⟨h1, h2⟩) (irrefl h c)

end OMA_Helpers

open OMA_Helpers OMA.S_mo_439113 in
theorem OMA.solution : type_of% @OMA.S_mo_439113.main := by
  intro M E hZ j κ hj hκ
  obtain ⟨hO, hne, hfix⟩ := hκ
  have jmem : ∀ a b, E (j a) (j b) ↔ E a b := fun a b =>
    (D_mem (E := E) 0 1).elem hj (fun n => if n = 0 then a else b)
  have jOrd : ∀ a, OMA.S_mo_439113.Ord E (j a) ↔ OMA.S_mo_439113.Ord E a := fun a =>
    (D_Ord (E := E) 0).elem hj (fun _ => a)
  have jCh : ∀ a, ChoiceAt E (j a) ↔ ChoiceAt E a := fun a =>
    (D_ChoiceAt (E := E) 0).elem hj (fun _ => a)
  have jB : ∀ a, (∀ β, E β (j a) → ChoiceAt E β) ↔ (∀ β, E β a → ChoiceAt E β) := fun a =>
    (D_below (E := E) 0).elem hj (fun _ => a)
  have hlt : E κ (j κ) := by
    rcases tri hZ hO ((jOrd κ).2 hO) with h | h | h
    · exact h
    · exact absurd h.symm hne
    · have h1 := (jmem _ _).2 h
      rw [hfix _ h] at h1
      exact absurd h1 (irrefl hZ _)
  refine ⟨fun hc n => ?_, fun η hη hn hb => ?_⟩
  · have hB : ∀ n : ℕ, ∀ β, E β (j^[n] κ) → ChoiceAt E β := by
      intro n
      induction n with
      | zero => exact hc
      | succ n ih => rw [Function.iterate_succ_apply']; exact (jB _).2 ih
    have hC : ∀ n : ℕ, ChoiceAt E (j^[n] κ) := by
      intro n
      induction n with
      | zero => exact hB 1 κ hlt
      | succ n ih => rw [Function.iterate_succ_apply']; exact (jCh _).2 ih
    exact ⟨hC n, hB n⟩
  · have hje : j η = η := by
      rcases tri hZ ((jOrd η).2 hη) hη with h | h | h
      · exact absurd ((jCh η).1 (hb _ h)) hn
      · exact h
      · exact absurd ((jB η).2 hb _ h) hn
    refine ⟨hje, ?_⟩
    rcases tri hZ hη hO with h | h | h
    · exact Or.inl h
    · exact absurd (h ▸ hje) hne
    · right
      intro n
      induction n with
      | zero => exact h
      | succ n ih =>
        rw [Function.iterate_succ_apply', ← hje]
        exact (jmem _ _).2 ih
