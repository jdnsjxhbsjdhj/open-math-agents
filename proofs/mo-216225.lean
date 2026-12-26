import OMAStatements.S_mo_216225

namespace OMA.Disproof_mo_216225

open OMA.S_mo_216225

private lemma exists_overlap {B : Type*} [CompleteBooleanAlgebra B]
    {ι : Type*} {x : B} (f : ι → B) (hx : x ≠ ⊥) (hle : x ≤ ⨆ i, f i) :
    ∃ i, f i ≠ ⊥ ∧ f i ⊓ x ≠ ⊥ := by
  have hex : ∃ i, f i ⊓ x ≠ ⊥ := by
    by_contra hall
    push_neg at hall
    have heq : (⨆ i, f i ⊓ x) = ⊥ := iSup_eq_bot.mpr hall
    rw [← iSup_inf_eq, inf_eq_right.mpr hle] at heq
    exact hx heq
  obtain ⟨i, hi⟩ := hex
  exact ⟨i, fun h => hi (by simp [h]), hi⟩

private lemma ne_bot_unique {B : Type*} [CompleteBooleanAlgebra B]
    {D : ComputableOrderData} {o : Ordinal} {p : B}
    {w : D.Domain → o.ToType → B} (h : IsIsoName D o p w) :
    ∀ (b₁ : o.ToType) (a : D.Domain) (b₂ : o.ToType),
      b₁ < b₂ → w a b₁ ≠ ⊥ → w a b₂ ≠ ⊥ → False := by
  intro b₁
  induction b₁ using WellFoundedLT.induction with
  | ind b₁ ih =>
    intro a b₂ hlt h₁ h₂
    have hle (b : o.ToType) : w a b ≤ p :=
      (le_iSup (w a) b).trans_eq (h.rows a)
    obtain ⟨a', ha', hac⟩ := exists_overlap (fun a' => w a' b₁) h₂
      ((hle b₂).trans_eq (h.columns b₁).symm)
    have hDlt : D.lt a' a := (h.compatible hac).2.mpr hlt
    obtain ⟨b', hb', hbc⟩ := exists_overlap (w a') h₁
      ((hle b₁).trans_eq (h.rows a').symm)
    have hb'lt : b' < b₁ := (h.compatible hbc).2.mp hDlt
    exact ih b' hb'lt a' b₁ hb'lt hb' ha'

private lemma countable_of_forceableRecursive {B : Type*} [CompleteBooleanAlgebra B]
    {o : Ordinal} (h : ForceableRecursive (B := B) o) : Countable o.ToType := by
  rcases h with ⟨D, p, w, hp, hiso⟩
  have hex : ∀ b : o.ToType, ∃ a : D.Domain, w a b ≠ ⊥ := by
    intro b
    by_contra hall
    push_neg at hall
    exact hp ((hiso.columns b).symm.trans (iSup_eq_bot.mpr hall))
  choose f hf using hex
  have hinj : Function.Injective (fun b : o.ToType => (f b).val) := by
    intro b₁ b₂ heq
    have hf_eq : f b₁ = f b₂ := Subtype.ext heq
    rcases lt_trichotomy b₁ b₂ with hlt | rfl | hgt
    · exact (ne_bot_unique hiso b₁ (f b₁) b₂ hlt (hf b₁) (hf_eq ▸ hf b₂)).elim
    · rfl
    · exact (ne_bot_unique hiso b₂ (f b₂) b₁ hgt (hf b₂) (hf_eq.symm ▸ hf b₁)).elim
  exact hinj.countable

end OMA.Disproof_mo_216225

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_216225.main) := by
  intro hmain
  rcases hmain (Cardinal.aleph 1).ord with ⟨B, alg, hrec⟩
  letI := OMA.Disproof_mo_216225.countable_of_forceableRecursive hrec
  have hle : Cardinal.mk (Cardinal.aleph 1).ord.ToType ≤ Cardinal.aleph0 :=
    Cardinal.mk_le_aleph0
  rw [Cardinal.mk_ord_toType] at hle
  exact Cardinal.aleph0_lt_aleph_one.not_ge hle
