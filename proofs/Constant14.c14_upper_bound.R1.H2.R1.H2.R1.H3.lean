import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1

-- One-sided LK lemmas through provable_mp adapted from @Narden91’s
-- Constant14.c14_upper_bound.R1.H2.R1, based on @tkaiman’s c14_le_432.R1.
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
namespace SentenceMap
/- ## Step 1: Negation Involution and Rewriting Lemmas for `FFL.FirstOrder.Semiformula` -/

private lemma neg_neg_sf {L : FFL.FirstOrder.Language} {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula L ξ n), ∼(∼φ) = φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ ψ => by
    change Semiformula.and (∼(∼φ)) (∼(∼ψ)) = Semiformula.and φ ψ
    rw [neg_neg_sf φ, neg_neg_sf ψ]
  | _, .or φ ψ => by
    change Semiformula.or (∼(∼φ)) (∼(∼ψ)) = Semiformula.or φ ψ
    rw [neg_neg_sf φ, neg_neg_sf ψ]
  | _, .all φ => by
    change Semiformula.all (∼(∼φ)) = Semiformula.all φ
    rw [neg_neg_sf φ]
  | _, .exs φ => by
    change Semiformula.exs (∼(∼φ)) = Semiformula.exs φ
    rw [neg_neg_sf φ]

private lemma rew_func {L : FFL.FirstOrder.Language} {ξ₁ ξ₂ : Type*} {n₁ n₂ k : ℕ}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (f : L.Func k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (Semiterm.func f v) = Semiterm.func f (fun i => ω (v i)) :=
  ω.func'' f v

private lemma rewAux_comp {L : FFL.FirstOrder.Language} {n₁ n₂ n₃ : ℕ}
    (ω₂ : SyntacticRew L n₂ n₃) (ω₁ : SyntacticRew L n₁ n₂)
    (φ : Semiproposition L n₁) :
    Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ) =
      Semiformula.rewAux (ω₂.comp ω₁) φ := by
  have hq : ∀ {m₁ m₂ m₃ : ℕ} (τ₂ : SyntacticRew L m₂ m₃) (τ₁ : SyntacticRew L m₁ m₂),
      τ₂.q.comp τ₁.q = (τ₂.comp τ₁).q := by
    intro m₁ m₂ m₃ τ₂ τ₁
    have hterm : ∀ t : Semiterm L ℕ (m₁ + 1),
        (τ₂.q.comp τ₁.q) t = (τ₂.comp τ₁).q t := by
      have hbshift : ∀ {k₁ k₂ : ℕ} (σ : SyntacticRew L k₁ k₂) (s : Semiterm L ℕ k₁),
          σ.q (Rew.bShift s) = Rew.bShift (σ s) := by
        intro k₁ k₂ σ s
        induction s with
        | bvar x => rfl
        | fvar x => rfl
        | func f v ih =>
          rw [rew_func Rew.bShift, rew_func σ.q, rew_func σ, rew_func Rew.bShift]
          congr 1; funext i; exact ih i
      intro t
      induction t with
      | bvar x =>
        cases x using Fin.cases with
        | zero => rfl
        | succ i =>
          change τ₂.q (Rew.bShift (τ₁ #i)) = Rew.bShift (τ₂ (τ₁ #i))
          exact hbshift τ₂ (τ₁ #i)
      | fvar x =>
        change τ₂.q (Rew.bShift (τ₁ &x)) = Rew.bShift (τ₂ (τ₁ &x))
        exact hbshift τ₂ (τ₁ &x)
      | func f v ih =>
        rw [rew_func (τ₂.q.comp τ₁.q), rew_func (τ₂.comp τ₁).q]
        congr 1; funext i; exact ih i
    exact DFunLike.coe_injective (funext hterm)
  induction φ generalizing n₂ n₃ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change Semiformula.and (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₁))
        (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₂)) =
      Semiformula.and (Semiformula.rewAux (ω₂.comp ω₁) φ₁) (Semiformula.rewAux (ω₂.comp ω₁) φ₂)
    rw [ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change Semiformula.or (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₁))
        (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₂)) =
      Semiformula.or (Semiformula.rewAux (ω₂.comp ω₁) φ₁) (Semiformula.rewAux (ω₂.comp ω₁) φ₂)
    rw [ih₁, ih₂]
  | all φ ih =>
    change Semiformula.all (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ)) =
      Semiformula.all (Semiformula.rewAux (ω₂.comp ω₁).q φ)
    rw [ih, hq]
  | exs φ ih =>
    change Semiformula.exs (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ)) =
      Semiformula.exs (Semiformula.rewAux (ω₂.comp ω₁).q φ)
    rw [ih, hq]

private lemma subst_zero_shift_q_eq_free {L : FFL.FirstOrder.Language} (φ : Semiproposition L 1) :
    (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ φ)) = φ.free := by
  have heq : (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0)).comp (Rew.shift (L := L) (n := 0)).q =
      Rew.free (L := L) (n := 0) := by
    apply DFunLike.coe_injective
    funext t
    induction t with
    | bvar x =>
      fin_cases x
      rfl
    | fvar m => rfl
    | func f v ih =>
      rw [rew_func ((Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0)).comp
        (Rew.shift (L := L) (n := 0)).q), rew_func (Rew.free (L := L) (n := 0))]
      congr 1; funext i; exact ih i
  change Semiformula.rewAux _ (Semiformula.rewAux _ φ) = Semiformula.rewAux _ φ
  rw [rewAux_comp, heq]

/- ## Step 2: One-Sided Tait/Gentzen Sequent Calculus (`Derivation`) Derived Rules -/

private lemma neg_em {L : FFL.FirstOrder.Language} (φ : Proposition L) :
    Nonempty (Derivation ⦃φ, ∼φ⦄) := by
  let fSize : {n : ℕ} → Semiproposition L n → ℕ :=
    fun {n} ψ =>
      @Semiformula.rec L ℕ (fun _ _ => ℕ)
        0 0 (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ a b => a + b + 1) (fun _ _ a b => a + b + 1)
        (fun _ a => a + 1) (fun _ a => a + 1) n ψ
  have fSize_rewAux : ∀ {n₁ n₂ : ℕ} (ω : SyntacticRew L n₁ n₂) (ψ : Semiproposition L n₁),
      fSize (Semiformula.rewAux ω ψ) = fSize ψ := by
    intro n₁ n₂ ω ψ
    induction ψ generalizing n₂ with
    | verum => rfl
    | falsum => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (Semiformula.rewAux ω ψ₁) + fSize (Semiformula.rewAux ω ψ₂) + 1 =
        fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (Semiformula.rewAux ω ψ₁) + fSize (Semiformula.rewAux ω ψ₂) + 1 =
        fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | all ψ₁ ih =>
      change fSize (Semiformula.rewAux ω.q ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
    | exs ψ₁ ih =>
      change fSize (Semiformula.rewAux ω.q ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
  have fSize_neg : ∀ {n : ℕ} (ψ : Semiproposition L n), fSize (∼ψ) = fSize ψ := by
    intro n ψ
    induction ψ with
    | verum => rfl
    | falsum => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (∼ψ₁) + fSize (∼ψ₂) + 1 = fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (∼ψ₁) + fSize (∼ψ₂) + 1 = fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | all ψ₁ ih =>
      change fSize (∼ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
    | exs ψ₁ ih =>
      change fSize (∼ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
  have aux : ∀ (k : ℕ) (ψ : Proposition L), fSize ψ ≤ k → Nonempty (Derivation ⦃ψ, ∼ψ⦄) := by
    intro k
    induction k with
    | zero =>
      intro ψ h
      cases ψ with
      | verum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inl hx)⟩
      | falsum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inr hx)⟩
      | rel r v => exact ⟨Derivation.identity r v⟩
      | nrel r v =>
        exact ⟨Derivation.contraction (Derivation.identity r v) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | and ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ 0 at h; omega
      | or ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ 0 at h; omega
      | all ψ₁ =>
        change fSize ψ₁ + 1 ≤ 0 at h; omega
      | exs ψ₁ =>
        change fSize ψ₁ + 1 ≤ 0 at h; omega
    | succ k ih =>
      intro ψ h
      cases ψ with
      | verum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inl hx)⟩
      | falsum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inr hx)⟩
      | rel r v => exact ⟨Derivation.identity r v⟩
      | nrel r v =>
        exact ⟨Derivation.contraction (Derivation.identity r v) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | and ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ k + 1 at h
        obtain ⟨d1⟩ := ih ψ₁ (by omega)
        obtain ⟨d2⟩ := ih ψ₂ (by omega)
        have dφ : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
          Derivation.contraction d1 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inl rfl))
        have dψ : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
          Derivation.contraction d2 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inr rfl))
        have dand : Derivation (⦃ψ₁ ⋏ ψ₂⦄ + ⦃∼ψ₁, ∼ψ₂⦄) :=
          Derivation.contraction (Derivation.and dφ dψ) (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact ⟨Derivation.or dand⟩
      | or ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ k + 1 at h
        obtain ⟨d1⟩ := ih ψ₁ (by omega)
        obtain ⟨d2⟩ := ih ψ₂ (by omega)
        have dφ : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
          Derivation.contraction d1 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have dψ : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
          Derivation.contraction d2 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl)
        have dand : Derivation (⦃∼ψ₁ ⋏ ∼ψ₂⦄ + ⦃ψ₁, ψ₂⦄) :=
          Derivation.contraction (Derivation.and dφ dψ) (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact ⟨Derivation.contraction (Derivation.or dand) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | all ψ₁ =>
        change fSize ψ₁ + 1 ≤ k + 1 at h
        have hψ : fSize ψ₁.free ≤ k := by
          have hsz : fSize ψ₁.free = fSize ψ₁ := fSize_rewAux _ ψ₁
          omega
        obtain ⟨d0⟩ := ih ψ₁.free hψ
        have hneg_eq : (Rew.shift.q ▹ ∼ψ₁)/[&0] = ∼ψ₁.free := by
          have h1 : (Rew.shift.q ▹ ∼ψ₁) = ∼(Rew.shift.q ▹ ψ₁) :=
            (Rewriting.app Rew.shift.q).map_neg' ψ₁
          rw [h1]
          have h2 : (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ ∼(Rew.shift.q ▹ ψ₁)) =
              ∼(Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ ψ₁)) :=
            (Rewriting.app (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0))).map_neg' _
          change (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ ∼(Rew.shift.q ▹ ψ₁)) = _
          rw [h2, subst_zero_shift_q_eq_free]
        have d1 : Derivation (⦃ψ₁.free⦄ + ⦃(Rew.shift.q ▹ ∼ψ₁)/[&0]⦄) := by
          rw [hneg_eq]; exact d0
        have dexs : Derivation (⦃ψ₁.free⦄ + ⦃∃¹ (Rew.shift.q ▹ ∼ψ₁)⦄) := Derivation.exs d1
        have hsh : (⦃∃¹ (∼ψ₁)⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ∼ψ₁)⦄ := by
          change Multiset.map Rewriting.shift {∃¹ (∼ψ₁)} = {∃¹ (Rew.shift.q ▹ ∼ψ₁)}
          simp [Rewriting.app_exs]
        have d2 : Derivation ((⦃∃¹ (∼ψ₁)⦄ : Sequent L)⁺ + ⦃ψ₁.free⦄) := by
          rw [hsh]
          exact Derivation.contraction dexs (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            exact hx.symm)
        have dall : Derivation (⦃∃¹ (∼ψ₁)⦄ + ⦃∀¹ ψ₁⦄) := Derivation.all d2
        exact ⟨Derivation.contraction dall (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | exs ψ₁ =>
        change fSize ψ₁ + 1 ≤ k + 1 at h
        have hψ : fSize (∼ψ₁).free ≤ k := by
          have hsz : fSize (∼ψ₁).free = fSize (∼ψ₁) := fSize_rewAux _ (∼ψ₁)
          have hnsz : fSize (∼ψ₁) = fSize ψ₁ := fSize_neg ψ₁
          omega
        obtain ⟨d0⟩ := ih (∼ψ₁).free hψ
        have hpos_eq : (Rew.shift.q ▹ ψ₁)/[&0] = ∼(∼ψ₁).free := by
          have hfree_neg : (∼ψ₁).free = ∼(ψ₁.free) := (Rewriting.app Rew.free).map_neg' ψ₁
          rw [hfree_neg, neg_neg_sf]
          exact subst_zero_shift_q_eq_free ψ₁
        have d1 : Derivation (⦃(∼ψ₁).free⦄ + ⦃(Rew.shift.q ▹ ψ₁)/[&0]⦄) := by
          rw [hpos_eq]; exact d0
        have dexs : Derivation (⦃(∼ψ₁).free⦄ + ⦃∃¹ (Rew.shift.q ▹ ψ₁)⦄) := Derivation.exs d1
        have hsh : (⦃∃¹ ψ₁⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ψ₁)⦄ := by
          change Multiset.map Rewriting.shift {∃¹ ψ₁} = {∃¹ (Rew.shift.q ▹ ψ₁)}
          simp [Rewriting.app_exs]
        have d2 : Derivation ((⦃∃¹ ψ₁⦄ : Sequent L)⁺ + ⦃(∼ψ₁).free⦄) := by
          rw [hsh]
          exact Derivation.contraction dexs (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            exact hx.symm)
        exact ⟨Derivation.all d2⟩
  exact aux (fSize φ) φ le_rfl

private lemma deriv_or_inv {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋎ ψ⦄)) : Nonempty (Derivation (Γ + ⦃φ, ψ⦄)) := by
  obtain ⟨emφ⟩ := neg_em φ
  obtain ⟨emψ⟩ := neg_em ψ
  have dφ : Derivation (⦃φ, ψ⦄ + ⦃∼φ⦄) :=
    Derivation.contraction emφ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr rfl)
  have dψ : Derivation (⦃φ, ψ⦄ + ⦃∼ψ⦄) :=
    Derivation.contraction emψ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  exact ⟨Derivation.cut d (Derivation.and dφ dψ)⟩

private lemma emb_neg (φ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (∼φ) : Proposition ℒₛₑₜ) = ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_neg' φ

private lemma emb_and (φ ψ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (φ ⋏ ψ) : Proposition ℒₛₑₜ) =
      (Rewriting.emb φ : Proposition ℒₛₑₜ) ⋏ (Rewriting.emb ψ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_and' φ ψ

private lemma emb_imp (φ ψ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (φ 🡒 ψ) : Proposition ℒₛₑₜ) =
      ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) ⋎ (Rewriting.emb ψ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_imply' φ ψ

private lemma emb_bot :
    (Rewriting.emb (⊥ : Sentence ℒₛₑₜ) : Proposition ℒₛₑₜ) = ⊥ :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_bot'

private lemma pullback_of_deriv {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (hA : ∀ ψ ∈ A, ψ ∈ T)
    (d : Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) + ⦃Rewriting.emb σ⦄)) :
    Entailment.Provable T σ := by
  refine ⟨⟨A, hA, ?_⟩⟩
  change Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb)
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq]
  exact Derivation.contraction d (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)

private lemma deriv_of_raw {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (d : OneSidedLK.Pullback Derivation Rewriting.emb (⦃σ⦄ + ∼A)) :
    Nonempty (Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) +
      ⦃Rewriting.emb σ⦄)) := by
  have d' : Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb) := d
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq] at d'
  exact ⟨Derivation.contraction d' (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)⟩

private lemma neg_ax_add (A B : Multiset (Sentence ℒₛₑₜ)) :
    (∼(A + B)).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      (∼A).map Rewriting.emb + (∼B).map Rewriting.emb := by
  change ((A + B).map (∼·)).map Rewriting.emb =
    (A.map (∼·)).map Rewriting.emb + (B.map (∼·)).map Rewriting.emb
  rw [Multiset.map_add, Multiset.map_add]

private lemma provable_mp {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (himp : Entailment.Provable T (φ 🡒 ψ)) (hφ : Entailment.Provable T φ) :
    Entailment.Provable T ψ := by
  rcases himp with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases hφ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₁0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  have d₁' : Derivation (((∼A₁).map Rewriting.emb + ⦃Rewriting.emb ψ⦄) + ⦃∼(Rewriting.emb φ)⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl))
  obtain ⟨d₂⟩ := deriv_of_raw d₂_raw
  have dcut := Derivation.cut d₂ d₁'
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro χ hχ
    rcases Multiset.mem_add.mp hχ with h | h
    · exact hA₁ χ h
    · exact hA₂ χ h
  · rw [neg_ax_add]
    exact Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h2 | (h1 | rfl)
      · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl)

private lemma weaker {T : SetTheory} (φ : SetTheorySentence) {ψ : SetTheorySentence}
    (h : Entailment.Provable T ψ) : Entailment.Provable T (φ 🡒 ψ) := by
  rcases h with ⟨⟨S, hS, raw⟩⟩
  obtain ⟨d⟩ := deriv_of_raw raw
  apply pullback_of_deriv hS
  rw [emb_imp]
  apply Derivation.or
  exact Derivation.contraction d (by
    intro x hx
    simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    tauto)

private lemma reflexive (T : SetTheory) (φ : SetTheorySentence) :
    Entailment.Provable T (φ 🡒 φ) := by
  obtain ⟨d⟩ := neg_em (Rewriting.emb φ)
  apply pullback_of_deriv (A := 0) (by simp)
  rw [emb_imp]
  apply Derivation.or
  exact Derivation.contraction d (by
    intro x hx
    simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    tauto)

private lemma first (T : SetTheory) (φ ψ : SetTheorySentence) :
    Entailment.Provable T (φ 🡒 (ψ 🡒 φ)) := by
  obtain ⟨d⟩ := neg_em (Rewriting.emb φ)
  apply pullback_of_deriv (A := 0) (by simp)
  rw [emb_imp, emb_imp]
  apply Derivation.or
  change Derivation (_ + (⦃∼(Rewriting.emb φ)⦄ + ⦃∼(Rewriting.emb ψ) ⋎ Rewriting.emb φ⦄))
  rw [← add_assoc]
  apply Derivation.or
  exact Derivation.contraction d (by
    intro x hx
    simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
    tauto)

private lemma self_iff (T : SetTheory) (φ : SetTheorySentence) :
    Entailment.Provable T (φ 🡘 φ) := by
  obtain ⟨⟨S,hS,raw⟩⟩ := reflexive T φ
  obtain ⟨d⟩ := deriv_of_raw raw
  apply pullback_of_deriv hS
  rw [LogicalConnective.iff, emb_and]
  exact Derivation.and d d

private lemma explode {T : SetTheory} (h : Entailment.Provable T ⊥) (φ : SetTheorySentence) :
    Entailment.Provable T φ := by
  apply provable_mp _ h
  apply pullback_of_deriv (A := 0) (by simp)
  rw [emb_imp, emb_bot]
  apply Derivation.or
  exact Derivation.contraction Derivation.verum (by
    intro x hx
    exact Multiset.mem_add.mpr (.inr (Multiset.mem_add.mpr (.inl hx))))

end SentenceMap

open SentenceMap

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1.H3 := by
  classical
  intro T A h
  by_cases hb : Entailment.Provable T ⊥
  · exact ⟨fun _ => A, fun _ _ => explode hb _, fun _ _ => explode hb _,
      fun _ => explode hb _, ⟨A, explode hb _⟩, explode hb _⟩
  -- This leaf asks for a sentence map, without a representability condition.
  -- Give provable sentences a fixed tautology, and all others the value A.
  let B : SetTheorySentence := A 🡒 A
  let P := fun φ : SetTheorySentence => if Entailment.Provable T φ then B else A
  have hB : Entailment.Provable T B := reflexive T A
  have hP (φ) (hp : Entailment.Provable T φ) : Entailment.Provable T (P φ) := by
    rw [show P φ = B from if_pos hp]
    exact hB
  refine ⟨P, hP, ?_, ?_, ⟨∼A, ?_⟩, ?_⟩
  · intro φ ψ
    by_cases hψ : Entailment.Provable T ψ
    · exact weaker _ (weaker _ (hP ψ hψ))
    rw [show P ψ = A from if_neg hψ]
    by_cases hφ : Entailment.Provable T φ
    · have hno : ¬ Entailment.Provable T (φ 🡒 ψ) := fun hm => hψ (provable_mp hm hφ)
      rw [show P (φ 🡒 ψ) = A from if_neg hno]
      exact first T A _
    rw [show P φ = A from if_neg hφ]
    exact weaker _ (reflexive T A)
  · intro φ
    by_cases hp : Entailment.Provable T (P φ)
    · exact weaker _ (hP _ hp)
    have hno : ¬ Entailment.Provable T φ := fun hf => hp (hP φ hf)
    rw [show P (P φ) = A from if_neg hp, show P φ = A from if_neg hno]
    exact reflexive T A
  · rw [show P (∼A) = A from if_neg (h hb)]
    exact self_iff T _
  · rw [show P ⊥ = A from if_neg hb]
    exact reflexive T _
