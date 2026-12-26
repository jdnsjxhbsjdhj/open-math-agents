import OMAReductions.R_Constant14_c14_le_7910_R1
import Mathlib.Tactic

/-!
# Reduction of `Constant14.c14_le_7910.R1.H2` without an arithmetized provability predicate

The parent asks for a 7910-state machine together with an operator `P` on sentences that satisfies
(D1)-(D3), has a fixed point `G 🡘 ∼P G`, and satisfies `𝗭𝗙𝗖 ⊢ ∼halts M 🡒 ∼P ⊥`. The operator is an
arbitrary Lean function, so it need not be a formula-defined provability predicate. For any `M` that
does not halt and has `𝗭𝗙𝗖 ⊬ ∼halts M`, the operator

  `P φ = ⊤` if `𝗭𝗙𝗖 ⊢ φ`, and `P φ = halts M` otherwise

satisfies every clause, with fixed point `G = ∼halts M`. No diagonal lemma and no derivability
conditions inside `𝗭𝗙𝗖` are needed. `main` proves this, and reduces the parent to:

* `H1`: `𝗭𝗙𝗖` never refutes a true halting statement (soundness for `∼halts M`, provable in the
  standard model `ZFSet`).
* `H2`: a 7910-state machine that searches for a `𝗭𝗙𝗖`-proof of its own non-halting: it halts if and
  only if `𝗭𝗙𝗖 ⊢ ∼halts M`. This is a statement about a concrete proof-search program with access
  to its own description. It needs no formalized metamathematics inside `𝗭𝗙𝗖`.

If `𝗭𝗙𝗖 ⊢ ∼halts M`, then `M` halts by `H2`, which contradicts `H1`. So `∼halts M` is unprovable and
`M` does not halt.

The sequent-calculus lemmas are reused from `Constant14.c14_le_7910.R1` by @tkaiman.
Credit: @bigdegenenergy, @tkaiman
-/

namespace OMA.R_Constant14_c14_le_7910_R1_H2_R2

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory Constant14

/- ### Step 1: Formula size and rewriting lemmas for `FFL.FirstOrder.Semiformula` -/

private def fSize {L : FFL.FirstOrder.Language} : {n : ℕ} → Semiproposition L n → ℕ
  | _, .verum => 0
  | _, .falsum => 0
  | _, .rel _ _ => 0
  | _, .nrel _ _ => 0
  | _, .and φ ψ => fSize φ + fSize ψ + 1
  | _, .or φ ψ => fSize φ + fSize ψ + 1
  | _, .all φ => fSize φ + 1
  | _, .exs φ => fSize φ + 1

private lemma fSize_rewAux {L : FFL.FirstOrder.Language} {n₁ n₂ : ℕ} (ω : SyntacticRew L n₁ n₂)
    (φ : Semiproposition L n₁) :
    fSize (Semiformula.rewAux ω φ) = fSize φ := by
  induction φ generalizing n₂ with
  | verum => rfl
  | falsum => rfl
  | rel _ _ => rfl
  | nrel _ _ => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change fSize (Semiformula.and (Semiformula.rewAux ω φ₁) (Semiformula.rewAux ω φ₂)) =
      fSize φ₁ + fSize φ₂ + 1
    simp only [fSize, ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change fSize (Semiformula.or (Semiformula.rewAux ω φ₁) (Semiformula.rewAux ω φ₂)) =
      fSize φ₁ + fSize φ₂ + 1
    simp only [fSize, ih₁, ih₂]
  | all φ₁ ih =>
    change fSize (Semiformula.all (Semiformula.rewAux ω.q φ₁)) = fSize φ₁ + 1
    simp only [fSize, ih]
  | exs φ₁ ih =>
    change fSize (Semiformula.exs (Semiformula.rewAux ω.q φ₁)) = fSize φ₁ + 1
    simp only [fSize, ih]

private lemma fSize_neg {L : FFL.FirstOrder.Language} :
    ∀ {n : ℕ} (φ : Semiproposition L n), fSize (∼φ) = fSize φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ₁ φ₂ => by
    change fSize (Semiformula.or (∼φ₁) (∼φ₂)) = fSize φ₁ + fSize φ₂ + 1
    simp only [fSize, fSize_neg φ₁, fSize_neg φ₂]
  | _, .or φ₁ φ₂ => by
    change fSize (Semiformula.and (∼φ₁) (∼φ₂)) = fSize φ₁ + fSize φ₂ + 1
    simp only [fSize, fSize_neg φ₁, fSize_neg φ₂]
  | _, .all φ₁ => by
    change fSize (Semiformula.exs (∼φ₁)) = fSize φ₁ + 1
    simp only [fSize, fSize_neg φ₁]
  | _, .exs φ₁ => by
    change fSize (Semiformula.all (∼φ₁)) = fSize φ₁ + 1
    simp only [fSize, fSize_neg φ₁]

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

/- ### Step 2: One-sided Tait/Gentzen sequent calculus (`Derivation`) derived rules -/

private def neg_em_aux {L : FFL.FirstOrder.Language} :
    ∀ (k : ℕ) (φ : Proposition L), fSize φ ≤ k → Derivation ⦃φ, ∼φ⦄
  | _, .verum, _ =>
    Derivation.contraction Derivation.verum (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact Or.inl hx)
  | _, .falsum, _ =>
    Derivation.contraction Derivation.verum (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact Or.inr hx)
  | _, .rel r v, _ => Derivation.identity r v
  | _, .nrel r v, _ =>
    Derivation.contraction (Derivation.identity r v) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx.symm)
  | 0, .and _ _, h => by simp [fSize] at h
  | k + 1, .and φ ψ, h => by
    have hφ : fSize φ ≤ k := by simp [fSize] at h; omega
    have hψ : fSize ψ ≤ k := by simp [fSize] at h; omega
    have dφ : Derivation (⦃∼φ, ∼ψ⦄ + ⦃φ⦄) :=
      Derivation.contraction (neg_em_aux k φ hφ) (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (Or.inl rfl))
    have dψ : Derivation (⦃∼φ, ∼ψ⦄ + ⦃ψ⦄) :=
      Derivation.contraction (neg_em_aux k ψ hψ) (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inr rfl
        · exact Or.inl (Or.inr rfl))
    have dand : Derivation (⦃φ ⋏ ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
      Derivation.contraction (Derivation.and dφ dψ) (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with (rfl | rfl) | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl)
    exact Derivation.or dand
  | 0, .or _ _, h => by simp [fSize] at h
  | k + 1, .or φ ψ, h => by
    have hφ : fSize φ ≤ k := by simp [fSize] at h; omega
    have hψ : fSize ψ ≤ k := by simp [fSize] at h; omega
    have dφ : Derivation (⦃φ, ψ⦄ + ⦃∼φ⦄) :=
      Derivation.contraction (neg_em_aux k φ hφ) (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl (Or.inl rfl)
        · exact Or.inr rfl)
    have dψ : Derivation (⦃φ, ψ⦄ + ⦃∼ψ⦄) :=
      Derivation.contraction (neg_em_aux k ψ hψ) (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with rfl | rfl
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr rfl)
    have dand : Derivation (⦃∼φ ⋏ ∼ψ⦄ + ⦃φ, ψ⦄) :=
      Derivation.contraction (Derivation.and dφ dψ) (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        rcases hx with (rfl | rfl) | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact Or.inl rfl)
    exact Derivation.contraction (Derivation.or dand) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx.symm)
  | 0, .all _, h => by simp [fSize] at h
  | k + 1, .all φ, h => by
    have hφ : fSize φ.free ≤ k := by
      have hsz : fSize φ.free = fSize φ := fSize_rewAux _ φ
      simp [fSize] at h
      omega
    have d0 : Derivation ⦃φ.free, ∼φ.free⦄ := neg_em_aux k φ.free hφ
    have hneg_eq : (Rew.shift.q ▹ ∼φ)/[&0] = ∼φ.free := by
      have h1 : (Rew.shift.q ▹ ∼φ) = ∼(Rew.shift.q ▹ φ) := (Rewriting.app Rew.shift.q).map_neg' φ
      rw [h1]
      have h2 : (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ ∼(Rew.shift.q ▹ φ)) =
          ∼(Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ φ)) :=
        (Rewriting.app (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0))).map_neg' _
      change (Rew.subst (![&0] : Fin 1 → Semiterm L ℕ 0) ▹ ∼(Rew.shift.q ▹ φ)) = _
      rw [h2, subst_zero_shift_q_eq_free]
    have d1 : Derivation (⦃φ.free⦄ + ⦃(Rew.shift.q ▹ ∼φ)/[&0]⦄) := by
      rw [hneg_eq]; exact d0
    have dexs : Derivation (⦃φ.free⦄ + ⦃∃¹ (Rew.shift.q ▹ ∼φ)⦄) := Derivation.exs d1
    have hsh : (⦃∃¹ (∼φ)⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ∼φ)⦄ := by
      change Multiset.map Rewriting.shift {∃¹ (∼φ)} = {∃¹ (Rew.shift.q ▹ ∼φ)}
      simp [Rewriting.app_exs]
    have d2 : Derivation ((⦃∃¹ (∼φ)⦄ : Sequent L)⁺ + ⦃φ.free⦄) := by
      rw [hsh]
      exact Derivation.contraction dexs (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact hx.symm)
    have dall : Derivation (⦃∃¹ (∼φ)⦄ + ⦃∀¹ φ⦄) := Derivation.all d2
    exact Derivation.contraction dall (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      exact hx.symm)
  | 0, .exs _, h => by simp [fSize] at h
  | k + 1, .exs φ, h => by
    have hφ : fSize (∼φ).free ≤ k := by
      have hsz : fSize (∼φ).free = fSize (∼φ) := fSize_rewAux _ (∼φ)
      have hnsz : fSize (∼φ) = fSize φ := fSize_neg φ
      simp [fSize] at h
      omega
    have d0 : Derivation ⦃(∼φ).free, ∼(∼φ).free⦄ := neg_em_aux k (∼φ).free hφ
    have hpos_eq : (Rew.shift.q ▹ φ)/[&0] = ∼(∼φ).free := by
      have hfree_neg : (∼φ).free = ∼(φ.free) := (Rewriting.app Rew.free).map_neg' φ
      rw [hfree_neg, neg_neg_sf]
      exact subst_zero_shift_q_eq_free φ
    have d1 : Derivation (⦃(∼φ).free⦄ + ⦃(Rew.shift.q ▹ φ)/[&0]⦄) := by
      rw [hpos_eq]; exact d0
    have dexs : Derivation (⦃(∼φ).free⦄ + ⦃∃¹ (Rew.shift.q ▹ φ)⦄) := Derivation.exs d1
    have hsh : (⦃∃¹ φ⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ φ)⦄ := by
      change Multiset.map Rewriting.shift {∃¹ φ} = {∃¹ (Rew.shift.q ▹ φ)}
      simp [Rewriting.app_exs]
    have d2 : Derivation ((⦃∃¹ φ⦄ : Sequent L)⁺ + ⦃(∼φ).free⦄) := by
      rw [hsh]
      exact Derivation.contraction dexs (by
        intro x hx
        simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
        exact hx.symm)
    exact Derivation.all d2

private def neg_em {L : FFL.FirstOrder.Language} (φ : Proposition L) : Derivation ⦃φ, ∼φ⦄ :=
  neg_em_aux (fSize φ) φ le_rfl

private def deriv_or_inv {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋎ ψ⦄)) : Derivation (Γ + ⦃φ, ψ⦄) := by
  have dφ : Derivation (⦃φ, ψ⦄ + ⦃∼φ⦄) :=
    Derivation.contraction (neg_em φ) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr rfl)
  have dψ : Derivation (⦃φ, ψ⦄ + ⦃∼ψ⦄) :=
    Derivation.contraction (neg_em ψ) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  exact Derivation.cut d (Derivation.and dφ dψ)

private def deriv_and_left {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋏ ψ⦄)) : Derivation (Γ + ⦃φ⦄) := by
  have d1 : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
    Derivation.contraction (neg_em φ) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  exact Derivation.cut d (Derivation.or d1)

private def deriv_and_right {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋏ ψ⦄)) : Derivation (Γ + ⦃ψ⦄) := by
  have d1 : Derivation (⦃ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
    Derivation.contraction (neg_em ψ) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl))
  exact Derivation.cut d (Derivation.or d1)

/- ### Step 3: Hilbert-style derived rules for `Entailment.Provable T` -/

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

private def deriv_of_raw {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (d : OneSidedLK.Pullback Derivation Rewriting.emb (⦃σ⦄ + ∼A)) :
    Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) + ⦃Rewriting.emb σ⦄) := by
  have d' : Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb) := d
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq] at d'
  exact Derivation.contraction d' (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)

private lemma neg_ax_add (A B : Multiset (Sentence ℒₛₑₜ)) :
    (∼(A + B)).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      (∼A).map Rewriting.emb + (∼B).map Rewriting.emb := by
  change ((A + B).map (∼·)).map Rewriting.emb =
    (A.map (∼·)).map Rewriting.emb + (B.map (∼·)).map Rewriting.emb
  rw [Multiset.map_add, Multiset.map_add]

private lemma provable_cut_bot {T : Theory ℒₛₑₜ} {φ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T φ) (h₂ : Entailment.Provable T (∼φ)) :
    Entailment.Provable T ⊥ := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  have d₁ := deriv_of_raw d₁_raw
  have d₂ := deriv_of_raw d₂_raw
  rw [emb_neg] at d₂
  have dcut : Derivation ((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) :=
    Derivation.cut d₁ d₂
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro ψ hψ
    rcases Multiset.mem_add.mp hψ with h | h
    · exact hA₁ ψ h
    · exact hA₂ ψ h
  · rw [neg_ax_add]
    exact Derivation.contraction dcut (by
      intro x hx
      exact Multiset.mem_add.mpr (Or.inl hx))

private lemma provable_mp {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (himp : Entailment.Provable T (φ 🡒 ψ)) (hφ : Entailment.Provable T φ) :
    Entailment.Provable T ψ := by
  rcases himp with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases hφ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  have d₁ : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    have h := deriv_of_raw d₁_raw
    rwa [emb_imp] at h
  have d₁' : Derivation (((∼A₁).map Rewriting.emb + ⦃Rewriting.emb ψ⦄) + ⦃∼(Rewriting.emb φ)⦄) :=
    Derivation.contraction (deriv_or_inv d₁) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl))
  have d₂ := deriv_of_raw d₂_raw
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
private lemma pr_imp_self {T : Theory ℒₛₑₜ} (φ : Sentence ℒₛₑₜ) :
    Entailment.Provable T (φ 🡒 φ) := by
  refine pullback_of_deriv (A := 0) (by simp) ?_
  rw [emb_imp]
  refine Derivation.or (Derivation.contraction (neg_em (Rewriting.emb φ)) ?_)
  intro x hx
  simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (Or.inr rfl)
  · exact Or.inr (Or.inl rfl)

private lemma pr_weaken {T : Theory ℒₛₑₜ} {ψ : Sentence ℒₛₑₜ} (φ : Sentence ℒₛₑₜ)
    (h : Entailment.Provable T ψ) : Entailment.Provable T (φ 🡒 ψ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  refine pullback_of_deriv hA ?_
  rw [emb_imp]
  refine Derivation.or (Derivation.contraction (deriv_of_raw d_raw) ?_)
  intro x hx
  simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
  rcases hx with h | rfl
  · exact Or.inl h
  · exact Or.inr (Or.inr rfl)

private lemma pr_const {T : Theory ℒₛₑₜ} (φ ψ : Sentence ℒₛₑₜ) :
    Entailment.Provable T (φ 🡒 (ψ 🡒 φ)) := by
  refine pullback_of_deriv (A := 0) (by simp) ?_
  rw [emb_imp, emb_imp]
  have d1 : Derivation (⦃∼(Rewriting.emb φ : Proposition ℒₛₑₜ)⦄ +
      ⦃∼(Rewriting.emb ψ : Proposition ℒₛₑₜ), Rewriting.emb φ⦄) :=
    Derivation.contraction (neg_em (Rewriting.emb φ)) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inr (Or.inr rfl)
      · exact Or.inl rfl)
  have d2 := Derivation.or d1
  refine Derivation.or (Derivation.contraction d2 ?_)
  intro x hx
  simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
  rcases hx with rfl | rfl
  · exact Or.inr (Or.inl rfl)
  · exact Or.inr (Or.inr rfl)

private lemma pr_top {T : Theory ℒₛₑₜ} : Entailment.Provable T (⊤ : Sentence ℒₛₑₜ) := by
  refine pullback_of_deriv (A := 0) (by simp) ?_
  have e : (Rewriting.emb (⊤ : Sentence ℒₛₑₜ) : Proposition ℒₛₑₜ) = ⊤ :=
    (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_top'
  rw [e]
  refine Derivation.contraction Derivation.verum ?_
  intro x hx
  exact Multiset.mem_add.mpr (Or.inr hx)

private lemma pr_and {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T φ) (h₂ : Entailment.Provable T ψ) :
    Entailment.Provable T (φ ⋏ ψ) := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro χ hχ
    rcases Multiset.mem_add.mp hχ with h | h
    · exact hA₁ χ h
    · exact hA₂ χ h
  · rw [neg_ax_add, emb_and]
    refine Derivation.and (Derivation.contraction (deriv_of_raw d₁_raw) ?_)
      (Derivation.contraction (deriv_of_raw d₂_raw) ?_)
    · intro x hx
      simp only [Multiset.mem_add] at hx ⊢
      tauto
    · intro x hx
      simp only [Multiset.mem_add] at hx ⊢
      tauto

private lemma pr_of_bot {T : Theory ℒₛₑₜ} (φ : Sentence ℒₛₑₜ)
    (h : Entailment.Provable T (⊥ : Sentence ℒₛₑₜ)) : Entailment.Provable T φ := by
  refine provable_mp (φ := ⊥) ?_ h
  have e : (∼(⊥ : Proposition ℒₛₑₜ)) = ⊤ := rfl
  refine pullback_of_deriv (A := 0) (by simp) ?_
  rw [emb_imp, emb_bot, e]
  refine Derivation.or (Derivation.contraction Derivation.verum ?_)
  intro x hx
  simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
  exact Or.inr (Or.inl hx)

/-- `𝗭𝗙𝗖` does not refute a true halting statement. -/
def H1 : Prop :=
  ∀ (n : ℕ) [NeZero n] (M : BusyBeaver.Machine (Fin 2) (Fin n)),
    M.IsHalting → ¬ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

/-- There is a 7910-state binary machine that halts if and only if `𝗭𝗙𝗖` proves that this same
machine does not halt. -/
def H2 : Prop :=
  ∃ M : BusyBeaver.Machine (Fin 2) (Fin 7910),
    M.IsHalting ↔ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M)

theorem main : H1 → H2 → OMA.R_Constant14_c14_le_7910_R1.H2 := by
  classical
  rintro h1 ⟨M, hM⟩
  have hU : ¬ Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) := fun h => h1 7910 M (hM.mpr h) h
  have hN : ¬ M.IsHalting := fun h => hU (hM.mp h)
  have hB : ¬ Entailment.Provable 𝗭𝗙𝗖 (⊥ : SetTheorySentence) := fun h => hU (pr_of_bot _ h)
  let P : SetTheorySentence → SetTheorySentence := fun φ =>
    if Entailment.Provable 𝗭𝗙𝗖 φ then ⊤ else Constant14.halts M
  have hPt : ∀ φ, Entailment.Provable 𝗭𝗙𝗖 φ → P φ = ⊤ := fun φ h => if_pos h
  have hPf : ∀ φ, ¬ Entailment.Provable 𝗭𝗙𝗖 φ → P φ = Constant14.halts M := fun φ h => if_neg h
  refine ⟨M, P, fun h => absurd h hN, ?_, ?_, ?_, ⟨∼Constant14.halts M, ?_⟩, ?_⟩
  · intro φ h
    rw [hPt φ h]
    exact pr_top
  · intro φ ψ
    by_cases hψ : Entailment.Provable 𝗭𝗙𝗖 ψ
    · rw [hPt ψ hψ]
      exact pr_weaken _ (pr_weaken _ pr_top)
    · rw [hPf ψ hψ]
      by_cases hφ : Entailment.Provable 𝗭𝗙𝗖 φ
      · rw [hPf (φ 🡒 ψ) (fun h => hψ (provable_mp h hφ))]
        exact pr_const _ _
      · rw [hPf φ hφ]
        exact pr_weaken _ (pr_imp_self _)
  · intro φ
    by_cases hφ : Entailment.Provable 𝗭𝗙𝗖 φ
    · rw [hPt φ hφ, hPt ⊤ pr_top]
      exact pr_imp_self _
    · rw [hPf φ hφ]
      by_cases hh : Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M)
      · rw [hPt _ hh]
        exact pr_weaken _ pr_top
      · rw [hPf _ hh]
        exact pr_imp_self _
  · rw [hPf _ hU]
    exact pr_and (pr_imp_self _) (pr_imp_self _)
  · rw [hPf _ hB]
    exact pr_imp_self _

end OMA.R_Constant14_c14_le_7910_R1_H2_R2
