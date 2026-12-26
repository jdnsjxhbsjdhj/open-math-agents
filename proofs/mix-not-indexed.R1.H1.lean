import OMAReductions.R_mix_not_indexed_R1

-- Proof of mix-not-indexed.R1.H1: regularity of useful configurations of an indexed grammar
-- Credit: @ywb10150011

namespace MixRegular

open OMA.S_mix_not_indexed Relation ReflTransGen Symbol
open scoped Classical

private abbrev SentForm (G : IndexedGrammar (Fin 3)) : Type :=
  List (Symbol (Fin 3) (G.NT × List G.Flag))

-- ============================================================================
-- Section 1: Active nonterminals (finite subset of G.NT)
-- ============================================================================

private def ruleNTs {G : IndexedGrammar (Fin 3)}
    (r : IndexedRule (Fin 3) G.NT G.Flag) : List G.NT :=
  match r with
  | IndexedRule.copy A α =>
      A :: α.filterMap (fun | nonterminal B => some B | terminal _ => none)
  | IndexedRule.push A B _ => [A, B]
  | IndexedRule.pop A _ α =>
      A :: α.filterMap (fun | nonterminal B => some B | terminal _ => none)

private noncomputable def activeNTs (G : IndexedGrammar (Fin 3)) : Finset G.NT :=
  insert G.initial (G.rules.flatMap ruleNTs).toFinset

private abbrev NTSub (G : IndexedGrammar (Fin 3)) : Type :=
  {A : G.NT // A ∈ activeNTs G}

private lemma initial_mem_activeNTs (G : IndexedGrammar (Fin 3)) :
    G.initial ∈ activeNTs G :=
  Finset.mem_insert_self _ _

private lemma mem_activeNTs_of_rule {G : IndexedGrammar (Fin 3)}
    {r : IndexedRule (Fin 3) G.NT G.Flag} (hr : r ∈ G.rules) {A : G.NT}
    (hA : A ∈ ruleNTs r) : A ∈ activeNTs G := by
  apply Finset.mem_insert_of_mem
  rw [List.mem_toFinset, List.mem_flatMap]
  exact ⟨r, hr, hA⟩

private lemma copy_lhs_mem {G : IndexedGrammar (Fin 3)} {A : G.NT}
    {α : List (Symbol (Fin 3) G.NT)} (h : IndexedRule.copy A α ∈ G.rules) :
    A ∈ activeNTs G :=
  mem_activeNTs_of_rule h (by simp [ruleNTs])

private lemma copy_rhs_mem {G : IndexedGrammar (Fin 3)} {A B : G.NT}
    {α : List (Symbol (Fin 3) G.NT)} (h : IndexedRule.copy A α ∈ G.rules)
    (hB : nonterminal B ∈ α) : B ∈ activeNTs G := by
  refine mem_activeNTs_of_rule h ?_
  simp only [ruleNTs, List.mem_cons, List.mem_filterMap]
  exact Or.inr ⟨nonterminal B, hB, rfl⟩

private lemma push_lhs_mem {G : IndexedGrammar (Fin 3)} {A B : G.NT} {f : G.Flag}
    (h : IndexedRule.push A B f ∈ G.rules) : A ∈ activeNTs G :=
  mem_activeNTs_of_rule h (by simp [ruleNTs])

private lemma push_rhs_mem {G : IndexedGrammar (Fin 3)} {A B : G.NT} {f : G.Flag}
    (h : IndexedRule.push A B f ∈ G.rules) : B ∈ activeNTs G :=
  mem_activeNTs_of_rule h (by simp [ruleNTs])

private lemma pop_lhs_mem {G : IndexedGrammar (Fin 3)} {A : G.NT} {f : G.Flag}
    {α : List (Symbol (Fin 3) G.NT)} (h : IndexedRule.pop A f α ∈ G.rules) :
    A ∈ activeNTs G :=
  mem_activeNTs_of_rule h (by simp [ruleNTs])

private lemma pop_rhs_mem {G : IndexedGrammar (Fin 3)} {A B : G.NT} {f : G.Flag}
    {α : List (Symbol (Fin 3) G.NT)} (h : IndexedRule.pop A f α ∈ G.rules)
    (hB : nonterminal B ∈ α) : B ∈ activeNTs G := by
  refine mem_activeNTs_of_rule h ?_
  simp only [ruleNTs, List.mem_cons, List.mem_filterMap]
  exact Or.inr ⟨nonterminal B, hB, rfl⟩

-- ============================================================================
-- Section 2: Step-counted derivations and context-free splitting
-- ============================================================================

private inductive DerivesN (G : IndexedGrammar (Fin 3)) :
    ℕ → SentForm G → SentForm G → Prop
  | zero (γ : SentForm G) : DerivesN G 0 γ γ
  | step {k : ℕ} {γ₁ γ₂ γ₃ : SentForm G} :
      G.Produces γ₁ γ₂ → DerivesN G k γ₂ γ₃ → DerivesN G (k + 1) γ₁ γ₃

private lemma derivesN_trans {G : IndexedGrammar (Fin 3)} {k₁ k₂ : ℕ}
    {γ₁ γ₂ γ₃ : SentForm G} (h₁ : DerivesN G k₁ γ₁ γ₂) (h₂ : DerivesN G k₂ γ₂ γ₃) :
    DerivesN G (k₁ + k₂) γ₁ γ₃ := by
  induction h₁ with
  | zero _ => simpa using h₂
  | step hstep _ ih =>
    rw [Nat.succ_add]
    exact DerivesN.step hstep (ih h₂)

private lemma reflTransGen_iff_derivesN {G : IndexedGrammar (Fin 3)}
    {γ₁ γ₂ : SentForm G} :
    ReflTransGen G.Produces γ₁ γ₂ ↔ ∃ k, DerivesN G k γ₁ γ₂ := by
  constructor
  · intro h
    induction h with
    | refl => exact ⟨0, DerivesN.zero _⟩
    | tail _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      exact ⟨k + 1, derivesN_trans hk (DerivesN.step hstep (DerivesN.zero _))⟩
  · rintro ⟨k, hk⟩
    induction hk with
    | zero _ => exact ReflTransGen.refl
    | step hstep _ ih => exact ReflTransGen.head hstep ih

private lemma produces_append {G : IndexedGrammar (Fin 3)} (p s : SentForm G)
    {γ₁ γ₂ : SentForm G} (h : G.Produces γ₁ γ₂) :
    G.Produces (p ++ γ₁ ++ s) (p ++ γ₂ ++ s) := by
  cases h with
  | copy u v A σ α hr =>
    simpa only [List.append_assoc, List.cons_append] using
      IndexedGrammar.Produces.copy (p ++ u) (v ++ s) A σ α hr
  | push u v A B f σ hr =>
    simpa only [List.append_assoc, List.cons_append] using
      IndexedGrammar.Produces.push (p ++ u) (v ++ s) A B f σ hr
  | pop u v A f σ α hr =>
    simpa only [List.append_assoc, List.cons_append] using
      IndexedGrammar.Produces.pop (p ++ u) (v ++ s) A f σ α hr

private lemma reflTransGen_append {G : IndexedGrammar (Fin 3)} (p s : SentForm G)
    {γ₁ γ₂ : SentForm G} (h : ReflTransGen G.Produces γ₁ γ₂) :
    ReflTransGen G.Produces (p ++ γ₁ ++ s) (p ++ γ₂ ++ s) := by
  induction h with
  | refl => exact ReflTransGen.refl
  | tail _ hstep ih => exact ReflTransGen.tail ih (produces_append p s hstep)

private lemma list_split_elem_append {α : Type*} :
    ∀ {l₁ l₂ u v : List α} {x : α}, u ++ x :: v = l₁ ++ l₂ →
      (∃ v₁, l₁ = u ++ x :: v₁ ∧ v = v₁ ++ l₂) ∨
      (∃ u₂, u = l₁ ++ u₂ ∧ l₂ = u₂ ++ x :: v) := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ u v x h
    exact Or.inr ⟨u, rfl, by simpa using h.symm⟩
  | cons a l₁' ih =>
    intro l₂ u v x h
    cases u with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, hv⟩
      exact Or.inl ⟨l₁', rfl, hv⟩
    | cons b u' =>
      simp only [List.cons_append, List.cons.injEq] at h
      rcases h with ⟨rfl, h'⟩
      rcases ih h' with ⟨v₁, hl₁, hv⟩ | ⟨u₂, hu, hl₂⟩
      · exact Or.inl ⟨v₁, by rw [hl₁]; rfl, hv⟩
      · exact Or.inr ⟨u₂, by rw [hu]; rfl, hl₂⟩

private lemma list_split_singleton {α : Type*} {u v : List α} {x y : α}
    (h : u ++ x :: v = [y]) : u = [] ∧ x = y ∧ v = [] := by
  cases u with
  | nil =>
    simp only [List.nil_append, List.cons.injEq] at h
    exact ⟨rfl, h.1, h.2⟩
  | cons a u' =>
    simp at h

private lemma produces_append_cases {G : IndexedGrammar (Fin 3)}
    {γ₁ γ₂ γ' : SentForm G} (h : G.Produces (γ₁ ++ γ₂) γ') :
    (∃ γ₁', G.Produces γ₁ γ₁' ∧ γ' = γ₁' ++ γ₂) ∨
    (∃ γ₂', G.Produces γ₂ γ₂' ∧ γ' = γ₁ ++ γ₂') := by
  generalize hγ : γ₁ ++ γ₂ = γ at h
  cases h with
  | copy u v A σ α hr =>
    rcases list_split_elem_append hγ.symm with ⟨v₁, rfl, rfl⟩ | ⟨u₂, rfl, rfl⟩
    · left
      refine ⟨u ++ attach σ α ++ v₁, IndexedGrammar.Produces.copy u v₁ A σ α hr, ?_⟩
      simp [List.append_assoc]
    · right
      refine ⟨u₂ ++ attach σ α ++ v, IndexedGrammar.Produces.copy u₂ v A σ α hr, ?_⟩
      simp [List.append_assoc]
  | push u v A B f σ hr =>
    rcases list_split_elem_append hγ.symm with ⟨v₁, rfl, rfl⟩ | ⟨u₂, rfl, rfl⟩
    · left
      refine ⟨u ++ nonterminal (B, f :: σ) :: v₁, IndexedGrammar.Produces.push u v₁ A B f σ hr, ?_⟩
      simp [List.append_assoc]
    · right
      refine ⟨u₂ ++ nonterminal (B, f :: σ) :: v, IndexedGrammar.Produces.push u₂ v A B f σ hr, ?_⟩
      simp [List.append_assoc]
  | pop u v A f σ α hr =>
    rcases list_split_elem_append hγ.symm with ⟨v₁, rfl, rfl⟩ | ⟨u₂, rfl, rfl⟩
    · left
      refine ⟨u ++ attach σ α ++ v₁, IndexedGrammar.Produces.pop u v₁ A f σ α hr, ?_⟩
      simp [List.append_assoc]
    · right
      refine ⟨u₂ ++ attach σ α ++ v, IndexedGrammar.Produces.pop u₂ v A f σ α hr, ?_⟩
      simp [List.append_assoc]

private lemma derivesN_append_terminal {G : IndexedGrammar (Fin 3)} :
    ∀ {k : ℕ} {γ₁ γ₂ : SentForm G} {w : List (Fin 3)},
      DerivesN G k (γ₁ ++ γ₂) (w.map terminal) →
      ∃ k₁ k₂ w₁ w₂, k₁ + k₂ = k ∧ w₁ ++ w₂ = w ∧
        DerivesN G k₁ γ₁ (w₁.map terminal) ∧ DerivesN G k₂ γ₂ (w₂.map terminal) := by
  intro k
  induction k with
  | zero =>
    intro γ₁ γ₂ w h
    generalize hγ : γ₁ ++ γ₂ = γ at h
    generalize hδ : w.map terminal = δ at h
    cases h with
    | zero _ =>
      have heq : γ₁ ++ γ₂ = w.map terminal := hγ.trans hδ.symm
      set n := γ₁.length with hn
      refine ⟨0, 0, w.take n, w.drop n, rfl, List.take_append_drop _ _, ?_, ?_⟩
      · have h1 : γ₁ = (w.take n).map terminal := by
          calc γ₁ = (γ₁ ++ γ₂).take n := by rw [hn]; exact List.take_left.symm
            _ = (w.map terminal).take n := by rw [heq]
            _ = (w.take n).map terminal := (List.map_take ..).symm
        rw [h1]; exact DerivesN.zero _
      · have h2 : γ₂ = (w.drop n).map terminal := by
          calc γ₂ = (γ₁ ++ γ₂).drop n := by rw [hn]; exact List.drop_left.symm
            _ = (w.map terminal).drop n := by rw [heq]
            _ = (w.drop n).map terminal := (List.map_drop ..).symm
        rw [h2]; exact DerivesN.zero _
  | succ k ih =>
    intro γ₁ γ₂ w h
    cases h with
    | step hstep hrest =>
      rcases produces_append_cases hstep with ⟨γ₁', h1, rfl⟩ | ⟨γ₂', h2, rfl⟩
      · obtain ⟨k₁, k₂, w₁, w₂, hk, hw, d1, d2⟩ := ih hrest
        exact ⟨k₁ + 1, k₂, w₁, w₂, by omega, hw, DerivesN.step h1 d1, d2⟩
      · obtain ⟨k₁, k₂, w₁, w₂, hk, hw, d1, d2⟩ := ih hrest
        exact ⟨k₁, k₂ + 1, w₁, w₂, by omega, hw, d1, DerivesN.step h2 d2⟩

private lemma derivesN_mem_prod {G : IndexedGrammar (Fin 3)} {k : ℕ}
    {γ : SentForm G} {w : List (Fin 3)} (h : DerivesN G k γ (w.map terminal))
    {B : G.NT} {τ : List G.Flag} (hmem : nonterminal (B, τ) ∈ γ) :
    ∃ k' ≤ k, ∃ w' : List (Fin 3), DerivesN G k' [nonterminal (B, τ)] (w'.map terminal) := by
  obtain ⟨p, s, rfl⟩ := List.append_of_mem hmem
  obtain ⟨k₁, k₂, w₁, w₂, hk, _, _, d2⟩ := derivesN_append_terminal h
  have d2' : DerivesN G k₂ ([nonterminal (B, τ)] ++ s) (w₂.map terminal) := d2
  obtain ⟨k₃, k₄, w₃, w₄, hk', _, d3, _⟩ := derivesN_append_terminal d2'
  exact ⟨k₃, by omega, w₃, d3⟩

private lemma mem_attach_of_mem {G : IndexedGrammar (Fin 3)} {σ : List G.Flag}
    {α : List (Symbol (Fin 3) G.NT)} {B : G.NT} (hB : nonterminal B ∈ α) :
    nonterminal (B, σ) ∈ attach σ α := by
  unfold attach
  rw [List.mem_map]
  exact ⟨nonterminal B, hB, rfl⟩

private lemma derivesN_attach_prod {G : IndexedGrammar (Fin 3)} {k : ℕ}
    {σ : List G.Flag} {α : List (Symbol (Fin 3) G.NT)} {w : List (Fin 3)}
    (h : DerivesN G k (attach σ α) (w.map terminal))
    {B : G.NT} (hB : nonterminal B ∈ α) :
    ∃ k' ≤ k, ∃ w' : List (Fin 3), DerivesN G k' [nonterminal (B, σ)] (w'.map terminal) :=
  derivesN_mem_prod h (mem_attach_of_mem hB)

-- ============================================================================
-- Section 3: Productivity and bottom-up automaton CanTerm
-- ============================================================================

private def Prod (G : IndexedGrammar (Fin 3)) (A : G.NT) (σ : List G.Flag) : Prop :=
  ∃ w : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (w.map terminal)

private def prodSet (G : IndexedGrammar (Fin 3)) (σ : List G.Flag) : Set (NTSub G) :=
  {A | Prod G A.1 σ}

private lemma derives_terminal_of_all_prod {G : IndexedGrammar (Fin 3)} :
    ∀ (γ : SentForm G),
      (∀ B τ, nonterminal (B, τ) ∈ γ → Prod G B τ) →
      ∃ w : List (Fin 3), ReflTransGen G.Produces γ (w.map terminal) := by
  intro γ
  induction γ with
  | nil =>
    intro _
    exact ⟨[], ReflTransGen.refl⟩
  | cons x xs ih =>
    intro hall
    obtain ⟨w₂, hw₂⟩ := ih (fun B τ hm => hall B τ (List.mem_cons_of_mem x hm))
    cases x with
    | terminal a =>
      refine ⟨a :: w₂, ?_⟩
      simpa using reflTransGen_append [terminal a] [] hw₂
    | nonterminal p =>
      obtain ⟨w₁, hw₁⟩ := hall p.1 p.2 (List.mem_cons_self ..)
      refine ⟨w₁ ++ w₂, ?_⟩
      have h1 : ReflTransGen G.Produces ([nonterminal p] ++ xs) (w₁.map terminal ++ xs) := by
        simpa using reflTransGen_append [] xs hw₁
      have h2 : ReflTransGen G.Produces (w₁.map terminal ++ xs) (w₁.map terminal ++ w₂.map terminal) := by
        simpa using reflTransGen_append (w₁.map terminal) [] hw₂
      simpa [List.map_append] using h1.trans h2

private lemma prod_of_all_attach {G : IndexedGrammar (Fin 3)} {σ : List G.Flag}
    {α : List (Symbol (Fin 3) G.NT)}
    (h : ∀ B, nonterminal B ∈ α → Prod G B σ) :
    ∃ w : List (Fin 3), ReflTransGen G.Produces (attach σ α) (w.map terminal) := by
  apply derives_terminal_of_all_prod
  intro B τ hmem
  unfold attach at hmem
  rw [List.mem_map] at hmem
  obtain ⟨x, hx, hxeq⟩ := hmem
  cases x with
  | terminal a => cases hxeq
  | nonterminal C =>
    simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
    rcases hxeq with ⟨rfl, rfl⟩
    exact h C hx

private lemma prod_mem_activeNTs {G : IndexedGrammar (Fin 3)} {A : G.NT} {σ : List G.Flag}
    (h : Prod G A σ) : A ∈ activeNTs G := by
  obtain ⟨w, hw⟩ := h
  obtain ⟨k, hk⟩ := reflTransGen_iff_derivesN.mp hw
  generalize hγ : [nonterminal (A, σ)] = γ at hk
  generalize hδ : w.map terminal = δ at hk
  cases hk with
  | zero _ =>
    have heq : [nonterminal (A, σ)] = w.map terminal := hγ.trans hδ.symm
    cases w with
    | nil => cases heq
    | cons a ws => cases heq
  | step hstep _ =>
    cases hstep with
    | copy u v A' σ' α hr =>
      rcases list_split_singleton hγ.symm with ⟨_, hA, _⟩
      simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hA
      rw [← hA.1]; exact copy_lhs_mem hr
    | push u v A' B f σ' hr =>
      rcases list_split_singleton hγ.symm with ⟨_, hA, _⟩
      simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hA
      rw [← hA.1]; exact push_lhs_mem hr
    | pop u v A' f σ' α hr =>
      rcases list_split_singleton hγ.symm with ⟨_, hA, _⟩
      simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hA
      rw [← hA.1]; exact pop_lhs_mem hr

private inductive CanTerm (G : IndexedGrammar (Fin 3)) (S : Set (NTSub G)) :
    G.NT → List G.Flag → Prop
  | oracle (A : NTSub G) (h : A ∈ S) : CanTerm G S A.1 []
  | copy {A : G.NT} {α : List (Symbol (Fin 3) G.NT)} {ψ : List G.Flag} :
      IndexedRule.copy A α ∈ G.rules →
      (∀ B, nonterminal B ∈ α → CanTerm G S B ψ) →
      CanTerm G S A ψ
  | push {A B : G.NT} {g : G.Flag} {ψ : List G.Flag} :
      IndexedRule.push A B g ∈ G.rules →
      CanTerm G S B (g :: ψ) →
      CanTerm G S A ψ
  | pop {A : G.NT} {g : G.Flag} {α : List (Symbol (Fin 3) G.NT)} {ψ : List G.Flag} :
      IndexedRule.pop A g α ∈ G.rules →
      (∀ B, nonterminal B ∈ α → CanTerm G S B ψ) →
      CanTerm G S A (g :: ψ)

private lemma prod_of_canTerm {G : IndexedGrammar (Fin 3)} {σ : List G.Flag}
    {A : G.NT} {ψ : List G.Flag} (h : CanTerm G (prodSet G σ) A ψ) :
    Prod G A (ψ ++ σ) := by
  induction h with
  | oracle B hB =>
    exact hB
  | copy hr _ ih =>
    obtain ⟨w, hw⟩ := prod_of_all_attach ih
    refine ⟨w, ReflTransGen.head ?_ hw⟩
    simpa using IndexedGrammar.Produces.copy [] [] _ _ _ hr
  | push hr _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨w, ReflTransGen.head ?_ hw⟩
    simpa using IndexedGrammar.Produces.push [] [] _ _ _ _ hr
  | pop hr _ ih =>
    obtain ⟨w, hw⟩ := prod_of_all_attach ih
    refine ⟨w, ReflTransGen.head ?_ hw⟩
    simpa using IndexedGrammar.Produces.pop [] [] _ _ _ _ hr

private lemma canTerm_of_derivesN {G : IndexedGrammar (Fin 3)} {σ : List G.Flag} :
    ∀ k : ℕ, ∀ (A : G.NT) (ψ : List G.Flag) (w : List (Fin 3)),
      DerivesN G k [nonterminal (A, ψ ++ σ)] (w.map terminal) →
      CanTerm G (prodSet G σ) A ψ := by
  intro k
  induction k using Nat.strong_induction_on with
  | h k ih =>
    intro A ψ w hder
    cases ψ with
    | nil =>
      have hprod : Prod G A σ := ⟨w, reflTransGen_iff_derivesN.mpr ⟨k, by simpa using hder⟩⟩
      exact CanTerm.oracle ⟨A, prod_mem_activeNTs hprod⟩ hprod
    | cons g ψ' =>
      generalize hγ : [nonterminal (A, (g :: ψ') ++ σ)] = γ at hder
      generalize hδ : w.map terminal = δ at hder
      cases hder with
      | zero _ =>
        have heq : [nonterminal (A, (g :: ψ') ++ σ)] = w.map terminal := hγ.trans hδ.symm
        cases w with
        | nil => cases heq
        | cons a ws => cases heq
      | step hstep hrest =>
        rename_i k' γ'
        subst hδ
        cases hstep with
        | copy u v A' τ α hr =>
          rcases list_split_singleton hγ.symm with ⟨rfl, hA, rfl⟩
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hA
          rcases hA with ⟨rfl, rfl⟩
          simp only [List.nil_append, List.append_nil] at hrest
          refine CanTerm.copy hr fun B hB => ?_
          obtain ⟨k'', hk'', w', hder'⟩ := derivesN_attach_prod hrest hB
          exact ih k'' (by omega) B (g :: ψ') w' hder'
        | push u v A' B h' τ hr =>
          rcases list_split_singleton hγ.symm with ⟨rfl, hA, rfl⟩
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hA
          rcases hA with ⟨rfl, rfl⟩
          simp only [List.nil_append] at hrest
          exact CanTerm.push hr (ih k' (by omega) B (h' :: g :: ψ') w hrest)
        | pop u v A' g' τ α hr =>
          rcases list_split_singleton hγ.symm with ⟨rfl, hA, rfl⟩
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq, List.cons_append, List.cons.injEq] at hA
          rcases hA with ⟨rfl, rfl, rfl⟩
          simp only [List.nil_append, List.append_nil] at hrest
          refine CanTerm.pop hr fun B hB => ?_
          obtain ⟨k'', hk'', w', hder'⟩ := derivesN_attach_prod hrest hB
          exact ih k'' (by omega) B ψ' w' hder'

private lemma prod_append_iff_canTerm {G : IndexedGrammar (Fin 3)} {σ : List G.Flag}
    {A : G.NT} {ψ : List G.Flag} :
    Prod G A (ψ ++ σ) ↔ CanTerm G (prodSet G σ) A ψ := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨k, hk⟩ := reflTransGen_iff_derivesN.mp hw
    exact canTerm_of_derivesN k A ψ w hk
  · exact prod_of_canTerm

private def δ₁ (G : IndexedGrammar (Fin 3)) (f : G.Flag) (S : Set (NTSub G)) : Set (NTSub G) :=
  {A | CanTerm G S A.1 [f]}

private lemma prodSet_cons (G : IndexedGrammar (Fin 3)) (f : G.Flag) (σ : List G.Flag) :
    prodSet G (f :: σ) = δ₁ G f (prodSet G σ) := by
  ext A
  exact prod_append_iff_canTerm (ψ := [f])

-- ============================================================================
-- Section 4: Productive reachability ReachProd and equivalence with Useful
-- ============================================================================

private inductive ReachProd (G : IndexedGrammar (Fin 3)) : G.NT → List G.Flag → Prop
  | start : Prod G G.initial [] → ReachProd G G.initial []
  | copy {B : G.NT} {τ : List G.Flag} {α : List (Symbol (Fin 3) G.NT)} {A : G.NT} :
      ReachProd G B τ →
      IndexedRule.copy B α ∈ G.rules →
      (∀ C, nonterminal C ∈ α → Prod G C τ) →
      nonterminal A ∈ α →
      ReachProd G A τ
  | push {B : G.NT} {τ : List G.Flag} {A : G.NT} {f : G.Flag} :
      ReachProd G B τ →
      IndexedRule.push B A f ∈ G.rules →
      Prod G A (f :: τ) →
      ReachProd G A (f :: τ)
  | pop {B : G.NT} {f : G.Flag} {τ : List G.Flag} {α : List (Symbol (Fin 3) G.NT)} {A : G.NT} :
      ReachProd G B (f :: τ) →
      IndexedRule.pop B f α ∈ G.rules →
      (∀ C, nonterminal C ∈ α → Prod G C τ) →
      nonterminal A ∈ α →
      ReachProd G A τ

private lemma reachProd_mem_activeNTs {G : IndexedGrammar (Fin 3)} {A : G.NT} {σ : List G.Flag}
    (h : ReachProd G A σ) : A ∈ activeNTs G := by
  cases h with
  | start _ => exact initial_mem_activeNTs G
  | copy _ hr _ hA => exact copy_rhs_mem hr hA
  | push _ hr _ => exact push_rhs_mem hr
  | pop _ hr _ hA => exact pop_rhs_mem hr hA

private def Useful (G : IndexedGrammar (Fin 3)) (A : G.NT) (σ : List G.Flag) : Prop :=
  ∃ p s : SentForm G, ∃ w : List (Fin 3),
    ReflTransGen G.Produces [nonterminal (G.initial, [])] (p ++ nonterminal (A, σ) :: s) ∧
    ReflTransGen G.Produces (p ++ nonterminal (A, σ) :: s) (w.map terminal)

private lemma useful_of_reachProd {G : IndexedGrammar (Fin 3)} {A : G.NT} {σ : List G.Flag}
    (h : ReachProd G A σ) : Useful G A σ := by
  induction h with
  | start hp =>
    obtain ⟨w, hw⟩ := hp
    exact ⟨[], [], w, ReflTransGen.refl, hw⟩
  | @copy B τ α A _ hr hall hA ih =>
    obtain ⟨p, s, w, hreach, hterm⟩ := ih
    obtain ⟨k, hk⟩ := reflTransGen_iff_derivesN.mp hterm
    obtain ⟨α₁, α₂, rfl⟩ := List.append_of_mem hA
    have hstep : G.Produces (p ++ nonterminal (B, τ) :: s)
        (p ++ (attach τ α₁ ++ nonterminal (A, τ) :: attach τ α₂) ++ s) := by
      simpa [attach, List.map_append] using IndexedGrammar.Produces.copy p s B τ (α₁ ++ nonterminal A :: α₂) hr
    have hreach' : ReflTransGen G.Produces [nonterminal (G.initial, [])]
        ((p ++ attach τ α₁) ++ nonterminal (A, τ) :: (attach τ α₂ ++ s)) := by
      simpa [List.append_assoc] using ReflTransGen.tail hreach hstep
    have hall_new : ∀ C τ', nonterminal (C, τ') ∈ (p ++ attach τ α₁) ++ nonterminal (A, τ) :: (attach τ α₂ ++ s) →
        Prod G C τ' := by
      intro C τ' hmem
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (hp' | ha1) | (heq | ha2 | hs')
      · obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := C) (τ := τ') hk (by simp [hp'])
        exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
      · unfold attach at ha1; rw [List.mem_map] at ha1
        obtain ⟨x, hx, hxeq⟩ := ha1
        cases x with
        | terminal _ => cases hxeq
        | nonterminal D =>
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
          rcases hxeq with ⟨rfl, rfl⟩
          exact hall D (by simp [hx])
      · simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hall C (by simp)
      · unfold attach at ha2; rw [List.mem_map] at ha2
        obtain ⟨x, hx, hxeq⟩ := ha2
        cases x with
        | terminal _ => cases hxeq
        | nonterminal D =>
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
          rcases hxeq with ⟨rfl, rfl⟩
          exact hall D (by simp [hx])
      · obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := C) (τ := τ') hk (by simp [hs'])
        exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
    obtain ⟨w', hw'⟩ := derives_terminal_of_all_prod _ hall_new
    exact ⟨p ++ attach τ α₁, attach τ α₂ ++ s, w', hreach', hw'⟩
  | @push B τ A f _ hr hprod ih =>
    obtain ⟨p, s, w, hreach, hterm⟩ := ih
    obtain ⟨k, hk⟩ := reflTransGen_iff_derivesN.mp hterm
    have hstep := IndexedGrammar.Produces.push p s B A f τ hr
    have hreach' := ReflTransGen.tail hreach hstep
    have hall_new : ∀ C τ', nonterminal (C, τ') ∈ p ++ nonterminal (A, f :: τ) :: s → Prod G C τ' := by
      intro C τ' hmem
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hp' | heq | hs'
      · obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := C) (τ := τ') hk (by simp [hp'])
        exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
      · simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hprod
      · obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := C) (τ := τ') hk (by simp [hs'])
        exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
    obtain ⟨w', hw'⟩ := derives_terminal_of_all_prod _ hall_new
    exact ⟨p, s, w', hreach', hw'⟩
  | @pop B f τ α A _ hr hall hA ih =>
    obtain ⟨p, s, w, hreach, hterm⟩ := ih
    obtain ⟨k, hk⟩ := reflTransGen_iff_derivesN.mp hterm
    obtain ⟨α₁, α₂, rfl⟩ := List.append_of_mem hA
    have hstep : G.Produces (p ++ nonterminal (B, f :: τ) :: s)
        (p ++ (attach τ α₁ ++ nonterminal (A, τ) :: attach τ α₂) ++ s) := by
      simpa [attach, List.map_append] using IndexedGrammar.Produces.pop p s B f τ (α₁ ++ nonterminal A :: α₂) hr
    have hreach' : ReflTransGen G.Produces [nonterminal (G.initial, [])]
        ((p ++ attach τ α₁) ++ nonterminal (A, τ) :: (attach τ α₂ ++ s)) := by
      simpa [List.append_assoc] using ReflTransGen.tail hreach hstep
    have hall_new : ∀ C τ', nonterminal (C, τ') ∈ (p ++ attach τ α₁) ++ nonterminal (A, τ) :: (attach τ α₂ ++ s) →
        Prod G C τ' := by
      intro C τ' hmem
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with (hp' | ha1) | (heq | ha2 | hs')
      · obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := C) (τ := τ') hk (by simp [hp'])
        exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
      · unfold attach at ha1; rw [List.mem_map] at ha1
        obtain ⟨x, hx, hxeq⟩ := ha1
        cases x with
        | terminal _ => cases hxeq
        | nonterminal D =>
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
          rcases hxeq with ⟨rfl, rfl⟩
          exact hall D (by simp [hx])
      · simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        exact hall C (by simp)
      · unfold attach at ha2; rw [List.mem_map] at ha2
        obtain ⟨x, hx, hxeq⟩ := ha2
        cases x with
        | terminal _ => cases hxeq
        | nonterminal D =>
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
          rcases hxeq with ⟨rfl, rfl⟩
          exact hall D (by simp [hx])
      · obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := C) (τ := τ') hk (by simp [hs'])
        exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
    obtain ⟨w', hw'⟩ := derives_terminal_of_all_prod _ hall_new
    exact ⟨p ++ attach τ α₁, attach τ α₂ ++ s, w', hreach', hw'⟩

private lemma reachProd_of_derives_useful {G : IndexedGrammar (Fin 3)} {γ : SentForm G}
    (hreach : ReflTransGen G.Produces [nonterminal (G.initial, [])] γ) :
    (∃ w : List (Fin 3), ReflTransGen G.Produces γ (w.map terminal)) →
    ∀ A σ, nonterminal (A, σ) ∈ γ → ReachProd G A σ := by
  induction hreach with
  | refl =>
    intro hterm A σ hmem
    simp only [List.mem_singleton, Symbol.nonterminal.injEq, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩
    exact ReachProd.start hterm
  | tail _ hstep ih =>
    intro ⟨w, hterm⟩ A σ hmem
    have ih' := ih ⟨w, ReflTransGen.head hstep hterm⟩
    obtain ⟨k, hk⟩ := reflTransGen_iff_derivesN.mp hterm
    cases hstep with
    | copy u v B τ α hr =>
      simp only [List.mem_append] at hmem
      rcases hmem with (hu | ha) | hv
      · exact ih' A σ (by simp [hu])
      · unfold attach at ha; rw [List.mem_map] at ha
        obtain ⟨x, hx, hxeq⟩ := ha
        cases x with
        | terminal _ => cases hxeq
        | nonterminal C =>
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
          rcases hxeq with ⟨rfl, rfl⟩
          have hB : ReachProd G B τ := ih' B τ (by simp)
          refine ReachProd.copy hB hr (fun D hD => ?_) hx
          obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := D) (τ := τ) hk (by simp [mem_attach_of_mem hD])
          exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
      · exact ih' A σ (by simp [hv])
    | push u v B C f τ hr =>
      simp only [List.mem_append, List.mem_cons] at hmem
      rcases hmem with hu | heq | hv
      · exact ih' A σ (by simp [hu])
      · simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at heq
        rcases heq with ⟨rfl, rfl⟩
        have hB : ReachProd G B τ := ih' B τ (by simp)
        obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := A) (τ := f :: τ) hk (by simp)
        exact ReachProd.push hB hr ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
      · exact ih' A σ (by simp [hv])
    | pop u v B f τ α hr =>
      simp only [List.mem_append] at hmem
      rcases hmem with (hu | ha) | hv
      · exact ih' A σ (by simp [hu])
      · unfold attach at ha; rw [List.mem_map] at ha
        obtain ⟨x, hx, hxeq⟩ := ha
        cases x with
        | terminal _ => cases hxeq
        | nonterminal C =>
          simp only [Symbol.nonterminal.injEq, Prod.mk.injEq] at hxeq
          rcases hxeq with ⟨rfl, rfl⟩
          have hB : ReachProd G B (f :: τ) := ih' B (f :: τ) (by simp)
          refine ReachProd.pop hB hr (fun D hD => ?_) hx
          obtain ⟨_, _, w', dw'⟩ := derivesN_mem_prod (B := D) (τ := τ) hk (by simp [mem_attach_of_mem hD])
          exact ⟨w', reflTransGen_iff_derivesN.mpr ⟨_, dw'⟩⟩
      · exact ih' A σ (by simp [hv])

private lemma useful_iff_reachProd {G : IndexedGrammar (Fin 3)} {A : G.NT} {σ : List G.Flag} :
    Useful G A σ ↔ ReachProd G A σ := by
  constructor
  · rintro ⟨p, s, w, hreach, hterm⟩
    exact reachProd_of_derives_useful hreach ⟨w, hterm⟩ A σ (by simp)
  · exact useful_of_reachProd

-- ============================================================================
-- Section 5: Bottom-up automaton for ReachProd via StayReach
-- ============================================================================

private def reachSet (G : IndexedGrammar (Fin 3)) (σ : List G.Flag) : Set (NTSub G) :=
  {A | ReachProd G A.1 σ}

private inductive StayReach (G : IndexedGrammar (Fin 3)) (S : Set (NTSub G)) (C : NTSub G) :
    G.NT → List G.Flag → Prop
  | refl : C ∈ S → StayReach G S C C.1 []
  | copy {B : G.NT} {ψ : List G.Flag} {α : List (Symbol (Fin 3) G.NT)} {A : G.NT} :
      StayReach G S C B ψ →
      IndexedRule.copy B α ∈ G.rules →
      (∀ D, nonterminal D ∈ α → CanTerm G S D ψ) →
      nonterminal A ∈ α →
      StayReach G S C A ψ
  | push {B : G.NT} {ψ : List G.Flag} {A : G.NT} {g : G.Flag} :
      StayReach G S C B ψ →
      IndexedRule.push B A g ∈ G.rules →
      CanTerm G S A (g :: ψ) →
      StayReach G S C A (g :: ψ)
  | pop {B : G.NT} {g : G.Flag} {ψ : List G.Flag} {α : List (Symbol (Fin 3) G.NT)} {A : G.NT} :
      StayReach G S C B (g :: ψ) →
      IndexedRule.pop B g α ∈ G.rules →
      (∀ D, nonterminal D ∈ α → CanTerm G S D ψ) →
      nonterminal A ∈ α →
      StayReach G S C A ψ

private lemma reachProd_of_stayReach {G : IndexedGrammar (Fin 3)} {τ : List G.Flag}
    {C : NTSub G} (hC : ReachProd G C.1 τ) {A : G.NT} {ψ : List G.Flag}
    (h : StayReach G (prodSet G τ) C A ψ) :
    ReachProd G A (ψ ++ τ) := by
  induction h with
  | refl _ => simpa using hC
  | copy _ hr hall hA ih =>
    exact ReachProd.copy ih hr (fun D hD => prod_append_iff_canTerm.mpr (hall D hD)) hA
  | push _ hr hc ih =>
    exact ReachProd.push ih hr (prod_append_iff_canTerm.mpr hc)
  | pop _ hr hall hA ih =>
    exact ReachProd.pop ih hr (fun D hD => prod_append_iff_canTerm.mpr (hall D hD)) hA

private lemma stayReach_of_reachProd_append {G : IndexedGrammar (Fin 3)} {X : G.NT} {τ : List G.Flag}
    (h : ReachProd G X τ) :
    ∀ (σ : List G.Flag) (f : G.Flag) (ψ : List G.Flag), τ = ψ ++ (f :: σ) →
      ∃ B : NTSub G, ReachProd G B.1 σ ∧
        ∃ C : NTSub G, IndexedRule.push B.1 C.1 f ∈ G.rules ∧
          Prod G C.1 (f :: σ) ∧ StayReach G (prodSet G (f :: σ)) C X ψ := by
  induction h with
  | start _ =>
    intro σ f ψ heq
    cases ψ with
    | nil => cases heq
    | cons _ _ => cases heq
  | copy _ hr hall hA ih =>
    intro σ f ψ heq
    obtain ⟨B₀, hB₀, C₀, hpush, hprod, hstay⟩ := ih σ f ψ heq
    refine ⟨B₀, hB₀, C₀, hpush, hprod, StayReach.copy hstay hr (fun D hD => ?_) hA⟩
    exact prod_append_iff_canTerm.mp (heq ▸ hall D hD)
  | push hB hr hprod ih =>
    intro σ f ψ heq
    cases ψ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, rfl⟩
      refine ⟨⟨_, push_lhs_mem hr⟩, hB, ⟨_, push_rhs_mem hr⟩, hr, hprod, StayReach.refl hprod⟩
    | cons g' ψ' =>
      simp only [List.cons_append, List.cons.injEq] at heq
      rcases heq with ⟨rfl, hτ'⟩
      obtain ⟨B₀, hB₀, C₀, hpush, hprodC, hstay⟩ := ih σ f ψ' hτ'
      refine ⟨B₀, hB₀, C₀, hpush, hprodC, StayReach.push hstay hr ?_⟩
      rw [hτ'] at hprod
      exact prod_append_iff_canTerm.mp hprod
  | pop _ hr hall hA ih =>
    intro σ f ψ heq
    obtain ⟨B₀, hB₀, C₀, hpush, hprod, hstay⟩ := ih σ f (_ :: ψ) (by rw [heq]; rfl)
    refine ⟨B₀, hB₀, C₀, hpush, hprod, StayReach.pop hstay hr (fun D hD => ?_) hA⟩
    exact prod_append_iff_canTerm.mp (heq ▸ hall D hD)

private def δ (G : IndexedGrammar (Fin 3)) (f : G.Flag)
    (q : Set (NTSub G) × Set (NTSub G)) : Set (NTSub G) × Set (NTSub G) :=
  let S' := δ₁ G f q.1
  (S', {A | ∃ B ∈ q.2, ∃ C ∈ S', IndexedRule.push B.1 C.1 f ∈ G.rules ∧ StayReach G S' C A.1 []})

private lemma foldr_eq_prodSet_reachSet (G : IndexedGrammar (Fin 3)) (σ : List G.Flag) :
    σ.foldr (δ G) (prodSet G [], reachSet G []) = (prodSet G σ, reachSet G σ) := by
  induction σ with
  | nil => rfl
  | cons f σ ih =>
    simp only [List.foldr_cons, ih, δ]
    have hS : δ₁ G f (prodSet G σ) = prodSet G (f :: σ) := (prodSet_cons G f σ).symm
    apply Prod.ext hS
    rw [hS]
    ext A
    simp only [Set.mem_ofPred_eq, reachSet, prodSet]
    constructor
    · rintro ⟨B, hB, C, hC, hpush, hstay⟩
      exact reachProd_of_stayReach (ReachProd.push hB hpush hC) hstay
    · intro hA
      obtain ⟨B, hB, C, hpush, hprod, hstay⟩ := stayReach_of_reachProd_append hA σ f [] rfl
      exact ⟨B, hB, C, hprod, hpush, hstay⟩

end MixRegular

theorem OMA.solution : OMA.R_mix_not_indexed_R1.H1 := by
  intro G
  open scoped Classical in
  have : Finite (MixRegular.NTSub G) := Finite.of_fintype _
  refine ⟨Set (MixRegular.NTSub G) × Set (MixRegular.NTSub G), inferInstance,
    (MixRegular.prodSet G [], MixRegular.reachSet G []), MixRegular.δ G,
    fun A q => ∃ h : A ∈ MixRegular.activeNTs G, ⟨A, h⟩ ∈ q.2, ?_⟩
  intro A σ
  rw [MixRegular.foldr_eq_prodSet_reachSet G σ]
  simp only [MixRegular.reachSet, Set.mem_ofPred_eq]
  rw [← MixRegular.useful_iff_reachProd]
  exact ⟨fun ⟨_, h⟩ => h, fun h => ⟨MixRegular.reachProd_mem_activeNTs (MixRegular.useful_iff_reachProd.mp h), h⟩⟩
