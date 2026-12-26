import OMAReductions.R_mix_not_indexed_R1
import Mathlib

-- Step mix-not-indexed.R1.H2: finite register bank for productive indexed grammar configurations
-- Credit: @longvvy

namespace OMA.MixNotIndexedR1H2

open OMA.S_mix_not_indexed OMA.R_mix_not_indexed_R1 Relation ReflTransGen Symbol

/-- Vector contribution of a terminal symbol in `Fin 3`. -/
def vec (a : Fin 3) : ℤ × ℤ :=
  if a = 0 then (1, 0) else if a = 1 then (0, 1) else (-1, -1)

/-- Total displacement (Parikh projection to `ℤ × ℤ`) of a terminal word. -/
def parikh (w : List (Fin 3)) : ℤ × ℤ :=
  (w.map vec).sum

/-- Left-hand-side nonterminal of an indexed grammar rule. -/
def ruleLHS {T N F : Type} : IndexedRule T N F → N
  | .copy A _ => A
  | .push A _ _ => A
  | .pop A _ _ => A

/-- A nonterminal `A` is productive at stack `σ` if `[nonterminal (A, σ)]` derives some terminal word. -/
def Productive (G : IndexedGrammar (Fin 3)) (σ : List G.Flag) (A : G.NT) : Prop :=
  ∃ w : List (Fin 3), ReflTransGen G.Produces [nonterminal (A, σ)] (w.map terminal)

/-- Step-counted derivations of `G`. -/
inductive DerivesN (G : IndexedGrammar (Fin 3)) :
    ℕ → List (Symbol (Fin 3) (G.NT × List G.Flag)) →
      List (Symbol (Fin 3) (G.NT × List G.Flag)) → Prop
  | zero (x) : DerivesN G 0 x x
  | step {n x y z} : G.Produces x y → DerivesN G n y z → DerivesN G (n + 1) x z

lemma derivesN_of_reflTransGen {G : IndexedGrammar (Fin 3)}
    {x y : List (Symbol (Fin 3) (G.NT × List G.Flag))}
    (h : ReflTransGen G.Produces x y) : ∃ n, DerivesN G n x y := by
  induction h using ReflTransGen.head_induction_on with
  | refl => exact ⟨0, .zero _⟩
  | @head a b hab _ ih =>
    obtain ⟨n, hn⟩ := ih
    exact ⟨n + 1, .step hab hn⟩

lemma reflTransGen_of_derivesN {G : IndexedGrammar (Fin 3)}
    {n : ℕ} {x y : List (Symbol (Fin 3) (G.NT × List G.Flag))}
    (h : DerivesN G n x y) : ReflTransGen G.Produces x y := by
  induction h with
  | zero _ => exact .refl
  | step hab _ ih => exact .head hab ih

private lemma eq_singleton_append_cons {α : Type*} {p q : List α} {x y : α}
    (h : p ++ x :: q = [y]) : p = [] ∧ x = y ∧ q = [] := by
  cases p with
  | nil => simpa using h
  | cons a p' =>
    simp only [List.cons_append, List.cons.injEq] at h
    exact absurd h.2 (List.append_ne_nil_of_right_ne_nil p' (List.cons_ne_nil x q))

lemma productive_mem_ruleLHS {G : IndexedGrammar (Fin 3)} {σ : List G.Flag} {A : G.NT}
    (h : Productive G σ A) : A ∈ G.rules.map ruleLHS := by
  obtain ⟨w, hw⟩ := h
  rcases ReflTransGen.cases_head hw with heq | ⟨y, hstep, _⟩
  · have hmem : nonterminal (A, σ) ∈ (w.map terminal : List (Symbol (Fin 3) (G.NT × List G.Flag))) := by
      rw [← heq]; simp
    rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
    cases ha
  · generalize hx : ([nonterminal (A, σ)] : List (Symbol (Fin 3) (G.NT × List G.Flag))) = x at hstep
    cases hstep with
    | copy p q A' σ' α hr =>
      obtain ⟨_, hA, _⟩ := eq_singleton_append_cons hx.symm
      cases hA
      exact List.mem_map.mpr ⟨.copy A α, hr, rfl⟩
    | push p q A' B f σ' hr =>
      obtain ⟨_, hA, _⟩ := eq_singleton_append_cons hx.symm
      cases hA
      exact List.mem_map.mpr ⟨.push A B f, hr, rfl⟩
    | pop p q A' f σ' α hr =>
      obtain ⟨_, hA, _⟩ := eq_singleton_append_cons hx.symm
      cases hA
      exact List.mem_map.mpr ⟨.pop A f α, hr, rfl⟩

private lemma split_append_cons {α : Type*} {s₁ s₂ p q : List α} {x : α}
    (h : s₁ ++ s₂ = p ++ x :: q) :
    (∃ q', s₁ = p ++ x :: q' ∧ q = q' ++ s₂) ∨
    (∃ p', s₂ = p' ++ x :: q ∧ p = s₁ ++ p') := by
  rcases List.append_eq_append_iff.mp h with ⟨c, rfl, hc⟩ | ⟨c, rfl, hc⟩
  · right
    exact ⟨c, hc, rfl⟩
  · cases c with
    | nil =>
      right
      exact ⟨[], by simpa using hc.symm, by simp⟩
    | cons y c' =>
      simp only [List.cons_append, List.cons.injEq] at hc
      rcases hc with ⟨rfl, rfl⟩
      left
      exact ⟨c', rfl, rfl⟩

lemma produces_append {G : IndexedGrammar (Fin 3)}
    {s₁ s₂ y : List (Symbol (Fin 3) (G.NT × List G.Flag))}
    (h : G.Produces (s₁ ++ s₂) y) :
    (∃ s₁', G.Produces s₁ s₁' ∧ y = s₁' ++ s₂) ∨
    (∃ s₂', G.Produces s₂ s₂' ∧ y = s₁ ++ s₂') := by
  generalize heq : s₁ ++ s₂ = x at h
  cases h with
  | copy p q A σ α hr =>
    rcases split_append_cons heq with ⟨q', rfl, rfl⟩ | ⟨p', rfl, rfl⟩
    · left
      exact ⟨p ++ attach σ α ++ q', .copy p q' A σ α hr, by simp [List.append_assoc]⟩
    · right
      exact ⟨p' ++ attach σ α ++ q, .copy p' q A σ α hr, by simp [List.append_assoc]⟩
  | push p q A B f σ hr =>
    rcases split_append_cons heq with ⟨q', rfl, rfl⟩ | ⟨p', rfl, rfl⟩
    · left
      exact ⟨p ++ nonterminal (B, f :: σ) :: q', .push p q' A B f σ hr, by simp [List.append_assoc]⟩
    · right
      exact ⟨p' ++ nonterminal (B, f :: σ) :: q, .push p' q A B f σ hr, by simp [List.append_assoc]⟩
  | pop p q A f σ α hr =>
    rcases split_append_cons heq with ⟨q', rfl, rfl⟩ | ⟨p', rfl, rfl⟩
    · left
      exact ⟨p ++ attach σ α ++ q', .pop p q' A f σ α hr, by simp [List.append_assoc]⟩
    · right
      exact ⟨p' ++ attach σ α ++ q, .pop p' q A f σ α hr, by simp [List.append_assoc]⟩

lemma derivesN_split {G : IndexedGrammar (Fin 3)} :
    ∀ {n : ℕ} {s₁ s₂ : List (Symbol (Fin 3) (G.NT × List G.Flag))} {w : List (Fin 3)},
      DerivesN G n (s₁ ++ s₂) (w.map terminal) →
      ∃ n₁ n₂ w₁ w₂, n₁ + n₂ = n ∧ w = w₁ ++ w₂ ∧
        DerivesN G n₁ s₁ (w₁.map terminal) ∧ DerivesN G n₂ s₂ (w₂.map terminal) := by
  intro n
  induction n with
  | zero =>
    intro s₁ s₂ w h
    generalize hx : s₁ ++ s₂ = x at h
    generalize hy : w.map terminal = y at h
    cases h with
    | zero =>
      subst hx
      obtain ⟨w₁, w₂, rfl, hs₁, hs₂⟩ := List.map_eq_append_iff.mp hy
      exact ⟨0, 0, w₁, w₂, rfl, rfl, hs₁ ▸ .zero _, hs₂ ▸ .zero _⟩
  | succ n ih =>
    intro s₁ s₂ w h
    generalize hx : s₁ ++ s₂ = x at h
    generalize hy : w.map terminal = y at h
    cases h with
    | step hstep hrest =>
      subst hx hy
      rcases produces_append hstep with ⟨s₁', hs₁', rfl⟩ | ⟨s₂', hs₂', rfl⟩
      · obtain ⟨n₁, n₂, w₁, w₂, hn, rfl, h₁, h₂⟩ := ih hrest
        exact ⟨n₁ + 1, n₂, w₁, w₂, by omega, rfl, .step hs₁' h₁, h₂⟩
      · obtain ⟨n₁, n₂, w₁, w₂, hn, rfl, h₁, h₂⟩ := ih hrest
        exact ⟨n₁, n₂ + 1, w₁, w₂, by omega, rfl, h₁, .step hs₂' h₂⟩

lemma derivesN_mem {G : IndexedGrammar (Fin 3)}
    {n : ℕ} {s : List (Symbol (Fin 3) (G.NT × List G.Flag))} {w : List (Fin 3)}
    (h : DerivesN G n s (w.map terminal))
    {A : G.NT} {ρ : List G.Flag} (hmem : nonterminal (A, ρ) ∈ s) :
    ∃ (n' : ℕ) (w' : List (Fin 3)), n' ≤ n ∧ DerivesN G n' [nonterminal (A, ρ)] (w'.map terminal) := by
  obtain ⟨l, r, rfl⟩ := List.mem_iff_append.mp hmem
  obtain ⟨n₁, n₂, w₁, w₂, hn, _, _, h₂⟩ := derivesN_split h
  have h₂' : DerivesN G n₂ ([nonterminal (A, ρ)] ++ r) (w₂.map terminal) := by simpa using h₂
  obtain ⟨n₃, n₄, w₃, w₄, hn', _, h₃, _⟩ := derivesN_split h₂'
  exact ⟨n₃, w₃, by omega, h₃⟩

/-- `DerivesFromBase G P A u sent` means `[nonterminal (A, u ++ σ)]` derives `attach σ sent`
without ever rewriting a nonterminal whose prefix above `σ` is empty, and every nonterminal
remaining in `sent` satisfies `P`. -/
inductive DerivesFromBase (G : IndexedGrammar (Fin 3)) (P : G.NT → Prop) :
    G.NT → List G.Flag → List (Symbol (Fin 3) G.NT) → Prop
  | base {A : G.NT} (hP : P A) :
      DerivesFromBase G P A [] [nonterminal A]
  | copy {A : G.NT} {g : G.Flag} {u : List G.Flag}
      {α : List (Symbol (Fin 3) G.NT)}
      {child : G.NT → List (Symbol (Fin 3) G.NT)}
      (hrule : IndexedRule.copy A α ∈ G.rules)
      (hchild : ∀ B, nonterminal B ∈ α → DerivesFromBase G P B (g :: u) (child B)) :
      DerivesFromBase G P A (g :: u)
        (α.flatMap fun
          | terminal a => [terminal a]
          | nonterminal B => child B)
  | push {A B : G.NT} {f g : G.Flag} {u : List G.Flag}
      {sent : List (Symbol (Fin 3) G.NT)}
      (hrule : IndexedRule.push A B f ∈ G.rules)
      (hnext : DerivesFromBase G P B (f :: g :: u) sent) :
      DerivesFromBase G P A (g :: u) sent
  | pop {A : G.NT} {g : G.Flag} {u : List G.Flag}
      {α : List (Symbol (Fin 3) G.NT)}
      {child : G.NT → List (Symbol (Fin 3) G.NT)}
      (hrule : IndexedRule.pop A g α ∈ G.rules)
      (hchild : ∀ B, nonterminal B ∈ α → DerivesFromBase G P B u (child B)) :
      DerivesFromBase G P A (g :: u)
        (α.flatMap fun
          | terminal a => [terminal a]
          | nonterminal B => child B)

private lemma derives_attach_flatMap {G : IndexedGrammar (Fin 3)}
    {ρ σ : List G.Flag} {α : List (Symbol (Fin 3) G.NT)}
    {child : G.NT → List (Symbol (Fin 3) G.NT)}
    (h : ∀ B, nonterminal B ∈ α →
      ReflTransGen G.Produces [nonterminal (B, ρ)] (attach σ (child B))) :
    ReflTransGen G.Produces (attach ρ α)
      (attach σ (α.flatMap fun
        | terminal a => [terminal a]
        | nonterminal B => child B)) := by
  induction α with
  | nil => exact .refl
  | cons z α ih =>
    have ih' := ih (fun B hB => h B (List.mem_cons_of_mem _ hB))
    cases z with
    | terminal a =>
      have h1 : attach ρ (terminal a :: α) = [terminal a] ++ attach ρ α := rfl
      have h2 : attach σ ((terminal a :: α).flatMap fun
          | terminal a => [terminal a]
          | nonterminal B => child B) =
          [terminal a] ++ attach σ (α.flatMap fun
            | terminal a => [terminal a]
            | nonterminal B => child B) := rfl
      rw [h1, h2]
      exact combine .refl ih'
    | nonterminal B =>
      have h1 : attach ρ (nonterminal B :: α) = [nonterminal (B, ρ)] ++ attach ρ α := rfl
      have h2 : attach σ ((nonterminal B :: α).flatMap fun
          | terminal a => [terminal a]
          | nonterminal B => child B) =
          attach σ (child B) ++ attach σ (α.flatMap fun
            | terminal a => [terminal a]
            | nonterminal B => child B) := by
        simp [attach, List.flatMap_cons, List.map_append]
      rw [h1, h2]
      exact combine (h B (by simp)) ih'

lemma derivesFromBase_sound {G : IndexedGrammar (Fin 3)} {P : G.NT → Prop}
    {A : G.NT} {u : List G.Flag} {sent : List (Symbol (Fin 3) G.NT)}
    (h : DerivesFromBase G P A u sent) :
    (∀ B, nonterminal B ∈ sent → P B) ∧
    ∀ σ : List G.Flag, ReflTransGen G.Produces [nonterminal (A, u ++ σ)] (attach σ sent) := by
  induction h with
  | base hP =>
    refine ⟨?_, fun σ => .refl⟩
    intro B hB
    simp only [List.mem_singleton, nonterminal.injEq] at hB
    exact hB ▸ hP
  | @copy A g u α child hrule _ ih =>
    constructor
    · intro C hC
      rw [List.mem_flatMap] at hC
      rcases hC with ⟨z, hz, hCz⟩
      cases z with
      | terminal a => simp at hCz
      | nonterminal B => exact (ih B hz).1 C hCz
    · intro σ
      have hstep : G.Produces [nonterminal (A, (g :: u) ++ σ)] (attach ((g :: u) ++ σ) α) := by
        simpa using IndexedGrammar.Produces.copy [] [] A ((g :: u) ++ σ) α hrule
      exact .head hstep (derives_attach_flatMap (fun B hB => (ih B hB).2 σ))
  | @push A B f g u sent hrule _ ih =>
    refine ⟨ih.1, fun σ => ?_⟩
    have hstep : G.Produces [nonterminal (A, (g :: u) ++ σ)]
        [nonterminal (B, (f :: g :: u) ++ σ)] := by
      simpa using IndexedGrammar.Produces.push [] [] A B f ((g :: u) ++ σ) hrule
    exact .head hstep (ih.2 σ)
  | @pop A g u α child hrule _ ih =>
    constructor
    · intro C hC
      rw [List.mem_flatMap] at hC
      rcases hC with ⟨z, hz, hCz⟩
      cases z with
      | terminal a => simp at hCz
      | nonterminal B => exact (ih B hz).1 C hCz
    · intro σ
      have hstep : G.Produces [nonterminal (A, (g :: u) ++ σ)] (attach (u ++ σ) α) := by
        simpa using IndexedGrammar.Produces.pop [] [] A g (u ++ σ) α hrule
      exact .head hstep (derives_attach_flatMap (fun B hB => (ih B hB).2 σ))

lemma derivesFromBase_complete {G : IndexedGrammar (Fin 3)} {σ : List G.Flag} :
    ∀ {n : ℕ} {A : G.NT} {u : List G.Flag} {w : List (Fin 3)},
      DerivesN G n [nonterminal (A, u ++ σ)] (w.map terminal) →
      ∃ sent, DerivesFromBase G (Productive G σ) A u sent := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | h n ih =>
    intro A u w hderiv
    cases u with
    | nil =>
      refine ⟨[nonterminal A], .base ⟨w, ?_⟩⟩
      simpa using reflTransGen_of_derivesN hderiv
    | cons g u' =>
      generalize hx : ([nonterminal (A, (g :: u') ++ σ)] : List (Symbol (Fin 3) (G.NT × List G.Flag))) = x at hderiv
      generalize hy : w.map terminal = y at hderiv
      cases hderiv with
      | zero =>
        subst hx
        have hmem : nonterminal (A, (g :: u') ++ σ) ∈
            (w.map terminal : List (Symbol (Fin 3) (G.NT × List G.Flag))) := by
          rw [hy]; simp
        rcases List.mem_map.mp hmem with ⟨a, _, ha⟩
        cases ha
      | @step m _ y' _ hstep hrest =>
        subst hy
        cases hstep with
        | copy p q A' ρ α hrule =>
          obtain ⟨rfl, hpair, rfl⟩ := eq_singleton_append_cons hx.symm
          simp only [nonterminal.injEq, Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          simp only [List.nil_append, List.append_nil] at hrest
          have hchild_ex : ∀ B, nonterminal B ∈ α →
              ∃ sent, DerivesFromBase G (Productive G σ) B (g :: u') sent := by
            intro B hB
            have hmem : nonterminal (B, (g :: u') ++ σ) ∈ attach ((g :: u') ++ σ) α :=
              List.mem_map.mpr ⟨nonterminal B, hB, rfl⟩
            obtain ⟨n', w', hn', hd'⟩ := derivesN_mem hrest hmem
            exact ih n' (by omega) hd'
          let child : G.NT → List (Symbol (Fin 3) G.NT) := fun B =>
            if h : ∃ sent, DerivesFromBase G (Productive G σ) B (g :: u') sent then
              Classical.choose h
            else []
          refine ⟨_, .copy hrule (child := child) fun B hB => ?_⟩
          have hex := hchild_ex B hB
          simpa [child, hex] using Classical.choose_spec hex
        | push p q A' B f ρ hrule =>
          obtain ⟨rfl, hpair, rfl⟩ := eq_singleton_append_cons hx.symm
          simp only [nonterminal.injEq, Prod.mk.injEq] at hpair
          rcases hpair with ⟨rfl, rfl⟩
          simp only [List.nil_append] at hrest
          obtain ⟨sent, hsent⟩ := ih m (Nat.lt_succ_self m) (u := f :: g :: u') hrest
          exact ⟨sent, .push hrule hsent⟩
        | pop p q A' f ρ α hrule =>
          obtain ⟨rfl, hpair, rfl⟩ := eq_singleton_append_cons hx.symm
          simp only [nonterminal.injEq, Prod.mk.injEq, List.cons_append, List.cons.injEq] at hpair
          rcases hpair with ⟨rfl, rfl, rfl⟩
          simp only [List.nil_append, List.append_nil] at hrest
          have hchild_ex : ∀ B, nonterminal B ∈ α →
              ∃ sent, DerivesFromBase G (Productive G σ) B u' sent := by
            intro B hB
            have hmem : nonterminal (B, u' ++ σ) ∈ attach (u' ++ σ) α :=
              List.mem_map.mpr ⟨nonterminal B, hB, rfl⟩
            obtain ⟨n', w', hn', hd'⟩ := derivesN_mem hrest hmem
            exact ih n' (by omega) hd'
          let child : G.NT → List (Symbol (Fin 3) G.NT) := fun B =>
            if h : ∃ sent, DerivesFromBase G (Productive G σ) B u' sent then
              Classical.choose h
            else []
          refine ⟨_, .pop hrule (child := child) fun B hB => ?_⟩
          have hex := hchild_ex B hB
          simpa [child, hex] using Classical.choose_spec hex

lemma productive_cons_iff {G : IndexedGrammar (Fin 3)} (f : G.Flag) (σ : List G.Flag) (A : G.NT) :
    Productive G (f :: σ) A ↔ ∃ sent, DerivesFromBase G (Productive G σ) A [f] sent := by
  constructor
  · rintro ⟨w, hw⟩
    obtain ⟨n, hn⟩ := derivesN_of_reflTransGen hw
    exact derivesFromBase_complete (u := [f]) hn
  · rintro ⟨sent, hsent⟩
    obtain ⟨hP, hpath⟩ := derivesFromBase_sound hsent
    obtain ⟨w, hw⟩ := gather (G := G) (attach σ sent) (fun B ρ hB => by
      rcases List.mem_map.mp hB with ⟨z, hz, hzEq⟩
      cases z with
      | terminal a => cases hzEq
      | nonterminal C =>
        simp only [nonterminal.injEq, Prod.mk.injEq] at hzEq
        rcases hzEq with ⟨rfl, rfl⟩
        exact hP C hz)
    exact ⟨w, (hpath σ).trans hw⟩

private lemma list_sum_eq_of_nodup {α M : Type*} [AddCommMonoid M] [DecidableEq α]
    {l : List α} (hl : l.Nodup) (f : α → M) (x : α)
    (h0 : ∀ y ∈ l, y ≠ x → f y = 0) :
    (l.map f).sum = if x ∈ l then f x else 0 := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons, List.sum_cons, ih hl.2 (fun z hz => h0 z (List.mem_cons_of_mem _ hz))]
    by_cases hyx : y = x
    · subst hyx
      simp [hl.1]
    · have hfy : f y = 0 := h0 y (by simp) hyx
      simp [hfy, List.mem_cons, Ne.symm hyx]

private lemma sum_map_flatMap {α β M : Type*} [AddCommMonoid M]
    (l : List α) (g : α → List β) (v : β → M) :
    ((l.flatMap g).map v).sum = (l.map (fun y => ((g y).map v).sum)).sum := by
  induction l with
  | nil => simp
  | cons y ys ih =>
    simp [List.flatMap_cons, List.map_append, List.sum_append, ih]

private lemma foldr_conj {F α β M : Type*} [AddCommMonoid M]
    (e : α ≃ β) (bReg : α → M) (mReg : F → α → List α) :
    let b : β → M := fun j => bReg (e.symm j)
    let m : F → β → List β := fun f j => (mReg f (e.symm j)).map e
    ∀ (σ : List F) (j : β),
      (σ.foldr (fun f v j => ((m f j).map v).sum) b) j =
      (σ.foldr (fun f v r => ((mReg f r).map v).sum) bReg) (e.symm j) := by
  intro b m σ
  induction σ with
  | nil => intro j; rfl
  | cons f σ ih =>
    intro j
    dsimp only [List.foldr_cons, m]
    rw [List.map_map]
    congr 1
    apply List.map_congr_left
    intro r _
    rw [Function.comp_apply, ih (e r), e.symm_apply_apply]

/-- Main proof of `OMA.R_mix_not_indexed_R1.H2`. -/
theorem main : H2 := by
  intro G
  classical
  let activeNT : Finset G.NT := (G.rules.map ruleLHS).toFinset
  let NT' := {A : G.NT // A ∈ activeNT}
  let State := Finset NT'
  let inState : State → G.NT → Prop := fun T A => ∃ h : A ∈ activeNT, ⟨A, h⟩ ∈ T
  let S : List G.Flag → State := fun σ =>
    Finset.univ.filter (fun A : NT' => Productive G σ A.1)
  have inState_S : ∀ σ A, inState (S σ) A ↔ Productive G σ A := by
    intro σ A
    constructor
    · rintro ⟨h, hmem⟩
      exact (Finset.mem_filter.mp hmem).2
    · intro hprod
      have hact : A ∈ activeNT := List.mem_toFinset.mpr (productive_mem_ruleLHS hprod)
      exact ⟨hact, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod⟩⟩
  let δ : G.Flag → State → State := fun f T =>
    Finset.univ.filter (fun A : NT' => ∃ sent, DerivesFromBase G (inState T) A.1 [f] sent)
  have hS_cons : ∀ f σ, S (f :: σ) = δ f (S σ) := by
    intro f σ
    ext A
    simp only [S, δ, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [productive_cons_iff]
    have hpred : inState (S σ) = Productive G σ := funext (fun B => propext (inState_S σ B))
    rw [hpred]
  let Reg := ((State × Fin 3) ⊕ (State × NT')) ⊕ (NT' ⊕ Unit)
  let rConst : State → Fin 3 → Reg := fun T a => Sum.inl (Sum.inl (T, a))
  let rNT : State → NT' → Reg := fun T A => Sum.inl (Sum.inr (T, A))
  let rOut : NT' → Reg := fun A => Sum.inr (Sum.inl A)
  let rDummy : Reg := Sum.inr (Sum.inr ())
  let symReg : State → Symbol (Fin 3) G.NT → Reg := fun T z =>
    match z with
    | terminal a => rConst T a
    | nonterminal B => if h : B ∈ activeNT then rNT T ⟨B, h⟩ else rDummy
  let sentRegs : State → List (Symbol (Fin 3) G.NT) → List Reg := fun T sent =>
    sent.map (symReg T)
  let chosenSent : State → G.Flag → NT' → List (Symbol (Fin 3) G.NT) := fun T f A =>
    if h : ∃ sent, DerivesFromBase G (inState T) A.1 [f] sent then
      Classical.choose h
    else []
  let w0 : ∀ A : NT', A ∈ S [] → List (Fin 3) := fun A h =>
    Classical.choose (Finset.mem_filter.mp h).2
  let bReg : Reg → ℤ × ℤ := fun r =>
    match r with
    | Sum.inl (Sum.inl (T, a)) => if T = S [] then vec a else 0
    | Sum.inl (Sum.inr (T, A)) => if h : T = S [] ∧ A ∈ S [] then parikh (w0 A h.2) else 0
    | Sum.inr (Sum.inl A) => if h : A ∈ S [] then parikh (w0 A h) else 0
    | Sum.inr (Sum.inr ()) => 0
  let mReg : G.Flag → Reg → List Reg := fun f r =>
    match r with
    | Sum.inl (Sum.inl (T', a)) =>
        (Finset.univ.filter (fun T : State => δ f T = T')).toList.map (fun T => rConst T a)
    | Sum.inl (Sum.inr (T', A)) =>
        (Finset.univ.filter (fun T : State => δ f T = T')).toList.flatMap
          (fun T => sentRegs T (chosenSent T f A))
    | Sum.inr (Sum.inl A) =>
        (Finset.univ.filter (fun T : State => A ∈ δ f T)).toList.flatMap
          (fun T => sentRegs T (chosenSent T f A))
    | Sum.inr (Sum.inr ()) => []
  let d : ℕ := Fintype.card Reg
  let e : Reg ≃ Fin d := Fintype.equivFin Reg
  let i : G.NT → Fin d := fun A => if h : A ∈ activeNT then e (rOut ⟨A, h⟩) else e rDummy
  let b : Fin d → ℤ × ℤ := fun j => bReg (e.symm j)
  let m : G.Flag → Fin d → List (Fin d) := fun f j => (mReg f (e.symm j)).map e
  refine ⟨d, i, b, m, ?_⟩
  let stepReg : G.Flag → (Reg → ℤ × ℤ) → (Reg → ℤ × ℤ) := fun f v r => ((mReg f r).map v).sum
  let evalReg : List G.Flag → Reg → ℤ × ℤ := fun σ => σ.foldr stepReg bReg
  have hinv : ∀ σ : List G.Flag,
      (∀ T a, evalReg σ (rConst T a) = if T = S σ then vec a else 0) ∧
      (∀ T A, T ≠ S σ → evalReg σ (rNT T A) = 0) ∧
      evalReg σ rDummy = 0 ∧
      (∀ A : NT', A ∈ S σ → ∃ w : List (Fin 3),
        ReflTransGen G.Produces [nonterminal (A.1, σ)] (w.map terminal) ∧
        evalReg σ (rNT (S σ) A) = parikh w ∧
        evalReg σ (rOut A) = parikh w) := by
    intro σ
    induction σ with
    | nil =>
      refine ⟨fun T a => rfl, ?_, rfl, ?_⟩
      · intro T A hne
        simp [evalReg, bReg, rNT, hne]
      · intro A hA
        refine ⟨w0 A hA, Classical.choose_spec (Finset.mem_filter.mp hA).2, ?_, ?_⟩
        · simp [evalReg, bReg, rNT, hA]
        · simp [evalReg, bReg, rOut, hA]
    | cons f σ ih =>
      rcases ih with ⟨ihConst, ihNT0, ihDummy, ihYield⟩
      have hsent_zero : ∀ (T : State) (sent : List (Symbol (Fin 3) G.NT)),
          T ≠ S σ → ((sentRegs T sent).map (evalReg σ)).sum = 0 := by
        intro T sent hne
        apply List.sum_eq_zero
        intro x hx
        rcases List.mem_map.mp hx with ⟨r, hr, rfl⟩
        rcases List.mem_map.mp hr with ⟨z, _, rfl⟩
        cases z with
        | terminal a => simp [symReg, ihConst, hne]
        | nonterminal B =>
          by_cases hB : B ∈ activeNT
          · simp [symReg, hB, ihNT0 T ⟨B, hB⟩ hne]
          · simp [symReg, hB, ihDummy]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro T' a
        change (((Finset.univ.filter (fun T : State => δ f T = T')).toList.map
          (fun T => rConst T a)).map (evalReg σ)).sum = if T' = S (f :: σ) then vec a else 0
        rw [List.map_map]
        have hsum := list_sum_eq_of_nodup
          (Finset.nodup_toList (Finset.univ.filter (fun T : State => δ f T = T')))
          (fun T => evalReg σ (rConst T a)) (S σ)
          (fun T _ hne => by simp [ihConst, hne])
        simp only [Function.comp_def]
        rw [hsum]
        simp only [Finset.mem_toList, Finset.mem_filter, Finset.mem_univ, true_and,
          ihConst, ↓reduceIte, hS_cons, eq_comm]
      · intro T' A hne
        change (((Finset.univ.filter (fun T : State => δ f T = T')).toList.flatMap
          (fun T => sentRegs T (chosenSent T f A))).map (evalReg σ)).sum = 0
        rw [sum_map_flatMap]
        have hsum := list_sum_eq_of_nodup
          (Finset.nodup_toList (Finset.univ.filter (fun T : State => δ f T = T')))
          (fun T => ((sentRegs T (chosenSent T f A)).map (evalReg σ)).sum) (S σ)
          (fun T _ hT => hsent_zero T _ hT)
        rw [hsum]
        have hnot : δ f (S σ) ≠ T' := by
          rw [← hS_cons]
          exact Ne.symm hne
        simp [Finset.mem_toList, Finset.mem_filter, hnot]
      · change (([] : List Reg).map (evalReg σ)).sum = 0
        simp
      · intro A hA
        have hAδ : A ∈ δ f (S σ) := hS_cons f σ ▸ hA
        have hex : ∃ sent, DerivesFromBase G (inState (S σ)) A.1 [f] sent :=
          (Finset.mem_filter.mp hAδ).2
        let sent := chosenSent (S σ) f A
        have hderiv : DerivesFromBase G (inState (S σ)) A.1 [f] sent := by
          simpa [sent, chosenSent, hex] using Classical.choose_spec hex
        obtain ⟨hmem, hpath⟩ := derivesFromBase_sound hderiv
        let Vcur : G.NT → List G.Flag → ℤ × ℤ := fun B _ =>
          if h : B ∈ activeNT then evalReg σ (rNT (S σ) ⟨B, h⟩) else 0
        obtain ⟨w, hw, hpar⟩ := realize (G := G) vec Vcur σ sent (fun B hB => by
          obtain ⟨hBact, hBS⟩ := hmem B hB
          obtain ⟨wB, hwB, hNTB, _⟩ := ihYield ⟨B, hBact⟩ hBS
          exact ⟨wB, hwB, by simpa [Vcur, hBact, parikh] using hNTB⟩)
        have hsent_eq : ((sentRegs (S σ) sent).map (evalReg σ)).sum = parikh w := by
          unfold parikh
          rw [← hpar]
          simp only [sentRegs, List.map_map]
          congr 1
          apply List.map_congr_left
          intro z _
          cases z with
          | terminal a => simp [symReg, ihConst]
          | nonterminal B =>
            by_cases hB : B ∈ activeNT
            · simp [symReg, Vcur, hB]
            · simp [symReg, Vcur, hB, ihDummy]
        have hNT_val : evalReg (f :: σ) (rNT (S (f :: σ)) A) =
            ((sentRegs (S σ) sent).map (evalReg σ)).sum := by
          change (((Finset.univ.filter (fun T : State => δ f T = S (f :: σ))).toList.flatMap
            (fun T => sentRegs T (chosenSent T f A))).map (evalReg σ)).sum = _
          rw [sum_map_flatMap]
          have hsum := list_sum_eq_of_nodup
            (Finset.nodup_toList (Finset.univ.filter (fun T : State => δ f T = S (f :: σ))))
            (fun T => ((sentRegs T (chosenSent T f A)).map (evalReg σ)).sum) (S σ)
            (fun T _ hT => hsent_zero T _ hT)
          rw [hsum]
          simp [Finset.mem_toList, Finset.mem_filter, hS_cons, sent]
        have hOut_val : evalReg (f :: σ) (rOut A) =
            ((sentRegs (S σ) sent).map (evalReg σ)).sum := by
          change (((Finset.univ.filter (fun T : State => A ∈ δ f T)).toList.flatMap
            (fun T => sentRegs T (chosenSent T f A))).map (evalReg σ)).sum = _
          rw [sum_map_flatMap]
          have hsum := list_sum_eq_of_nodup
            (Finset.nodup_toList (Finset.univ.filter (fun T : State => A ∈ δ f T)))
            (fun T => ((sentRegs T (chosenSent T f A)).map (evalReg σ)).sum) (S σ)
            (fun T _ hT => hsent_zero T _ hT)
          rw [hsum]
          simp [Finset.mem_toList, Finset.mem_filter, hAδ, sent]
        refine ⟨w, (hpath σ).trans hw, ?_, ?_⟩
        · exact hNT_val.trans hsent_eq
        · exact hOut_val.trans hsent_eq
  dsimp only
  intro A σ hprod
  have hact : A ∈ activeNT := List.mem_toFinset.mpr (productive_mem_ruleLHS hprod)
  have hA : (⟨A, hact⟩ : NT') ∈ S σ := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hprod⟩
  obtain ⟨w, hw, _, hOut⟩ := (hinv σ).2.2.2 ⟨A, hact⟩ hA
  refine ⟨w, hw, ?_⟩
  have hconj := foldr_conj e bReg mReg σ (i A)
  have hiA : e.symm (i A) = rOut ⟨A, hact⟩ := by simp [i, hact]
  rw [hconj, hiA]
  exact hOut

end OMA.MixNotIndexedR1H2

theorem OMA.solution : OMA.R_mix_not_indexed_R1.H2 := OMA.MixNotIndexedR1H2.main
