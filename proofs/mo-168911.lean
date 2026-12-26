import OMAStatements.S_mo_168911

-- Credit: @bigdegenenergy

namespace OMA.S_mo_168911

open Set Function
open scoped Classical

noncomputable section

@[local simp] private theorem ev_both {A} (v : A → Prop) (a b : Test A) :
    eval v (both a b) ↔ eval v a ∧ eval v b := by
  change (∀ i : ℕ, eval v (if i = 0 then a else b)) ↔ _
  constructor
  · intro h
    exact ⟨by simpa using h 0, by simpa using h 1⟩
  · rintro ⟨ha,hb⟩ i
    split <;> assumption

@[local simp] private theorem ev_imp {A} (v : A → Prop) (a b : Test A) :
    eval v (impliesT a b) ↔ (eval v a → eval v b) := by
  simp [impliesT, eval]

@[local simp] private theorem ev_equiv {A} (v : A → Prop) (a b : Test A) :
    eval v (equivT a b) ↔ (eval v a ↔ eval v b) := by
  simp [equivT, iff_def]

private theorem ev_sub {A B} (v : B → Prop) (f : A → Test B) (t : Test A) :
    eval v (substTest f t) ↔ eval (fun a => eval v (f a)) t := by
  induction t with
  | atom a => rfl
  | lit p => rfl
  | neg t ih => simp only [substTest, eval, ih]
  | all f ih => simp only [substTest, eval, ih]

private theorem ev_inst {A} (v : A → Prop) (E : ℕ → ℕ → Test A)
    (D : ℕ → Test A) (t : Sentence) :
    eval v (instanceT E D t) ↔
      eval (valuation (fun i j => eval v (E i j)) {i | eval v (D i)}) t := by
  unfold instanceT
  rw [ev_sub]
  have h : (fun a => eval v (Sum.elim (fun x => E x.1 x.2) D a)) =
      valuation (fun i j => eval v (E i j)) {i | eval v (D i)} := by
    funext a
    cases a <;> rfl
  rw [h]

private theorem ev_inner {A} (v : A → Prop) (E : ℕ → ℕ → Test A) (D : ℕ → Test A) :
    eval v (innerT E D) ↔ inner (fun i j => eval v (E i j)) {i | eval v (D i)} := by
  simp only [innerT, ev_both, ev_inst, eval, ev_imp, inner, model, internalOrdinal,
    mem_setOf_eq]
  rfl

private def bits (E : Relation) (S : ℕ → Set ℕ) : Bits → Prop :=
  Sum.elim (fun z => E z.1 z.2) (fun z => z.2 ∈ S z.1)

private theorem ev_req (v : Bits → Prop) (P : Relation) :
    eval v (required P) ↔
      model (fun i j => v (.inl (i,j))) univ ∧
      (∀ i, inner (fun j k => v (.inl (j,k))) {k | v (.inr (i,k))}) ∧
      ∀ i j, P i j ↔ {k | v (.inr (i,k))} ⊆ {k | v (.inr (j,k))} := by
  simp only [required, ev_both, ev_inst, ev_inner, eval, ev_equiv, ev_imp,
    edgeT, rowT, model]
  rfl

private theorem ev_extra (v : More → Prop) :
    eval v extra ↔
      inner (fun i j => v (.inl (.inl (i,j)))) {j | v (.inr j)} ∧
      ∀ i, {j | v (.inr j)} ≠ {j | v (.inl (.inr (i,j)))} := by
  simp only [extra, ev_both, ev_inner, eval, ev_equiv, Ne, Set.ext_iff, Set.mem_ofPred_eq]

-- A globally compatible labeling computes the truth value at every site.
private def Compatible {A} (e : Test A) (L : Site A → ℕ) : Prop :=
  ∀ a b, pairOK e a (L a) b (L b)

private theorem read_label {A} (e : Test A) (L : Site A → ℕ)
    (h : Compatible e L) (t : Test A) :
    ∀ s, node e s = t → (L (.inr s) = 0 ↔ eval (fun a => L (.inl a) = 0) t) := by
  induction t with
  | atom a =>
      intro s hs
      have hr := (h (.inr s) (.inl a)).2
      rw [hs] at hr
      exact hr rfl
  | lit p =>
      intro s hs
      have hr := (h (.inr s) (.inr s)).2
      rw [hs] at hr
      exact hr
  | neg t ih =>
      intro s hs
      have hr := (h (.inr s) (.inr (0 :: s))).2
      rw [hs] at hr
      have ht := ih (0 :: s) (by simp [node, hs, child])
      exact (hr rfl).trans (not_congr ht)
  | all f ih =>
      intro s hs
      have ht (i : ℕ) := ih i (i :: s) (by simp [node, hs, child])
      change L (.inr s) = 0 ↔ ∀ i, _
      constructor
      · intro hz i
        have hr := (h (.inr s) (.inr (i :: s))).2
        rw [hs, hz] at hr
        exact (ht i).mp (hr rfl)
      · intro hf
        cases hk : L (.inr s) with
        | zero => rfl
        | succ i =>
            have hr := (h (.inr s) (.inr (i :: s))).2
            rw [hs, hk] at hr
            exact (hr rfl ((ht i).mpr (hf i))).elim

private theorem read_root {A} (e : Test A) (L : Site A → ℕ) (h : Compatible e L) :
    eval (fun a => L (.inl a) = 0) e :=
  (read_label e L h e [] rfl).mp ((h (.inr []) (.inr [])).1 rfl)

private def truthNumber {A} (v : A → Prop) (t : Test A) : ℕ :=
  if h : eval v t then 0 else
    match t with
    | .all f => (Classical.choose (not_forall.mp h)) + 1
    | _ => 1

private theorem truthNumber_zero {A} (v : A → Prop) (t : Test A) :
    truthNumber v t = 0 ↔ eval v t := by
  by_cases h : eval v t
  · simp [truthNumber, h]
  · cases t <;> simp [truthNumber, h]

private def label {A} (e : Test A) (u : A → ℕ) : Site A → ℕ
  | .inl a => u a
  | .inr s => truthNumber (fun a => u a = 0) (node e s)

private theorem label_ok {A} (e : Test A) (u : A → ℕ)
    (he : eval (fun a => u a = 0) e) : Compatible e (label e u) := by
  intro a b
  cases a with
  | inl a => trivial
  | inr s =>
      refine ⟨?_, ?_⟩
      · rintro rfl
        exact (truthNumber_zero _ _).mpr he
      · let v := fun a => u a = 0
        change ruleAt s (truthNumber v (node e s)) b (label e u b) (node e s)
        cases ht : node e s with
        | atom a =>
            intro hb
            subst b
            exact truthNumber_zero v (.atom a)
        | lit p => exact truthNumber_zero v (.lit p)
        | neg t =>
            intro hb
            subst b
            have hn : node e (0 :: s) = t := by simp [node, ht, child]
            change truthNumber v (.neg t) = 0 ↔ truthNumber v (node e (0 :: s)) ≠ 0
            simp only [hn, Ne, truthNumber_zero, eval]
        | all f =>
            have hn (i : ℕ) : node e (i :: s) = f i := by simp [node, ht, child]
            by_cases h : eval v (.all f)
            · have hz := (truthNumber_zero v (.all f)).mpr h
              rw [hz]
              cases b with
              | inl a => trivial
              | inr t =>
                  cases t with
                  | nil => trivial
                  | cons i t =>
                      intro ht'
                      subst t
                      simpa only [label, hn, truthNumber_zero] using h i
            · let i := Classical.choose (not_forall.mp h)
              have hi : ¬eval v (f i) := Classical.choose_spec (not_forall.mp h)
              have hz : truthNumber v (.all f) = i + 1 := by simp [truthNumber, h, i]
              rw [hz]
              intro hb
              subst b
              simpa only [label, hn, Ne, truthNumber_zero] using hi

private def aNumber (p : Prop) : ℕ := if p then 0 else 1

@[local simp] private theorem aNumber_zero (p : Prop) : aNumber p = 0 ↔ p := by
  by_cases h : p <;> simp [aNumber, h]

private theorem compatible_enum {A} (e : Test A) (p : ℕ ≃ Site A) (x : ℕ → ℕ)
    (h : ∀ i j, pairOK e (p i) (x i) (p j) (x j)) : Compatible e (x ∘ p.symm) := by
  intro a b
  simpa using h (p.symm a) (p.symm b)

private def Agrees (p : Primary) (q : Secondary) (x y : ℕ → ℕ) : Prop :=
  ∀ i j, shared (q i) (p j) → y i = x j

private def Down (p : Primary) (q : Secondary) (x : ℕ → ℕ) (t s : List ℕ) : Prop :=
  ∃ m, t = s ++ [m] ∧ clear p q x t

private theorem chain_labels (p : Primary) (q : Secondary) (x : ℕ → ℕ)
    (h : ¬ WellFounded (Down p q x)) :
    ∃ y : ℕ → ℕ, (∀ i j, pairOK extra (q i) (y i) (q j) (y j)) ∧ Agrees p q x y := by
  rw [wellFounded_iff_isEmpty_descending_chain] at h
  have hn := not_isEmpty_iff.mp h
  rcases hn with ⟨⟨f, hf⟩⟩
  choose m hm hc using hf
  have hlen (n : ℕ) : n ≤ (f n).length := by
    induction n with
    | zero => exact Nat.zero_le _
    | succ n ih => rw [hm n, List.length_append]; simpa using Nat.succ_le_succ ih
  have hext (n k : ℕ) (hnk : n ≤ k) : ∃ t, f k = f n ++ t := by
    induction hnk with
    | refl => exact ⟨[], by simp⟩
    | @step k hnk ih =>
        obtain ⟨t, ht⟩ := ih
        exact ⟨t ++ [m k], by rw [hm k, ht, List.append_assoc]⟩
  let y (i : ℕ) := (f (i+1))[i]'(by have := hlen (i+1); omega)
  have hy (i k : ℕ) (hik : i+1 ≤ k) :
      y i = (f k)[i]'(by have := hlen k; omega) := by
    obtain ⟨t, ht⟩ := hext (i+1) k hik
    apply Option.some.inj
    rw [← List.getElem?_eq_getElem, ← List.getElem?_eq_getElem]
    rw [ht, List.getElem?_append_left]
    have := hlen (i+1)
    omega
  have hpair (i j : ℕ) : pairOK extra (q i) (y i) (q j) (y j) ∧
      (shared (q i) (p j) → y i = x j) := by
    let k := max i j
    have hi : i+1 ≤ k+1 := Nat.succ_le_succ (le_max_left _ _)
    have hj : j+1 ≤ k+1 := Nat.succ_le_succ (le_max_right _ _)
    rw [hy i (k+1) hi, hy j (k+1) hj]
    exact hc k i j _ _
  exact ⟨y, fun i j => (hpair i j).1, fun i j => (hpair i j).2⟩

private theorem lists_from_labels (p : Primary) (q : Secondary) (x y : ℕ → ℕ)
    (h : ∀ i j, pairOK extra (q i) (y i) (q j) (y j)) (ha : Agrees p q x y) :
    ¬ WellFounded (Down p q x) := by
  intro hw
  let f (n : ℕ) : List ℕ := List.ofFn (fun i : Fin n => y i)
  have hf (n : ℕ) : Down p q x (f (n+1)) (f n) := by
    refine ⟨y n, ?_, ?_⟩
    · dsimp only [f]
      rw [List.ofFn_succ', List.concat_eq_append]
      rfl
    · intro i j hi hj
      simpa only [f, List.getElem_ofFn] using And.intro (h i j) (ha i j)
  exact (wellFounded_iff_isEmpty_descending_chain.mp hw).elim ⟨f, hf⟩

private theorem boxes_global (P : Relation) (p : Primary) (q : Secondary)
    (W : List ℕ → List ℕ → Prop) (b : ℕ → ℕ) (h : ∀ n, checkBox P p q W b n) :
    ∃ x : ℕ → ℕ, (∀ i j, pairOK (required P) (p i) (x i) (p j) (x j)) ∧ Down p q x ≤ W := by
  classical
  choose f hb hp hw using h
  let extent (s : Finset ℕ) := s.sup Nat.succ
  have he (s : Finset ℕ) (i : ℕ) (hi : i ∈ s) : i < extent s := by
    change Nat.succ i ≤ s.sup Nat.succ
    exact Finset.le_sup (f := Nat.succ) hi
  let g (s : Finset ℕ) (i : ℕ) : Fin (b i + 1) :=
    ⟨pad (f (extent s)) i, Nat.lt_succ_of_le (by
      by_cases hi : i < extent s
      · simpa [pad, hi] using hb (extent s) ⟨i, hi⟩
      · simp [pad, hi])⟩
  obtain ⟨χ, hχ⟩ := Finset.rado_selection g
  let x (i : ℕ) := (χ i).val
  have approx (k : ℕ) : ∃ n, k ≤ n ∧ ∀ i < k, x i = pad (f n) i := by
    obtain ⟨t, hst, ht⟩ := hχ (Finset.range k)
    refine ⟨extent t, ?_, fun i hi => congrArg Fin.val (ht i (Finset.mem_range.mpr hi))⟩
    cases k with
    | zero => exact Nat.zero_le _
    | succ k => exact he t k (hst (Finset.mem_range.mpr (Nat.lt_succ_self k)))
  refine ⟨x, ?_, ?_⟩
  · intro i j
    obtain ⟨n, hn, hx⟩ := approx (max i j + 1)
    have hi : i < max i j + 1 := Nat.lt_succ_of_le (le_max_left _ _)
    have hj : j < max i j + 1 := Nat.lt_succ_of_le (le_max_right _ _)
    rw [hx i hi, hx j hj]
    simpa only [pad, dif_pos (hi.trans_le hn), dif_pos (hj.trans_le hn)] using
      hp n ⟨i, hi.trans_le hn⟩ ⟨j, hj.trans_le hn⟩
  · rintro _ s ⟨m, rfl, hc⟩
    let t := s ++ [m]
    let k := max t.length (extent t.toFinset)
    obtain ⟨n, hn, hx⟩ := approx k
    have hl : t.length ≤ k := le_max_left _ _
    apply hw n s m (hl.trans hn)
    · intro i hi
      exact ((he t.toFinset i (List.mem_toFinset.mpr hi)).le.trans (le_max_right _ _)).trans hn
    · intro i j hi hj
      rw [← hx j (hj.trans_le hl)]
      exact hc i j hi hj

private theorem forward (P : Relation) (p : Primary) (q : Secondary) :
    occurs P → criterion P p q := by
  rintro ⟨E, hE, S, hS, hP, hall⟩
  let u (a : Bits) := aNumber (bits E S a)
  have hu : eval (fun a => u a = 0) (required P) := by
    have hv : (fun a => u a = 0) = bits E S := by funext a; exact propext (aNumber_zero _)
    rw [hv, ev_req]
    exact ⟨hE, hS, hP⟩
  let x (i : ℕ) := label (required P) u (p i)
  have hw : WellFounded (Down p q x) := by
    by_contra hn
    obtain ⟨y, hy, ha⟩ := chain_labels p q x hn
    have hs := (ev_extra _).mp (read_root extra (y ∘ q.symm) (compatible_enum extra q y hy))
    have hv (a : Bits) : (y ∘ q.symm) (.inl (.inl a)) = u a := by
      have hh := ha (q.symm (.inl (.inl a))) (p.symm (.inl a))
      simpa [Function.comp_def, x, label, shared] using hh
    simp only [hv, u, aNumber_zero, bits, Sum.elim_inl, Sum.elim_inr] at hs
    obtain ⟨i, hi⟩ := hall _ hs.1
    exact hs.2 i hi
  let : IsWellFounded (List ℕ) (Down p q x) := ⟨hw⟩
  obtain ⟨W, hW, hwo⟩ := IsWellFounded.exists_well_order_ge (Down p q x)
  refine ⟨W, hwo, x, fun n => ⟨fun i => x i, fun _ => le_rfl, ?_, ?_⟩⟩
  · intro i j
    exact label_ok (required P) u hu (p i) (p j)
  · intro s m hl _ hc
    apply hW _ _
    refine ⟨m, rfl, ?_⟩
    intro i j hi hj
    simpa only [pad, dif_pos (hj.trans_le hl)] using hc i j hi hj

private theorem backward (P : Relation) (p : Primary) (q : Secondary) :
    criterion P p q → occurs P := by
  rintro ⟨W, hW, b, hb⟩
  obtain ⟨x, hx, hd⟩ := boxes_global P p q W b hb
  let L := x ∘ p.symm
  let E (i j : ℕ) := L (.inl (.inl (i,j))) = 0
  let S (i : ℕ) : Set ℕ := {j | L (.inl (.inr (i,j))) = 0}
  obtain ⟨he, hs, hp⟩ := (ev_req _ P).mp (read_root _ L (compatible_enum (required P) p x hx))
  refine ⟨E, he, S, hs, hp, ?_⟩
  intro D hD
  by_contra hn
  let u : More → ℕ := Sum.elim (fun a => L (.inl a)) (fun j => aNumber (j ∈ D))
  have hu : eval (fun a => u a = 0) extra := by
    rw [ev_extra]
    simp only [u, Sum.elim_inl, Sum.elim_inr, aNumber_zero, Set.setOf_mem_eq]
    exact ⟨hD, fun i hi => hn ⟨i, hi⟩⟩
  let y (i : ℕ) := label extra u (q i)
  have ha : Agrees p q x y := by
    intro i j hij
    cases hq : q i with
    | inr s => simp [hq, shared] at hij
    | inl z =>
      cases z with
      | inr k => simp [hq, shared] at hij
      | inl a =>
        cases hpi : p j with
        | inr s => simp [hq, hpi, shared] at hij
        | inl c =>
          have hac : a = c := by simpa [hq, hpi, shared] using hij
          subst c
          simp [y, hq, label, u, L, Function.comp_def, ← hpi]
  exact lists_from_labels p q x y (fun i j => label_ok extra u hu (q i) (q j)) ha
    (hW.wf.mono hd)

private theorem enum_sites (A : Type) [Countable A] : Nonempty (ℕ ≃ Site A) := by
  have : Infinite (Site A) := Infinite.of_injective
    (fun n : ℕ => (Sum.inr [n] : Site A)) (by intro i j h; simpa using h)
  exact nonempty_equiv_of_countable

end
end OMA.S_mo_168911

open OMA.S_mo_168911 in
theorem OMA.solution : type_of% @OMA.S_mo_168911.main := by
  intro P _
  exact ⟨⟨enum_sites Bits, enum_sites More⟩, fun p q => ⟨forward P p q, backward P p q⟩⟩
