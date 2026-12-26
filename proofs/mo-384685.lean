import OMAStatements.S_mo_384685
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_384685 Cardinal

lemma exA {P : Type} [Preorder P] (p q : P) : ∃ A : Set P, (∀ r ∈ A, r ≤ p) ∧
    (∀ r ∈ A, ∀ r' ∈ A, Compat r r' → r = r') ∧ (∀ x ≤ p, ∃ r ∈ A, Compat x r) ∧
    (q ≤ p → q ∈ A) := by
  have key : ∀ B : Set P, (∀ r ∈ B, r ≤ p) → (∀ r ∈ B, ∀ r' ∈ B, Compat r r' → r = r') →
      ∃ A : Set P, B ⊆ A ∧ (∀ r ∈ A, r ≤ p) ∧
      (∀ r ∈ A, ∀ r' ∈ A, Compat r r' → r = r') ∧ (∀ x ≤ p, ∃ r ∈ A, Compat x r) := by
    intro B h1 h2
    obtain ⟨A, hBA, hA⟩ := zorn_subset_nonempty
      {A : Set P | (∀ r ∈ A, r ≤ p) ∧ (∀ r ∈ A, ∀ r' ∈ A, Compat r r' → r = r')} (by
        intro c hc hch hne
        refine ⟨⋃₀ c, ⟨?_, ?_⟩, fun s hs => Set.subset_sUnion_of_mem hs⟩
        · rintro r ⟨s, hs, hr⟩
          exact (hc hs).1 r hr
        · rintro r ⟨s, hs, hr⟩ r' ⟨s', hs', hr'⟩ h
          rcases hch.total hs hs' with h' | h'
          · exact (hc hs').2 r (h' hr) r' hr' h
          · exact (hc hs).2 r hr r' (h' hr') h) B ⟨h1, h2⟩
    refine ⟨A, hBA, hA.prop.1, hA.prop.2, ?_⟩
    intro x hx
    by_contra hcon
    push Not at hcon
    have hsymm : ∀ r ∈ A, ¬ Compat r x := fun r hr ⟨t, h, h'⟩ => hcon r hr ⟨t, h', h⟩
    have hins : insert x A ⊆ A := hA.le_of_ge (y := insert x A) (by
      constructor
      · rintro r (rfl | hr)
        · exact hx
        · exact hA.prop.1 r hr
      · rintro r (rfl | hr) r' (rfl | hr') h
        · rfl
        · exact (hcon r' hr' h).elim
        · exact (hsymm r hr h).elim
        · exact hA.prop.2 r hr r' hr' h) (Set.subset_insert _ _)
    exact hcon x (hins (Set.mem_insert _ _)) ⟨x, le_refl _, le_refl _⟩
  by_cases hq : q ≤ p
  · obtain ⟨A, h0, h1, h2, h3⟩ := key {q} (by simpa using hq) (by
      rintro r rfl r' rfl _; rfl)
    exact ⟨A, h1, h2, h3, fun _ => h0 rfl⟩
  · obtain ⟨A, h0, h1, h2, h3⟩ := key ∅ (by simp) (by simp)
    exact ⟨A, h1, h2, h3, fun h => (hq h).elim⟩

lemma exE {P L : Type} [Preorder P] [Nonempty P] (hL : ℵ₀ ≤ #L) (hP : #P ≤ #L) :
    ∃ e : P → L → L × P, (∀ p i, (e p i).2 ≤ p) ∧
      (∀ p i j, (e p i).1 = (e p j).1 → Compat (e p i).2 (e p j).2 → i = j) ∧
      (∀ p j x, x ≤ p → ∃ i, (e p i).1 = j ∧ Compat x (e p i).2) ∧
      (∀ p q, q ≤ p → ∃ i, (e p i).2 = q) := by
  obtain ⟨g⟩ : Nonempty (P ↪ L) := hP
  let c : L → P := Function.invFun g
  have hc : Function.Surjective c := Function.invFun_surjective g.injective
  choose A h1 h2 h3 h4 using fun p q : P => exA p q
  have hcard : ∀ p, Nonempty (L ≃ Σ i : L, A p (c i)) := by
    intro p
    refine Cardinal.eq.1 (le_antisymm ?_ ?_)
    · choose a ha _ using fun i => h3 p (c i) p le_rfl
      exact Cardinal.mk_le_of_injective (f := fun i => (⟨i, a i, ha i⟩ : Σ i : L, A p (c i)))
        (fun i j h => congrArg Sigma.fst h)
    · calc #(Σ i : L, A p (c i)) ≤ #(L × L) :=
            Cardinal.mk_le_of_injective (f := fun x => (x.1, g x.2.1)) (by
              rintro ⟨i, x, hx⟩ ⟨j, y, hy⟩ h
              simp only [Prod.mk.injEq, EmbeddingLike.apply_eq_iff_eq] at h
              obtain ⟨rfl, rfl⟩ := h
              rfl)
        _ = #L := by rw [Cardinal.mk_prod, Cardinal.lift_id, Cardinal.mul_eq_self hL]
  have e : ∀ p, L ≃ Σ i : L, A p (c i) := fun p => (hcard p).some
  refine ⟨fun p i => ((e p i).1, (e p i).2.1), ?_, ?_, ?_, ?_⟩
  · intro p i
    exact h1 _ _ _ (e p i).2.2
  · intro p i j h h'
    apply (e p).injective
    dsimp only at h h'
    generalize e p i = u at *
    generalize e p j = w at *
    obtain ⟨u, x, hx⟩ := u
    obtain ⟨w, y, hy⟩ := w
    dsimp only at h h'
    subst h
    have := h2 _ _ x hx y hy h'
    subst this
    rfl
  · intro p j x hx
    obtain ⟨r, hr, hr'⟩ := h3 p (c j) x hx
    obtain ⟨i, hi⟩ := (e p).surjective ⟨j, r, hr⟩
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi]
    exact ⟨rfl, hr'⟩
  · intro p q hq
    obtain ⟨j, rfl⟩ := hc q
    obtain ⟨i, hi⟩ := (e p).surjective ⟨j, c j, h4 _ _ hq⟩
    refine ⟨i, ?_⟩
    dsimp only
    rw [hi]

section tree
variable {P L : Type} [Preorder P] [OrderTop P] (e : P → L → L × P)

def f : List L → P × List L
  | [] => (⊤, [])
  | i :: d => ((e (f d).1 i).2, (e (f d).1 i).1 :: (f d).2)

lemma f_len (d : List L) : (f e d).2.length = d.length := by
  induction d with
  | nil => rfl
  | cons i d ih => simp [f, ih]

variable (E1 : ∀ p i, (e p i).2 ≤ p)
include E1

lemma f_mono (t d : List L) : (f e (t ++ d)).1 ≤ (f e d).1 ∧ (f e d).2 <:+ (f e (t ++ d)).2 := by
  induction t with
  | nil => exact ⟨le_rfl, List.suffix_rfl⟩
  | cons i t ih => exact ⟨(E1 _ _).trans ih.1, ih.2.trans (List.suffix_cons _ _)⟩

lemma f_mono' {d d' : List L} (h : d <:+ d') : (f e d').1 ≤ (f e d).1 ∧ (f e d).2 <:+ (f e d').2 := by
  obtain ⟨t, rfl⟩ := h
  exact f_mono e E1 t d

variable (E2 : ∀ p i j, (e p i).1 = (e p j).1 → Compat (e p i).2 (e p j).2 → i = j)
include E2

lemma f_eq (s u : List L) (hl : s.length = u.length) (h : (f e s).2 = (f e u).2)
    (hc : Compat (f e s).1 (f e u).1) : s = u := by
  induction s generalizing u with
  | nil => cases u with
    | nil => rfl
    | cons => simp at hl
  | cons i s ih => cases u with
    | nil => simp at hl
    | cons j u =>
      simp only [f, List.cons.injEq] at h
      have : s = u := by
        refine ih u (by simpa using hl) h.2 ?_
        obtain ⟨r, h1, h2⟩ := hc
        exact ⟨r, h1.trans (E1 _ _), h2.trans (E1 _ _)⟩
      subst this
      rw [E2 _ _ _ h.1 hc]

lemma f_comp_aux (s u : List L) (hl : s.length ≤ u.length)
    (h : (f e s).2 <:+ (f e u).2 ∨ (f e u).2 <:+ (f e s).2)
    (hc : Compat (f e s).1 (f e u).1) : s <:+ u := by
  have hu : u.drop (u.length - s.length) <:+ u := List.drop_suffix _ _
  have hlen : (u.drop (u.length - s.length)).length = s.length := by
    rw [List.length_drop]; omega
  have hm := f_mono' e E1 hu
  have h' : (f e s).2 <:+ (f e u).2 := by
    rcases h with h | h
    · exact h
    · have := h.eq_of_length_le (by rw [f_len, f_len]; exact hl)
      rw [this]
  have : s = u.drop (u.length - s.length) := by
    refine f_eq e E1 E2 _ _ hlen.symm ?_ ?_
    · exact (List.suffix_of_suffix_length_le h' hm.2 (by rw [f_len, f_len, hlen])).eq_of_length
        (by rw [f_len, f_len, hlen])
    · obtain ⟨r, h1, h2⟩ := hc
      exact ⟨r, h1, h2.trans hm.1⟩
  rw [this]; exact hu

lemma f_comp (s u : List L)
    (h : (f e s).2 <:+ (f e u).2 ∨ (f e u).2 <:+ (f e s).2)
    (hc : Compat (f e s).1 (f e u).1) : s <:+ u ∨ u <:+ s := by
  rcases le_total s.length u.length with hl | hl
  · exact Or.inl (f_comp_aux e E1 E2 s u hl h hc)
  · exact Or.inr (f_comp_aux e E1 E2 u s hl h.symm (by
      obtain ⟨r, h1, h2⟩ := hc
      exact ⟨r, h2, h1⟩))

omit E1 E2 in
lemma f_dense (E3 : ∀ p j x, x ≤ p → ∃ i, (e p i).1 = j ∧ Compat x (e p i).2)
    (E4 : ∀ p q, q ≤ p → ∃ i, (e p i).2 = q) (p : P) (s : List L) :
    ∃ d, (f e d).1 ≤ p ∧ s <:+ (f e d).2 := by
  have key : ∃ d, (f e d).2 = s ∧ Compat (f e d).1 p := by
    induction s with
    | nil => exact ⟨[], rfl, p, le_top, le_rfl⟩
    | cons j s ih =>
      obtain ⟨d, rfl, x, hx, hx'⟩ := ih
      obtain ⟨i, hi, y, hy, hy'⟩ := E3 _ j x hx
      exact ⟨i :: d, by simp [f, hi], y, hy', hy.trans hx'⟩
  obtain ⟨d, rfl, x, hx, hx'⟩ := key
  obtain ⟨i, hi⟩ := E4 _ x hx
  exact ⟨i :: d, by simpa [f, hi] using hx', List.suffix_cons _ _⟩

end tree

lemma prefix_of {L : Type} (l l' : List L)
    (h : ∀ (n : ℕ) (x y : L), l[n]? = some x → l'[n]? = some y → x = y) :
    l <+: l' ∨ l' <+: l := by
  induction l generalizing l' with
  | nil => exact Or.inl List.nil_prefix
  | cons a l ih => cases l' with
    | nil => exact Or.inr List.nil_prefix
    | cons b l' =>
      have : a = b := h 0 a b (by simp) (by simp)
      subst this
      simp only [List.cons_prefix_cons, true_and]
      exact ih l' (fun n x y hx hy => h (n+1) x y (by simpa using hx) (by simpa using hy))

section glue
variable {κ : Cardinal.{0}} {L : Type} (a : Ordinal.{0}) (ha : a < κ.ord) (v : L → Ordinal.{0})
  (hv : ∀ x, v x < a)

noncomputable def glue (s : List L) (q : Levy κ) : Levy κ where
  val x := if x.1 = a then (s.reverse[x.2]?).map v else q.val x
  fin := by
    refine (q.fin.union ((Set.finite_Iio s.length).image (fun n => (a, n)))).subset ?_
    rintro ⟨x, n⟩ h
    by_cases hx : x = a
    · right
      subst hx
      refine ⟨n, ?_, rfl⟩
      by_contra hn
      apply h
      simp only [Set.mem_Iio, not_lt] at hn
      simp [hn]
    · left
      simpa [hx] using h
  bound := by
    rintro ⟨x, n⟩ β h
    by_cases hx : x = a
    · subst hx
      simp only [if_true, Option.map_eq_some_iff] at h
      obtain ⟨y, _, rfl⟩ := h
      exact ⟨ha, hv y⟩
    · simp only [hx, if_false] at h
      exact q.bound _ _ h

noncomputable def er (q : Levy κ) : Levy κ where
  val x := if x.1 = a then none else q.val x
  fin := q.fin.subset (by
    intro x h h'
    apply h
    simp [h'])
  bound := by
    intro x β h
    split_ifs at h
    exact q.bound _ _ h

lemma glue_mono {s s' : List L} {q q' : Levy κ} (h : s' <:+ s) (hq : q ≤ q') :
    glue a ha v hv s q ≤ glue a ha v hv s' q' := by
  rintro ⟨x, n⟩ β hx
  simp only [glue] at hx ⊢
  split_ifs at hx ⊢ with hxa
  · rw [Option.map_eq_some_iff] at hx ⊢
    obtain ⟨y, hy, rfl⟩ := hx
    obtain ⟨t, rfl⟩ := h
    refine ⟨y, ?_, rfl⟩
    rw [List.reverse_append, List.getElem?_append_left (List.getElem?_eq_some_iff.1 hy).1]
    exact hy
  · exact hq _ _ hx

lemma glue_compat (hinj : Function.Injective v) {s s' : List L} {q q' : Levy κ}
    (hq : ∀ n, q.val (a, n) = none) (hq' : ∀ n, q'.val (a, n) = none)
    (h : Compat (glue a ha v hv s q) (glue a ha v hv s' q')) :
    (s <:+ s' ∨ s' <:+ s) ∧ ∃ r : Levy κ, (∀ n, r.val (a, n) = none) ∧ r ≤ q ∧ r ≤ q' := by
  obtain ⟨r, h1, h2⟩ := h
  constructor
  · rw [← List.reverse_prefix, ← List.reverse_prefix (l₁ := s')]
    apply prefix_of
    intro n x y hx hy
    have e1 := h1 (a, n) (v x) (by simp [glue, hx])
    have e2 := h2 (a, n) (v y) (by simp [glue, hy])
    rw [e1] at e2
    exact hinj (Option.some.inj e2)
  · refine ⟨er a r, fun n => by simp [er], ?_, ?_⟩
    · rintro ⟨x, n⟩ β hx
      by_cases hxa : x = a
      · subst hxa; rw [hq] at hx; cases hx
      · simp only [er, hxa, if_false]
        exact h1 _ _ (by simpa [glue, hxa] using hx)
    · rintro ⟨x, n⟩ β hx
      by_cases hxa : x = a
      · subst hxa; rw [hq'] at hx; cases hx
      · simp only [er, hxa, if_false]
        exact h2 _ _ (by simpa [glue, hxa] using hx)

lemma bdd (p : Levy κ) : ∃ N, ∀ x n, p.val (x, n) ≠ none → n < N := by
  obtain ⟨N, hN⟩ := (p.fin.image Prod.snd).bddAbove
  exact ⟨N + 1, fun x n h => Nat.lt_succ_of_le (hN ⟨(x, n), h, rfl⟩)⟩

lemma glue_dense [Nonempty L] (hs : ∀ β < a, ∃ x, v x = β) (p : Levy κ) :
    ∃ s, glue a ha v hv s (er a p) ≤ p := by
  obtain ⟨N, hN⟩ := bdd p
  have : ∀ n, ∃ y : L, ∀ β, p.val (a, n) = some β → v y = β := by
    intro n
    cases h : p.val (a, n) with
    | none => exact ⟨Classical.arbitrary L, by simp⟩
    | some β =>
      obtain ⟨y, hy⟩ := hs β (p.bound _ _ h).2
      exact ⟨y, by rintro _ ⟨⟩; exact hy⟩
  choose y hy using this
  refine ⟨((List.range N).map y).reverse, ?_⟩
  rintro ⟨x, n⟩ β hx
  have hn := hN x n (by simp [hx])
  by_cases hxa : x = a
  · subst hxa
    simp [glue, hn, hy n β hx]
  · simp [glue, er, hxa, hx]

end glue

structure DD (κ : Cardinal.{0}) (L : Type) (a : Ordinal.{0}) : Type 1 where
  s : List L
  q : Levy κ
  h : ∀ n, q.val (a, n) = none

instance (κ : Cardinal.{0}) (L : Type) (a : Ordinal.{0}) : Preorder (DD κ L a) where
  le x y := y.s <:+ x.s ∧ x.q ≤ y.q
  le_refl _ := ⟨List.suffix_rfl, le_rfl⟩
  le_trans _ _ _ h h' := ⟨h'.1.trans h.1, h.2.trans h'.2⟩

lemma DD_compat {κ : Cardinal.{0}} {L : Type} {a : Ordinal.{0}} (c d : DD κ L a)
    (h : c.s <:+ d.s ∨ d.s <:+ c.s)
    (h' : ∃ r : Levy κ, (∀ n, r.val (a, n) = none) ∧ r ≤ c.q ∧ r ≤ d.q) : Compat c d := by
  obtain ⟨r, hr, h1, h2⟩ := h'
  rcases h with h | h
  · exact ⟨⟨d.s, r, hr⟩, ⟨h, h1⟩, ⟨List.suffix_rfl, h2⟩⟩
  · exact ⟨⟨c.s, r, hr⟩, ⟨List.suffix_rfl, h1⟩, ⟨h, h2⟩⟩

lemma part1 (κ : Cardinal.{0}) (hκ : ℵ₀ < κ) (P : Type) [Preorder P] [OrderTop P] (hP : #P < κ) :
    ForcingEquiv (P × Levy κ) (Levy κ) := by
  obtain ⟨l, hl0, hlP, hlκ⟩ : ∃ l : Cardinal.{0}, ℵ₀ ≤ l ∧ #P ≤ l ∧ l < κ :=
    ⟨max ℵ₀ #P, le_max_left _ _, le_max_right _ _, max_lt hκ hP⟩
  have ha : l.ord < κ.ord := Cardinal.ord_lt_ord.2 hlκ
  obtain ⟨L, v, hL, hv, hinj, hs⟩ : ∃ (L : Type) (v : L → Ordinal.{0}), #L = l ∧
      (∀ x, v x < l.ord) ∧ Function.Injective v ∧ ∀ β < l.ord, ∃ x, v x = β := by
    refine ⟨l.ord.ToType, Ordinal.typein (α := l.ord.ToType) (· < ·), by simp,
      Ordinal.typein_lt_self, Ordinal.typein_injective _, fun β hβ => ?_⟩
    exact Ordinal.typein_surj (α := l.ord.ToType) (· < ·) (by simpa using hβ)
  have : Nonempty L := Cardinal.mk_ne_zero_iff.1 (by
    rw [hL]; exact (Cardinal.aleph0_pos.trans_le hl0).ne')
  obtain ⟨e, E1, E2, E3, E4⟩ := exE (P := P) (L := L) (by rw [hL]; exact hl0) (by rw [hL]; exact hlP)
  refine ⟨DD κ L l.ord, inferInstance,
    fun d => ((f e d.s).1, glue l.ord ha v hv (f e d.s).2 d.q),
    fun d => glue l.ord ha v hv d.s d.q, ⟨?_, ?_, ?_⟩, ⟨?_, ?_, ?_⟩⟩
  · intro c d h
    have := f_mono' e E1 h.1
    exact ⟨this.1, glue_mono l.ord ha v hv this.2 h.2⟩
  · rintro c d ⟨⟨r1, r2⟩, h1, h2⟩
    obtain ⟨h3, h4⟩ := glue_compat l.ord ha v hv hinj c.h d.h ⟨r2, h1.2, h2.2⟩
    exact DD_compat c d (f_comp e E1 E2 _ _ h3 ⟨r1, h1.1, h2.1⟩) h4
  · rintro ⟨p, q⟩
    obtain ⟨s, hs⟩ := glue_dense l.ord ha v hv hs q
    obtain ⟨d, h1, h2⟩ := f_dense e E3 E4 p s
    exact ⟨⟨d, er l.ord q, fun n => by simp [er]⟩, h1,
      (glue_mono l.ord ha v hv h2 le_rfl).trans hs⟩
  · intro c d h
    exact glue_mono l.ord ha v hv h.1 h.2
  · intro c d h
    obtain ⟨h3, h4⟩ := glue_compat l.ord ha v hv hinj c.h d.h h
    exact DD_compat c d h3 h4
  · intro q
    obtain ⟨s, hs⟩ := glue_dense l.ord ha v hv hs q
    exact ⟨⟨s, er l.ord q, fun n => by simp [er]⟩, hs⟩

def sh {κ : Cardinal.{0}} (σ : ℕ → ℕ) (hσ : Function.Involutive σ) (p : Levy κ) : Levy κ where
  val x := p.val (x.1, σ x.2)
  fin := (p.fin.image (fun x => (x.1, σ x.2))).subset (by
    rintro ⟨x, n⟩ h
    exact ⟨(x, σ n), h, by simp [hσ n]⟩)
  bound := fun x β h => p.bound (x.1, σ x.2) β h

lemma sh_sh {κ : Cardinal.{0}} (σ : ℕ → ℕ) (hσ : Function.Involutive σ) (p : Levy κ) :
    sh σ hσ (sh σ hσ p) = p := by
  cases p
  simp [sh, hσ _]

lemma sh_mono {κ : Cardinal.{0}} (σ : ℕ → ℕ) (hσ : Function.Involutive σ) {p q : Levy κ}
    (h : p ≤ q) : sh σ hσ p ≤ sh σ hσ q := fun x β hx => h (x.1, σ x.2) β hx

lemma part2 (κ : Cardinal.{0}) (p q : Levy κ) : ∃ π : Levy κ ≃o Levy κ, Compat (π p) q := by
  obtain ⟨N, hN⟩ := bdd p
  obtain ⟨M, hM⟩ := bdd q
  let σ : ℕ → ℕ := fun n => if n < N + M then n + (N + M) else if n < 2 * (N + M) then n - (N + M) else n
  have hσ : Function.Involutive σ := by
    intro n
    simp only [σ]
    split_ifs <;> omega
  refine ⟨⟨⟨sh σ hσ, sh σ hσ, sh_sh σ hσ, sh_sh σ hσ⟩, ?_⟩, ?_⟩
  · intro a b
    refine ⟨fun h => ?_, fun h => sh_mono σ hσ h⟩
    have := sh_mono σ hσ h
    simpa only [Equiv.coe_fn_mk, sh_sh] using this
  · change Compat (sh σ hσ p) q
    refine ⟨⟨fun x => ((sh σ hσ p).val x).or (q.val x), ?_, ?_⟩, ?_, ?_⟩
    · refine ((sh σ hσ p).fin.union q.fin).subset ?_
      intro x hx
      by_contra hcon
      simp only [Set.mem_union, Set.mem_setOf_eq, not_or, not_not] at hcon
      exact hx (by rw [hcon.1, hcon.2]; rfl)
    · intro x β h
      rcases Option.or_eq_some_iff.1 h with h | h
      · exact (sh σ hσ p).bound x β h
      · exact q.bound x β h.2
    · intro x β h
      simp [h]
    · rintro ⟨x, n⟩ β h
      have h1 := hM x n (by simp [h])
      have h2 : (sh σ hσ p).val (x, n) = none := by
        by_contra hc
        have := hN x (σ n) hc
        simp only [σ] at this
        split_ifs at this <;> omega
      simp [h, h2]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_384685.main := by
  intro κ hκ
  exact ⟨fun P _ _ hP => OMA_Helpers.part1 κ hκ P hP, OMA_Helpers.part2 κ⟩
