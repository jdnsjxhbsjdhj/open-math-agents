import OMAStatements.S_mo_422777

/-!
Source: https://mathoverflow.net/questions/422777
Credit: @Kay0k1

In a model of ZFC every finite set of formulas is reflected by a level of the cumulative hierarchy
that contains any given finite set.  An ultraproduct of these levels is the class of all sets of a
model of ARC.  Levels are treated without ordinals, by histories in the sense of Scott, Montague
and Button.
-/

namespace OMA.S_mo_422777

open FirstOrder

/-! ### Definability with parameters -/

section DP

variable {M : Type} [Lset.Structure M] {α β : Type}

def DP (P : (α → M) → Prop) : Prop :=
  ∃ φ : Lset.Formula (M ⊕ α), ∀ v, φ.Realize (Sum.elim id v) ↔ P v

def TP (t : (α → M) → M) : Prop := ∃ s : M ⊕ α, ∀ v, Sum.elim id v s = t v

lemma DP_imp {P Q : (α → M) → Prop} (hP : DP P) (hQ : DP Q) : DP fun v => P v → Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ.imp ψ, fun v => by rw [Language.Formula.realize_imp, h, k]⟩

lemma DP_fls : DP (M := M) (α := α) fun _ => False := ⟨⊥, fun _ => Iff.rfl⟩

lemma DP_not {P : (α → M) → Prop} (hP : DP P) : DP fun v => ¬ P v := DP_imp hP DP_fls

lemma DP_or {P Q : (α → M) → Prop} (hP : DP P) (hQ : DP Q) : DP fun v => P v ∨ Q v := by
  have := DP_imp (DP_not hP) hQ
  simpa only [or_iff_not_imp_left] using this

lemma DP_and {P Q : (α → M) → Prop} (hP : DP P) (hQ : DP Q) : DP fun v => P v ∧ Q v := by
  have := DP_not (DP_imp hP (DP_not hQ))
  simpa only [Classical.not_imp, not_not] using this

lemma DP_iff {P Q : (α → M) → Prop} (hP : DP P) (hQ : DP Q) : DP fun v => (P v ↔ Q v) := by
  simp only [iff_iff_implies_and_implies]
  exact DP_and (DP_imp hP hQ) (DP_imp hQ hP)

lemma DP_allF [Finite β] {P : (α → M) → (β → M) → Prop}
    (hP : DP (α := α ⊕ β) fun w => P (w ∘ Sum.inl) (w ∘ Sum.inr)) : DP fun v => ∀ x, P v x := by
  obtain ⟨φ, h⟩ := hP
  let g : M ⊕ (α ⊕ β) → (M ⊕ α) ⊕ β :=
    Sum.elim (fun m => Sum.inl (Sum.inl m)) (Sum.elim (fun a => Sum.inl (Sum.inr a)) Sum.inr)
  refine ⟨(φ.relabel g).iAlls β, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  refine forall_congr' fun x => ?_
  rw [Language.Formula.realize_relabel]
  have e : (fun a => Sum.elim (Sum.elim id v) x a) ∘ g = Sum.elim id (Sum.elim v x) := by
    funext i; rcases i with i | i | i <;> rfl
  rw [e, h]
  exact Iff.rfl

lemma DP_all {P : (α → M) → M → Prop}
    (hP : DP (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    DP fun v => ∀ x, P v x := by
  have := DP_allF (β := Unit) (P := fun v x => P v (x ())) hP
  convert this using 2 with v
  exact ⟨fun h x => h _, fun h x => h fun _ => x⟩

lemma DP_ex {P : (α → M) → M → Prop}
    (hP : DP (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    DP fun v => ∃ x, P v x := by
  have := DP_not (DP_all (P := fun v x => ¬ P v x) (DP_not hP))
  simpa using this

lemma DP_sub {P : (α → M) → Prop} (h : DP P) (f : α → (β → M) → M) (hf : ∀ a, TP (f a)) :
    DP fun v => P fun a => f a v := by
  obtain ⟨φ, h⟩ := h
  choose s hs using hf
  refine ⟨φ.relabel (Sum.elim Sum.inl s), fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  refine Iff.trans (iff_of_eq (congrArg _ ?_)) (h fun a => f a v)
  funext i
  rcases i with i | i
  · rfl
  · exact hs i v

lemma DP1 {S : M → Prop} (h : DP fun v : Fin 1 → M => S (v 0)) {t : (α → M) → M} (ht : TP t) :
    DP fun v => S (t v) := DP_sub h (fun _ => t) fun _ => ht

lemma DP2 {R : M → M → Prop} (h : DP fun v : Fin 2 → M => R (v 0) (v 1)) {s t : (α → M) → M}
    (hs : TP s) (ht : TP t) : DP fun v => R (s v) (t v) :=
  DP_sub h ![s, t] fun i => by fin_cases i; exacts [hs, ht]

lemma DP_me {s t : (α → M) → M} (hs : TP s) (ht : TP t) : DP fun v => me (s v) (t v) := by
  refine DP2 (R := me) ⟨(FirstOrder.Language.Relations.formula₂ (L := Lset)
    (MemRel.mem : Lset.Relations 2) (.var (Sum.inr 0)) (.var (Sum.inr 1))), fun v => ?_⟩ hs ht
  exact Language.Formula.realize_rel₂

lemma DP_eq {s t : (α → M) → M} (hs : TP s) (ht : TP t) : DP fun v => s v = t v := by
  refine DP2 (R := fun x y => x = y) ⟨Language.Term.equal (.var (Sum.inr 0)) (.var (Sum.inr 1)),
    fun v => ?_⟩ hs ht
  exact Language.Formula.realize_equal

lemma DP_fin : ∀ (n : ℕ) (P : Fin n → (α → M) → Prop), (∀ i, DP (P i)) → DP fun v => ∀ i, P i v := by
  intro n
  induction n with
  | zero => exact fun P _ => ⟨⊤, fun v => by simp⟩
  | succ n ih =>
    intro P h
    have := DP_and (h 0) (ih (fun i => P i.succ) fun i => h _)
    simpa only [Fin.forall_fin_succ] using this

lemma DP_finset {ι : Type} (S : Finset ι) (P : ι → (α → M) → Prop) (h : ∀ i, DP (P i)) :
    DP fun v => ∀ i ∈ S, P i v := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨⊤, fun v => by simp⟩
  | insert a S _ ih =>
    have := DP_and (h a) ih
    simpa only [Finset.forall_mem_insert] using this

end DP

/-! ### Levels -/

section Lev

variable {M : Type} [Lset.Structure M]

def Sb (a b : M) : Prop := ∀ z, me z a → me z b

def Hist (h : M) : Prop := ∀ x, me x h → ∀ y, me y x ↔ ∃ c, me c x ∧ me c h ∧ Sb y c

def Lev (s : M) : Prop := ∃ h, Hist h ∧ ∀ y, me y s ↔ ∃ c, me c h ∧ Sb y c

lemma d_Sb : DP fun v : Fin 2 → M => Sb (v 0) (v 1) := by
  unfold Sb
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_Hist : DP fun v : Fin 1 → M => Hist (v 0) := by
  unfold Hist
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP2 d_Sb ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_Lev : DP fun v : Fin 1 → M => Lev (v 0) := by
  unfold Lev
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP2 d_Sb ?_ ?_
    | refine DP1 d_Hist ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

variable (h : ZFC M)

include h

lemma sepD {S : M → Prop} (hS : DP fun v : Fin 1 → M => S (v 0)) (a : M) :
    ∃ b, ∀ z, me z b ↔ me z a ∧ S z := by
  refine h.sep {z | S z} ?_ a
  obtain ⟨φ, hφ⟩ := hS
  unfold Set.Definable₁
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.map (fun a => ⟨a, trivial⟩) id), ?_⟩
  ext v
  show S (v 0) ↔ (φ.relabel _).Realize _
  rw [Language.Formula.realize_relabel]
  refine (hφ v).symm.trans (iff_of_eq (congrArg _ ?_))
  funext i; rcases i with i | i <;> rfl

lemma replD {R : M → M → Prop} (hR : DP fun v : Fin 2 → M => R (v 0) (v 1)) (a : M)
    (hf : ∀ x, me x a → ∃! y, R x y) : ∃ b, ∀ y, me y b ↔ ∃ x, me x a ∧ R x y := by
  refine h.repl R ?_ a hf
  obtain ⟨φ, hφ⟩ := hR
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.map (fun a => ⟨a, trivial⟩) id), ?_⟩
  ext v
  show R (v 0) (v 1) ↔ (φ.relabel _).Realize _
  rw [Language.Formula.realize_relabel]
  refine (hφ v).symm.trans (iff_of_eq (congrArg _ ?_))
  funext i; rcases i with i | i <;> rfl

lemma foundD {S : M → Prop} (hS : DP fun v : Fin 1 → M => S (v 0)) (a : M)
    (hne : ∃ x, me x a ∧ S x) : ∃ x, me x a ∧ S x ∧ ∀ y, me y a → S y → ¬ me y x := by
  obtain ⟨b, hb⟩ := sepD h hS a
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hmin⟩ := h.found b ⟨x, (hb x).2 hx⟩
  exact ⟨m, ((hb m).1 hm).1, ((hb m).1 hm).2, fun y hy hy' => hmin y ((hb y).2 ⟨hy, hy'⟩)⟩

lemma no_two {x y : M} (hxy : me x y) : ¬ me y x := by
  intro hyx
  obtain ⟨c, hc⟩ := h.pair x y
  obtain ⟨m, hm, hmin⟩ := h.found c ⟨x, (hc x).2 (Or.inl rfl)⟩
  rcases (hc m).1 hm with rfl | rfl
  · exact hmin y ((hc y).2 (Or.inr rfl)) hyx
  · exact hmin x ((hc x).2 (Or.inl rfl)) hxy

lemma no_self (x : M) : ¬ me x x := fun hx => no_two h hx hx

omit h in
lemma Sb.rf (a : M) : Sb a a := fun _ h => h

lemma hist_trans {k : M} (hk : Hist k) {c : M} (hc : me c k) : ∀ b, me b c → Sb b c := by
  by_contra hcon
  obtain ⟨c, hc, hS, hmin⟩ := foundD h (S := fun c => ¬ ∀ b, me b c → Sb b c) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP2 d_Sb ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) k ⟨c, hc, hcon⟩
  refine hS fun b hb x hx => ?_
  obtain ⟨d, hd, hdk, hbd⟩ := (hk c hc b).1 hb
  have hdt : ∀ b, me b d → Sb b d := by
    by_contra h'
    exact hmin d hdk h' hd
  exact (hk c hc x).2 ⟨d, hd, hdk, hdt x (hbd x hx)⟩

omit h in
lemma lev_pot {s x y : M} (hs : Lev s) (hx : me x s) (hy : Sb y x) : me y s := by
  obtain ⟨k, -, hk⟩ := hs
  obtain ⟨c, hc, hxc⟩ := (hk x).1 hx
  exact (hk y).2 ⟨c, hc, fun z hz => hxc z (hy z hz)⟩

omit h in
lemma lev_trans {s a : M} (hs : Lev s) (ha : me a s) : Sb a s := by
  obtain ⟨k, hk, hs⟩ := hs
  obtain ⟨c, hc, hac⟩ := (hs a).1 ha
  intro x hx
  obtain ⟨d, -, hd, hxd⟩ := (hk c hc x).1 (hac x hx)
  exact (hs x).2 ⟨d, hd, hxd⟩

lemma hist_lev {k c : M} (hk : Hist k) (hc : me c k) : Lev c := by
  obtain ⟨k', hk'⟩ := sepD h (S := fun x => me x k) (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) c
  refine ⟨k', fun b hb y => ?_, fun y => ?_⟩
  · obtain ⟨hbc, hbk⟩ := (hk' b).1 hb
    rw [hk b hbk y]
    refine exists_congr fun d => ⟨fun ⟨h1, h2, h3⟩ => ⟨h1, (hk' d).2 ⟨?_, h2⟩, h3⟩,
      fun ⟨h1, h2, h3⟩ => ⟨h1, ((hk' d).1 h2).2, h3⟩⟩
    exact hist_trans h hk hc b hbc d h1
  · rw [hk c hc y]
    exact exists_congr fun d => by rw [hk' d, and_assoc]

lemma lev_eq {s : M} (hs : Lev s) (y : M) : me y s ↔ ∃ r, Lev r ∧ me r s ∧ Sb y r := by
  constructor
  · obtain ⟨k, hk, hs⟩ := hs
    intro hy
    obtain ⟨c, hc, hyc⟩ := (hs y).1 hy
    exact ⟨c, hist_lev h hk hc, (hs c).2 ⟨c, hc, Sb.rf c⟩, hyc⟩
  · rintro ⟨r, -, hr, hy⟩
    exact lev_pot hs hr hy

lemma lev_min {S : M → Prop} (hS : DP fun v : Fin 1 → M => S (v 0)) (hne : ∃ s, Lev s ∧ S s) :
    ∃ s, Lev s ∧ S s ∧ ∀ r, me r s → Lev r → ¬ S r := by
  obtain ⟨s, hs, hsS⟩ := hne
  by_cases hc : ∃ r, me r s ∧ Lev r ∧ S r
  · obtain ⟨r, hr, ⟨hrL, hrS⟩, hmin⟩ := foundD h (S := fun r => Lev r ∧ S r)
      (DP_and d_Lev hS) s hc
    exact ⟨r, hrL, hrS, fun q hq hqL hqS => hmin q (lev_trans hs hr q hq) ⟨hqL, hqS⟩ hq⟩
  · exact ⟨s, hs, hsS, fun r hr hrL hrS => hc ⟨r, hr, hrL, hrS⟩⟩

lemma tri {s t : M} (hs : Lev s) (ht : Lev t) : me s t ∨ s = t ∨ me t s := by
  by_contra hcon
  obtain ⟨s, hs, ⟨t0, ht0, hst0⟩, hmin⟩ := lev_min h
    (S := fun s => ∃ t, Lev t ∧ ¬ (me s t ∨ s = t ∨ me t s)) (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP1 d_Lev ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) ⟨s, hs, t, ht, hcon⟩
  obtain ⟨t, ht, hst, hmin'⟩ := lev_min h (S := fun t => ¬ (me s t ∨ s = t ∨ me t s)) (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) ⟨t0, ht0, hst0⟩
  refine hst (Or.inr (Or.inl (h.ext s t fun x => ⟨fun hx => ?_, fun hx => ?_⟩)))
  · obtain ⟨r, hr, hrs, hxr⟩ := (lev_eq h hs x).1 hx
    have : me r t ∨ r = t ∨ me t r := by
      by_contra h'
      exact hmin r hrs hr ⟨t, ht, h'⟩
    rcases this with h1 | rfl | h1
    · exact lev_pot ht h1 hxr
    · exact absurd (Or.inr (Or.inr hrs)) hst
    · exact absurd (Or.inr (Or.inr (lev_trans hs hrs t h1))) hst
  · obtain ⟨r, hr, hrt, hxr⟩ := (lev_eq h ht x).1 hx
    have : me s r ∨ s = r ∨ me r s := by
      by_contra h'
      exact hmin' r hrt hr h'
    rcases this with h1 | rfl | h1
    · exact absurd (Or.inl (lev_trans ht hrt s h1)) hst
    · exact absurd (Or.inl hrt) hst
    · exact lev_pot hs h1 hxr

/-- a downward closed set of levels is a history -/
lemma down {k : M} (hk : ∀ t, me t k → Lev t) (hd : ∀ t r, me t k → me r t → Lev r → me r k) :
    ∃ u, Lev u ∧ ∀ y, me y u ↔ ∃ c, me c k ∧ Sb y c := by
  obtain ⟨u0, hu0⟩ := h.union k
  obtain ⟨p, hp⟩ := h.pow u0
  obtain ⟨u, hu⟩ := sepD h (S := fun y => ∃ c, me c k ∧ Sb y c) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP2 d_Sb ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) p
  have hu' : ∀ y, me y u ↔ ∃ c, me c k ∧ Sb y c := by
    intro y
    rw [hu, and_iff_right_iff_imp]
    rintro ⟨c, hc, hy⟩
    exact (hp y).2 fun z hz => (hu0 z).2 ⟨c, hc, hy z hz⟩
  refine ⟨u, ⟨k, fun x hx y => ?_, hu'⟩, hu'⟩
  rw [lev_eq h (hk x hx) y]
  exact exists_congr fun r => ⟨fun ⟨h1, h2, h3⟩ => ⟨h2, hd x r hx h2 h1, h3⟩,
    fun ⟨h1, h2, h3⟩ => ⟨hk r h2, h1, h3⟩⟩

lemma succ_lev {s : M} (hs : Lev s) : ∃ u, Lev u ∧ ∀ y, me y u ↔ Sb y s := by
  obtain ⟨p, hp⟩ := h.pow s
  obtain ⟨k, hk⟩ := sepD h (S := fun r => Lev r ∧ (me r s ∨ r = s)) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP1 d_Lev ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) p
  have hk' : ∀ r, me r k ↔ Lev r ∧ (me r s ∨ r = s) := by
    intro r
    rw [hk, and_iff_right_iff_imp]
    rintro ⟨-, hr | rfl⟩
    · exact (hp r).2 (lev_trans hs hr)
    · exact (hp r).2 (Sb.rf r)
  obtain ⟨u, hu, hu'⟩ := down h (k := k) (fun t ht => ((hk' t).1 ht).1) (fun t r ht hr hrL => by
    refine (hk' r).2 ⟨hrL, Or.inl ?_⟩
    rcases ((hk' t).1 ht).2 with h1 | rfl
    · exact lev_trans hs h1 r hr
    · exact hr)
  refine ⟨u, hu, fun y => (hu' y).trans ⟨?_, fun hy => ⟨s, (hk' s).2 ⟨hs, Or.inr rfl⟩, hy⟩⟩⟩
  rintro ⟨c, hc, hyc⟩
  rcases ((hk' c).1 hc).2 with h1 | rfl
  · exact fun z hz => lev_trans hs h1 z (hyc z hz)
  · exact hyc

lemma union_lev {T : M} (hT : ∀ t, me t T → Lev t) :
    ∃ u, Lev u ∧ ∀ y, me y u ↔ ∃ t, me t T ∧ me y t := by
  obtain ⟨b, hb⟩ := h.union T
  obtain ⟨k, hk⟩ := sepD h (S := Lev) d_Lev b
  obtain ⟨u, hu, hu'⟩ := down h (k := k) (fun t ht => ((hk t).1 ht).2) (fun t r ht hr hrL => by
    obtain ⟨x, hx, htx⟩ := (hb t).1 ((hk t).1 ht).1
    exact (hk r).2 ⟨(hb r).2 ⟨x, hx, lev_trans (hT x hx) htx r hr⟩, hrL⟩)
  refine ⟨u, hu, fun y => (hu' y).trans ⟨?_, ?_⟩⟩
  · rintro ⟨c, hc, hyc⟩
    obtain ⟨x, hx, hcx⟩ := (hb c).1 ((hk c).1 hc).1
    exact ⟨x, hx, lev_pot (hT x hx) hcx hyc⟩
  · rintro ⟨t, ht, hyt⟩
    obtain ⟨r, hr, hrt, hyr⟩ := (lev_eq h (hT t ht) y).1 hyt
    exact ⟨r, (hk r).2 ⟨(hb r).2 ⟨t, ht, hrt⟩, hr⟩, hyr⟩

end Lev

/-! ### Iteration of a definable function -/

section Iter

variable {M : Type} [Lset.Structure M]

def Emp (e : M) : Prop := ∀ z, ¬ me z e

def Suc (n m : M) : Prop := ∀ z, me z m ↔ me z n ∨ z = n

def UP (z x y : M) : Prop := ∀ w, me w z ↔ w = x ∨ w = y

def OP (p x y : M) : Prop := ∀ z, me z p ↔ UP z x x ∨ UP z x y

def PI (f x y : M) : Prop := ∃ p, OP p x y ∧ me p f

def Ind (I : M) : Prop := (∀ e, Emp e → me e I) ∧ ∀ n m, me n I → Suc n m → me m I

/-- each pair in c is the first one or comes from another pair in c -/
def Tr (R : M → M → Prop) (a c : M) : Prop := ∀ q, me q c →
  (∃ e, Emp e ∧ OP q e a) ∨ ∃ m x m' y, PI c m x ∧ Suc m m' ∧ R x y ∧ OP q m' y

def Seq (R : M → M → Prop) (a n x : M) : Prop := ∃ c, Tr R a c ∧ PI c n x

variable {α : Type}

lemma d_UP {s t r : (α → M) → M} (hs : TP s) (ht : TP t) (hr : TP r) :
    DP fun v => UP (s v) (t v) (r v) := by
  refine DP_sub (P := fun v : Fin 3 → M => UP (v 0) (v 1) (v 2)) ?_ ![s, t, r]
    fun i => by fin_cases i; exacts [hs, ht, hr]
  unfold UP
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_OP {s t r : (α → M) → M} (hs : TP s) (ht : TP t) (hr : TP r) :
    DP fun v => OP (s v) (t v) (r v) := by
  refine DP_sub (P := fun v : Fin 3 → M => OP (v 0) (v 1) (v 2)) ?_ ![s, t, r]
    fun i => by fin_cases i; exacts [hs, ht, hr]
  unfold OP
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine d_UP ?_ ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_PI {s t r : (α → M) → M} (hs : TP s) (ht : TP t) (hr : TP r) :
    DP fun v => PI (s v) (t v) (r v) := by
  refine DP_sub (P := fun v : Fin 3 → M => PI (v 0) (v 1) (v 2)) ?_ ![s, t, r]
    fun i => by fin_cases i; exacts [hs, ht, hr]
  unfold PI
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine d_OP ?_ ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_Emp : DP fun v : Fin 1 → M => Emp (v 0) := by
  unfold Emp
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_Suc : DP fun v : Fin 2 → M => Suc (v 0) (v 1) := by
  unfold Suc
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_Ind : DP fun v : Fin 1 → M => Ind (v 0) := by
  unfold Ind
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP1 d_Emp ?_
    | refine DP2 d_Suc ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

lemma d_Seq {R : M → M → Prop} (hR : DP fun v : Fin 2 → M => R (v 0) (v 1)) (a : M) :
    DP fun v : Fin 2 → M => Seq R a (v 0) (v 1) := by
  unfold Seq Tr
  repeat' first
    | exact ⟨Sum.inr _, fun _ => rfl⟩
    | exact ⟨Sum.inl _, fun _ => rfl⟩
    | refine DP_me ?_ ?_
    | refine DP1 d_Emp ?_
    | refine DP2 d_Suc ?_ ?_
    | refine DP2 hR ?_ ?_
    | refine d_PI ?_ ?_ ?_
    | refine d_OP ?_ ?_ ?_
    | refine DP_ex ?_
    | refine DP_all ?_
    | refine DP_and ?_ ?_
    | refine DP_iff ?_ ?_
    | refine DP_or ?_ ?_
    | refine DP_not ?_
    | refine DP_imp ?_ ?_
    | refine DP_eq ?_ ?_

variable (h : ZFC M)

include h

lemma UP_uniq {z z' x y : M} (h1 : UP z x y) (h2 : UP z' x y) : z = z' :=
  h.ext _ _ fun w => (h1 w).trans (h2 w).symm

lemma OP_ex (x y : M) : ∃ p, OP p x y := by
  obtain ⟨s, hs⟩ := h.pair x x
  obtain ⟨t, ht⟩ := h.pair x y
  obtain ⟨p, hp⟩ := h.pair s t
  refine ⟨p, fun z => (hp z).trans ?_⟩
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr ht
  · rintro (h1 | h1)
    · exact Or.inl (UP_uniq h h1 hs)
    · exact Or.inr (UP_uniq h h1 ht)

lemma OP_inj {p x y x' y' : M} (h1 : OP p x y) (h2 : OP p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, hs⟩ := h.pair x x
  obtain ⟨t, ht⟩ := h.pair x y
  obtain ⟨t', ht'⟩ := h.pair x' y'
  have a1 := (h2 s).1 ((h1 s).2 (Or.inl hs))
  have a2 := (h2 t).1 ((h1 t).2 (Or.inr ht))
  have a3 := (h1 t').1 ((h2 t').2 (Or.inr ht'))
  have ha : x = x' := by
    rcases a1 with a1 | a1
    · have := (hs x').1 ((a1 x').2 (Or.inl rfl)); tauto
    · have := (hs x').1 ((a1 x').2 (Or.inl rfl)); tauto
  subst ha
  refine ⟨rfl, ?_⟩
  have hb : y = x ∨ y = y' := by
    rcases a2 with a2 | a2
    · have := (a2 y).1 ((ht y).2 (Or.inr rfl)); tauto
    · exact (a2 y).1 ((ht y).2 (Or.inr rfl))
  have hb' : y' = x ∨ y' = y := by
    rcases a3 with a3 | a3
    · have := (a3 y').1 ((ht' y').2 (Or.inr rfl)); tauto
    · exact (a3 y').1 ((ht' y').2 (Or.inr rfl))
  rcases hb with hb | hb
  · rcases hb' with hb' | hb'
    · rw [hb, hb']
    · exact hb'.symm
  · exact hb

lemma union2 (a b : M) : ∃ c, ∀ z, me z c ↔ me z a ∨ me z b := by
  obtain ⟨p, hp⟩ := h.pair a b
  obtain ⟨c, hc⟩ := h.union p
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨x, hx, hz⟩
    rcases (hp x).1 hx with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, (hp a).2 (Or.inl rfl), hz⟩
    · exact ⟨b, (hp b).2 (Or.inr rfl), hz⟩

lemma adj (a b : M) : ∃ c, ∀ z, me z c ↔ me z a ∨ z = b := by
  obtain ⟨p, hp⟩ := h.pair b b
  obtain ⟨c, hc⟩ := union2 h a p
  exact ⟨c, fun z => (hc z).trans (or_congr Iff.rfl ((hp z).trans or_self_iff))⟩

lemma suc_inj {n n' m : M} (h1 : Suc n m) (h2 : Suc n' m) : n = n' := by
  rcases (h2 n).1 ((h1 n).2 (Or.inr rfl)) with h3 | h3
  · rcases (h1 n').1 ((h2 n').2 (Or.inr rfl)) with h4 | h4
    · exact absurd h4 (no_two h h3)
    · exact h4.symm
  · exact h3

lemma omega_ex : ∃ w : M, (∃ e, Emp e ∧ me e w) ∧ (∀ n m, me n w → Suc n m → me m w) ∧
    ∀ S : M → Prop, DP (fun v : Fin 1 → M => S (v 0)) → (∀ e, Emp e → S e) →
      (∀ n m, me n w → S n → Suc n m → S m) → ∀ n, me n w → S n := by
  obtain ⟨w0, ⟨e, he, he'⟩, hw0⟩ := h.inf
  have h0 : Ind w0 := by
    refine ⟨fun e2 h2 => ?_, fun n m hn hm => ?_⟩
    · have : e2 = e := h.ext _ _ fun z => ⟨fun hz => absurd hz (h2 z), fun hz => absurd hz (he' z)⟩
      rw [this]; exact he
    · obtain ⟨y, hy, hy'⟩ := hw0 n hn
      have : m = y := h.ext _ _ fun z => (hm z).trans (hy' z).symm
      rw [this]; exact hy
  obtain ⟨w, hw⟩ := sepD h (S := fun n => ∀ I, Ind I → me n I) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP1 d_Ind ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) w0
  have hwI : Ind w := ⟨fun e he => (hw e).2 ⟨h0.1 e he, fun I hI => hI.1 e he⟩, fun n m hn hm =>
    (hw m).2 ⟨h0.2 n m ((hw n).1 hn).1 hm, fun I hI => hI.2 n m (((hw n).1 hn).2 I hI) hm⟩⟩
  refine ⟨w, ⟨e, he', hwI.1 e he'⟩, hwI.2, fun S hS h1 h2 n hn => ?_⟩
  obtain ⟨I, hI⟩ := sepD h hS w
  exact ((hI n).1 (((hw n).1 hn).2 I ⟨fun e he => (hI e).2 ⟨hwI.1 e he, h1 e he⟩, fun n m hn hm =>
    (hI m).2 ⟨hwI.2 n m ((hI n).1 hn).1 hm, h2 n m ((hI n).1 hn).1 ((hI n).1 hn).2 hm⟩⟩)).2

lemma iter {R : M → M → Prop} (hR : DP fun v : Fin 2 → M => R (v 0) (v 1))
    (hRt : ∀ x, ∃! y, R x y) (a : M) : ∃ c, me a c ∧ ∀ x y, me x c → R x y → me y c := by
  obtain ⟨w, ⟨e, he, hew⟩, hsuc, hind⟩ := omega_ex h
  have start : ∀ e, Emp e → Seq R a e a := by
    intro e he
    obtain ⟨p, hp⟩ := OP_ex h e a
    obtain ⟨c, hc⟩ := h.pair p p
    refine ⟨c, fun q hq => Or.inl ⟨e, he, ?_⟩, p, hp, (hc p).2 (Or.inl rfl)⟩
    rcases (hc q).1 hq with rfl | rfl <;> exact hp
  have step : ∀ n x m y, Seq R a n x → Suc n m → R x y → Seq R a m y := by
    rintro n x m y ⟨c, hc, hnx⟩ hm hy
    obtain ⟨q, hq⟩ := OP_ex h m y
    obtain ⟨c', hc'⟩ := adj h c q
    have mono : ∀ s t, PI c s t → PI c' s t := fun s t ⟨p, hp, hpc⟩ => ⟨p, hp, (hc' p).2 (Or.inl hpc)⟩
    refine ⟨c', fun r hr => ?_, q, hq, (hc' q).2 (Or.inr rfl)⟩
    rcases (hc' r).1 hr with hr | rfl
    · rcases hc r hr with h1 | ⟨m1, x1, m2, y1, h1, h2, h3, h4⟩
      · exact Or.inl h1
      · exact Or.inr ⟨m1, x1, m2, y1, mono _ _ h1, h2, h3, h4⟩
    · exact Or.inr ⟨n, x, m, y, mono _ _ hnx, hm, hy, hq⟩
  have dS := d_Seq hR a
  have ex : ∀ n, me n w → ∃ x, Seq R a n x := by
    refine hind _ (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP2 dS ?_ ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) (fun e he => ⟨a, start e he⟩) ?_
    rintro n m - ⟨x, hx⟩ hm
    obtain ⟨y, hy, -⟩ := hRt x
    exact ⟨y, step n x m y hx hm hy⟩
  have un : ∀ n, me n w → ∀ x x', Seq R a n x → Seq R a n x' → x = x' := by
    have nosuc : ∀ e m : M, Emp e → ¬ Suc m e := fun e m he hm => he m ((hm m).2 (Or.inr rfl))
    refine hind _ (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP2 dS ?_ ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) ?_ ?_
    · intro e he
      have key : ∀ x, Seq R a e x → x = a := by
        rintro x ⟨c, hc, p, hp, hpc⟩
        rcases hc p hpc with ⟨e', -, h1⟩ | ⟨m, x1, m', y, -, h2, -, h4⟩
        · exact (OP_inj h hp h1).2
        · obtain ⟨rfl, -⟩ := OP_inj h hp h4
          exact absurd h2 (nosuc _ _ he)
      intro x x' hx hx'
      rw [key x hx, key x' hx']
    · intro n m _ ih hm
      have key : ∀ x, Seq R a m x → ∃ x0, Seq R a n x0 ∧ R x0 x := by
        rintro x ⟨c, hc, p, hp, hpc⟩
        rcases hc p hpc with ⟨e', he', h1⟩ | ⟨m1, x1, m', y, h1, h2, h3, h4⟩
        · obtain ⟨rfl, -⟩ := OP_inj h hp h1
          exact absurd hm (nosuc _ _ he')
        · obtain ⟨rfl, rfl⟩ := OP_inj h hp h4
          have := suc_inj h hm h2
          subst this
          exact ⟨x1, ⟨c, hc, h1⟩, h3⟩
      intro x x' hx hx'
      obtain ⟨x0, h1, h2⟩ := key x hx
      obtain ⟨x1, h3, h4⟩ := key x' hx'
      have := ih x0 x1 h1 h3
      subst this
      exact (hRt x0).unique h2 h4
  obtain ⟨c, hc⟩ := replD h dS w fun n hn => by
    obtain ⟨x, hx⟩ := ex n hn
    exact ⟨x, hx, fun y hy => un n hn y x hy hx⟩
  refine ⟨c, (hc a).2 ⟨e, hew, start e he⟩, fun x y hx hxy => ?_⟩
  obtain ⟨n, hn, hnx⟩ := (hc x).1 hx
  obtain ⟨m, hm⟩ := adj h n n
  exact (hc y).2 ⟨m, hsuc n m hn hm, step n x m y hnx hm hxy⟩

lemma trcl (a : M) : ∃ T, me a T ∧ ∀ x y, me x T → me y x → me y T := by
  obtain ⟨s, hs⟩ := h.pair a a
  obtain ⟨c, hsc, hc⟩ := iter h (R := fun x y => ∀ z, me z y ↔ me z x ∨ ∃ u, me u x ∧ me z u) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) (fun x => by
      obtain ⟨u, hu⟩ := h.union x
      obtain ⟨y, hy⟩ := union2 h x u
      refine ⟨y, fun z => (hy z).trans (or_congr Iff.rfl (hu z)), fun y' hy' => ?_⟩
      exact h.ext _ _ fun z => (hy' z).trans ((hy z).trans (or_congr Iff.rfl (hu z))).symm) s
  obtain ⟨T, hT⟩ := h.union c
  refine ⟨T, (hT a).2 ⟨s, hsc, (hs a).2 (Or.inl rfl)⟩, fun x y hx hy => ?_⟩
  obtain ⟨t, ht, hxt⟩ := (hT x).1 hx
  obtain ⟨u, hu⟩ := h.union t
  obtain ⟨t', ht'⟩ := union2 h t u
  refine (hT y).2 ⟨t', hc t t' ht fun z => (ht' z).trans (or_congr Iff.rfl (hu z)), ?_⟩
  exact (ht' y).2 (Or.inr ((hu y).2 ⟨x, hxt, hy⟩))

/-- a property of levels that holds at some level for each x in t holds at one level for all -/
lemma bound1 {W : M → M → Prop} (hW : DP fun v : Fin 2 → M => W (v 0) (v 1))
    (up : ∀ x s s', Lev s → Lev s' → Sb s s' → W x s → W x s') (t : M)
    (hx : ∀ x, me x t → ∃ s, Lev s ∧ W x s) : ∃ u, Lev u ∧ ∀ x, me x t → W x u := by
  obtain ⟨T, hT⟩ := replD h (R := fun x s => Lev s ∧ W x s ∧ ∀ r, me r s → Lev r → ¬ W x r) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP1 d_Lev ?_
      | refine DP2 hW ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) t (fun x hxt => by
      obtain ⟨s, hs, hsW, hmin⟩ := lev_min h (S := fun s => W x s) (by
        repeat' first
          | exact ⟨Sum.inr _, fun _ => rfl⟩
          | exact ⟨Sum.inl _, fun _ => rfl⟩
          | refine DP_me ?_ ?_
          | refine DP2 hW ?_ ?_
          | refine DP_ex ?_
          | refine DP_all ?_
          | refine DP_and ?_ ?_
          | refine DP_iff ?_ ?_
          | refine DP_or ?_ ?_
          | refine DP_not ?_
          | refine DP_imp ?_ ?_
          | refine DP_eq ?_ ?_) (hx x hxt)
      refine ⟨s, ⟨hs, hsW, hmin⟩, fun s' ⟨h1, h2, h3⟩ => ?_⟩
      rcases tri h hs h1 with h4 | h4 | h4
      · exact absurd hsW (h3 s h4 hs)
      · exact h4.symm
      · exact absurd h2 (hmin s' h4 h1))
  obtain ⟨u, hu, hu'⟩ := union_lev h (T := T) fun s hs => by
    obtain ⟨x, -, h1, -⟩ := (hT s).1 hs
    exact h1
  refine ⟨u, hu, fun x hxt => ?_⟩
  obtain ⟨s, hs, hsW, hmin⟩ := lev_min h (S := fun s => W x s) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP2 hW ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) (hx x hxt)
  exact up x s u hs hu (fun z hz => (hu' z).2 ⟨s, (hT s).2 ⟨x, hxt, hs, hsW, hmin⟩, hz⟩) hsW

lemma all_lev (a : M) : ∃ s, Lev s ∧ me a s := by
  by_contra hcon
  obtain ⟨T, haT, hT⟩ := trcl h a
  obtain ⟨m, hm, hmS, hmin⟩ := foundD h (S := fun x => ¬ ∃ s, Lev s ∧ me x s) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP1 d_Lev ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) T ⟨a, haT, hcon⟩
  obtain ⟨u, hu, hu'⟩ := bound1 h (W := fun x s => me x s) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) (fun x s s' _ _ h1 h2 => h1 x h2) m (fun x hx => by
      by_contra h'
      exact hmin x (hT m x hm hx) h' hx)
  obtain ⟨u', h1, h2⟩ := succ_lev h hu
  exact hmS ⟨u', h1, (h2 m).2 hu'⟩

lemma lev_sup {s t : M} (hs : Lev s) (ht : Lev t) : ∃ u, Lev u ∧ Sb s u ∧ Sb t u := by
  rcases tri h hs ht with h1 | h1 | h1
  · exact ⟨t, ht, lev_trans ht h1, Sb.rf t⟩
  · subst h1; exact ⟨s, hs, Sb.rf s, Sb.rf s⟩
  · exact ⟨s, hs, Sb.rf s, lev_trans hs h1⟩

lemma boundn : ∀ (n : ℕ) (W : (Fin n → M) → M → Prop),
    DP (fun v : Fin n ⊕ Unit → M => W (v ∘ Sum.inl) (v (Sum.inr ()))) →
    (∀ x s s', Lev s → Lev s' → Sb s s' → W x s → W x s') → ∀ t : M,
    (∀ x : Fin n → M, (∀ i, me (x i) t) → ∃ s, Lev s ∧ W x s) →
    ∃ u, Lev u ∧ ∀ x : Fin n → M, (∀ i, me (x i) t) → W x u := by
  intro n
  induction n with
  | zero =>
    intro W _ _ t hx
    obtain ⟨u, hu, hW⟩ := hx Fin.elim0 fun i => i.elim0
    exact ⟨u, hu, fun x _ => by rwa [Subsingleton.elim x Fin.elim0]⟩
  | succ n ih =>
    intro W hW up t hx
    have hc : ∀ {α : Type} (a : (α → M) → M) (f : Fin n → (α → M) → M) (b : (α → M) → M), TP a →
        (∀ i, TP (f i)) → TP b →
        DP fun v : α → M => W (Fin.cons (a v) (fun i => f i v) : Fin (n + 1) → M) (b v) := by
      intro α a f b ha hf hb
      have := DP_sub hW (Sum.elim (Fin.cons a f : Fin (n + 1) → (α → M) → M) fun _ => b) (by
        rintro (i | i)
        · refine Fin.cases ha (fun i => hf i) i
        · exact hb)
      convert this using 3 with v
      · funext i
        refine Fin.cases rfl (fun i => rfl) i
      · rfl
    obtain ⟨u, hu, H⟩ := bound1 h
      (W := fun x0 u => ∀ x : Fin n → M, (∀ i, me (x i) t) → W (Fin.cons x0 x : Fin (n + 1) → M) u) (by
        refine DP_allF (DP_imp (DP_fin n _ fun i => DP_me ⟨Sum.inr (Sum.inr i), fun _ => rfl⟩
          ⟨Sum.inl t, fun _ => rfl⟩) ?_)
        exact hc (fun v => v (Sum.inl 0)) (fun i v => v (Sum.inr i)) (fun v => v (Sum.inl 1))
          ⟨Sum.inr _, fun _ => rfl⟩ (fun i => ⟨Sum.inr _, fun _ => rfl⟩) ⟨Sum.inr _, fun _ => rfl⟩)
      (fun x0 s s' hs hs' hss H x hx' => up _ s s' hs hs' hss (H x hx')) t (fun x0 hx0 =>
        ih (fun x u => W (Fin.cons x0 x : Fin (n + 1) → M) u)
          (hc (fun _ => x0) (fun i v => v (Sum.inl i)) (fun v => v (Sum.inr ()))
            ⟨Sum.inl _, fun _ => rfl⟩ (fun i => ⟨Sum.inr _, fun _ => rfl⟩) ⟨Sum.inr _, fun _ => rfl⟩)
          (fun x => up _) t fun x hx' => hx _ (Fin.cases hx0 hx'))
    refine ⟨u, hu, fun x hxt => ?_⟩
    have := H (x 0) (hxt 0) (fun i => x i.succ) fun i => hxt _
    have e : (Fin.cons (x 0) fun i => x i.succ : Fin (n + 1) → M) = x := Fin.cons_self_tail x
    rwa [e] at this

abbrev Fm : Type := Σ n, Lset.BoundedFormula Empty (n + 1)

/-- s contains a witness for φ at x if there is one -/
def Wit (φ : Fm) (x : Fin φ.1 → M) (s : M) : Prop :=
  (∃ a, φ.2.Realize default (Fin.snoc x a : Fin (φ.1 + 1) → M)) →
    ∃ a, me a s ∧ φ.2.Realize default (Fin.snoc x a : Fin (φ.1 + 1) → M)

omit h in
lemma d_Wit (φ : Fm) {f : Fin φ.1 → (α → M) → M} {s : (α → M) → M} (hf : ∀ i, TP (f i))
    (hs : TP s) : DP fun v => Wit φ (fun i => f i v) (s v) := by
  have h0 : DP fun v : Fin (φ.1 + 1) → M => φ.2.Realize default v := by
    refine ⟨φ.2.toFormula.relabel (Sum.elim Empty.elim Sum.inr), fun v => ?_⟩
    rw [Language.Formula.realize_relabel, Language.BoundedFormula.realize_toFormula]
    refine iff_of_eq ?_
    congr 1
    exact Subsingleton.elim _ _
  have h1 : DP fun v : α ⊕ Unit → M => φ.2.Realize default
      (Fin.snoc (fun i => f i (v ∘ Sum.inl)) (v (Sum.inr ())) : Fin (φ.1 + 1) → M) := by
    have := DP_sub h0 (Fin.snoc (fun i (v : α ⊕ Unit → M) => f i (v ∘ Sum.inl))
      (fun v => v (Sum.inr ())) : Fin (φ.1 + 1) → (α ⊕ Unit → M) → M) (by
        refine Fin.lastCases ?_ fun i => ?_
        · simp only [Fin.snoc_last]
          exact ⟨Sum.inr _, fun _ => rfl⟩
        · simp only [Fin.snoc_castSucc]
          obtain ⟨s, hs⟩ := hf i
          rcases s with s | s
          · exact ⟨Sum.inl s, fun v => hs (v ∘ Sum.inl)⟩
          · exact ⟨Sum.inr (Sum.inl s), fun v => hs (v ∘ Sum.inl)⟩)
    convert this using 3 with v
    funext i
    refine Fin.lastCases ?_ (fun i => ?_) i
    · simp
    · simp
  obtain ⟨s', hs'⟩ := hs
  refine DP_imp (DP_ex h1) (DP_ex (DP_and (DP_me ⟨Sum.inr _, fun _ => rfl⟩ ?_) h1))
  rcases s' with s' | s'
  · exact ⟨Sum.inl s', fun v => hs' (v ∘ Sum.inl)⟩
  · exact ⟨Sum.inr (Sum.inl s'), fun v => hs' (v ∘ Sum.inl)⟩

/-- the level t' contains t and witnesses for the formulas in F with parameters in t -/
def Cl (F : Finset Fm) (t t' : M) : Prop :=
  Lev t' ∧ me t t' ∧ ∀ φ ∈ F, ∀ x : Fin φ.1 → M, (∀ i, me (x i) t) → Wit φ x t'

omit h in
lemma d_Cl (F : Finset Fm) : DP fun v : Fin 2 → M => Cl F (v 0) (v 1) := by
  refine DP_and (DP1 d_Lev ⟨Sum.inr _, fun _ => rfl⟩) (DP_and (DP_me ⟨Sum.inr _, fun _ => rfl⟩
    ⟨Sum.inr _, fun _ => rfl⟩) (DP_finset F _ fun φ => DP_allF (DP_imp (DP_fin _ _ fun i =>
      DP_me ⟨Sum.inr (Sum.inr i), fun _ => rfl⟩ ⟨Sum.inr (Sum.inl 0), fun _ => rfl⟩) ?_)))
  exact d_Wit φ (f := fun i v => v (Sum.inr i)) (s := fun v => v (Sum.inl 1))
    (fun i => ⟨Sum.inr _, fun _ => rfl⟩) ⟨Sum.inr _, fun _ => rfl⟩

omit h in
lemma wit_up (φ : Fm) (x : Fin φ.1 → M) {s s' : M} (hs : Sb s s') (hW : Wit φ x s) : Wit φ x s' :=
  fun ha => (hW ha).imp fun a ha => ⟨hs a ha.1, ha.2⟩

lemma cl_ex (F : Finset Fm) {t : M} (ht : Lev t) : ∃ t', Cl F t t' := by
  classical
  induction F using Finset.induction_on with
  | empty =>
    obtain ⟨u, hu, hu'⟩ := succ_lev h ht
    exact ⟨u, hu, (hu' t).2 (Sb.rf t), fun φ hφ => absurd hφ (Finset.notMem_empty φ)⟩
  | insert φ F _ ih =>
    obtain ⟨t', h1, h2, h3⟩ := ih
    obtain ⟨u, hu, hu'⟩ := boundn h φ.1 (Wit φ)
      (d_Wit φ (f := fun i v => v (Sum.inl i)) (s := fun v => v (Sum.inr ()))
        (fun i => ⟨Sum.inr _, fun _ => rfl⟩) ⟨Sum.inr _, fun _ => rfl⟩)
      (fun x s s' _ _ hs hW => wit_up φ x hs hW) t (fun x _ => by
        by_cases ha : ∃ a, φ.2.Realize default (Fin.snoc x a : Fin (φ.1 + 1) → M)
        · obtain ⟨a, ha⟩ := ha
          obtain ⟨s, hs, has⟩ := all_lev h a
          exact ⟨s, hs, fun _ => ⟨a, has, ha⟩⟩
        · exact ⟨t, ht, fun h' => absurd h' ha⟩)
    obtain ⟨v, hv, hv1, hv2⟩ := lev_sup h h1 hu
    refine ⟨v, hv, hv1 t h2, fun ψ hψ x hx => ?_⟩
    rcases Finset.mem_insert.1 hψ with rfl | hψ
    · exact wit_up _ x hv2 (hu' x hx)
    · exact wit_up _ x hv1 (h3 ψ hψ x hx)

/-- the reflection theorem -/
lemma reflect (F : Finset Fm) (Q : Finset M) : ∃ v : M,
    (∀ x y, me x v → (me y x ∨ ∀ z, me z y → me z x) → me y v) ∧ (∀ p ∈ Q, me p v) ∧
    (∀ X c, me X v → (∀ z, me z c → ∃ x, me x X ∧ me z x) → me c v) ∧ ∀ φ ∈ F, ∀ x : Fin φ.1 → M, (∀ i, me (x i) v) → Wit φ x v := by
  classical
  have hQ : ∃ s, Lev s ∧ ∀ p ∈ Q, me p s := by
    induction Q using Finset.induction_on with
    | empty =>
      obtain ⟨w, -⟩ := h.inf
      obtain ⟨s, hs, -⟩ := all_lev h w
      exact ⟨s, hs, fun p hp => absurd hp (Finset.notMem_empty p)⟩
    | insert p Q _ ih =>
      obtain ⟨s, hs, h1⟩ := ih
      obtain ⟨t, ht, h2⟩ := all_lev h p
      obtain ⟨u, hu, h3, h4⟩ := lev_sup h hs ht
      refine ⟨u, hu, fun q hq => ?_⟩
      rcases Finset.mem_insert.1 hq with rfl | hq
      · exact h4 _ h2
      · exact h3 _ (h1 q hq)
  obtain ⟨s, hs, hsQ⟩ := hQ
  have dC := d_Cl (M := M) F
  obtain ⟨c, hsc, hc⟩ := iter h
    (R := fun x y => (Lev x ∧ Cl F x y ∧ ∀ r, me r y → Lev r → ¬ Cl F x r) ∨ (¬ Lev x ∧ y = x)) (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP1 d_Lev ?_
        | refine DP2 dC ?_ ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) (fun x => by
        by_cases hx : Lev x
        · obtain ⟨y, hy, hyC, hmin⟩ := lev_min h (S := fun y => Cl F x y) (by
            repeat' first
              | exact ⟨Sum.inr _, fun _ => rfl⟩
              | exact ⟨Sum.inl _, fun _ => rfl⟩
              | refine DP_me ?_ ?_
              | refine DP2 dC ?_ ?_
              | refine DP_ex ?_
              | refine DP_all ?_
              | refine DP_and ?_ ?_
              | refine DP_iff ?_ ?_
              | refine DP_or ?_ ?_
              | refine DP_not ?_
              | refine DP_imp ?_ ?_
              | refine DP_eq ?_ ?_) ((cl_ex h F hx).imp fun y hy => ⟨hy.1, hy⟩)
          refine ⟨y, Or.inl ⟨hx, hyC, hmin⟩, ?_⟩
          rintro y' (⟨-, h2, h3⟩ | ⟨h1, -⟩)
          · rcases tri h hy h2.1 with h4 | h4 | h4
            · exact absurd hyC (h3 y h4 hy)
            · exact h4.symm
            · exact absurd h2 (hmin y' h4 h2.1)
          · exact absurd hx h1
        · refine ⟨x, Or.inr ⟨hx, rfl⟩, ?_⟩
          rintro y' (⟨h1, -⟩ | ⟨-, h1⟩)
          · exact absurd h1 hx
          · exact h1) s
  obtain ⟨T, hT⟩ := sepD h (S := Lev) d_Lev c
  have nxt : ∀ t, me t T → ∃ t', me t' T ∧ Cl F t t' := by
    intro t ht
    obtain ⟨htc, htL⟩ := (hT t).1 ht
    obtain ⟨y, hy, hyC, hmin⟩ := lev_min h (S := fun y => Cl F t y) (by
      repeat' first
        | exact ⟨Sum.inr _, fun _ => rfl⟩
        | exact ⟨Sum.inl _, fun _ => rfl⟩
        | refine DP_me ?_ ?_
        | refine DP2 dC ?_ ?_
        | refine DP_ex ?_
        | refine DP_all ?_
        | refine DP_and ?_ ?_
        | refine DP_iff ?_ ?_
        | refine DP_or ?_ ?_
        | refine DP_not ?_
        | refine DP_imp ?_ ?_
        | refine DP_eq ?_ ?_) ((cl_ex h F htL).imp fun y hy => ⟨hy.1, hy⟩)
    exact ⟨y, (hT y).2 ⟨hc t y htc (Or.inl ⟨htL, hyC, hmin⟩), hy⟩, hyC⟩
  have hTL : ∀ t, me t T → Lev t := fun t ht => ((hT t).1 ht).2
  obtain ⟨v, hv, hv'⟩ := union_lev h hTL
  have hsT : me s T := (hT s).2 ⟨hsc, hs⟩
  refine ⟨v, fun x y hx hy => ?_, fun p hp => (hv' p).2 ⟨s, hsT, hsQ p hp⟩, fun X c hX hc => ?_,
    fun φ hφ x hx => ?_⟩
  · rcases hy with hy | hy
    · exact lev_trans hv hx y hy
    · exact lev_pot hv hx hy
  · obtain ⟨t, ht, hXt⟩ := (hv' X).1 hX
    obtain ⟨t', ht', hC⟩ := nxt t ht
    refine (hv' c).2 ⟨t', ht', lev_pot (hTL t' ht') hC.2.1 fun z hz => ?_⟩
    obtain ⟨x, hx, hzx⟩ := hc z hz
    exact lev_trans (hTL t ht) (lev_trans (hTL t ht) hXt x hx) z hzx
  · have fin : ∀ (n : ℕ) (x : Fin n → M), (∀ i, me (x i) v) → ∃ t, me t T ∧ ∀ i, me (x i) t := by
      intro n
      induction n with
      | zero => exact fun x _ => ⟨s, hsT, fun i => i.elim0⟩
      | succ n ih =>
        intro x hx
        obtain ⟨t, ht, h1⟩ := ih (fun i => x i.succ) fun i => hx _
        obtain ⟨t0, ht0, h2⟩ := (hv' _).1 (hx 0)
        rcases tri h (hTL t ht) (hTL t0 ht0) with h3 | h3 | h3
        · exact ⟨t0, ht0, Fin.cases h2 fun i => lev_trans (hTL t0 ht0) h3 _ (h1 i)⟩
        · subst h3; exact ⟨t, ht, Fin.cases h2 h1⟩
        · exact ⟨t, ht, Fin.cases (lev_trans (hTL t ht) h3 _ h2) h1⟩
    obtain ⟨t, ht, hxt⟩ := fin _ x hx
    obtain ⟨t', ht', hC⟩ := nxt t ht
    exact wit_up φ x (fun z hz => (hv' z).2 ⟨t', ht', hz⟩) (hC.2.2 φ hφ x hxt)

end Iter

/-! ### The ultraproduct of the reflecting levels -/

section Ultra

variable {M : Type} [Lset.Structure M]

abbrev Ix (M : Type) : Type := Finset Fm × Finset M

noncomputable def U (M : Type) : Ultrafilter (Ix M) :=
  haveI : Nonempty (Ix M) := ⟨(∅, ∅)⟩
  haveI : (Filter.atTop : Filter (Ix M)).NeBot := by
    classical
    exact Filter.atTop_neBot
  Ultrafilter.of Filter.atTop

lemma U_ge (i0 : Ix M) : ∀ᶠ i in (U M : Filter (Ix M)), i0 ≤ i := by
  classical
  haveI : Nonempty (Ix M) := ⟨(∅, ∅)⟩
  exact Ultrafilter.of_le (Filter.atTop : Filter (Ix M)) (Filter.eventually_ge_atTop i0)

abbrev NN (M : Type) : Type := (U M : Filter (Ix M)).Product fun _ : Ix M => M

noncomputable abbrev cl (x : Ix M → M) : NN M :=
  @Quotient.mk' _ ((U M : Filter (Ix M)).productSetoid fun _ => M) x

lemma cl_ex_rep (a : NN M) : ∃ x, cl x = a := Quotient.exists_rep a

lemma cl_eq {x y : Ix M → M} (h : ∀ᶠ i in (U M : Filter (Ix M)), x i = y i) : cl x = cl y :=
  Quotient.sound' h

variable [Nonempty M]

lemma los {α : Type} (φ : Lset.Formula α) (x : α → Ix M → M) :
    φ.Realize (fun a => cl (x a)) ↔ ∀ᶠ i in (U M : Filter (Ix M)), φ.Realize fun a => x a i :=
  Language.Ultraproduct.realize_formula_cast (u := U M) (M := fun _ : Ix M => M) φ x

lemma los_me (x y : Ix M → M) :
    me (cl x) (cl y) ↔ ∀ᶠ i in (U M : Filter (Ix M)), me (x i) (y i) := by
  let r : Lset.Relations 2 := MemRel.mem
  have := los (r.formula₂ (Language.Term.var (0 : Fin 2)) (Language.Term.var 1)) ![x, y]
  simp only [Language.Formula.realize_rel₂, Language.Term.realize_var] at this
  exact this

lemma pick {P : Ix M → M → Prop} (h : ∀ᶠ i in (U M : Filter (Ix M)), ∃ x, P i x) :
    ∃ x : Ix M → M, ∀ᶠ i in (U M : Filter (Ix M)), P i (x i) := by
  classical
  exact ⟨fun i => Classical.epsilon (P i), h.mono fun i hi => Classical.epsilon_spec hi⟩

lemma los_Sb {x y : Ix M → M} (h : ∀ z, me z (cl x) → me z (cl y)) :
    ∀ᶠ i in (U M : Filter (Ix M)), ∀ z, me z (x i) → me z (y i) := by
  by_contra hc
  rw [← Ultrafilter.eventually_not] at hc
  obtain ⟨z, hz⟩ := pick (P := fun i z => me z (x i) ∧ ¬ me z (y i)) (hc.mono fun i hi => by
    push Not at hi; exact hi)
  have h1 := (los_me z y).1 (h _ ((los_me z x).2 (hz.mono fun i hi => hi.1)))
  obtain ⟨i, h2, h3⟩ := (h1.and hz).exists
  exact h3.2 h2

lemma los_Disj {X : Ix M → M} (h : Disj (cl X)) :
    ∀ᶠ i in (U M : Filter (Ix M)), Disj (X i) := by
  refine Filter.Eventually.and ?_ ?_
  · by_contra hc
    rw [← Ultrafilter.eventually_not] at hc
    obtain ⟨x, hx⟩ := pick (P := fun i x => me x (X i) ∧ ∀ z, ¬ me z x) (hc.mono fun i hi => by
      push Not at hi; exact hi)
    obtain ⟨z, hz⟩ := h.1 (cl x) ((los_me _ _).2 (hx.mono fun i hi => hi.1))
    obtain ⟨z, rfl⟩ := cl_ex_rep z
    obtain ⟨i, h1, h2⟩ := (((los_me _ _).1 hz).and hx).exists
    exact h2.2 _ h1
  · by_contra hc
    rw [← Ultrafilter.eventually_not] at hc
    obtain ⟨x, hx⟩ := pick (P := fun i x => ∃ y z, me x (X i) ∧ me y (X i) ∧ me z x ∧ me z y ∧
      x ≠ y) (hc.mono fun i hi => by push Not at hi; exact hi)
    obtain ⟨y, hy⟩ := pick hx
    obtain ⟨z, hz⟩ := pick hy
    have := h.2 (cl x) (cl y) (cl z) ((los_me _ _).2 (hz.mono fun i hi => hi.1))
      ((los_me _ _).2 (hz.mono fun i hi => hi.2.1)) ((los_me _ _).2 (hz.mono fun i hi => hi.2.2.1))
      ((los_me _ _).2 (hz.mono fun i hi => hi.2.2.2.1))
    have h1 : ∀ᶠ i in (U M : Filter (Ix M)), x i = y i := Quotient.exact' this
    obtain ⟨i, h2, h3⟩ := (h1.and hz).exists
    exact h3.2.2.2.2 h2

lemma los_Choice {X c : Ix M → M} (h : ∀ᶠ i in (U M : Filter (Ix M)), Choice (X i) (c i)) :
    Choice (cl X) (cl c) := by
  intro x hx
  obtain ⟨x, rfl⟩ := cl_ex_rep x
  obtain ⟨y, hy⟩ := pick (P := fun i y => ∀ z, (me z (x i) ∧ me z (c i)) ↔ z = y)
    ((((los_me _ _).1 hx).and h).mono fun i hi => hi.2 _ hi.1)
  refine ⟨cl y, fun z => ?_⟩
  obtain ⟨z, rfl⟩ := cl_ex_rep z
  constructor
  · rintro ⟨h1, h2⟩
    exact cl_eq ((((los_me _ _).1 h1).and (((los_me _ _).1 h2).and hy)).mono fun i hi =>
      (hi.2.2 _).1 ⟨hi.1, hi.2.1⟩)
  · intro h1
    rw [h1]
    exact ⟨(los_me _ _).2 (hy.mono fun i hi => ((hi _).2 rfl).1),
      (los_me _ _).2 (hy.mono fun i hi => ((hi _).2 rfl).2)⟩

def thF {A : Type} (φ : Lset.Formula (A ⊕ Fin 1)) : Lset.Formula ((A ⊕ Unit) ⊕ Fin 1) :=
  let r : Lset.Relations 2 := MemRel.mem
  (r.formula₂ (Language.Term.var (Sum.inr 0)) (Language.Term.var (Sum.inl (Sum.inr ())))).iff
    (φ.relabel (Sum.elim (fun a => Sum.inl (Sum.inl a)) Sum.inr))

/-- the formula: some set has as elements exactly the x with φ -/
noncomputable def colF {A : Type} (φ : Lset.Formula (A ⊕ Fin 1)) : Lset.Formula A :=
  ((thF φ).iAlls (Fin 1)).iExs Unit

omit [Nonempty M] in
lemma thF_iff {A : Type} (φ : Lset.Formula (A ⊕ Fin 1)) (p : A → M) (b : Unit → M)
    (x : Fin 1 → M) : (thF φ).Realize (Sum.elim (Sum.elim p b) x) ↔
      (me (x 0) (b ()) ↔ φ.Realize (Sum.elim p fun _ => x 0)) := by
  unfold thF
  refine Language.Formula.realize_iff.trans (iff_congr Language.Formula.realize_rel₂ ?_)
  rw [Language.Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext a
  rcases a with a | a
  · rfl
  · exact congrArg x (Subsingleton.elim a 0)

omit [Nonempty M] in
lemma colF_iff {A : Type} (φ : Lset.Formula (A ⊕ Fin 1)) (p : A → M) :
    (colF φ).Realize p ↔ ∃ b, ∀ x, me x b ↔ φ.Realize (Sum.elim p fun _ => x) := by
  unfold colF
  rw [Language.Formula.realize_iExs]
  constructor
  · rintro ⟨b, hb⟩
    rw [Language.Formula.realize_iAlls] at hb
    exact ⟨b (), fun x => (thF_iff φ p b fun _ => x).1 (hb _)⟩
  · rintro ⟨b, hb⟩
    refine ⟨fun _ => b, ?_⟩
    rw [Language.Formula.realize_iAlls]
    exact fun x => (thF_iff φ p (fun _ => b) x).2 (hb _)

variable (h : ZFC M)

include h

omit [Nonempty M] in
lemma choice_small {X : M} (hX : Disj X) :
    ∃ c, Choice X c ∧ ∀ z, me z c → ∃ x, me x X ∧ me z x := by
  obtain ⟨c0, h0⟩ := h.choice X hX
  obtain ⟨w, hw⟩ := h.union X
  obtain ⟨c, hc⟩ := sepD h (S := fun z => me z c0) (by
    repeat' first
      | exact ⟨Sum.inr _, fun _ => rfl⟩
      | exact ⟨Sum.inl _, fun _ => rfl⟩
      | refine DP_me ?_ ?_
      | refine DP_ex ?_
      | refine DP_all ?_
      | refine DP_and ?_ ?_
      | refine DP_iff ?_ ?_
      | refine DP_or ?_ ?_
      | refine DP_not ?_
      | refine DP_imp ?_ ?_
      | refine DP_eq ?_ ?_) w
  refine ⟨c, fun x hx => ?_, fun z hz => (hw z).1 ((hc z).1 hz).1⟩
  obtain ⟨y, hy⟩ := h0 x hx
  refine ⟨y, fun z => Iff.trans ⟨?_, ?_⟩ (hy z)⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, ((hc z).1 h2).2⟩
  · exact fun ⟨h1, h2⟩ => ⟨h1, (hc z).2 ⟨(hw z).2 ⟨x, hx, h1⟩, h2⟩⟩

omit [Nonempty M] in
lemma sepF {A : Type} (φ : Lset.Formula (A ⊕ Fin 1)) (p : A → M) (a : M) :
    ∃ b, ∀ z, me z b ↔ me z a ∧ φ.Realize (Sum.elim p fun _ => z) := by
  refine sepD h (S := fun z => φ.Realize (Sum.elim p fun _ => z)) ?_ a
  refine ⟨φ.relabel (Sum.elim (fun a => Sum.inl (p a)) Sum.inr), fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  refine iff_of_eq (congrArg _ ?_)
  funext a
  rcases a with a | a
  · rfl
  · exact congrArg v (Subsingleton.elim a 0)

theorem arc_ex : ∃ (N : Type) (_ : Lset.Structure N) (V : N),
    ARC N V ∧ Nonempty (M ↪ₑ[Lset] {x : N // me x V}) := by
  choose v v1 v2 v3 v4 using fun i : Ix M => reflect h i.1 i.2
  have sepN : ∀ (A : Type) (φ : Lset.Formula (A ⊕ Fin 1)) (p : A → NN M) (Z : NN M),
      ∃ B : NN M, ∀ x, me x B ↔ me x Z ∧ φ.Realize (Sum.elim p fun _ => x) := by
    intro A φ p Z
    choose r hr using fun a => cl_ex_rep (p a)
    obtain ⟨Z, rfl⟩ := cl_ex_rep Z
    choose B hB using fun i : Ix M => sepF h φ (fun a => r a i) (Z i)
    refine ⟨cl B, fun x => ?_⟩
    obtain ⟨x, rfl⟩ := cl_ex_rep x
    have h1 : φ.Realize (Sum.elim p fun _ => cl x) ↔ ∀ᶠ i in (U M : Filter (Ix M)),
        φ.Realize (Sum.elim (fun a => r a i) fun _ => x i) := by
      have h2 := los φ (Sum.elim r fun _ => x)
      have e1 : (fun a => cl ((Sum.elim r fun _ => x : A ⊕ Fin 1 → Ix M → M) a)) =
          Sum.elim p fun _ => cl x := by
        funext a
        rcases a with a | a
        · exact hr a
        · rfl
      rw [e1] at h2
      refine h2.trans (Filter.eventually_congr (Filter.Eventually.of_forall fun i =>
        iff_of_eq (congrArg _ ?_)))
      funext a
      rcases a with a | a <;> rfl
    rw [h1, los_me, los_me, ← Filter.eventually_and]
    exact Filter.eventually_congr (Filter.Eventually.of_forall fun i => hB i (x i))
  let V : NN M := cl v
  have hcompl : ∀ x y : NN M, me x V → (me y x ∨ ∀ z, me z y → me z x) → me y V := by
    intro x y hx hy
    obtain ⟨x, rfl⟩ := cl_ex_rep x
    obtain ⟨y, rfl⟩ := cl_ex_rep y
    refine (los_me _ _).2 ?_
    rcases hy with hy | hy
    · exact (((los_me _ _).1 hx).and ((los_me _ _).1 hy)).mono fun i hi =>
        v1 i _ _ hi.1 (Or.inl hi.2)
    · exact (((los_me _ _).1 hx).and (los_Sb hy)).mono fun i hi => v1 i _ _ hi.1 (Or.inr hi.2)
  let f : {x : NN M // me x V} ↪[Lset] NN M :=
    { toFun := Subtype.val
      inj' := Subtype.val_injective
      map_fun' := fun g => Empty.elim g
      map_rel' := fun _ _ => Iff.rfl }
  let F : {x : NN M // me x V} ↪ₑ[Lset] NN M := f.toElementaryEmbedding (by
    intro n φ x a ha
    choose r hr using fun j => cl_ex_rep (x j).1
    obtain ⟨a, rfl⟩ := cl_ex_rep a
    have key : ∀ b : Ix M → M, φ.Realize default (Fin.snoc (f ∘ x) (cl b) : Fin (n + 1) → NN M) ↔
        ∀ᶠ i in (U M : Filter (Ix M)),
          φ.Realize default (Fin.snoc (fun j => r j i) (b i) : Fin (n + 1) → M) := by
      intro b
      have h2 := Language.Ultraproduct.boundedFormula_realize_cast (u := U M)
        (M := fun _ : Ix M => M) φ (fun e : Empty => e.elim)
        (Fin.snoc r b : Fin (n + 1) → Ix M → M)
      have e1 : (fun j => cl ((Fin.snoc r b : Fin (n + 1) → Ix M → M) j)) =
          (Fin.snoc (f ∘ x) (cl b) : Fin (n + 1) → NN M) := by
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
          exact hr j
      have e2 : ∀ i, (fun j => (Fin.snoc r b : Fin (n + 1) → Ix M → M) j i) =
          (Fin.snoc (fun j => r j i) (b i) : Fin (n + 1) → M) := by
        intro i
        funext j
        refine Fin.lastCases ?_ (fun j => ?_) j
        · simp only [Fin.snoc_last]
        · simp only [Fin.snoc_castSucc]
      rw [← e1]
      refine Iff.trans (iff_of_eq ?_) (h2.trans (Filter.eventually_congr
        (Filter.Eventually.of_forall fun i => iff_of_eq ?_)))
      · exact congrArg (fun q => φ.Realize q _) (Subsingleton.elim _ _)
      · rw [e2 i]
        exact congrArg (fun q => φ.Realize q _) (Subsingleton.elim _ _)
    have hrv : ∀ᶠ i in (U M : Filter (Ix M)), ∀ j, me (r j i) (v i) := by
      rw [Filter.eventually_all]
      intro j
      refine (los_me _ _).1 ?_
      rw [hr j]
      exact (x j).2
    obtain ⟨b, hb⟩ := pick (P := fun i b => me b (v i) ∧
        φ.Realize default (Fin.snoc (fun j => r j i) b : Fin (n + 1) → M))
      ((((key a).1 ha).and (hrv.and (U_ge ({⟨n, φ⟩}, ∅)))).mono fun i hi =>
        v4 i ⟨n, φ⟩ (hi.2.2.1 (Finset.mem_singleton_self _)) _ hi.2.1 ⟨_, hi.1⟩)
    exact ⟨⟨cl b, (los_me _ _).2 (hb.mono fun i hi => hi.1)⟩,
      (key b).2 (hb.mono fun i hi => hi.2)⟩)
  have hF : ∀ x, F x = x.1 := fun _ => rfl
  refine ⟨NN M, inferInstance, V, ⟨?_, hcompl, ?_, ?_, ?_, ?_⟩, ⟨?_⟩⟩
  · intro x y hxy
    obtain ⟨x, rfl⟩ := cl_ex_rep x
    obtain ⟨y, rfl⟩ := cl_ex_rep y
    exact cl_eq (((los_Sb fun z => (hxy z).1).and (los_Sb fun z => (hxy z).2)).mono fun i hi =>
      h.ext _ _ fun z => ⟨hi.1 z, hi.2 z⟩)
  · intro S hS Z
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hS
    obtain ⟨B, hB⟩ := sepN _ φ Subtype.val Z
    refine ⟨B, fun x => (hB x).trans (and_congr Iff.rfl ?_)⟩
    exact (iff_of_eq (congrArg (fun T => (fun _ => x) ∈ T) hφ)).symm
  · intro S hS hSV
    obtain ⟨φ, hφ⟩ := Set.definable_iff_exists_formula_sum.1 hS
    have hφ' : ∀ x, x ∈ S ↔ φ.Realize (Sum.elim Subtype.val fun _ => x) := fun x =>
      iff_of_eq (congrArg (fun T => (fun _ => x) ∈ T) hφ)
    obtain ⟨B, hB⟩ := sepN _ φ Subtype.val V
    have h1 : (colF φ).Realize (F ∘ id) := (colF_iff φ _).2 ⟨B, fun x => (hB x).trans
      ⟨fun hx => hx.2, fun hx => ⟨hSV x ((hφ' x).2 hx), hx⟩⟩⟩
    obtain ⟨s, hs⟩ := (colF_iff φ _).1 ((F.map_formula (colF φ) id).1 h1)
    have h2 : ∀ x : {x : NN M // me x V}, me x.1 s.1 ↔ x.1 ∈ S := by
      intro x
      refine Iff.trans (hs x) (Iff.trans ?_ (hφ' x.1).symm)
      rw [← F.map_formula φ]
      refine iff_of_eq (congrArg _ ?_)
      funext a
      rcases a with a | a <;> rfl
    exact ⟨s.1, s.2, fun x => ⟨fun hx => (h2 ⟨x, hcompl _ _ s.2 (Or.inl hx)⟩).1 hx,
      fun hx => (h2 ⟨x, hSV x hx⟩).2 hx⟩⟩
  · rintro a - ⟨x, hx⟩
    obtain ⟨a, rfl⟩ := cl_ex_rep a
    obtain ⟨x, rfl⟩ := cl_ex_rep x
    obtain ⟨y, hy⟩ := pick (P := fun i y => me y (a i) ∧ ∀ z, me z (a i) → ¬ me z y)
      (((los_me _ _).1 hx).mono fun i hi => h.found (a i) ⟨_, hi⟩)
    refine ⟨cl y, (los_me _ _).2 (hy.mono fun i hi => hi.1), fun z hz hzy => ?_⟩
    obtain ⟨z, rfl⟩ := cl_ex_rep z
    obtain ⟨i, h1, h2, h3⟩ := (((los_me _ _).1 hz).and (((los_me _ _).1 hzy).and hy)).exists
    exact h3.2 _ h1 h2
  · intro X hX hD
    obtain ⟨X, rfl⟩ := cl_ex_rep X
    obtain ⟨c, hc⟩ := pick (P := fun i c => Choice (X i) c ∧
      ∀ z, me z c → ∃ x, me x (X i) ∧ me z x) ((los_Disj hD).mono fun i hi => choice_small h hi)
    exact ⟨cl c, (los_me _ _).2 ((((los_me _ _).1 hX).and hc).mono fun i hi =>
      v3 i _ _ hi.1 hi.2.2), los_Choice (hc.mono fun i hi => hi.1)⟩
  · have hc : ∀ m : M, me (cl fun _ => m) V := fun m => (los_me _ _).2
      ((U_ge (∅, {m})).mono fun i hi => v2 i m (hi.2 (Finset.mem_singleton_self m)))
    refine ⟨fun m => ⟨cl fun _ => m, hc m⟩, fun n φ x => ?_⟩
    rw [← F.map_formula φ]
    exact (los φ fun j _ => x j).trans Filter.eventually_const

end Ultra

end OMA.S_mo_422777

open FirstOrder OMA.S_mo_422777 in
theorem OMA.solution : type_of% @OMA.S_mo_422777.main := by
  have key : ∀ (M : Type) [Lset.Structure M], ZFC M → ∃ (N : Type) (_ : Lset.Structure N) (V : N),
      ARC N V ∧ Nonempty (M ↪ₑ[Lset] {x : N // me x V}) := by
    intro M _ h
    haveI : Nonempty M := ⟨h.inf.choose⟩
    exact arc_ex h
  refine ⟨key, fun φ hφ M _ h => ?_, ?_⟩
  · obtain ⟨N, _, V, hV, ⟨g⟩⟩ := key M h
    exact (g.map_sentence φ).2 (hφ N V hV)
  · rintro T ⟨M, _, h, hT⟩
    obtain ⟨N, _, V, hV, ⟨g⟩⟩ := key M h
    exact ⟨N, inferInstance, V, hV, (g.theory_model_iff T).1 hT⟩
