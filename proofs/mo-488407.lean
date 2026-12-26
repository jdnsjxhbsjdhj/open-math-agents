import OMAStatements.S_mo_488407

/-!
Source: https://mathoverflow.net/questions/488407
Credit: @Kay0k1

Separation from an injective replacement scheme: send the unwanted elements x of a to {x, a}.
Replacement for maps that are not injective: replace the fibres, which are subsets of a.
-/

namespace OMA.S_mo_488407

open FirstOrder

/-! ### Definability toolkit -/

section Tool

variable {L : FirstOrder.Language.{0, 0}} {M : Type*} [L.Structure M] {α : Type}

def D (P : (α → M) → Prop) : Prop := ∃ φ : L.Formula α, ∀ v, φ.Realize v ↔ P v

def T (f : (α → M) → M) : Prop := ∃ t : L.Term α, ∀ v, t.realize v = f v

lemma D_imp {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v → Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ.imp ψ, fun v => by rw [Language.Formula.realize_imp, h, k]⟩

lemma D_and {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v ∧ Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ ⊓ ψ, fun v => by rw [Language.Formula.realize_inf, h, k]⟩

lemma D_or {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => P v ∨ Q v := by
  obtain ⟨φ, h⟩ := hP; obtain ⟨ψ, k⟩ := hQ
  exact ⟨φ ⊔ ψ, fun v => by rw [Language.Formula.realize_sup, h, k]⟩

lemma D_iff {P Q : (α → M) → Prop} (hP : D (L := L) P) (hQ : D (L := L) Q) :
    D (L := L) fun v => (P v ↔ Q v) := by
  simp only [iff_iff_implies_and_implies]
  exact D_and (D_imp hP hQ) (D_imp hQ hP)

lemma D_not {P : (α → M) → Prop} (hP : D (L := L) P) : D (L := L) fun v => ¬ P v := by
  obtain ⟨φ, h⟩ := hP
  exact ⟨∼φ, fun v => by rw [Language.Formula.realize_not, h]⟩

lemma D_eq {f g : (α → M) → M} (hf : T (L := L) f) (hg : T (L := L) g) :
    D (L := L) fun v => f v = g v := by
  obtain ⟨t, h⟩ := hf; obtain ⟨u, k⟩ := hg
  exact ⟨t.equal u, fun v => by rw [Language.Formula.realize_equal, h, k]⟩

lemma D_allF {β : Type} [Finite β] {P : (α → M) → (β → M) → Prop}
    (hP : D (L := L) (α := α ⊕ β) fun w => P (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    D (L := L) fun v => ∀ x, P v x := by
  obtain ⟨φ, h⟩ := hP
  refine ⟨φ.iAlls β, fun v => ?_⟩
  rw [Language.Formula.realize_iAlls]
  exact forall_congr' fun x => h _

lemma D_exF {β : Type} [Finite β] {P : (α → M) → (β → M) → Prop}
    (hP : D (L := L) (α := α ⊕ β) fun w => P (w ∘ Sum.inl) (w ∘ Sum.inr)) :
    D (L := L) fun v => ∃ x, P v x := by
  have := D_not (D_allF (P := fun v x => ¬ P v x) (D_not hP))
  simpa using this

lemma D_all {P : (α → M) → M → Prop}
    (hP : D (L := L) (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D (L := L) fun v => ∀ x, P v x := by
  have := D_allF (β := Unit) (P := fun v x => P v (x ())) hP
  convert this using 2 with v
  exact ⟨fun h x => h _, fun h x => h fun _ => x⟩

lemma D_ex {P : (α → M) → M → Prop}
    (hP : D (L := L) (α := α ⊕ Unit) fun w => P (w ∘ Sum.inl) (w (Sum.inr ()))) :
    D (L := L) fun v => ∃ x, P v x := by
  have := D_not (D_all (P := fun v x => ¬ P v x) (D_not hP))
  simpa using this

lemma D_rel2 (r : L.Relations 2) {f g : (α → M) → M} (hf : T (L := L) f) (hg : T (L := L) g) :
    D (L := L) fun v => Language.Structure.RelMap r ![f v, g v] := by
  obtain ⟨t, h⟩ := hf; obtain ⟨u, k⟩ := hg
  refine ⟨r.formula₂ t u, fun v => ?_⟩
  rw [Language.Formula.realize_rel₂, h, k]

lemma T_var (a : α) : T (L := L) (M := M) fun v => v a := ⟨.var a, fun _ => rfl⟩

lemma T_wk {β : Type} {f : (α → M) → M} (h : T (L := L) f) :
    T (L := L) (α := α ⊕ β) fun w => f (w ∘ Sum.inl) := by
  obtain ⟨t, h⟩ := h
  exact ⟨t.relabel Sum.inl, fun w => by rw [Language.Term.realize_relabel, h]⟩

lemma D_sub {β : Type} {P : (α → M) → Prop} (h : D (L := L) P) (f : α → β) :
    D (L := L) (α := β) fun w => P (w ∘ f) := by
  obtain ⟨φ, h⟩ := h
  exact ⟨φ.relabel f, fun w => by rw [Language.Formula.realize_relabel, h]⟩

end Tool


section Atoms

variable {M : Type} [Lset.Structure M] {α : Type}

def UP (z x y : M) : Prop := ∀ w, me w z ↔ w = x ∨ w = y

lemma D_me (a b : α) : D (L := Lset) fun v : α → M => me (v a) (v b) :=
  D_rel2 (L := Lset) (M := M) MemRel.mem (T_var a) (T_var b)

lemma D_eqv (a b : α) : D (L := Lset) fun v : α → M => v a = v b := D_eq (T_var a) (T_var b)

lemma D_UP (z a b : α) : D (L := Lset) fun v : α → M => UP (v z) (v a) (v b) := by
  unfold UP
  repeat' first
    | exact D_me _ _
    | exact D_eqv _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_

/-- substituting parameters -/
lemma subst {k : ℕ} {P : (α ⊕ Fin k → M) → Prop} (hP : D (L := Lset) P) (p : α → M) :
    Set.Definable (Set.univ : Set M) Lset {v : Fin k → M | P (Sum.elim p v)} := by
  obtain ⟨φ, hφ⟩ := hP
  rw [Set.definable_iff_exists_formula_sum]
  refine ⟨φ.relabel (Sum.map (fun a => ⟨p a, trivial⟩) id), ?_⟩
  ext v
  show P _ ↔ (φ.relabel _).Realize _
  rw [Language.Formula.realize_relabel, hφ]
  refine iff_of_eq (congrArg P ?_)
  funext a; rcases a with a | a <;> rfl

end Atoms

/-! ### Stratified formulas -/

section Strat

variable {M : Type} [Lset.Structure M]

/-- P is given by a stratified formula with these types of the variables -/
def SD {n : ℕ} (ta : ℕ → ℤ) (tb : Fin n → ℤ) (P : (ℕ → M) → (Fin n → M) → Prop) : Prop :=
  ∃ φ : Lset.BoundedFormula ℕ n, Strat ta tb φ ∧ ∀ v xs, φ.Realize v xs ↔ P v xs

variable {n : ℕ} {ta : ℕ → ℤ} {tb : Fin n → ℤ} {P Q : (ℕ → M) → (Fin n → M) → Prop}

lemma SD.imp (hP : SD ta tb P) (hQ : SD ta tb Q) : SD ta tb fun v xs => P v xs → Q v xs := by
  obtain ⟨φ, h, h'⟩ := hP; obtain ⟨ψ, k, k'⟩ := hQ
  exact ⟨φ.imp ψ, ⟨h, k⟩, fun v xs => by rw [Language.BoundedFormula.realize_imp, h', k']⟩

lemma SD.fls : SD (M := M) ta tb fun _ _ => False := ⟨.falsum, trivial, fun _ _ => Iff.rfl⟩

lemma SD.not (hP : SD ta tb P) : SD ta tb fun v xs => ¬ P v xs := hP.imp SD.fls

lemma SD.or (hP : SD ta tb P) (hQ : SD ta tb Q) : SD ta tb fun v xs => P v xs ∨ Q v xs := by
  have := hP.not.imp hQ
  simpa only [or_iff_not_imp_left] using this

lemma SD.and (hP : SD ta tb P) (hQ : SD ta tb Q) : SD ta tb fun v xs => P v xs ∧ Q v xs := by
  have := (hP.imp hQ.not).not
  simpa only [Classical.not_imp, not_not] using this

lemma SD.iff (hP : SD ta tb P) (hQ : SD ta tb Q) : SD ta tb fun v xs => (P v xs ↔ Q v xs) := by
  simp only [iff_iff_implies_and_implies]
  exact (hP.imp hQ).and (hQ.imp hP)

lemma SD.all {R : (ℕ → M) → (Fin n → M) → M → Prop} (k : ℤ)
    (h : SD ta (Fin.snoc tb k : Fin (n + 1) → ℤ) fun v xs => R v (Fin.init xs) (xs (Fin.last n))) :
    SD ta tb fun v xs => ∀ x, R v xs x := by
  obtain ⟨φ, h, h'⟩ := h
  refine ⟨φ.all, ⟨k, h⟩, fun v xs => ?_⟩
  rw [Language.BoundedFormula.realize_all]
  refine forall_congr' fun x => ?_
  rw [h']
  simp

lemma SD.ex {R : (ℕ → M) → (Fin n → M) → M → Prop} (k : ℤ)
    (h : SD ta (Fin.snoc tb k : Fin (n + 1) → ℤ) fun v xs => R v (Fin.init xs) (xs (Fin.last n))) :
    SD ta tb fun v xs => ∃ x, R v xs x := by
  have := (SD.all (R := fun v xs x => ¬ R v xs x) k h.not).not
  simpa using this

lemma SD.mem (s u : ℕ ⊕ Fin n) (h : Sum.elim ta tb u = Sum.elim ta tb s + 1) :
    SD (M := M) ta tb fun v xs => me (Sum.elim v xs s) (Sum.elim v xs u) := by
  refine ⟨.rel (R := (MemRel.mem : Lset.Relations 2)) ![.var s, .var u], h, fun v xs => ?_⟩
  show Language.Structure.RelMap (L := Lset) MemRel.mem _ ↔ Language.Structure.RelMap _ _
  refine iff_of_eq (congrArg _ ?_)
  funext i; fin_cases i <;> rfl

lemma SD.eq (s u : ℕ ⊕ Fin n) (h : Sum.elim ta tb s = Sum.elim ta tb u) :
    SD (M := M) ta tb fun v xs => Sum.elim v xs s = Sum.elim v xs u :=
  ⟨.equal (.var s) (.var u), h, fun _ _ => Iff.rfl⟩

end Strat


/-! ### Sets in NF -/

section Sets

variable {M : Type} [Lset.Structure M] (h : NF M)

include h

lemma comp_of {P : (ℕ → M) → (Fin 1 → M) → Prop} {ta : ℕ → ℤ} {tb : Fin 1 → ℤ}
    (hP : SD ta tb P) (v : ℕ → M) : ∃ b, ∀ x, me x b ↔ P v fun _ => x := by
  obtain ⟨φ, h1, h2⟩ := hP
  obtain ⟨b, hb⟩ := h.comp φ ta tb h1 v
  exact ⟨b, fun x => (hb x).trans (h2 _ _)⟩

lemma pair_ex (a b : M) : ∃ c, ∀ x, me x c ↔ x = a ∨ x = b :=
  comp_of h (ta := fun _ => 0) (tb := fun _ => 0) (P := fun v xs => xs 0 = v 0 ∨ xs 0 = v 1)
    (SD.or (SD.eq (.inr 0) (.inl 0) rfl) (SD.eq (.inr 0) (.inl 1) rfl))
    fun n => if n = 0 then a else b

lemma adj_ex (a b : M) : ∃ c, ∀ x, me x c ↔ me x a ∨ x = b :=
  comp_of h (ta := fun n => if n = 0 then 1 else 0) (tb := fun _ => 0)
    (P := fun v xs => me (xs 0) (v 0) ∨ xs 0 = v 1)
    (SD.or (SD.mem (.inr 0) (.inl 0) rfl) (SD.eq (.inr 0) (.inl 1) rfl))
    fun n => if n = 0 then a else b

lemma inter_ex (a b : M) : ∃ c, ∀ x, me x c ↔ me x a ∧ me x b :=
  comp_of h (ta := fun _ => 1) (tb := fun _ => 0)
    (P := fun v xs => me (xs 0) (v 0) ∧ me (xs 0) (v 1))
    (SD.and (SD.mem (.inr 0) (.inl 0) rfl) (SD.mem (.inr 0) (.inl 1) rfl))
    fun n => if n = 0 then a else b

lemma union_ex (a : M) : ∃ c, ∀ x, me x c ↔ ∃ y, me y a ∧ me x y :=
  comp_of h (ta := fun _ => 2) (tb := fun _ => 0)
    (P := fun v xs => ∃ y, me y (v 0) ∧ me (xs 0) y)
    (SD.ex 1 (SD.and (SD.mem (.inr 1) (.inl 0) rfl) (SD.mem (.inr 0) (.inr 1) rfl)))
    fun _ => a

lemma pow_ex (a : M) : ∃ c, ∀ x, me x c ↔ ∀ y, me y x → me y a :=
  comp_of h (ta := fun _ => 1) (tb := fun _ => 1)
    (P := fun v xs => ∀ y, me y (xs 0) → me y (v 0))
    (SD.all 0 (SD.imp (SD.mem (.inr 1) (.inr 0) rfl) (SD.mem (.inr 1) (.inl 0) rfl)))
    fun _ => a

lemma wf_iff (a : M) : wf a ↔ ∀ x, me x a → wf x := by
  constructor
  · rintro ha x hx ⟨y, hxy, hy⟩
    obtain ⟨c, hc⟩ := adj_ex h y a
    refine ha ⟨c, (hc a).2 (Or.inr rfl), fun m hm => ?_⟩
    rcases (hc m).1 hm with hm | rfl
    · obtain ⟨n, hn, hnm⟩ := hy m hm
      exact ⟨n, (hc n).2 (Or.inl hn), hnm⟩
    · exact ⟨x, (hc x).2 (Or.inl hxy), hx⟩
  · rintro ha ⟨y, hay, hy⟩
    obtain ⟨n, hn, hna⟩ := hy a hay
    exact ha n hna ⟨y, hn, hy⟩

lemma found (a : M) (ha : wf a) (hne : ∃ x, me x a) : ∃ x, me x a ∧ ∀ y, me y a → ¬ me y x := by
  by_contra hc
  push Not at hc
  obtain ⟨x, hx⟩ := hne
  exact (wf_iff h a).1 ha x hx ⟨a, hx, hc⟩

lemma not_self (a : M) (ha : wf a) : ¬ me a a := by
  intro haa
  obtain ⟨c, hc⟩ := pair_ex h a a
  have hcw : wf c := (wf_iff h c).2 fun x hx => by
    rcases (hc x).1 hx with rfl | rfl <;> exact ha
  obtain ⟨x, hx, hm⟩ := found h c hcw ⟨a, (hc a).2 (Or.inl rfl)⟩
  have : x = a := by rcases (hc x).1 hx with e | e <;> exact e
  subst this
  exact hm x hx haa

lemma not_two (a b : M) (ha : wf a) (hb : me b a) : ¬ me a b := by
  intro hab
  obtain ⟨c, hc⟩ := pair_ex h a b
  have hcw : wf c := (wf_iff h c).2 fun x hx => by
    rcases (hc x).1 hx with rfl | rfl
    · exact ha
    · exact (wf_iff h a).1 ha _ hb
  obtain ⟨x, hx, hm⟩ := found h c hcw ⟨a, (hc a).2 (Or.inl rfl)⟩
  rcases (hc x).1 hx with rfl | rfl
  · exact hm b ((hc b).2 (Or.inr rfl)) hb
  · exact hm a ((hc a).2 (Or.inl rfl)) hab

lemma proper : ¬ ∃ b : M, ∀ x, me x b ↔ wf x := by
  rintro ⟨b, hb⟩
  have hbw : wf b := (wf_iff h b).2 fun x hx => (hb x).1 hx
  exact not_self h b hbw ((hb b).2 hbw)

omit h

variable (hR : WFR M)

include hR

/-- the scheme for relations given with parameters -/
lemma wfrP {α : Type} (P : (α ⊕ Fin 2 → M) → Prop) (hP : D (L := Lset) P) (p : α → M) (A : M)
    (h1 : ∀ a b c d, P (Sum.elim p ![a, b]) → P (Sum.elim p ![c, d]) → (a = c ↔ b = d) ∧ wf b)
    (h2 : ∀ x, me x A → ∃ y, P (Sum.elim p ![x, y])) :
    ∃ B, ∀ y, me y B ↔ ∃ x, me x A ∧ P (Sum.elim p ![x, y]) := by
  refine hR (fun x y => P (Sum.elim p ![x, y])) ?_ A h1 h2
  have := subst hP p
  unfold Def
  convert this using 1
  ext v
  have e : ![v 0, v 1] = v := by funext i; fin_cases i <;> rfl
  show P (Sum.elim p ![v 0, v 1]) ↔ P (Sum.elim p v)
  rw [e]

include h

lemma sepP {α : Type} (P : (α ⊕ Fin 1 → M) → Prop) (hP : D (L := Lset) P) (p : α → M) (a : M)
    (ha : wf a) : ∃ b, wf b ∧ ∀ z, me z b ↔ me z a ∧ P (Sum.elim p fun _ => z) := by
  let f : α ⊕ Fin 1 → (α ⊕ Unit) ⊕ Fin 2 := Sum.elim (fun i => Sum.inl (Sum.inl i)) fun _ => Sum.inr 0
  have hD : D (L := Lset) fun w : (α ⊕ Unit) ⊕ Fin 2 → M =>
      me (w (Sum.inr 0)) (w (Sum.inl (Sum.inr ()))) ∧
        ((P (w ∘ f) ∧ w (Sum.inr 0) = w (Sum.inr 1)) ∨
          (¬ P (w ∘ f) ∧ UP (w (Sum.inr 1)) (w (Sum.inr 0)) (w (Sum.inl (Sum.inr ()))))) :=
    D_and (D_me _ _) (D_or (D_and (D_sub hP f) (D_eqv _ _))
      (D_and (D_not (D_sub hP f)) (D_UP _ _ _)))
  have key : ∀ x y, Sum.elim (Sum.elim p fun _ : Unit => a) ![x, y] ∘ f = Sum.elim p fun _ => x := by
    intro x y
    funext i
    rcases i with i | i <;> rfl
  have hel := (wf_iff h a).1 ha
  suffices H : ∃ B, ∀ y, me y B ↔ ∃ x, me x a ∧ (fun w : (α ⊕ Unit) ⊕ Fin 2 → M =>
      me (w (Sum.inr 0)) (w (Sum.inl (Sum.inr ()))) ∧
        ((P (w ∘ f) ∧ w (Sum.inr 0) = w (Sum.inr 1)) ∨
          (¬ P (w ∘ f) ∧ UP (w (Sum.inr 1)) (w (Sum.inr 0)) (w (Sum.inl (Sum.inr ()))))))
      (Sum.elim (Sum.elim p fun _ => a) ![x, y]) by
    obtain ⟨B, hB⟩ := H
    beta_reduce at hB
    obtain ⟨c, hc⟩ := inter_ex h B a
    have hc' : ∀ z, me z c ↔ me z a ∧ P (Sum.elim p fun _ => z) := by
      intro z
      rw [hc, hB]
      constructor
      · rintro ⟨⟨x, hx, h1⟩, hz⟩
        rw [key] at h1
        obtain ⟨-, ⟨h2, h3⟩ | ⟨-, h3⟩⟩ := h1
        · have h3' : x = z := h3
          subst h3'; exact ⟨hx, h2⟩
        · exact absurd ((h3 a).2 (Or.inr rfl)) (not_two h a z ha hz)
      · rintro ⟨hz, h2⟩
        refine ⟨⟨z, hz, ?_⟩, hz⟩
        rw [key]
        exact ⟨hz, Or.inl ⟨h2, rfl⟩⟩
    exact ⟨c, (wf_iff h c).2 fun x hx => hel x ((hc' x).1 hx).1, hc'⟩
  refine wfrP hR _ hD (Sum.elim p fun _ => a) a ?_ ?_
  · intro x y x' y' h1 h2
    beta_reduce at h1 h2
    rw [key] at h1 h2
    obtain ⟨hx, h1⟩ := h1
    obtain ⟨hx', h2⟩ := h2
    have hx : me x a := hx
    have hx' : me x' a := hx'
    have big : ∀ x y x' y' : M, me x a → x = y → UP y' x' a → y ≠ y' := by
      rintro x _ x' y' hx rfl h2 rfl
      exact not_two h a x ha hx ((h2 a).2 (Or.inr rfl))
    have inj : ∀ x y x' : M, me x a → UP y x a → UP y x' a → x = x' := by
      intro x y x' hx h1 h2
      rcases (h2 x).1 ((h1 x).2 (Or.inl rfl)) with e | e
      · exact e
      · subst e; exact absurd hx (not_self h _ ha)
    rcases h1 with ⟨p1, e1⟩ | ⟨p1, e1⟩ <;> rcases h2 with ⟨p2, e2⟩ | ⟨p2, e2⟩
    · have e1 : x = y := e1
      have e2 : x' = y' := e2
      subst e1; subst e2
      exact ⟨Iff.rfl, hel _ hx⟩
    · refine ⟨⟨fun e => absurd p1 (e ▸ p2), fun e => absurd e (big x y x' y' hx e1 e2)⟩, ?_⟩
      have e1 : x = y := e1
      exact e1 ▸ hel _ hx
    · refine ⟨⟨fun e => absurd p2 (e ▸ p1), fun e => absurd e.symm (big x' y' x y hx' e2 e1)⟩, ?_⟩
      refine (wf_iff h _).2 fun z hz => ?_
      rcases (e1 z).1 hz with rfl | rfl
      · exact hel _ hx
      · exact ha
    · have e1 : UP y x a := e1
      have e2 : UP y' x' a := e2
      refine ⟨⟨fun e => ?_, fun e => ?_⟩, ?_⟩
      · subst e; exact h.ext _ _ fun z => (e1 z).trans (e2 z).symm
      · subst e; exact inj x y x' hx e1 e2
      · refine (wf_iff h _).2 fun z hz => ?_
        rcases (e1 z).1 hz with rfl | rfl
        · exact hel _ hx
        · exact ha
  · intro x hx
    by_cases hp : P (Sum.elim p fun _ => x)
    · exact ⟨x, by beta_reduce; rw [key]; exact ⟨hx, Or.inl ⟨hp, rfl⟩⟩⟩
    · obtain ⟨c, hc⟩ := pair_ex h x a
      exact ⟨c, by beta_reduce; rw [key]; exact ⟨hx, Or.inr ⟨hp, hc⟩⟩⟩

lemma replP {α : Type} (P : (α ⊕ Fin 2 → M) → Prop) (hP : D (L := Lset) P) (p : α → M) (a : M)
    (ha : wf a) (h1 : ∀ x, me x a → ∃! y, P (Sum.elim p ![x, y]))
    (h2 : ∀ x y, me x a → P (Sum.elim p ![x, y]) → wf y) :
    ∃ b, wf b ∧ ∀ y, me y b ↔ ∃ x, me x a ∧ P (Sum.elim p ![x, y]) := by
  let G : M → M → Prop := fun F y => (∃ x, me x a ∧ P (Sum.elim p ![x, y])) ∧
    ∀ x, me x F ↔ me x a ∧ P (Sum.elim p ![x, y])
  let g : α ⊕ Fin 2 → ((α ⊕ Unit) ⊕ Fin 2) ⊕ Unit :=
    Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i))) ![Sum.inr (), Sum.inl (Sum.inr 1)]
  have hD : D (L := Lset) fun w : (α ⊕ Unit) ⊕ Fin 2 → M =>
      (∃ x, me x (w (Sum.inl (Sum.inr ()))) ∧ P (Sum.elim w (fun _ => x) ∘ g)) ∧
      ∀ x, me x (w (Sum.inr 0)) ↔
        me x (w (Sum.inl (Sum.inr ()))) ∧ P (Sum.elim w (fun _ => x) ∘ g) := by
    have hg : D (L := Lset) fun w : ((α ⊕ Unit) ⊕ Fin 2) ⊕ Unit → M =>
        P (Sum.elim (w ∘ Sum.inl) (fun _ => w (Sum.inr ())) ∘ g) := by
      have := D_sub hP g
      convert this using 3 with w
      funext i
      rcases i with i | i
      · rfl
      · fin_cases i <;> rfl
    exact D_and (D_ex (D_and (D_me (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))) hg))
      (D_all (D_iff (D_me (Sum.inr ()) (Sum.inl (Sum.inr 0)))
        (D_and (D_me (Sum.inr ()) (Sum.inl (Sum.inl (Sum.inr ())))) hg)))
  have key : ∀ F y x, Sum.elim (Sum.elim (Sum.elim p fun _ : Unit => a) ![F, y]) (fun _ => x) ∘ g =
      Sum.elim p ![x, y] := by
    intro F y x
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have hG : ∀ F y, ((fun w : (α ⊕ Unit) ⊕ Fin 2 → M =>
      (∃ x, me x (w (Sum.inl (Sum.inr ()))) ∧ P (Sum.elim w (fun _ => x) ∘ g)) ∧
      ∀ x, me x (w (Sum.inr 0)) ↔
        me x (w (Sum.inl (Sum.inr ()))) ∧ P (Sum.elim w (fun _ => x) ∘ g))
      (Sum.elim (Sum.elim p fun _ => a) ![F, y])) ↔ G F y := by
    intro F y
    beta_reduce
    simp only [key]
    exact Iff.rfl
  have hfun : ∀ F y F' y', G F y → G F' y' → ((F = F' ↔ y = y') ∧ wf y) := by
    rintro F y F' y' ⟨⟨x, hx, hxy⟩, h3⟩ ⟨-, h4⟩
    refine ⟨⟨fun e => ?_, fun e => ?_⟩, h2 x y hx hxy⟩
    · subst e
      exact (h1 x hx).unique hxy ((h4 x).1 ((h3 x).2 ⟨hx, hxy⟩)).2
    · subst e
      exact h.ext _ _ fun z => (h3 z).trans (h4 z).symm
  obtain ⟨q, hq⟩ := pow_ex h a
  have hqw : wf q := (wf_iff h q).2 fun x hx => (wf_iff h x).2 fun z hz =>
    (wf_iff h a).1 ha z ((hq x).1 hx z hz)
  -- the set of fibres
  let e : ((α ⊕ Unit) ⊕ Fin 2) → ((α ⊕ Unit) ⊕ Fin 1) ⊕ Unit :=
    Sum.elim (fun i => Sum.inl (Sum.inl i)) ![Sum.inl (Sum.inr 0), Sum.inr ()]
  obtain ⟨S, hDS, hS⟩ : ∃ S : ((α ⊕ Unit) ⊕ Fin 2 → M) → Prop, D (L := Lset) S ∧
      ∀ F y, S (Sum.elim (Sum.elim p fun _ => a) ![F, y]) ↔ G F y := ⟨_, hD, hG⟩
  have hDe : D (L := Lset) fun w : (α ⊕ Unit) ⊕ Fin 1 → M =>
      ∃ y, S (Sum.elim w (fun _ => y) ∘ e) := by
    refine D_ex ?_
    have := D_sub hDS e
    convert this using 3 with w
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  have key2 : ∀ F y, Sum.elim (Sum.elim (Sum.elim p fun _ : Unit => a) fun _ : Fin 1 => F)
      (fun _ : Unit => y) ∘ e = Sum.elim (Sum.elim p fun _ => a) ![F, y] := by
    intro F y
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  obtain ⟨A, -, hA⟩ := sepP h hR _ hDe (Sum.elim p fun _ => a) q hqw
  simp only [key2, hS] at hA
  obtain ⟨B, hB⟩ := wfrP hR S hDS (Sum.elim p fun _ => a) A
    (fun F y F' y' h3 h4 => hfun F y F' y' ((hS _ _).1 h3) ((hS _ _).1 h4))
    (fun F hF => ((hA F).1 hF).2.imp fun y hy => (hS _ _).2 hy)
  simp only [hS] at hB
  refine ⟨B, (wf_iff h B).2 fun y hy => ?_, fun y => ?_⟩
  · obtain ⟨F, -, hF⟩ := (hB y).1 hy
    exact (hfun F y F y hF hF).2
  · rw [hB]
    constructor
    · rintro ⟨F, -, hF, -⟩
      exact hF
    · rintro ⟨x, hx, hxy⟩
      let k : α ⊕ Fin 2 → (α ⊕ Unit) ⊕ Fin 1 :=
        Sum.elim (fun i => Sum.inl (Sum.inl i)) ![Sum.inr 0, Sum.inl (Sum.inr ())]
      obtain ⟨F, -, hF⟩ := sepP h hR _ (D_sub hP k) (Sum.elim p fun _ => y) a ha
      have key3 : ∀ z, Sum.elim (Sum.elim p fun _ : Unit => y) (fun _ : Fin 1 => z) ∘ k =
          Sum.elim p ![z, y] := by
        intro z
        funext i
        rcases i with i | i
        · rfl
        · fin_cases i <;> rfl
      simp only [key3] at hF
      have hG' : G F y := ⟨⟨x, hx, hxy⟩, hF⟩
      exact ⟨F, (hA F).2 ⟨(hq F).2 fun z hz => ((hF z).1 hz).1, y, hG'⟩, hG'⟩

omit h hR in
lemma def_D {R : M → M → Prop} (hR : Def R) : ∃ (β : Type) (q : β → M)
    (Q : (β ⊕ Fin 2 → M) → Prop), D (L := Lset) Q ∧ ∀ x y, Q (Sum.elim q ![x, y]) ↔ R x y := by
  unfold Def at hR
  rw [Set.definable_iff_exists_formula_sum] at hR
  obtain ⟨φ, hφ⟩ := hR
  refine ⟨_, fun i => i.1, φ.Realize, ⟨φ, fun _ => Iff.rfl⟩, fun x y => ?_⟩
  have : ![x, y] ∈ {v : Fin 2 → M | R (v 0) (v 1)} ↔ R x y := Iff.rfl
  rw [← this, hφ]
  exact Iff.rfl

end Sets

end OMA.S_mo_488407

open OMA.S_mo_488407 in
theorem OMA.solution : type_of% @OMA.S_mo_488407.main := by
  intro M _ h hR
  refine ⟨wf_iff h, proper h, ?_, found h, ?_, ?_, ?_, ?_, ?_⟩
  · rintro ⟨A, R, hD, h1, h2, h3⟩
    refine proper h ?_
    obtain ⟨B, hB⟩ := hR R hD A (fun a b c d hab hcd =>
      ⟨⟨fun e => (h2 a (h1 a b hab).1).unique hab (e ▸ hcd),
        fun e => (h3 b (h1 a b hab).2).unique hab (e ▸ hcd)⟩, (h1 a b hab).2⟩)
      (fun x hx => (h2 x hx).exists)
    refine ⟨B, fun y => (hB y).trans ⟨fun ⟨x, _, hxy⟩ => (h1 x y hxy).2, fun hy => ?_⟩⟩
    obtain ⟨x, hx⟩ := (h3 y hy).exists
    exact ⟨x, (h1 x y hx).1, hx⟩
  · intro a b ha hb
    obtain ⟨c, hc⟩ := pair_ex h a b
    refine ⟨c, (wf_iff h c).2 fun x hx => ?_, hc⟩
    rcases (hc x).1 hx with rfl | rfl
    · exact ha
    · exact hb
  · intro a ha
    obtain ⟨c, hc⟩ := union_ex h a
    refine ⟨c, (wf_iff h c).2 fun x hx => ?_, hc⟩
    obtain ⟨y, hy, hxy⟩ := (hc x).1 hx
    exact (wf_iff h y).1 ((wf_iff h a).1 ha y hy) x hxy
  · intro a ha
    obtain ⟨c, hc⟩ := pow_ex h a
    exact ⟨c, (wf_iff h c).2 fun x hx => (wf_iff h x).2 fun z hz =>
      (wf_iff h a).1 ha z ((hc x).1 hx z hz), hc⟩
  · intro R hD p a ha
    obtain ⟨β, q, Q, hQ, hQR⟩ := def_D hD
    let k : β ⊕ Fin 2 → (β ⊕ Unit) ⊕ Fin 1 :=
      Sum.elim (fun i => Sum.inl (Sum.inl i)) ![Sum.inl (Sum.inr ()), Sum.inr 0]
    obtain ⟨c, hcw, hc⟩ := sepP h hR _ (D_sub hQ k) (Sum.elim q fun _ => p) a ha
    refine ⟨c, hcw, fun x => (hc x).trans (and_congr Iff.rfl ?_)⟩
    rw [← hQR]
    refine iff_of_eq (congrArg Q ?_)
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  · intro R hD a ha h1 h2
    obtain ⟨β, q, Q, hQ, hQR⟩ := def_D hD
    obtain ⟨c, hcw, hc⟩ := replP h hR Q hQ q a ha (by simpa only [hQR] using h1)
      (by simpa only [hQR] using h2)
    exact ⟨c, hcw, by simpa only [hQR] using hc⟩
