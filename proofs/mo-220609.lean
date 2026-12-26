import OMAStatements.S_mo_220609

/-!
Source: https://mathoverflow.net/questions/220609
Credit: @Kay0k1

A stratified formula is translated by replacing each x of type i by its image under the power K - i
of j; the translated formula does not mention j.
-/

namespace OMA.S_mo_220609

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
    | refine D_not ?_
    | refine D_imp ?_ ?_

lemma D_OP (z a b : α) : D (L := Lset) fun v : α → M => OP (v z) (v a) (v b) := by
  unfold OP
  repeat' first
    | exact D_me _ _
    | exact D_eqv _ _
    | exact D_UP _ _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_
    | refine D_not ?_
    | refine D_imp ?_ ?_

lemma D_PI (z a b : α) : D (L := Lset) fun v : α → M => PI (v z) (v a) (v b) := by
  unfold PI
  repeat' first
    | exact D_me _ _
    | exact D_eqv _ _
    | exact D_OP _ _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_
    | refine D_not ?_
    | refine D_imp ?_ ?_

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

/-! ### Set theory in M -/

section Sets

variable {M : Type} [Lset.Structure M] (h : Base M)

include h

lemma sepP {α : Type} (P : (α ⊕ Fin 1 → M) → Prop) (hP : D (L := Lset) P) (p : α → M) (a : M) :
    ∃ b, ∀ z, me z b ↔ me z a ∧ P (Sum.elim p fun _ => z) := by
  refine h.sep {z | P (Sum.elim p fun _ => z)} ?_ a
  have := subst hP p
  unfold Set.Definable₁
  convert this using 1
  ext v
  have e : (fun _ : Fin 1 => v 0) = v := by funext i; rw [Subsingleton.elim i 0]
  show P (Sum.elim p fun _ => v 0) ↔ P (Sum.elim p v)
  rw [e]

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

lemma OP_uniq {p p' x y : M} (h1 : OP p x y) (h2 : OP p' x y) : p = p' :=
  h.ext _ _ fun w => (h1 w).trans (h2 w).symm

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

lemma prod_ex (a b : M) : ∃ c, ∀ p, me p c ↔ ∃ x y, me x a ∧ me y b ∧ OP p x y := by
  obtain ⟨u, hu⟩ := union2 h a b
  obtain ⟨q, hq⟩ := h.pow u
  obtain ⟨r, hr⟩ := h.pow q
  obtain ⟨c, hc⟩ := sepP h (α := Fin 2) (fun v => ∃ x y, me x (v (Sum.inl 0)) ∧ me y (v (Sum.inl 1)) ∧
    OP (v (Sum.inr 0)) x y) (by
    repeat' first
      | exact D_me _ _
      | exact D_eqv _ _
      | exact D_OP _ _ _
      | refine D_ex ?_
      | refine D_all ?_
      | refine D_and ?_ ?_
      | refine D_iff ?_ ?_
      | refine D_or ?_ ?_
      | refine D_not ?_
      | refine D_imp ?_ ?_) ![a, b] r
  refine ⟨c, fun p => (hc p).trans ⟨fun h => h.2, fun h' => ⟨?_, h'⟩⟩⟩
  obtain ⟨x, y, hx, hy, hp⟩ := h'
  have hx' : me x a := hx
  have hy' : me y b := hy
  refine (hr p).2 fun z hz => (hq z).2 fun w hw => (hu w).2 ?_
  rcases (hp z).1 hz with h1 | h1
  · rcases (h1 w).1 hw with rfl | rfl <;> exact Or.inl hx'
  · rcases (h1 w).1 hw with rfl | rfl
    · exact Or.inl hx'
    · exact Or.inr hy'

lemma relset {α : Type} (P : (α ⊕ Fin 2 → M) → Prop) (hP : D (L := Lset) P) (p : α → M) (a b : M) :
    ∃ g, (∀ x y, PI g x y ↔ me x a ∧ me y b ∧ P (Sum.elim p ![x, y])) ∧
      ∀ q, me q g → ∃ x y, me x a ∧ me y b ∧ OP q x y := by
  obtain ⟨c, hc⟩ := prod_ex h a b
  have hD : D (L := Lset) fun v : α ⊕ Fin 1 → M => ∃ x y, OP (v (Sum.inr 0)) x y ∧
      P (Sum.elim (fun i => v (Sum.inl i)) ![x, y]) := by
    refine D_ex (D_ex (D_and (D_OP _ _ _) ?_))
    have := D_sub hP (Sum.elim (fun i => Sum.inl (Sum.inl (Sum.inl i)))
      ![Sum.inl (Sum.inr ()), Sum.inr ()] : α ⊕ Fin 2 → ((α ⊕ Fin 1) ⊕ Unit) ⊕ Unit)
    convert this using 3 with w
    funext i
    rcases i with i | i
    · rfl
    · fin_cases i <;> rfl
  obtain ⟨g, hg⟩ := sepP h _ hD p c
  refine ⟨g, fun x y => ⟨?_, ?_⟩, fun q hq => (hc q).1 ((hg q).1 hq).1⟩
  · rintro ⟨q, hq, hqg⟩
    obtain ⟨h1, x', y', h2, h3⟩ := (hg q).1 hqg
    obtain ⟨x'', y'', h4, h5, h6⟩ := (hc q).1 h1
    obtain ⟨rfl, rfl⟩ := OP_inj h hq h2
    obtain ⟨rfl, rfl⟩ := OP_inj h hq h6
    exact ⟨h4, h5, h3⟩
  · rintro ⟨hx, hy, hxy⟩
    obtain ⟨q, hq⟩ := OP_ex h x y
    exact ⟨q, hq, (hg q).2 ⟨(hc q).2 ⟨x, y, hx, hy, hq⟩, x, y, hq, hxy⟩⟩

end Sets

/-! ### The model -/

section Model

variable {N : Type} [Lset.Structure N]

/-- integer powers of j -/
def J (j : N ≃ N) (m : ℤ) : N ≃ N := ((j : Equiv.Perm N) ^ m : Equiv.Perm N)

lemma J_add (j : N ≃ N) (m k : ℤ) (x : N) : J j (m + k) x = J j m (J j k x) := by
  unfold J; rw [zpow_add]; rfl

lemma J_one (j : N ≃ N) (x : N) : J j 1 x = j x := by unfold J; rw [zpow_one]

lemma J_zero (j : N ≃ N) (x : N) : J j 0 x = x := by unfold J; rw [zpow_zero]; rfl

variable {j : N ≃ N} (hj : ∀ x y, me (j x) (j y) ↔ me x y)

include hj in
lemma J_me (m : ℤ) (x y : N) : me (J j m x) (J j m y) ↔ me x y := by
  induction m using Int.induction_on generalizing x y with
  | zero => rw [J_zero, J_zero]
  | succ i ih => rw [J_add, J_add, J_one, J_one, ih, hj]
  | pred i ih =>
    have e : ∀ x, J j (-(i : ℤ)) x = J j (-(i : ℤ) - 1) (j x) := by
      intro x
      rw [← J_one j x, ← J_add]; congr 2; ring
    rw [← j.apply_symm_apply x, ← j.apply_symm_apply y, ← e, ← e, ih, hj]

lemma J_inj (m : ℤ) {x y : N} : J j m x = J j m y ↔ x = y := (J j m).injective.eq_iff

lemma mod_me (j : N ≃ N) (U : N) (x y : {x : N // me x U}) : @me _ (Mod j U) x y ↔
    (me (j x.1) y.1 ∧ ∀ z, me z y.1 → me z (j U)) := Iff.rfl

/-- the values of the variables after the shift -/
def val (j : N ≃ N) (U : N) (K : ℤ) {n : ℕ} (ta : ℕ → ℤ) (tb : Fin n → ℤ)
    (v : ℕ → {x : N // me x U}) (xs : Fin n → {x : N // me x U}) : ℤ ⊕ (ℕ ⊕ Fin n) → N :=
  Sum.elim (fun m => J j m U)
    (fun s => J j (K - Sum.elim ta tb s) (Sum.elim v xs s).1)

include hj in
lemma translate (U : N) (K : ℤ) (ta : ℕ → ℤ) : ∀ {n : ℕ} (φ : Lset.BoundedFormula ℕ n)
    (tb : Fin n → ℤ), Strat ta tb φ → ∃ P : (ℤ ⊕ (ℕ ⊕ Fin n) → N) → Prop, D (L := Lset) P ∧
      ∀ v xs, @Language.BoundedFormula.Realize _ _ (Mod j U) _ _ φ v xs ↔ P (val j U K ta tb v xs) := by
  intro n φ
  induction φ with
  | falsum => exact fun tb _ => ⟨fun _ => False, ⟨⊥, fun _ => Iff.rfl⟩, fun _ _ => Iff.rfl⟩
  | equal s u =>
    intro tb h
    rcases s with s | ⟨f, _⟩
    swap
    · exact Empty.elim f
    rcases u with u | ⟨f, _⟩
    swap
    · exact Empty.elim f
    refine ⟨fun w => w (Sum.inr s) = w (Sum.inr u), D_eqv _ _, fun v xs => ?_⟩
    have h' : Sum.elim ta tb s = Sum.elim ta tb u := h
    show Sum.elim v xs s = Sum.elim v xs u ↔
      J j (K - Sum.elim ta tb s) (Sum.elim v xs s).1 = J j (K - Sum.elim ta tb u) (Sum.elim v xs u).1
    rw [h', J_inj]
    exact Subtype.ext_iff
  | rel r ts =>
    intro tb h
    cases r
    obtain ⟨s, hs⟩ : ∃ s, ts 0 = .var s := by
      rcases ts 0 with s | ⟨f, _⟩
      · exact ⟨s, rfl⟩
      · exact Empty.elim f
    obtain ⟨u, hu⟩ : ∃ s, ts 1 = .var s := by
      rcases ts 1 with s | ⟨f, _⟩
      · exact ⟨s, rfl⟩
      · exact Empty.elim f
    have h' : Sum.elim ta tb u = Sum.elim ta tb s + 1 := by
      have h2 : ty ta tb (ts 1) = ty ta tb (ts 0) + 1 := h
      rw [hs, hu] at h2
      exact h2
    refine ⟨fun w => me (w (Sum.inr s)) (w (Sum.inr u)) ∧ ∀ z, me z (w (Sum.inr u)) →
      me z (w (Sum.inl (K - Sum.elim ta tb s))), D_and (D_me _ _) (D_all (D_imp (D_me _ _)
        (D_me _ _))), fun v xs => ?_⟩
    have e : @Language.BoundedFormula.Realize _ _ (Mod j U) _ _
        (.rel (R := (MemRel.mem : Lset.Relations 2)) ts) v xs ↔
        @me _ (Mod j U) (Sum.elim v xs s) (Sum.elim v xs u) := by
      have r0 : @Language.Term.realize _ _ (Mod j U) _ (Sum.elim v xs) (ts 0) = Sum.elim v xs s := by
        rw [hs]; rfl
      have r1 : @Language.Term.realize _ _ (Mod j U) _ (Sum.elim v xs) (ts 1) = Sum.elim v xs u := by
        rw [hu]; rfl
      show @me _ (Mod j U) (@Language.Term.realize _ _ (Mod j U) _ (Sum.elim v xs) (ts 0))
        (@Language.Term.realize _ _ (Mod j U) _ (Sum.elim v xs) (ts 1)) ↔ _
      rw [r0, r1]
    refine e.trans ?_
    rw [mod_me]
    show _ ↔ me (J j (K - Sum.elim ta tb s) (Sum.elim v xs s).1)
      (J j (K - Sum.elim ta tb u) (Sum.elim v xs u).1) ∧
      ∀ z, me z (J j (K - Sum.elim ta tb u) (Sum.elim v xs u).1) →
        me z (J j (K - Sum.elim ta tb s) U)
    have e1 : ∀ x, J j (K - Sum.elim ta tb s) x = J j (K - Sum.elim ta tb u) (j x) := by
      intro x
      rw [← J_one j x, ← J_add, h']; congr 2; ring
    rw [e1, e1, J_me hj]
    refine and_congr Iff.rfl ⟨fun h z hz => ?_, fun h z hz => ?_⟩
    · obtain ⟨z, rfl⟩ := (J j (K - Sum.elim ta tb u)).surjective z
      rw [J_me hj] at hz ⊢
      exact h z hz
    · have := h (J j (K - Sum.elim ta tb u) z) ((J_me hj _ _ _).2 hz)
      rwa [J_me hj] at this
  | imp φ ψ ih1 ih2 =>
    intro tb h
    obtain ⟨P, hP, hP'⟩ := ih1 tb h.1
    obtain ⟨Q, hQ, hQ'⟩ := ih2 tb h.2
    exact ⟨_, D_imp hP hQ, fun v xs => imp_congr (hP' v xs) (hQ' v xs)⟩
  | @all n φ ih =>
    intro tb h
    obtain ⟨k, h⟩ := h
    obtain ⟨P, hP, hP'⟩ := ih _ h
    let g : ℤ ⊕ (ℕ ⊕ Fin (n + 1)) → (ℤ ⊕ (ℕ ⊕ Fin n)) ⊕ Unit := Sum.elim (fun m => Sum.inl (Sum.inl m))
      (Sum.elim (fun i => Sum.inl (Sum.inr (Sum.inl i)))
        (Fin.lastCases (Sum.inr ()) fun i => Sum.inl (Sum.inr (Sum.inr i))))
    refine ⟨fun w => ∀ x, me x (w (Sum.inl (K - k))) → P (Sum.elim w (fun _ => x) ∘ g), ?_, ?_⟩
    · refine D_all (D_imp (D_me (Sum.inr ()) (Sum.inl (Sum.inl (K - k)))) ?_)
      have := D_sub hP g
      convert this using 3 with w
      funext i
      show Sum.elim (w ∘ Sum.inl) (fun _ => w (Sum.inr ())) (g i) = w (g i)
      rcases g i with i | i <;> rfl
    · intro v xs
      have key : ∀ x : {x : N // me x U}, Sum.elim (val j U K ta tb v xs) (fun _ => J j (K - k) x.1) ∘ g =
          val j U K ta (Fin.snoc tb k : Fin (n + 1) → ℤ) v (Fin.snoc xs x : Fin (n + 1) → _) := by
        intro x
        funext i
        rcases i with i | i | i
        · rfl
        · rfl
        · refine Fin.lastCases ?_ (fun i => ?_) i
          · simp [g, val]
          · simp [g, val]
      constructor
      · intro H x hx
        obtain ⟨x, rfl⟩ := (J j (K - k)).surjective x
        have hx' : me x U := (J_me hj (K - k) x U).1 hx
        rw [key ⟨x, hx'⟩]
        exact (hP' _ _).1 (H ⟨x, hx'⟩)
      · intro H x
        have := H (J j (K - k) x.1) ((J_me hj (K - k) x.1 U).2 x.2)
        rw [key x] at this
        exact (hP' _ _).2 this

variable (h : Base N) {U : N} (hU : ∀ y, (∀ z, me z y → me z (j U)) → me y U)

include hj h hU in
lemma isNFU : @NFU {x : N // me x U} (Mod j U) := by
  refine @NFU.mk _ (Mod j U) ?_ ?_
  · rintro x y ⟨z, hz⟩ hxy
    have hx := ((mod_me j U z x).1 hz).2
    have hy := ((mod_me j U z y).1 ((hxy z).1 hz)).2
    apply Subtype.ext
    apply h.ext
    intro w
    constructor
    · intro hw
      obtain ⟨u, rfl⟩ := j.surjective w
      have hu : me u U := (hj u U).1 (hx _ hw)
      exact ((mod_me j U ⟨u, hu⟩ y).1 ((hxy ⟨u, hu⟩).1 ⟨hw, hx⟩)).1
    · intro hw
      obtain ⟨u, rfl⟩ := j.surjective w
      have hu : me u U := (hj u U).1 (hy _ hw)
      exact ((mod_me j U ⟨u, hu⟩ x).1 ((hxy ⟨u, hu⟩).2 ⟨hw, hy⟩)).1
  · intro φ ta tb hs v
    obtain ⟨P, hP, hP'⟩ := translate hj U (tb 0 + 1) ta φ tb hs
    let f : ℤ ⊕ (ℕ ⊕ Fin 1) → (ℤ ⊕ ℕ) ⊕ Fin 1 := Sum.elim (fun m => Sum.inl (Sum.inl m))
      (Sum.elim (fun i => Sum.inl (Sum.inr i)) Sum.inr)
    obtain ⟨b, hb⟩ := sepP h _ (D_sub hP f)
      (Sum.elim (fun m => J j m U) fun i => J j (tb 0 + 1 - ta i) (v i).1) (j U)
    have hbU : ∀ z, me z b → me z (j U) := fun z hz => ((hb z).1 hz).1
    refine ⟨⟨b, hU b hbU⟩, fun x => ?_⟩
    rw [mod_me, hP']
    have key : Sum.elim (Sum.elim (fun m => J j m U) fun i => J j (tb 0 + 1 - ta i) (v i).1)
        (fun _ : Fin 1 => j x.1) ∘ f = val j U (tb 0 + 1) ta tb v fun _ => x := by
      funext i
      rcases i with i | i | i
      · rfl
      · rfl
      · rw [Subsingleton.elim i 0]
        show j x.1 = J j (tb 0 + 1 - tb 0) x.1
        rw [add_sub_cancel_left, J_one]
    constructor
    · rintro ⟨h1, -⟩
      have := ((hb _).1 h1).2
      rwa [key] at this
    · intro h1
      refine ⟨(hb _).2 ⟨(hj _ _).2 x.2, ?_⟩, hbU⟩
      rw [key]; exact h1

/-! ### Pairs in the model -/

include hj in
lemma j_UP (z x y : N) : UP (j z) (j x) (j y) ↔ UP z x y := by
  constructor
  · intro H w
    rw [← hj, H, j.injective.eq_iff, j.injective.eq_iff]
  · intro H w
    obtain ⟨w, rfl⟩ := j.surjective w
    rw [hj, H, j.injective.eq_iff, j.injective.eq_iff]

include hj in
lemma j_OP (z x y : N) : OP (j z) (j x) (j y) ↔ OP z x y := by
  constructor
  · intro H w
    rw [← hj, H, j_UP hj, j_UP hj]
  · intro H w
    obtain ⟨w, rfl⟩ := j.surjective w
    rw [hj, H, j_UP hj, j_UP hj]

include hj hU in
lemma UP_mem {z x y : N} (hz : UP z x y) (hx : me x (j U)) (hy : me y (j U)) : me z U :=
  hU z fun w hw => by rcases (hz w).1 hw with rfl | rfl <;> assumption

include hj in
lemma mod_UP (z x y : {x : N // me x U}) : @UP _ (Mod j U) z x y ↔ UP z.1 (j x.1) (j y.1) := by
  constructor
  · intro H w
    have hz := ((mod_me j U x z).1 ((H x).2 (Or.inl rfl)))
    constructor
    · intro hw
      obtain ⟨u, rfl⟩ := j.surjective w
      have hu : me u U := (hj u U).1 (hz.2 _ hw)
      rcases (H ⟨u, hu⟩).1 ⟨hw, hz.2⟩ with e | e
      · exact Or.inl (by rw [← e])
      · exact Or.inr (by rw [← e])
    · rintro (rfl | rfl)
      · exact hz.1
      · exact ((mod_me j U y z).1 ((H y).2 (Or.inr rfl))).1
  · intro H w
    rw [mod_me, H, j.injective.eq_iff, j.injective.eq_iff, ← Subtype.ext_iff, ← Subtype.ext_iff]
    refine and_iff_left fun u hu => ?_
    rcases (H u).1 hu with rfl | rfl
    · exact (hj _ _).2 x.2
    · exact (hj _ _).2 y.2

include hj h hU in
lemma mod_OP (p x y : {x : N // me x U}) :
    @OP _ (Mod j U) p x y ↔ OP p.1 (j (j x.1)) (j (j y.1)) := by
  have hx := (hj _ _).2 x.2
  have hy := (hj _ _).2 y.2
  constructor
  · intro H w
    obtain ⟨s, hs⟩ := h.pair (j x.1) (j x.1)
    have hsU : me s U := UP_mem hj hU hs hx hx
    have hp := (mod_me j U ⟨s, hsU⟩ p).1 ((H ⟨s, hsU⟩).2 (Or.inl ((mod_UP hj _ _ _).2 hs)))
    obtain ⟨w, rfl⟩ := j.surjective w
    rw [j_UP hj, j_UP hj]
    constructor
    · intro hw
      have hu : me w U := (hj w U).1 (hp.2 _ hw)
      have := (H ⟨w, hu⟩).1 ⟨hw, hp.2⟩
      rwa [mod_UP hj, mod_UP hj] at this
    · intro hw
      have hu : me w U := by
        rcases hw with hw | hw
        · exact UP_mem hj hU hw hx hx
        · exact UP_mem hj hU hw hx hy
      exact ((mod_me j U ⟨w, hu⟩ p).1 ((H ⟨w, hu⟩).2 (by rwa [mod_UP hj, mod_UP hj]))).1
  · intro H w
    rw [mod_me, H, j_UP hj, j_UP hj, mod_UP hj, mod_UP hj]
    refine and_iff_left fun u hu => ?_
    obtain ⟨u, rfl⟩ := j.surjective u
    have := (H _).1 hu
    rw [j_UP hj, j_UP hj] at this
    rw [hj]
    rcases this with hw | hw
    · exact UP_mem hj hU hw hx hx
    · exact UP_mem hj hU hw hx hy

include hj h hU in
/-- a pair of elements of j U is sent by j into U -/
lemma pair_U {q x y : N} (hq : OP q x y) (hx : me x (j U)) (hy : me y (j U)) : me (j q) U := by
  refine hU _ fun w hw => ?_
  obtain ⟨w, rfl⟩ := j.surjective w
  rw [hj] at hw ⊢
  rcases (hq w).1 hw with h1 | h1
  · exact UP_mem hj hU h1 hx hx
  · exact UP_mem hj hU h1 hx hy

include hj h hU in
lemma mod_PI {f : {x : N // me x U}} (hf : ∀ z, me z f.1 → me z (j U)) (g : N) (hg : j (j g) = f.1)
    (x y : {x : N // me x U}) : @PI _ (Mod j U) f x y ↔ PI g (j x.1) (j y.1) := by
  have hx := (hj _ _).2 x.2
  have hy := (hj _ _).2 y.2
  constructor
  · rintro ⟨p, hp, hpf⟩
    rw [mod_OP hj h hU] at hp
    have hpf := ((mod_me j U _ _).1 hpf).1
    obtain ⟨q, hq⟩ := j.surjective p.1
    rw [← hq, j_OP hj] at hp
    rw [← hq, ← hg, hj, hj] at hpf
    exact ⟨q, hp, hpf⟩
  · rintro ⟨q, hq, hqg⟩
    refine ⟨⟨j q, pair_U hj h hU hq hx hy⟩, ?_, ?_⟩
    · rw [mod_OP hj h hU, j_OP hj]; exact hq
    · refine (mod_me j U _ _).2 ⟨?_, hf⟩
      show me (j (j q)) f.1
      rw [← hg, hj, hj]; exact hqg

include hj h hU in
lemma code1 (f : {x : N // me x U}) : ∃ g : N, ∀ x y : {x : N // me x U},
    @PI _ (Mod j U) f x y ↔ PI g (j x.1) (j y.1) := by
  by_cases hf : ∀ z, me z f.1 → me z (j U)
  · exact ⟨j.symm (j.symm f.1), mod_PI hj h hU hf _ (by simp)⟩
  · obtain ⟨g, hg⟩ := sepP h (α := Empty) (fun _ => False) ⟨⊥, fun _ => Iff.rfl⟩ (fun e => e.elim) U
    refine ⟨g, fun x y => ⟨fun ⟨p, _, hp⟩ => absurd ((mod_me j U _ _).1 hp).2 hf, ?_⟩⟩
    rintro ⟨p, _, hp⟩
    exact ((hg p).1 hp).2.elim

include hj h hU in
lemma code2 (g : N) : ∃ f : {x : N // me x U}, ∀ x y : {x : N // me x U},
    @PI _ (Mod j U) f x y ↔ PI g (j x.1) (j y.1) := by
  obtain ⟨g', h1, h2⟩ := relset h (α := Unit) (fun w => PI (w (Sum.inl ())) (w (Sum.inr 0))
    (w (Sum.inr 1))) (D_PI _ _ _) (fun _ => g) (j U) (j U)
  have hf : ∀ z, me z (j (j g')) → me z (j U) := by
    intro z hz
    obtain ⟨z, rfl⟩ := j.surjective z
    rw [hj] at hz ⊢
    obtain ⟨z, rfl⟩ := j.surjective z
    rw [hj] at hz
    obtain ⟨x, y, hx, hy, hq⟩ := h2 z hz
    exact pair_U hj h hU hq hx hy
  refine ⟨⟨j (j g'), hU _ hf⟩, fun x y => ?_⟩
  rw [mod_PI hj h hU hf g' rfl, h1]
  constructor
  · exact fun H => H.2.2
  · exact fun H => ⟨(hj _ _).2 x.2, (hj _ _).2 y.2, H⟩

/-! ### Cantorian and strongly Cantorian sets -/

variable {a : {x : N // me x U}} (ha : ∀ z, me z a.1 → me z (j U))

include hj h hU ha in
lemma scan : @SCantorian _ (Mod j U) a ↔ ∃ g : N, ∀ x y, me x a.1 → (PI g x y ↔ y = j x) := by
  have hmem : ∀ x : {x : N // me x U}, @me _ (Mod j U) x a ↔ me (j x.1) a.1 := fun x =>
    (mod_me j U x a).trans (and_iff_left ha)
  constructor
  · rintro ⟨f, hf⟩
    obtain ⟨g, hg⟩ := code1 hj h hU f
    obtain ⟨g', h1, -⟩ := relset h (α := Fin 2) (fun w => ∃ t, me t (w (Sum.inl 0)) ∧
      UP t (w (Sum.inr 1)) (w (Sum.inr 1)) ∧ PI (w (Sum.inl 1)) (w (Sum.inr 0)) t)
      (D_ex (D_and (D_me _ _) (D_and (D_UP _ _ _) (D_PI _ _ _)))) ![j U, g] a.1 (j a.1)
    refine ⟨g', fun x y hx => ?_⟩
    rw [h1]
    obtain ⟨z, rfl⟩ := j.surjective x
    have hz : me z U := (hj _ _).1 (ha _ hx)
    have hza := (hmem ⟨z, hz⟩).2 hx
    constructor
    · rintro ⟨-, -, t, ht, hty, hgt⟩
      obtain ⟨s, rfl⟩ := j.surjective t
      have hs : me s U := (hj _ _).1 ht
      have h2 := (hf ⟨z, hz⟩ ⟨s, hs⟩ hza).1 ((hg _ _).2 hgt)
      rw [mod_UP hj, ← j_UP hj] at h2
      have := (h2 y).1 ((hty y).2 (Or.inl rfl))
      rcases this with e | e <;> exact e
    · rintro rfl
      obtain ⟨s, hs⟩ := h.pair (j z) (j z)
      have hsU : me s U := UP_mem hj hU hs (ha _ hx) (ha _ hx)
      refine ⟨hx, (hj _ _).2 hx, j s, (hj _ _).2 hsU, (j_UP hj _ _ _).2 hs, ?_⟩
      exact (hg ⟨z, hz⟩ ⟨s, hsU⟩).1 ((hf _ _ hza).2 ((mod_UP hj _ _ _).2 hs))
  · rintro ⟨g, hg⟩
    obtain ⟨g', h1, -⟩ := relset h (α := Unit) (fun w => ∃ y, PI (w (Sum.inl ())) (w (Sum.inr 0)) y ∧
      UP (w (Sum.inr 1)) y y) (D_ex (D_and (D_PI _ _ _) (D_UP _ _ _))) (fun _ => g) (j U) (j U)
    obtain ⟨f, hf⟩ := code2 hj h hU g'
    refine ⟨f, fun x y hx => ?_⟩
    have hx := (hmem x).1 hx
    rw [hf, h1, mod_UP hj, ← j_UP hj]
    constructor
    · rintro ⟨-, -, u, hu, hyu⟩
      have := (hg _ _ hx).1 hu
      subst this
      exact hyu
    · intro H
      exact ⟨(hj _ _).2 x.2, (hj _ _).2 y.2, j (j x.1), (hg _ _ hx).2 rfl, H⟩

include hj h hU ha in
lemma can : @Cantorian _ (Mod j U) a ↔ ∃ g : N, Bij g a.1 (j a.1) := by
  have hmem : ∀ x : {x : N // me x U}, @me _ (Mod j U) x a ↔ me (j x.1) a.1 := fun x =>
    (mod_me j U x a).trans (and_iff_left ha)
  -- singletons
  have sing : ∀ x : {x : N // me x U}, ∃ s : {x : N // me x U}, UP s.1 (j x.1) (j x.1) := by
    intro x
    obtain ⟨s, hs⟩ := h.pair (j x.1) (j x.1)
    exact ⟨⟨s, UP_mem hj hU hs ((hj _ _).2 x.2) ((hj _ _).2 x.2)⟩, hs⟩
  have lft : ∀ x, me x a.1 → ∃ z : {x : N // me x U}, j z.1 = x := by
    intro x hx
    obtain ⟨z, rfl⟩ := j.surjective x
    exact ⟨⟨z, (hj _ _).1 (ha _ hx)⟩, rfl⟩
  have lft2 : ∀ y, me y (j a.1) → ∃ z : {x : N // me x U}, j (j z.1) = y ∧ me (j z.1) a.1 := by
    intro y hy
    obtain ⟨x, rfl⟩ := j.surjective y
    rw [hj] at hy
    obtain ⟨z, rfl⟩ := lft x hy
    exact ⟨z, rfl, hy⟩
  have suniq : ∀ {s : N} {x y : N}, UP s x x → UP s y y → x = y := by
    intro s x y h1 h2
    rcases (h2 x).1 ((h1 x).2 (Or.inl rfl)) with e | e <;> exact e
  constructor
  · rintro ⟨b, f, hb, hf1, hf2, hf3⟩
    obtain ⟨g, hg⟩ := code1 hj h hU f
    obtain ⟨g', h1, -⟩ := relset h (α := Fin 2) (fun w => ∃ t, me t (w (Sum.inl 0)) ∧
      UP t (w (Sum.inr 1)) (w (Sum.inr 1)) ∧ PI (w (Sum.inl 1)) (w (Sum.inr 0)) t)
      (D_ex (D_and (D_me _ _) (D_and (D_UP _ _ _) (D_PI _ _ _)))) ![j U, g] a.1 (j a.1)
    have key : ∀ z z' s : {x : N // me x U}, me (j z.1) a.1 → me (j z'.1) a.1 →
        UP s.1 (j z'.1) (j z'.1) → (PI g' (j z.1) (j (j z'.1)) ↔ @PI _ (Mod j U) f z s) := by
      intro z z' s hz hz' hs
      rw [h1, hg]
      constructor
      · rintro ⟨-, -, t, ht, h2, h3⟩
        have : t = j s.1 := UP_uniq h h2 ((j_UP hj _ _ _).2 hs)
        subst this; exact h3
      · exact fun H => ⟨hz, (hj _ _).2 hz', j s.1, (hj _ _).2 s.2, (j_UP hj _ _ _).2 hs, H⟩
    have hsb : ∀ z s : {x : N // me x U}, me (j z.1) a.1 → UP s.1 (j z.1) (j z.1) →
        @me _ (Mod j U) s b := fun z s hz hs => (hb s).2 ⟨z, (hmem z).2 hz, (mod_UP hj _ _ _).2 hs⟩
    refine ⟨g', fun u hu => ?_, fun y hy => ?_, fun u u' y y' hu hu' hy hy' h3 h4 => ?_⟩
    · obtain ⟨z, rfl⟩ := lft u hu
      obtain ⟨s, hs, hzs⟩ := hf1 z ((hmem z).2 hu)
      obtain ⟨z', hz', hs'⟩ := (hb s).1 hs
      have hz' := (hmem z').1 hz'
      rw [mod_UP hj] at hs'
      exact ⟨_, (hj _ _).2 hz', (key z z' s hu hz' hs').2 hzs⟩
    · obtain ⟨z', rfl, hz'⟩ := lft2 y hy
      obtain ⟨s, hs⟩ := sing z'
      obtain ⟨z, hz, hzs⟩ := hf2 s (hsb z' s hz' hs)
      have hz := (hmem z).1 hz
      exact ⟨_, hz, (key z z' s hz hz' hs).2 hzs⟩
    · obtain ⟨z, rfl⟩ := lft u hu
      obtain ⟨z', rfl⟩ := lft u' hu'
      obtain ⟨w, rfl, hw⟩ := lft2 y hy
      obtain ⟨w', rfl, hw'⟩ := lft2 y' hy'
      obtain ⟨s, hs⟩ := sing w
      obtain ⟨s', hs'⟩ := sing w'
      have := hf3 z z' s s' ((hmem z).2 hu) ((hmem z').2 hu') (hsb w s hw hs) (hsb w' s' hw' hs')
        ((key z w s hu hw hs).1 h3) ((key z' w' s' hu' hw' hs').1 h4)
      rw [j.injective.eq_iff, ← Subtype.ext_iff, this, j.injective.eq_iff]
      constructor
      · rintro rfl; exact suniq hs hs'
      · intro e
        rw [← e] at hs'
        exact Subtype.ext (UP_uniq h hs hs')
  · rintro ⟨g, hg1, hg2, hg3⟩
    obtain ⟨g', h1, -⟩ := relset h (α := Unit) (fun w => ∃ y, PI (w (Sum.inl ())) (w (Sum.inr 0)) y ∧
      UP (w (Sum.inr 1)) y y) (D_ex (D_and (D_PI _ _ _) (D_UP _ _ _))) (fun _ => g) (j U) (j U)
    obtain ⟨f, hf⟩ := code2 hj h hU g'
    obtain ⟨b, hb⟩ := sepP h (α := Unit) (fun w => ∃ y, me y (w (Sum.inl ())) ∧ UP (w (Sum.inr 0)) y y)
      (D_ex (D_and (D_me _ _) (D_UP _ _ _))) (fun _ => j a.1) (j U)
    have hbU : ∀ z, me z b → me z (j U) := fun z hz => ((hb z).1 hz).1
    have hb' : ∀ y : {x : N // me x U}, @me _ (Mod j U) y ⟨b, hU b hbU⟩ ↔
        ∃ x, @me _ (Mod j U) x a ∧ @UP _ (Mod j U) y x x := by
      intro y
      rw [mod_me, and_iff_left hbU]
      show me (j y.1) b ↔ _
      rw [hb]
      constructor
      · rintro ⟨-, u, hu, hyu⟩
        have hu : me u (j a.1) := hu
        obtain ⟨z, rfl, hz⟩ := lft2 u hu
        exact ⟨z, (hmem z).2 hz, (mod_UP hj _ _ _).2 ((j_UP hj _ _ _).1 hyu)⟩
      · rintro ⟨z, hz, hyz⟩
        exact ⟨(hj _ _).2 y.2, _, (hj _ _).2 ((hmem z).1 hz),
          (j_UP hj _ _ _).2 ((mod_UP hj _ _ _).1 hyz)⟩
    have key : ∀ z z' s : {x : N // me x U}, UP s.1 (j z'.1) (j z'.1) →
        (@PI _ (Mod j U) f z s ↔ PI g (j z.1) (j (j z'.1))) := by
      intro z z' s hs
      rw [hf, h1]
      constructor
      · rintro ⟨-, -, y, h2, h3⟩
        have : y = j (j z'.1) := suniq h3 ((j_UP hj _ _ _).2 hs)
        subst this; exact h2
      · exact fun H => ⟨(hj _ _).2 z.2, (hj _ _).2 s.2, _, H, (j_UP hj _ _ _).2 hs⟩
    have el : ∀ y : {x : N // me x U}, @me _ (Mod j U) y ⟨b, hU b hbU⟩ →
        ∃ x : {x : N // me x U}, me (j x.1) a.1 ∧ UP y.1 (j x.1) (j x.1) := by
      intro y hy
      obtain ⟨x, hx, hxy⟩ := (hb' y).1 hy
      exact ⟨x, (hmem x).1 hx, (mod_UP hj _ _ _).1 hxy⟩
    refine ⟨⟨b, hU b hbU⟩, f, hb', fun u hu => ?_, fun y hy => ?_,
      fun u u' y y' hu hu' hy hy' h3 h4 => ?_⟩
    · obtain ⟨y, hy, hgy⟩ := hg1 _ ((hmem u).1 hu)
      obtain ⟨z, rfl, hz⟩ := lft2 y hy
      obtain ⟨s, hs⟩ := sing z
      exact ⟨s, (hb' s).2 ⟨z, (hmem z).2 hz, (mod_UP hj _ _ _).2 hs⟩, (key u z s hs).2 hgy⟩
    · obtain ⟨z, hz, hyz⟩ := el y hy
      obtain ⟨u, hu, hgu⟩ := hg2 _ ((hj _ _).2 hz)
      obtain ⟨w, rfl⟩ := lft u hu
      exact ⟨w, (hmem w).2 hu, (key w z y hyz).2 hgu⟩
    · obtain ⟨z, hz, hyz⟩ := el y hy
      obtain ⟨z', hz', hyz'⟩ := el y' hy'
      have := hg3 _ _ _ _ ((hmem u).1 hu) ((hmem u').1 hu') ((hj _ _).2 hz) ((hj _ _).2 hz')
        ((key u z y hyz).1 h3) ((key u' z' y' hyz').1 h4)
      rw [Subtype.ext_iff, ← j.injective.eq_iff, this]
      constructor
      · intro e
        rw [← j.injective e] at hyz'
        exact Subtype.ext (UP_uniq h hyz hyz')
      · rintro rfl
        rw [suniq hyz hyz']

end Model

end OMA.S_mo_220609

open OMA.S_mo_220609 in
theorem OMA.solution : type_of% @OMA.S_mo_220609.main := by
  intro N _ h j hj U hU
  refine ⟨isNFU hj h hU, fun a ha => ⟨can hj h hU ha, scan hj h hU ha⟩, fun H a ha hc => ?_,
    fun H a hc => ?_⟩
  · have h1 := H ⟨a, hU a ha⟩ ((can hj h hU (a := ⟨a, hU a ha⟩) ha).2 hc)
    exact (scan hj h hU (a := ⟨a, hU a ha⟩) ha).1 h1
  · by_cases ha : ∀ z, me z a.1 → me z (j U)
    · exact (scan hj h hU ha).2 (H a.1 ha ((can hj h hU ha).1 hc))
    · exact ⟨a, fun x y hx => absurd ((mod_me j U x a).1 hx).2 ha⟩
