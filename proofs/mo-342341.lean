import OMAStatements.S_mo_342341

/-!
Source: https://mathoverflow.net/questions/342341
Credit: @Kay0k1

A relation on M is well-founded iff each nonempty countable set, an element of M, has a minimal
element.  So being a well-order is first-order, and all well-orders of a family can be added up.
-/

namespace OMA.S_mo_342341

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



section Main

variable {M : Set ZFSet.{0}} {L : FirstOrder.Language.{0, 0}} [L.Structure M] (E : L.Relations 2)

def me (x y : M) : Prop := Language.Structure.RelMap E ![x, y]

def UP (z x y : M) : Prop := ∀ w, me E w z ↔ w = x ∨ w = y

def OP (p x y : M) : Prop := ∀ z, me E z p ↔ UP E z x x ∨ UP E z x y

def Emp (z : M) : Prop := ∀ w, ¬ me E w z

def Str (σ : L.Formula (Fin 3)) (p x y : M) : Prop := Fam σ p x y ∧ x ≠ y

/-- first-order form of: the relation given by p is a well-order -/
def WO (σ : L.Formula (Fin 3)) (p : M) : Prop :=
  (∀ x y, Fam σ p x x → Fam σ p y y → (Str σ p x y ∨ x = y ∨ Str σ p y x)) ∧
  (∀ x y z, Fam σ p x x → Fam σ p y y → Fam σ p z z → Str σ p x y → Str σ p y z → Str σ p x z) ∧
  ∀ c, (∃ x, me E x c) → (∀ x, me E x c → Fam σ p x x) →
    ∃ x, me E x c ∧ ∀ y, me E y c → ¬ Str σ p y x

/-- the sum of all well-orders of the family, with a top element -/
def Sum' (σ : L.Formula (Fin 3)) (w : L.Formula (Fin 2)) (z z' : M) : Prop :=
  (Emp E z' ∧ (Emp E z ∨ ∃ p x, OP E z p x ∧ WO E σ p ∧ Fam σ p x x)) ∨
  ∃ p x p' x', OP E z p x ∧ OP E z' p' x' ∧ WO E σ p ∧ WO E σ p' ∧ Fam σ p x x ∧ Fam σ p' x' x' ∧
    (Rel w p p' ∨ (p = p' ∧ Fam σ p x x'))

section Def

variable {α : Type} (σ : L.Formula (Fin 3)) (w : L.Formula (Fin 2))

lemma D_me (a b : α) : D (L := L) fun v : α → M => me E (v a) (v b) :=
  D_rel2 (L := L) E (T_var a) (T_var b)

lemma D_eqv (a b : α) : D (L := L) fun v : α → M => v a = v b := D_eq (T_var a) (T_var b)

lemma D_Fam (a b c : α) : D (L := L) fun v : α → M => Fam σ (v a) (v b) (v c) := by
  refine ⟨σ.relabel ![a, b, c], fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  unfold Fam
  refine iff_of_eq (congrArg _ ?_)
  funext i; fin_cases i <;> rfl

lemma D_Rel (a b : α) : D (L := L) fun v : α → M => Rel w (v a) (v b) := by
  refine ⟨w.relabel ![a, b], fun v => ?_⟩
  rw [Language.Formula.realize_relabel]
  unfold Rel
  refine iff_of_eq (congrArg _ ?_)
  funext i; fin_cases i <;> rfl

lemma D_UP (z a b : α) : D (L := L) fun v : α → M => UP E (v z) (v a) (v b) := by
  unfold UP
  repeat' first
    | exact D_me _ _ _
    | exact D_eqv _ _
    | refine D_all ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_

lemma D_OP (z a b : α) : D (L := L) fun v : α → M => OP E (v z) (v a) (v b) := by
  unfold OP
  repeat' first
    | exact D_me _ _ _
    | exact D_UP _ _ _ _
    | refine D_all ?_
    | refine D_iff ?_ ?_
    | refine D_or ?_ ?_

lemma D_Emp (z : α) : D (L := L) fun v : α → M => Emp E (v z) := by
  unfold Emp
  exact D_all (D_not (D_me _ _ _))

lemma D_Str (a b c : α) : D (L := L) fun v : α → M => Str σ (v a) (v b) (v c) :=
  D_and (D_Fam _ _ _ _) (D_not (D_eqv _ _))

lemma D_WO (a : α) : D (L := L) fun v : α → M => WO E σ (v a) := by
  unfold WO
  repeat' first
    | exact D_me _ _ _
    | exact D_eqv _ _
    | exact D_Fam _ _ _ _
    | exact D_Str _ _ _ _
    | refine D_ex ?_
    | refine D_all ?_
    | refine D_and ?_ ?_
    | refine D_or ?_ ?_
    | refine D_not ?_
    | refine D_imp ?_ ?_

lemma D_Sum (a b : α) : D (L := L) fun v : α → M => Sum' E σ w (v a) (v b) := by
  unfold Sum'
  repeat' first
    | exact D_eqv _ _
    | exact D_Fam _ _ _ _
    | exact D_Rel _ _ _
    | exact D_OP _ _ _ _
    | exact D_Emp _ _
    | exact D_WO _ _ _
    | refine D_ex ?_
    | refine D_and ?_ ?_
    | refine D_or ?_ ?_

end Def

variable (hne : M.Nonempty) (htr : ∀ x ∈ M, ∀ y ∈ x, y ∈ M)
  (hcl : ∀ f : ℕ → ZFSet.{0}, (∀ n, f n ∈ M) → ∃ c ∈ M, ∀ z, z ∈ c ↔ ∃ n, z = f n)
  (hE : ∀ x y : M, Language.Structure.RelMap E ![x, y] ↔ x.1 ∈ y.1)

include htr hE in
lemma ext' {x y : M} (h : ∀ z, me E z x ↔ me E z y) : x = y := by
  apply Subtype.ext
  apply ZFSet.ext
  intro z
  constructor
  · intro hz
    exact (hE ⟨z, htr _ x.2 _ hz⟩ y).1 ((h _).1 ((hE _ _).2 hz))
  · intro hz
    exact (hE ⟨z, htr _ y.2 _ hz⟩ x).1 ((h _).2 ((hE _ _).2 hz))

include hcl hE in
lemma range_ex (f : ℕ → M) : ∃ c : M, ∀ z, me E z c ↔ ∃ n, z = f n := by
  obtain ⟨c, hc, h⟩ := hcl (fun n => (f n).1) fun n => (f n).2
  refine ⟨⟨c, hc⟩, fun z => (hE _ _).trans ((h _).trans ?_)⟩
  exact exists_congr fun n => Subtype.ext_iff.symm

include hcl hE in
lemma UP_ex (x y : M) : ∃ z, UP E z x y := by
  obtain ⟨c, hc⟩ := range_ex E hcl hE fun n => if n = 0 then x else y
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨n, rfl⟩
    by_cases h : n = 0 <;> simp [h]
  · rintro (rfl | rfl)
    · exact ⟨0, by simp⟩
    · exact ⟨1, by simp⟩

include htr hcl hE in
lemma OP_ex (x y : M) : ∃ p, OP E p x y := by
  obtain ⟨s, hs⟩ := UP_ex E hcl hE x x
  obtain ⟨t, ht⟩ := UP_ex E hcl hE x y
  obtain ⟨p, hp⟩ := UP_ex E hcl hE s t
  refine ⟨p, fun z => (hp z).trans ?_⟩
  constructor
  · rintro (rfl | rfl)
    · exact Or.inl hs
    · exact Or.inr ht
  · rintro (h1 | h1)
    · exact Or.inl (ext' E htr hE fun w => (h1 w).trans (hs w).symm)
    · exact Or.inr (ext' E htr hE fun w => (h1 w).trans (ht w).symm)

include hcl hE in
lemma OP_inj {p x y x' y' : M} (h1 : OP E p x y) (h2 : OP E p x' y') : x = x' ∧ y = y' := by
  obtain ⟨s, hs⟩ := UP_ex E hcl hE x x
  obtain ⟨t, ht⟩ := UP_ex E hcl hE x y
  obtain ⟨t', ht'⟩ := UP_ex E hcl hE x' y'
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

include hcl hE in
lemma OP_not_emp {p x y : M} (h1 : OP E p x y) : ¬ Emp E p := by
  obtain ⟨s, hs⟩ := UP_ex E hcl hE x x
  exact fun h => h s ((h1 s).2 (Or.inl hs))

include hne hE in
lemma emp_ex : ∃ z : M, Emp E z := by
  obtain ⟨x, hx, h⟩ := ZFSet.mem_wf.has_min M hne
  exact ⟨⟨x, hx⟩, fun w hw => h w.1 w.2 ((hE _ _).1 hw)⟩

include hcl hE in
/-- the first-order form is correct -/
lemma WO_iff (σ : L.Formula (Fin 3)) (p : M) : WO E σ p ↔
    IsWellOrder {x // Fam σ p x x} (fun a b => Fam σ p a.1 b.1 ∧ a ≠ b) := by
  constructor
  · rintro ⟨h1, h2, h3⟩
    have hwf : WellFounded (fun a b : {x // Fam σ p x x} => Fam σ p a.1 b.1 ∧ a ≠ b) := by
      rw [wellFounded_iff_isEmpty_descending_chain]
      refine ⟨fun ⟨f, hf⟩ => ?_⟩
      obtain ⟨c, hc⟩ := range_ex E hcl hE fun n => (f n).1
      obtain ⟨x, hx, hm⟩ := h3 c ⟨(f 0).1, (hc _).2 ⟨0, rfl⟩⟩ (by
        intro x hx
        obtain ⟨n, rfl⟩ := (hc x).1 hx
        exact (f n).2)
      obtain ⟨n, rfl⟩ := (hc x).1 hx
      exact hm _ ((hc _).2 ⟨n + 1, rfl⟩) ⟨(hf n).1, fun h => (hf n).2 (Subtype.ext h)⟩
    exact {
      wf := hwf
      trichotomous := by
        intro a b hab hba
        rcases h1 a.1 b.1 a.2 b.2 with h | h | h
        · exact absurd ⟨h.1, fun e => h.2 (congrArg Subtype.val e)⟩ hab
        · exact Subtype.ext h
        · exact absurd ⟨h.1, fun e => h.2 (congrArg Subtype.val e)⟩ hba }
  · intro h
    have str : ∀ a b : {x // Fam σ p x x}, Str σ p a.1 b.1 ↔ (Fam σ p a.1 b.1 ∧ a ≠ b) :=
      fun a b => and_congr Iff.rfl (not_congr Subtype.ext_iff.symm)
    refine ⟨fun x y hx hy => ?_, fun x y z hx hy hz h1 h2 => ?_, fun c hc hs => ?_⟩
    · rcases trichotomous_of (fun a b : {x // Fam σ p x x} => Fam σ p a.1 b.1 ∧ a ≠ b)
        ⟨x, hx⟩ ⟨y, hy⟩ with h | h | h
      · exact Or.inl ((str _ _).2 h)
      · exact Or.inr (Or.inl (congrArg Subtype.val h))
      · exact Or.inr (Or.inr ((str _ _).2 h))
    · exact (str ⟨x, hx⟩ ⟨z, hz⟩).2 (trans_of
        (fun a b : {x // Fam σ p x x} => Fam σ p a.1 b.1 ∧ a ≠ b)
        ((str ⟨x, hx⟩ ⟨y, hy⟩).1 h1) ((str ⟨y, hy⟩ ⟨z, hz⟩).1 h2))
    · obtain ⟨x, hx⟩ := hc
      obtain ⟨m, hm, hmin⟩ := h.wf.has_min {a : {x // Fam σ p x x} | me E a.1 c}
        ⟨⟨x, hs x hx⟩, hx⟩
      exact ⟨m.1, hm, fun y hy hyx => hmin ⟨y, hs y hy⟩ hy ((str ⟨y, hs y hy⟩ m).1 hyx)⟩

/-- in a well-order, an embedding of a well-order below one point gives a shorter type -/
lemma type_lt_of_below {X Y : Type 1} (r : X → X → Prop) (s : Y → Y → Prop) [IsWellOrder X r]
    [IsWellOrder Y s] (f : X → Y) (hf : ∀ a b, r a b → s (f a) (f b)) (t : Y) (ht : ∀ a, s (f a) t) :
    Ordinal.type r < Ordinal.type s := by
  by_contra hc
  obtain ⟨g⟩ := Ordinal.type_le_iff.1 (not_lt.1 hc)
  have key : ∀ a, ¬ s (f (g a)) a := by
    intro a
    induction a using (IsWellFounded.wf (r := s)).induction with
    | _ a ih => exact fun h => ih _ h (hf _ _ (g.map_rel_iff.2 h))
  exact key t (ht _)

include hne htr hcl hE in
lemma sum_type (σ : L.Formula (Fin 3)) (w : L.Formula (Fin 2)) (hw : IsWellOrder M (Rel w)) :
    ∃ o, HasType (X := M) (Sum' E σ w) o ∧ ∀ (p : M) (o' : Ordinal.{1}), HasType (Fam σ p) o' → o' < o := by
  classical
  -- coordinates
  let fst : M → M := fun z => if h : ∃ p x, OP E z p x then h.choose else z
  let snd : M → M := fun z => if h : ∃ p x, OP E z p x then h.choose_spec.choose else z
  have hfst : ∀ z p x : M, OP E z p x → fst z = p ∧ snd z = x := by
    intro z p x h
    have h' : ∃ p x, OP E z p x := ⟨p, x, h⟩
    have e1 : fst z = h'.choose := dif_pos h'
    have e2 : snd z = h'.choose_spec.choose := dif_pos h'
    rw [e1, e2]
    exact OP_inj E hcl hE h'.choose_spec.choose_spec h
  have rk : ∀ p : M, ∃ rk : M → Ordinal.{1}, WO E σ p → ∀ x y, Fam σ p x x → Fam σ p y y →
      Str σ p x y → rk x < rk y := by
    intro p
    by_cases h : WO E σ p
    · have := (WO_iff E hcl hE σ p).1 h
      refine ⟨fun x => if hx : Fam σ p x x then
        Ordinal.typein (fun a b : {x // Fam σ p x x} => Fam σ p a.1 b.1 ∧ a ≠ b) ⟨x, hx⟩ else 0, ?_⟩
      intro _ x y hx hy hxy
      simp only [hx, hy, dif_pos]
      exact (Ordinal.typein_lt_typein _).2 ⟨hxy.1, fun e => hxy.2 (congrArg Subtype.val e)⟩
    · exact ⟨fun _ => 0, fun h' => absurd h' h⟩
  choose rk hrk using rk
  let r : {z : M // Sum' E σ w z z} → {z : M // Sum' E σ w z z} → Prop :=
    fun a b => Sum' E σ w a.1 b.1 ∧ a ≠ b
  have wirr : ∀ p : M, ¬ Rel w p p := fun p => irrefl_of (Rel (M := M) w) p
  have hdom : ∀ z : M, Sum' E σ w z z → Emp E z ∨ ∃ p x, OP E z p x ∧ WO E σ p ∧ Fam σ p x x := by
    rintro z (⟨h, -⟩ | ⟨p, x, p', x', h1, h2, h3, h4, h5, h6, -⟩)
    · exact Or.inl h
    · exact Or.inr ⟨p, x, h1, h3, h5⟩
  have hcode : ∀ {z z' p x p' x' : M}, OP E z p x → OP E z' p' x' → (p = p' ∧ x = x') → z = z' := by
    rintro z z' p x _ _ h1 h2 ⟨rfl, rfl⟩
    exact ext' E htr hE fun u => (h1 u).trans (h2 u).symm
  have empeq : ∀ {z z' : M}, Emp E z → Emp E z' → z = z' := fun h1 h2 =>
    ext' E htr hE fun u => ⟨fun h => absurd h (h1 u), fun h => absurd h (h2 u)⟩
  -- well-foundedness
  have hwf : WellFounded r := by
    let lx := Prod.Lex (fun a b : ℕ => a < b) (Prod.Lex (Rel (M := M) w)
      (fun a b : Ordinal.{1} => a < b))
    have hl : WellFounded lx := WellFounded.prod_lex wellFounded_lt
      (WellFounded.prod_lex hw.wf wellFounded_lt)
    let g : {z : M // Sum' E σ w z z} → ℕ × M × Ordinal.{1} := fun z =>
      (if Emp E z.1 then 1 else 0, fst z.1, rk (fst z.1) (snd z.1))
    refine Subrelation.wf (r := InvImage lx g) ?_ (InvImage.wf g hl)
    rintro ⟨a, ha⟩ ⟨b, hb⟩ ⟨hab, hne'⟩
    have hne'' : a ≠ b := fun h => hne' (Subtype.ext h)
    show lx (g ⟨a, ha⟩) (g ⟨b, hb⟩)
    rcases hab with ⟨h, h' | ⟨p, x, h1, -⟩⟩ | ⟨p, x, p', x', h1, h2, h3, h4, h5, h6, h7⟩
    · exact absurd (empeq h' h) hne''
    · apply Prod.Lex.left
      simp [h, OP_not_emp E hcl hE h1]
    · have e : g ⟨a, ha⟩ = (0, p, rk p x) := by
        simp only [g, if_neg (OP_not_emp E hcl hE h1), (hfst _ _ _ h1).1, (hfst _ _ _ h1).2]
      have e' : g ⟨b, hb⟩ = (0, p', rk p' x') := by
        simp only [g, if_neg (OP_not_emp E hcl hE h2), (hfst _ _ _ h2).1, (hfst _ _ _ h2).2]
      rw [e, e']
      apply Prod.Lex.right
      rcases h7 with h7 | ⟨rfl, h7⟩
      · exact Prod.Lex.left _ _ h7
      · exact Prod.Lex.right _ (hrk p h3 x x' h5 h6 ⟨h7, fun e => hne'' (hcode h1 h2 ⟨rfl, e⟩)⟩)
  have htri : ∀ a b, r a b ∨ a = b ∨ r b a := by
    rintro ⟨a, ha⟩ ⟨b, hb⟩
    by_cases hab : a = b
    · exact Or.inr (Or.inl (Subtype.ext hab))
    have n1 : (⟨a, ha⟩ : {z : M // Sum' E σ w z z}) ≠ ⟨b, hb⟩ := fun e => hab (congrArg Subtype.val e)
    rcases hdom b hb with hb' | ⟨p', x', h1', h2', h3'⟩
    · exact Or.inl ⟨Or.inl ⟨hb', hdom a ha⟩, n1⟩
    rcases hdom a ha with ha' | ⟨p, x, h1, h2, h3⟩
    · exact Or.inr (Or.inr ⟨Or.inl ⟨ha', hdom b hb⟩, n1.symm⟩)
    rcases trichotomous_of (Rel (M := M) w) p p' with h | rfl | h
    · exact Or.inl ⟨Or.inr ⟨p, x, p', x', h1, h1', h2, h2', h3, h3', Or.inl h⟩, n1⟩
    · rcases h2.1 x x' h3 h3' with h | h | h
      · exact Or.inl ⟨Or.inr ⟨p, x, p, x', h1, h1', h2, h2', h3, h3', Or.inr ⟨rfl, h.1⟩⟩, n1⟩
      · exact absurd (hcode h1 h1' ⟨rfl, h⟩) hab
      · exact Or.inr (Or.inr
          ⟨Or.inr ⟨p, x', p, x, h1', h1, h2', h2, h3', h3, Or.inr ⟨rfl, h.1⟩⟩, n1.symm⟩)
    · exact Or.inr (Or.inr
        ⟨Or.inr ⟨p', x', p, x, h1', h1, h2', h2, h3', h3, Or.inl h⟩, n1.symm⟩)
  have inst : IsWellOrder _ r := {
    wf := hwf
    trichotomous := by
      intro a b hab hba
      rcases htri a b with h | h | h
      · exact absurd h hab
      · exact h
      · exact absurd h hba }
  refine ⟨@Ordinal.type _ r inst, ⟨inst, rfl⟩, ?_⟩
  rintro p _ ⟨hp, rfl⟩
  have hWO := (WO_iff E hcl hE σ p).2 hp
  obtain ⟨e, he⟩ := emp_ex E hne hE
  have hpair : ∀ x : {x // Fam σ p x x}, ∃ z, OP E z p x.1 := fun x => OP_ex E htr hcl hE p x.1
  choose c hc using hpair
  have hcd : ∀ x, Sum' E σ w (c x) (c x) := fun x =>
    Or.inr ⟨p, x.1, p, x.1, hc x, hc x, hWO, hWO, x.2, x.2, Or.inr ⟨rfl, x.2⟩⟩
  refine type_lt_of_below _ r (fun x => ⟨c x, hcd x⟩) ?_ ⟨e, Or.inl ⟨he, Or.inl he⟩⟩ ?_
  · rintro a b ⟨hab, hne'⟩
    refine ⟨Or.inr ⟨p, a.1, p, b.1, hc a, hc b, hWO, hWO, a.2, b.2, Or.inr ⟨rfl, hab⟩⟩, fun h => ?_⟩
    have h' : c a = c b := congrArg Subtype.val h
    have := hc a
    rw [h'] at this
    exact hne' (Subtype.ext (OP_inj E hcl hE this (hc b)).2)
  · intro a
    refine ⟨Or.inl ⟨he, Or.inr ⟨p, a.1, hc a, hWO, a.2⟩⟩, fun h => ?_⟩
    have h' : c a = e := congrArg Subtype.val h
    exact OP_not_emp E hcl hE (hc a) (h' ▸ he)

include hne htr hcl hE in
lemma part1 (w : L.Formula (Fin 2)) (hw : IsWellOrder M (Rel w)) (σ : L.Formula (Fin 3)) :
    ∃ (ψ : L.Formula (Fin 2)) (o : Ordinal.{1}), HasType (Rel (M := M) ψ) o ∧
      ∀ (p : M) (o' : Ordinal.{1}), HasType (Fam σ p) o' → o' < o := by
  obtain ⟨o, ho, h⟩ := sum_type E hne htr hcl hE σ w hw
  obtain ⟨ψ, hψ⟩ := D_Sum (M := M) E σ w (0 : Fin 2) 1
  have : Rel (M := M) ψ = Sum' E σ w := by
    funext x y
    exact propext (hψ ![x, y])
  exact ⟨ψ, o, this ▸ ho, h⟩

end Main

end OMA.S_mo_342341

open OMA.S_mo_342341 FirstOrder in
theorem OMA.solution : type_of% @OMA.S_mo_342341.main := by
  intro M hne htr hcl L _ E hE w hw
  have P := part1 E hne htr hcl hE w hw
  refine ⟨P, fun hL => ?_⟩
  have hcount : Countable (L.Formula (Fin 3)) := by
    have h1 := Language.BoundedFormula.card_le (L := L) (α := Fin 3)
    have h2 : L.card ≤ Cardinal.aleph0 := Cardinal.mk_le_aleph0_iff.2 hL
    have h3 : Cardinal.mk (Σ n, L.BoundedFormula (Fin 3) n) ≤ Cardinal.aleph0 := by
      refine h1.trans (max_le le_rfl ?_)
      refine Cardinal.add_le_aleph0.2 ⟨?_, ?_⟩
      · simp
      · simpa using h2
    have h4 := Cardinal.mk_le_aleph0_iff.1 h3
    exact Function.Injective.countable (f := fun φ : L.Formula (Fin 3) =>
      (⟨0, φ⟩ : Σ n, L.BoundedFormula (Fin 3) n)) (by intro a b h; simpa using h)
  have : Nonempty (L.Formula (Fin 3)) := ⟨⊥⟩
  obtain ⟨e, he⟩ := exists_surjective_nat (L.Formula (Fin 3))
  choose ψ o ho hlt using fun n => P (e n)
  have up : ∀ n, ∃ m, o n < o m := by
    intro n
    obtain ⟨m, hm⟩ := he ((ψ n).relabel ![1, 2])
    obtain ⟨z, hz⟩ := hne
    refine ⟨m, hlt m ⟨z, hz⟩ (o n) ?_⟩
    have : Fam (e m) (⟨z, hz⟩ : M) = OMA.S_mo_342341.Rel (ψ n) := by
      funext x y
      unfold Fam OMA.S_mo_342341.Rel
      rw [hm, Language.Formula.realize_relabel]
      refine congrArg _ ?_
      funext i; fin_cases i <;> rfl
    rw [this]; exact ho n
  have up2 : ∀ n k, ∃ m, o n < o m ∧ o k < o m := by
    intro n k
    rcases le_total (o n) (o k) with h | h
    · obtain ⟨m, hm⟩ := up k; exact ⟨m, h.trans_lt hm, hm⟩
    · obtain ⟨m, hm⟩ := up n; exact ⟨m, hm, h.trans_lt hm⟩
  choose nx h1 h2 using up2
  let g : ℕ → ℕ := fun n => Nat.rec 0 (fun k a => nx a k) n
  have hg : ∀ n, g (n + 1) = nx (g n) n := fun n => rfl
  refine ⟨fun n => o (g n), strictMono_nat_of_lt_succ fun n => ?_, fun n => ⟨ψ (g n), ho _⟩, ?_⟩
  · show o (g n) < o (g (n + 1))
    rw [hg]; exact h1 _ _
  · intro σ p o' h
    obtain ⟨n, rfl⟩ := he σ
    refine ⟨n + 1, (hlt n p o' h).trans ?_⟩
    show o n < o (g (n + 1))
    rw [hg]; exact h2 _ _
