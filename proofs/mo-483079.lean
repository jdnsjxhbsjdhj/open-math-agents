import OMAStatements.S_mo_483079

open OMA.S_mo_483079
open FirstOrder FirstOrder.Language

namespace ZFKit

variable {M : Type} [SetLanguage.Structure M]

/-! ### 1. Definability with parameters -/

/-- `P` is first-order definable with parameters from `M`. -/
class Def {α : Type} (P : (α → M) → Prop) : Prop where
  out : ∃ φ : SetLanguage.Formula (M ⊕ α), ∀ v : α → M, φ.Realize (Sum.elim id v) ↔ P v

/-- `t` is a variable or a parameter. -/
class Tm {α : Type} (t : (α → M) → M) : Prop where
  out : ∃ s : M ⊕ α, ∀ v : α → M, Sum.elim id v s = t v

instance Tm.var {α : Type} (i : α) : Tm (fun v : α → M => v i) := ⟨⟨Sum.inr i, fun _ => rfl⟩⟩

instance Tm.const {α : Type} (a : M) : Tm (fun _ : α → M => a) := ⟨⟨Sum.inl a, fun _ => rfl⟩⟩

theorem Def.congr {α : Type} {P Q : (α → M) → Prop} (h : Def P) (e : ∀ v, P v ↔ Q v) : Def Q := by
  obtain ⟨φ, hφ⟩ := h.out
  exact ⟨⟨φ, fun v => (hφ v).trans (e v)⟩⟩

/-- The membership symbol. -/
def memR : SetLanguage.Relations 2 := ⟨rfl⟩

instance Def.memI {α : Type} {s t : (α → M) → M} [hs : Tm s] [ht : Tm t] :
    Def (fun v => mem (s v) (t v)) := by
  obtain ⟨a, ha⟩ := hs.out
  obtain ⟨b, hb⟩ := ht.out
  refine ⟨⟨Relations.formula₂ memR (Term.var a) (Term.var b), fun v => ?_⟩⟩
  rw [Formula.realize_rel₂, ← ha v, ← hb v]
  exact Iff.rfl

instance Def.eq {α : Type} {s t : (α → M) → M} [hs : Tm s] [ht : Tm t] :
    Def (fun v => s v = t v) := by
  obtain ⟨a, ha⟩ := hs.out
  obtain ⟨b, hb⟩ := ht.out
  refine ⟨⟨Term.equal (L := SetLanguage) (Term.var a) (Term.var b), fun v => ?_⟩⟩
  rw [Formula.realize_equal, ← ha v, ← hb v]
  exact Iff.rfl

instance Def.false {α : Type} : Def (fun _ : α → M => False) := ⟨⟨⊥, fun _ => Iff.rfl⟩⟩

instance Def.imp {α : Type} {P Q : (α → M) → Prop} [hP : Def P] [hQ : Def Q] :
    Def (fun v => P v → Q v) := by
  obtain ⟨φ, hφ⟩ := hP.out
  obtain ⟨ψ, hψ⟩ := hQ.out
  refine ⟨⟨φ.imp ψ, fun v => ?_⟩⟩
  rw [Formula.realize_imp, hφ, hψ]

instance Def.not {α : Type} {P : (α → M) → Prop} [hP : Def P] : Def (fun v => ¬ P v) :=
  Def.imp (P := P) (Q := fun _ => False)

instance Def.and {α : Type} {P Q : (α → M) → Prop} [hP : Def P] [hQ : Def Q] :
    Def (fun v => P v ∧ Q v) := by
  have h : Def (fun v => ¬ (P v → ¬ Q v)) := inferInstance
  exact h.congr fun v => by classical exact Classical.not_imp.trans (and_congr_right fun _ => not_not)

instance Def.or {α : Type} {P Q : (α → M) → Prop} [hP : Def P] [hQ : Def Q] :
    Def (fun v => P v ∨ Q v) := by
  have h : Def (fun v => (¬ P v → Q v)) := inferInstance
  exact h.congr fun v => by classical exact or_iff_not_imp_left.symm

instance Def.iff {α : Type} {P Q : (α → M) → Prop} [hP : Def P] [hQ : Def Q] :
    Def (fun v => (P v ↔ Q v)) := by
  have h : Def (fun v => (P v → Q v) ∧ (Q v → P v)) := inferInstance
  exact h.congr fun v => ⟨fun h => ⟨h.1, h.2⟩, fun h => ⟨h.1, h.2⟩⟩

instance Def.all {α : Type} {P : (α → M) → M → Prop}
    [h : Def (fun w : Option α → M => P (fun i => w (some i)) (w none))] :
    Def (fun v => ∀ x, P v x) := by
  obtain ⟨φ, hφ⟩ := h.out
  let g : M ⊕ Option α → (M ⊕ α) ⊕ Unit :=
    Sum.elim (fun m => .inl (.inl m)) (fun o => o.elim (.inr ()) (fun a => .inl (.inr a)))
  have key : ∀ (v : α → M) (x : M), (Sum.elim (Sum.elim id v) (fun _ : Unit => x)) ∘ g =
      Sum.elim id (fun o : Option α => o.elim x v) := by
    intro v x
    funext s
    rcases s with m | _ | a <;> rfl
  refine ⟨⟨(φ.relabel g).iAlls Unit, fun v => ?_⟩⟩
  rw [Formula.realize_iAlls]
  constructor
  · intro H x
    have h1 := Formula.realize_relabel.1 (H (fun _ => x))
    have h2 : φ.Realize (Sum.elim id (fun o : Option α => o.elim x v)) := by
      rw [← key]; exact h1
    exact (hφ _).1 h2
  · intro H i
    refine Formula.realize_relabel.2 ?_
    have h2 := (hφ (fun o : Option α => o.elim (i ()) v)).2 (H (i ()))
    rw [← key] at h2
    exact h2

instance Def.ex {α : Type} {P : (α → M) → M → Prop}
    [h : Def (fun w : Option α → M => P (fun i => w (some i)) (w none))] :
    Def (fun v => ∃ x, P v x) := by
  have h : Def (fun v => ¬ ∀ x, ¬ P v x) := inferInstance
  exact h.congr fun v => by classical exact not_forall_not

instance Def.exUnique {α : Type} {P : (α → M) → M → Prop}
    [h : Def (fun v => ∃ x, P v x ∧ ∀ y, P v y → y = x)] :
    Def (fun v => ∃! x, P v x) := h

/-- Reindexing, with parameters allowed. -/
theorem Def.subst {α β : Type} {P : (β → M) → Prop} (h : Def P) (s : β → M ⊕ α) :
    Def (fun v : α → M => P (fun b => Sum.elim id v (s b))) := by
  obtain ⟨φ, hφ⟩ := h.out
  refine ⟨⟨φ.relabel (Sum.elim Sum.inl s), fun v => ?_⟩⟩
  rw [Formula.realize_relabel, ← hφ]
  have : (Sum.elim id v ∘ Sum.elim Sum.inl s : M ⊕ β → M) =
      Sum.elim id (fun b => Sum.elim id v (s b)) := by
    funext x; rcases x with m | b <;> rfl
  rw [this]

theorem Def.reindex {α β : Type} {P : (β → M) → Prop} (h : Def P) (s : β → α) :
    Def (fun v : α → M => P (fun b => v (s b))) := h.subst (fun b => Sum.inr (s b))

/-- Substituting terms into a definable unary relation. -/
theorem Def.rel1 {R : M → Prop} (h : Def (fun w : Unit → M => R (w ()))) {α : Type}
    {s : (α → M) → M} [hs : Tm s] : Def (fun v => R (s v)) := by
  obtain ⟨a, ha⟩ := hs.out
  exact (h.subst (fun _ => a)).congr fun v => by rw [← ha v]

/-- Substituting terms into a definable binary relation. -/
theorem Def.rel2 {R : M → M → Prop} (h : Def (fun w : Fin 2 → M => R (w 0) (w 1))) {α : Type}
    {s t : (α → M) → M} [hs : Tm s] [ht : Tm t] : Def (fun v => R (s v) (t v)) := by
  obtain ⟨a, ha⟩ := hs.out
  obtain ⟨b, hb⟩ := ht.out
  exact (h.subst ![a, b]).congr fun v => by rw [← ha v, ← hb v]; exact Iff.rfl

/-- Substituting terms into a definable ternary relation. -/
theorem Def.rel3 {R : M → M → M → Prop} (h : Def (fun w : Fin 3 → M => R (w 0) (w 1) (w 2)))
    {α : Type} {s t u : (α → M) → M} [hs : Tm s] [ht : Tm t] [hu : Tm u] :
    Def (fun v => R (s v) (t v) (u v)) := by
  obtain ⟨a, ha⟩ := hs.out
  obtain ⟨b, hb⟩ := ht.out
  obtain ⟨c, hc⟩ := hu.out
  exact (h.subst ![a, b, c]).congr fun v => by rw [← ha v, ← hb v, ← hc v]; exact Iff.rfl

/-- How to use the instances: a concrete predicate is definable by `inferInstance`. -/
theorem def_example (a : M) : Def (fun v : Fin 2 → M =>
    ∃! y, mem y (v 0) ∧ (∀ z, mem z y ↔ ¬ mem (v 1) z) ∨ y = a) := inferInstance

/-- Substituting a function with definable graph into a definable predicate. -/
theorem Def.comp_fn {P : M → Prop} (F : M → M) [hF : Def (fun v : Fin 2 → M => v 1 = F (v 0))]
    [hP : Def (fun v : Unit → M => P (v ()))] {α : Type} {s : (α → M) → M} [Tm s] :
    Def (fun v => P (F (s v))) := by
  have hF' : ∀ (α : Type) (s t : (α → M) → M) [Tm s] [Tm t], Def (fun v => s v = F (t v)) :=
    fun _ s t _ _ => Def.rel2 (R := fun x y => y = F x) hF (s := t) (t := s)
  have hP' : ∀ (α : Type) (s : (α → M) → M) [Tm s], Def (fun v => P (s v)) :=
    fun _ _ _ => hP.rel1
  have h : Def (fun w : Unit → M => ∃ y, y = F (w ()) ∧ P y) := inferInstance
  have h' : Def (fun w : Unit → M => P (F (w ()))) := h.congr fun w => exists_eq_left
  exact Def.rel1 (R := fun x => P (F x)) h'

/-! ### 2. Separation and replacement -/

theorem finite_params (d : M) {β : Type} (φ : SetLanguage.Formula (M ⊕ β)) :
    ∃ (n : ℕ) (ψ : SetLanguage.Formula (Fin n ⊕ β)) (p : Fin n → M),
      ∀ v : β → M, ψ.Realize (Sum.elim p v) ↔ φ.Realize (Sum.elim id v) := by
  classical
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin (BoundedFormula.freeVarFinset φ)
  refine ⟨n, BoundedFormula.restrictFreeVar φ
    (fun a => Sum.elim (fun _ => .inl (e a)) .inr a.1),
    fun i => Sum.elim id (fun _ => d) (e.symm i).1, fun v => ?_⟩
  refine BoundedFormula.realize_restrictFreeVar (Sum.elim id v) ?_
  rintro ⟨a | b, ha⟩
  · change Sum.elim id (fun _ => d) (e.symm (e ⟨.inl a, ha⟩)).1 = a
    rw [Equiv.symm_apply_apply]
    rfl
  · rfl

theorem sep (hM : IsZFModel M) (a : M) (P : M → Prop)
    [h : Def (fun v : Unit → M => P (v ()))] : ∃ b, ∀ x, mem x b ↔ mem x a ∧ P x := by
  obtain ⟨φ, hφ⟩ := h.out
  obtain ⟨n, ψ, p, hψ⟩ := finite_params a φ
  obtain ⟨b, hb⟩ := hM.separation n ψ p a
  exact ⟨b, fun x => (hb x).trans (and_congr_right fun _ => (hψ _).trans (hφ _))⟩

theorem repl (hM : IsZFModel M) (a : M) (R : M → M → Prop)
    [h : Def (fun v : Fin 2 → M => R (v 0) (v 1))] (hf : ∀ x, mem x a → ∃! y, R x y) :
    ∃ b, ∀ y, mem y b ↔ ∃ x, mem x a ∧ R x y := by
  obtain ⟨φ, hφ⟩ := h.out
  obtain ⟨n, ψ, p, hψ⟩ := finite_params a φ
  have key : ∀ x y, ψ.Realize (Sum.elim p ![x, y]) ↔ R x y := fun x y => (hψ _).trans (hφ _)
  obtain ⟨b, hb⟩ := hM.replacement n ψ p a (by simpa only [key] using hf)
  exact ⟨b, fun y => (hb y).trans (by simp only [key])⟩

/-- Replacement for relations functional where defined. -/
theorem repl_fun (hM : IsZFModel M) (a : M) (R : M → M → Prop)
    [h : Def (fun v : Fin 2 → M => R (v 0) (v 1))]
    (hf : ∀ x, mem x a → ∀ y y', R x y → R x y' → y = y') :
    ∃ b, ∀ y, mem y b ↔ ∃ x, mem x a ∧ R x y := by
  have : Def (fun w : Option Unit → M => R (w (some ())) (w none)) := h.rel2
  obtain ⟨a', ha'⟩ := sep hM a (fun x => ∃ y, R x y)
  obtain ⟨b, hb⟩ := repl hM a' R (fun x hx => by
    obtain ⟨hxa, y, hy⟩ := (ha' x).1 hx
    exact ⟨y, hy, fun y' hy' => hf x hxa _ _ hy' hy⟩)
  refine ⟨b, fun y => (hb y).trans ?_⟩
  constructor
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, ((ha' x).1 hx).1, hxy⟩
  · rintro ⟨x, hx, hxy⟩
    exact ⟨x, (ha' x).2 ⟨hx, y, hxy⟩, hxy⟩

/-- Image of a set under a function whose graph is definable. -/
theorem image (hM : IsZFModel M) (a : M) (F : M → M)
    [h : Def (fun v : Fin 2 → M => v 1 = F (v 0))] :
    ∃ b, ∀ y, mem y b ↔ ∃ x, mem x a ∧ y = F x :=
  repl hM a (fun x y => y = F x) (fun x _ => ⟨F x, rfl, fun _ h => h⟩)

/-! ### 3. Basic sets -/

/-- Inclusion. -/
def Subs (a b : M) : Prop := ∀ z, mem z a → mem z b

/-- `p` is the Kuratowski pair of `x` and `y`. -/
def IsOP (p x y : M) : Prop :=
  ∀ z, mem z p ↔ (∀ t, mem t z ↔ t = x) ∨ (∀ t, mem t z ↔ t = x ∨ t = y)

/-- `u` is the union of the members of `L`. -/
def IsUnion (u L : M) : Prop := ∀ x, mem x u ↔ ∃ y, mem y L ∧ mem x y

/-- The members of `L` are pairwise comparable under inclusion. -/
def Chn (L : M) : Prop := ∀ s t, mem s L → mem t L → Subs s t ∨ Subs t s

/-- The set of pairs `f` relates `x` to `y`. -/
def App (f x y : M) : Prop := ∃ p, mem p f ∧ IsOP p x y

instance Def.subs {α : Type} {s t : (α → M) → M} [Tm s] [Tm t] :
    Def (fun v => Subs (s v) (t v)) :=
  Def.rel2 (R := Subs) (inferInstanceAs
    (Def fun w : Fin 2 → M => ∀ z, mem z (w 0) → mem z (w 1)))

instance Def.isOP {α : Type} {s t u : (α → M) → M} [Tm s] [Tm t] [Tm u] :
    Def (fun v => IsOP (s v) (t v) (u v)) :=
  Def.rel3 (R := IsOP) (inferInstanceAs
    (Def fun w : Fin 3 → M => ∀ z, mem z (w 0) ↔
      (∀ t, mem t z ↔ t = w 1) ∨ (∀ t, mem t z ↔ t = w 1 ∨ t = w 2)))

instance Def.isUnion {α : Type} {s t : (α → M) → M} [Tm s] [Tm t] :
    Def (fun v => IsUnion (s v) (t v)) :=
  Def.rel2 (R := IsUnion) (inferInstanceAs
    (Def fun w : Fin 2 → M => ∀ x, mem x (w 0) ↔ ∃ y, mem y (w 1) ∧ mem x y))

instance Def.chn {α : Type} {s : (α → M) → M} [Tm s] : Def (fun v => Chn (s v)) :=
  Def.rel1 (R := Chn) (inferInstanceAs
    (Def fun w : Unit → M =>
      ∀ s t, mem s (w ()) → mem t (w ()) → Subs s t ∨ Subs t s))

instance Def.app {α : Type} {s t u : (α → M) → M} [Tm s] [Tm t] [Tm u] :
    Def (fun v => App (s v) (t v) (u v)) :=
  Def.rel3 (R := App) (inferInstanceAs
    (Def fun w : Fin 3 → M => ∃ p, mem p (w 0) ∧ IsOP p (w 1) (w 2)))

theorem singleton (hM : IsZFModel M) (a : M) : ∃ c, ∀ x, mem x c ↔ x = a := by
  obtain ⟨c, hc⟩ := hM.pairing a a
  exact ⟨c, fun x => (hc x).trans or_self_iff⟩

theorem union2 (hM : IsZFModel M) (a b : M) : ∃ c, ∀ x, mem x c ↔ mem x a ∨ mem x b := by
  obtain ⟨p, hp⟩ := hM.pairing a b
  obtain ⟨c, hc⟩ := hM.union p
  refine ⟨c, fun x => (hc x).trans ⟨?_, ?_⟩⟩
  · rintro ⟨y, hy, hxy⟩
    rcases (hp y).1 hy with h | h
    · exact Or.inl (h ▸ hxy)
    · exact Or.inr (h ▸ hxy)
  · rintro (h | h)
    · exact ⟨a, (hp a).2 (Or.inl rfl), h⟩
    · exact ⟨b, (hp b).2 (Or.inr rfl), h⟩

theorem add_one (hM : IsZFModel M) (c x : M) : ∃ s, ∀ z, mem z s ↔ mem z c ∨ z = x := by
  obtain ⟨d, hd⟩ := singleton hM x
  obtain ⟨s, hs⟩ := union2 hM c d
  exact ⟨s, fun z => (hs z).trans (or_congr_right (hd z))⟩

theorem inter2 (hM : IsZFModel M) (a b : M) : ∃ c, ∀ x, mem x c ↔ mem x a ∧ mem x b :=
  sep hM a (fun x => mem x b)

theorem diff2 (hM : IsZFModel M) (a b : M) : ∃ c, ∀ x, mem x c ↔ mem x a ∧ ¬ mem x b :=
  sep hM a (fun x => ¬ mem x b)

theorem interAll (hM : IsZFModel M) (F : M) (hF : ∃ y, mem y F) :
    ∃ c, ∀ x, mem x c ↔ ∀ y, mem y F → mem x y := by
  obtain ⟨y, hy⟩ := hF
  obtain ⟨c, hc⟩ := sep hM y (fun x => ∀ y, mem y F → mem x y)
  exact ⟨c, fun x => (hc x).trans ⟨fun h => h.2, fun h => ⟨h y hy, h⟩⟩⟩

theorem powerset (hM : IsZFModel M) (a : M) : ∃ b, ∀ x, mem x b ↔ Subs x a := hM.power a

/-- A definable nonempty part of a set has an `∈`-minimal member. -/
theorem mem_minimal (hM : IsZFModel M) (a : M) (P : M → Prop)
    [h : Def (fun v : Unit → M => P (v ()))] (hne : ∃ x, mem x a ∧ P x) :
    ∃ x, mem x a ∧ P x ∧ ∀ y, mem y x → mem y a → ¬ P y := by
  obtain ⟨b, hb⟩ := sep hM a P
  obtain ⟨x, hx⟩ := hne
  obtain ⟨m, hm, hmin⟩ := hM.foundation b ⟨x, (hb x).2 hx⟩
  exact ⟨m, ((hb m).1 hm).1, ((hb m).1 hm).2, fun y hy hya hP => hmin y hy ((hb y).2 ⟨hya, hP⟩)⟩

theorem not_mem_self (hM : IsZFModel M) (a : M) : ¬ mem a a := by
  intro h
  obtain ⟨c, hc⟩ := singleton hM a
  obtain ⟨m, hm, hmin⟩ := hM.foundation c ⟨a, (hc a).2 rfl⟩
  have e := (hc m).1 hm
  subst e
  exact hmin m h hm

theorem no_two_cycle (hM : IsZFModel M) (a b : M) (h1 : mem a b) (h2 : mem b a) : False := by
  obtain ⟨c, hc⟩ := hM.pairing a b
  obtain ⟨m, hm, hmin⟩ := hM.foundation c ⟨a, (hc a).2 (Or.inl rfl)⟩
  rcases (hc m).1 hm with e | e
  · exact hmin b (e ▸ h2) ((hc b).2 (Or.inr rfl))
  · exact hmin a (e ▸ h1) ((hc a).2 (Or.inl rfl))

theorem no_three_cycle (hM : IsZFModel M) (a b c : M) (h1 : mem a b) (h2 : mem b c)
    (h3 : mem c a) : False := by
  obtain ⟨p, hp⟩ := hM.pairing a b
  obtain ⟨d, hd⟩ := add_one hM p c
  have ha : mem a d := (hd a).2 (Or.inl ((hp a).2 (Or.inl rfl)))
  have hb : mem b d := (hd b).2 (Or.inl ((hp b).2 (Or.inr rfl)))
  have hc : mem c d := (hd c).2 (Or.inr rfl)
  obtain ⟨m, hm, hmin⟩ := hM.foundation d ⟨a, ha⟩
  rcases (hd m).1 hm with h | e
  · rcases (hp m).1 h with e | e
    · exact hmin c (e ▸ h3) hc
    · exact hmin a (e ▸ h1) ha
  · exact hmin b (e ▸ h2) hb

theorem op_exists (hM : IsZFModel M) (x y : M) : ∃ p, IsOP p x y := by
  obtain ⟨s, hs⟩ := singleton hM x
  obtain ⟨d, hd⟩ := hM.pairing x y
  obtain ⟨p, hp⟩ := hM.pairing s d
  refine ⟨p, fun z => (hp z).trans (or_congr ⟨fun h => ?_, fun h => ?_⟩ ⟨fun h => ?_, fun h => ?_⟩)⟩
  · rw [h]; exact hs
  · exact hM.extensionality _ _ fun t => (h t).trans (hs t).symm
  · rw [h]; exact hd
  · exact hM.extensionality _ _ fun t => (h t).trans (hd t).symm

theorem op_unique (hM : IsZFModel M) {p q x y : M} (hp : IsOP p x y) (hq : IsOP q x y) : p = q :=
  hM.extensionality _ _ fun z => (hp z).trans (hq z).symm

theorem op_inj (hM : IsZFModel M) {p x y x' y' : M} (h : IsOP p x y) (h' : IsOP p x' y') :
    x = x' ∧ y = y' := by
  have hx : x = x' := by
    obtain ⟨s, hs⟩ := singleton hM x
    have hsp := (h' s).1 ((h s).2 (Or.inl hs))
    rcases hsp with e | e
    · exact ((hs x').1 ((e x').2 rfl)).symm
    · exact ((hs x').1 ((e x').2 (Or.inl rfl))).symm
  subst hx
  have half : ∀ y y' : M, IsOP p x y → IsOP p x y' → y = x ∨ y = y' := by
    intro y y' h h'
    obtain ⟨d, hd⟩ := hM.pairing x y
    have hy : mem y d := (hd y).2 (Or.inr rfl)
    rcases (h' d).1 ((h d).2 (Or.inr hd)) with e | e
    · exact Or.inl ((e y).1 hy)
    · exact (e y).1 hy
  refine ⟨rfl, ?_⟩
  rcases half y y' h h' with e | e
  · rcases half y' y h' h with e' | e'
    · exact e.trans e'.symm
    · exact e'.symm
  · exact e

theorem product (hM : IsZFModel M) (a b : M) :
    ∃ c, ∀ p, mem p c ↔ ∃ x y, mem x a ∧ mem y b ∧ IsOP p x y := by
  obtain ⟨u, hu⟩ := union2 hM a b
  obtain ⟨P, hP⟩ := hM.power u
  obtain ⟨Q, hQ⟩ := hM.power P
  obtain ⟨c, hc⟩ := sep hM Q (fun p => ∃ x y, mem x a ∧ mem y b ∧ IsOP p x y)
  refine ⟨c, fun p => (hc p).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
  obtain ⟨x, y, hx, hy, hp⟩ := h
  refine (hQ p).2 fun z hz => (hP z).2 fun t ht => (hu t).2 ?_
  rcases (hp z).1 hz with e | e
  · exact Or.inl ((e t).1 ht ▸ hx)
  · rcases (e t).1 ht with e | e
    · exact Or.inl (e ▸ hx)
    · exact Or.inr (e ▸ hy)

/-! ### 4. Choice functions -/

/-- Every set of nonempty sets has a choice function, as a set of ordered pairs. -/
theorem choice_function (hM : IsZFModel M) (hC : SatisfiesChoice M) (a : M)
    (ha : ∀ x, mem x a → ∃ y, mem y x) :
    ∃ f, (∀ p, mem p f → ∃ x y, mem x a ∧ mem y x ∧ IsOP p x y) ∧
      ∀ x, mem x a → ∃ y, mem y x ∧ ∀ z, App f x z ↔ z = y := by
  have hrow : ∀ x, ∃ r, ∀ p, mem p r ↔ ∃ y, mem y x ∧ IsOP p x y := fun x =>
    repl hM x (fun y p => IsOP p x y) fun y _ => by
      obtain ⟨p, hp⟩ := op_exists hM x y
      exact ⟨p, hp, fun q hq => op_unique hM hq hp⟩
  obtain ⟨A, hA⟩ := repl hM a (fun x r => ∀ p, mem p r ↔ ∃ y, mem y x ∧ IsOP p x y) fun x _ => by
    obtain ⟨r, hr⟩ := hrow x
    exact ⟨r, hr, fun q hq => hM.extensionality _ _ fun z => (hq z).trans (hr z).symm⟩
  obtain ⟨b, hb⟩ := hC A
    (by
      intro r hr
      obtain ⟨x, hx, hxr⟩ := (hA r).1 hr
      obtain ⟨y, hy⟩ := ha x hx
      obtain ⟨p, hp⟩ := op_exists hM x y
      exact ⟨p, (hxr p).2 ⟨y, hy, hp⟩⟩)
    (by
      intro r r' hr hr' hne p hp hp'
      obtain ⟨x, hx, hxr⟩ := (hA r).1 hr
      obtain ⟨x', hx', hxr'⟩ := (hA r').1 hr'
      obtain ⟨y, hy, h1⟩ := (hxr p).1 hp
      obtain ⟨y', hy', h2⟩ := (hxr' p).1 hp'
      have e := (op_inj hM h1 h2).1
      subst e
      exact hne (hM.extensionality _ _ fun z => (hxr z).trans (hxr' z).symm))
  obtain ⟨f, hf⟩ := sep hM b (fun p => ∃ x y, mem x a ∧ mem y x ∧ IsOP p x y)
  refine ⟨f, fun p hp => ((hf p).1 hp).2, fun x hx => ?_⟩
  obtain ⟨r, hr⟩ := hrow x
  obtain ⟨p, ⟨hpr, hpb⟩, hpu⟩ := hb r ((hA r).2 ⟨x, hx, hr⟩)
  obtain ⟨y, hy, hp⟩ := (hr p).1 hpr
  refine ⟨y, hy, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hqz⟩
    obtain ⟨hqb, x1, y1, _, hy1, hq1⟩ := (hf q).1 hq
    obtain ⟨e1, e2⟩ := op_inj hM hqz hq1
    subst e1
    subst e2
    have e : q = p := hpu q ⟨(hr q).2 ⟨z, hy1, hqz⟩, hqb⟩
    subst e
    exact (op_inj hM hqz hp).2
  · intro e
    subst e
    exact ⟨p, (hf p).2 ⟨hpb, x, z, hx, hy, hp⟩, hp⟩

/-- Choice functions on disjoint families of nonempty sets are enough for choice. -/
theorem choice_of_functions (hM : IsZFModel M)
    (h : ∀ a : M, (∀ x, mem x a → ∃ y, mem y x) →
      (∀ x y, mem x a → mem y a → x ≠ y → ∀ z, mem z x → ¬ mem z y) →
      ∃ f, ∀ x, mem x a → ∃ y, mem y x ∧ ∀ z, App f x z ↔ z = y) : SatisfiesChoice M := by
  intro a hne hdis
  obtain ⟨f, hf⟩ := h a hne hdis
  obtain ⟨U, hU⟩ := hM.union a
  obtain ⟨b, hb⟩ := sep hM U (fun y => ∃ x, mem x a ∧ mem y x ∧ App f x y)
  refine ⟨b, fun x hx => ?_⟩
  obtain ⟨y, hy, hyu⟩ := hf x hx
  refine ⟨y, ⟨hy, (hb y).2 ⟨(hU y).2 ⟨x, hx, hy⟩, x, hx, hy, (hyu y).2 rfl⟩⟩, ?_⟩
  rintro z ⟨hzx, hzb⟩
  obtain ⟨_, x', hx', hzx', happ⟩ := (hb z).1 hzb
  have e : x = x' := by
    by_contra hne'
    exact hdis x x' hx hx' hne' z hzx hzx'
  subst e
  exact (hyu z).1 happ

/-! ### 5. Maximal elements and maximal chains -/

/-- A part of `C` closed under the step relation `G` and under unions of chains. -/
def Tower (C : M) (G : M → M → Prop) (K : M) : Prop :=
  (∀ t, mem t K → mem t C) ∧ (∀ t s, mem t K → G t s → mem s K) ∧
    ∀ L u, (∀ t, mem t L → mem t K) → Chn L → IsUnion u L → mem u K

/-- Zermelo's fixed point: a step adding at most one element, on a family closed under
unions of chains, has a fixed point. -/
theorem zermelo (hM : IsZFModel M) (C : M) (G : M → M → Prop)
    [hGd : Def (fun v : Fin 2 → M => G (v 0) (v 1))]
    (hG : ∀ c, mem c C → ∃ s, mem s C ∧ Subs c s ∧ G c s ∧ (∀ s', G c s' → s' = s) ∧
      ∃ e, ∀ z, mem z s → mem z c ∨ z = e)
    (hU : ∀ L u, (∀ t, mem t L → mem t C) → Chn L → IsUnion u L → mem u C) :
    ∃ c, mem c C ∧ G c c := by
  classical
  have hGd' : ∀ (α : Type) (s t : (α → M) → M) [Tm s] [Tm t], Def (fun v => G (s v) (t v)) :=
    fun _ _ _ _ _ => hGd.rel2
  have hTd : Def (fun w : Unit → M => Tower C G (w ())) := by
    unfold Tower
    infer_instance
  have hTd' : ∀ (α : Type) (s : (α → M) → M) [Tm s], Def (fun v => Tower C G (s v)) :=
    fun _ _ _ => hTd.rel1
  obtain ⟨T, hT⟩ := sep hM C (fun t => ∀ K, Tower C G K → mem t K)
  have towC : Tower C G C := by
    refine ⟨fun _ h => h, fun t s ht hs => ?_, hU⟩
    obtain ⟨s', h1, _, _, h4, _⟩ := hG t ht
    rw [h4 s hs]
    exact h1
  have towT : Tower C G T := by
    refine ⟨fun t ht => ((hT t).1 ht).1, fun t s ht hs => (hT s).2 ⟨?_, fun K hK =>
      hK.2.1 t s (((hT t).1 ht).2 K hK) hs⟩, fun L u hL hc hu => (hT u).2 ⟨?_, fun K hK =>
      hK.2.2 L u (fun t ht => ((hT t).1 (hL t ht)).2 K hK) hc hu⟩⟩
    · exact towC.2.1 t s ((hT t).1 ht).1 hs
    · exact towC.2.2 L u (fun t ht => ((hT t).1 (hL t ht)).1) hc hu
  have least : ∀ K, Tower C G K → ∀ t, mem t T → mem t K :=
    fun K hK t ht => ((hT t).1 ht).2 K hK
  have step : ∀ c, mem c T → (∀ t, mem t T → Subs t c ∨ Subs c t) → ∀ s, G c s →
      ∀ t, mem t T → Subs t c ∨ Subs s t := by
    intro c hc hcomp s hcs
    obtain ⟨K, hK⟩ := sep hM T (fun t => Subs t c ∨ Subs s t)
    have towK : Tower C G K := by
      refine ⟨fun t ht => towT.1 t ((hK t).1 ht).1, fun t t' ht htt' =>
        (hK t').2 ⟨towT.2.1 t t' ((hK t).1 ht).1 htt', ?_⟩, fun L u hL hch hu =>
        (hK u).2 ⟨towT.2.2 L u (fun t ht => ((hK t).1 (hL t ht)).1) hch hu, ?_⟩⟩
      · obtain ⟨htT, hh⟩ := (hK t).1 ht
        have ht'T := towT.2.1 t t' htT htt'
        obtain ⟨r, _, h2, _, h4, e, he⟩ := hG t (towT.1 t htT)
        have er : t' = r := h4 t' htt'
        subst er
        rcases hh with htc | hst
        · rcases hcomp t' ht'T with h | h
          · exact Or.inl h
          · by_cases hec : mem e c
            · refine Or.inl fun z hz => ?_
              rcases he z hz with h' | h'
              · exact htc z h'
              · rw [h']; exact hec
            · have ect : c = t := hM.extensionality _ _ fun z =>
                ⟨fun hz => (he z (h z hz)).resolve_right (fun h' => hec (h' ▸ hz)), htc z⟩
              rw [ect] at hcs
              rw [h4 s hcs]
              exact Or.inr fun _ h => h
        · exact Or.inr fun z hz => h2 z (hst z hz)
      · by_cases hall : ∀ t, mem t L → Subs t c
        · left
          intro z hz
          obtain ⟨y, hy, hzy⟩ := (hu z).1 hz
          exact hall y hy z hzy
        · right
          obtain ⟨t, ht⟩ := not_forall.1 hall
          obtain ⟨htL, htc⟩ := Classical.not_imp.1 ht
          intro z hz
          exact (hu z).2 ⟨t, htL, ((hK t).1 (hL t htL)).2.resolve_left htc z hz⟩
    exact fun t ht => ((hK t).1 (least K towK t ht)).2
  obtain ⟨D, hD⟩ := sep hM T (fun c => ∀ t, mem t T → Subs t c ∨ Subs c t)
  have towD : Tower C G D := by
    refine ⟨fun t ht => towT.1 t ((hD t).1 ht).1, fun c s hc hcs =>
      (hD s).2 ⟨towT.2.1 c s ((hD c).1 hc).1 hcs, fun t ht => ?_⟩, fun L u hL hch hu =>
      (hD u).2 ⟨towT.2.2 L u (fun t ht => ((hD t).1 (hL t ht)).1) hch hu, fun t ht => ?_⟩⟩
    · obtain ⟨hcT, hcc⟩ := (hD c).1 hc
      obtain ⟨r, _, h2, _, h4, _⟩ := hG c (towT.1 c hcT)
      rcases step c hcT hcc s hcs t ht with h | h
      · refine Or.inl fun z hz => ?_
        rw [h4 s hcs]
        exact h2 z (h z hz)
      · exact Or.inr h
    · by_cases hall : ∀ c, mem c L → Subs c t
      · right
        intro z hz
        obtain ⟨y, hy, hzy⟩ := (hu z).1 hz
        exact hall y hy z hzy
      · left
        obtain ⟨c, hc⟩ := not_forall.1 hall
        obtain ⟨hcL, hct⟩ := Classical.not_imp.1 hc
        have h := (((hD c).1 (hL c hcL)).2 t ht).resolve_right hct
        exact fun z hz => (hu z).2 ⟨c, hcL, h z hz⟩
  have chT : Chn T := fun s t hs ht => ((hD t).1 (least D towD t ht)).2 s hs
  obtain ⟨u, hu⟩ := hM.union T
  have huT : mem u T := towT.2.2 T u (fun _ h => h) chT hu
  obtain ⟨s, _, h2, h3, _, _⟩ := hG u (towT.1 u huT)
  have hsT := towT.2.1 u s huT h3
  have e : s = u := hM.extensionality _ _ fun z => ⟨fun hz => (hu z).2 ⟨s, hsT, hz⟩, h2 z⟩
  rw [e] at h3
  exact ⟨u, towT.1 u huT, h3⟩

/-- `e` is the set of all `x` outside `c` whose addition to `c` stays in the family `C`. -/
def Ext (C c e : M) : Prop :=
  ∀ x, mem x e ↔ ¬ mem x c ∧ ∃ s, mem s C ∧ ∀ z, mem z s ↔ mem z c ∨ z = x

instance Def.ext {α : Type} {s t u : (α → M) → M} [Tm s] [Tm t] [Tm u] :
    Def (fun v => Ext (s v) (t v) (u v)) :=
  Def.rel3 (R := Ext) (inferInstanceAs
    (Def fun w : Fin 3 → M => ∀ x, mem x (w 2) ↔ ¬ mem x (w 1) ∧
      ∃ s, mem s (w 0) ∧ ∀ z, mem z s ↔ mem z (w 1) ∨ z = x))

/-- A family closed under subsets and unions of chains has an inclusion-maximal member. -/
theorem exists_maximal (hM : IsZFModel M) (hC : SatisfiesChoice M) (C : M)
    (hdown : ∀ d, mem d C → ∀ c, Subs c d → mem c C)
    (hU : ∀ L u, (∀ t, mem t L → mem t C) → Chn L → IsUnion u L → mem u C) :
    ∃ c, mem c C ∧ ∀ d, mem d C → Subs c d → d = c := by
  classical
  by_contra hno
  have hne : ∀ c, mem c C → ∃ x s, ¬ mem x c ∧ mem s C ∧ ∀ z, mem z s ↔ mem z c ∨ z = x := by
    intro c hc
    by_contra hc'
    refine hno ⟨c, hc, fun d hd hcd => hM.extensionality _ _ fun z => ⟨fun hz => ?_, hcd z⟩⟩
    by_contra hzc
    obtain ⟨s, hs⟩ := add_one hM c z
    refine hc' ⟨z, s, hzc, hdown d hd s (fun t ht => ?_), hs⟩
    rcases (hs t).1 ht with h | h
    · exact hcd t h
    · rw [h]; exact hz
  obtain ⟨U, hUC⟩ := hM.union C
  have hext : ∀ c, ∃ e, Ext C c e := by
    intro c
    obtain ⟨e, he⟩ := sep hM U
      (fun x => ¬ mem x c ∧ ∃ s, mem s C ∧ ∀ z, mem z s ↔ mem z c ∨ z = x)
    refine ⟨e, fun x => (he x).trans ⟨fun h => h.2, fun h => ⟨?_, h⟩⟩⟩
    obtain ⟨_, s, hsC, hs⟩ := h
    exact (hUC x).2 ⟨s, hsC, (hs x).2 (Or.inr rfl)⟩
  have extu : ∀ c e e', Ext C c e → Ext C c e' → e = e' := fun c e e' h h' =>
    hM.extensionality _ _ fun z => (h z).trans (h' z).symm
  obtain ⟨A, hA⟩ := repl hM C (fun c e => Ext C c e) fun c _ => by
    obtain ⟨e, he⟩ := hext c
    exact ⟨e, he, fun e' he' => extu c _ _ he' he⟩
  obtain ⟨f, _, hf⟩ := choice_function hM hC A fun e he => by
    obtain ⟨c, hc, hce⟩ := (hA e).1 he
    obtain ⟨x, s, h1, h2, h3⟩ := hne c hc
    exact ⟨x, (hce x).2 ⟨h1, s, h2, h3⟩⟩
  have key := zermelo hM C
    (fun c s => ∃ e x, Ext C c e ∧ App f e x ∧ ∀ z, mem z s ↔ mem z c ∨ z = x)
    (by
      intro c hc
      obtain ⟨e, he⟩ := hext c
      obtain ⟨y, hy, hyu⟩ := hf e ((hA e).2 ⟨c, hc, he⟩)
      obtain ⟨hyc, s, hsC, hs⟩ := (he y).1 hy
      refine ⟨s, hsC, fun z hz => (hs z).2 (Or.inl hz), ⟨e, y, he, (hyu y).2 rfl, hs⟩, ?_, y,
        fun z hz => (hs z).1 hz⟩
      rintro s' ⟨e', x', he', hx', hs'⟩
      have h1 := extu c _ _ he' he
      subst h1
      have h2 := (hyu x').1 hx'
      subst h2
      exact hM.extensionality _ _ fun z => (hs' z).trans (hs z).symm) hU
  obtain ⟨c, hc, e, x, hce, hfx, hs⟩ := key
  obtain ⟨y, hy, hyu⟩ := hf e ((hA e).2 ⟨c, hc, hce⟩)
  have h1 := (hyu x).1 hfx
  subst h1
  exact ((hce x).1 hy).1 ((hs x).2 (Or.inr rfl))

/-- Every set has a maximal subset of pairwise `E`-comparable elements, `E` definable. -/
theorem maximal_clique (hM : IsZFModel M) (hC : SatisfiesChoice M) (X : M) (E : M → M → Prop)
    [hE : Def (fun v : Fin 2 → M => E (v 0) (v 1))] :
    ∃ c, Subs c X ∧ (∀ x y, mem x c → mem y c → x = y ∨ E x y ∨ E y x) ∧
      ∀ x, mem x X → (∀ y, mem y c → x = y ∨ E x y ∨ E y x) → mem x c := by
  have hE' : ∀ (α : Type) (s t : (α → M) → M) [Tm s] [Tm t], Def (fun v => E (s v) (t v)) :=
    fun _ _ _ _ _ => hE.rel2
  obtain ⟨P, hP⟩ := powerset hM X
  obtain ⟨C, hCl⟩ := sep hM P (fun c => ∀ x y, mem x c → mem y c → x = y ∨ E x y ∨ E y x)
  have hCX : ∀ c, mem c C → Subs c X := fun c hc => (hP c).1 ((hCl c).1 hc).1
  have hCc : ∀ c, mem c C → ∀ x y, mem x c → mem y c → x = y ∨ E x y ∨ E y x :=
    fun c hc => ((hCl c).1 hc).2
  obtain ⟨c, hc, hmax⟩ := exists_maximal hM hC C
    (fun d hd c hcd => (hCl c).2 ⟨(hP c).2 fun z hz => hCX d hd z (hcd z hz),
      fun x y hx hy => hCc d hd x y (hcd x hx) (hcd y hy)⟩)
    (by
      intro L u hL hch hu
      refine (hCl u).2 ⟨(hP u).2 fun z hz => ?_, fun x y hx hy => ?_⟩
      · obtain ⟨y, hy, hzy⟩ := (hu z).1 hz
        exact hCX y (hL y hy) z hzy
      · obtain ⟨a, ha, hxa⟩ := (hu x).1 hx
        obtain ⟨b, hb, hyb⟩ := (hu y).1 hy
        rcases hch a b ha hb with h | h
        · exact hCc b (hL b hb) x y (h x hxa) hyb
        · exact hCc a (hL a ha) x y hxa (h y hyb))
  refine ⟨c, hCX c hc, hCc c hc, fun x hx hxc => ?_⟩
  obtain ⟨s, hs⟩ := add_one hM c x
  have hsC : mem s C := by
    refine (hCl s).2 ⟨(hP s).2 fun t ht => ?_, fun y z hy hz => ?_⟩
    · rcases (hs t).1 ht with h | h
      · exact hCX c hc t h
      · rw [h]; exact hx
    · rcases (hs y).1 hy with hy | hy
      · rcases (hs z).1 hz with hz | hz
        · exact hCc c hc y z hy hz
        · rw [hz]
          exact (hxc y hy).elim (fun h => Or.inl h.symm) (fun h => Or.inr h.symm)
      · rcases (hs z).1 hz with hz | hz
        · rw [hy]
          exact hxc z hz
        · exact Or.inl (hy.trans hz.symm)
  have e : s = c := hmax s hsC fun z hz => (hs z).2 (Or.inl hz)
  rw [← e]
  exact (hs x).2 (Or.inr rfl)

/-- Every set has a maximal subset that is a chain under inclusion. -/
theorem maximal_chain (hM : IsZFModel M) (hC : SatisfiesChoice M) (X : M) :
    ∃ c, Subs c X ∧ Chn c ∧
      ∀ x, mem x X → (∀ y, mem y c → Subs x y ∨ Subs y x) → mem x c := by
  obtain ⟨c, h1, h2, h3⟩ := maximal_clique hM hC X Subs
  refine ⟨c, h1, fun s t hs ht => ?_, fun x hx h => h3 x hx fun y hy => Or.inr (h y hy)⟩
  rcases h2 s t hs ht with e | h
  · exact Or.inl fun z hz => e ▸ hz
  · exact h

/-- Zorn's lemma for a definable transitive relation on a set. -/
theorem zorn (hM : IsZFModel M) (hC : SatisfiesChoice M) (X : M) (R : M → M → Prop)
    [hR : Def (fun v : Fin 2 → M => R (v 0) (v 1))]
    (htrans : ∀ x y z, R x y → R y z → R x z)
    (hub : ∀ c, Subs c X → (∀ x y, mem x c → mem y c → x = y ∨ R x y ∨ R y x) →
      ∃ m, mem m X ∧ ∀ x, mem x c → x = m ∨ R x m) :
    ∃ m, mem m X ∧ ∀ x, mem x X → R m x → x = m ∨ R x m := by
  obtain ⟨c, h1, h2, h3⟩ := maximal_clique hM hC X R
  obtain ⟨m, hm, hmc⟩ := hub c h1 h2
  refine ⟨m, hm, fun x hx hmx => hmc x (h3 x hx fun y hy => ?_)⟩
  rcases hmc y hy with e | h
  · exact Or.inr (Or.inr (e ▸ hmx))
  · exact Or.inr (Or.inr (htrans _ _ _ h hmx))

/-! ### 6. Copies without accidental membership -/

/-- `t` is the tagged copy `{x, X}` of `x`. -/
def IsTag (X x t : M) : Prop := ∀ z, mem z t ↔ z = x ∨ z = X

instance Def.isTag {α : Type} {s t u : (α → M) → M} [Tm s] [Tm t] [Tm u] :
    Def (fun v => IsTag (s v) (t v) (u v)) :=
  Def.rel3 (R := IsTag) (inferInstanceAs
    (Def fun w : Fin 3 → M => ∀ z, mem z (w 2) ↔ z = w 1 ∨ z = w 0))

/-- The copies `{x, X}` of the members `x` of `X` form a set, the copy map is injective, and
no copy is a member of a copy. -/
theorem antichain_copy (hM : IsZFModel M) (X : M) :
    ∃ Y, (∀ t, mem t Y ↔ ∃ x, mem x X ∧ IsTag X x t) ∧
      (∀ x, mem x X → ∃ t, mem t Y ∧ IsTag X x t) ∧
      (∀ x x' t, mem x X → mem x' X → IsTag X x t → IsTag X x' t → x = x') ∧
      ∀ t t', mem t Y → mem t' Y → ¬ mem t t' := by
  have hex : ∀ x, ∃ t, IsTag X x t := fun x => hM.pairing x X
  obtain ⟨Y, hY⟩ := repl hM X (fun x t => IsTag X x t) fun x _ => by
    obtain ⟨t, ht⟩ := hex x
    exact ⟨t, ht, fun u hu => hM.extensionality _ _ fun z => (hu z).trans (ht z).symm⟩
  refine ⟨Y, hY, fun x hx => ?_, fun x x' t hx _ h h' => ?_, fun t t' ht ht' htt' => ?_⟩
  · obtain ⟨t, ht⟩ := hex x
    exact ⟨t, (hY t).2 ⟨x, hx, ht⟩, ht⟩
  · rcases (h' x).1 ((h x).2 (Or.inl rfl)) with e | e
    · exact e
    · exact (not_mem_self hM X (e ▸ hx)).elim
  · obtain ⟨x, _, h⟩ := (hY t).1 ht
    obtain ⟨x', hx', h'⟩ := (hY t').1 ht'
    have hXt : mem X t := (h X).2 (Or.inr rfl)
    rcases (h' t).1 htt' with e | e
    · exact no_two_cycle hM X t hXt (e ▸ hx')
    · exact not_mem_self hM X (by rw [e] at hXt; exact hXt)

/-! ### 7. Natural numbers, iteration, transitive closure, foundation for definable classes -/

/-- `y` is the successor `x ∪ {x}`. -/
def IsSucc (y x : M) : Prop := ∀ z, mem z y ↔ mem z x ∨ z = x

instance Def.isSucc {α : Type} {s t : (α → M) → M} [Tm s] [Tm t] :
    Def (fun v => IsSucc (s v) (t v)) :=
  Def.rel2 (R := IsSucc) (inferInstanceAs
    (Def fun w : Fin 2 → M => ∀ z, mem z (w 0) ↔ mem z (w 1) ∨ z = w 1))

/-- The set of natural numbers of the model, with induction for definable predicates. -/
theorem omega_exists (hM : IsZFModel M) : ∃ W : M, (∀ e, (∀ x, ¬ mem x e) → mem e W) ∧
    (∀ x y, mem x W → IsSucc y x → mem y W) ∧
    ∀ (P : M → Prop) [Def (fun v : Unit → M => P (v ()))], (∀ e, (∀ x, ¬ mem x e) → P e) →
      (∀ n m, mem n W → P n → IsSucc m n → P m) → ∀ n, mem n W → P n := by
  obtain ⟨I, ⟨e, heI, he⟩, hI⟩ := hM.infinity
  obtain ⟨W, hW⟩ := sep hM I (fun n => ∀ J, ((∀ e, (∀ x, ¬ mem x e) → mem e J) ∧
    ∀ x y, mem x J → IsSucc y x → mem y J) → mem n J)
  have h0 : ∀ e, (∀ x, ¬ mem x e) → mem e W := fun e' he' => (hW e').2 ⟨by
    have h : e' = e := hM.extensionality _ _ fun z => iff_of_false (he' z) (he z)
    rw [h]; exact heI, fun J hJ => hJ.1 e' he'⟩
  have h1 : ∀ x y, mem x W → IsSucc y x → mem y W := fun x y hx hy => (hW y).2 ⟨by
    obtain ⟨y', hy', h⟩ := hI x ((hW x).1 hx).1
    have h : y = y' := hM.extensionality _ _ fun z => (hy z).trans (h z).symm
    rw [h]; exact hy', fun J hJ => hJ.2 x y (((hW x).1 hx).2 J hJ) hy⟩
  refine ⟨W, h0, h1, fun P _ hP0 hPs n hn => ?_⟩
  obtain ⟨J, hJ⟩ := sep hM W P
  exact ((hJ n).1 (((hW n).1 hn).2 J ⟨fun e he => (hJ e).2 ⟨h0 e he, hP0 e he⟩,
    fun x y hx hy => (hJ y).2 ⟨h1 x y ((hJ x).1 hx).1 hy,
      hPs x y ((hJ x).1 hx).1 ((hJ x).1 hx).2 hy⟩⟩)).2

/-- `f` is an approximation of length `n` to the iteration of `G` from `x0`. -/
def Approx (x0 : M) (G : M → M → Prop) (n f : M) : Prop :=
  (∀ e, (∀ x, ¬ mem x e) → App f e x0) ∧
  (∀ k s s', App f k s → App f k s' → s = s') ∧
  ∀ k k' s s', mem k n → IsSucc k' k → App f k s → G s s' → App f k' s'

/-- For a definable class function `G` and a start `x0` there is a set containing `x0` and
closed under `G`. -/
theorem iterate (hM : IsZFModel M) (x0 : M) (G : M → M → Prop)
    [hGd : Def (fun v : Fin 2 → M => G (v 0) (v 1))] (hG : ∀ x, ∃! y, G x y) :
    ∃ S, mem x0 S ∧ ∀ s s', mem s S → G s s' → mem s' S := by
  have hGd' : ∀ (α : Type) (s t : (α → M) → M) [Tm s] [Tm t], Def (fun v => G (s v) (t v)) :=
    fun _ _ _ _ _ => hGd.rel2
  have hAd : Def (fun w : Fin 2 → M => Approx x0 G (w 0) (w 1)) := by
    unfold Approx
    infer_instance
  have hAd' : ∀ (α : Type) (s t : (α → M) → M) [Tm s] [Tm t],
      Def (fun v => Approx x0 G (s v) (t v)) := fun _ _ _ _ _ => hAd.rel2
  obtain ⟨W, hW0, hWs, hWi⟩ := omega_exists hM
  have L0 : ∀ n, mem n W → ∀ e, (∀ x, ¬ mem x e) → mem e n ∨ e = n :=
    hWi (fun n => ∀ e, (∀ x, ¬ mem x e) → mem e n ∨ e = n)
      (fun e he e' he' => Or.inr (hM.extensionality _ _ fun z => iff_of_false (he' z) (he z)))
      (fun n m _ ih hm e he => Or.inl ((hm e).2 (ih e he)))
  have L1 : ∀ n, mem n W → ∀ k, mem k n → ∀ z, mem z k → mem z n :=
    hWi (fun n => ∀ k, mem k n → ∀ z, mem z k → mem z n)
      (fun e he k hk => (he k hk).elim)
      (fun n m _ ih hm k hk z hz => (hm z).2 (Or.inl (by
        rcases (hm k).1 hk with h | h
        · exact ih k h z hz
        · rw [← h]; exact hz)))
  have L2 : ∀ n, mem n W → ∀ k, mem k n → ∀ k', IsSucc k' k → mem k' n ∨ k' = n :=
    hWi (fun n => ∀ k, mem k n → ∀ k', IsSucc k' k → mem k' n ∨ k' = n)
      (fun e he k hk => (he k hk).elim)
      (fun n m _ ih hm k hk k' hk' => by
        rcases (hm k).1 hk with h | h
        · exact Or.inl ((hm k').2 (ih k h k' hk'))
        · rw [h] at hk'
          exact Or.inr (hM.extensionality _ _ fun z => (hk' z).trans (hm z).symm))
  have agree : ∀ n, mem n W → ∀ f f', Approx x0 G n f → Approx x0 G n f' →
      ∀ k, mem k W → (mem k n ∨ k = n) → ∃ s, App f k s ∧ App f' k s := by
    intro n hn f f' hf hf'
    refine hWi (fun k => (mem k n ∨ k = n) → ∃ s, App f k s ∧ App f' k s)
      (fun e he _ => ⟨x0, hf.1 e he, hf'.1 e he⟩) (fun k m _ ih hm hmn => ?_)
    have hkm : mem k m := (hm k).2 (Or.inr rfl)
    have hkn : mem k n := by
      rcases hmn with h | h
      · exact L1 n hn m h k hkm
      · rw [← h]; exact hkm
    obtain ⟨s, h1, h2⟩ := ih (Or.inl hkn)
    obtain ⟨s', hs', _⟩ := hG s
    exact ⟨s', hf.2.2 k m s s' hkn hm h1 hs', hf'.2.2 k m s s' hkn hm h2 hs'⟩
  have uniq : ∀ n, mem n W → ∀ s s', (∃ f, Approx x0 G n f ∧ App f n s) →
      (∃ f, Approx x0 G n f ∧ App f n s') → s = s' := by
    rintro n hn s s' ⟨f, hf, hs⟩ ⟨f', hf', hs'⟩
    obtain ⟨t, h1, h2⟩ := agree n hn f f' hf hf' n hn (Or.inr rfl)
    exact (hf.2.1 n s t hs h1).trans (hf'.2.1 n t s' h2 hs')
  have zero : ∀ e, (∀ x, ¬ mem x e) → ∃ f, Approx x0 G e f ∧ App f e x0 := by
    intro e he
    obtain ⟨q, hq⟩ := op_exists hM e x0
    obtain ⟨f, hf⟩ := singleton hM q
    have hfe : App f e x0 := ⟨q, (hf q).2 rfl, hq⟩
    refine ⟨f, ⟨fun e' he' => ?_, ?_, fun k _ _ _ hk => (he k hk).elim⟩, hfe⟩
    · have h : e' = e := hM.extensionality _ _ fun z => iff_of_false (he' z) (he z)
      rw [h]; exact hfe
    · rintro k s s' ⟨p, hp, hs⟩ ⟨p', hp', hs'⟩
      rw [(hf p).1 hp] at hs
      rw [(hf p').1 hp'] at hs'
      exact (op_inj hM hs hs').2
  have succ : ∀ n m s s', mem n W → IsSucc m n → (∃ f, Approx x0 G n f ∧ App f n s) →
      G s s' → ∃ f, Approx x0 G m f ∧ App f m s' := by
    rintro n m s s' hn hm ⟨f, hf, hfs⟩ hss'
    obtain ⟨f0, hf0⟩ := sep hM f (fun p => ∃ k t, (mem k n ∨ k = n) ∧ IsOP p k t)
    obtain ⟨q, hq⟩ := op_exists hM m s'
    obtain ⟨f', hf'⟩ := add_one hM f0 q
    have hnm : mem n m := (hm n).2 (Or.inr rfl)
    have hmn : ¬ (mem m n ∨ m = n) := by
      rintro (h | h)
      · exact no_two_cycle hM m n h hnm
      · rw [h] at hnm; exact not_mem_self hM n hnm
    have app : ∀ k t, App f' k t ↔ (App f k t ∧ (mem k n ∨ k = n)) ∨ (k = m ∧ t = s') := by
      intro k t
      constructor
      · rintro ⟨p, hp, hop⟩
        rcases (hf' p).1 hp with h | h
        · obtain ⟨hpf, k1, t1, hk1, hop1⟩ := (hf0 p).1 h
          rw [← (op_inj hM hop hop1).1] at hk1
          exact Or.inl ⟨⟨p, hpf, hop⟩, hk1⟩
        · rw [h] at hop
          exact Or.inr (op_inj hM hop hq)
      · rintro (⟨⟨p, hp, hop⟩, hk⟩ | ⟨h1, h2⟩)
        · exact ⟨p, (hf' p).2 (Or.inl ((hf0 p).2 ⟨hp, k, t, hk, hop⟩)), hop⟩
        · rw [h1, h2]
          exact ⟨q, (hf' q).2 (Or.inr rfl), hq⟩
    refine ⟨f', ⟨fun e he => (app e x0).2 (Or.inl ⟨hf.1 e he, L0 n hn e he⟩), ?_, ?_⟩,
      (app m s').2 (Or.inr ⟨rfl, rfl⟩)⟩
    · intro k t t' ht ht'
      rcases (app k t).1 ht with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · rcases (app k t').1 ht' with ⟨h3, _⟩ | ⟨h3, _⟩
        · exact hf.2.1 k t t' h1 h3
        · exact (hmn (h3 ▸ h2)).elim
      · rcases (app k t').1 ht' with ⟨_, h4⟩ | ⟨_, h4⟩
        · exact (hmn (h1 ▸ h4)).elim
        · exact h2.trans h4.symm
    · intro k k' t t' hk hk' ht htt'
      rcases (app k t).1 ht with ⟨h1, h2⟩ | ⟨h1, _⟩
      · rcases h2 with h2 | h2
        · exact (app k' t').2 (Or.inl ⟨hf.2.2 k k' t t' h2 hk' h1 htt', L2 n hn k h2 k' hk'⟩)
        · rw [h2] at hk' h1
          refine (app k' t').2 (Or.inr
            ⟨hM.extensionality _ _ fun z => (hk' z).trans (hm z).symm, ?_⟩)
          rw [hf.2.1 n t s h1 hfs] at htt'
          exact (hG s).unique htt' hss'
      · rw [h1] at hk
        exact (not_mem_self hM m hk).elim
  have total : ∀ n, mem n W → ∃ s, ∃ f, Approx x0 G n f ∧ App f n s :=
    hWi (fun n => ∃ s, ∃ f, Approx x0 G n f ∧ App f n s)
      (fun e he => ⟨x0, zero e he⟩)
      (fun n m hn ih hm => by
        obtain ⟨s, hs⟩ := ih
        obtain ⟨s', hs', _⟩ := hG s
        exact ⟨s', succ n m s s' hn hm hs hs'⟩)
  obtain ⟨S, hS⟩ := repl hM W (fun n s => ∃ f, Approx x0 G n f ∧ App f n s) fun n hn => by
    obtain ⟨s, hs⟩ := total n hn
    exact ⟨s, hs, fun s' hs' => uniq n hn s' s hs' hs⟩
  obtain ⟨e, he⟩ := hM.empty
  refine ⟨S, (hS x0).2 ⟨e, hW0 e he, zero e he⟩, fun s s' hs hss' => ?_⟩
  obtain ⟨n, hn, h⟩ := (hS s).1 hs
  obtain ⟨m, hm⟩ := add_one hM n n
  exact (hS s').2 ⟨m, hWs n m hn hm, succ n m s s' hn hm h hss'⟩

/-- Every set is included in a transitive set. -/
theorem transitive_superset (hM : IsZFModel M) (x : M) :
    ∃ t, Subs x t ∧ ∀ y, mem y t → Subs y t := by
  obtain ⟨S, hxS, hS⟩ := iterate hM x (fun s u => IsUnion u s) fun s => by
    obtain ⟨u, hu⟩ := hM.union s
    exact ⟨u, hu, fun u' hu' => hM.extensionality _ _ fun z => (hu' z).trans (hu z).symm⟩
  obtain ⟨t, ht⟩ := hM.union S
  refine ⟨t, fun z hz => (ht z).2 ⟨x, hxS, hz⟩, fun y hy z hz => ?_⟩
  obtain ⟨s, hsS, hys⟩ := (ht y).1 hy
  obtain ⟨u, hu⟩ := hM.union s
  exact (ht z).2 ⟨u, hS s u hsS hu, (hu z).2 ⟨y, hys, hz⟩⟩

/-- A nonempty definable class has an `∈`-minimal member. -/
theorem class_minimal (hM : IsZFModel M) (P : M → Prop)
    [h : Def (fun v : Unit → M => P (v ()))] (hne : ∃ x, P x) :
    ∃ x, P x ∧ ∀ y, mem y x → ¬ P y := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨t, hxt, ht⟩ := transitive_superset hM x
  obtain ⟨s, hs⟩ := add_one hM t x
  obtain ⟨m, hms, hm, hmin⟩ := mem_minimal hM s P ⟨x, (hs x).2 (Or.inr rfl), hx⟩
  refine ⟨m, hm, fun y hy => hmin y hy ((hs y).2 (Or.inl ?_))⟩
  rcases (hs m).1 hms with h | h
  · exact ht m h y hy
  · exact hxt y (h ▸ hy)

/-- `∈`-induction for definable predicates. -/
theorem mem_induction (hM : IsZFModel M) (P : M → Prop)
    [h : Def (fun v : Unit → M => P (v ()))] (step : ∀ x, (∀ y, mem y x → P y) → P x) (x : M) :
    P x := by
  classical
  by_contra hx
  obtain ⟨m, hm, hmin⟩ := class_minimal hM (fun x => ¬ P x) ⟨x, hx⟩
  exact hm (step m fun y hy => not_not.1 (hmin y hy))

end ZFKit

open OMA.S_mo_483079
open FirstOrder FirstOrder.Language

namespace FourQ

variable {M : Type} [SetLanguage.Structure M]

/-- every member `a` of `x` is a covered bottom, or has a unique child which is a bottom, or is a top with two members -/
def Al (x a c w : M) : Prop :=
  (mem c x ∧ mem a c ∧ (mem w x → ¬ mem w a)) ∨
  (mem c x ∧ mem c a ∧ (mem w x → (mem w a → w = c) ∧ ¬ mem w c)) ∨
  (¬ mem c x ∧ ¬ c = a ∧ (mem w c → mem w a) ∧ (mem w a → mem w x) ∧ (mem w x → ¬ mem a w))

def Be (x Y z w : M) : Prop :=
  (mem z Y ∧ ¬ mem z x ∧ ¬ z = x) ∨
  (mem z x ∧ (mem w Y → w = x ∨ mem z w)) ∨
  (¬ mem z x ∧ ¬ mem x z ∧ ((mem w Y → w = x ∨ mem w z) ∧ (w = x ∨ mem w z → mem w Y)))

def Pi4 (x y z w : M) : Prop :=
  mem z x → (mem z y → mem w x ∧ mem w z ∧ ¬ mem w y) ∧ (¬ mem z y → mem w x ∧ mem w y ∧ mem z w)

def Th (x y z w : M) : Prop :=
  (mem y x ∧ ¬ Al x y z w) ∨ (mem x y ∧ ¬ Be x y z w) ∨ (y = x ∧ ¬ (mem z x ∧ ¬ mem w z)) ∨
  (¬ mem y x ∧ ¬ mem x y ∧ ¬ y = x ∧ Pi4 x y z w)

abbrev BF := SetLanguage.BoundedFormula Empty 4

def mR : SetLanguage.Relations 2 := ⟨rfl⟩

def mm (i j : Fin 4) : BF := Relations.boundedFormula₂ mR (Term.var (Sum.inr i)) (Term.var (Sum.inr j))
def ee (i j : Fin 4) : BF := Term.bdEqual (Term.var (Sum.inr i)) (Term.var (Sum.inr j))

theorem mm_r (i j : Fin 4) (e : Empty → M) (v : Fin 4 → M) : (mm i j).Realize e v ↔ mem (v i) (v j) := by
  unfold mm
  rw [BoundedFormula.realize_rel₂]
  rfl

theorem ee_r (i j : Fin 4) (e : Empty → M) (v : Fin 4 → M) : (ee i j).Realize e v ↔ v i = v j := by
  unfold ee
  rw [BoundedFormula.realize_bdEqual]
  rfl

def fAl : BF :=
  (mm 2 0 ⊓ (mm 1 2 ⊓ (mm 3 0).imp (mm 3 1).not)) ⊔
  ((mm 2 0 ⊓ (mm 2 1 ⊓ (mm 3 0).imp ((mm 3 1).imp (ee 3 2) ⊓ (mm 3 2).not))) ⊔
  ((mm 2 0).not ⊓ ((ee 2 1).not ⊓ ((mm 3 2).imp (mm 3 1) ⊓ ((mm 3 1).imp (mm 3 0) ⊓ (mm 3 0).imp (mm 1 3).not)))))

def fBe : BF :=
  (mm 2 1 ⊓ ((mm 2 0).not ⊓ (ee 2 0).not)) ⊔
  ((mm 2 0 ⊓ (mm 3 1).imp (ee 3 0 ⊔ mm 2 3)) ⊔
  ((mm 2 0).not ⊓ ((mm 0 2).not ⊓ ((mm 3 1).imp (ee 3 0 ⊔ mm 3 2) ⊓ (ee 3 0 ⊔ mm 3 2).imp (mm 3 1)))))

def fPi : BF :=
  (mm 2 0).imp (((mm 2 1).imp (mm 3 0 ⊓ (mm 3 2 ⊓ (mm 3 1).not))) ⊓
    ((mm 2 1).not.imp (mm 3 0 ⊓ (mm 3 1 ⊓ mm 2 3))))

def fTh : BF :=
  (mm 1 0 ⊓ fAl.not) ⊔ ((mm 0 1 ⊓ fBe.not) ⊔ ((ee 1 0 ⊓ (mm 2 0 ⊓ (mm 3 2).not).not) ⊔
    ((mm 1 0).not ⊓ ((mm 0 1).not ⊓ ((ee 1 0).not ⊓ fPi)))))

theorem fTh_r (e : Empty → M) (v : Fin 4 → M) : fTh.Realize e v ↔ Th (v 0) (v 1) (v 2) (v 3) := by
  simp only [fTh, fAl, fBe, fPi, Th, Al, Be, Pi4, BoundedFormula.realize_sup, BoundedFormula.realize_inf,
    BoundedFormula.realize_not, BoundedFormula.realize_imp, mm_r, ee_r]

/-- The sentence `∀ x, ∃ y, ∀ z, ∃ w, Th x y z w` with a quantifier-free matrix `Th`.
Call the members of a set `z` lying in `x` its children, and the members of `x` containing `z` its containers.
The type of `y` relative to `x` selects one of four alternatives. The first three say that `x` is badly shaped:
* `y ∈ x`: the member `y` is neither a childless set with a container, nor a set with exactly one child, itself
  childless, nor a subset of `x` without container and with at least two members (`Al`);
* `x ∈ y`: the set `y` without `x` is a member of `x` and a subset of `x` whose members have no common child (`Be`);
* `y = x`: the empty set is not in `x`.
The last one (`Pi4`) says that `y` solves `x`: every member of `x` in `y` has a child outside `y`, and every member of
`x` outside `y` has a container in `y`. For well-shaped `x`, solutions amount to transversals. -/
def S4 : SetLanguage.Sentence := BoundedFormula.all (BoundedFormula.ex (BoundedFormula.all (BoundedFormula.ex fTh)))

theorem S4_q : quantifiers S4 ≤ 4 := by
  decide

theorem S4_r : S4.Realize M ↔ ∀ x : M, ∃ y, ∀ z, ∃ w, Th x y z w := by
  unfold S4 Sentence.Realize Formula.Realize
  simp only [BoundedFormula.realize_all, BoundedFormula.realize_ex, fTh_r]
  rfl

end FourQ

namespace FourQ
open ZFKit
variable {M : Type} [SetLanguage.Structure M]

theorem fwd (hM : IsZFModel M) (hC : SatisfiesChoice M) (x : M) : ∃ y, ∀ z, ∃ w, Th x y z w := by
  by_contra H0
  have H : ∀ y, ∃ z, ∀ w, ¬ Th x y z w := by
    intro y
    by_contra h
    apply H0
    refine ⟨y, fun z => ?_⟩
    by_contra h2
    exact h ⟨z, fun w hw => h2 ⟨w, hw⟩⟩
  have hA : ∀ a, mem a x → ∃ c, ∀ w, Al x a c w := by
    intro a ha
    obtain ⟨c, hc⟩ := H a
    refine ⟨c, fun w => ?_⟩
    by_contra n
    exact hc w (Or.inl ⟨ha, n⟩)
  have hB : ∀ Y, mem x Y → ∃ z, ∀ w, Be x Y z w := by
    intro Y hY
    obtain ⟨c, hc⟩ := H Y
    refine ⟨c, fun w => ?_⟩
    by_contra n
    exact hc w (Or.inr (Or.inl ⟨hY, n⟩))
  have hO : ∃ o, mem o x ∧ ∀ w, ¬ mem w o := by
    obtain ⟨o, ho⟩ := H x
    have h1 : ∀ w, mem o x ∧ ¬ mem w o := by
      intro w
      by_contra n
      exact ho w (Or.inr (Or.inr (Or.inl ⟨rfl, n⟩)))
    exact ⟨o, (h1 o).1, fun w => (h1 w).2⟩
  have hD : ∀ y, ¬ mem y x → ¬ mem x y → ¬ y = x → ∃ z, ∀ w, ¬ Pi4 x y z w := by
    intro y h1 h2 h3
    obtain ⟨z, hz⟩ := H y
    exact ⟨z, fun w hw => hz w (Or.inr (Or.inr (Or.inr ⟨h1, h2, h3, hw⟩)))⟩
  obtain ⟨o, hox, ho⟩ := hO
  -- the three kinds of members of x
  have T : ∀ a, mem a x →
      ((∀ w, mem w x → ¬ mem w a) ∧ ∃ c, mem c x ∧ mem a c) ∨
      (∃ c, mem c x ∧ mem c a ∧ (∀ w, mem w x → mem w a → w = c) ∧ ∀ w, mem w x → ¬ mem w c) ∨
      (∃ r s, r ≠ s ∧ mem r a ∧ mem s a ∧ (∀ w, mem w a → mem w x) ∧ ∀ w, mem w x → ¬ mem a w) := by
    intro a ha
    obtain ⟨c, hc⟩ := hA a ha
    by_cases h1 : mem c x
    · by_cases h2 : mem a c
      · left
        refine ⟨fun w hw hwa => ?_, c, h1, h2⟩
        rcases hc w with h | h | h
        · exact h.2.2 hw hwa
        · exact no_two_cycle hM a c h2 h.2.1
        · exact h.1 h1
      · right; left
        have h3 : ∀ w, mem c a ∧ (mem w x → (mem w a → w = c) ∧ ¬ mem w c) := by
          intro w
          rcases hc w with h | h | h
          · exact absurd h.2.1 h2
          · exact h.2
          · exact absurd h1 h.1
        exact ⟨c, h1, (h3 c).1, fun w hw => ((h3 w).2 hw).1, fun w hw => ((h3 w).2 hw).2⟩
    · right; right
      have h3 : ∀ w, ¬ c = a ∧ (mem w c → mem w a) ∧ (mem w a → mem w x) ∧ (mem w x → ¬ mem a w) := by
        intro w
        rcases hc w with h | h | h
        · exact absurd h.1 h1
        · exact absurd h.1 h1
        · exact h.2
      have hs : ∃ s, mem s c := by
        by_contra n
        apply h1
        have : c = o := hM.extensionality _ _ (fun w =>
          ⟨fun h => absurd ⟨w, h⟩ n, fun h => absurd h (ho w)⟩)
        rw [this]; exact hox
      have hr : ∃ r, mem r a ∧ ¬ mem r c := by
        by_contra n
        apply (h3 c).1
        refine hM.extensionality _ _ (fun w => ⟨(h3 w).2.1, fun h => ?_⟩)
        by_contra n2
        exact n ⟨w, h, n2⟩
      obtain ⟨s, hs⟩ := hs
      obtain ⟨r, hr, hrc⟩ := hr
      exact ⟨r, s, fun h => hrc (h ▸ hs), hr, (h3 s).2.1 hs, fun w => (h3 w).2.2.1, fun w => (h3 w).2.2.2⟩
  -- members of a top of the third kind have a common child, a bottom
  have F : ∀ a, mem a x → (∀ w, mem w a → mem w x) → (∃ r, mem r a) →
      ∃ v, mem v x ∧ (∀ w, mem w x → ¬ mem w v) ∧ ∀ w, mem w a → mem v w := by
    intro a ha hsub hne
    obtain ⟨Y, hY⟩ := add_one hM a x
    obtain ⟨z, hz⟩ := hB Y ((hY x).2 (Or.inr rfl))
    have hxa : ¬ mem x a := fun h => no_two_cycle hM x a h ha
    have hv : ∃ v, mem v x ∧ ∀ w, mem w a → mem v w := by
      by_cases h1 : mem z x
      · refine ⟨z, h1, fun w hw => ?_⟩
        rcases hz w with h | h | h
        · exact absurd h1 h.2.1
        · rcases h.2 ((hY w).2 (Or.inl hw)) with h | h
          · exact absurd (h ▸ hw) hxa
          · exact h
        · exact absurd h1 h.1
      · exfalso
        by_cases h2 : mem z Y ∧ ¬ z = x
        · rcases (hY z).1 h2.1 with h | h
          · exact h1 (hsub z h)
          · exact h2.2 h
        · have h3 : ∀ w, ¬ mem x z ∧ ((mem w Y → w = x ∨ mem w z) ∧ (w = x ∨ mem w z → mem w Y)) := by
            intro w
            rcases hz w with h | h | h
            · exact absurd ⟨h.1, h.2.2⟩ h2
            · exact absurd h.1 h1
            · exact h.2
          have : z = a := by
            refine hM.extensionality _ _ (fun w => ⟨fun h => ?_, fun h => ?_⟩)
            · rcases (hY w).1 ((h3 w).2.2 (Or.inr h)) with h' | h'
              · exact h'
              · exact absurd (h' ▸ h) (h3 w).1
            · rcases (h3 w).2.1 ((hY w).2 (Or.inl h)) with h' | h'
              · exact absurd (h' ▸ h) hxa
              · exact h'
          exact h1 (this ▸ ha)
    obtain ⟨v, hvx, hv⟩ := hv
    refine ⟨v, hvx, ?_, hv⟩
    obtain ⟨r, hr⟩ := hne
    rcases T r (hsub r hr) with h | ⟨c, hcx, hcr, h1, h2⟩ | ⟨_, _, _, _, _, _, h⟩
    · exact absurd (hv r hr) (h.1 v hvx)
    · rw [h1 v hvx (hv r hr)]; exact h2
    · exact absurd hr (h a ha)
  -- a transversal of the families of containers of bottoms
  obtain ⟨Px, hPx⟩ := powerset hM x
  obtain ⟨Fam, hFam⟩ := sep hM Px (fun U => ∃ v, mem v x ∧ (∀ w, mem w x → ¬ mem w v) ∧
    ∀ w, mem w U ↔ mem w x ∧ mem v w)
  have hb : ∃ b, ∀ v, mem v x → (∀ w, mem w x → ¬ mem w v) →
      ∃ w, (mem w x ∧ mem v w ∧ mem w b) ∧ ∀ w', mem w' x → mem v w' → mem w' b → w' = w := by
    obtain ⟨b, hb⟩ := hC Fam (by
      intro U hU
      obtain ⟨_, v, hv, hvb, hUv⟩ := (hFam U).1 hU
      rcases T v hv with h | ⟨c, hcx, hcr, _, _⟩ | ⟨r, _, _, hr, _, hs, _⟩
      · obtain ⟨c, hc, hvc⟩ := h.2
        exact ⟨c, (hUv c).2 ⟨hc, hvc⟩⟩
      · exact absurd hcr (hvb c hcx)
      · exact absurd hr (hvb r (hs r hr))) (by
      intro U U' hU hU' hne z hz hz'
      obtain ⟨_, v, hv, hvb, hUv⟩ := (hFam U).1 hU
      obtain ⟨_, v', hv', hvb', hUv'⟩ := (hFam U').1 hU'
      obtain ⟨hzx, hvz⟩ := (hUv z).1 hz
      obtain ⟨_, hvz'⟩ := (hUv' z).1 hz'
      have hvv : v = v' := by
        rcases T z hzx with h | ⟨c, hcx, hcr, h1, _⟩ | ⟨r, _, _, hr, _, hs, _⟩
        · exact absurd hvz (h.1 v hv)
        · rw [h1 v hv hvz, h1 v' hv' hvz']
        · obtain ⟨c, hc, _, hc'⟩ := F z hzx hs ⟨r, hr⟩
          exact absurd (hc' v hvz) (hvb c hc)
      subst hvv
      exact hne (hM.extensionality _ _ (fun w => (hUv w).trans (hUv' w).symm)))
    refine ⟨b, fun v hv hvb => ?_⟩
    obtain ⟨U, hU⟩ := sep hM x (fun w => mem v w)
    obtain ⟨w, ⟨hw, hwb⟩, hun⟩ := hb U ((hFam U).2 ⟨(hPx U).2 (fun z hz => ((hU z).1 hz).1), v, hv, hvb, hU⟩)
    exact ⟨w, ⟨((hU w).1 hw).1, ((hU w).1 hw).2, hwb⟩, fun w' h1 h2 h3 => hun w' ⟨(hU w').2 ⟨h1, h2⟩, h3⟩⟩
  obtain ⟨b, hb⟩ := hb
  obtain ⟨y, hy⟩ := sep hM x (fun a => (∀ d, mem d x → ¬ mem a d) ∨ (mem a b ∧ ∃ v, mem v x ∧ mem v a))
  have hobot : ∀ w, mem w x → ¬ mem w o := fun w _ => ho w
  obtain ⟨g, ⟨hgx, hog, hgb⟩, _⟩ := hb o hox hobot
  have hgy : mem g y := (hy g).2 ⟨hgx, Or.inr ⟨hgb, o, hox, hog⟩⟩
  have hoy : ¬ mem o y := by
    intro h
    rcases ((hy o).1 h).2 with h | ⟨_, v, _, h⟩
    · exact h g hgx hog
    · exact ho v h
  have hxy : ¬ mem x y := fun h => not_mem_self hM x ((hy x).1 h).1
  have hyx : ¬ y = x := fun h => hoy (h ▸ hox)
  have hynx : ¬ mem y x := by
    intro h
    rcases T y h with h1 | ⟨c, hcx, hcy, h1, h2⟩ | ⟨_, _, _, _, _, _, h1⟩
    · exact h1.1 g hgx hgy
    · exact h2 o hox (h1 g hgx hgy ▸ hog)
    · exact not_mem_self hM y ((hy y).2 ⟨h, Or.inl h1⟩)
  obtain ⟨z, hz⟩ := hD y hynx hxy hyx
  have hzx : mem z x := by
    by_contra n
    exact hz z (fun h => absurd h n)
  by_cases hzy : mem z y
  · -- a child outside y
    have key : ∀ w, mem w x → mem w z → mem w y := by
      intro w h1 h2
      by_contra n
      exact hz w (fun _ => ⟨fun _ => ⟨h1, h2, n⟩, fun h => absurd hzy h⟩)
    rcases T z hzx with h | ⟨c, hcx, hcz, _, h2⟩ | ⟨r, s, hrs, hr, hs, hsub, _⟩
    · rcases ((hy z).1 hzy).2 with h' | ⟨_, v, hv, h'⟩
      · obtain ⟨c, hc, hzc⟩ := h.2
        exact h' c hc hzc
      · exact h.1 v hv h'
    · rcases ((hy c).1 (key c hcx hcz)).2 with h' | ⟨_, v, hv, h'⟩
      · exact h' z hzx hcz
      · exact h2 v hv h'
    · obtain ⟨v, hv, hvb, hvall⟩ := F z hzx hsub ⟨r, hr⟩
      obtain ⟨w, _, hun⟩ := hb v hv hvb
      have inb : ∀ q, mem q z → mem q b := by
        intro q hq
        rcases ((hy q).1 (key q (hsub q hq) hq)).2 with h' | h'
        · exact absurd hq (h' z hzx)
        · exact h'.1
      exact hrs ((hun r (hsub r hr) (hvall r hr) (inb r hr)).trans
        (hun s (hsub s hs) (hvall s hs) (inb s hs)).symm)
  · -- a container inside y
    have key : ∀ w, mem w x → mem z w → ¬ mem w y := by
      intro w h1 h2 h3
      exact hz w (fun _ => ⟨fun h => absurd h hzy, fun _ => ⟨h1, h3, h2⟩⟩)
    have hnt : ∃ d, mem d x ∧ mem z d := by
      by_contra n
      exact hzy ((hy z).2 ⟨hzx, Or.inl (fun d h1 h2 => n ⟨d, h1, h2⟩)⟩)
    obtain ⟨d, hd, hzd⟩ := hnt
    rcases T z hzx with h | ⟨c, hcx, hcz, _, h2⟩ | ⟨_, _, _, _, _, _, h⟩
    · obtain ⟨w, ⟨hw, hzw, hwb⟩, _⟩ := hb z hzx h.1
      exact key w hw hzw ((hy w).2 ⟨hw, Or.inr ⟨hwb, z, hzx, hzw⟩⟩)
    · rcases T d hd with h' | ⟨c', hc', _, h3, h4⟩ | ⟨_, _, _, _, _, _, h'⟩
      · exact h'.1 z hzx hzd
      · rw [← h3 z hzx hzd] at h4
        exact h4 c hcx hcz
      · exact key d hd hzd ((hy d).2 ⟨hd, Or.inl h'⟩)
    · exact h d hd hzd

end FourQ

namespace FourQ
open ZFKit
variable {M : Type} [SetLanguage.Structure M]

theorem bwd (hM : IsZFModel M) (hS : ∀ x : M, ∃ y, ∀ z, ∃ w, Th x y z w) : SatisfiesChoice M := by
  intro a hne hdis
  choose pr hpr using hM.pairing
  obtain ⟨o, ho⟩ := hM.empty
  obtain ⟨ua, hua⟩ := hM.union a
  obtain ⟨pua, hpua⟩ := powerset hM ua
  obtain ⟨t, htsub, htt⟩ := transitive_superset hM (pr a pua)
  have hat : mem a t := htsub a ((hpr _ _ _).2 (Or.inl rfl))
  have hpt : mem pua t := htsub pua ((hpr _ _ _).2 (Or.inr rfl))
  have hut : ∀ u, mem u a → mem u t := fun u hu => htt a hat u hu
  have hsg : ∀ u p, mem u a → mem p u → mem (pr p p) t := by
    intro u p hu hp
    apply htt pua hpt
    refine (hpua _).2 (fun z hz => ?_)
    have : z = p := by rcases (hpr _ _ _).1 hz with h | h <;> exact h
    rw [this]
    exact (hua p).2 ⟨u, hu, hp⟩
  have htself : ¬ mem t t := not_mem_self hM t
  have hto : ¬ t = o := fun h => ho a (h ▸ hat)
  -- the coded objects
  obtain ⟨V, hVdef⟩ : ∃ V : M → M, V = fun u => pr t u := ⟨_, rfl⟩
  obtain ⟨A, hAdef⟩ : ∃ A : M → M → M, A = fun u p => pr (V u) (pr p p) := ⟨_, rfl⟩
  obtain ⟨e, hedef⟩ : ∃ e : M, e = pr o t := ⟨_, rfl⟩
  have hV : ∀ u z, mem z (V u) ↔ z = t ∨ z = u := by intro u z; rw [hVdef]; exact hpr _ _ _
  have hA : ∀ u p z, mem z (A u p) ↔ z = V u ∨ z = pr p p := by intro u p z; rw [hAdef]; exact hpr _ _ _
  have he : ∀ z, mem z e ↔ z = o ∨ z = t := by intro z; rw [hedef]; exact hpr _ _ _
  have RV : ∀ z u, (∀ y, mem y z ↔ y = t ∨ y = u) ↔ z = V u := by
    intro z u
    exact ⟨fun h => hM.extensionality _ _ (fun y => (h y).trans (hV u y).symm), fun h => h ▸ hV u⟩
  have RA : ∀ z u p, (∃ v s, (∀ y, mem y v ↔ y = t ∨ y = u) ∧ (∀ y, mem y s ↔ y = p ∨ y = p) ∧
      ∀ y, mem y z ↔ y = v ∨ y = s) ↔ z = A u p := by
    intro z u p
    constructor
    · rintro ⟨v, s, h1, h2, h3⟩
      have hs : s = pr p p := hM.extensionality _ _ (fun y => (h2 y).trans (hpr _ _ _).symm)
      rw [(RV v u).1 h1, hs] at h3
      exact hM.extensionality _ _ (fun y => (h3 y).trans (hA u p y).symm)
    · intro h
      exact ⟨V u, pr p p, hV u, hpr p p, h ▸ hA u p⟩
  -- the big ambient sets
  obtain ⟨W0, hW0⟩ := add_one hM t t
  obtain ⟨W1, hW1⟩ := powerset hM W0
  obtain ⟨W2, hW2⟩ := union2 hM W1 W0
  obtain ⟨W3, hW3⟩ := powerset hM W2
  obtain ⟨W4, hW4⟩ := powerset hM W3
  have V1 : ∀ u, mem u a → mem (V u) W1 := by
    intro u hu
    refine (hW1 _).2 (fun z hz => (hW0 z).2 ?_)
    rcases (hV u z).1 hz with h | h
    · exact Or.inr h
    · exact Or.inl (h ▸ hut u hu)
  have A3 : ∀ u p, mem u a → mem p u → mem (A u p) W3 := by
    intro u p hu hp
    refine (hW3 _).2 (fun z hz => (hW2 z).2 ?_)
    rcases (hA u p z).1 hz with h | h
    · exact Or.inl (h ▸ V1 u hu)
    · exact Or.inr (h ▸ (hW0 _).2 (Or.inl (hsg u p hu hp)))
  have F4 : ∀ u p q, mem u a → mem p u → mem q u → mem (pr (A u p) (A u q)) W4 := by
    intro u p q hu hp hq
    refine (hW4 _).2 (fun z hz => ?_)
    rcases (hpr _ _ z).1 hz with h | h
    · exact h ▸ A3 u p hu hp
    · exact h ▸ A3 u q hu hq
  obtain ⟨X1, hX1⟩ := sep hM W1 (fun z => ∃ u, mem u a ∧ ∀ y, mem y z ↔ y = t ∨ y = u)
  obtain ⟨X2, hX2⟩ := sep hM W3 (fun z => ∃ u, mem u a ∧ ∃ p, mem p u ∧
    ∃ v s, (∀ y, mem y v ↔ y = t ∨ y = u) ∧ (∀ y, mem y s ↔ y = p ∨ y = p) ∧ ∀ y, mem y z ↔ y = v ∨ y = s)
  obtain ⟨X3, hX3⟩ := sep hM W4 (fun z => ∃ u, mem u a ∧ ∃ p, mem p u ∧ ∃ q, mem q u ∧ ¬ p = q ∧ ∃ k l,
    (∃ v s, (∀ y, mem y v ↔ y = t ∨ y = u) ∧ (∀ y, mem y s ↔ y = p ∨ y = p) ∧ ∀ y, mem y k ↔ y = v ∨ y = s) ∧
    (∃ v s, (∀ y, mem y v ↔ y = t ∨ y = u) ∧ (∀ y, mem y s ↔ y = q ∨ y = q) ∧ ∀ y, mem y l ↔ y = v ∨ y = s) ∧
    ∀ y, mem y z ↔ y = k ∨ y = l)
  obtain ⟨Y1, hY1⟩ := union2 hM (pr o e) X1
  obtain ⟨Y2, hY2⟩ := union2 hM Y1 X2
  obtain ⟨x, hx0⟩ := union2 hM Y2 X3
  have hx : ∀ z, mem z x ↔ z = o ∨ z = e ∨ (∃ u, mem u a ∧ z = V u) ∨
      (∃ u, mem u a ∧ ∃ p, mem p u ∧ z = A u p) ∨
      (∃ u, mem u a ∧ ∃ p, mem p u ∧ ∃ q, mem q u ∧ ¬ p = q ∧ z = pr (A u p) (A u q)) := by
    intro z
    rw [hx0, hY2, hY1, hpr, hX1, hX2, hX3]
    constructor
    · rintro ((((h | h) | ⟨_, u, hu, h⟩) | ⟨_, u, hu, p, hp, h⟩) | ⟨_, u, hu, p, hp, q, hq, hpq, k, l, hk, hl, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr (Or.inl ⟨u, hu, (RV z u).1 h⟩))
      · exact Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, p, hp, (RA z u p).1 h⟩)))
      · refine Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, p, hp, q, hq, hpq, ?_⟩)))
        rw [(RA k u p).1 hk, (RA l u q).1 hl] at h
        exact hM.extensionality _ _ (fun y => (h y).trans (hpr _ _ y).symm)
    · rintro (h | h | ⟨u, hu, h⟩ | ⟨u, hu, p, hp, h⟩ | ⟨u, hu, p, hp, q, hq, hpq, h⟩)
      · exact Or.inl (Or.inl (Or.inl (Or.inl h)))
      · exact Or.inl (Or.inl (Or.inl (Or.inr h)))
      · exact Or.inl (Or.inl (Or.inr ⟨h ▸ V1 u hu, u, hu, (RV z u).2 h⟩))
      · exact Or.inl (Or.inr ⟨h ▸ A3 u p hu hp, u, hu, p, hp, (RA z u p).2 h⟩)
      · refine Or.inr ⟨h ▸ F4 u p q hu hp hq, u, hu, p, hp, q, hq, hpq, A u p, A u q,
          (RA _ u p).2 rfl, (RA _ u q).2 rfl, ?_⟩
        rw [h]; exact hpr _ _
  have xo : mem o x := (hx o).2 (Or.inl rfl)
  have xe : mem e x := (hx e).2 (Or.inr (Or.inl rfl))
  have xV : ∀ u, mem u a → mem (V u) x := fun u hu => (hx _).2 (Or.inr (Or.inr (Or.inl ⟨u, hu, rfl⟩)))
  have xA : ∀ u p, mem u a → mem p u → mem (A u p) x := fun u p hu hp =>
    (hx _).2 (Or.inr (Or.inr (Or.inr (Or.inl ⟨u, hu, p, hp, rfl⟩))))
  have xF : ∀ u p q, mem u a → mem p u → mem q u → ¬ p = q → mem (pr (A u p) (A u q)) x :=
    fun u p q hu hp hq hpq => (hx _).2 (Or.inr (Or.inr (Or.inr (Or.inr ⟨u, hu, p, hp, q, hq, hpq, rfl⟩))))
  have tV : ∀ u, mem t (V u) := fun u => (hV u t).2 (Or.inl rfl)
  have te : mem t e := (he t).2 (Or.inr rfl)
  have VA : ∀ u p, mem (V u) (A u p) := fun u p => (hA u p _).2 (Or.inl rfl)
  have sA : ∀ u p, mem (pr p p) (A u p) := fun u p => (hA u p _).2 (Or.inr rfl)
  have nVt : ∀ u, ¬ mem (V u) t := fun u h => no_two_cycle hM _ _ h (tV u)
  have nAt : ∀ u p, ¬ mem (A u p) t := fun u p h => nVt u (htt _ h _ (VA u p))
  have nFt : ∀ u p q, ¬ mem (pr (A u p) (A u q)) t := fun u p q h =>
    nAt u p (htt _ h _ ((hpr _ _ _).2 (Or.inl rfl)))
  have xt : ∀ z, mem z x → mem z t → z = o := by
    intro z hz hzt
    rcases (hx z).1 hz with h | h | ⟨u, _, h⟩ | ⟨u, _, p, _, h⟩ | ⟨u, _, p, _, q, _, _, h⟩
    · exact h
    · exact (no_two_cycle hM _ _ te (h ▸ hzt)).elim
    · exact absurd (h ▸ hzt) (nVt u)
    · exact absurd (h ▸ hzt) (nAt u p)
    · exact absurd (h ▸ hzt) (nFt u p q)
  have ntA : ∀ u p, mem u a → mem p u → ¬ mem t (A u p) := by
    intro u p hu hp h
    rcases (hA u p t).1 h with h | h
    · exact htself (h ▸ tV u : mem t t)
    · exact htself (by have := hsg u p hu hp; rwa [← h] at this)
  have nVA : ∀ u u' p', mem u' a → mem p' u' → ¬ V u = A u' p' := by
    intro u u' p' hu' hp' h
    exact ntA u' p' hu' hp' (h ▸ tV u)
  have tnx : ¬ mem t x := by
    intro hz
    rcases (hx t).1 hz with h | h | ⟨u, _, h⟩ | ⟨u, _, p, _, h⟩ | ⟨u, _, p, _, q, _, _, h⟩
    · exact hto h
    · exact htself (by have := te; rwa [← h] at this)
    · exact htself (by have := tV u; rwa [← h] at this)
    · have := VA u p
      rw [← h] at this
      exact nVt u this
    · have : mem (A u p) t := by rw [h]; exact (hpr _ _ _).2 (Or.inl rfl)
      exact nAt u p this
  have unx : ∀ u, mem u a → ¬ mem u x := by
    intro u hu h
    obtain ⟨p, hp⟩ := hne u hu
    have := xt u h (hut u hu)
    exact ho p (this ▸ hp)
  have snx : ∀ u p, mem u a → mem p u → ¬ mem (pr p p) x := by
    intro u p hu hp h
    have := xt _ h (hsg u p hu hp)
    exact ho p (this ▸ (hpr p p p).2 (Or.inl rfl))
  -- children
  have cV : ∀ u, mem u a → ∀ w, mem w x → ¬ mem w (V u) := by
    intro u hu w hw h
    rcases (hV u w).1 h with h | h
    · exact tnx (h ▸ hw)
    · exact unx u hu (h ▸ hw)
  have cA : ∀ u p, mem u a → mem p u → ∀ w, mem w x → mem w (A u p) → w = V u := by
    intro u p hu hp w hw h
    rcases (hA u p w).1 h with h | h
    · exact h
    · exact absurd (h ▸ hw) (snx u p hu hp)
  have ce : ∀ w, mem w x → mem w e → w = o := by
    intro w hw h
    rcases (he w).1 h with h | h
    · exact h
    · exact absurd (h ▸ hw) tnx
  have pl : ∀ c d, mem c (pr c d) := fun c d => (hpr _ _ _).2 (Or.inl rfl)
  have pR : ∀ c d, mem d (pr c d) := fun c d => (hpr _ _ _).2 (Or.inr rfl)
  have Fo : ∀ c d, ¬ pr c d = o := fun c d h => ho c (h ▸ pl c d)
  -- anything containing a code `A` is not contained in a member of x
  have FA : ∀ u p, mem u a → mem p u → ∀ f, mem (A u p) f → ∀ w, mem w x → mem f x → ¬ mem f w := by
    intro u p hu hp f hf w hw hfx h
    have hfo : ¬ f = o := fun h' => ho _ (h' ▸ hf)
    have hfV : ∀ u', mem u' a → ¬ f = V u' := fun u' hu' h' => cV u' hu' _ (xA u p hu hp) (h' ▸ hf)
    have hfA : ∀ u' p', mem u' a → mem p' u' → ¬ f = A u' p' := fun u' p' hu' hp' h' =>
      nVA u' u p hu hp (cA u' p' hu' hp' _ (xA u p hu hp) (h' ▸ hf)).symm
    rcases (hx w).1 hw with h1 | h1 | ⟨u', hu', h1⟩ | ⟨u', hu', p', hp', h1⟩ | ⟨u', hu', p', hp', q', hq', _, h1⟩
    · exact ho _ (h1 ▸ h)
    · exact hfo (ce f hfx (h1 ▸ h))
    · exact cV u' hu' f hfx (h1 ▸ h)
    · exact hfV u' hu' (cA u' p' hu' hp' f hfx (h1 ▸ h))
    · rcases (hpr _ _ _).1 (h1 ▸ h) with h2 | h2
      · exact hfA u' p' hu' hp' h2
      · exact hfA u' q' hu' hq' h2
  have Ainj : ∀ u p u' q, mem u a → mem p u → mem u' a → mem q u' → A u p = A u' q → p = q := by
    intro u p u' q hu hp hu' hq h
    have h1 : mem (pr p p) (A u' q) := h ▸ sA u p
    rcases (hA u' q _).1 h1 with h2 | h2
    · exact absurd (h2 ▸ hsg u p hu hp) (nVt u')
    · have h3 : mem p (pr q q) := h2 ▸ pl p p
      rcases (hpr _ _ _).1 h3 with h4 | h4 <;> exact h4
  -- the bad alternatives fail
  have goodA : ∀ y, mem y x → ∃ c, ∀ w, Al x y c w := by
    intro y hy
    rcases (hx y).1 hy with h | h | ⟨u, hu, h⟩ | ⟨u, hu, p, hp, h⟩ | ⟨u, hu, p, hp, q, hq, hpq, h⟩
    · subst h
      exact ⟨e, fun w => Or.inl ⟨xe, (he _).2 (Or.inl rfl), fun _ => ho w⟩⟩
    · subst h
      exact ⟨o, fun w => Or.inr (Or.inl ⟨xo, (he _).2 (Or.inl rfl), fun hw => ⟨ce w hw, ho w⟩⟩)⟩
    · subst h
      obtain ⟨p, hp⟩ := hne u hu
      exact ⟨A u p, fun w => Or.inl ⟨xA u p hu hp, VA u p, cV u hu w⟩⟩
    · subst h
      exact ⟨V u, fun w => Or.inr (Or.inl ⟨xV u hu, VA u p, fun hw => ⟨cA u p hu hp w hw, cV u hu w hw⟩⟩)⟩
    · refine ⟨pr (A u p) (A u p), fun w => Or.inr (Or.inr ⟨?_, ?_, ?_, ?_, ?_⟩)⟩
      · intro hc
        rcases (hx _).1 hc with h1 | h1 | ⟨u', hu', h1⟩ | ⟨u', hu', p', hp', h1⟩ | ⟨u', hu', p', hp', q', hq', hpq', h1⟩
        · exact Fo _ _ h1
        · have h2 := ce _ (xA u p hu hp) (h1 ▸ pl (A u p) (A u p))
          exact ho _ (h2 ▸ VA u p)
        · exact cV u' hu' _ (xA u p hu hp) (h1 ▸ pl (A u p) (A u p))
        · exact nVA u' u p hu hp (cA u' p' hu' hp' _ (xA u p hu hp) (h1 ▸ pl (A u p) (A u p))).symm
        · have e1 : A u' p' = A u p := by
            rcases (hpr _ _ _).1 (h1 ▸ pl (A u' p') (A u' q') : mem (A u' p') (pr (A u p) (A u p))) with h2 | h2 <;> exact h2
          have e2 : A u' q' = A u p := by
            rcases (hpr _ _ _).1 (h1 ▸ pR (A u' p') (A u' q') : mem (A u' q') (pr (A u p) (A u p))) with h2 | h2 <;> exact h2
          exact hpq' (Ainj u' p' u' q' hu' hp' hu' hq' (e1.trans e2.symm))
      · intro hc
        have h1 : mem (A u q) (pr (A u p) (A u p)) := by rw [hc, h]; exact pR _ _
        have h2 : A u q = A u p := by rcases (hpr _ _ _).1 h1 with h2 | h2 <;> exact h2
        exact hpq (Ainj u q u p hu hq hu hp h2).symm
      · intro hw
        have h2 : w = A u p := by rcases (hpr _ _ _).1 hw with h2 | h2 <;> exact h2
        rw [h2, h]; exact pl _ _
      · intro hw
        rw [h] at hw
        rcases (hpr _ _ _).1 hw with h2 | h2
        · rw [h2]; exact xA u p hu hp
        · rw [h2]; exact xA u q hu hq
      · intro hw
        exact FA u p hu hp y (by rw [h]; exact pl _ _) w hw hy
  have goodB : ∀ Y, mem x Y → ∃ z, ∀ w, Be x Y z w := by
    intro Y _
    by_cases h0 : ∃ z, mem z Y ∧ ¬ mem z x ∧ ¬ z = x
    · obtain ⟨z, hz⟩ := h0
      exact ⟨z, fun _ => Or.inl hz⟩
    have h1 : ∀ z, mem z Y → z = x ∨ mem z x := by
      intro z hz
      by_contra n
      exact h0 ⟨z, hz, fun h => n (Or.inr h), fun h => n (Or.inl h)⟩
    obtain ⟨Y', hY'⟩ := inter2 hM x Y
    by_cases h2 : mem Y' x
    · rcases (hx Y').1 h2 with h | h | ⟨u, hu, h⟩ | ⟨u, hu, p, hp, h⟩ | ⟨u, hu, p, hp, q, hq, hpq, h⟩
      · refine ⟨o, fun w => Or.inr (Or.inl ⟨xo, fun hw => ?_⟩)⟩
        rcases h1 w hw with h3 | h3
        · exact Or.inl h3
        · exact absurd ((hY' w).2 ⟨h3, hw⟩) (h ▸ ho w)
      · exact absurd ((hY' t).1 (h ▸ te)).1 tnx
      · exact absurd ((hY' t).1 (h ▸ tV u)).1 tnx
      · exact absurd ((hY' _).1 (h ▸ sA u p)).1 (snx u p hu hp)
      · refine ⟨V u, fun w => Or.inr (Or.inl ⟨xV u hu, fun hw => ?_⟩)⟩
        rcases h1 w hw with h3 | h3
        · exact Or.inl h3
        · have h4 : mem w (pr (A u p) (A u q)) := h ▸ (hY' w).2 ⟨h3, hw⟩
          rcases (hpr _ _ _).1 h4 with h5 | h5
          · rw [h5]; exact Or.inr (VA u p)
          · rw [h5]; exact Or.inr (VA u q)
    · refine ⟨Y', fun w => Or.inr (Or.inr ⟨h2, fun h => not_mem_self hM x ((hY' x).1 h).1, fun hw => ?_, fun hw => ?_⟩)⟩
      · rcases h1 w hw with h3 | h3
        · exact Or.inl h3
        · exact Or.inr ((hY' w).2 ⟨h3, hw⟩)
      · rcases hw with h3 | h3
        · rw [h3]; assumption
        · exact ((hY' w).1 h3).2
  -- the solution given by the sentence
  obtain ⟨y, hy⟩ := hS x
  have hπ : ∀ z, ∃ w, Pi4 x y z w := by
    have c1 : ¬ mem y x := by
      intro h
      obtain ⟨c, hc⟩ := goodA y h
      obtain ⟨w, hw⟩ := hy c
      rcases hw with h' | h' | h' | h'
      · exact h'.2 (hc w)
      · exact no_two_cycle hM _ _ h h'.1
      · exact not_mem_self hM x (by have := h; rwa [h'.1] at this)
      · exact h'.1 h
    have c2 : ¬ mem x y := by
      intro h
      obtain ⟨c, hc⟩ := goodB y h
      obtain ⟨w, hw⟩ := hy c
      rcases hw with h' | h' | h' | h'
      · exact c1 h'.1
      · exact h'.2 (hc w)
      · exact not_mem_self hM x (by have := h; rwa [h'.1] at this)
      · exact h'.2.1 h
    have c3 : ¬ y = x := by
      intro h
      obtain ⟨w, hw⟩ := hy o
      rcases hw with h' | h' | h' | h'
      · exact c1 h'.1
      · exact c2 h'.1
      · exact h'.2 ⟨xo, ho w⟩
      · exact h'.2.2.1 h
    intro z
    obtain ⟨w, hw⟩ := hy z
    rcases hw with h' | h' | h' | h'
    · exact absurd h'.1 c1
    · exact absurd h'.1 c2
    · exact absurd h'.1 c3
    · exact ⟨w, h'.2.2.2⟩
  obtain ⟨b, hb⟩ := sep hM ua (fun p => ∃ u, mem u a ∧ mem p u ∧ ∃ k, mem k y ∧
    ∃ v s, (∀ y, mem y v ↔ y = t ∨ y = u) ∧ (∀ y, mem y s ↔ y = p ∨ y = p) ∧ ∀ y, mem y k ↔ y = v ∨ y = s)
  have hb' : ∀ u p, mem u a → mem p u → (mem p b ↔ mem (A u p) y) := by
    intro u p hu hp
    rw [hb]
    constructor
    · rintro ⟨_, u', hu', hp', k, hk, h⟩
      have h1 := (RA k u' p).1 h
      have h2 : u' = u := by
        by_contra n
        exact hdis u' u hu' hu n p hp' hp
      rw [← h2, ← h1]; exact hk
    · intro h
      exact ⟨(hua p).2 ⟨u, hu, hp⟩, u, hu, hp, A u p, h, (RA _ u p).2 rfl⟩
  refine ⟨b, fun u hu => ?_⟩
  have hex : ∃ p, mem p u ∧ mem (A u p) y := by
    obtain ⟨w, hw⟩ := hπ (V u)
    have hw := hw (xV u hu)
    by_cases h : mem (V u) y
    · obtain ⟨h1, h2, _⟩ := hw.1 h
      exact absurd h2 (cV u hu w h1)
    · obtain ⟨h1, h2, h3⟩ := hw.2 h
      rcases (hx w).1 h1 with h4 | h4 | ⟨u', hu', h4⟩ | ⟨u', hu', p', hp', h4⟩ | ⟨u', hu', p', hp', q', hq', _, h4⟩
      · exact absurd h3 (h4 ▸ ho _)
      · have h5 := ce _ (xV u hu) (h4 ▸ h3)
        exact absurd (h5 ▸ tV u) (ho t)
      · exact absurd (h4 ▸ h3) (cV u' hu' _ (xV u hu))
      · have h5 := cA u' p' hu' hp' _ (xV u hu) (h4 ▸ h3)
        have h6 : mem u (V u') := h5 ▸ (hV u u).2 (Or.inr rfl)
        rcases (hV u' u).1 h6 with h7 | h7
        · exact absurd (h7 ▸ hut u hu) htself
        · subst h7
          exact ⟨p', hp', h4 ▸ h2⟩
      · rcases (hpr _ _ _).1 (h4 ▸ h3) with h5 | h5
        · exact absurd h5 (nVA u u' p' hu' hp')
        · exact absurd h5 (nVA u u' q' hu' hq')
  obtain ⟨p, hp, hpy⟩ := hex
  refine ⟨p, ⟨hp, (hb' u p hu hp).2 hpy⟩, ?_⟩
  rintro q ⟨hq, hqb⟩
  have hqy := (hb' u q hu hq).1 hqb
  by_contra hqp
  have hF := xF u q p hu hq hp hqp
  obtain ⟨w, hw⟩ := hπ (pr (A u q) (A u p))
  have hw := hw hF
  by_cases h : mem (pr (A u q) (A u p)) y
  · obtain ⟨_, h2, h3⟩ := hw.1 h
    rcases (hpr _ _ _).1 h2 with h4 | h4
    · exact h3 (h4 ▸ hqy)
    · exact h3 (h4 ▸ hpy)
  · obtain ⟨h1, _, h3⟩ := hw.2 h
    exact FA u q hu hq _ (pl _ _) w h1 hF h3

end FourQ

theorem OMA.solution : type_of% @OMA.S_mo_483079.main :=
  ⟨FourQ.S4, FourQ.S4_q, fun _ _ hM =>
    FourQ.S4_r.trans ⟨fun h => FourQ.bwd hM h, fun hC x => FourQ.fwd hM hC x⟩⟩
