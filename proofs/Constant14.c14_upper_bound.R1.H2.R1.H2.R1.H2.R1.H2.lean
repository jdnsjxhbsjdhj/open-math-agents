import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The theory K interprets `𝗭𝗙` on an extensional quotient.

Write `El y x` if some element of `x` is a singleton of `y`. A set that is not a singleton can then be a tag:
the instances of K give a collection set together with a tag, and the tag has no effect on `El`. Thus `El` satisfies
exact strong collection (`KK.sc`), separation, pairing, transitive closure and a weak power set, without extensionality.

`Bs x y` says that `x` and `y` are bisimilar. The witness is a transitive set `D` and a set `P` of classes, thus no
ordered pairs are necessary. `Bs` is an equivalence (`KK.bs_trans`) and satisfies extensionality (`KK.bs_ext`).
`WF` selects the well-founded sets. The quotient of the well-founded sets by `Bs` is a model of `𝗭𝗙` (`IQ.model`).
Sets that are not well-founded go to the empty set.
-/
namespace OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
/-! ## Definability -/
/-- uniform parameter-free definability -/
def Un (k : ℕ) (R : ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m e, exEv.choose m e Empty.elim φ ↔ R V m e

/-- terms: a variable or a parameter -/
def Tm {V : Type} {k : ℕ} (t : (Fin k → V) → V) : Prop :=
  (∃ i, t = fun e => e i) ∨ ∃ c, t = fun _ => c

/-- definability with parameters in a structure -/
def Df {V : Type} (m : V → V → Prop) {k : ℕ} (R : (Fin k → V) → Prop) : Prop :=
  ∃ (φ : SetTheorySemiproposition k) (ε : ℕ → V), ∀ e, exEv.choose m e ε φ ↔ R e

lemma cons_eta {V : Type} {k : ℕ} (e : Fin (k + 1) → V) : (e 0 :> fun i => e i.succ) = e := by
  funext i; cases i using Fin.cases <;> rfl

lemma Un.and {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∧ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m e => by rw [ev_and, ha, hb]⟩
lemma Un.or {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ∨ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋎ b, fun V m e => by rw [ev_or, ha, hb]⟩
lemma Un.imp {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e → S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡒 b, fun V m e => by rw [ev_imp, ha, hb]⟩
lemma Un.iff {k R S} (h1 : Un k R) (h2 : Un k S) : Un k (fun V m e => R V m e ↔ S V m e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a 🡘 b, fun V m e => by rw [ev_iff, ha, hb]⟩
lemma Un.not {k R} (h1 : Un k R) : Un k (fun V m e => ¬ R V m e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m e => by rw [ev_neg, ha]⟩
lemma Un.fls {k} : Un k (fun _ _ _ => False) := ⟨⊥, fun V m e => by rw [ev_falsum]⟩
lemma Un.tru {k} : Un k (fun _ _ _ => True) := ⟨⊤, fun V m e => by rw [ev_verum]⟩
lemma Un.mem {k} (i j : Fin k) : Un k (fun V m e => m (e i) (e j)) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![#i, #j], fun V m e => by
    rw [ev_mem_op, tv_bvar, tv_bvar]⟩
lemma Un.eq {k} (i j : Fin k) : Un k (fun V m e => e i = e j) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![#i, #j], fun V m e => by
    rw [ev_eq_op, tv_bvar, tv_bvar]⟩
lemma Un.all {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∀ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∀¹ a, fun V m e => by rw [ev_all]; exact forall_congr' fun d => ha V m (d :> e)⟩
lemma Un.ex {k} {R : ∀ (V : Type) (_ : V → V → Prop), V → (Fin k → V) → Prop}
    (h : Un (k + 1) (fun V m e => R V m (e 0) (fun i => e i.succ))) :
    Un k (fun V m e => ∃ d, R V m d e) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨∃¹ a, fun V m e => by rw [ev_exs]; exact exists_congr fun d => ha V m (d :> e)⟩
lemma Un.exFin {k} : ∀ {n : ℕ} {R : Fin n → ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop},
    (∀ i, Un k (R i)) → Un k (fun V m e => ∃ i, R i V m e)
  | 0, R, _ => ⟨⊥, fun V m e => by rw [ev_falsum]; simp⟩
  | n + 1, R, h => by
    obtain ⟨a, ha⟩ := (h 0).or (Un.exFin (R := fun i => R i.succ) fun i => h i.succ)
    exact ⟨a, fun V m e => (ha V m e).trans (Fin.exists_fin_succ (P := fun i => R i V m e)).symm⟩
lemma Un.allFin {k} {n : ℕ} {R : Fin n → ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop}
    (h : ∀ i, Un k (R i)) : Un k (fun V m e => ∀ i, R i V m e) := by
  obtain ⟨a, ha⟩ := (Un.exFin fun i => (h i).not).not
  exact ⟨a, fun V m e => by rw [ha]; push Not; rfl⟩
lemma Un.rw {k n} {R} (h : Un n R) (s : Fin n → Fin k) : Un k (fun V m e => R V m (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩
lemma Un.of {k R S} (h : Un k R) (he : ∀ V m e, R V m e ↔ S V m e) : Un k S := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun V m e => (ha V m e).trans (he V m e)⟩

section
variable {V : Type} {m : V → V → Prop}
lemma Tm.v {k} (i : Fin k) : Tm (fun e : Fin k → V => e i) := Or.inl ⟨i, rfl⟩
lemma Tm.c {k} (c : V) : Tm (fun _ : Fin k → V => c) := Or.inr ⟨c, rfl⟩
lemma Df.two {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) :
    ∃ (φ ψ : SetTheorySemiproposition k) (ε : ℕ → V),
      (∀ e, exEv.choose m e ε φ ↔ R e) ∧ ∀ e, exEv.choose m e ε ψ ↔ S e := by
  obtain ⟨a, x, ha⟩ := h1; obtain ⟨b, y, hb⟩ := h2
  refine ⟨(Rew.bind (fun i => #i) (fun n => &(2 * n)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ a,
    (Rew.bind (fun i => #i) (fun n => &(2 * n + 1)) : Rew ℒₛₑₜ ℕ k ℕ k) ▹ b,
    fun n => if n % 2 = 0 then x (n / 2) else y (n / 2), fun e => ?_, fun e => ?_⟩
  · rw [ev_rew, ← ha]
    refine ev_congr m a (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_pos (by omega)]; congr 1; omega
  · rw [ev_rew, ← hb]
    refine ev_congr m b (funext fun i => ?_) (funext fun n => ?_)
    · exact tv_bvar _ _ _
    · refine (tv_fvar _ _ _).trans ?_; rw [if_neg (by omega)]; congr 1; omega
lemma Df.and {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∧ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋏ b, ε, fun e => by rw [ev_and, ha, hb]⟩
lemma Df.or {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ∨ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a ⋎ b, ε, fun e => by rw [ev_or, ha, hb]⟩
lemma Df.imp {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e → S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡒 b, ε, fun e => by rw [ev_imp, ha, hb]⟩
lemma Df.iff {k} {R S : (Fin k → V) → Prop} (h1 : Df m R) (h2 : Df m S) : Df m (fun e => R e ↔ S e) := by
  obtain ⟨a, b, ε, ha, hb⟩ := h1.two h2
  exact ⟨a 🡘 b, ε, fun e => by rw [ev_iff, ha, hb]⟩
lemma Df.not {k} {R : (Fin k → V) → Prop} (h1 : Df m R) : Df m (fun e => ¬ R e) := by
  obtain ⟨a, ε, ha⟩ := h1
  exact ⟨∼a, ε, fun e => by rw [ev_neg, ha]⟩
lemma Df.all {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∀ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∀¹ a, ε, fun e => by rw [ev_all]; exact forall_congr' fun d => ha (d :> e)⟩
lemma Df.ex {k} {R : V → (Fin k → V) → Prop}
    (h : Df m (fun e : Fin (k + 1) → V => R (e 0) (fun i => e i.succ))) :
    Df m (fun e => ∃ d, R d e) := by
  obtain ⟨a, ε, ha⟩ := h
  exact ⟨∃¹ a, ε, fun e => by rw [ev_exs]; exact exists_congr fun d => ha (d :> e)⟩
variable [Nonempty V]
lemma Un.df {n k} {R} (h : Un n R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R V m (fun i => t i e)) := by
  obtain ⟨a, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else Classical.arbitrary V, fun i e => ?_⟩
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hτ⟩ := this
  refine ⟨(Rew.bind τ Empty.elim : Rew ℒₛₑₜ Empty n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _ _ _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => x.elim)
  exact hτ i e
/-- substitution into a definable relation -/
lemma Df.sub {n k} {R : (Fin n → V) → Prop} (h : Df m R) (t : Fin n → (Fin k → V) → V) (ht : ∀ i, Tm (t i)) :
    Df m (fun e => R (fun i => t i e)) := by
  obtain ⟨a, δ, ha⟩ := h
  have : ∃ (τ : Fin n → Semiterm ℒₛₑₜ ℕ k) (ε : ℕ → V), (∀ x, ε (x + n) = δ x) ∧
      ∀ i e, exTv.choose e ε (τ i) = t i e := by
    refine ⟨fun i => if h : ∃ j, t i = fun e => e j then #h.choose else &i.val,
      fun x => if h : ∃ (hx : x < n) (c : V), t ⟨x, hx⟩ = fun _ => c then h.choose_spec.choose
        else δ (x - n), fun x => ?_, fun i e => ?_⟩
    · have : ¬ ∃ (hx : x + n < n) (c : V), t ⟨x + n, hx⟩ = fun _ => c := by rintro ⟨hx, -⟩; omega
      dsimp only; rw [dif_neg this, Nat.add_sub_cancel]
    by_cases h : ∃ j, t i = fun e => e j
    · dsimp only; rw [dif_pos h, tv_bvar]; exact (congrFun h.choose_spec e).symm
    · dsimp only; rw [dif_neg h, tv_fvar]
      have h' : ∃ (hx : i.val < n) (c : V), t ⟨i.val, hx⟩ = fun _ => c := ⟨i.2, (ht i).resolve_left h⟩
      rw [dif_pos h']; exact (congrFun h'.choose_spec.choose_spec e).symm
  obtain ⟨τ, ε, hδ, hτ⟩ := this
  refine ⟨(Rew.bind τ (fun x => &(x + n)) : Rew ℒₛₑₜ ℕ n ℕ k) ▹ a, ε, fun e => ?_⟩
  rw [ev_rew]; refine Iff.trans ?_ (ha _)
  refine ev_congr m a (funext fun i => ?_) (funext fun x => ?_)
  · exact hτ i e
  · exact (tv_fvar _ _ _).trans (hδ x)
lemma Df.sub1 {k} {R : V → Prop} (h : Df m (fun e : Fin 1 → V => R (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => R (a e)) :=
  h.sub ![a] (by intro i; fin_cases i; exact ha)
lemma Df.sub2 {k} {R : V → V → Prop} (h : Df m (fun e : Fin 2 → V => R (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => R (a e) (b e)) :=
  h.sub ![a, b] (by intro i; fin_cases i <;> assumption)
lemma Df.cst {k} (p : Prop) : Df m (fun _ : Fin k → V => p) := by
  by_cases h : p
  · exact ⟨⊤, fun _ => Classical.arbitrary V, fun e => by rw [ev_verum]; simp [h]⟩
  · exact ⟨⊥, fun _ => Classical.arbitrary V, fun e => by rw [ev_falsum]; simp [h]⟩
lemma Un.df1 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → Prop} (h : Un 1 (fun V m e => p V m (e 0)))
    {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => p V m (a e)) :=
  h.df ![a] (by intro i; fin_cases i; exact ha)
lemma Un.df2 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → Prop} (h : Un 2 (fun V m e => p V m (e 0) (e 1)))
    {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) : Df m (fun e => p V m (a e) (b e)) :=
  h.df ![a, b] (by intro i; fin_cases i <;> assumption)
lemma Df.mem {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => m (s e) (t e)) :=
  Un.df2 (p := fun _ m a b => m a b) (Un.mem 0 1) h1 h2
lemma Df.eq {k} {s t : (Fin k → V) → V} (h1 : Tm s) (h2 : Tm t) : Df m (fun e => s e = t e) :=
  Un.df2 (p := fun _ _ a b => a = b) (Un.eq 0 1) h1 h2
lemma Un.df3 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → Prop} (h : Un 3 (fun V m e => p V m (e 0) (e 1) (e 2)))
    {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) : Df m (fun e => p V m (a e) (b e) (c e)) :=
  h.df ![a, b, c] (by intro i; fin_cases i <;> assumption)
lemma Un.df4 {k} {p : ∀ (V : Type) (_ : V → V → Prop), V → V → V → V → Prop} (h : Un 4 (fun V m e => p V m (e 0) (e 1) (e 2) (e 3)))
    {a b c d : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) (hd : Tm d) : Df m (fun e => p V m (a e) (b e) (c e) (d e)) :=
  h.df ![a, b, c, d] (by intro i; fin_cases i <;> assumption)

/-- `𝗭𝗙` holds in `(V, m)` -/
def Z (V : Type) (m : V → V → Prop) : Prop := ∀ ψ ∈ 𝗭𝗙, exEv.choose m Fin.elim0 Empty.elim ψ


end

/-! ## The predicates of the interpretation -/
def Sg {V : Type} (m : V → V → Prop) (t x : V) : Prop := ∀ z, m z x ↔ z = t
lemma un_Sg : Un 2 (fun _ m e => Sg m (e 0) (e 1)) := by unfold Sg; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Sg {k} (i j : Fin k) : Un k (fun _ m e => Sg m (e i) (e j)) := un_Sg.rw ![i, j]
lemma Df.Sg {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Sg m (a e) (b e)) := un_Sg.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Sg m) ha hb
def El {V : Type} (m : V → V → Prop) (y x : V) : Prop := ∃ s, Sg m y s ∧ m s x
lemma un_El : Un 2 (fun _ m e => El m (e 0) (e 1)) := by unfold El; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.El {k} (i j : Fin k) : Un k (fun _ m e => El m (e i) (e j)) := un_El.rw ![i, j]
lemma Df.El {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => El m (a e) (b e)) := un_El.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.El m) ha hb
def Eqp {V : Type} (m : V → V → Prop) (P u v : V) : Prop := ∀ c, El m c P → (El m u c ↔ El m v c)
lemma un_Eqp : Un 3 (fun _ m e => Eqp m (e 0) (e 1) (e 2)) := by unfold Eqp; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Eqp {k} (i j l : Fin k) : Un k (fun _ m e => Eqp m (e i) (e j) (e l)) := un_Eqp.rw ![i, j, l]
lemma Df.Eqp {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => Eqp m (a e) (b e) (c e)) := un_Eqp.df3 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Eqp m) ha hb hc
def Trn {V : Type} (m : V → V → Prop) (D : V) : Prop := ∀ u, El m u D → ∀ a, El m a u → El m a D
lemma un_Trn : Un 1 (fun _ m e => Trn m (e 0)) := by unfold Trn; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Trn {k} (i : Fin k) : Un k (fun _ m e => Trn m (e i)) := un_Trn.rw ![i]
lemma Df.Trn {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a : (Fin k → V) → V} (ha : Tm a) :
    Df m (fun e => Trn m (a e)) := un_Trn.df1 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Trn m) ha
def Bs {V : Type} (m : V → V → Prop) (x y : V) : Prop := ∃ D P, Trn m D ∧ El m x D ∧ El m y D ∧ Eqp m P x y ∧ ∀ u v, El m u D → El m v D → Eqp m P u v → ∀ a, El m a u → ∃ b, El m b v ∧ Eqp m P a b
lemma un_Bs : Un 2 (fun _ m e => Bs m (e 0) (e 1)) := by unfold Bs; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Bs {k} (i j : Fin k) : Un k (fun _ m e => Bs m (e i) (e j)) := un_Bs.rw ![i, j]
lemma Df.Bs {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Bs m (a e) (b e)) := un_Bs.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Bs m) ha hb
def WF {V : Type} (m : V → V → Prop) (x : V) : Prop := ∀ c, El m x c → ∃ y, El m y c ∧ ∀ z, El m z y → ¬ El m z c
lemma un_WF : Un 1 (fun _ m e => WF m (e 0)) := by unfold WF; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.WF {k} (i : Fin k) : Un k (fun _ m e => WF m (e i)) := un_WF.rw ![i]
lemma Df.WF {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a : (Fin k → V) → V} (ha : Tm a) :
    Df m (fun e => WF m (a e)) := un_WF.df1 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.WF m) ha
def Nm {V : Type} (m : V → V → Prop) (x x' : V) : Prop := (WF m x ∧ x' = x) ∨ (¬ WF m x ∧ ∀ z, ¬ El m z x')
lemma un_Nm : Un 2 (fun _ m e => Nm m (e 0) (e 1)) := by unfold Nm; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Nm {k} (i j : Fin k) : Un k (fun _ m e => Nm m (e i) (e j)) := un_Nm.rw ![i, j]
lemma Df.Nm {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Nm m (a e) (b e)) := un_Nm.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Nm m) ha hb
def Suc {V : Type} (m : V → V → Prop) (n n' : V) : Prop := ∀ z, El m z n' ↔ El m z n ∨ z = n
lemma un_Suc : Un 2 (fun _ m e => Suc m (e 0) (e 1)) := by unfold Suc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Suc {k} (i j : Fin k) : Un k (fun _ m e => Suc m (e i) (e j)) := un_Suc.rw ![i, j]
lemma Df.Suc {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Suc m (a e) (b e)) := un_Suc.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Suc m) ha hb
def Eqq {V : Type} (m : V → V → Prop) (x y : V) : Prop := ∃ x' y', Nm m x x' ∧ Nm m y y' ∧ Bs m x' y'
lemma un_Eqq : Un 2 (fun _ m e => Eqq m (e 0) (e 1)) := by unfold Eqq; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Eqq {k} (i j : Fin k) : Un k (fun _ m e => Eqq m (e i) (e j)) := un_Eqq.rw ![i, j]
lemma Df.Eqq {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Eqq m (a e) (b e)) := un_Eqq.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Eqq m) ha hb
def Ep {V : Type} (m : V → V → Prop) (x y : V) : Prop := WF m y ∧ ∃ x', Nm m x x' ∧ ∃ y', Bs m x' y' ∧ El m y' y
lemma un_Ep : Un 2 (fun _ m e => Ep m (e 0) (e 1)) := by unfold Ep; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.Sg _ _ | with_reducible refine Un.El _ _ | with_reducible refine Un.Eqp _ _ _ | with_reducible refine Un.Trn _ | with_reducible refine Un.Bs _ _ | with_reducible refine Un.WF _ | with_reducible refine Un.Nm _ _ | with_reducible refine Un.Suc _ _ | with_reducible refine Un.Ep _ _ | with_reducible refine Un.Eqq _ _)
lemma Un.Ep {k} (i j : Fin k) : Un k (fun _ m e => Ep m (e i) (e j)) := un_Ep.rw ![i, j]
lemma Df.Ep {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) :
    Df m (fun e => Ep m (a e) (b e)) := un_Ep.df2 (p := fun _ m => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.Ep m) ha hb
namespace KS
variable {A : Type} {R : A → A → Prop}
def KF (R : A → A → Prop) (F : A → A → Prop) : Prop := ∀ a b, ∃ C, (F a b → R b C) ∧ ∀ u, R u C →
  (∃ x, F x u) ∧ ∀ x, (∀ z, R z x → R z u) → ∀ y, F x y → ∃ z, F x z ∧ R z C


lemma empty [Nonempty A] (h : KF R fun _ _ => False) : ∃ e, ∀ x, ¬ R x e := by
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨C, -, h⟩ := h a a
  exact ⟨C, fun x hx => (h x hx).1.elim fun _ => id⟩

lemma single (b : A) (h : KF R fun _ y => y = b) : ∃ s, Sg R b s := by
  obtain ⟨C, h0, h⟩ := h b b
  exact ⟨C, fun z => ⟨fun hz => (h z hz).1.elim fun _ => id, fun e => e ▸ h0 rfl⟩⟩

lemma pair (a b : A) (h : KF R fun x y => (x = a ∧ y = b) ∨ (x = b ∧ y = a))
    (hs : KF R fun _ y => y = b) : ∃ s, ∀ z, R z s ↔ z = a ∨ z = b := by
  by_cases hab : a = b
  · subst hab; obtain ⟨s, h⟩ := single a hs; exact ⟨s, fun z => by simp [h z]⟩
  obtain ⟨C, h0, h⟩ := h b a
  have ha := h0 (Or.inr ⟨rfl, rfl⟩)
  obtain ⟨z, hz, hC⟩ := (h a ha).2 a (fun _ => id) b (Or.inl ⟨rfl, rfl⟩)
  have hb : R b C := by
    rcases hz with ⟨-, rfl⟩ | ⟨e, -⟩
    · exact hC
    · exact (hab e).elim
  refine ⟨C, fun z => ⟨fun hz => ?_, ?_⟩⟩
  · obtain ⟨x, h | h⟩ := (h z hz).1
    exacts [Or.inr h.2, Or.inl h.2]
  · rintro (rfl | rfl) <;> assumption

/-- Exact power set. -/
lemma power (b : A) (h : KF R fun x y => x = y ∧ ∀ z, R z y → R z b) :
    ∃ P, ∀ u, R u P ↔ ∀ z, R z u → R z b := by
  obtain ⟨C, h0, h⟩ := h b b
  have hb := h0 ⟨rfl, fun _ => id⟩
  refine ⟨C, fun u => ⟨fun hu => (h u hu).1.elim fun _ => And.right, fun hu => ?_⟩⟩
  obtain ⟨z, ⟨rfl, -⟩, hz⟩ := (h b hb).2 u hu u ⟨rfl, hu⟩
  exact hz

/-- Tagged collection: `b` itself is the tag. -/
lemma coll (b e : A) (he : ∀ x, ¬ R x e) (G : A → A → Prop) (hs : ∀ t, ∃ s, Sg R t s)
    (h : KF R fun x y => (∃ t, R t b ∧ Sg R t x ∧ G t y) ∨ (x = e ∧ y = b)) :
    ∃ C, R b C ∧ (∀ y, R y C → y = b ∨ ∃ t, R t b ∧ G t y) ∧
      ∀ t, R t b → (∃ y, G t y) → ∃ y, G t y ∧ R y C := by
  obtain ⟨C, h0, h⟩ := h e b
  have hb := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, hb, fun y hy => ?_, fun t ht ⟨y, hy⟩ => ?_⟩
  · obtain ⟨x, ⟨t, ht, -, hg⟩ | h⟩ := (h y hy).1
    exacts [Or.inr ⟨t, ht, hg⟩, Or.inl h.2]
  · obtain ⟨s, hs⟩ := hs t
    obtain ⟨z, h | h, hz⟩ := (h b hb).2 s (fun z hz => (hs z).1 hz ▸ ht) y (Or.inl ⟨t, ht, hs, hy⟩)
    · obtain ⟨t', -, h1, h2⟩ := h
      obtain rfl := (h1 t).1 ((hs t).2 rfl)
      exact ⟨z, h2, hz⟩
    · exact (he t (h.1 ▸ (hs t).2 rfl)).elim

/-- Tagged separation: `C = {b} ∪ {t ∈ b : φ t}`. -/
lemma sep (b e : A) (he : ∀ x, ¬ R x e) (φ : A → Prop) (hs : ∀ t, ∃ s, Sg R t s)
    (h : KF R fun x y => (∃ t, R t b ∧ Sg R t x ∧ (y = t ∧ φ t)) ∨ (x = e ∧ y = b)) :
    ∃ C, ∀ y, R y C ↔ y = b ∨ (R y b ∧ φ y) := by
  obtain ⟨C, h0, h1, h2⟩ := coll b e he (fun t y => y = t ∧ φ t) hs h
  refine ⟨C, fun y => ⟨fun hy => (h1 y hy).imp_right ?_, ?_⟩⟩
  · rintro ⟨t, ht, rfl, hp⟩; exact ⟨ht, hp⟩
  · rintro (rfl | ⟨hy, hp⟩)
    · exact h0
    · obtain ⟨z, ⟨rfl, -⟩, hz⟩ := h2 y hy ⟨y, rfl, hp⟩; exact hz

/-- Each `b` is in a transitive set. -/
lemma trans (b e : A) (he : ∀ x, ¬ R x e) (hs : ∀ t, ∃ s, Sg R t s)
    (h : KF R fun x y => Sg R y x ∨ (x = e ∧ y = b)) :
    ∃ C, R b C ∧ ∀ u, R u C → ∀ t, R t u → R t C := by
  obtain ⟨C, h0, h⟩ := h e b
  refine ⟨C, h0 (Or.inr ⟨rfl, rfl⟩), fun u hu t ht => ?_⟩
  obtain ⟨s, hs⟩ := hs t
  obtain ⟨z, h | h, hz⟩ := (h u hu).2 s (fun z hz => (hs z).1 hz ▸ ht) t (Or.inl hs)
  · obtain rfl := (h t).1 ((hs t).2 rfl); exact hz
  · exact (he t (h.1 ▸ (hs t).2 rfl)).elim

end KS
section
variable {A : Type} {m : A → A → Prop}
/-- the schema K -/
structure KK {A : Type} (m : A → A → Prop) : Prop where
  ne : Nonempty A
  ir : ∀ x, ¬ m x x
  k : ∀ F : A → A → Prop, Df m (fun e : Fin 2 → A => F (e 0) (e 1)) → KS.KF m F
variable (H : KK m)
include H
lemma KK.emp : ∃ e, ∀ x, ¬ m x e := by
  haveI := H.ne
  exact KS.empty (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
lemma KK.sg (b : A) : ∃ s, Sg m b s := by
  haveI := H.ne
  exact KS.single b (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
lemma KK.pr (a b : A) : ∃ s, ∀ z, m z s ↔ z = a ∨ z = b := by
  haveI := H.ne
  exact KS.pair a b (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _))) (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
lemma Sg.inj {a b s : A} (h1 : Sg m a s) (h2 : Sg m b s) : a = b := (h2 a).1 ((h1 a).2 rfl)
lemma KK.nons (b : A) : ∃ b', (∀ z, m z b → m z b') ∧ ∀ t, ¬ Sg m t b' := by
  by_cases h : ∃ t, Sg m t b
  · obtain ⟨t, ht⟩ := h
    obtain ⟨e, he⟩ := H.emp
    obtain ⟨s, hs⟩ := H.sg e
    have : ∃ a, a ≠ t := by
      by_cases h : e = t
      · exact ⟨s, fun h' => he e (by have := (hs e).2 rfl; rwa [h', ← h] at this)⟩
      · exact ⟨e, h⟩
    obtain ⟨a, ha⟩ := this
    obtain ⟨p, hp⟩ := H.pr a t
    refine ⟨p, fun z hz => (hp z).2 (Or.inr ((ht z).1 hz)), fun u hu => ha ?_⟩
    exact ((hu a).1 ((hp a).2 (Or.inl rfl))).trans ((hu t).1 ((hp t).2 (Or.inr rfl))).symm
  · exact ⟨b, fun _ => id, fun t ht => h ⟨t, ht⟩⟩
/-- strong collection for `El` -/
lemma KK.sc {G : A → A → Prop} (hG : Df m (fun e : Fin 2 → A => G (e 0) (e 1))) (b : A) :
    ∃ C, (∀ y, El m y C → ∃ t, El m t b ∧ G t y) ∧ ∀ t, El m t b → (∃ y, G t y) → ∃ y, G t y ∧ El m y C := by
  haveI := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨b', hb, hn⟩ := H.nons b
  obtain ⟨C, h0, h⟩ := H.k (fun x y => (∃ s t y0, m s b ∧ Sg m t s ∧ Sg m s x ∧ G t y0 ∧ Sg m y0 y) ∨ (x = e ∧ y = b'))
    (by repeat first | with_reducible refine Df.sub2 (R := G) hG ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) e b'
  have hb' := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨C, ?_, ?_⟩
  · rintro y ⟨s, hs, hC⟩
    obtain ⟨x, ⟨s', t, y0, h1, h2, -, h4, h5⟩ | h1⟩ := (h s hC).1
    · obtain rfl := h5.inj H hs
      exact ⟨t, ⟨s', h2, h1⟩, h4⟩
    · exact (hn y (h1.2 ▸ hs)).elim
  · rintro t ⟨s, hs, hsb⟩ ⟨y0, hy⟩
    obtain ⟨x, hx⟩ := H.sg s
    obtain ⟨y, hyy⟩ := H.sg y0
    obtain ⟨z, h1 | h1, hz⟩ := (h b' hb').2 x (fun z hz => (hx z).1 hz ▸ hb _ hsb) y
      (Or.inl ⟨s, t, y0, hsb, hs, hx, hy, hyy⟩)
    · obtain ⟨s', t', y1, -, h2, h3, h4, h5⟩ := h1
      obtain rfl := h3.inj H hx
      obtain rfl := h2.inj H hs
      exact ⟨y1, h4, z, h5, hz⟩
    · exact (he s (h1.1 ▸ (hx s).2 rfl)).elim
lemma KK.sep {p : A → Prop} (hp : Df m (fun e : Fin 1 → A => p (e 0))) (b : A) :
    ∃ C, ∀ y, El m y C ↔ El m y b ∧ p y := by
  haveI := H.ne
  obtain ⟨C, h1, h2⟩ := H.sc (G := fun t y => y = t ∧ p t)
    (by repeat first | with_reducible refine Df.sub1 (R := p) hp ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) b
  refine ⟨C, fun y => ⟨fun hy => ?_, fun hy => ?_⟩⟩
  · obtain ⟨t, h3, rfl, h4⟩ := h1 y hy; exact ⟨h3, h4⟩
  · obtain ⟨z, ⟨rfl, -⟩, hz⟩ := h2 y hy.1 ⟨y, rfl, hy.2⟩; exact hz
lemma KK.pE (a b : A) : ∃ s, ∀ z, El m z s ↔ z = a ∨ z = b := by
  obtain ⟨sa, ha⟩ := H.sg a; obtain ⟨sb, hb⟩ := H.sg b
  obtain ⟨c, hc⟩ := H.pr sa sb
  refine ⟨c, fun z => ⟨?_, ?_⟩⟩
  · rintro ⟨s, hs, h⟩
    rcases (hc s).1 h with rfl | rfl
    exacts [Or.inl (hs.inj H ha), Or.inr (hs.inj H hb)]
  · rintro (rfl | rfl)
    exacts [⟨sa, ha, (hc _).2 (Or.inl rfl)⟩, ⟨sb, hb, (hc _).2 (Or.inr rfl)⟩]
/-- each set is in a transitive set -/
lemma KK.tc (x : A) : ∃ D, El m x D ∧ Trn m D := by
  haveI := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨s, hs⟩ := H.sg x
  obtain ⟨C, h1, h2⟩ := KS.trans s e he H.sg (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
  refine ⟨C, ⟨s, hs, h1⟩, ?_⟩
  rintro u ⟨t, ht, htC⟩ a ⟨r, hr, hra⟩
  exact ⟨r, hr, h2 u (h2 t htC u ((ht u).2 rfl)) r hra⟩
lemma KK.ins (a b : A) : ∃ C, ∀ y, El m y C ↔ El m y b ∨ y = a := by
  haveI := H.ne
  obtain ⟨p, hp⟩ := H.pE a b
  obtain ⟨D, hD, ht⟩ := H.tc p
  obtain ⟨C, hC⟩ := H.sep (p := fun y => El m y b ∨ y = a) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) D
  refine ⟨C, fun y => (hC y).trans ⟨And.right, fun h => ⟨?_, h⟩⟩⟩
  rcases h with h | rfl
  · exact ht b (ht p hD b ((hp b).2 (Or.inr rfl))) y h
  · exact ht p hD y ((hp y).2 (Or.inl rfl))
/-- weak power set for `El` -/
lemma KK.pow (b : A) : ∃ P, ∀ x, (∀ a, El m a x → El m a b) → ∃ x', El m x' P ∧ ∀ a, El m a x' ↔ El m a x := by
  haveI := H.ne
  obtain ⟨e, he⟩ := H.emp
  obtain ⟨b', hb, hn⟩ := H.nons b
  obtain ⟨C, hC⟩ := KS.sep b' e he (fun s => m s b) H.sg (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
  obtain ⟨Q, hQ⟩ := KS.power C (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
  obtain ⟨P, h0, h⟩ := H.k (fun x y => (∃ q, m q Q ∧ Sg m q x ∧ Sg m q y) ∨ (x = e ∧ y = Q)) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) e Q
  have hQP := h0 (Or.inr ⟨rfl, rfl⟩)
  refine ⟨P, fun x hx => ?_⟩
  obtain ⟨x', hx'⟩ := KS.sep b' e he (fun s => m s b ∧ ∃ a, Sg m a s ∧ El m a x) H.sg (H.k _ (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)))
  have hq : m x' Q := (hQ x').2 fun z hz => (hC z).2 (((hx' z).1 hz).imp_right fun h => ⟨h.1, h.2.1⟩)
  refine ⟨x', ?_, fun a => ⟨?_, fun ha => ?_⟩⟩
  · obtain ⟨s, hs⟩ := H.sg x'
    obtain ⟨z, h1 | h1, hz⟩ := (h Q hQP).2 s (fun z hz => (hs z).1 hz ▸ hq) s (Or.inl ⟨x', hq, hs, hs⟩)
    · obtain ⟨q, -, h2, h3⟩ := h1
      obtain rfl := h2.inj H hs
      exact ⟨z, h3, hz⟩
    · exact (he x' (h1.1 ▸ (hs x').2 rfl)).elim
  · rintro ⟨s, hs, h1⟩
    rcases (hx' s).1 h1 with rfl | ⟨-, -, a', h2, h3⟩
    · exact (hn a hs).elim
    · exact h2.inj H hs ▸ h3
  · obtain ⟨s, hs, h1⟩ := hx a ha
    exact ⟨s, hs, (hx' s).2 (Or.inr ⟨hb s h1, h1, a, hs, ha⟩)⟩
end

section
variable {A : Type} {m : A → A → Prop}
lemma Eqp.symm {P u v : A} (h : Eqp m P u v) : Eqp m P v u := fun c hc => (h c hc).symm
variable (H : KK m)
include H
/-- a definable equivalence relation on a transitive set with the forward property is contained in `Bs` -/
lemma KK.mkB {B : A → A → Prop} (hB : Df m (fun e : Fin 2 → A => B (e 0) (e 1))) {D : A} (hD : Trn m D)
    (hr : ∀ u, El m u D → B u u) (hs : ∀ u v, El m u D → El m v D → B u v → B v u)
    (ht : ∀ u v w, El m u D → El m v D → El m w D → B u v → B v w → B u w)
    (hf : ∀ u v, El m u D → El m v D → B u v → ∀ a, El m a u → ∃ b, El m b v ∧ B a b)
    {x y : A} (hx : El m x D) (hy : El m y D) (hxy : B x y) : Bs m x y := by
  haveI := H.ne
  obtain ⟨P, h1, h2⟩ := H.sc (G := fun t c => ∀ v, El m v c ↔ El m v D ∧ B t v)
    (by repeat first | with_reducible refine Df.sub2 (R := B) hB ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) D
  have key : ∀ u v, El m u D → El m v D → (Eqp m P u v ↔ B u v) := by
    intro u v hu hv
    constructor
    · intro h
      obtain ⟨c, hc, hcP⟩ := h2 u hu (H.sep (p := fun v => B u v)
        (by repeat first | with_reducible refine Df.sub2 (R := B) hB ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) D)
      exact ((hc v).1 ((h c hcP).1 ((hc u).2 ⟨hu, hr u hu⟩))).2
    · intro h c hc
      obtain ⟨t, htD, hct⟩ := h1 c hc
      rw [hct u, hct v]
      exact ⟨fun h' => ⟨hv, ht t u v htD hu hv h'.2 h⟩, fun h' => ⟨hu, ht t v u htD hv hu h'.2 (hs u v hu hv h)⟩⟩
  refine ⟨D, P, hD, hx, hy, (key x y hx hy).2 hxy, fun u v hu hv huv a ha => ?_⟩
  obtain ⟨b, hb, hab⟩ := hf u v hu hv ((key u v hu hv).1 huv) a ha
  exact ⟨b, hb, (key a b (hD u hu a ha) (hD v hv b hb)).2 hab⟩
lemma KK.bs_refl (x : A) : Bs m x x := by
  haveI := H.ne
  obtain ⟨D, hx, hD⟩ := H.tc x
  exact H.mkB (B := fun u v => u = v) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) hD (fun _ _ => rfl) (fun _ _ _ _ h => h.symm)
    (fun _ _ _ _ _ _ h h' => h.trans h') (fun u v _ _ h a ha => ⟨a, h ▸ ha, rfl⟩) hx hx rfl
omit H in
lemma Bs.symm {x y : A} (h : Bs m x y) : Bs m y x := by
  obtain ⟨D, P, h1, h2, h3, h4, h5⟩ := h
  exact ⟨D, P, h1, h3, h2, h4.symm, h5⟩
omit H in
lemma Bs.fwd {x y : A} (h : Bs m x y) : ∀ a, El m a x → ∃ b, El m b y ∧ Bs m a b := by
  obtain ⟨D, P, h1, h2, h3, h4, h5⟩ := h
  intro a ha
  obtain ⟨b, hb, hab⟩ := h5 x y h2 h3 h4 a ha
  exact ⟨b, hb, D, P, h1, h1 x h2 a ha, h1 y h3 b hb, hab, h5⟩
lemma KK.bs_trans {x y z : A} (hxy : Bs m x y) (hyz : Bs m y z) : Bs m x z := by
  haveI := H.ne
  obtain ⟨D1, P, a1, a2, a3, a4, a5⟩ := hxy
  obtain ⟨D2, Q, b1, b2, b3, b4, b5⟩ := hyz
  obtain ⟨p, hp⟩ := H.pE D1 D2
  obtain ⟨D, hpD, hD⟩ := H.tc p
  have i1 : ∀ u, El m u D1 → El m u D := hD D1 (hD p hpD D1 ((hp _).2 (Or.inl rfl)))
  have i2 : ∀ u, El m u D2 → El m u D := hD D2 (hD p hpD D2 ((hp _).2 (Or.inr rfl)))
  let S : A → A → Prop := fun u v => (El m u D1 ∧ El m v D1 ∧ Eqp m P u v) ∨ (El m u D2 ∧ El m v D2 ∧ Eqp m Q u v)
  have hS : Df m (fun e : Fin 2 → A => S (e 0) (e 1)) := by
    change Df m (fun e : Fin 2 → A => (El m (e 0) D1 ∧ El m (e 1) D1 ∧ Eqp m P (e 0) (e 1)) ∨ (El m (e 0) D2 ∧ El m (e 1) D2 ∧ Eqp m Q (e 0) (e 1)))
    repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)
  have Ss : ∀ u v, S u v → S v u := fun u v h => h.imp (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩) (fun h => ⟨h.2.1, h.1, h.2.2.symm⟩)
  have SD : ∀ u v, S u v → El m v D := fun u v h => h.elim (fun h => i1 _ h.2.1) (fun h => i2 _ h.2.1)
  have Sf : ∀ u v, S u v → ∀ a, El m a u → ∃ b, El m b v ∧ S a b := by
    rintro u v (⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩) a ha
    · obtain ⟨b, hb, hh⟩ := a5 u v h1 h2 h3 a ha
      exact ⟨b, hb, Or.inl ⟨a1 u h1 a ha, a1 v h2 b hb, hh⟩⟩
    · obtain ⟨b, hb, hh⟩ := b5 u v h1 h2 h3 a ha
      exact ⟨b, hb, Or.inr ⟨b1 u h1 a ha, b1 v h2 b hb, hh⟩⟩
  have hR : Df m (fun e : Fin 2 → A => (fun u v => ∀ c, (∀ s t, El m s c → S s t → El m t c) → El m u c → El m v c) (e 0) (e 1)) := by
    beta_reduce
    repeat first | with_reducible refine Df.sub2 (R := S) hS ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)
  generalize hRR : (fun u v => ∀ c, (∀ s t, El m s c → S s t → El m t c) → El m u c → El m v c) = R at hR
  have R1 : ∀ u v, S u v → R u v := by subst hRR; exact fun u v h c hc hu => hc u v hu h
  have R2 : ∀ u, R u u := by subst hRR; exact fun u c _ => id
  have R3 : ∀ u v w, R u v → R v w → R u w := by subst hRR; exact fun u v w h h' c hc hu => h' c hc (h c hc hu)
  have R4 : ∀ u v, El m u D → El m v D → R u v → ∀ {p : A → Prop}, Df m (fun e : Fin 1 → A => p (e 0)) →
      (∀ s t, El m s D → p s → S s t → p t) → p u → p v := by
    subst hRR
    intro u v hu hv h p hp hc hpu
    obtain ⟨c, hcc⟩ := H.sep hp D
    exact ((hcc v).1 (h c (fun s t hs hst => (hcc t).2 ⟨SD s t hst, hc s t ((hcc s).1 hs).1 ((hcc s).1 hs).2 hst⟩)
      ((hcc u).2 ⟨hu, hpu⟩))).2
  refine H.mkB hR hD (fun u _ => R2 u) (fun u v hu hv h => ?_) (fun u v w _ _ _ => R3 u v w) (fun u v hu hv h a ha => ?_)
    (i1 x a2) (i2 z b3) (R3 x y z (R1 _ _ (Or.inl ⟨a2, a3, a4⟩)) (R1 _ _ (Or.inr ⟨b2, b3, b4⟩)))
  · exact R4 u v hu hv h (p := fun w => R w u) (by repeat first | with_reducible refine Df.sub2 (R := R) hR ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _))
      (fun s t _ hs hst => R3 t s u (R1 _ _ (Ss _ _ hst)) hs) (R2 u)
  · refine R4 u v hu hv h (p := fun w => ∃ b, El m b w ∧ R a b)
      (by repeat first | with_reducible refine Df.sub2 (R := R) hR ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) (fun s t _ hs hst => ?_) ⟨a, ha, R2 a⟩
    obtain ⟨b, hb, hab⟩ := hs
    obtain ⟨b', hb', hbb⟩ := Sf s t hst b hb
    exact ⟨b', hb', R3 _ _ _ hab (R1 _ _ hbb)⟩
/-- extensionality -/
lemma KK.bs_ext {x y : A} (h1 : ∀ a, El m a x → ∃ b, El m b y ∧ Bs m a b)
    (h2 : ∀ a, El m a y → ∃ b, El m b x ∧ Bs m a b) : Bs m x y := by
  haveI := H.ne
  obtain ⟨p, hp⟩ := H.pE x y
  obtain ⟨D, hpD, hD⟩ := H.tc p
  have hx := hD p hpD x ((hp _).2 (Or.inl rfl))
  have hy := hD p hpD y ((hp _).2 (Or.inr rfl))
  have st : ∀ u, (Bs m u x ∨ Bs m u y) → ∀ a, El m a u → (∃ b, El m b x ∧ Bs m a b) ∧ ∃ b, El m b y ∧ Bs m a b := by
    rintro u (h | h) a ha
    · obtain ⟨b, hb, hab⟩ := h.fwd a ha
      obtain ⟨c, hc, hbc⟩ := h1 b hb
      exact ⟨⟨b, hb, hab⟩, c, hc, H.bs_trans hab hbc⟩
    · obtain ⟨b, hb, hab⟩ := h.fwd a ha
      obtain ⟨c, hc, hbc⟩ := h2 b hb
      exact ⟨⟨c, hc, H.bs_trans hab hbc⟩, b, hb, hab⟩
  have tr : ∀ u v, Bs m u v → (Bs m v x ∨ Bs m v y) → (Bs m u x ∨ Bs m u y) := fun u v h h' =>
    h'.imp (H.bs_trans h) (H.bs_trans h)
  refine H.mkB (B := fun u v => Bs m u v ∨ ((Bs m u x ∨ Bs m u y) ∧ (Bs m v x ∨ Bs m v y))) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) hD
    (fun u _ => Or.inl (H.bs_refl u)) (fun u v _ _ h => h.imp Bs.symm And.symm) ?_ ?_ hx hy
    (Or.inr ⟨Or.inl (H.bs_refl x), Or.inr (H.bs_refl y)⟩)
  · rintro u v w _ _ _ (h | h) (h' | h')
    · exact Or.inl (H.bs_trans h h')
    · exact Or.inr ⟨tr _ _ h h'.1, h'.2⟩
    · exact Or.inr ⟨h.1, tr _ _ h'.symm h.2⟩
    · exact Or.inr ⟨h.1, h'.2⟩
  · rintro u v _ _ (h | h) a ha
    · obtain ⟨b, hb, hab⟩ := h.fwd a ha; exact ⟨b, hb, Or.inl hab⟩
    · obtain ⟨⟨b, hb, hab⟩, c, hc, hac⟩ := st u h.1 a ha
      rcases h.2 with h' | h'
      · obtain ⟨d, hd, hbd⟩ := h'.symm.fwd b hb; exact ⟨d, hd, Or.inl (H.bs_trans hab hbd)⟩
      · obtain ⟨d, hd, hbd⟩ := h'.symm.fwd c hc; exact ⟨d, hd, Or.inl (H.bs_trans hac hbd)⟩

/-! ## Well-founded sets -/
lemma KK.wf_of {x : A} (h : ∀ y, El m y x → WF m y) : WF m x := by
  intro c hc
  by_cases hh : ∃ y, El m y x ∧ El m y c
  · obtain ⟨y, h1, h2⟩ := hh; exact h y h1 c h2
  · exact ⟨x, hc, fun z hz hzc => hh ⟨z, hz, hzc⟩⟩
lemma KK.wf_el {x y : A} (h : WF m x) (hy : El m y x) : WF m y := by
  intro c hc
  obtain ⟨c', hc'⟩ := H.ins x c
  obtain ⟨z, hz, hmin⟩ := h c' ((hc' x).2 (Or.inr rfl))
  rcases (hc' z).1 hz with hz | rfl
  · exact ⟨z, hz, fun w hw hwc => hmin w hw ((hc' w).2 (Or.inl hwc))⟩
  · exact (hmin y hy ((hc' y).2 (Or.inl hc))).elim
lemma KK.found {x y : A} (hw : WF m x) (hy : El m y x) :
    ∃ y, El m y x ∧ ∀ z, El m z y → ∀ v, El m v x → ¬ Bs m z v := by
  haveI := H.ne
  obtain ⟨D, hx, hD⟩ := H.tc x
  obtain ⟨c, hc⟩ := H.sep (p := fun v => ∃ w, El m w x ∧ Bs m v w) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) D
  obtain ⟨z, hz, hmin⟩ := H.wf_el hw hy c ((hc y).2 ⟨hD x hx y hy, y, hy, H.bs_refl y⟩)
  obtain ⟨hzD, w, hw1, hw2⟩ := (hc z).1 hz
  refine ⟨w, hw1, fun a ha v hv hav => ?_⟩
  obtain ⟨b, hb, hab⟩ := hw2.symm.fwd a ha
  exact hmin b hb ((hc b).2 ⟨hD z hzD b hb, v, hv, H.bs_trans hab.symm hav⟩)
/-- a set with a well-founded empty set, closed under successors -/
lemma KK.inf : ∃ I, (∃ e, El m e I ∧ ∀ z, ¬ El m z e) ∧ (∀ n, El m n I → WF m n) ∧
    ∀ n, El m n I → ∃ n', El m n' I ∧ Suc m n n' := by
  haveI := H.ne
  obtain ⟨e, he⟩ := H.emp
  have heE : ∀ z, ¬ El m z e := fun z ⟨s, _, h⟩ => he s h
  have hew : WF m e := H.wf_of fun y hy => (heE y hy).elim
  obtain ⟨se, hse⟩ := H.sg e
  obtain ⟨C, h0, h⟩ := H.k (fun x y => (∃ n n', Sg m n x ∧ WF m n ∧ Suc m n n' ∧ Sg m n' y) ∨ (x = e ∧ Sg m e y))
    (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) e se
  have hw : ∀ n, El m n C → WF m n := by
    rintro n ⟨s, hs, hC⟩
    obtain ⟨x, ⟨k, n', -, h2, h3, h4⟩ | h1⟩ := (h s hC).1
    · obtain rfl := h4.inj H hs
      refine H.wf_of fun z hz => ?_
      rcases (h3 z).1 hz with hz | rfl
      exacts [H.wf_el h2 hz, h2]
    · exact h1.2.inj H hs ▸ hew
  refine ⟨C, ⟨e, ⟨se, hse, h0 (Or.inr ⟨rfl, hse⟩)⟩, heE⟩, hw, ?_⟩
  rintro n ⟨s, hs, hC⟩
  obtain ⟨n', hn'⟩ := H.ins n n
  obtain ⟨s', hs'⟩ := H.sg n'
  obtain ⟨z, h1 | h1, hz⟩ := (h s hC).2 s (fun _ => id) s' (Or.inl ⟨n, n', hs, hw n ⟨s, hs, hC⟩, hn', hs'⟩)
  · obtain ⟨k, k', h2, -, h3, h4⟩ := h1
    obtain rfl := h2.inj H hs
    exact ⟨k', ⟨z, h4, hz⟩, h3⟩
  · exact (he n (h1.1 ▸ (hs n).2 rfl)).elim
end

section
variable {A : Type} {m : A → A → Prop}
lemma Df.of {k} {R S : (Fin k → A) → Prop} (hR : Df m R) (hh : ∀ e, R e ↔ S e) : Df m S := by
  obtain ⟨φ, ε, h⟩ := hR; exact ⟨φ, ε, fun e => (h e).trans (hh e)⟩
/-- `π` maps the structure onto the extensional quotient `(W, w)` of its well-founded sets -/
structure IQ {A : Type} (m : A → A → Prop) {W : Type} (w : W → W → Prop) (π : A → W) : Prop where
  surj : ∀ X, ∃ x, WF m x ∧ π x = X
  eq : ∀ x y, WF m x → WF m y → (π x = π y ↔ Bs m x y)
  mem : ∀ X y, WF m y → (w X (π y) ↔ ∃ a, El m a y ∧ π a = X)
  eqq : ∀ x y, π x = π y ↔ Eqq m x y
  ep : ∀ x y, w (π x) (π y) ↔ Ep m x y
lemma KK.quot (H : KK m) : ∃ (W : Type) (w : W → W → Prop) (π : A → W), IQ m w π := by
  obtain ⟨e, he⟩ := H.emp
  have heE : ∀ z, ¬ El m z e := fun z ⟨s, _, h⟩ => he s h
  have hew : ∀ x, (∀ z, ¬ El m z x) → WF m x := fun x hx => H.wf_of fun y hy => (hx y hy).elim
  let st : Setoid {x // WF m x} := ⟨fun a b => Bs m a.1 b.1, fun a => H.bs_refl a.1, Bs.symm, H.bs_trans⟩
  have qe : ∀ a b : {x // WF m x}, (Quotient.mk st a = Quotient.mk st b ↔ Bs m a.1 b.1) := fun a b =>
    ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩
  obtain ⟨nm, hn1, hn2⟩ : ∃ nm : A → {x // WF m x}, (∀ x (h : WF m x), nm x = ⟨x, h⟩) ∧ ∀ x, ¬ WF m x → nm x = ⟨e, hew e heE⟩ :=
    ⟨fun x => if h : WF m x then ⟨x, h⟩ else ⟨e, hew e heE⟩, fun x h => dif_pos h, fun x h => dif_neg h⟩
  have n1 : ∀ x, Nm m x (nm x).1 := fun x => by
    by_cases h : WF m x
    · rw [hn1 x h]; exact Or.inl ⟨h, rfl⟩
    · rw [hn2 x h]; exact Or.inr ⟨h, heE⟩
  have n2 : ∀ x x', Nm m x x' → Bs m x' (nm x).1 := by
    rintro x x' (⟨h, rfl⟩ | ⟨h, h'⟩)
    · rw [hn1 _ h]; exact H.bs_refl _
    · rw [hn2 x h]; exact H.bs_ext (fun a ha => (h' a ha).elim) (fun a ha => (heE a ha).elim)
  let w : Quotient st → Quotient st → Prop := fun X Y => ∃ x y : {x // WF m x}, Quotient.mk st x = X ∧ Quotient.mk st y = Y ∧
    ∃ y', El m y' y.1 ∧ Bs m x.1 y'
  have wm : ∀ X (y : {x // WF m x}), w X (Quotient.mk st y) ↔ ∃ a, El m a y.1 ∧ Quotient.mk st (nm a) = X := by
    intro X y
    constructor
    · rintro ⟨x0, y0, rfl, h1, y', h2, h3⟩
      obtain ⟨a, ha, hab⟩ := ((qe _ _).1 h1).fwd y' h2
      refine ⟨a, ha, ?_⟩
      rw [hn1 a (H.wf_el y.2 ha), qe]; exact (H.bs_trans h3 hab).symm
    · rintro ⟨a, ha, rfl⟩
      refine ⟨nm a, y, rfl, rfl, a, ha, ?_⟩
      rw [hn1 a (H.wf_el y.2 ha)]; exact H.bs_refl a
  refine ⟨Quotient st, w, fun x => Quotient.mk st (nm x), ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro X
    induction X using Quotient.inductionOn with
    | h x => exact ⟨x.1, x.2, by rw [hn1 _ x.2]⟩
  · intro x y hx hy
    rw [hn1 x hx, hn1 y hy]; exact qe _ _
  · intro X y hy
    change w X (Quotient.mk st (nm y)) ↔ _
    rw [wm, hn1 y hy]
  · intro x y
    refine (qe _ _).trans ⟨fun h => ⟨_, _, n1 x, n1 y, h⟩, ?_⟩
    rintro ⟨x', y', h1, h2, h3⟩
    exact H.bs_trans (n2 _ _ h1).symm (H.bs_trans h3 (n2 _ _ h2))
  · intro x y
    refine (wm _ _).trans ?_
    by_cases hy : WF m y
    · rw [hn1 y hy]
      constructor
      · rintro ⟨a, ha, h⟩
        rw [qe, hn1 a (H.wf_el hy ha)] at h
        exact ⟨hy, _, n1 x, a, h.symm, ha⟩
      · rintro ⟨-, x', h1, a, h2, h3⟩
        refine ⟨a, h3, ?_⟩
        rw [qe, hn1 a (H.wf_el hy h3)]; exact H.bs_trans h2.symm (n2 _ _ h1)
    · rw [hn2 y hy]
      exact ⟨fun ⟨a, ha, _⟩ => (heE a ha).elim, fun h => (hy h.1).elim⟩
lemma tbf {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n) : (∃ i, t = #i) ∨ ∃ x, t = &x := by
  cases t with
  | bvar i => exact Or.inl ⟨i, rfl⟩
  | fvar x => exact Or.inr ⟨x, rfl⟩
  | func f _ => exact f.elim
variable {W : Type} {w : W → W → Prop} {π : A → W} (H : KK m) (q : IQ m w π)
include H q
/-- a relation definable in the quotient is definable in the structure -/
lemma IQ.pb (ε : ℕ → W) : ∀ {n : ℕ} (φ : SetTheorySemiproposition n),
    Df m (fun e : Fin n → A => exEv.choose w (fun i => π (e i)) ε φ) := by
  haveI := H.ne
  have tm : ∀ {n : ℕ} (t : Semiterm ℒₛₑₜ ℕ n), ∃ s : (Fin n → A) → A, Tm s ∧
      ∀ e, π (s e) = exTv.choose (fun i => π (e i)) ε t := by
    intro n t
    rcases tbf t with ⟨i, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨fun e => e i, Tm.v i, fun e => (tv_bvar (fun i => π (e i)) ε i).symm⟩
    · obtain ⟨a, -, ha⟩ := q.surj (ε x)
      exact ⟨fun _ => a, Tm.c a, fun e => ha.trans (tv_fvar _ _ _).symm⟩
  intro n φ
  induction φ with
  | verum => exact (Df.cst True).of fun e => (iff_of_true trivial ((ev_verum_raw _ _ _).2 trivial))
  | falsum => exact (Df.cst False).of fun e => by rw [ev_falsum_raw]
  | rel r v =>
    cases r with
    | eq =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Eqq hs ht).of fun e => by rw [ev_rel_eq, ← h1, ← h2]; exact (q.eqq _ _).symm
    | mem =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Ep hs ht).of fun e => by rw [ev_rel_mem, ← h1, ← h2]; exact (q.ep _ _).symm
  | nrel r v =>
    cases r with
    | eq =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Eqq hs ht).not.of fun e => by rw [ev_nrel_eq, ← h1, ← h2]; exact not_congr (q.eqq _ _).symm
    | mem =>
      obtain ⟨s, hs, h1⟩ := tm (v 0); obtain ⟨t, ht, h2⟩ := tm (v 1)
      exact (Df.Ep hs ht).not.of fun e => by rw [ev_nrel_mem, ← h1, ← h2]; exact not_congr (q.ep _ _).symm
  | and φ ψ ih1 ih2 => exact (ih1.and ih2).of fun e => by rw [ev_and_raw]
  | or φ ψ ih1 ih2 => exact (ih1.or ih2).of fun e => by rw [ev_or_raw]
  | @all k φ ih =>
    refine (Df.all (R := fun d e => exEv.choose w (fun i => π ((d :> e) i)) ε φ) (ih.of fun e => by rw [cons_eta e])).of fun e => ?_
    rw [ev_all_raw]
    have hc : ∀ d, (fun i => π ((d :> e) i)) = (π d :> fun i => π (e i)) := fun d => by
      funext i; cases i using Fin.cases <;> rfl
    exact ⟨fun h X => by obtain ⟨d, -, rfl⟩ := q.surj X; rw [← hc]; exact h d, fun h d => by rw [hc]; exact h (π d)⟩
  | @exs k φ ih =>
    refine (Df.ex (R := fun d e => exEv.choose w (fun i => π ((d :> e) i)) ε φ) (ih.of fun e => by rw [cons_eta e])).of fun e => ?_
    rw [ev_exs_raw]
    have hc : ∀ d, (fun i => π ((d :> e) i)) = (π d :> fun i => π (e i)) := fun d => by
      funext i; cases i using Fin.cases <;> rfl
    exact ⟨fun ⟨d, h⟩ => ⟨π d, by rw [← hc]; exact h⟩, fun ⟨X, h⟩ => by
      obtain ⟨d, -, rfl⟩ := q.surj X; exact ⟨d, by rw [hc]; exact h⟩⟩
/-- strong collection in the quotient -/
lemma IQ.sc {G : W → W → Prop} (hG : Df w (fun e : Fin 2 → W => G (e 0) (e 1))) (Z : W) :
    ∃ C, (∀ Y, w Y C → ∃ X, w X Z ∧ G X Y) ∧ ∀ X, w X Z → (∃ Y, G X Y) → ∃ Y, G X Y ∧ w Y C := by
  haveI := H.ne
  obtain ⟨φ, ε, h⟩ := hG
  obtain ⟨z, hz, rfl⟩ := q.surj Z
  obtain ⟨C, h1, h2⟩ := H.sc (G := fun t y => WF m y ∧ G (π t) (π y))
    ((Df.WF (Tm.v 1)).and ((q.pb H ε φ).of fun e => h _)) z
  have hC : WF m C := H.wf_of fun y hy => by obtain ⟨t, _, h, _⟩ := h1 y hy; exact h
  refine ⟨π C, fun Y hY => ?_, fun X hX ⟨Y, hY⟩ => ?_⟩
  · obtain ⟨a, ha, rfl⟩ := (q.mem _ _ hC).1 hY
    obtain ⟨t, ht, -, hh⟩ := h1 a ha
    exact ⟨π t, (q.mem _ _ hz).2 ⟨t, ht, rfl⟩, hh⟩
  · obtain ⟨t, ht, rfl⟩ := (q.mem _ _ hz).1 hX
    obtain ⟨y, hy, rfl⟩ := q.surj Y
    obtain ⟨y', hh, hy'⟩ := h2 t ht ⟨y, hy, hY⟩
    exact ⟨π y', hh.2, (q.mem _ _ hC).2 ⟨y', hy', rfl⟩⟩
lemma IQ.sep {p : W → Prop} (hp : Df w (fun e : Fin 1 → W => p (e 0))) (Z : W) : ∃ C, ∀ Y, w Y C ↔ w Y Z ∧ p Y := by
  obtain ⟨a⟩ := H.ne
  haveI : Nonempty W := ⟨π a⟩
  obtain ⟨C, h1, h2⟩ := q.sc H (G := fun X Y => Y = X ∧ p X) (Df.and (Df.eq (Tm.v 1) (Tm.v 0)) (Df.sub1 (R := p) hp (Tm.v 0))) Z
  refine ⟨C, fun Y => ⟨fun hY => ?_, fun hY => ?_⟩⟩
  · obtain ⟨X, h3, rfl, h4⟩ := h1 Y hY; exact ⟨h3, h4⟩
  · obtain ⟨X, ⟨rfl, -⟩, h⟩ := h2 Y hY.1 ⟨Y, rfl, hY.2⟩; exact h
lemma IQ.ext {X Y : W} (h : ∀ Z, w Z X ↔ w Z Y) : X = Y := by
  obtain ⟨x, hx, rfl⟩ := q.surj X; obtain ⟨y, hy, rfl⟩ := q.surj Y
  refine (q.eq _ _ hx hy).2 (H.bs_ext (fun a ha => ?_) (fun a ha => ?_))
  · obtain ⟨b, hb, hab⟩ := (q.mem _ _ hy).1 ((h _).1 ((q.mem _ _ hx).2 ⟨a, ha, rfl⟩))
    exact ⟨b, hb, ((q.eq _ _ (H.wf_el hy hb) (H.wf_el hx ha)).1 hab).symm⟩
  · obtain ⟨b, hb, hab⟩ := (q.mem _ _ hx).1 ((h _).2 ((q.mem _ _ hy).2 ⟨a, ha, rfl⟩))
    exact ⟨b, hb, ((q.eq _ _ (H.wf_el hx hb) (H.wf_el hy ha)).1 hab).symm⟩
lemma IQ.pair (X Y : W) : ∃ Z, ∀ U, w U Z ↔ U = X ∨ U = Y := by
  obtain ⟨x, hx, rfl⟩ := q.surj X; obtain ⟨y, hy, rfl⟩ := q.surj Y
  obtain ⟨c, hc⟩ := H.pE x y
  have hC : WF m c := H.wf_of fun z hz => by rcases (hc z).1 hz with rfl | rfl <;> assumption
  refine ⟨π c, fun U => (q.mem _ _ hC).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    rcases (hc a).1 ha with rfl | rfl
    exacts [Or.inl rfl, Or.inr rfl]
  · rintro (rfl | rfl)
    exacts [⟨x, (hc _).2 (Or.inl rfl), rfl⟩, ⟨y, (hc _).2 (Or.inr rfl), rfl⟩]
lemma IQ.union (X : W) : ∃ U, ∀ Z, w Z U ↔ ∃ V, w V X ∧ w Z V := by
  haveI := H.ne
  obtain ⟨x, hx, rfl⟩ := q.surj X
  obtain ⟨D, hxD, hD⟩ := H.tc x
  obtain ⟨u, hu⟩ := H.sep (p := fun a => ∃ b, El m b x ∧ El m a b) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) D
  have hU : WF m u := H.wf_of fun z hz => by
    obtain ⟨-, b, h1, h2⟩ := (hu z).1 hz; exact H.wf_el (H.wf_el hx h1) h2
  refine ⟨π u, fun Z => (q.mem _ _ hU).trans ⟨?_, ?_⟩⟩
  · rintro ⟨a, ha, rfl⟩
    obtain ⟨-, b, h1, h2⟩ := (hu a).1 ha
    exact ⟨π b, (q.mem _ _ hx).2 ⟨b, h1, rfl⟩, (q.mem _ _ (H.wf_el hx h1)).2 ⟨a, h2, rfl⟩⟩
  · rintro ⟨V, h1, h2⟩
    obtain ⟨b, hb, rfl⟩ := (q.mem _ _ hx).1 h1
    obtain ⟨a, ha, rfl⟩ := (q.mem _ _ (H.wf_el hx hb)).1 h2
    exact ⟨a, (hu a).2 ⟨hD b (hD x hxD b hb) a ha, b, hb, ha⟩, rfl⟩
lemma IQ.pow (X : W) : ∃ P, ∀ Z, w Z P ↔ ∀ U, w U Z → w U X := by
  haveI := H.ne
  obtain ⟨x, hx, rfl⟩ := q.surj X
  obtain ⟨P, hP⟩ := H.pow x
  obtain ⟨p, hp⟩ := H.sep (p := fun y => ∀ a, El m a y → El m a x) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) P
  have hW : ∀ y, (∀ a, El m a y → El m a x) → WF m y := fun y hy => H.wf_of fun a ha => H.wf_el hx (hy a ha)
  have hpW : WF m p := H.wf_of fun y hy => hW y ((hp y).1 hy).2
  refine ⟨π p, fun Z => (q.mem _ _ hpW).trans ⟨?_, fun h => ?_⟩⟩
  · rintro ⟨y, hy, rfl⟩ U hU
    have h1 := ((hp y).1 hy).2
    obtain ⟨a, ha, rfl⟩ := (q.mem _ _ (hW y h1)).1 hU
    exact (q.mem _ _ hx).2 ⟨a, h1 a ha, rfl⟩
  · obtain ⟨z, hz, rfl⟩ := q.surj Z
    obtain ⟨y, hy⟩ := H.sep (p := fun a => ∃ c, El m c z ∧ Bs m a c) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.Sg ?_ ?_ | with_reducible refine Df.El ?_ ?_ | with_reducible refine Df.Eqp ?_ ?_ ?_ | with_reducible refine Df.Trn ?_ | with_reducible refine Df.Bs ?_ ?_ | with_reducible refine Df.WF ?_ | with_reducible refine Df.Nm ?_ ?_ | with_reducible refine Df.Suc ?_ ?_ | with_reducible refine Df.Ep ?_ ?_ | with_reducible refine Df.Eqq ?_ ?_ | with_reducible refine Df.cst _)) x
    obtain ⟨y', hy', hyy⟩ := hP y fun a ha => ((hy a).1 ha).1
    have h1 : ∀ a, El m a y' → El m a x := fun a ha => ((hy a).1 ((hyy a).1 ha)).1
    refine ⟨y', (hp y').2 ⟨hy', h1⟩, (q.eq _ _ (hW y' h1) hz).2 (H.bs_ext (fun a ha => ((hy a).1 ((hyy a).1 ha)).2) fun c hc => ?_)⟩
    obtain ⟨a, ha, hac⟩ := (q.mem _ _ hx).1 (h _ ((q.mem _ _ hz).2 ⟨c, hc, rfl⟩))
    have := (q.eq _ _ (H.wf_el hx ha) (H.wf_el hz hc)).1 hac
    exact ⟨a, (hyy a).2 ((hy a).2 ⟨ha, c, hc, this⟩), this.symm⟩
lemma IQ.inf : ∃ I, (∀ e, (∀ z, ¬ w z e) → w e I) ∧ ∀ X, w X I → ∀ Y, (∀ Z, w Z Y ↔ Z = X ∨ w Z X) → w Y I := by
  obtain ⟨I, ⟨e, he, hee⟩, hI, hs⟩ := H.inf
  have hIW : WF m I := H.wf_of hI
  refine ⟨π I, fun E hE => ?_, fun X hX Y hY => ?_⟩
  · refine (q.mem _ _ hIW).2 ⟨e, he, q.ext H fun Z => iff_of_false (fun hZ => ?_) (hE Z)⟩
    obtain ⟨a, ha, -⟩ := (q.mem _ _ (hI e he)).1 hZ
    exact hee a ha
  · obtain ⟨n, hn, rfl⟩ := (q.mem _ _ hIW).1 hX
    obtain ⟨n', hn', hh⟩ := hs n hn
    refine (q.mem _ _ hIW).2 ⟨n', hn', q.ext H fun Z => ?_⟩
    rw [q.mem _ _ (hI n' hn'), hY, q.mem _ _ (hI n hn)]
    constructor
    · rintro ⟨a, ha, rfl⟩
      rcases (hh a).1 ha with ha | rfl
      exacts [Or.inr ⟨a, ha, rfl⟩, Or.inl rfl]
    · rintro (rfl | ⟨a, ha, rfl⟩)
      exacts [⟨n, (hh n).2 (Or.inr rfl), rfl⟩, ⟨a, (hh a).2 (Or.inl ha), rfl⟩]
lemma IQ.found (X : W) (h : ∃ Y, w Y X) : ∃ Y, w Y X ∧ ∀ Z, w Z X → ¬ w Z Y := by
  obtain ⟨x, hx, rfl⟩ := q.surj X
  obtain ⟨Y, hY⟩ := h
  obtain ⟨a, ha, -⟩ := (q.mem _ _ hx).1 hY
  obtain ⟨y, hy, hmin⟩ := H.found hx ha
  refine ⟨π y, (q.mem _ _ hx).2 ⟨y, hy, rfl⟩, fun Z hZ hZy => ?_⟩
  obtain ⟨v, hv, rfl⟩ := (q.mem _ _ hx).1 hZ
  obtain ⟨z, hz, hzv⟩ := (q.mem _ _ (H.wf_el hx hy)).1 hZy
  exact hmin z hz v hv ((q.eq _ _ (H.wf_el (H.wf_el hx hy) hz) (H.wf_el hx hv)).1 hzv)
end

section
variable {A : Type} {m : A → A → Prop} {W : Type} {w : W → W → Prop} {π : A → W} (H : KK m) (q : IQ m w π)
include H q
/-- the quotient is a model of `𝗭𝗙` -/
lemma IQ.model : Z W w := by
  obtain ⟨a0⟩ := H.ne
  haveI : Nonempty W := ⟨π a0⟩
  intro ψ hψ
  cases hψ with
  | axiom_of_equality φ hE =>
    cases hE with
    | refl => unfold Theory.Eq.refl; rw [ev_all]; intro x; rw [ev_eq_op]
    | symm =>
      unfold Theory.Eq.symm; rw [ev_all]; intro x; rw [ev_all]; intro y
      rw [ev_imp, ev_eq_op, ev_eq_op]; exact Eq.symm
    | trans =>
      unfold Theory.Eq.trans; rw [ev_all]; intro x; rw [ev_all]; intro y; rw [ev_all]; intro z
      rw [ev_imp, ev_imp, ev_eq_op, ev_eq_op, ev_eq_op]; exact Eq.trans
    | funcExt f => exact f.elim
    | relExt r =>
      unfold Theory.Eq.relExt
      rw [ev_allClosure_iff]; intro b
      cases r with
      | eq =>
        rw [ev_imp, ev_imp]; intro hc hr
        simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, ev_and, ev_verum, ev_eq_op, tv_bvar] at hc
        rw [ev_rel_eq, tv_bvar, tv_bvar] at hr ⊢
        exact hc.1.symm.trans (hr.trans hc.2.1)
      | mem =>
        rw [ev_imp, ev_imp]; intro hc hr
        simp only [Matrix.conj, Matrix.vecTail, Function.comp_apply, ev_and, ev_verum, ev_eq_op, tv_bvar] at hc
        rw [ev_rel_mem, tv_bvar, tv_bvar] at hr ⊢
        have h1 := hc.1; have h2 := hc.2.1
        exact h1 ▸ h2 ▸ hr
  | axiom_of_empty_set =>
    unfold Axiom.empty; rw [ev_exs]
    obtain ⟨o, ho⟩ := q.sep H (p := fun _ => False) (Df.cst False) (π a0)
    refine ⟨o, ?_⟩
    rw [ev_all]; intro y; rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; exact fun h => ((ho y).1 h).2
  | axiom_of_extentionality =>
    unfold Axiom.extentionality; rw [ev_all]; intro x; rw [ev_all]; intro y
    rw [ev_iff, ev_eq_op, tv_bvar, tv_bvar, ev_all]
    refine ⟨fun e z => ?_, fun hh => q.ext H fun z => ?_⟩
    · rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      have e' : x = y := e
      subst e'; exact Iff.rfl
    · have := hh z
      rw [ev_iff, ev_mem_op, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this; exact this
  | axiom_of_pairing =>
    unfold Axiom.pairing; rw [ev_all]; intro x; rw [ev_all]; intro y; rw [ev_exs]
    obtain ⟨z, hz⟩ := q.pair H x y
    refine ⟨z, ?_⟩; rw [ev_all]; intro w
    rw [ev_iff, ev_mem_op, ev_or, ev_eq_op, ev_eq_op, tv_bvar, tv_bvar, tv_bvar, tv_bvar]; exact hz w
  | axiom_of_union =>
    unfold Axiom.union; rw [ev_all]; intro x; rw [ev_exs]
    obtain ⟨y, hy⟩ := q.union H x
    refine ⟨y, ?_⟩; rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (exists_congr fun w => and_congr Iff.rfl ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar]; rfl
  | axiom_of_power_set =>
    unfold Axiom.power; rw [ev_all]; intro x; rw [ev_exs]
    obtain ⟨y, hy⟩ := q.pow H x
    refine ⟨y, ?_⟩; rw [ev_all]; intro z
    unfold isSubsetOf
    rw [ev_iff, ev_mem_op, ev_subst, ev_ballMem, tv_bvar, tv_bvar]
    refine (hy z).trans (forall_congr' fun v => ?_)
    rw [ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
    change _ ↔ (w v (exTv.choose (z :> y :> x :> (Fin.elim0 : Fin 0 → W)) Empty.elim #0) →
      w v (exTv.choose (z :> y :> x :> (Fin.elim0 : Fin 0 → W)) Empty.elim #2))
    rw [tv_bvar, tv_bvar]; exact Iff.rfl
  | axiom_of_infinity =>
    unfold Axiom.infinity; rw [ev_exs]
    obtain ⟨I, h1, h2⟩ := q.inf H
    refine ⟨I, ?_⟩
    rw [ev_and, ev_all, ev_ballMem]
    refine ⟨fun e => ?_, fun x hx => ?_⟩
    · rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar]
      exact h1 e
    · rw [tv_bvar] at hx
      rw [ev_all]; intro x'
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar]
      exact h2 x hx x'
  | axiom_of_foundation =>
    unfold Axiom.foundation; rw [ev_all]; intro x
    rw [ev_imp, ev_isNonempty, ev_bexsMem, tv_bvar]
    intro hy
    obtain ⟨y0, hy0, hmin⟩ := q.found H x hy
    refine ⟨y0, hy0, ?_⟩
    rw [ev_ballMem]; intro z hz; rw [tv_bvar] at hz
    rw [ev_neg, ev_mem_op, tv_bvar, tv_bvar]; exact hmin z hz
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    refine (ev_univCl_iff _ (π a0) _).2 fun ε => ?_
    rw [ev_all]; intro x; rw [ev_exs]
    obtain ⟨y, hy⟩ := q.sep H (p := fun z => exEv.choose w ![z] ε φ)
      ⟨φ, ε, fun e => by rw [show e = ![e 0] from funext fun i => by fin_cases i; rfl]; rfl⟩ x
    refine ⟨y, ?_⟩; rw [ev_all]; intro z
    rw [ev_iff, ev_mem_op, ev_and, ev_mem_op, ev_subst, tv_bvar, tv_bvar, tv_bvar]
    refine (hy z).trans (and_congr Iff.rfl (ev_congr _ φ ?_ rfl))
    funext i; fin_cases i
    change z = exTv.choose _ _ #0
    exact (tv_bvar (z :> y :> x :> Fin.elim0) ε 0).symm
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    refine (ev_univCl_iff _ (π a0) _).2 fun ε => ?_
    rw [ev_imp]; intro hdom
    let F : W → W → Prop := fun x y => exEv.choose w ![x, y] ε φ
    have hF : Df w (fun e : Fin 2 → W => F (e 0) (e 1)) :=
      ⟨φ, ε, fun e => ev_congr _ φ (funext fun i => by fin_cases i <;> rfl) rfl⟩
    have hF' : ∀ x, ∃! y, F x y := by
      intro x
      rw [ev_all] at hdom
      have := hdom x; rw [ev_existsUnique] at this
      have e : ∀ y, exEv.choose w (y :> x :> Fin.elim0) ε (φ ⇜ ![#1, #0]) ↔ F x y := fun y => by
        rw [ev_subst]
        refine ev_congr _ φ ?_ rfl
        funext i; fin_cases i <;> exact tv_bvar _ _ _
      obtain ⟨y, hy, hu⟩ := this
      exact ⟨y, (e y).1 hy, fun z hz => hu z ((e z).2 hz)⟩
    rw [ev_all]; intro X; rw [ev_exs]
    obtain ⟨Y, h1, h2⟩ := q.sc H hF X
    refine ⟨Y, ?_⟩; rw [ev_all]; intro y
    rw [ev_iff, ev_mem_op, ev_bexsMem, tv_bvar, tv_bvar, tv_bvar]
    have e : ∀ x, exEv.choose w (x :> y :> Y :> X :> Fin.elim0) ε (φ ⇜ ![#0, #1]) ↔ F x y := fun x => by
      rw [ev_subst]
      refine ev_congr _ φ ?_ rfl
      funext i; fin_cases i <;> exact tv_bvar _ _ _
    refine ⟨fun h => ?_, fun ⟨x, h3, h4⟩ => ?_⟩
    · obtain ⟨x, h3, h4⟩ := h1 y h; exact ⟨x, h3, (e x).2 h4⟩
    · obtain ⟨z, h5, h6⟩ := h2 x h3 ⟨y, (e x).1 h4⟩
      obtain ⟨u, -, hu⟩ := hF' x
      rwa [hu y ((e x).1 h4), ← hu z h5]
end
/-- the schema for formulas with finitely many parameters gives the schema for definable relations -/
lemma KK.intro {A : Type} {R : A → A → Prop} (hA : Nonempty A) (hi : ∀ x, ¬ R x x)
    (h : ∀ k (φ : SetTheorySemisentence (k + 2)) (p : Fin k → A),
      KS.KF R (fun x y => exEv.choose R (x :> y :> p) Empty.elim φ)) : KK R := by
  refine ⟨hA, hi, fun F ⟨φ, ε, hF⟩ => ?_⟩
  have := h φ.fvSup ((Rew.bind (fun i => #(Fin.castLE (by omega) i))
    (fun n => if hn : n < φ.fvSup then #(⟨n + 2, by omega⟩) else #0) : Rew ℒₛₑₜ ℕ 2 Empty (φ.fvSup + 2)) ▹ φ) (fun i => ε i.val)
  convert this using 1
  funext x y
  rw [ev_rew]
  refine propext (((ev_congr R φ (funext fun i => ?_) rfl).trans (hF ![x, y])).symm.trans (ev_congr_fv R φ _ _ _ fun n hn => ?_))
  · refine (tv_bvar _ _ _).trans ?_
    fin_cases i <;> rfl
  · have hn' := lt_fvSup_of_mem hn
    change _ = exTv.choose _ _ (if hn : n < φ.fvSup then #(⟨n + 2, by omega⟩) else #0)
    rw [dif_pos hn', tv_bvar]; rfl
theorem h2 : ∃ ε : SetTheorySemisentence 2, ∀ (A : Type) (R : A → A → Prop), KK R →
    ∃ (W : Type) (w : W → W → Prop) (π : A → W), Z W w ∧ Function.Surjective π ∧
      ∀ x y, w (π x) (π y) ↔ exEv.choose R ![x, y] Empty.elim ε := by
  obtain ⟨ε, h⟩ := un_Ep
  refine ⟨ε, fun A R H => ?_⟩
  obtain ⟨W, w, π, q⟩ := H.quot
  exact ⟨W, w, π, q.model H, fun X => (q.surj X).imp fun _ => And.right, fun x y => (q.ep x y).trans (h A R ![x, y]).symm⟩


theorem final : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1.H2 := by
  have e0 : ∀ {A : Type} (e : Fin 0 → A), e = ![] := fun e => Subsingleton.elim _ _
  obtain ⟨ε, h⟩ := h2
  refine ⟨ε, fun A R hA hi hk => ?_⟩
  obtain ⟨W, w, π, h1, h3, h4⟩ := h A R (KK.intro hA hi fun k φ p a b => hk k φ p a b)
  exact ⟨W, w, π, fun ψ hψ => by have := h1 ψ hψ; rwa [e0 Fin.elim0] at this, h3, h4⟩

end OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1.H2 := OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H2.final
