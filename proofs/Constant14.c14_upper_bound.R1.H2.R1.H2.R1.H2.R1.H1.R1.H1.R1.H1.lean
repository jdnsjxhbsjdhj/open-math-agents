import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Uniform arithmetic on the von Neumann numbers of a model of ZF.

`Un`, `Df` give definability without and with parameters, and `Rc` is recursion on the numbers of a model.
`UW`, `UF` are relations and functions on the numbers that have one definition for all models. `UW.ind` is
induction for them. Induction gives a commutative semiring (`sr`) with the order facts `Ar`, and the
properties of the Cantor pair code `zP` and of the formula codes `zg` are algebra in this semiring.
-/
namespace OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1 (exN)
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1 (exArithmetic exAx exAdvance)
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

/-! ## Set theory inside a model -/
/-- `q` is the Kuratowski pair of `a`, `b` -/
def isP {V : Type} (m : V → V → Prop) (q a b : V) : Prop :=
  ∃ s d, (∀ w, m w s ↔ w = a) ∧ (∀ w, m w d ↔ w = a ∨ w = b) ∧ ∀ w, m w q ↔ w = s ∨ w = d

lemma un_isP : Un 3 (fun _ m e => isP m (e 0) (e 1) (e 2)) := by
  unfold isP; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma Un.pair {k} (i j l : Fin k) : Un k (fun _ m e => isP m (e i) (e j) (e l)) := un_isP.rw ![i, j, l]
lemma Df.pair {V : Type} {m : V → V → Prop} [Nonempty V] {k} {a b c : (Fin k → V) → V} (ha : Tm a) (hb : Tm b) (hc : Tm c) :
    Df m (fun e => isP m (a e) (b e) (c e)) := un_isP.df3 (p := fun _ m => isP m) ha hb hc

lemma Z.ne {V : Type} {m : V → V → Prop} (h : Z V m) : Nonempty V := (zf_empty h).nonempty
lemma Z.kp {V : Type} {m : V → V → Prop} (h : Z V m) {q a b : V} :
    exEv.choose m ![q, a, b] Empty.elim SetTheory.kpair.dfn ↔ isP m q a b := kpair_eval_iff h q a b

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.pex (a b : V) : ∃ q, isP m q a b := by
  obtain ⟨q, hq⟩ := kpair_exists h a b; exact ⟨q, h.kp.1 hq⟩
lemma Z.pinj {q a b c d : V} (h1 : isP m q a b) (h2 : isP m q c d) : a = c ∧ b = d :=
  kpair_inj h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.puq {q r a b : V} (h1 : isP m q a b) (h2 : isP m r a b) : q = r :=
  kpair_uniq h (h.kp.2 h1) (h.kp.2 h2)
lemma Z.ext {x y : V} (hh : ∀ z, m z x ↔ m z y) : x = y := (zf_ext h x y).2 hh
lemma Z.irr (x : V) : ¬ m x x := no_self_mem h x
lemma Z.sep {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) :
    ∃ y, ∀ z, m z y ↔ m z x ∧ p z := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨y, hy⟩ := zf_sep h φ ε x
  exact ⟨y, fun z => (hy z).trans (and_congr Iff.rfl (hφ ![z]))⟩
/-- a definable class inside a set is a set -/
lemma Z.sep' {p : V → Prop} (hp : Df m (fun e : Fin 1 → V => p (e 0))) (x : V) (hx : ∀ z, p z → m z x) :
    ∃ y, ∀ z, m z y ↔ p z := by
  obtain ⟨y, hy⟩ := h.sep hp x
  exact ⟨y, fun z => (hy z).trans ⟨fun a => a.2, fun a => ⟨hx z a, a⟩⟩⟩
lemma Z.rep {p : V → V → Prop} (hp : Df m (fun e : Fin 2 → V => p (e 0) (e 1))) (hf : ∀ x, ∃! y, p x y) (X : V) :
    ∃ Y, ∀ y, m y Y ↔ ∃ x, m x X ∧ p x y := by
  obtain ⟨φ, ε, hφ⟩ := hp
  obtain ⟨Y, hY⟩ := zf_rep h φ ε (fun x => by
    obtain ⟨y, h1, h2⟩ := hf x
    exact ⟨y, (hφ ![x, y]).2 h1, fun z hz => h2 z ((hφ ![x, z]).1 hz)⟩) X
  exact ⟨Y, fun y => (hY y).trans (exists_congr fun x => and_congr Iff.rfl (hφ ![x, y]))⟩
lemma Z.un2 (a b : V) : ∃ c, ∀ z, m z c ↔ m z a ∨ m z b := by
  obtain ⟨d, hd⟩ := zf_pair h a b
  obtain ⟨c, hc⟩ := zf_union h d
  refine ⟨c, fun z => (hc z).trans ⟨?_, ?_⟩⟩
  · rintro ⟨w, hw, hz⟩; rcases (hd w).1 hw with rfl | rfl
    · exact Or.inl hz
    · exact Or.inr hz
  · rintro (hz | hz)
    · exact ⟨a, (hd a).2 (Or.inl rfl), hz⟩
    · exact ⟨b, (hd b).2 (Or.inr rfl), hz⟩
/-- a set containing all components of the pairs in `a` -/
lemma Z.comp (a : V) : ∃ u, ∀ q x y, m q a → isP m q x y → m x u ∧ m y u := by
  obtain ⟨b, hb⟩ := zf_union h a
  obtain ⟨u, hu⟩ := zf_union h b
  refine ⟨u, fun q x y hq hp => ?_⟩
  obtain ⟨s, d, hs, hd, hw⟩ := hp
  have : m d b := (hb d).2 ⟨q, hq, (hw d).2 (Or.inr rfl)⟩
  exact ⟨(hu x).2 ⟨d, this, (hd x).2 (Or.inl rfl)⟩, (hu y).2 ⟨d, this, (hd y).2 (Or.inr rfl)⟩⟩
lemma Z.pow (x : V) : ∃ y, ∀ z, m z y ↔ ∀ w, m w z → m w x := by
  have h0 := h Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h0; rw [ev_all] at h0
  have h1 := h0 x; rw [ev_exs] at h1; obtain ⟨y, hy⟩ := h1
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  unfold isSubsetOf at hz
  rw [ev_iff, ev_mem_op, ev_subst, ev_ballMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (forall_congr' fun w => ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]
  change m w (exTv.choose _ _ #0) → m w (exTv.choose _ _ #2) ↔ _
  rw [tv_bvar, tv_bvar]; exact Iff.rfl
end

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.prod (a b : V) : ∃ c, ∀ q, m q c ↔ ∃ x y, m x a ∧ m y b ∧ isP m q x y := by
  haveI := h.ne
  obtain ⟨u, hu⟩ := h.un2 a b
  obtain ⟨p, hp⟩ := h.pow u
  obtain ⟨r, hr⟩ := h.pow p
  refine h.sep' (p := fun q => ∃ x y, m x a ∧ m y b ∧ isP m q x y) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) r ?_
  rintro q ⟨x, y, hx, hy, s, d, hs, hd, hw⟩
  rw [hr]; intro w hq; rw [hp]; intro t ht
  rcases (hw w).1 hq with rfl | rfl
  · rw [(hs t).1 ht]; exact (hu x).2 (Or.inl hx)
  · rcases (hd t).1 ht with rfl | rfl
    · exact (hu _).2 (Or.inl hx)
    · exact (hu _).2 (Or.inr hy)
/-- a definable total functional relation has a set closed under it -/
lemma Z.closed {G : V → V → Prop} (hG : Df m (fun e : Fin 2 → V => G (e 0) (e 1))) (hf : ∀ x, ∃! y, G x y) (a : V) :
    ∃ C, m a C ∧ ∀ x y, m x C → G x y → m y C := by
  haveI := h.ne
  obtain ⟨o, ho⟩ := zf_empty h
  let sc : V → V → Prop := fun k j => ∀ z, m z k ↔ z = j ∨ m z j
  let Att : V → Prop := fun f => ∀ p, m p f → ∃ k y, isP m p k y ∧ ((k = o ∧ y = a) ∨
    ∃ j z r, sc k j ∧ G z y ∧ isP m r j z ∧ m r f)
  let Val : V → V → Prop := fun n c => ∃ f, Att f ∧ ∃ p, isP m p n c ∧ m p f
  have hinf : ∃ I, m o I ∧ ∀ x, m x I → ∀ y, sc y x → m y I := by
    have h0 := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
    unfold Axiom.infinity at h0; rw [ev_exs] at h0; obtain ⟨I, hI⟩ := h0
    rw [ev_and, ev_all, ev_ballMem] at hI
    refine ⟨I, ?_, fun x hx y hy => ?_⟩
    · have := hI.1 o; rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at this; exact this ho
    · have := hI.2 x (by rw [tv_bvar]; exact hx)
      rw [ev_all] at this; have := this y
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this; exact this hy
  obtain ⟨I, hI0, hI1⟩ := hinf
  have scinj : ∀ k j j', sc k j → sc k j' → j = j' := by
    intro k j j' h1 h2
    rcases (h2 j).1 ((h1 j).2 (Or.inl rfl)) with e | e
    · exact e
    rcases (h1 j').1 ((h2 j').2 (Or.inl rfl)) with e' | e'
    · exact e'.symm
    · exact absurd e' (no_two_cycle h e)
  have hins : ∀ f n c, Att f → ((n = o ∧ c = a) ∨ ∃ j z r, sc n j ∧ G z c ∧ isP m r j z ∧ m r f) → Val n c := by
    intro f n c hA hc
    obtain ⟨p, hp⟩ := h.pex n c
    obtain ⟨f', hf'⟩ := exists_insert h p f
    refine ⟨f', fun q hq => ?_, p, hp, (hf' p).2 (Or.inl rfl)⟩
    rcases (hf' q).1 hq with rfl | hq
    · refine ⟨n, c, hp, hc.imp id ?_⟩
      rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
    · obtain ⟨k, y, h1, h2⟩ := hA q hq
      refine ⟨k, y, h1, h2.imp id ?_⟩
      rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
  have v0 : Val o a := hins o o a (fun p hp => absurd hp (ho p)) (Or.inl ⟨rfl, rfl⟩)
  have v1 : ∀ n n' c d, Val n c → sc n' n → G c d → Val n' d := by
    rintro n n' c d ⟨f, hA, p, hp, hpf⟩ hs hg
    exact hins f n' d hA (Or.inr ⟨n, c, p, hs, hg, hp, hpf⟩)
  have vu : ∀ n c c', Val n c → Val n c' → c = c' := by
    rintro n c c' ⟨f, hA, p, hp, hpf⟩ ⟨f', hA', p', hp', hpf'⟩
    obtain ⟨u, hu⟩ := h.comp f
    by_contra hne
    obtain ⟨B, hB⟩ := h.sep (p := fun k => ∃ y y' q q', isP m q k y ∧ m q f ∧ isP m q' k y' ∧ m q' f' ∧ ¬ y = y')
      (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) u
    obtain ⟨k, hk, hmin⟩ := zf_found h B ⟨n, (hB n).2 ⟨(hu p n c hpf hp).1, c, c', p, p', hp, hpf, hp', hpf', hne⟩⟩
    obtain ⟨-, y, y', q, q', h1, h2, h3, h4, h5⟩ := (hB k).1 hk
    obtain ⟨k1, y1, a1, a2⟩ := hA q h2
    obtain ⟨rfl, rfl⟩ := h.pinj h1 a1
    obtain ⟨k2, y2, b1, b2⟩ := hA' q' h4
    obtain ⟨rfl, rfl⟩ := h.pinj h3 b1
    rcases a2 with ⟨rfl, rfl⟩ | ⟨j, z, r, c1, c2, c3, c4⟩
    · rcases b2 with ⟨-, rfl⟩ | ⟨j, z, r, c1, -⟩
      · exact h5 rfl
      · exact ho j ((c1 j).2 (Or.inl rfl))
    · rcases b2 with ⟨rfl, rfl⟩ | ⟨j', z', r', d1, d2, d3, d4⟩
      · exact ho j ((c1 j).2 (Or.inl rfl))
      · obtain rfl := scinj _ _ _ c1 d1
        have : z = z' := by
          by_contra hz
          exact hmin j ((hB j).2 ⟨(hu r j z c4 c3).1, z, z', r, r', c3, c4, d3, d4, hz⟩) ((c1 j).2 (Or.inl rfl))
        subst this
        exact h5 ((hf z).unique c2 d2)
  obtain ⟨C, hC⟩ := h.rep (p := fun n y => Val n y ∨ ((¬ ∃ y', Val n y') ∧ y = a))
    (by simp only [Val, Att, sc]; repeat first | with_reducible refine hG.sub2 ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) (fun n => by
      by_cases hv : ∃ y, Val n y
      · obtain ⟨y, hy⟩ := hv
        exact ⟨y, Or.inl hy, fun z hz => vu n z y (hz.resolve_right fun hh => hh.1 ⟨y, hy⟩) hy⟩
      · exact ⟨a, Or.inr ⟨hv, rfl⟩, fun z hz => (hz.resolve_left fun hh => hv ⟨z, hh⟩).2⟩) I
  refine ⟨C, (hC a).2 ⟨o, hI0, Or.inl v0⟩, fun x y hx hg => ?_⟩
  obtain ⟨n, hn, hv⟩ := (hC x).1 hx
  rcases hv with hv | ⟨-, rfl⟩
  · obtain ⟨n', hn'⟩ := exists_succ h n
    exact (hC y).2 ⟨n', hI1 n hn n' hn', Or.inl (v1 n n' x y hv hn' hg)⟩
  · obtain ⟨n', hn'⟩ := exists_succ h o
    exact (hC y).2 ⟨n', hI1 o hI0 n' hn', Or.inl (v1 o n' x y v0 hn' hg)⟩
end

lemma Df.of {k} {R S : (Fin k → V) → Prop} (hR : Df m R) (hh : ∀ e, R e ↔ S e) : Df m S := by
  rwa [← funext fun e => propext (hh e)]
section
variable {V : Type} {m : V → V → Prop}
/-- the numbers of a structure -/
def Nn (m : V → V → Prop) (x : V) : Prop := ∀ I, (∀ e, (∀ z, ¬ m z e) → m e I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m x I
lemma un_Nn : Un 1 (fun _ m e => Nn m (e 0)) := by
  unfold Nn; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma Un.nn {k} (i : Fin k) : Un k (fun _ m e => Nn m (e i)) := un_Nn.rw ![i]
lemma Df.nn [Nonempty V] {k} {a : (Fin k → V) → V} (ha : Tm a) : Df m (fun e => Nn m (a e)) := un_Nn.df1 ha

lemma Nn.zero {e : V} (he : ∀ z, ¬ m z e) : Nn m e := fun _ h _ => h e he
lemma Nn.succ {x y : V} (hx : Nn m x) (hy : ∀ z, m z y ↔ m z x ∨ z = x) : Nn m y := fun I h1 h2 => h2 x y (hx I h1 h2) hy

variable (h : Z V m)
include h
lemma Z.ind {R : V → Prop} (hR : Df m (fun e : Fin 1 → V => R (e 0))) (h0 : ∀ e, (∀ z, ¬ m z e) → R e)
    (hs : ∀ x y, Nn m x → R x → (∀ z, m z y ↔ m z x ∨ z = x) → R y) {x : V} (hx : Nn m x) : R x := by
  haveI := h.ne
  have h0' := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  have hI : ∃ I, (∀ e, (∀ z, ¬ m z e) → m e I) ∧ (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) := by
    unfold Axiom.infinity at h0'; rw [ev_exs] at h0'; obtain ⟨I, hI⟩ := h0'
    rw [ev_and, ev_all, ev_ballMem] at hI
    refine ⟨I, fun e he => ?_, fun x y hx hy => ?_⟩
    · have := hI.1 e; rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at this; exact this he
    · have := hI.2 x (by rw [tv_bvar]; exact hx)
      rw [ev_all] at this; have := this y
      rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at this
      exact this fun z => (hy z).trans or_comm
  obtain ⟨I, hI1, hI2⟩ := hI
  obtain ⟨J, hJ⟩ := h.sep (p := fun z => Nn m z ∧ R z) (Df.and (Df.nn (Tm.v _)) hR) I
  exact ((hJ x).1 (hx J (fun e he => (hJ e).2 ⟨hI1 e he, .zero he, h0 e he⟩) fun x y hx hy =>
    (hJ y).2 ⟨hI2 x y ((hJ x).1 hx).1 hy, ((hJ x).1 hx).2.1.succ hy, hs x y ((hJ x).1 hx).2.1 ((hJ x).1 hx).2.2 hy⟩)).2.2
lemma Z.ntr {x : V} (hx : Nn m x) : ∀ y, m y x → Nn m y ∧ ∀ z, m z y → m z x := by
  haveI := h.ne
  refine h.ind (R := fun x => ∀ y, m y x → Nn m y ∧ ∀ z, m z y → m z x) ?_ (fun e he y hy => (he y hy).elim) ?_ hx
  · repeat first | with_reducible refine Df.nn ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro x y hx ih hy z hz
    rcases (hy z).1 hz with h1 | rfl
    · exact ⟨(ih z h1).1, fun u hu => (hy u).2 (Or.inl ((ih z h1).2 u hu))⟩
    · exact ⟨hx, fun u hu => (hy u).2 (Or.inl hu)⟩
/-- strong induction -/
lemma Z.sind {R : V → Prop} (hR : Df m (fun e : Fin 1 → V => R (e 0)))
    (hs : ∀ x, Nn m x → (∀ y, m y x → R y) → R x) {x : V} (hx : Nn m x) : R x := by
  haveI := h.ne
  refine hs x hx (h.ind (R := fun x => ∀ y, m y x → R y) ?_ (fun e he y hy => (he y hy).elim) ?_ hx)
  · repeat first | with_reducible refine hR.sub1 ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro x y hx ih hy z hz
    rcases (hy z).1 hz with h1 | rfl
    · exact ih z h1
    · exact hs _ hx ih
end


/-! ## Recursion on the numbers of a model -/
/-- `k` is the successor of `j` -/
def sc {V : Type} (m : V → V → Prop) (k j : V) : Prop := ∀ z, m z k ↔ m z j ∨ z = j
/-- the relation that recursion with the start `B` and the step `G` gives -/
def Rc {V : Type} (m : V → V → Prop) (B : V → Prop) (G : V → V → Prop) (n c : V) : Prop :=
  ∃ f, (∀ q, m q f → ∃ k y, isP m q k y ∧ (((∀ z, ¬ m z k) ∧ B y) ∨
    ∃ j z r, sc m k j ∧ G z y ∧ isP m r j z ∧ m r f)) ∧ ∃ q, isP m q n c ∧ m q f

section
variable {V : Type} {m : V → V → Prop} (h : Z V m) {B : V → Prop} {G : V → V → Prop}
include h
lemma sc_inj {k j j' : V} (h1 : sc m k j) (h2 : sc m k j') : j = j' := by
  rcases (h2 j).1 ((h1 j).2 (Or.inr rfl)) with e | e
  · rcases (h1 j').1 ((h2 j').2 (Or.inr rfl)) with e' | e'
    · exact absurd e' (no_two_cycle h e)
    · exact e'.symm
  · exact e
lemma Rc.ins {f n c : V} (hA : ∀ q, m q f → ∃ k y, isP m q k y ∧ (((∀ z, ¬ m z k) ∧ B y) ∨
    ∃ j z r, sc m k j ∧ G z y ∧ isP m r j z ∧ m r f))
    (hc : ((∀ z, ¬ m z n) ∧ B c) ∨ ∃ j z r, sc m n j ∧ G z c ∧ isP m r j z ∧ m r f) : Rc m B G n c := by
  obtain ⟨p, hp⟩ := h.pex n c
  obtain ⟨f', hf'⟩ := exists_insert h p f
  refine ⟨f', fun q hq => ?_, p, hp, (hf' p).2 (Or.inl rfl)⟩
  rcases (hf' q).1 hq with rfl | hq
  · refine ⟨n, c, hp, hc.imp id ?_⟩
    rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
  · obtain ⟨k, y, h1, h2⟩ := hA q hq
    refine ⟨k, y, h1, h2.imp id ?_⟩
    rintro ⟨j, z, r, h1, h2, h3, h4⟩; exact ⟨j, z, r, h1, h2, h3, (hf' r).2 (Or.inr h4)⟩
lemma Rc.zero {e c : V} (he : ∀ z, ¬ m z e) (hc : B c) : Rc m B G e c := by
  obtain ⟨o, ho⟩ := zf_empty h
  exact Rc.ins h (f := o) (fun p hp => absurd hp (ho p)) (Or.inl ⟨he, hc⟩)
lemma Rc.succ {n n' c d : V} (h1 : Rc m B G n c) (hs : sc m n' n) (hg : G c d) : Rc m B G n' d := by
  obtain ⟨f, hA, p, hp, hpf⟩ := h1
  exact Rc.ins h hA (Or.inr ⟨n, c, p, hs, hg, hp, hpf⟩)
lemma Rc.inv {n c : V} (h1 : Rc m B G n c) : ((∀ z, ¬ m z n) ∧ B c) ∨ ∃ j z, sc m n j ∧ G z c ∧ Rc m B G j z := by
  obtain ⟨f, hA, p, hp, hpf⟩ := h1
  obtain ⟨k, y, h1, h2⟩ := hA p hpf
  obtain ⟨rfl, rfl⟩ := h.pinj hp h1
  refine h2.imp id ?_
  rintro ⟨j, z, r, h3, h4, h5, h6⟩; exact ⟨j, z, h3, h4, f, hA, r, h5, h6⟩
lemma Z.rc (dB : Df m (fun e : Fin 1 → V => B (e 0))) (dG : Df m (fun e : Fin 2 → V => G (e 0) (e 1)))
    (hB : ∃ c, Nn m c ∧ B c ∧ ∀ c', B c' → c' = c)
    (hG : ∀ z, Nn m z → ∃ c, Nn m c ∧ G z c ∧ ∀ c', G z c' → c' = c) {n : V} (hn : Nn m n) :
    ∃ c, Nn m c ∧ Rc m B G n c ∧ ∀ c', Rc m B G n c' → c' = c := by
  haveI := h.ne
  refine h.ind (R := fun n => ∃ c, Nn m c ∧ Rc m B G n c ∧ ∀ c', Rc m B G n c' → c' = c) ?_ ?_ ?_ hn
  · unfold Rc sc
    repeat first | with_reducible refine Df.nn ?_ | with_reducible refine dB.sub1 ?_ | with_reducible refine dG.sub2 ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
  · intro e he
    obtain ⟨c, h1, h2, h3⟩ := hB
    refine ⟨c, h1, Rc.zero h he h2, fun c' h4 => ?_⟩
    rcases Rc.inv h h4 with h5 | ⟨j, z, h5, -⟩
    · exact h3 _ h5.2
    · exact (he j ((h5 j).2 (Or.inr rfl))).elim
  · rintro x y hx ⟨c, h1, h2, h3⟩ hy
    obtain ⟨d, h4, h5, h6⟩ := hG c h1
    refine ⟨d, h4, h2.succ h hy h5, fun d' h7 => ?_⟩
    rcases Rc.inv h h7 with h8 | ⟨j, z, h8, h9, h10⟩
    · exact (h8.1 x ((hy x).2 (Or.inr rfl))).elim
    · obtain rfl := sc_inj h hy h8
      obtain rfl := h3 _ h10
      exact h6 _ h9
end

/-- the graph of addition -/
def aG {V : Type} (m : V → V → Prop) (p n c : V) : Prop := Rc m (fun y => y = p) (fun z y => sc m y z) n c
/-- the graph of multiplication -/
def mG {V : Type} (m : V → V → Prop) (p n c : V) : Prop :=
  Rc m (fun y => ∀ z, ¬ m z y) (fun z y => aG m z p y) n c
lemma un_aG : Un 3 (fun _ m e => aG m (e 0) (e 1) (e 2)) := by
  unfold aG Rc sc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)
lemma un_mG : Un 3 (fun _ m e => mG m (e 0) (e 1) (e 2)) := by
  have ih : ∀ {n : ℕ} (i j l : Fin n), Un n (fun _ m e => aG m (e i) (e j) (e l)) := fun i j l => un_aG.rw ![i, j, l]
  unfold mG Rc sc; repeat first | with_reducible exact ih _ _ _ | (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)

/-- the numbers of a structure, as a type -/
abbrev Wn {V : Type} (m : V → V → Prop) : Type := {x // Nn m x}

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.scx (x : V) : ∃ y, sc m y x := by
  obtain ⟨y, hy⟩ := exists_succ h x
  exact ⟨y, fun z => (hy z).trans or_comm⟩
lemma sc_uniq {x y y' : V} (h1 : sc m y x) (h2 : sc m y' x) : y' = y := h.ext fun z => (h2 z).trans (h1 z).symm
lemma Z.adx (p n : Wn m) : ∃ c, Nn m c ∧ aG m p.1 n.1 c ∧ ∀ c', aG m p.1 n.1 c' → c' = c := by
  haveI := h.ne
  refine h.rc (B := fun y => y = p.1) (G := fun z y => sc m y z) (Df.eq (Tm.v _) (Tm.c _)) (by unfold sc; repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) ⟨p.1, p.2, rfl, fun _ h => h⟩ (fun z hz => ?_) n.2
  obtain ⟨y, hy⟩ := h.scx z
  exact ⟨y, hz.succ hy, hy, fun c' h1 => sc_uniq h hy h1⟩
noncomputable def zo : Wn m := ⟨(zf_empty h).choose, .zero (zf_empty h).choose_spec⟩
noncomputable def zs (x : Wn m) : Wn m := ⟨(h.scx x.1).choose, x.2.succ (h.scx x.1).choose_spec⟩
noncomputable def zadd (p n : Wn m) : Wn m := ⟨(h.adx p n).choose, (h.adx p n).choose_spec.1⟩
lemma Z.mdx (p n : Wn m) : ∃ c, Nn m c ∧ mG m p.1 n.1 c ∧ ∀ c', mG m p.1 n.1 c' → c' = c := by
  haveI := h.ne
  refine h.rc (B := fun y => ∀ z, ¬ m z y) (G := fun z y => aG m z p.1 y) (by repeat (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)) (un_aG.df3 (p := fun _ m => aG m) (Tm.v _) (Tm.c _) (Tm.v _)) ⟨(zo h).1, (zo h).2, (zf_empty h).choose_spec, fun c' h1 => ?_⟩
    (fun z hz => h.adx ⟨z, hz⟩ p) n.2
  exact h.ext fun z => iff_of_false (h1 z) ((zf_empty h).choose_spec z)
noncomputable def zmul (p n : Wn m) : Wn m := ⟨(h.mdx p n).choose, (h.mdx p n).choose_spec.1⟩

lemma zo_iff (x : Wn m) : x = zo h ↔ ∀ z, ¬ m z x.1 :=
  ⟨fun e => e ▸ (zf_empty h).choose_spec, fun h1 => Subtype.ext (h.ext fun z => iff_of_false (h1 z) ((zf_empty h).choose_spec z))⟩
lemma zs_iff (y x : Wn m) : y = zs h x ↔ sc m y.1 x.1 :=
  ⟨fun e => e ▸ (h.scx x.1).choose_spec, fun h1 => Subtype.ext (sc_uniq h (h.scx x.1).choose_spec h1)⟩
lemma zadd_iff (c p n : Wn m) : c = zadd h p n ↔ aG m p.1 n.1 c.1 :=
  ⟨fun e => e ▸ (h.adx p n).choose_spec.2.1, fun h1 => Subtype.ext ((h.adx p n).choose_spec.2.2 _ h1)⟩
lemma zmul_iff (c p n : Wn m) : c = zmul h p n ↔ mG m p.1 n.1 c.1 :=
  ⟨fun e => e ▸ (h.mdx p n).choose_spec.2.1, fun h1 => Subtype.ext ((h.mdx p n).choose_spec.2.2 _ h1)⟩

lemma zadd_o (p : Wn m) : zadd h p (zo h) = p := ((zadd_iff h _ _ _).2 (Rc.zero h ((zo_iff h _).1 rfl) rfl)).symm
lemma zadd_s (p n : Wn m) : zadd h p (zs h n) = zs h (zadd h p n) :=
  ((zadd_iff h _ _ _).2 (Rc.succ h ((zadd_iff h _ _ _).1 rfl) ((zs_iff h _ _).1 rfl) ((zs_iff h _ _).1 rfl))).symm
lemma zmul_o (p : Wn m) : zmul h p (zo h) = zo h := ((zmul_iff h _ _ _).2 (Rc.zero h ((zo_iff h _).1 rfl) ((zo_iff h _).1 rfl))).symm
lemma zmul_s (p n : Wn m) : zmul h p (zs h n) = zadd h (zmul h p n) p :=
  ((zmul_iff h _ _ _).2 (Rc.succ h ((zmul_iff h _ _ _).1 rfl) ((zs_iff h _ _).1 rfl) ((zadd_iff h _ _ _).1 rfl))).symm
lemma zs_inj {x y : Wn m} (e : zs h x = zs h y) : x = y :=
  Subtype.ext (sc_inj h ((zs_iff h _ _).1 rfl) ((zs_iff h _ _).1 e))
lemma lt_o (x : Wn m) : ¬ m x.1 (zo h).1 := (zo_iff h _).1 rfl x.1
lemma lt_s (x z : Wn m) : m z.1 (zs h x).1 ↔ m z.1 x.1 ∨ z = x :=
  ((zs_iff h _ _).1 rfl z.1).trans (or_congr Iff.rfl Subtype.ext_iff.symm)
end

/-! ## Uniform definability on the numbers -/
/-- a relation on the numbers with one definition for all models -/
def UW (k : ℕ) (R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), (Fin k → Wn m) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m h (e : Fin k → Wn m), exEv.choose m (fun i => (e i).1) Empty.elim φ ↔ R V m h e
/-- a function on the numbers with one definition for all models -/
def UF (k : ℕ) (t : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), (Fin k → Wn m) → Wn m) : Prop :=
  UW (k + 1) (fun V m h e => e 0 = t V m h (fun i => e i.succ))

lemma UW.of {k R S} (h : UW k R) (he : ∀ V m h e, R V m h e ↔ S V m h e) : UW k S := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun V m h e => (ha V m h e).trans (he V m h e)⟩
lemma UW.un {k R} (h : Un k R) : UW k (fun V m _ e => R V m (fun i => (e i).1)) := by
  obtain ⟨a, ha⟩ := h; exact ⟨a, fun V m h e => ha V m _⟩
lemma UW.and {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ∧ S V m h e) := by
  obtain ⟨a, ha⟩ := h1; obtain ⟨b, hb⟩ := h2
  exact ⟨a ⋏ b, fun V m h e => by rw [ev_and, ha V m h, hb V m h]⟩
lemma UW.not {k R} (h1 : UW k R) : UW k (fun V m h e => ¬ R V m h e) := by
  obtain ⟨a, ha⟩ := h1
  exact ⟨∼a, fun V m h e => by rw [ev_neg, ha V m h]⟩
lemma UW.or {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ∨ S V m h e) :=
  (h1.not.and h2.not).not.of fun _ _ _ _ => by tauto
lemma UW.imp {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e → S V m h e) :=
  (h1.and h2.not).not.of fun _ _ _ _ => by tauto
lemma UW.iff {k R S} (h1 : UW k R) (h2 : UW k S) : UW k (fun V m h e => R V m h e ↔ S V m h e) :=
  ((h1.imp h2).and (h2.imp h1)).of fun _ _ _ _ => by tauto
lemma UW.ex {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop}
    (h : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) :
    UW k (fun V m h e => ∃ d, R V m h d e) := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := Un.nn (0 : Fin (k + 1))
  refine ⟨∃¹ (b ⋏ a), fun V m h e => ?_⟩
  rw [ev_exs]
  have key : ∀ d : Wn m, exEv.choose m (d.1 :> fun i => (e i).1) Empty.elim a ↔ R V m h d e := fun d => by
    refine Iff.trans ?_ (ha V m h (d :> e))
    exact ev_congr m a (funext fun i => by cases i using Fin.cases <;> rfl) rfl
  constructor
  · rintro ⟨d, hd⟩; rw [ev_and, hb] at hd; exact ⟨⟨d, hd.1⟩, (key ⟨d, hd.1⟩).1 hd.2⟩
  · rintro ⟨d, hd⟩; refine ⟨d.1, ?_⟩; rw [ev_and, hb]; exact ⟨d.2, (key d).2 hd⟩
lemma UW.all {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop}
    (h : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) :
    UW k (fun V m h e => ∀ d, R V m h d e) :=
  (UW.ex (R := fun V m h d e => ¬ R V m h d e) h.not).not.of fun _ _ _ _ => by push Not; rfl
lemma UW.rw {k n} {R} (h : UW n R) (s : Fin n → Fin k) : UW k (fun V m h e => R V m h (fun i => e (s i))) := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a ⇜ (fun i => #(s i)), fun V m h e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩

lemma UF.v {k} (i : Fin k) : UF k (fun _ _ _ e => e i) :=
  (UW.un (Un.eq 0 i.succ)).of fun _ _ _ _ => Subtype.ext_iff.symm
/-- a relation of one term -/
lemma UW.s1 {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Prop} {a}
    (hR : UW 1 (fun V m h e => R V m h (e 0))) (ha : UF k a) : UW k (fun V m h e => R V m h (a V m h e)) :=
  (UW.ex (R := fun V m h x e => x = a V m h e ∧ R V m h x) (UW.and ha (hR.rw ![0]))).of
    fun _ _ _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
/-- a relation of a variable and a term -/
lemma UW.s1' {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → (Fin k → Wn m) → Prop} {a}
    (hR : UW (k + 1) (fun V m h e => R V m h (e 0) (fun i => e i.succ))) (ha : UF k a) :
    UW k (fun V m h e => R V m h (a V m h e) e) :=
  (UW.ex (R := fun V m h x e => x = a V m h e ∧ R V m h x e) (UW.and ha hR)).of
    fun _ _ _ _ => ⟨fun ⟨_, h1, h2⟩ => h1 ▸ h2, fun h => ⟨_, rfl, h⟩⟩
lemma UF.wk {k a} (ha : UF k a) : UF (k + 1) (fun V m h e => a V m h (fun i => e i.succ)) :=
  UW.rw ha (Fin.cons 0 fun i => i.succ.succ)
lemma UW.s2 {k} {R : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Prop} {a b}
    (hR : UW 2 (fun V m h e => R V m h (e 0) (e 1))) (ha : UF k a) (hb : UF k b) :
    UW k (fun V m h e => R V m h (a V m h e) (b V m h e)) :=
  UW.s1' (R := fun V m h x e => R V m h x (b V m h e))
    (UW.s1' (R := fun V m h y e => R V m h (e 0) y) (hR.rw ![1, 0]) hb.wk) ha
lemma UW.eq {k a b} (ha : UF k a) (hb : UF k b) : UW k (fun V m h e => a V m h e = b V m h e) :=
  UW.s2 (R := fun _ _ _ x y => x = y) (UF.v (k := 1) 0) ha hb
lemma UW.mem {k a b} (ha : UF k a) (hb : UF k b) : UW k (fun V m h e => m (a V m h e).1 (b V m h e).1) :=
  UW.s2 (R := fun _ m _ x y => m x.1 y.1) (UW.un (Un.mem 0 1)) ha hb
lemma UF.f1 {k} {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m} {a}
    (hf : UW 2 (fun V m h e => e 0 = f V m h (e 1))) (ha : UF k a) : UF k (fun V m h e => f V m h (a V m h e)) :=
  UW.s2 (R := fun V m h x y => x = f V m h y) hf (UF.v 0) ha.wk
lemma UF.f2 {k} {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Wn m} {a b}
    (hf : UW 3 (fun V m h e => e 0 = f V m h (e 1) (e 2))) (ha : UF k a) (hb : UF k b) :
    UF k (fun V m h e => f V m h (a V m h e) (b V m h e)) :=
  UW.s1' (R := fun V m h x e => e 0 = f V m h x (b V m h fun i => e i.succ))
    (UW.s1' (R := fun V m h y e => e 1 = f V m h (e 0) y) (hf.rw ![2, 1, 0]) hb.wk.wk) ha.wk
lemma UF.zo {k} : UF k (fun _ _ h _ => zo h) :=
  (UW.un (R := fun _ m e => ∀ z, ¬ m z (e 0)) (by repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _))).of fun _ _ h _ => (zo_iff h _).symm
lemma UF.zs {k a} (ha : UF k a) : UF k (fun V m h e => zs h (a V m h e)) :=
  UF.f1 (f := fun _ _ h => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h) ((UW.un (R := fun _ m e => sc m (e 0) (e 1)) (by unfold sc; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _))).of fun _ _ h _ => (zs_iff h _ _).symm) ha
lemma UF.zadd {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zadd h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zadd h) ((UW.un (un_aG.rw ![1, 2, 0])).of fun _ _ h _ => (zadd_iff h _ _ _).symm) ha hb
lemma UF.zmul {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zmul h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zmul h) ((UW.un (un_mG.rw ![1, 2, 0])).of fun _ _ h _ => (zmul_iff h _ _ _).symm) ha hb
lemma UF.ite {k R a b} {i : ∀ V m h e, Decidable (R V m h e)} (hR : UW k R) (ha : UF k a) (hb : UF k b) :
    UF k (fun V m h e => if R V m h e then a V m h e else b V m h e) :=
  UW.of (((hR.rw Fin.succ).and ha).or ((hR.rw Fin.succ).not.and hb)) fun V m h e => by
    dsimp only; split_ifs with h1 <;> simp [h1]

/-- induction on the numbers of a model -/
lemma UW.ind {k R} (hR : UW (k + 1) R) {V : Type} {m : V → V → Prop} (h : Z V m) (e : Fin k → Wn m)
    (h0 : R V m h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zo h :> e)) (hs : ∀ x, R V m h (x :> e) → R V m h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h x :> e)) (x : Wn m) : R V m h (x :> e) := by
  haveI := h.ne
  obtain ⟨a, ha⟩ := hR
  have key : ∀ d : Wn m, exEv.choose m (d.1 :> fun i => (e i).1) Empty.elim a ↔ R V m h (d :> e) := fun d => by
    refine Iff.trans ?_ (ha V m h (d :> e))
    exact ev_congr m a (funext fun i => by cases i using Fin.cases <;> rfl) rfl
  refine (key x).1 (h.ind (R := fun x => exEv.choose m (x :> fun i => (e i).1) Empty.elim a) ?_ ?_ ?_ x.2)
  · refine (Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim a) ⟨a, fun _ _ _ => Iff.rfl⟩
      (Fin.cons (fun e => e 0) fun i _ => (e i).1) (fun i => ?_)).of fun e => ev_congr m a (funext fun i => ?_) rfl
    · cases i using Fin.cases
      · exact Tm.v _
      · exact Tm.c _
    · cases i using Fin.cases <;> rfl
  · intro z hz
    obtain rfl : z = (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zo h).1 := congrArg Subtype.val ((zo_iff h ⟨z, .zero hz⟩).2 hz)
    exact (key _).2 h0
  · intro x y hx h1 hy
    obtain rfl : y = (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h ⟨x, hx⟩).1 := congrArg Subtype.val ((zs_iff h ⟨y, hx.succ hy⟩ ⟨x, hx⟩).2 hy)
    exact (key _).2 (hs ⟨x, hx⟩ ((key ⟨x, hx⟩).1 h1))

/-! ## Cantor pairing in a semiring with an order from induction -/
section
variable {A : Type} [CommSemiring A] {lt : A → A → Prop}
/-- the algebraic facts that the induction gives -/
structure Ar (A : Type) [CommSemiring A] (lt : A → A → Prop) : Prop where
  z0 : ∀ x, ¬ lt x 0
  ls : ∀ x z, lt z (x + 1) ↔ lt z x ∨ z = x
  tr : ∀ x y z, lt x y → lt y z → lt x z
  cs : ∀ x : A, x = 0 ∨ ∃ y, x = y + 1
  ca : ∀ a b c : A, a + c = b + c → a = b
  la : ∀ a d, lt a (a + d + 1)
  tt : ∀ x y : A, (∃ d, y = x + d) ∨ ∃ d, x = y + d + 1
  ev : ∀ n : A, ∃ t, 2 * t = n * (n + 1)

variable (H : Ar A lt)
include H
lemma Ar.ne (d : A) : d + 1 ≠ 0 := fun e => H.z0 d (e ▸ (H.ls d d).2 (Or.inr rfl))
lemma Ar.ca' {a b c : A} (h : c + a = c + b) : a = b := H.ca a b c (by rw [add_comm a, add_comm b, h])
lemma Ar.az {a b : A} (h : a + b = 0) : a = 0 ∧ b = 0 := by
  rcases H.cs b with rfl | ⟨c, rfl⟩
  · exact ⟨by simpa using h, rfl⟩
  · exact (H.ne (a + c) (by rw [← h]; ring)).elim
lemma Ar.two {x y : A} (h : 2 * x = 2 * y) : x = y := by
  have key : ∀ x d : A, 2 * x ≠ 2 * (x + d + 1) := fun x d e =>
    H.ne (2 * d + 1) (H.ca' (c := 2 * x) ((by ring : 2 * x + ((2 * d + 1) + 1) = 2 * (x + d + 1)).trans (e.symm.trans (add_zero _).symm)))
  rcases H.tt x y with ⟨d, rfl⟩ | ⟨d, rfl⟩
  · rcases H.cs d with rfl | ⟨e, rfl⟩
    · rw [add_zero]
    · exact (key x e (by rw [h]; ring)).elim
  · exact (key y d h.symm).elim
lemma Ar.le {x y : A} (d : A) (h : y = x + d) : x = y ∨ lt x y := by
  subst h
  rcases H.cs d with rfl | ⟨e, rfl⟩
  · left; rw [add_zero]
  · right; have := H.la x e; rwa [show x + (e + 1) = x + e + 1 by ring]
lemma Ar.pr (a b : A) : ∃ c, 2 * c = (a + b) * (a + b + 1) + 2 * b := by
  obtain ⟨t, ht⟩ := H.ev (a + b)
  exact ⟨t + b, by rw [mul_add, ht]⟩
/-- a pair code is not smaller than the sum of its parts plus nothing -/
lemma Ar.tri (n : A) : ∃ t, 2 * (n + t) = n * (n + 1) := by
  rcases H.cs n with rfl | ⟨k, rfl⟩
  · exact ⟨0, by ring⟩
  · obtain ⟨t, ht⟩ := H.ev k
    refine ⟨t, ?_⟩
    rw [mul_add, ht]; ring
variable {P : A → A → A} (hP : ∀ a b, 2 * P a b = (a + b) * (a + b + 1) + 2 * b)
include hP
lemma Ar.pge (a b : A) : ∃ t, P a b = a + b + t + b := by
  obtain ⟨t, ht⟩ := H.tri (a + b)
  exact ⟨t, H.two (by rw [hP, ← ht]; ring)⟩
lemma Ar.p2 (a b : A) : b = P a b ∨ lt b (P a b) := by
  obtain ⟨t, ht⟩ := H.pge hP a b
  exact H.le (a + b + t) (by rw [ht]; ring)
lemma Ar.ps {z a b : A} (h : P a b = z) : ∃ a' b', P a' b' = z + 1 := by
  subst h
  rcases H.cs a with rfl | ⟨c, rfl⟩
  · exact ⟨b + 1, 0, H.two (by rw [mul_add, hP, hP]; ring)⟩
  · exact ⟨c, b + 1, H.two (by rw [mul_add, hP, hP]; ring)⟩
lemma Ar.p0 : P 0 0 = 0 := H.two (by rw [hP]; ring)
lemma Ar.gr {a b i : A} : (lt a (4 * P a b + i) ∧ lt b (4 * P a b + i)) ∨ (i = 0 ∧ a = 0 ∧ b = 0 ∧ 4 * P a b + i = 0) := by
  obtain ⟨t, ht⟩ := H.pge hP a b
  have key : ∀ q r : A, P a b * 4 + i = q → (∃ d, q = r + d + 1) → lt r (4 * P a b + i) := by
    rintro q r h1 ⟨d, h2⟩; rw [show 4 * P a b + i = r + d + 1 by rw [← h2, ← h1]; ring]; exact H.la r d
  rcases H.cs (P a b) with h0 | ⟨p, hp⟩
  · have h1 := H.az (ht.symm.trans h0)
    have h2 := H.az h1.1
    have h3 := H.az h2.1
    obtain ⟨rfl, rfl⟩ := h3
    rcases H.cs i with rfl | ⟨j, rfl⟩
    · exact Or.inr ⟨rfl, rfl, rfl, by rw [h0]; ring⟩
    · exact Or.inl ⟨key _ _ rfl ⟨j, by rw [h0]; ring⟩, key _ _ rfl ⟨j, by rw [h0]; ring⟩⟩
  · left
    have e : P a b * 4 + i = P a b + (P a b + P a b + p + i) + 1 := by
      calc P a b * 4 + i = P a b + P a b + P a b + P a b + i := by ring
        _ = P a b + P a b + P a b + (p + 1) + i := by nth_rewrite 4 [hp]; rfl
        _ = _ := by ring
    refine ⟨key _ _ e ⟨b + t + b + (P a b + P a b + p + i), ?_⟩, key _ _ e ⟨a + b + t + (P a b + P a b + p + i), ?_⟩⟩
    · nth_rewrite 1 [ht]; ring
    · nth_rewrite 1 [ht]; ring
end

/-! ## The semiring of the numbers of a model -/
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma zo_add (x : Wn m) : zadd h (zo h) x = x :=
  UW.ind (k := 0) (R := fun V m h e => zadd h (zo h) (e 0) = e 0) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    (zadd_o h _) (fun x ih => (zadd_s h _ _).trans (congrArg (zs h) ih)) x
lemma zs_add (x y : Wn m) : zadd h (zs h x) y = zs h (zadd h x y) :=
  UW.ind (k := 1) (R := fun V m h e => zadd h (zs h (e 1)) (e 0) = zs h (zadd h (e 1) (e 0))) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zadd_o h _).trans (congrArg (zs h) (zadd_o h _).symm))
    (fun y ih => (zadd_s h _ _).trans (congrArg (zs h) (Eq.trans ih (zadd_s h _ _).symm))) y
lemma zadd_comm (x y : Wn m) : zadd h x y = zadd h y x :=
  UW.ind (k := 1) (R := fun V m h e => zadd h (e 1) (e 0) = zadd h (e 0) (e 1)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zadd_o h _).trans (zo_add h _).symm)
    (fun y ih => (zadd_s h _ _).trans ((congrArg (zs h) ih).trans (zs_add h _ _).symm)) y
lemma zadd_assoc (x y z : Wn m) : zadd h (zadd h x y) z = zadd h x (zadd h y z) :=
  UW.ind (k := 2) (R := fun V m h e => zadd h (zadd h (e 1) (e 2)) (e 0) = zadd h (e 1) (zadd h (e 2) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x, y]
    ((zadd_o h _).trans (congrArg (zadd h x) (zadd_o h y).symm))
    (fun z ih => by
      change zadd h (zadd h x y) (zs h z) = zadd h x (zadd h y (zs h z))
      rw [zadd_s, zadd_s, zadd_s]; exact congrArg (zs h) ih) z
lemma zo_mul (x : Wn m) : zmul h (zo h) x = zo h :=
  UW.ind (k := 0) (R := fun V m h e => zmul h (zo h) (e 0) = zo h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    (zmul_o h _) (fun x ih => by
      change zmul h (zo h) (zs h x) = zo h
      rw [zmul_s, zadd_o]; exact ih) x
lemma zmul_add (a b c : Wn m) : zmul h a (zadd h b c) = zadd h (zmul h a b) (zmul h a c) :=
  UW.ind (k := 2) (R := fun V m h e => zmul h (e 1) (zadd h (e 2) (e 0)) = zadd h (zmul h (e 1) (e 2)) (zmul h (e 1) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
    (by change zmul h a (zadd h b (zo h)) = zadd h (zmul h a b) (zmul h a (zo h)); rw [zadd_o, zmul_o, zadd_o])
    (fun c ih => by
      change zmul h a (zadd h b (zs h c)) = zadd h (zmul h a b) (zmul h a (zs h c))
      rw [zadd_s, zmul_s, zmul_s, ← zadd_assoc]; exact congrArg (fun t => zadd h t a) ih) c
lemma zmul_assoc (a b c : Wn m) : zmul h (zmul h a b) c = zmul h a (zmul h b c) :=
  UW.ind (k := 2) (R := fun V m h e => zmul h (zmul h (e 1) (e 2)) (e 0) = zmul h (e 1) (zmul h (e 2) (e 0)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
    (by change zmul h (zmul h a b) (zo h) = zmul h a (zmul h b (zo h)); rw [zmul_o, zmul_o, zmul_o])
    (fun c ih => by
      change zmul h (zmul h a b) (zs h c) = zmul h a (zmul h b (zs h c))
      rw [zmul_s, zmul_s, zmul_add]; exact congrArg (fun t => zadd h t (zmul h a b)) ih) c
lemma zs_mul (x y : Wn m) : zmul h (zs h x) y = zadd h (zmul h x y) y :=
  UW.ind (k := 1) (R := fun V m h e => zmul h (zs h (e 1)) (e 0) = zadd h (zmul h (e 1) (e 0)) (e 0)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    (by change zmul h (zs h x) (zo h) = zadd h (zmul h x (zo h)) (zo h); rw [zmul_o, zmul_o, zadd_o])
    (fun y ih => by
      change zmul h (zs h x) (zs h y) = zadd h (zmul h x (zs h y)) (zs h y)
      have ih' : zmul h (zs h x) y = zadd h (zmul h x y) y := ih
      rw [zmul_s, zmul_s, zadd_s, zadd_s, ih', zadd_assoc, zadd_assoc, zadd_comm h y x]) y
lemma zmul_comm (x y : Wn m) : zmul h x y = zmul h y x :=
  UW.ind (k := 1) (R := fun V m h e => zmul h (e 1) (e 0) = zmul h (e 0) (e 1)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![x]
    ((zmul_o h _).trans (zo_mul h _).symm)
    (fun y ih => by
      change zmul h x (zs h y) = zmul h (zs h y) x
      rw [zmul_s, zs_mul]; exact congrArg (fun t => zadd h t x) ih) y
lemma zone_mul (x : Wn m) : zmul h (zs h (zo h)) x = x := by rw [zs_mul, zo_mul, zo_add]
end

/-- the semiring of the numbers -/
noncomputable abbrev sr {V : Type} {m : V → V → Prop} (h : Z V m) : CommSemiring (Wn m) where
  add := zadd h
  zero := zo h
  mul := zmul h
  one := zs h (zo h)
  add_assoc := zadd_assoc h
  zero_add := zo_add h
  add_zero := zadd_o h
  add_comm := zadd_comm h
  nsmul := @nsmulRec _ ⟨zo h⟩ ⟨zadd h⟩
  mul_assoc := zmul_assoc h
  one_mul := zone_mul h
  mul_one x := (zmul_comm h _ _).trans (zone_mul h x)
  zero_mul := zo_mul h
  mul_zero := zmul_o h
  left_distrib := zmul_add h
  right_distrib a b c := by
    change zmul h (zadd h a b) c = zadd h (zmul h a c) (zmul h b c)
    rw [zmul_comm h (zadd h a b) c, zmul_add, zmul_comm h c a, zmul_comm h c b]
  mul_comm := zmul_comm h
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
lemma zs_eq (x : Wn m) : letI := sr h; zs h x = x + 1 := by
  letI := sr h
  exact ((zadd_s h x (zo h)).trans (congrArg (zs h) (zadd_o h x))).symm
lemma n2 : letI := sr h; zs h (zs h (zo h)) = 2 := by
  letI := sr h
  rw [zs_eq h (zs h (zo h))]; exact one_add_one_eq_two
lemma n4 : letI := sr h; zs h (zs h (zs h (zs h (zo h)))) = 4 := by
  letI := sr h
  rw [zs_eq h (zs h (zs h (zs h (zo h)))), zs_eq h (zs h (zs h (zo h))), n2 h]; norm_num
lemma arW : letI := sr h; Ar (Wn m) (fun x y => m x.1 y.1) := by
  letI := sr h
  refine ⟨lt_o h, fun x z => ?_, fun x y z h1 h2 => (h.ntr z.2 y.1 h2).2 x.1 h1, fun x => ?_, fun a b c => ?_, fun a d => ?_, fun x y => ?_, fun n => ?_⟩
  · rw [← zs_eq h]; exact lt_s h x z
  · have := UW.ind (k := 0) (R := fun V m h e => e 0 = zo h ∨ ∃ y, e 0 = zs h y) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
      (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩) x
    exact this.imp id fun ⟨y, hy⟩ => ⟨y, hy.trans (zs_eq h y)⟩
  · refine UW.ind (k := 2) (R := fun V m h e => zadd h (e 1) (e 0) = zadd h (e 2) (e 0) → e 1 = e 2) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a, b]
      (fun e => ?_) (fun c ih e => ih ?_) c
    · exact (zadd_o h a).symm.trans (Eq.trans e (zadd_o h b))
    · exact zs_inj h ((zadd_s h a c).symm.trans (Eq.trans e (zadd_s h b c)))
  · rw [← zs_eq h]
    refine UW.ind (k := 1) (R := fun V m h e => m (e 1).1 (zs h (zadd h (e 1) (e 0))).1) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![a] ?_ (fun d ih => ?_) d
    · change m a.1 (zs h (zadd h a (zo h))).1
      rw [zadd_o]; exact (lt_s h _ _).2 (Or.inr rfl)
    · change m a.1 (zs h (zadd h a (zs h d))).1
      rw [zadd_s]; exact (lt_s h _ _).2 (Or.inl ih)
  · have := UW.ind (k := 1) (R := fun V m h e => (∃ d, e 1 = zadd h (e 0) d) ∨ ∃ d, e 0 = zs h (zadd h (e 1) d)) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![y]
      (Or.inl ⟨y, (zo_add h y).symm⟩) (fun x ih => ?_) x
    · exact this.imp id fun ⟨d, hd⟩ => ⟨d, Eq.trans hd (zs_eq h _)⟩
    · change (∃ d, y = zadd h (zs h x) d) ∨ ∃ d, zs h x = zs h (zadd h y d)
      have ih' : (∃ d, y = zadd h x d) ∨ ∃ d, x = zs h (zadd h y d) := ih
      rcases ih' with ⟨d, hd⟩ | ⟨d, hd⟩
      · have cs := UW.ind (k := 0) (R := fun V m h e => e 0 = zo h ∨ ∃ y, e 0 = zs h y) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
          (Or.inl rfl) (fun x _ => Or.inr ⟨x, rfl⟩) d
        rcases cs with e | ⟨d', e⟩
        · right; refine ⟨zo h, ?_⟩
          obtain rfl : d = zo h := e
          rw [zadd_o] at hd ⊢; rw [hd]
        · left; refine ⟨d', ?_⟩
          obtain rfl : d = zs h d' := e
          rw [hd, zadd_s, zs_add]
      · right; exact ⟨zs h d, by rw [zadd_s, ← hd]⟩
  · have := UW.ind (k := 0) (R := fun V m h e => ∃ t, zmul h (zs h (zs h (zo h))) t = zmul h (e 0) (zs h (e 0))) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
      ⟨zo h, (zmul_o h _).trans (zo_mul h _).symm⟩ (fun n ih => ?_) n
    · obtain ⟨t, ht⟩ := this
      refine ⟨t, ?_⟩; rw [← n2 h, ← zs_eq h]; exact ht
    · obtain ⟨t, ht⟩ := ih
      refine ⟨zadd h t (zs h n), ?_⟩
      have ht' : zmul h (zs h (zs h (zo h))) t = zmul h n (zs h n) := ht
      rw [n2 h, zs_eq h] at ht'
      change zmul h (zs h (zs h (zo h))) (zadd h t (zs h n)) = zmul h (zs h n) (zs h (zs h n))
      rw [n2 h, zs_eq h (zs h n), zs_eq h n]
      change 2 * t = n * (n + 1) at ht'
      change 2 * (t + (n + 1)) = (n + 1) * (n + 1 + 1)
      rw [mul_add, ht']; ring
lemma Px (a b : Wn m) : ∃ c, zmul h (zs h (zs h (zo h))) c =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := by
  letI := sr h
  obtain ⟨c, hc⟩ := (arW h).pr a b
  exact ⟨c, by rw [n2 h, zs_eq h]; exact hc⟩
/-- the pair code -/
noncomputable def zP (a b : Wn m) : Wn m := (Px h a b).choose
lemma zP_s (a b : Wn m) : zmul h (zs h (zs h (zo h))) (zP h a b) =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := (Px h a b).choose_spec
lemma zP_r (a b : Wn m) : letI := sr h; 2 * zP h a b = (a + b) * (a + b + 1) + 2 * b := by
  letI := sr h
  have := zP_s h a b
  rw [n2 h, zs_eq h] at this; exact this
lemma zP_iff (c a b : Wn m) : c = zP h a b ↔ zmul h (zs h (zs h (zo h))) c =
    zadd h (zmul h (zadd h a b) (zs h (zadd h a b))) (zmul h (zs h (zs h (zo h))) b) := by
  letI := sr h
  refine ⟨fun e => e ▸ zP_s h a b, fun e => (arW h).two ?_⟩
  have := Eq.trans e (zP_s h a b).symm
  rwa [n2 h] at this
/-- the numerals -/
noncomputable def nm (n : ℕ) : Wn m := Nat.rec (zo h) (fun _ x => zs h x) n
/-- the formula codes -/
noncomputable def zg (i : Fin 4) (a b : Wn m) : Wn m := zadd h (zmul h (zs h (zs h (zs h (zs h (zo h))))) (zP h a b)) (nm h i.val)
end
lemma UF.zP {k a b} (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zP h (a V m h e) (b V m h e)) :=
  UF.f2 (f := fun _ _ h => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zP h) (UW.of (R := fun V m h e => OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zmul h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zo h))) (e 0) =
    OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zadd h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zmul h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zadd h (e 1) (e 2)) (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zadd h (e 1) (e 2)))) (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zmul h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zs h (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zo h))) (e 2)))
    (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) fun _ _ h _ => (zP_iff h _ _ _).symm) ha hb
lemma UF.nm {k} : ∀ n, UF k (fun _ _ h _ => nm h n)
  | 0 => UF.zo
  | n + 1 => UF.zs (UF.nm n)
lemma UF.zg {k a b} (i : Fin 4) (ha : UF k a) (hb : UF k b) : UF k (fun V m h e => zg h i (a V m h e) (b V m h e)) :=
  UF.zadd (UF.zmul (UF.zs (UF.zs (UF.zs (UF.zs UF.zo)))) (UF.zP ha hb)) (UF.nm _)
section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma zP_su (z : Wn m) : ∃ a b, zP h a b = z := by
  letI := sr h
  refine UW.ind (k := 0) (R := fun V m h e => ∃ a b, zP h a b = e 0) (by repeat first | with_reducible refine UF.zP ?_ ?_ | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    ⟨zo h, zo h, (arW h).p0 (zP_r h)⟩ (fun z ih => ?_) z
  obtain ⟨a, b, hab⟩ := ih
  obtain ⟨a', b', h1⟩ := (arW h).ps (zP_r h) hab
  exact ⟨a', b', h1.trans (zs_eq h z).symm⟩
lemma zg_su (z : Wn m) : ∃ i a b, zg h i a b = z := by
  have key := UW.ind (k := 0) (R := fun V m h e => ∃ q, let w := zmul h (zs h (zs h (zs h (zs h (zo h))))) q
      e 0 = w ∨ e 0 = zs h w ∨ e 0 = zs h (zs h w) ∨ e 0 = zs h (zs h (zs h w))) (by dsimp only; repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)) h ![]
    ⟨zo h, Or.inl (zmul_o h _).symm⟩ (fun z ih => ?_) z
  · obtain ⟨q, hq⟩ := key
    obtain ⟨a, b, rfl⟩ := zP_su h q
    rcases hq with e | e | e | e
    · exact ⟨0, a, b, Eq.trans (zadd_o h _) e.symm⟩
    · exact ⟨1, a, b, Eq.trans (Eq.trans (zadd_s h _ _) (congrArg _ (zadd_o h _))) e.symm⟩
    · refine ⟨2, a, b, Eq.trans ?_ e.symm⟩
      change zadd h _ (zs h (zs h (zo h))) = _
      rw [zadd_s, zadd_s, zadd_o]
    · refine ⟨3, a, b, Eq.trans ?_ e.symm⟩
      change zadd h _ (zs h (zs h (zs h (zo h)))) = _
      rw [zadd_s, zadd_s, zadd_s, zadd_o]
  · obtain ⟨q, hq⟩ := ih
    rcases hq with e | e | e | e
    · exact ⟨q, Or.inr (Or.inl (congrArg (zs h) e))⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inl (congrArg (zs h) e)))⟩
    · exact ⟨q, Or.inr (Or.inr (Or.inr (congrArg (zs h) e)))⟩
    · refine ⟨zs h q, Or.inl ?_⟩
      refine Eq.trans (congrArg (zs h) e) ?_
      rw [zmul_s, zadd_s, zadd_s, zadd_s, zadd_s, zadd_o]
lemma zar : exArithmetic.choose (fun (x y : Wn m) => m x.1 y.1) (zo h) (zs h) (zadd h) (zmul h) (zP h) (zg h) := by
  letI := sr h
  refine (exArithmetic.choose_spec _ _ _ _ _ _ _).2 ⟨lt_o h, lt_s h, (arW h).tr, fun x => ?_, zo_add h, zadd_o h, zadd_s h,
    zmul_o h, zmul_s h, zP_s h, fun _ _ _ => rfl, zP_su h, (arW h).p2 (zP_r h), zg_su h, fun i a b => ?_⟩
  · exact ((arW h).cs x).imp id fun ⟨y, hy⟩ => ⟨y, hy.trans (zs_eq h y).symm⟩
  · have e : zg h i a b = 4 * zP h a b + nm h i.val := by unfold zg; rw [n4 h]; rfl
    rw [e]
    refine ((arW h).gr (zP_r h) (a := a) (b := b) (i := nm h i.val)).imp id fun ⟨h1, h2, h3, h4⟩ => ⟨?_, h2, h3, h4⟩
    fin_cases i
    · rfl
    · exact ((arW h).ne _ ((zs_eq h (nm h 0)).symm.trans h1)).elim
    · exact ((arW h).ne _ ((zs_eq h (nm h 1)).symm.trans h1)).elim
    · exact ((arW h).ne _ ((zs_eq h (nm h 2)).symm.trans h1)).elim
end

/-! ## The transition relation is definable -/
/-- a list of six registers -/
def V6 {W : Type} (v : Fin 6 → W) (a b c d e f : W) : Prop := v 0 = a ∧ v 1 = b ∧ v 2 = c ∧ v 3 = d ∧ v 4 = e ∧ v 5 = f
lemma v6 {W : Type} (v : Fin 6 → W) (a b c d e f : W) : v = ![a, b, c, d, e, f] ↔ V6 v a b c d e f := by
  constructor
  · rintro rfl; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩
  · rintro ⟨h0, h1, h2, h3, h4, h5⟩; funext i; fin_cases i <;> assumption
lemma vite {W : Type} (v a b : W) (c : Prop) [Decidable c] : v = (if c then a else b) ↔ (c ∧ v = a) ∨ (¬ c ∧ v = b) := by
  split_ifs with h <;> simp [h]
lemma UF.ax {k a h' b c j t w} (ha : UF k a) (hh : UF k h') (hb : UF k b) (hc : UF k c) (hj : UF k j) (ht : UF k t) (hw : UF k w) :
    UF k (fun V m h e => (exAx.choose (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zo h) (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zP h) (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zg h) (a V m h e) (h' V m h e) (b V m h e) (c V m h e) (j V m h e) (t V m h e) (w V m h e)).1) ∧
    UF k (fun V m h e => (exAx.choose (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zo h) (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zP h) (OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.zg h) (a V m h e) (h' V m h e) (b V m h e) (c V m h e) (j V m h e) (t V m h e) (w V m h e)).2) := by
  simp only [exAx.choose_spec]
  constructor <;> repeat first | with_reducible assumption | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)
lemma uw_adv : UW 12 (fun V m h e => exAdvance.choose (zo h) (zs h) (zadd h) (zP h) (zg h) (fun i => e (Fin.castAdd 6 i)) (fun i => e (Fin.natAdd 6 i))) := by
  simp only [exAdvance.choose_spec, vite, v6, V6, ne_eq]
  repeat first | with_reducible refine (UF.ax ?_ ?_ ?_ ?_ ?_ ?_ ?_).1 | with_reducible refine (UF.ax ?_ ?_ ?_ ?_ ?_ ?_ ?_).2 | (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)
lemma uw_seed : UW 6 (fun _ _ h e => e = ![zs h (zs h (zs h (zo h))), zo h, zo h, zs h (zs h (zs h (zo h))), zo h, zo h]) := by
  simp only [v6, V6]
  repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_)

theorem final : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := by
  unfold OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1
  have hN : @exN.choose = @Nn := by
    funext V m x; exact propext (exN.choose_spec m x)
  rw [hN]
  intro T N
  have u3 : ∀ {f : ∀ (V : Type) (m : V → V → Prop) (_ : Z V m), Wn m → Wn m → Wn m},
      UW 3 (fun V m h e => f V m h (e 0) (e 1) = e 2) → ∃ φ : SetTheorySemisentence 3, ∀ V m (h : Z V m) (a b c : Wn m),
        f V m h a b = c ↔ exEv.choose m ![a.1, b.1, c.1] Empty.elim φ := by
    rintro f ⟨φ, hφ⟩
    refine ⟨φ, fun V m h a b c => ((hφ V m h ![a, b, c]).symm.trans ?_)⟩
    exact ev_congr m φ (funext fun i => by fin_cases i <;> rfl) rfl
  choose κ hκ using fun i => u3 (f := fun _ _ h => zg h i) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_))
  obtain ⟨π, hπ⟩ := u3 (f := fun _ _ h => zP h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_))
  obtain ⟨α, hα⟩ := u3 (f := fun _ _ h => zadd h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_))
  obtain ⟨μ, hμ⟩ := u3 (f := fun _ _ h => zmul h) (by repeat (first | with_reducible refine UF.v _ | with_reducible refine UF.zo | with_reducible refine UF.zs ?_ | with_reducible refine UF.zadd ?_ ?_ | with_reducible refine UF.zmul ?_ ?_ | with_reducible refine UF.zP ?_ ?_ | with_reducible refine UF.zg _ ?_ ?_ | with_reducible refine UF.ite ?_ ?_ ?_ | with_reducible refine UW.and ?_ ?_ | with_reducible refine UW.or ?_ ?_ | with_reducible refine UW.not ?_ | with_reducible refine UW.imp ?_ ?_ | with_reducible refine UW.iff ?_ ?_ | with_reducible refine UW.all ?_ | with_reducible refine UW.ex ?_ | with_reducible refine UW.mem ?_ ?_ | with_reducible refine UW.eq ?_ ?_))
  obtain ⟨ι, hι⟩ := uw_seed
  obtain ⟨σ, hσ⟩ := uw_adv
  refine ⟨κ, π, α, μ, ι, σ, fun V m hV => ?_⟩
  have h : Z V m := fun ψ hψ => by
    have := hV ψ hψ; rwa [show (![] : Fin 0 → V) = Fin.elim0 from Subsingleton.elim _ _] at this
  refine ⟨zo h, zs h, zadd h, zmul h, zP h, zg h, zar h, fun i => hκ i V m h, hπ V m h, hα V m h, hμ V m h,
    fun u => (hι V m h u).symm, fun u v => ?_⟩
  refine Iff.trans ?_ (hσ V m h (Fin.append u v)).symm
  simp only [Fin.append_left, Fin.append_right]
  exact Iff.rfl

end OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H1 := OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1.final
