import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The register program gives the calculus.

`DD x` says that a plan makes `x` the current formula, and that a second plan restores the first formula and the
stack. The definition uses only the graph of the program, the order and zero, so one formula defines it (`un_Dv`).
Each closure rule of the calculus is a finite plan (`RP.grab`, `RP.bun`, `RP.gen`, `RP.mp`). The pop operation excludes
the false formula (`RP.nf`). Each plan above the first counter value is used, by induction in the model (`RP.cof`).
-/
namespace OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2
open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open scoped Classical
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1 (exN exCal exReg)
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

/-- the operation that a plan or the counter selects -/
def St {W : Type} (P : W → W → W) (o : W) (s : W → W) (k p k' c d r : W) : Prop :=
  (p = o ∧ k' = s k ∧ k = P c (P d r)) ∨ (p = s (P c (P d r)) ∧ k' = k)
/-- a register load -/
def Ad {W : Type} (o x d x' : W) : Prop := (x = o ∧ x' = d) ∨ (d = o ∧ x' = x)
/-- a stack with a given top part -/
def stk {W : Type} (P : W → W → W) (l : List W) (w : W) : W := l.foldr P w

structure RP {W : Type} (lt : W → W → Prop) (P : W → W → W) (Q : W → W → W → W → W → W → Prop) (o : W) (s : W → W)
    (im al : W → W → W) (f : W) (Xs : W → W → W → W → List W) (BN : W → W → W → W) : Prop where
  h0 : ∀ x, ¬ lt x o
  hs : ∀ x z, lt z (s x) ↔ lt z x ∨ z = x
  hP : ∀ a b, b = P a b ∨ lt b (P a b)
  ht : ∀ x y z, lt x y → lt y z → lt x z
  len : ∀ a b c u, (Xs a b c u).length = 8
  op0 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → St P o s k p k' o d r → b = im t a' → Q k' a' (P o w) a' o r
  op1 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → St P o s k p k' (s o) d r → Q k' b (P t w) a' b r
  op2 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → St P o s k p k' (s (s o)) d r →
    b ≠ f ∧ ∀ x w', w = P x w' → Q k' t w' a' x r
  op3 : ∀ k t w a b p, Q k t w a b p → ∀ k' d r a', Ad o a d a' → ∀ c e u b', Ad o b e b' →
    St P o s k p k' (s (s (s c))) d (P e (P u r)) → ∃ t', Q k' t' (stk P (Xs a' b' c u ++ [al a' b]) (P t w)) o o r ∧
      (c ≠ a' → c ≠ b' → t' = BN a' b' c)
  cof : ∃ k0, ∀ n, (k0 = n ∨ lt k0 n) → ∃ t w a b, Q n t w a b o

/-- the derivable codes: a plan makes `x` the current formula, and a second plan restores the first formula -/
def DD {W : Type} (lt : W → W → Prop) (Q : W → W → W → W → W → W → Prop) (o x : W) : Prop :=
  ∀ r', ∃ v, (r' = v ∨ lt r' v) ∧ ∀ r, ∃ w, (r = w ∨ lt r w) ∧ ∀ k t st b, Q k t st o b w → ∃ st' b', Q k x st' o b' r ∧
    ∀ y b'', Q k y st' o b'' v → Q k y st o t r'

namespace RP
variable {W : Type} {lt : W → W → Prop} {P : W → W → W} {Q : W → W → W → W → W → W → Prop} {o : W} {s : W → W}
    {im al : W → W → W} {f : W} {Xs : W → W → W → W → List W} {BN : W → W → W → W}

/-- a plan with a given first operation -/
def pl (P : W → W → W) (s : W → W) (c d r : W) : W := s (P c (P d r))
def pop (P : W → W → W) (o : W) (s : W → W) (r : W) : W := pl P s (s (s o)) o r
def popn (P : W → W → W) (o : W) (s : W → W) : ℕ → W → W
  | 0, r => r
  | n + 1, r => pop P o s (popn P o s n r)
def push (P : W → W → W) (o : W) (s : W → W) (r : W) : W := pl P s (s o) o r
def gn (P : W → W → W) (s : W → W) (a b c u r : W) : W := pl P s (s (s (s c))) a (P b (P u r))

variable (H : RP lt P Q o s im al f Xs BN)
include H

lemma stpl (k c d r : W) : St P o s k (pl P s c d r) k c d r := Or.inr ⟨rfl, rfl⟩
omit H in
lemma ad0 (x : W) : Ad o x o x := Or.inr ⟨rfl, rfl⟩
omit H in
lemma ad1 (x : W) : Ad o o x x := Or.inl ⟨rfl, rfl⟩

lemma le_P {r x : W} (a : W) (h : r = x ∨ lt r x) : r = P a x ∨ lt r (P a x) := by
  rcases H.hP a x with e | e
  · rw [← e]; exact h
  · rcases h with rfl | h
    · exact Or.inr e
    · exact Or.inr (H.ht _ _ _ h e)
lemma lt_s {r x : W} (h : r = x ∨ lt r x) : lt r (s x) := (H.hs _ _).2 h.symm
lemma lt_pl {r x : W} (c d : W) (h : r = x ∨ lt r x) : lt r (pl P s c d x) := H.lt_s (H.le_P _ (H.le_P _ h))
lemma lt_gn {r x : W} (a b c u : W) (h : r = x ∨ lt r x) : lt r (gn P s a b c u x) := H.lt_pl _ _ (H.le_P _ (H.le_P _ h))
lemma le_popn {r x : W} (h : r = x ∨ lt r x) : ∀ n, r = popn P o s n x ∨ lt r (popn P o s n x)
  | 0 => h
  | n + 1 => Or.inr (H.lt_pl _ _ (le_popn h n))
lemma lt_push {r x : W} (h : r = x ∨ lt r x) : lt r (push P o s x) := H.lt_pl _ _ h
lemma le_tr {x y z : W} (h : lt x y) (h2 : y = z ∨ lt y z) : lt x z := by
  rcases h2 with rfl | h2
  · exact h
  · exact H.ht _ _ _ h h2

lemma qpop {k y x w a b r : W} (h : Q k y (P x w) a b (pop P o s r)) : Q k y w a x r :=
  (H.op2 _ _ _ _ _ _ h k o r a (ad0 a) (H.stpl _ _ _ _)).2 x w rfl
lemma qpopn {k y r a : W} : ∀ (l : List W) (x w b : W), Q k y (stk P l (P x w)) a b (popn P o s (l.length + 1) r) → Q k y w a x r
  | [], _, _, _, h => H.qpop h
  | c :: l, x, w, b, h => qpopn l x w c (H.qpop (x := c) (w := stk P l (P x w)) h)
lemma qpopk {k y r a : W} (l : List W) (x w b : W) (n : ℕ) (hl : l.length + 1 = n) (h : Q k y (stk P l (P x w)) a b (popn P o s n r)) :
    Q k y w a x r := by
  subst hl; exact H.qpopn l x w b h
lemma qpush {k t w a b r : W} (h : Q k t w a b (push P o s r)) : Q k b (P t w) a b r :=
  H.op1 _ _ _ _ _ _ h k o r a (ad0 a) (H.stpl _ _ _ _)
/-- reset of the two registers -/
lemma qres {k t w a b r : W} (h : Q k t w a b (gn P s o o o o r)) :
    ∃ t', Q k t' (stk P (Xs a b o o ++ [al a b]) (P t w)) o o r := by
  obtain ⟨t', h1, -⟩ := H.op3 _ _ _ _ _ _ h k o r a (ad0 a) o o o b (ad0 b) (H.stpl _ _ _ _)
  exact ⟨t', h1⟩
lemma qgn {k t w a b c u r : W} (h : Q k t w o o (gn P s a b c u r)) :
    ∃ t', Q k t' (stk P (Xs a b c u ++ [al a o]) (P t w)) o o r ∧ (c ≠ a → c ≠ b → t' = BN a b c) :=
  H.op3 _ _ _ _ _ _ h k a r a (ad1 a) c b u b (ad1 b) (H.stpl _ _ _ _)
/-- reset, then the first formula is in the second register -/
lemma qres' {k t w a b r : W} (h : Q k t w a b (gn P s o o o o (popn P o s 10 r))) : ∃ t', Q k t' w o t r := by
  obtain ⟨t', h1⟩ := H.qres h
  exact ⟨t', H.qpopk _ t w o 10 (by simp [H.len]) h1⟩

lemma grab (a b c u x : W) (l1 l2 : List W) (hx : Xs a b c u = l1 ++ x :: l2) : DD lt Q o x := by
  intro r'
  refine ⟨pop P o s (popn P o s (l2.length + 1 + 1) (popn P o s 10 r')), Or.inr (H.lt_pl _ _ (H.le_popn (H.le_popn (Or.inl rfl) _) _)), fun r =>
    ⟨gn P s o o o o (gn P s a b c u (popn P o s (l1.length + 1) (push P o s r))), ?_, fun k t st b0 h => ?_⟩⟩
  · exact Or.inr (H.lt_gn _ _ _ _ (Or.inr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_push (Or.inl rfl))) _))))
  · obtain ⟨t1, h1⟩ := H.qres h
    obtain ⟨t2, h2, -⟩ := H.qgn h1
    generalize hS : stk P (Xs o b0 o o ++ [al o b0]) (P t st) = S at h1 h2
    have e : stk P (Xs a b c u ++ [al a o]) (P t1 S) = stk P l1 (P x (stk P (l2 ++ [al a o]) (P t1 S))) := by
      rw [hx]; simp [stk]
    rw [e] at h2
    refine ⟨_, _, H.qpush (H.qpopn _ _ _ _ h2), fun y b' h3 => ?_⟩
    have h4 := H.qpopn (l2 ++ [al a o]) t1 S _ (by simpa using H.qpop h3)
    rw [← hS] at h4
    exact H.qpopk _ t st _ 10 (by simp [H.len]) h4

lemma bun (a b c : W) (h1 : c ≠ a) (h2 : c ≠ b) : DD lt Q o (BN a b c) := by
  intro r'
  refine ⟨popn P o s 10 (popn P o s 10 r'), H.le_popn (H.le_popn (Or.inl rfl) _) _, fun r => ⟨gn P s o o o o (gn P s a b c o r), ?_, fun k t st b0 h => ?_⟩⟩
  · exact Or.inr (H.lt_gn _ _ _ _ (Or.inr (H.lt_gn _ _ _ _ (Or.inl rfl))))
  · obtain ⟨t1, h3⟩ := H.qres h
    obtain ⟨t2, h4, h5⟩ := H.qgn h3
    rw [h5 h1 h2] at h4
    refine ⟨_, _, h4, fun y b' h6 => ?_⟩
    have h7 := H.qpopk _ t1 _ _ 10 (by simp [H.len]) h6
    exact H.qpopk _ t st _ 10 (by simp [H.len]) h7

lemma gen (a b : W) (h : DD lt Q o b) : DD lt Q o (al a b) := by
  intro r'
  obtain ⟨v, hv, h⟩ := h r'
  refine ⟨pop P o s (pop P o s v), Or.inr (H.lt_pl _ _ (Or.inr (H.lt_pl _ _ hv))), fun r => ?_⟩
  obtain ⟨w, hw, h⟩ := h (gn P s o o o o (popn P o s 10 (gn P s a o o o (popn P o s 9 (push P o s r)))))
  refine ⟨w, Or.inr (H.le_tr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_push (Or.inl rfl))) _))) _)) hw),
    fun k t st b0 hq => ?_⟩
  obtain ⟨st1, b1, h1, h2⟩ := h k t st b0 hq
  obtain ⟨t1, h3⟩ := H.qres' h1
  obtain ⟨t2, h4, -⟩ := H.op3 _ _ _ _ _ _ h3 k a _ a (ad1 a) o o o b (ad0 b) (H.stpl _ _ _ _)
  have e : stk P (Xs a b o o ++ [al a b]) (P t1 st1) = stk P (Xs a b o o) (P (al a b) (P t1 st1)) := by simp [stk]
  rw [e] at h4
  have h5 := H.qpopk _ (al a b) _ _ 9 (by simp [H.len]) h4
  exact ⟨_, _, H.qpush h5, fun y b' h6 => h2 y _ (H.qpop (H.qpop h6))⟩

lemma mp (a b : W) (h : DD lt Q o (im a b)) (h' : DD lt Q o a) : DD lt Q o b := by
  intro r'
  obtain ⟨v, hv, h⟩ := h r'
  refine ⟨pop P o s (pop P o s v), Or.inr (H.lt_pl _ _ (Or.inr (H.lt_pl _ _ hv))), fun r => ?_⟩
  obtain ⟨v2, hv2, h'⟩ := h' (pl P s o b (gn P s o o o o (popn P o s 10 (push P o s r))))
  obtain ⟨w2, hw2, h'⟩ := h' v2
  obtain ⟨w, hw, h⟩ := h w2
  have h1 : lt r v2 := H.le_tr (H.lt_pl _ _ (Or.inr (H.lt_gn _ _ _ _ (H.le_popn (Or.inr (H.lt_push (Or.inl rfl))) _)))) hv2
  refine ⟨w, Or.inr (H.le_tr (H.le_tr h1 hw2) hw), fun k t st b0 hq => ?_⟩
  obtain ⟨st1, b1, h3, h4⟩ := h k t st b0 hq
  obtain ⟨st2, b2, h5, h6⟩ := h' k _ st1 b1 h3
  have h7 := h6 _ _ h5
  have h8 := H.op0 _ _ _ _ _ _ h7 k b _ b (ad1 b) (H.stpl _ _ _ _) rfl
  obtain ⟨t1, h9⟩ := H.qres' h8
  exact ⟨_, _, H.qpush h9, fun y b' h10 => h4 y _ (H.qpop (H.qpop h10))⟩

lemma nf : ¬ DD lt Q o f := by
  intro h
  obtain ⟨k0, hk⟩ := H.cof
  obtain ⟨v, -, h⟩ := h o
  obtain ⟨w, hw, h⟩ := h (push P o s (pop P o s (pop P o s k0)))
  have h1 : lt k0 w := H.le_tr (H.lt_push (Or.inr (H.lt_pl _ _ (Or.inr (H.lt_pl _ _ (Or.inl rfl)))))) hw
  obtain ⟨t, st, a, b, h2⟩ := hk (P (s (s (s o))) (P o (P o (P o w)))) (H.le_P _ (H.le_P _ (H.le_P _ (H.le_P _ (Or.inr h1)))))
  obtain ⟨t', h3, -⟩ := H.op3 _ _ _ _ _ _ h2 _ o w a (ad0 a) o o o b (ad0 b) (Or.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨st', b', h4, -⟩ := h _ _ _ _ h3
  have h5 := H.qpop (H.qpush h4)
  exact (H.op2 _ _ _ _ _ _ h5 _ o k0 o (ad0 o) (H.stpl _ _ _ _)).1 rfl
end RP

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

/-- the graph of the register program -/
def qr (ρ : SetTheorySemisentence 6) {V : Type} (m : V → V → Prop) (a b c d e f : V) : Prop :=
  exEv.choose m ![a, b, c, d, e, f] Empty.elim ρ
lemma Un.qv {k} (ρ : SetTheorySemisentence 6) (a b c d e f : Fin k) :
    Un k (fun _ m x => qr ρ m (x a) (x b) (x c) (x d) (x e) (x f)) :=
  (Un.rw (R := fun _ m e => exEv.choose m e Empty.elim ρ) ⟨ρ, fun _ _ _ => Iff.rfl⟩ ![a, b, c, d, e, f]).of fun V m x => by
    unfold qr
    rw [show (fun i => x (![a, b, c, d, e, f] i)) = ![x a, x b, x c, x d, x e, x f] from
      funext fun i => by fin_cases i <;> rfl]
lemma Df.qv {V : Type} {m : V → V → Prop} [Nonempty V] {k} (ρ : SetTheorySemisentence 6) {a b c d e f : (Fin k → V) → V}
    (ha : Tm a) (hb : Tm b) (hc : Tm c) (hd : Tm d) (he : Tm e) (hf : Tm f) :
    Df m (fun x => qr ρ m (a x) (b x) (c x) (d x) (e x) (f x)) := by
  obtain ⟨φ, ε, hh⟩ := (Un.df (m := m) (R := fun _ m e => exEv.choose m e Empty.elim ρ) ⟨ρ, fun _ _ _ => Iff.rfl⟩ ![a, b, c, d, e, f]
    (by intro i; fin_cases i <;> assumption))
  refine ⟨φ, ε, fun x => (hh x).trans ?_⟩
  change exEv.choose m _ Empty.elim ρ ↔ exEv.choose m _ Empty.elim ρ
  exact ev_congr m ρ (funext fun i => by fin_cases i <;> rfl) rfl

/-- the derivable codes, as a class of the structure -/
def Dv (ρ : SetTheorySemisentence 6) {V : Type} (m : V → V → Prop) (x : V) : Prop :=
  ∃ o, Nn m o ∧ (∀ z, ¬ m z o) ∧ ∀ r', Nn m r' → ∃ v, Nn m v ∧ (r' = v ∨ m r' v) ∧ ∀ r, Nn m r → ∃ w, Nn m w ∧ (r = w ∨ m r w) ∧
    ∀ k, Nn m k → ∀ t, Nn m t → ∀ st, Nn m st → ∀ b, Nn m b → qr ρ m k t st o b w → ∃ st', Nn m st' ∧ ∃ b', Nn m b' ∧
      qr ρ m k x st' o b' r ∧ ∀ y, Nn m y → ∀ b'', Nn m b'' → qr ρ m k y st' o b'' v → qr ρ m k y st o t r'
lemma un_Dv (ρ : SetTheorySemisentence 6) : Un 1 (fun _ m e => Dv ρ m (e 0)) := by
  unfold Dv; repeat first | with_reducible exact Un.nn _ | with_reducible exact Un.qv _ _ _ _ _ _ _ | (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_ | with_reducible refine Un.pair _ _ _ | with_reducible refine Un.Rl _ _ _)

theorem h2 (ρ : SetTheorySemisentence 6) {V : Type} {m : V → V → Prop} (h : Z V m)
    (g : Fin 4 → {x // Nn m x} → {x // Nn m x} → {x // Nn m x}) (P : {x // Nn m x} → {x // Nn m x} → {x // Nn m x})
    (hR : exReg.choose (fun x y : {x // Nn m x} => m x.1 y.1) g P (fun k t w a b p => qr ρ m k.1 t.1 w.1 a.1 b.1 p.1)) :
    exCal.choose (fun x y : {x // Nn m x} => m x.1 y.1) g (fun x => Dv ρ m x.1) := by
  haveI := h.ne
  rw [exReg.choose_spec] at hR
  obtain ⟨o, s, h0, hs, hg, hsur, -, hP, ⟨k0, t0, w0, a0, b0, p0, hi⟩, hr⟩ := hR
  have o0 : ∀ z, ¬ m z o.1 := fun z hz => h0 ⟨z, (h.ntr o.2 z hz).1⟩ hz
  have s0 : ∀ (x : {x // Nn m x}) z, m z (s x).1 ↔ m z x.1 ∨ z = x.1 := fun x z =>
    ⟨fun hz => ((hs x ⟨z, (h.ntr (s x).2 z hz).1⟩).1 hz).imp id (congrArg Subtype.val), fun hz => by
      rcases hz with hz | rfl
      · exact (hs x ⟨z, (h.ntr x.2 z hz).1⟩).2 (Or.inl hz)
      · exact (hs x x).2 (Or.inr rfl)⟩
  have ht : ∀ x y z : {x // Nn m x}, m x.1 y.1 → m y.1 z.1 → m x.1 z.1 := fun x y z h1 h2 => (h.ntr z.2 _ h2).2 _ h1
  have leP : ∀ (a x r : {x // Nn m x}), (r = x ∨ m r.1 x.1) → (r = P a x ∨ m r.1 (P a x).1) := fun a x r h1 => by
    rcases hP a x with e | e
    · rw [← e]; exact h1
    · rcases h1 with rfl | h1
      · exact Or.inr e
      · exact Or.inr (ht _ _ _ h1 e)
  have hA : ∀ (k p : {x // Nn m x}), (∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 p.1) →
      ∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 o.1 := by
    intro k p
    refine h.sind (R := fun p => (∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 p) →
      ∃ t w a b : {x // Nn m x}, qr ρ m k.1 t.1 w.1 a.1 b.1 o.1) ?_ ?_ p.2
    · simp only [Subtype.exists, exists_prop]
      repeat first | with_reducible refine Df.nn ?_ | with_reducible refine Df.qv _ ?_ ?_ ?_ ?_ ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
    · rintro p hp ih ⟨t, w, a, b, hq⟩
      obtain ⟨⟨k', c, d, r, t', w', a', b', r', h1, h2, h3⟩, -⟩ := hr k t w a b ⟨p, hp⟩ hq
      rcases h1 with ⟨h1, -⟩ | ⟨h1, h4⟩
      · rw [← h1]; exact ⟨t, w, a, b, hq⟩
      · subst h4
        refine ih r'.1 ?_ ⟨t', w', a', b', h2⟩
        have h5 := leP c _ _ (leP d r r' h3)
        have h6 := (hs _ _).2 h5.symm
        rw [← h1] at h6; exact h6
  have hB : ∀ n : {x // Nn m x}, (k0 = n ∨ m k0.1 n.1) → ∃ t w a b : {x // Nn m x}, qr ρ m n.1 t.1 w.1 a.1 b.1 o.1 := by
    intro n
    have := h.ind (R := fun n => (k0.1 = n ∨ m k0.1 n) → ∃ t w a b : {x // Nn m x}, qr ρ m n t.1 w.1 a.1 b.1 o.1) ?_ ?_ ?_ n.2
    · exact fun h1 => this (h1.imp (congrArg Subtype.val) id)
    · simp only [Subtype.exists, exists_prop]
      repeat first | with_reducible refine Df.nn ?_ | with_reducible refine Df.qv _ ?_ ?_ ?_ ?_ ?_ ?_ | (first | with_reducible exact Tm.v _ | with_reducible exact Tm.c _ | with_reducible refine Df.pair ?_ ?_ ?_ | with_reducible refine Df.Rl ?_ ?_ ?_ | with_reducible refine Df.mem ?_ ?_ | with_reducible refine Df.eq ?_ ?_ | with_reducible refine Df.and ?_ ?_ | with_reducible refine Df.or ?_ ?_ | with_reducible refine Df.not ?_ | with_reducible refine Df.iff ?_ ?_ | with_reducible refine Df.imp ?_ ?_ | with_reducible refine Df.all ?_ | with_reducible refine Df.ex ?_ | with_reducible refine Df.cst _)
    · intro e he h1
      rcases h1 with rfl | h1
      · exact hA k0 p0 ⟨_, _, _, _, hi⟩
      · exact (he _ h1).elim
    · intro x y hx ih hy h1
      have e : y = (s ⟨x, hx⟩).1 := h.ext fun z => (hy z).trans (s0 ⟨x, hx⟩ z).symm
      by_cases h2 : k0.1 = y
      · subst h2; exact hA k0 p0 ⟨_, _, _, _, hi⟩
      · have h3 := h1.resolve_left h2
        obtain ⟨t, w, a, b, hq⟩ := ih (((hy _).1 h3).symm)
        obtain ⟨⟨k', c, d, r, t', w', a', b', r', h1, h2, h3⟩, -⟩ := hr ⟨x, hx⟩ t w a b o hq
        rcases h1 with ⟨-, h1, -⟩ | ⟨h1, -⟩
        · rw [e, ← h1]; exact hA k' r' ⟨_, _, _, _, h2⟩
        · exact absurd ((hs _ _).2 (Or.inr rfl)) (by rw [← h1]; exact h0 _)
  have H : RP (fun x y : {x // Nn m x} => m x.1 y.1) P (fun k t w a b p => qr ρ m k.1 t.1 w.1 a.1 b.1 p.1) o s (g 0) (g 2) (g 1 o o)
      (fun a b c u => let n := fun x => (g 0) x ((g 1) o o); let an := fun x y => n ((g 0) x (n y)); let ex := fun v x => n ((g 2) v (n x)); [n ((g 2) a (n ((g 3) a b))), (g 0) ((g 2) a ((g 0) b c)) ((g 0) ((g 2) a b) ((g 2) a c)), (g 0) ((g 3) a b) ((g 0) ((g 1) c a) ((g 1) c b)), (g 0) ((g 2) a ((g 2) b c)) ((g 2) b ((g 2) a c)), (g 0) ((g 3) c a) ((g 0) ((g 1) c b) ((g 1) a b)), (g 0) (n ((g 2) a (n ((g 2) a c)))) c, (g 0) ((g 3) c a) ((g 0) ((g 3) c b) ((g 3) a b)), (g 0) ((g 0) ((g 0) c u) a) ((g 0) ((g 0) a c) ((g 0) b c))]) (fun a b c => let n := fun x => (g 0) x ((g 1) o o); let an := fun x y => n ((g 0) x (n y)); let ex := fun v x => n ((g 2) v (n x)); an (ex c (an ((g 0) c ((g 1) b c)) ((g 2) b ((g 0) ((g 1) b c) (ex a (an c ((g 2) a ((g 0) ((g 2) c ((g 0) ((g 1) c a) ((g 1) c b))) ((g 2) b ((g 0) c (ex b (an c ((g 1) b c))))))))))))) (an ((g 0) ((g 1) a b) ((g 2) c ((g 1) a b))) ((g 0) ((g 3) a b) ((g 2) c ((g 3) a b))))) :=
    { h0 := h0, hs := hs, hP := hP, ht := ht, len := fun _ _ _ _ => rfl
      op0 := fun k t w a b p hq k' d r a' ha hS hb => ((hr k t w a b p hq).2 k' d r a' ha).1 hS hb
      op1 := fun k t w a b p hq k' d r a' ha hS => ((hr k t w a b p hq).2 k' d r a' ha).2.1 hS
      op2 := fun k t w a b p hq k' d r a' ha hS => ((hr k t w a b p hq).2 k' d r a' ha).2.2.1 hS
      op3 := fun k t w a b p hq k' d r a' ha c e u b' hb hS => ((hr k t w a b p hq).2 k' d r a' ha).2.2.2 c e u b' hb hS
      cof := ⟨k0, hB⟩ }
  have hD : (fun x : {x // Nn m x} => Dv ρ m x.1) =
      DD (fun x y : {x // Nn m x} => m x.1 y.1) (fun k t w a b p => qr ρ m k.1 t.1 w.1 a.1 b.1 p.1) o := by
    funext x
    refine propext ⟨?_, fun hx => ?_⟩
    · rintro ⟨o', -, ho', hx⟩
      obtain rfl : o' = o.1 := h.ext fun z => ⟨fun a => (ho' z a).elim, fun a => (o0 z a).elim⟩
      simpa only [DD, Subtype.forall, Subtype.exists, exists_prop, Subtype.mk.injEq, Subtype.ext_iff] using hx
    · refine ⟨o.1, o.2, o0, ?_⟩
      simpa only [DD, Subtype.forall, Subtype.exists, exists_prop, Subtype.mk.injEq, Subtype.ext_iff] using hx
  rw [hD, exCal.choose_spec]
  refine ⟨o, h0, hg, hsur, ?_, H.nf, H.mp, H.gen, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · have e : g 0 o o = o := by
      rcases hg 0 o o with e | e
      · obtain ⟨i, a, b, e2⟩ := hsur o
        rcases hg i a b with e3 | e3
        · rw [e2] at e3; exact (h0 _ e3.1).elim
        · rw [e3.1, e3.2.1, e3.2.2.1] at e2; exact e2
      · exact e.2.2.2
    have := H.grab o o o o _ [_, _, _, _, _, _, _] [] rfl
    simp only [e] at this
    exact this
  · exact fun a b => H.grab a b o o _ [] _ rfl
  · exact fun a b c => H.grab a b c o _ [_] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _, _] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _, _, _] _ rfl
  · exact fun a c => H.grab a o c o _ [_, _, _, _, _] _ rfl
  · exact fun a b c => H.grab a b c o _ [_, _, _, _, _, _] _ rfl
  · exact fun a b c u => H.grab a b c u _ [_, _, _, _, _, _, _] _ rfl
  · exact fun a b c h1 h2 => H.bun a b c h1 h2
theorem final : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := by
  unfold OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2
  have hN : @exN.choose = @Nn := by
    funext V m x; exact propext (exN.choose_spec m x)
  rw [hN]
  intro T κ π ρ
  obtain ⟨θ, hθ⟩ := un_Dv ρ
  refine ⟨θ, fun V m hV g P _ _ hR => ?_⟩
  have h : Z V m := fun ψ hψ => by
    have := hV ψ hψ; rwa [show (![] : Fin 0 → V) = Fin.elim0 from Subsingleton.elim _ _] at this
  have := h2 ρ h g P hR
  have e : (fun x : {x // Nn m x} => T m ![x.1] θ) = fun x => Dv ρ m x.1 :=
    funext fun x => propext (hθ V m ![x.1])
  rw [e]; exact this

end OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1.H2 := OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H2.final
