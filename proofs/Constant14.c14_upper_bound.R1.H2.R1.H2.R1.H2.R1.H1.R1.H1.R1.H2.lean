import OMAReductions.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1

-- Credit: @bigdegenenergy

/-! Definable closure of six-register states, using bounded separation and Kuratowski tuples. -/

namespace OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1
open OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1 (exN)
open scoped Classical

/-- uniform parameter-free definability -/
def Un (k : ℕ) (R : ∀ (V : Type) (_ : V → V → Prop), (Fin k → V) → Prop) : Prop :=
  ∃ φ : SetTheorySemisentence k, ∀ V m e, exEv.choose m e Empty.elim φ ↔ R V m e

def Z (V : Type) (m : V → V → Prop) : Prop :=
  ∀ ψ ∈ 𝗭𝗙, exEv.choose m Fin.elim0 Empty.elim ψ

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
lemma Un.mem {k} (i j : Fin k) : Un k (fun _ m e => m (e i) (e j)) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Mem.mem ![.bvar i, .bvar j], fun V m e => by
    rw [ev_mem_op, tv_bvar, tv_bvar]⟩
lemma Un.eq {k} (i j : Fin k) : Un k (fun _ _ e => e i = e j) :=
  ⟨Semiformula.Operator.operator Semiformula.Operator.Eq.eq ![.bvar i, .bvar j], fun V m e => by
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
  exact ⟨a ⇜ (fun i => Semiterm.bvar (s i)), fun V m e => by
    refine (ev_subst _ _ _ _ _).trans (Iff.trans ?_ (ha _ _ _)); exact ev_congr m a (funext fun i => tv_bvar _ _ _) rfl⟩
lemma Un.of {k R S} (h : Un k R) (he : ∀ V m e, R V m e ↔ S V m e) : Un k S := by
  obtain ⟨a, ha⟩ := h
  exact ⟨a, fun V m e => (ha V m e).trans (he V m e)⟩

/-- `q` is the Kuratowski pair of `a`, `b` -/
def isP {V : Type} (m : V → V → Prop) (q a b : V) : Prop :=
  ∃ s d, (∀ w, m w s ↔ w = a) ∧ (∀ w, m w d ↔ w = a ∨ w = b) ∧ ∀ w, m w q ↔ w = s ∨ w = d

lemma un_isP : Un 3 (fun _ m e => isP m (e 0) (e 1) (e 2)) := by
  unfold isP; repeat (first | with_reducible refine Un.mem _ _ | with_reducible refine Un.eq _ _ | with_reducible refine Un.and ?_ ?_ | with_reducible refine Un.or ?_ ?_ | with_reducible refine Un.not ?_ | with_reducible refine Un.iff ?_ ?_ | with_reducible refine Un.imp ?_ ?_ | with_reducible refine Un.all ?_ | with_reducible refine Un.ex ?_)
lemma Un.pair {k} (i j l : Fin k) : Un k (fun _ m e => isP m (e i) (e j) (e l)) := un_isP.rw ![i, j, l]
lemma Z.kp {V : Type} {m : V → V → Prop} (h : Z V m) {q a b : V} :
    exEv.choose m ![q, a, b] Empty.elim SetTheory.kpair.dfn ↔ isP m q a b := kpair_eval_iff h q a b

section
variable {V : Type} {m : V → V → Prop} (h : Z V m)
include h
lemma Z.pex (a b : V) : ∃ q, isP m q a b := by
  obtain ⟨q, hq⟩ := kpair_exists h a b; exact ⟨q, h.kp.1 hq⟩
lemma Z.pinj {q a b c d : V} (h1 : isP m q a b) (h2 : isP m q c d) : a = c ∧ b = d :=
  kpair_inj h (h.kp.2 h1) (h.kp.2 h2)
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
lemma Z.pow (x : V) : ∃ y, ∀ z, m z y ↔ ∀ w, m w z → m w x := by
  have h0 := h Axiom.power ZermeloFraenkel.axiom_of_power_set
  unfold Axiom.power at h0; rw [ev_all] at h0
  have h1 := h0 x; rw [ev_exs] at h1; obtain ⟨y, hy⟩ := h1
  refine ⟨y, fun z => ?_⟩; rw [ev_all] at hy; have hz := hy z
  unfold isSubsetOf at hz
  rw [ev_iff, ev_mem_op, ev_subst, ev_ballMem, tv_bvar, tv_bvar, tv_bvar] at hz
  refine hz.trans (forall_congr' fun w => ?_)
  rw [ev_mem_op, tv_bvar, tv_bvar]
  change m w (exTv.choose _ _ (.bvar 0)) → m w (exTv.choose _ _ (.bvar 2)) ↔ _
  rw [tv_bvar, tv_bvar]; exact Iff.rfl
end

private theorem Un.empty {k : ℕ} (i : Fin k) :
    Un k (fun _ m e => ∀ x, ¬ m x (e i)) :=
  Un.all (R := fun _ m x e => ¬ m x (e i)) (Un.mem 0 i.succ).not

private theorem Un.natural {k : ℕ} (i : Fin k) :
    Un k (fun _ m e => exN.choose m (e i)) := by
  have h : Un k (fun V m e => ∀ I : V,
      (∀ z, (∀ x, ¬ m x z) → m z I) →
      (∀ x y, m x I → (∀ z, m z y ↔ m z x ∨ z = x) → m y I) → m (e i) I) := by
    repeat first
      | with_reducible exact Un.empty _
      | with_reducible exact Un.mem _ _
      | with_reducible exact Un.eq _ _
      | with_reducible refine Un.all ?_
      | with_reducible refine Un.imp ?_ ?_
      | with_reducible refine Un.iff ?_ ?_
      | with_reducible refine Un.or ?_ ?_
  exact h.of fun V m e => (exN.choose_spec m (e i)).symm

private theorem naturalBound {V : Type} {m : V → V → Prop} (h : Z V m) :
    ∃ I, ∀ x, exN.choose m x → m x I := by
  have hi := h Axiom.infinity ZermeloFraenkel.axiom_of_infinity
  unfold Axiom.infinity at hi
  rw [ev_exs] at hi
  obtain ⟨I, hI⟩ := hi
  rw [ev_and, ev_all, ev_ballMem] at hI
  refine ⟨I, fun x hx => (exN.choose_spec m x).1 hx I (fun z hz => ?_) (fun y z hy hz => ?_)⟩
  · have he := hI.1 z
    rw [ev_imp, ev_isEmpty, ev_mem_op, tv_bvar, tv_bvar] at he
    exact he hz
  · have hy' := hI.2 y (by rw [tv_bvar]; exact hy)
    rw [ev_all] at hy'
    have hs := hy' z
    rw [ev_imp, ev_isSucc, ev_mem_op, tv_bvar, tv_bvar, tv_bvar] at hs
    exact hs fun v => (hz v).trans or_comm

private def Tuple {V : Type} (m : V → V → Prop) : (n : ℕ) → V → (Fin n → V) → Prop
  | 0, q, _ => ∀ z, ¬ m z q
  | n + 1, q, u => ∃ p, isP m q (u 0) p ∧ Tuple m n p (fun i => u i.succ)

private theorem Un.tuple {n k : ℕ} (z : Fin k) (u : Fin n → Fin k) :
    Un k (fun _ m e => Tuple m n (e z) (fun i => e (u i))) := by
  induction n generalizing k with
  | zero => exact Un.empty z
  | succ n ih =>
    exact Un.ex (R := fun _ m p e =>
      isP m (e z) (e (u 0)) p ∧ Tuple m n p (fun i => e (u i.succ)))
      ((Un.pair z.succ (u 0).succ 0).and (ih 0 fun i => (u i.succ).succ))

private theorem tupleExists {V : Type} {m : V → V → Prop} (h : Z V m) {n : ℕ}
    (u : Fin n → V) : ∃ q, Tuple m n q u := by
  induction n with
  | zero => exact zf_empty h
  | succ n ih =>
    obtain ⟨p, hp⟩ := ih (fun i => u i.succ)
    obtain ⟨q, hq⟩ := Z.pex h (u 0) p
    exact ⟨q, p, hq, hp⟩

private theorem tupleInjective {V : Type} {m : V → V → Prop} (h : Z V m) {n : ℕ}
    {q : V} {u v : Fin n → V} (hu : Tuple m n q u) (hv : Tuple m n q v) : u = v := by
  induction n generalizing q with
  | zero => exact Subsingleton.elim _ _
  | succ n ih =>
    obtain ⟨p, hp, ht⟩ := hu
    obtain ⟨p', hp', ht'⟩ := hv
    obtain ⟨h0, rfl⟩ := Z.pinj h hp hp'
    have hs := ih ht ht'
    funext i
    refine Fin.cases h0 (fun j => congrFun hs j) i

private theorem tupleBound {V : Type} {m : V → V → Prop} (h : Z V m) (I : V) (n : ℕ) :
    ∃ X, ∀ q (u : Fin n → V), (∀ i, m (u i) I) → Tuple m n q u → m q X := by
  induction n with
  | zero =>
    obtain ⟨o, ho⟩ := zf_empty h
    obtain ⟨X, hX⟩ := zf_pair h o o
    refine ⟨X, fun q u _ hq => (hX q).2 (Or.inl ?_)⟩
    exact (zf_ext h q o).2 fun x => ⟨fun hx => False.elim (hq x hx),
      fun hx => False.elim (ho x hx)⟩
  | succ n ih =>
    obtain ⟨Y, hY⟩ := ih
    obtain ⟨B, hB⟩ := Z.un2 h I Y
    obtain ⟨C, hC⟩ := Z.pow h B
    obtain ⟨X, hX⟩ := Z.pow h C
    refine ⟨X, ?_⟩
    rintro q u hu ⟨p, hp, hq⟩
    have hb : m p B := (hB p).2 (Or.inr (hY p _ (fun i => hu i.succ) hq))
    have ha : m (u 0) B := (hB _).2 (Or.inl (hu 0))
    obtain ⟨s, d, hs, hd, hpair⟩ := hp
    apply (hX q).2
    intro z hz
    rcases (hpair z).1 hz with hz | hz
    · subst z
      exact (hC s).2 fun v hv => ((hs v).1 hv).symm ▸ ha
    · subst z
      refine (hC d).2 fun v hv => ?_
      rcases (hd v).1 hv with rfl | rfl
      · exact ha
      · exact hb

private theorem Un.allSix {k : ℕ}
    {R : ∀ (V : Type) (_ : V → V → Prop), (Fin 6 → V) → (Fin k → V) → Prop}
    (h : Un (k + 6) (fun V m e =>
      R V m ![e 0, e 1, e 2, e 3, e 4, e 5] (fun i => e i.succ.succ.succ.succ.succ.succ))) :
    Un k (fun V m e => ∀ u, R V m u e) := by
  have h' : Un k (fun V m e => ∀ a b c d f g : V, R V m ![g, f, d, c, b, a] e) :=
    Un.all (Un.all (Un.all (Un.all (Un.all (Un.all h)))))
  apply h'.of
  intro V m e
  constructor
  · intro hs u
    have hu : ![u 0, u 1, u 2, u 3, u 4, u 5] = u := by
      funext i
      fin_cases i <;> rfl
    simpa only [hu] using hs (u 5) (u 4) (u 3) (u 2) (u 1) (u 0)
  · intro hs a b c d f g
    exact hs _

private theorem Un.exSix {k : ℕ}
    {R : ∀ (V : Type) (_ : V → V → Prop), (Fin 6 → V) → (Fin k → V) → Prop}
    (h : Un (k + 6) (fun V m e =>
      R V m ![e 0, e 1, e 2, e 3, e 4, e 5] (fun i => e i.succ.succ.succ.succ.succ.succ))) :
    Un k (fun V m e => ∃ u, R V m u e) :=
  (Un.allSix (R := fun V m u e => ¬ R V m u e) h.not).not.of
    (fun _ _ _ => not_forall_not)

private theorem Un.naturals {k : ℕ} (a : Fin 6 → Fin k) :
    Un k (fun _ m e => ∀ i, exN.choose m (e (a i))) :=
  Un.allFin (fun i => Un.natural (a i))

private theorem Un.sentenceAt {n k : ℕ} (φ : SetTheorySemisentence n) (a : Fin n → Fin k) :
    Un k (fun _ m e => exEv.choose m (fun i => e (a i)) Empty.elim φ) :=
  (show Un n (fun _ m e => exEv.choose m e Empty.elim φ) from ⟨φ, fun _ _ _ => Iff.rfl⟩).rw a

private theorem appendProject {V : Type} {n k l : ℕ} (e : Fin l → V) (a : Fin n → Fin l) (b : Fin k → Fin l) :
    (fun i => e (Fin.append a b i)) = Fin.append (fun i => e (a i)) (fun i => e (b i)) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

private theorem Un.edge {k : ℕ} (σ : SetTheorySemisentence 12) (a b : Fin 6 → Fin k) :
    Un k (fun _ m e =>
      exEv.choose m (Fin.append (fun i => e (a i)) (fun i => e (b i))) Empty.elim σ) :=
  (Un.sentenceAt σ (Fin.append a b)).of fun _ _ e => by rw [appendProject e a b]

private def InSet {V : Type} (m : V → V → Prop) (D : V) (u : Fin 6 → V) : Prop :=
  ∃ q, Tuple m 6 q u ∧ m q D

private theorem Un.inSet {k : ℕ} (D : Fin k) (u : Fin 6 → Fin k) :
    Un k (fun _ m e => InSet m (e D) (fun i => e (u i))) :=
  Un.ex (R := fun _ m q e => Tuple m 6 q (fun i => e (u i)) ∧ m q (e D))
    ((Un.tuple (n := 6) 0 (fun i => (u i).succ)).and (Un.mem 0 D.succ))

private theorem vecSix {V : Type} {k : ℕ} (x : Fin k → V) (a : Fin 6 → Fin k) :
    ![x (a 0), x (a 1), x (a 2), x (a 3), x (a 4), x (a 5)] = fun i => x (a i) := by
  funext i
  fin_cases i <;> rfl

private def SeedClosed {V : Type} (m : V → V → Prop) (ι : SetTheorySemisentence 6)
    (D : V) : Prop :=
  ∀ u : Fin 6 → V, (∀ i, exN.choose m (u i)) →
    exEv.choose m u Empty.elim ι → InSet m D u

private theorem Un.seedClosed {k : ℕ} (ι : SetTheorySemisentence 6) (D : Fin k) :
    Un k (fun _ m e => SeedClosed m ι (e D)) := by
  unfold SeedClosed
  apply Un.allSix
  let a : Fin 6 → Fin (k + 6) := ![0, 1, 2, 3, 4, 5]
  let d := D.succ.succ.succ.succ.succ.succ
  have h := (Un.naturals a).imp ((Un.sentenceAt ι a).imp (Un.inSet d a))
  apply h.of
  intro V m e
  have hv : ![e 0, e 1, e 2, e 3, e 4, e 5] = fun i => e (a i) := vecSix e a
  rw [hv]

private def StepClosed {V : Type} (m : V → V → Prop) (σ : SetTheorySemisentence 12)
    (D : V) : Prop :=
  ∀ u v : Fin 6 → V, (∀ i, exN.choose m (u i)) → (∀ i, exN.choose m (v i)) →
    InSet m D u → exEv.choose m (Fin.append u v) Empty.elim σ → InSet m D v

private theorem Un.stepClosed {k : ℕ} (σ : SetTheorySemisentence 12) (D : Fin k) :
    Un k (fun _ m e => StepClosed m σ (e D)) := by
  unfold StepClosed
  apply Un.allSix
  apply Un.allSix
  let a : Fin 6 → Fin (k + 6 + 6) := ![6, 7, 8, 9, 10, 11]
  let b : Fin 6 → Fin (k + 6 + 6) := ![0, 1, 2, 3, 4, 5]
  let d := D.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ.succ
  have h := (Un.naturals a).imp ((Un.naturals b).imp
    ((Un.inSet d a).imp ((Un.edge σ a b).imp (Un.inSet d b))))
  apply h.of
  intro V m e
  have ha : ![e 6, e 7, e 8, e 9, e 10, e 11] = fun i => e (a i) := vecSix e a
  have hb : ![e 0, e 1, e 2, e 3, e 4, e 5] = fun i => e (b i) := vecSix e b
  change _ ↔ ((∀ i, exN.choose m (![e 6, e 7, e 8, e 9, e 10, e 11] i)) →
      (∀ i, exN.choose m (![e 0, e 1, e 2, e 3, e 4, e 5] i)) →
      InSet m (e d) ![e 6, e 7, e 8, e 9, e 10, e 11] →
      exEv.choose m (Fin.append ![e 6, e 7, e 8, e 9, e 10, e 11] ![e 0, e 1, e 2, e 3, e 4, e 5])
        Empty.elim σ → InSet m (e d) ![e 0, e 1, e 2, e 3, e 4, e 5])
  rw [ha, hb]

private def Least {V : Type} (m : V → V → Prop)
    (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12) (u : Fin 6 → V) : Prop :=
  ∀ D : V, SeedClosed m ι D → StepClosed m σ D → InSet m D u

private theorem unLeast (ι : SetTheorySemisentence 6) (σ : SetTheorySemisentence 12) :
    Un 6 (fun _ m => Least m ι σ) :=
  Un.all (R := fun _ m D u => SeedClosed m ι D → StepClosed m σ D → InSet m D u)
    ((Un.seedClosed ι 0).imp ((Un.stepClosed σ 0).imp (Un.inSet 0 Fin.succ)))

private theorem unCodes (τ : SetTheorySemisentence 6) : Un 1 (fun _ m e =>
    ∃ u : Fin 6 → _, (∀ i, exN.choose m (u i)) ∧
      Tuple m 6 (e 0) u ∧ exEv.choose m u Empty.elim τ) := by
  apply Un.exSix
  let a : Fin 6 → Fin 7 := ![0, 1, 2, 3, 4, 5]
  have h := (Un.naturals a).and ((Un.tuple 6 a).and (Un.sentenceAt τ a))
  apply h.of
  intro V m e
  have hv : ![e 0, e 1, e 2, e 3, e 4, e 5] = fun i => e (a i) := vecSix e a
  rw [hv]
  rfl

private theorem setRepresents {V : Type} {m : V → V → Prop} (h : Z V m)
    (τ : SetTheorySemisentence 6) : ∃ D, ∀ u : Fin 6 → V,
    (∀ i, exN.choose m (u i)) → (InSet m D u ↔ exEv.choose m u Empty.elim τ) := by
  obtain ⟨I, hI⟩ := naturalBound h
  obtain ⟨X, hX⟩ := tupleBound h I 6
  obtain ⟨ψ, hψ⟩ := unCodes τ
  obtain ⟨o, _⟩ := zf_empty h
  obtain ⟨D, hD⟩ := zf_sep h (Rewriting.emb ψ) (fun _ => o) X
  have hCode (q : V) : m q D ↔ m q X ∧
      ∃ u : Fin 6 → V, (∀ i, exN.choose m (u i)) ∧ Tuple m 6 q u ∧
        exEv.choose m u Empty.elim τ := by
    rw [hD q, ev_rew]
    refine and_congr Iff.rfl (Iff.trans ?_ (hψ V m ![q]))
    exact ev_congr m ψ (funext fun i => tv_bvar _ _ i) (funext fun x => x.elim)
  refine ⟨D, fun u hu => ⟨?_, ?_⟩⟩
  · rintro ⟨q, hq, hmem⟩
    obtain ⟨_, v, _, hv, hp⟩ := (hCode q).1 hmem
    exact (tupleInjective h hv hq) ▸ hp
  · intro hp
    obtain ⟨q, hq⟩ := tupleExists h u
    exact ⟨q, hq, (hCode q).2 ⟨hX q u (fun i => hI _ (hu i)) hq, u, hu, hq, hp⟩⟩

private theorem appendCoerce {V : Type} {P : V → Prop} {n k : ℕ}
    (u : Fin n → Subtype P) (v : Fin k → Subtype P) :
    (fun i => (Fin.append u v i).val) = Fin.append (fun i => (u i).val) (fun i => (v i).val) := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i <;> simp

theorem proveClosure : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro ι σ
  obtain ⟨ρ, hρ⟩ := unLeast ι σ
  refine ⟨ρ, fun V m hm => ?_⟩
  have hZF : Z V m := fun φ hφ => by
    simpa only [show (Fin.elim0 : Fin 0 → V) = ![] from Subsingleton.elim _ _] using hm φ hφ
  let val := fun (u : Fin 6 → {x // exN.choose m x}) i => (u i).1
  have closed (u : Fin 6 → {x // exN.choose m x}) :
      exEv.choose m (val u) Empty.elim ρ ↔ Least m ι σ (val u) :=
    hρ V m (val u)
  refine ⟨⟨?_, ?_⟩, ?_⟩
  · intro u hu
    exact (closed u).2 (fun D hd _ => hd (val u) (fun i => (u i).2) hu)
  · intro u v hu huv
    exact (closed v).2 (fun D hd he => he (val u) (val v)
      (fun i => (u i).2) (fun i => (v i).2) ((closed u).1 hu D hd he)
      ((appendCoerce u v) ▸ huv))
  · intro τ hτ u hu
    obtain ⟨D, hD⟩ := setRepresents hZF τ
    apply (hD (val u) (fun i => (u i).2)).1
    apply (closed u).1 hu D
    · intro v hv hs
      exact (hD v hv).2 (hτ.1 (fun i => ⟨v i, hv i⟩) hs)
    · intro v w hv hw hmem hs
      let v' : Fin 6 → {x // exN.choose m x} := fun i => ⟨v i, hv i⟩
      let w' : Fin 6 → {x // exN.choose m x} := fun i => ⟨w i, hw i⟩
      apply (hD w hw).2 (hτ.2 v' w' ((hD v hv).1 hmem) ?_)
      change exEv.choose m (fun i => (Fin.append v' w' i).val) Empty.elim σ
      rw [appendCoerce v' w']
      exact hs

end OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1.H2 :=
  OMA.P_Constant14_c14_upper_bound_R1_H2_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2.proveClosure
