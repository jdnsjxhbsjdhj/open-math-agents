import OMAReductions.R_Constant14_c14_le_748_R3
import Mathlib.SetTheory.ZFC.Basic

/-! Credit: @bigdegenenergy. -/

open FFL FFL.FirstOrder FFL.FirstOrder.SetTheory FFL.Entailment
open scoped FFL.FirstOrder

namespace C14Soundness

private abbrev Z := ZFSet.{0}

private def term {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z) :
    Semiterm ℒₛₑₜ ξ n → Z
  | .bvar i => b i
  | .fvar i => e i
  | .func f _ => f.elim

private def atom {k : ℕ} (r : Language.Set.Rel k) : (Fin k → Z) → Prop :=
  match r with
  | .eq => fun v => v 0 = v 1
  | .mem => fun v => v 0 ∈ v 1

private def val {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z) :
    Semiformula ℒₛₑₜ ξ n → Prop
  | .verum => True
  | .falsum => False
  | .rel r v => atom r (term b e ∘ v)
  | .nrel r v => ¬ atom r (term b e ∘ v)
  | .and p q => val b e p ∧ val b e q
  | .or p q => val b e p ∨ val b e q
  | .all p => ∀ x, val (Fin.cons x b) e p
  | .exs p => ∃ x, val (Fin.cons x b) e p

@[local simp] private theorem val_neg {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p : Semiformula ℒₛₑₜ ξ n) : val b e (∼p) ↔ ¬ val b e p := by
  classical
  change val b e p.neg ↔ _
  induction p <;> simp only [Semiformula.neg, val, *] <;> push Not <;> tauto

@[local simp] private theorem term_bvar {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (i : Fin n) : term b e (.bvar i) = b i := rfl

@[local simp] private theorem term_fvar {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (i : ξ) : term b e (.fvar i) = e i := rfl

private theorem term_rew {ξ ζ : Type} {n m : ℕ} (w : Rew ℒₛₑₜ ξ n ζ m)
    (b : Fin m → Z) (e : ζ → Z) (t : Semiterm ℒₛₑₜ ξ n) :
    term b e (w t) = term (fun i => term b e (w (.bvar i)))
      (fun i => term b e (w (.fvar i))) t := by
  cases t with
  | bvar | fvar => rfl
  | func f _ => exact f.elim

private theorem term_shift {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (x : Z) (t : Semiterm ℒₛₑₜ ξ n) :
    term (Fin.cons x b) e (Rew.bShift t) = term b e t := by
  cases t with
  | bvar i => exact Fin.cons_succ _ _ _
  | fvar => rfl
  | func f _ => exact f.elim

private theorem val_rewAux {ξ ζ : Type} {n m : ℕ} (w : Rew ℒₛₑₜ ξ n ζ m)
    (b : Fin m → Z) (e : ζ → Z) (p : Semiformula ℒₛₑₜ ξ n) :
    val b e (Semiformula.rewAux w p) ↔ val (fun i => term b e (w (.bvar i)))
      (fun i => term b e (w (.fvar i))) p := by
  induction p generalizing m with
  | verum | falsum => rfl
  | rel r v =>
    exact iff_of_eq (congrArg (atom r) (funext fun i => term_rew w b e (v i)))
  | nrel r v =>
    exact iff_of_eq (congrArg (fun a => ¬ atom r a) (funext fun i => term_rew w b e (v i)))
  | and p q hp hq => exact and_congr (hp w b) (hq w b)
  | or p q hp hq => exact or_congr (hp w b) (hq w b)
  | @all n p ih | @exs n p ih =>
    have hb (x : Z) : (fun i => term (Fin.cons x b) e (w.q (.bvar i))) =
        Fin.cons x (fun i => term b e (w (.bvar i))) := by
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · rfl
      · change term (Fin.cons x b) e (Rew.bShift (w (.bvar j))) = _
        rw [term_shift, Fin.cons_succ]
    have he (x : Z) : (fun i => term (Fin.cons x b) e (w.q (.fvar i))) =
        (fun i => term b e (w (.fvar i))) := funext fun _ => term_shift b e x _
    simp only [Semiformula.rewAux, val, ih, hb, he]

private theorem val_rew {ξ ζ : Type} {n m : ℕ} (w : Rew ℒₛₑₜ ξ n ζ m)
    (b : Fin m → Z) (e : ζ → Z) (p : Semiformula ℒₛₑₜ ξ n) :
    val b e (w ▹ p) ↔ val (fun i => term b e (w (.bvar i)))
      (fun i => term b e (w (.fvar i))) p := val_rewAux w b e p

@[local simp] private theorem val_subst {ξ : Type} {n m : ℕ} (b : Fin m → Z) (e : ξ → Z)
    (p : Semiformula ℒₛₑₜ ξ n) (v : Fin n → Semiterm ℒₛₑₜ ξ m) :
    val b e (p ⇜ v) ↔ val (fun i => term b e (v i)) e p := val_rew (Rew.subst v) b e p

private theorem val_emb {n : ℕ} (b : Fin n → Z) (e : ℕ → Z) (p : SetTheorySemisentence n) :
    val b e (Rewriting.emb p) ↔ val b Empty.elim p := by
  have h : (fun i : Empty => term b e ((Rew.emb : Rew ℒₛₑₜ Empty n ℕ n) (.fvar i))) =
      Empty.elim := funext fun x => nomatch x
  exact (val_rew Rew.emb b e p).trans (by rw [h]; rfl)

private theorem term_toEmpty {n : ℕ} (b : Fin n → Z) (e : ℕ → Z)
    (t : Semiterm ℒₛₑₜ ℕ n) (h : t.freeVariables = ∅) :
    term b Empty.elim (t.toEmpty h) = term b e t := by
  cases t with
  | bvar => rfl
  | fvar i => simp [Semiterm.freeVariables] at h
  | func f _ => exact f.elim

private theorem val_toEmpty {n : ℕ} (p : SetTheorySemiproposition n) (h : p.freeVariables = ∅)
    (b : Fin n → Z) (e : ℕ → Z) : val b Empty.elim (p.toEmpty h) ↔ val b e p := by
  induction p with
  | verum | falsum => rfl
  | rel r v | nrel r v => simp only [Semiformula.toEmpty, val, Function.comp_def, term_toEmpty b e]
  | and p q hp hq =>
    have hh := Finset.union_eq_empty.mp h
    exact and_congr (hp hh.1 b) (hq hh.2 b)
  | or p q hp hq =>
    have hh := Finset.union_eq_empty.mp h
    exact or_congr (hp hh.1 b) (hq hh.2 b)
  | all p ih => exact forall_congr' fun x => ih h (Fin.cons x b)
  | exs p ih => exact exists_congr fun x => ih h (Fin.cons x b)

private theorem val_close {ξ : Type} {n : ℕ} (p : Semiformula ℒₛₑₜ ξ n) (e : ξ → Z)
    (h : ∀ b, val b e p) : val Fin.elim0 e (∀¹* p) := by
  induction n with
  | zero => exact h _
  | succ n ih => exact ih (.all p) (fun b x => h (Fin.cons x b))

private theorem val_univCl (p : SetTheorySemiproposition 0)
    (h : ∀ e, val Fin.elim0 e p) : val Fin.elim0 Empty.elim p.univCl := by
  unfold Semiformula.univCl
  refine (val_toEmpty _ _ _ (fun _ => ∅)).2 ?_
  unfold Semiformula.univCl'
  apply val_close
  intro b
  apply (val_rew _ _ _ _).2
  have heq : (fun i : Fin 0 => term b (fun _ : ℕ => (∅ : Z))
      (Rew.fixitr 0 p.fvSup (.bvar i))) = Fin.elim0 := funext fun i => i.elim0
  rw [heq]
  exact h _

@[local simp] private theorem val_top {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z) :
    val b e ⊤ ↔ True := Iff.rfl

@[local simp] private theorem val_and {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p q : Semiformula ℒₛₑₜ ξ n) : val b e (p ⋏ q) ↔ val b e p ∧ val b e q := Iff.rfl

@[local simp] private theorem val_or {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p q : Semiformula ℒₛₑₜ ξ n) : val b e (p ⋎ q) ↔ val b e p ∨ val b e q := Iff.rfl

@[local simp] private theorem val_imp {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p q : Semiformula ℒₛₑₜ ξ n) : val b e (p 🡒 q) ↔ (val b e p → val b e q) := by
  classical
  change val b e (∼p ⋎ q) ↔ _
  rw [val_or, val_neg]
  tauto

@[local simp] private theorem val_iff {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p q : Semiformula ℒₛₑₜ ξ n) : val b e (p 🡘 q) ↔ (val b e p ↔ val b e q) := by
  simp [LogicalConnective.iff, iff_def]

@[local simp] private theorem val_all {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p : Semiformula ℒₛₑₜ ξ (n+1)) : val b e (∀¹ p) ↔ ∀ x, val (Fin.cons x b) e p := Iff.rfl

@[local simp] private theorem val_exs {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p : Semiformula ℒₛₑₜ ξ (n+1)) : val b e (∃¹ p) ↔ ∃ x, val (Fin.cons x b) e p := Iff.rfl

@[local simp] private theorem val_eq {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (t u : Semiterm ℒₛₑₜ ξ n) :
    val b e (Semiformula.Operator.Eq.eq.operator ![t,u]) ↔ term b e t = term b e u := Iff.rfl

@[local simp] private theorem val_mem {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (t u : Semiterm ℒₛₑₜ ξ n) :
    val b e (Semiformula.Operator.Mem.mem.operator ![t,u]) ↔ term b e t ∈ term b e u := Iff.rfl

@[local simp] private theorem val_ball {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (t : Semiterm ℒₛₑₜ ξ n) (p : Semiformula ℒₛₑₜ ξ (n+1)) :
    val b e (p.ballMem t) ↔ ∀ x ∈ term b e t, val (Fin.cons x b) e p := by
  simp [Semiformula.ballMem, ball, term_shift]

@[local simp] private theorem val_bexs {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (t : Semiterm ℒₛₑₜ ξ n) (p : Semiformula ℒₛₑₜ ξ (n+1)) :
    val b e (p.bexsMem t) ↔ ∃ x ∈ term b e t, val (Fin.cons x b) e p := by
  simp [Semiformula.bexsMem, bexs, term_shift]

@[local simp] private theorem val_unique {ξ : Type} {n : ℕ} (b : Fin n → Z) (e : ξ → Z)
    (p : Semiformula ℒₛₑₜ ξ (n+1)) :
    val b e (∃¹! p) ↔ ∃! x, val (Fin.cons x b) e p := by
  have hv {m : ℕ} (b' : Fin m → Z) (i : Fin m) (j : Fin n → Fin m) :
      (fun k => term b' e ((Matrix.vecCons (.bvar i) (fun l => .bvar (j l))) k)) =
        Fin.cons (b' i) (b' ∘ j) := by
    funext k
    refine Fin.cases rfl (fun l => ?_) k
    rw [Matrix.cons_val_succ, Fin.cons_succ]
    rfl
  simp only [Semiformula.existsUnique, val_exs, val_and, val_subst, val_all, val_imp, val_eq,
    BinderNotation.finSuccItr, hv, Fin.cons_zero, term_bvar, ExistsUnique]
  rfl

private def validSeq (Γ : Sequent ℒₛₑₜ) (e : ℕ → Z) : Prop :=
  ∃ p ∈ Γ, val Fin.elim0 e p

private theorem seq_add (Γ Δ : Sequent ℒₛₑₜ) (e : ℕ → Z) :
    validSeq (Γ + Δ) e ↔ validSeq Γ e ∨ validSeq Δ e := by
  simp only [validSeq, Multiset.mem_add]
  aesop

private theorem seq_atom (p : SetTheorySemiproposition 0) (e : ℕ → Z) :
    validSeq (Multiset.atom p) e ↔ val Fin.elim0 e p := by
  simp [validSeq, Multiset.atom]

private theorem seq_shift (Γ : Sequent ℒₛₑₜ) (e : ℕ → Z) (x : Z) :
    validSeq (Rewriting.shifts Γ) (x :>ₙ e) ↔ validSeq Γ e := by
  simp only [validSeq, Rewriting.shifts, Multiset.mem_map]
  have hv (p : SetTheorySemiproposition 0) :
      val Fin.elim0 (x :>ₙ e) (Rewriting.shift p) ↔ val Fin.elim0 e p :=
    (val_rew Rew.shift _ _ p).trans Iff.rfl
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, ht⟩
    exact ⟨p, hp, (hv p).1 ht⟩
  · rintro ⟨p, hp, ht⟩
    exact ⟨_, ⟨p, hp, rfl⟩, (hv p).2 ht⟩

private theorem derivation_sound {Γ : Sequent ℒₛₑₜ} (p : Derivation Γ) :
    ∀ e, validSeq Γ e := by
  classical
  induction p with
  | identity r v =>
    intro e
    rw [seq_add, seq_atom, seq_atom]
    exact em _
  | cut _ _ hp hq =>
    intro e
    specialize hp e
    specialize hq e
    rw [seq_add, seq_atom] at hp hq
    rw [seq_add]
    simp only [val_neg] at hq
    tauto
  | contraction _ h hp =>
    intro e
    obtain ⟨a, ha, hv⟩ := hp e
    exact ⟨a, h ha, hv⟩
  | verum => intro e; exact (seq_atom _ _).2 trivial
  | or _ hp =>
    intro e
    specialize hp e
    simp only [seq_add, seq_atom, val_or] at hp ⊢
    tauto
  | and _ _ hp hq =>
    intro e
    specialize hp e
    specialize hq e
    simp only [seq_add, seq_atom, val_and] at hp hq ⊢
    tauto
  | @all Γ φ _ hp =>
    intro e
    rw [seq_add, seq_atom, val_all]
    by_cases h : validSeq Γ e
    · exact Or.inl h
    · right
      intro x
      have hx := hp (x :>ₙ e)
      rw [seq_add, seq_atom, seq_shift] at hx
      have hh := (val_rew Rew.free Fin.elim0 (x :>ₙ e) φ).1 (hx.resolve_left h)
      have hb : (fun i : Fin 1 => term Fin.elim0 (x :>ₙ e) (Rew.free (.bvar i))) =
          Fin.cons x Fin.elim0 := by
        funext i
        rw [Subsingleton.elim i (0 : Fin 1)]
        rfl
      rw [hb] at hh
      exact hh
  | @exs Γ φ t _ hp =>
    intro e
    specialize hp e
    rw [seq_add, seq_atom, val_subst] at hp
    rw [seq_add, seq_atom, val_exs]
    refine hp.imp_right fun h => ⟨term Fin.elim0 e t, ?_⟩
    have he : (fun i : Fin 1 => term Fin.elim0 e ((t :> ![]) i)) =
        Fin.cons (term Fin.elim0 e t) Fin.elim0 := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      rfl
    rwa [he] at h

private theorem proof_sound {T : SetTheory} {p : SetTheorySentence}
    (hT : ∀ a ∈ T, val Fin.elim0 Empty.elim a) (hp : Provable T p) :
    val Fin.elim0 Empty.elim p := by
  rcases hp with ⟨⟨Γ, hΓ, d⟩⟩
  obtain ⟨q, hq, ht⟩ := derivation_sound d (fun _ => ∅)
  change q ∈ (Multiset.atom p + Γ.map (∼·)).map Rewriting.emb at hq
  obtain ⟨a, ha, rfl⟩ := Multiset.mem_map.mp hq
  have hv := (val_emb _ _ a).1 ht
  rcases Multiset.mem_add.mp ha with h | h
  · rwa [show a = p from Multiset.mem_singleton.mp h] at hv
  · obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.mp h
    exact ((val_neg _ _ _).1 hv (hT c (hΓ c hc))).elim

private theorem equality_sound {a : SetTheorySentence} (h : a ∈ 𝗘𝗤 ℒₛₑₜ) :
    val Fin.elim0 Empty.elim a := by
  change Theory.eqAxiom ℒₛₑₜ a at h
  cases h with
  | refl => exact fun x => rfl
  | symm =>
    simp only [Theory.Eq.symm, val_all, val_imp, val_eq, term_bvar]
    exact fun (_ _ : Z) (h : _ = _) => h.symm
  | trans =>
    simp only [Theory.Eq.trans, val_all, val_imp, val_eq, term_bvar]
    exact fun (x y z : Z) (h : x = y) (k : y = z) => h.trans k
  | funcExt f => exact f.elim
  | relExt r =>
    cases r <;>
      simp only [Theory.Eq.relExt, allClosure, val_all, val_imp, Matrix.conj,
        val_and, val_top, and_true, val_eq, term_bvar] <;>
      first
      | exact fun (x₃ x₂ x₁ x₀ : Z) (h : x₀ = x₂ ∧ x₁ = x₃)
            (k : x₀ = x₁) => h.1.symm.trans (k.trans h.2)
      | exact fun (x₃ x₂ x₁ x₀ : Z) (h : x₀ = x₂ ∧ x₁ = x₃)
            (k : x₀ ∈ x₁) => h.1 ▸ h.2 ▸ k

private theorem zf_sound {a : SetTheorySentence} (h : a ∈ 𝗭𝗙) :
    val Fin.elim0 Empty.elim a := by
  classical
  change ZermeloFraenkel a at h
  cases h with
  | axiom_of_equality _ h => exact equality_sound h
  | axiom_of_empty_set =>
    exact ⟨∅, fun x => ZFSet.notMem_empty x⟩
  | axiom_of_extentionality =>
    simp only [Axiom.extentionality, val_all, val_iff, val_eq, val_mem, term_bvar]
    exact fun (x y : Z) => @ZFSet.ext_iff x y
  | axiom_of_pairing =>
    simp only [Axiom.pairing, val_all, val_exs, val_iff, val_or, val_eq, val_mem, term_bvar]
    exact fun x y => ⟨{x,y}, fun _ => ZFSet.mem_pair⟩
  | axiom_of_union =>
    simp only [Axiom.union, val_all, val_exs, val_iff, val_bexs, val_mem, term_bvar]
    exact fun x => ⟨ZFSet.sUnion x, fun _ => ZFSet.mem_sUnion⟩
  | axiom_of_power_set =>
    simp only [Axiom.power, isSubsetOf, val_all, val_exs, val_iff, val_subst, val_ball,
      val_mem, term_bvar, Matrix.cons_val_zero, Matrix.cons_val_one]
    exact fun x => ⟨ZFSet.powerset x, fun _ => ZFSet.mem_powerset⟩
  | axiom_of_infinity =>
    simp only [Axiom.infinity, isEmpty, isSucc, val_all, val_exs, val_and, val_imp, val_iff,
      val_or, val_subst, val_ball, val_neg, val_eq, val_mem, term_bvar]
    refine ⟨ZFSet.omega, ?_, ?_⟩
    · intro e he
      have hx : e = ∅ := (ZFSet.eq_empty _).2 (fun w => he w)
      rw [hx]
      exact ZFSet.omega_zero
    · intro x hx y hy
      have he : y = insert x x := ZFSet.ext fun z => (hy z).trans ZFSet.mem_insert_iff.symm
      rw [he]
      exact ZFSet.omega_succ hx
  | axiom_of_foundation =>
    simp only [Axiom.foundation, isNonempty, val_all, val_exs, val_imp, val_subst,
      val_ball, val_bexs, val_neg, val_mem, term_bvar]
    intro x hx
    obtain ⟨y, hy, hd⟩ := ZFSet.regularity x (by rintro rfl; simpa using hx)
    exact ⟨y, hy, fun z hz hzy => ZFSet.notMem_empty z (hd ▸ ZFSet.mem_inter.2 ⟨hz,hzy⟩)⟩
  | axiom_of_separation φ =>
    unfold Axiom.separationSchema
    apply val_univCl
    intro e
    simp only [val_all, val_exs, val_iff, val_and, val_subst, val_mem, term_bvar]
    have hv {m : ℕ} (b : Fin m → Z) (j : Fin m) :
        (fun i : Fin 1 => term b e ((Matrix.vecCons (.bvar j) ![]) i)) = (fun _ => b j) := by
      funext i
      rw [Subsingleton.elim i (0 : Fin 1)]
      rfl
    simp only [hv]
    change ∀ x : Z, ∃ y : Z, ∀ z : Z, z ∈ y ↔ z ∈ x ∧ val (fun _ => z) e φ
    exact fun x => ⟨ZFSet.sep (fun z => val (fun _ => z) e φ) x, fun _ => ZFSet.mem_sep⟩
  | axiom_of_replacement φ =>
    unfold Axiom.replacementSchema
    apply val_univCl
    intro e
    simp only [val_imp, val_all, val_unique, val_subst, val_exs, val_iff, val_bexs,
      val_mem, term_bvar]
    have hv {m : ℕ} (b : Fin m → Z) (i j : Fin m) :
        (fun k : Fin 2 => term b e ((Matrix.vecCons (.bvar i) (Matrix.vecCons (.bvar j) ![])) k)) =
          ![b i,b j] := by
      funext k
      fin_cases k <;> rfl
    simp only [hv]
    let R : Z → Z → Prop := fun x y => val ![x,y] e φ
    change (∀ x, ∃! y, R x y) → ∀ X : Z, ∃ Y : Z, ∀ y : Z, y ∈ Y ↔ ∃ x ∈ X, R x y
    intro h X
    let f : X → Z := fun x => Classical.choose (h x.1)
    have hf (x : X) : R x.1 (f x) ∧ ∀ y, R x.1 y → y = f x := Classical.choose_spec (h x.1)
    refine ⟨ZFSet.range f, fun y => ZFSet.mem_range.trans ?_⟩
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨x.1, x.2, (hf x).1⟩
    · rintro ⟨x, hx, hxy⟩
      exact ⟨⟨x,hx⟩, ((hf ⟨x,hx⟩).2 y hxy).symm⟩

private theorem choice_sound : val Fin.elim0 Empty.elim Axiom.choice := by
  classical
  simp only [Axiom.choice, isNonempty, val_all, val_imp, val_and, val_bexs, val_ball,
    val_subst, val_exs, val_unique, val_eq, val_mem, term_bvar]
  change ∀ A : Z, ((∀ X ∈ A, ∃ x : Z, x ∈ X) ∧
    (∀ X ∈ A, ∀ Y ∈ A, (∃ z : Z, z ∈ X ∧ z ∈ Y) → X = Y)) →
      ∃ C : Z, ∀ X ∈ A, ∃! x : Z, x ∈ C ∧ x ∈ X
  intro A ⟨hne, hd⟩
  let f : A → Z := fun X => Classical.choose (hne X.1 X.2)
  have hf (X : A) : f X ∈ X.1 := Classical.choose_spec (hne X.1 X.2)
  refine ⟨ZFSet.range f, fun X hX => ⟨f ⟨X,hX⟩, ⟨ZFSet.mem_range_self _, hf ⟨X,hX⟩⟩, ?_⟩⟩
  rintro y ⟨hy, hyX⟩
  obtain ⟨Y, rfl⟩ := ZFSet.mem_range.mp hy
  congr 1
  exact Subtype.ext (hd Y.1 Y.2 X hX ⟨f Y, hf Y, hyX⟩)

private theorem zfc_sound {a : SetTheorySentence} (h : a ∈ 𝗭𝗙𝗖) :
    val Fin.elim0 Empty.elim a := by
  rcases h with h | h
  · exact zf_sound h
  · change a = Axiom.choice at h
    subst a
    exact choice_sound

end C14Soundness

open C14Soundness in
theorem OMA.solution : OMA.R_Constant14_c14_le_748_R3.H1 := by
  refine ⟨fun _ b p => val b Empty.elim p, ?_, ?_⟩
  · intro d e
    exact ⟨not_false, fun p => val_neg _ _ p, fun _ _ => Iff.rfl, fun _ => Iff.rfl,
      fun _ _ => Iff.rfl, fun _ _ => Iff.rfl⟩
  · intro a ha
    exact proof_sound (fun _ h => zfc_sound h) ha
