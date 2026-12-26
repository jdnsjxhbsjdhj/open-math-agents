import OMAReductions.R_Constant14_c14_upper_bound_R1
import Mathlib

/-!
Reduction Constant14.c14_upper_bound.R1.H2.R2

Direct ZFC decomposition of Glazer 230-state independence (eliminating the ZF / constructible
universe L detour and generalizing the machine state count to any n <= 230):

- H1: Proof-search compiler and internal ZFC reflection for some binary Turing machine M0 with
  n <= 230 states (covering Glazer K230 / K215, Chang ZF192, and Moraldo ZF173): external
  soundness via a head-relative recentered tape invariant I, together with a unary provability
  formula P satisfying HBL conditions (D1)-(D3), primitive recursive self-instantiation coding,
  and positive simulation B bot -> Constant14.halts M0 in ZFC.
- H2: Numeralwise pullback representability of any primitive recursive function f : Nat -> Nat
  against any unary set-theoretic formula P in ZFC.
- H3: Unique-witness negation commuting for von Neumann numeral graphs Constant14.numeral m
  modulo ZFC provable equivalence.
- H4: Internalized ZFC state-space weakening for Constant14.halts under unreachable-state
  padding from Fin k into Fin N (1 <= k <= N).

Inside main, we prove unconditionally in Lean 4 (with zero extra top-level definitions):
1. Step-by-step Turing-machine padding simulation from Fin n to Fin 230, establishing
   padMachine.IsHalting <-> M0.IsHalting.
2. Tape-recentering induction along Turing.Tape.nth showing M0.IsHalting -> Provable ZFC bot
   for both immediate-none and halting-state transitions.
3. Full one-sided Tait/Gentzen sequent calculus for FFL.FirstOrder.Derivation and Godel's
   Second Incompleteness Theorem directly over ZFC via numeralwise diagonalization.

-- Credit: @bigdegenenergy
-/

namespace OMA.R_Constant14_c14_upper_bound_R1_H2_R2

open FFL FFL.FirstOrder Turing BusyBeaver FFL.FirstOrder.SetTheory

/-- Proof-search compiler specification for an n-state binary Turing machine (n <= 230) over ZFC:
head-relative recentered tape safety invariant I witnessing external ZFC-inconsistency on halt,
paired with a unary provability formula P satisfying HBL (D1)-(D3), primitive recursive
self-instantiation coding, and internal positive proof-search simulation in ZFC. -/
def H1 : Prop :=
  ∃ n ≤ 230, ∃ _ : NeZero n, ∃ M₀ : BusyBeaver.Machine (Fin 2) (Fin n),
    (∃ I : ℕ → (ℤ → Fin 2) → Prop,
      I 0 (fun _ => 0) ∧
      (∀ (q : Fin n) w, I q.val w →
        let t := Constant14.transitionCode M₀ q (w 0)
        I t.1 (fun j => Function.update w 0 (Fin.ofNat 2 t.2.1) (j + (t.2.2 : ℤ) - 1))) ∧
      (∀ w, I n w → FFL.Entailment.Provable 𝗭𝗙𝗖 ⊥)) ∧
    ∃ (code : SetTheorySentence → ℕ) (idx : SetTheorySemisentence 1 → ℕ)
      (f : ℕ → ℕ) (P : SetTheorySemisentence 1),
      Primrec f ∧
      (∀ Q, code (∃¹ (Constant14.numeral (idx Q) ⋏ Q)) = f (idx Q)) ∧
      (let B := fun a => ∃¹ (Constant14.numeral (code a) ⋏ P)
       (∀ a, FFL.Entailment.Provable 𝗭𝗙𝗖 a → FFL.Entailment.Provable 𝗭𝗙𝗖 (B a)) ∧
       (∀ a b, FFL.Entailment.Provable 𝗭𝗙𝗖 (B (a 🡒 b) 🡒 (B a 🡒 B b))) ∧
       (∀ a, FFL.Entailment.Provable 𝗭𝗙𝗖 (B a 🡒 B (B a))) ∧
       FFL.Entailment.Provable 𝗭𝗙𝗖 (B ⊥ 🡒 Constant14.halts M₀))

/-- Numeralwise pullback representability in ZFC: any unary set-theoretic formula P can be pulled
back along any primitive recursive function f : Nat -> Nat on standard numerals. -/
def H2 : Prop :=
  ∀ f : ℕ → ℕ, Primrec f → ∀ P : SetTheorySemisentence 1,
    ∃ Q : SetTheorySemisentence 1, ∀ m : ℕ,
      FFL.Entailment.Provable 𝗭𝗙𝗖
        ((∃¹ (Constant14.numeral m ⋏ Q)) 🡘 (∃¹ (Constant14.numeral (f m) ⋏ P)))

/-- Unique-witness negation commuting for von Neumann numeral graphs in ZFC: because
Constant14.numeral m names a unique set, negating the predicate commutes with existential
instantiation at numeral m modulo ZFC provable equivalence. -/
def H3 : Prop :=
  ∀ (m : ℕ) (Q : SetTheorySemisentence 1) (A : SetTheorySentence),
    FFL.Entailment.Provable 𝗭𝗙𝗖 ((∃¹ (Constant14.numeral m ⋏ Q)) 🡘 A) →
    FFL.Entailment.Provable 𝗭𝗙𝗖 ((∃¹ (Constant14.numeral m ⋏ ∼Q)) 🡘 ∼A)

/-- Internalized ZFC state-space weakening for Constant14.halts under unreachable-state padding
from Fin k into Fin N (1 <= k <= N). -/
def H4 : Prop :=
  ∀ (k N : ℕ) [NeZero k] [NeZero N] (hk : k ≤ N)
    (M₀ : BusyBeaver.Machine (Fin 2) (Fin k)),
    FFL.Entailment.Provable 𝗭𝗙𝗖
      (Constant14.halts M₀ 🡒
        Constant14.halts (fun (q : Fin N) (s : Fin 2) =>
          if h : q.val < k then
            (M₀ ⟨q.val, h⟩ s).map (fun p => (p.1.map (Fin.castLE hk), p.2))
          else none))

section Helpers

/- Part 1: External Turing Machine Padding and Head-Relative Tape Invariant -/

private lemma padMachine_isHalting_iff {k N : ℕ} [NeZero k] [NeZero N] (hk : k ≤ N)
    (M₀ : BusyBeaver.Machine (Fin 2) (Fin k)) :
    (BusyBeaver.Machine.IsHalting
      (fun (q : Fin N) (s : Fin 2) =>
        if h : q.val < k then
          (M₀ ⟨q.val, h⟩ s).map (fun p => (p.1.map (Fin.castLE hk), p.2))
        else none)) ↔ M₀.IsHalting := by
  let padM : BusyBeaver.Machine (Fin 2) (Fin N) :=
    fun q s =>
      if h : q.val < k then
        (M₀ ⟨q.val, h⟩ s).map (fun p => (p.1.map (Fin.castLE hk), p.2))
      else none
  let padC : BusyBeaver.Cfg (Fin 2) (Fin k) → BusyBeaver.Cfg (Fin 2) (Fin N) :=
    fun c => ⟨c.q.map (Fin.castLE hk), c.tape⟩
  have hinit : (BusyBeaver.Machine.init ([] : List (Fin 2)) : BusyBeaver.Cfg (Fin 2) (Fin N)) =
      padC (BusyBeaver.Machine.init ([] : List (Fin 2))) := by
    simp only [BusyBeaver.Machine.init, padC, Option.map_some, BusyBeaver.Cfg.mk.injEq,
      Option.some.injEq, and_true]
    apply Fin.ext
    change (0 % N) = (0 % k)
    rw [Nat.zero_mod, Nat.zero_mod]
  have hstep : ∀ c : BusyBeaver.Cfg (Fin 2) (Fin k),
      padM.step (padC c) = (M₀.step c).map padC := by
    rintro ⟨_ | q, T⟩
    · rfl
    · simp only [padC, Option.map_some, BusyBeaver.Machine.step, padM]
      have hlt : (Fin.castLE hk q).val < k := q.isLt
      have hq_eq : (⟨(Fin.castLE hk q).val, hlt⟩ : Fin k) = q := Fin.ext rfl
      rw [dif_pos hlt, hq_eq]
      rcases M₀ q T.1 with _ | ⟨q', sym, dir⟩ <;> rfl
  have hmulti : ∀ (c : BusyBeaver.Cfg (Fin 2) (Fin k)) (m : ℕ),
      padM.multiStep (padC c) m = (M₀.multiStep c m).map padC := by
    intro c m
    induction m with
    | zero => rfl
    | succ m ih =>
      rw [BusyBeaver.Machine.multiStep_succ, BusyBeaver.Machine.multiStep_succ, ih]
      rcases M₀.multiStep c m with _ | c'
      · rfl
      · simp only [Option.map_some, Option.bind_some]
        exact hstep c'
  change padM.IsHalting ↔ M₀.IsHalting
  rw [BusyBeaver.Machine.isHalting_iff_exists_haltsAt,
    BusyBeaver.Machine.isHalting_iff_exists_haltsAt]
  refine exists_congr fun m => ?_
  simp only [BusyBeaver.Machine.HaltsAfter, hinit, hmulti, Option.map_eq_none_iff]

private lemma blank_tape_nth :
    (Tape.mk₁ ([] : List (Fin 2))).nth = fun _ : ℤ => (0 : Fin 2) := by
  funext j
  rcases j with (_ | m) | m
  · rfl
  · rfl
  · rfl

private lemma write_move_nth (T : Tape (Fin 2)) (sym : Fin 2) (dir : Dir) :
    ((T.write sym).move dir).nth =
      fun j : ℤ =>
        Function.update T.nth 0 (Fin.ofNat 2 sym.val)
          (j + (Constant14.directionCode (some dir) : ℤ) - 1) := by
  have hsym : Fin.ofNat 2 sym.val = sym := Fin.ext (Nat.mod_eq_of_lt sym.isLt)
  rw [hsym]
  funext j
  cases dir with
  | left =>
    have hd : (Constant14.directionCode (some Dir.left) : ℤ) = 0 := rfl
    rw [hd, Tape.move_left_nth, Tape.write_nth]
    have hj : j + 0 - 1 = j - 1 := by omega
    rw [hj, Function.update_apply]
  | right =>
    have hd : (Constant14.directionCode (some Dir.right) : ℤ) = 2 := rfl
    rw [hd, Tape.move_right_nth, Tape.write_nth]
    have hj : j + 2 - 1 = j + 1 := by omega
    rw [hj, Function.update_apply]

private lemma halting_implies_bot {n : ℕ} [NeZero n]
    (M₀ : BusyBeaver.Machine (Fin 2) (Fin n))
    (I : ℕ → (ℤ → Fin 2) → Prop)
    (hI_init : I 0 (fun _ => 0))
    (hI_step : ∀ (q : Fin n) w, I q.val w →
      let t := Constant14.transitionCode M₀ q (w 0)
      I t.1 (fun j => Function.update w 0 (Fin.ofNat 2 t.2.1) (j + (t.2.2 : ℤ) - 1)))
    (hI_halt : ∀ w, I n w → FFL.Entailment.Provable 𝗭𝗙𝗖 ⊥)
    (hHalt : M₀.IsHalting) :
    FFL.Entailment.Provable 𝗭𝗙𝗖 ⊥ := by
  have hinv : ∀ (m : ℕ) (c : BusyBeaver.Cfg (Fin 2) (Fin n)),
      M₀.multiStep (BusyBeaver.Machine.init []) m = some c →
      I (Constant14.stateCode c.q) c.tape.nth := by
    intro m
    induction m with
    | zero =>
      intro c hc
      simp only [BusyBeaver.Machine.multiStep_zero, Option.some.injEq] at hc
      subst hc
      have hq0 : Constant14.stateCode (some (default : Fin n)) = 0 := Nat.zero_mod n
      rw [BusyBeaver.Machine.init, hq0, blank_tape_nth]
      exact hI_init
    | succ m ih =>
      intro c' hc'
      rw [BusyBeaver.Machine.multiStep_succ] at hc'
      rcases hm : M₀.multiStep (BusyBeaver.Machine.init []) m with _ | ⟨_ | q, T⟩
      · rw [hm] at hc'; simp at hc'
      · rw [hm] at hc'; simp [BusyBeaver.Machine.step] at hc'
      · rw [hm, Option.bind_some] at hc'
        have ihq : I q.val T.nth := ih ⟨some q, T⟩ hm
        have hadv := hI_step q T.nth ihq
        simp only [BusyBeaver.Machine.step] at hc'
        rcases hMq : M₀ q T.1 with _ | ⟨q'_opt, sym, dir⟩
        · rw [hMq] at hc'; simp at hc'
        · rw [hMq, Option.map_some, Option.some.injEq] at hc'
          subst hc'
          have hT0 : T.nth 0 = T.1 := rfl
          dsimp only at hadv
          rw [hT0] at hadv
          unfold Constant14.transitionCode at hadv
          rw [hMq] at hadv
          dsimp only at hadv
          rwa [write_move_nth T sym dir]
  have hnone : ∀ m : ℕ,
      M₀.multiStep (BusyBeaver.Machine.init []) m = none →
      FFL.Entailment.Provable 𝗭𝗙𝗖 ⊥ := by
    intro m
    induction m with
    | zero =>
      intro h0
      simp [BusyBeaver.Machine.multiStep_zero] at h0
    | succ m ih =>
      intro hsucc
      rcases hm : M₀.multiStep (BusyBeaver.Machine.init []) m with _ | ⟨_ | q, T⟩
      · exact ih hm
      · exact hI_halt T.nth (hinv m ⟨none, T⟩ hm)
      · rw [BusyBeaver.Machine.multiStep_succ, hm, Option.bind_some] at hsucc
        have ihq : I q.val T.nth := hinv m ⟨some q, T⟩ hm
        have hadv := hI_step q T.nth ihq
        simp only [BusyBeaver.Machine.step] at hsucc
        rcases hMq : M₀ q T.1 with _ | ⟨q'_opt, stmt⟩
        · have hT0 : T.nth 0 = T.1 := rfl
          dsimp only at hadv
          rw [hT0] at hadv
          unfold Constant14.transitionCode at hadv
          rw [hMq] at hadv
          dsimp only at hadv
          exact hI_halt _ hadv
        · rw [hMq] at hsucc; simp at hsucc
  obtain ⟨k, hk⟩ := (BusyBeaver.Machine.isHalting_iff_exists_haltsAt M₀).mp hHalt
  exact hnone (k + 1) hk

/- Part 2: One-Sided Tait/Gentzen Sequent Calculus and Godel Second Incompleteness -/

private lemma neg_neg_sf {L : FFL.FirstOrder.Language} {ξ : Type*} :
    ∀ {n : ℕ} (φ : Semiformula L ξ n), ∼(∼φ) = φ
  | _, .verum => rfl
  | _, .falsum => rfl
  | _, .rel _ _ => rfl
  | _, .nrel _ _ => rfl
  | _, .and φ ψ => by
    change Semiformula.and (∼(∼φ)) (∼(∼ψ)) = Semiformula.and φ ψ
    rw [neg_neg_sf φ, neg_neg_sf ψ]
  | _, .or φ ψ => by
    change Semiformula.or (∼(∼φ)) (∼(∼ψ)) = Semiformula.or φ ψ
    rw [neg_neg_sf φ, neg_neg_sf ψ]
  | _, .all φ => by
    change Semiformula.all (∼(∼φ)) = Semiformula.all φ
    rw [neg_neg_sf φ]
  | _, .exs φ => by
    change Semiformula.exs (∼(∼φ)) = Semiformula.exs φ
    rw [neg_neg_sf φ]

private lemma rew_func {L : FFL.FirstOrder.Language} {ξ₁ ξ₂ : Type*} {n₁ n₂ k : ℕ}
    (ω : Rew L ξ₁ n₁ ξ₂ n₂) (f : L.Func k) (v : Fin k → Semiterm L ξ₁ n₁) :
    ω (Semiterm.func f v) = Semiterm.func f (fun i => ω (v i)) :=
  ω.func'' f v

private lemma rewAux_comp {L : FFL.FirstOrder.Language} {n₁ n₂ n₃ : ℕ}
    (ω₂ : SyntacticRew L n₂ n₃) (ω₁ : SyntacticRew L n₁ n₂)
    (φ : Semiproposition L n₁) :
    Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ) =
      Semiformula.rewAux (ω₂.comp ω₁) φ := by
  have hq : ∀ {m₁ m₂ m₃ : ℕ} (τ₂ : SyntacticRew L m₂ m₃) (τ₁ : SyntacticRew L m₁ m₂),
      τ₂.q.comp τ₁.q = (τ₂.comp τ₁).q := by
    intro m₁ m₂ m₃ τ₂ τ₁
    have hterm : ∀ t : Semiterm L ℕ (m₁ + 1),
        (τ₂.q.comp τ₁.q) t = (τ₂.comp τ₁).q t := by
      have hbshift : ∀ {k₁ k₂ : ℕ} (σ : SyntacticRew L k₁ k₂) (s : Semiterm L ℕ k₁),
          σ.q (Rew.bShift s) = Rew.bShift (σ s) := by
        intro k₁ k₂ σ s
        induction s with
        | bvar x => rfl
        | fvar x => rfl
        | func f v ih =>
          rw [rew_func Rew.bShift, rew_func σ.q, rew_func σ, rew_func Rew.bShift]
          congr 1; funext i; exact ih i
      intro t
      induction t with
      | bvar x =>
        cases x using Fin.cases with
        | zero => rfl
        | succ i =>
          change τ₂.q (Rew.bShift (τ₁ (Semiterm.bvar i))) = Rew.bShift (τ₂ (τ₁ (Semiterm.bvar i)))
          exact hbshift τ₂ (τ₁ (Semiterm.bvar i))
      | fvar x =>
        change τ₂.q (Rew.bShift (τ₁ (Semiterm.fvar x))) = Rew.bShift (τ₂ (τ₁ (Semiterm.fvar x)))
        exact hbshift τ₂ (τ₁ (Semiterm.fvar x))
      | func f v ih =>
        rw [rew_func (τ₂.q.comp τ₁.q), rew_func (τ₂.comp τ₁).q]
        congr 1; funext i; exact ih i
    exact DFunLike.coe_injective (funext hterm)
  induction φ generalizing n₂ n₃ with
  | verum => rfl
  | falsum => rfl
  | rel r v => rfl
  | nrel r v => rfl
  | and φ₁ φ₂ ih₁ ih₂ =>
    change Semiformula.and (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₁))
        (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₂)) =
      Semiformula.and (Semiformula.rewAux (ω₂.comp ω₁) φ₁) (Semiformula.rewAux (ω₂.comp ω₁) φ₂)
    rw [ih₁, ih₂]
  | or φ₁ φ₂ ih₁ ih₂ =>
    change Semiformula.or (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₁))
        (Semiformula.rewAux ω₂ (Semiformula.rewAux ω₁ φ₂)) =
      Semiformula.or (Semiformula.rewAux (ω₂.comp ω₁) φ₁) (Semiformula.rewAux (ω₂.comp ω₁) φ₂)
    rw [ih₁, ih₂]
  | all φ ih =>
    change Semiformula.all (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ)) =
      Semiformula.all (Semiformula.rewAux (ω₂.comp ω₁).q φ)
    rw [ih, hq]
  | exs φ ih =>
    change Semiformula.exs (Semiformula.rewAux ω₂.q (Semiformula.rewAux ω₁.q φ)) =
      Semiformula.exs (Semiformula.rewAux (ω₂.comp ω₁).q φ)
    rw [ih, hq]

private lemma subst_zero_shift_q_eq_free {L : FFL.FirstOrder.Language} (φ : Semiproposition L 1) :
    (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ φ)) = φ.free := by
  have heq :
      (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)).comp
        (Rew.shift (L := L) (n := 0)).q =
      Rew.free (L := L) (n := 0) := by
    apply DFunLike.coe_injective
    funext t
    induction t with
    | bvar x =>
      fin_cases x
      rfl
    | fvar m => rfl
    | func f v ih =>
      rw [rew_func ((Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)).comp
        (Rew.shift (L := L) (n := 0)).q), rew_func (Rew.free (L := L) (n := 0))]
      congr 1; funext i; exact ih i
  change Semiformula.rewAux _ (Semiformula.rewAux _ φ) = Semiformula.rewAux _ φ
  rw [rewAux_comp, heq]

private lemma neg_em {L : FFL.FirstOrder.Language} (φ : Proposition L) :
    Nonempty (Derivation ⦃φ, ∼φ⦄) := by
  let fSize : {n : ℕ} → Semiproposition L n → ℕ :=
    fun {n} ψ =>
      @Semiformula.rec L ℕ (fun _ _ => ℕ)
        0 0 (fun _ _ => 0) (fun _ _ => 0)
        (fun _ _ a b => a + b + 1) (fun _ _ a b => a + b + 1)
        (fun _ a => a + 1) (fun _ a => a + 1) n ψ
  have fSize_rewAux : ∀ {n₁ n₂ : ℕ} (ω : SyntacticRew L n₁ n₂) (ψ : Semiproposition L n₁),
      fSize (Semiformula.rewAux ω ψ) = fSize ψ := by
    intro n₁ n₂ ω ψ
    induction ψ generalizing n₂ with
    | verum => rfl
    | falsum => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (Semiformula.rewAux ω ψ₁) + fSize (Semiformula.rewAux ω ψ₂) + 1 =
        fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (Semiformula.rewAux ω ψ₁) + fSize (Semiformula.rewAux ω ψ₂) + 1 =
        fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | all ψ₁ ih =>
      change fSize (Semiformula.rewAux ω.q ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
    | exs ψ₁ ih =>
      change fSize (Semiformula.rewAux ω.q ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
  have fSize_neg : ∀ {n : ℕ} (ψ : Semiproposition L n), fSize (∼ψ) = fSize ψ := by
    intro n ψ
    induction ψ with
    | verum => rfl
    | falsum => rfl
    | rel _ _ => rfl
    | nrel _ _ => rfl
    | and ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (∼ψ₁) + fSize (∼ψ₂) + 1 = fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | or ψ₁ ψ₂ ih₁ ih₂ =>
      change fSize (∼ψ₁) + fSize (∼ψ₂) + 1 = fSize ψ₁ + fSize ψ₂ + 1
      rw [ih₁, ih₂]
    | all ψ₁ ih =>
      change fSize (∼ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
    | exs ψ₁ ih =>
      change fSize (∼ψ₁) + 1 = fSize ψ₁ + 1
      rw [ih]
  have aux : ∀ (k : ℕ) (ψ : Proposition L), fSize ψ ≤ k → Nonempty (Derivation ⦃ψ, ∼ψ⦄) := by
    intro k
    induction k with
    | zero =>
      intro ψ h
      cases ψ with
      | verum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inl hx)⟩
      | falsum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inr hx)⟩
      | rel r v => exact ⟨Derivation.identity r v⟩
      | nrel r v =>
        exact ⟨Derivation.contraction (Derivation.identity r v) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | and ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ 0 at h; omega
      | or ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ 0 at h; omega
      | all ψ₁ =>
        change fSize ψ₁ + 1 ≤ 0 at h; omega
      | exs ψ₁ =>
        change fSize ψ₁ + 1 ≤ 0 at h; omega
    | succ k ih =>
      intro ψ h
      cases ψ with
      | verum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inl hx)⟩
      | falsum =>
        exact ⟨Derivation.contraction Derivation.verum (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact Or.inr hx)⟩
      | rel r v => exact ⟨Derivation.identity r v⟩
      | nrel r v =>
        exact ⟨Derivation.contraction (Derivation.identity r v) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | and ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ k + 1 at h
        obtain ⟨d1⟩ := ih ψ₁ (by omega)
        obtain ⟨d2⟩ := ih ψ₂ (by omega)
        have dφ : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₁⦄) :=
          Derivation.contraction d1 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inl rfl))
        have dψ : Derivation (⦃∼ψ₁, ∼ψ₂⦄ + ⦃ψ₂⦄) :=
          Derivation.contraction d2 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inr rfl
            · exact Or.inl (Or.inr rfl))
        have dand : Derivation (⦃ψ₁ ⋏ ψ₂⦄ + ⦃∼ψ₁, ∼ψ₂⦄) :=
          Derivation.contraction (Derivation.and dφ dψ) (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact ⟨Derivation.or dand⟩
      | or ψ₁ ψ₂ =>
        change fSize ψ₁ + fSize ψ₂ + 1 ≤ k + 1 at h
        obtain ⟨d1⟩ := ih ψ₁ (by omega)
        obtain ⟨d2⟩ := ih ψ₂ (by omega)
        have dφ : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₁⦄) :=
          Derivation.contraction d1 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr rfl)
        have dψ : Derivation (⦃ψ₁, ψ₂⦄ + ⦃∼ψ₂⦄) :=
          Derivation.contraction d2 (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with rfl | rfl
            · exact Or.inl (Or.inr rfl)
            · exact Or.inr rfl)
        have dand : Derivation (⦃∼ψ₁ ⋏ ∼ψ₂⦄ + ⦃ψ₁, ψ₂⦄) :=
          Derivation.contraction (Derivation.and dφ dψ) (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            rcases hx with (rfl | rfl) | rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr rfl)
            · exact Or.inl rfl)
        exact ⟨Derivation.contraction (Derivation.or dand) (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | all ψ₁ =>
        change fSize ψ₁ + 1 ≤ k + 1 at h
        have hψ : fSize ψ₁.free ≤ k := by
          have hsz : fSize ψ₁.free = fSize ψ₁ := fSize_rewAux _ ψ₁
          omega
        obtain ⟨d0⟩ := ih ψ₁.free hψ
        have hneg_eq :
            Rewriting.subst (Rew.shift.q ▹ ∼ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) =
              ∼ψ₁.free := by
          have h1 : (Rew.shift.q ▹ ∼ψ₁) = ∼(Rew.shift.q ▹ ψ₁) :=
            (Rewriting.app Rew.shift.q).map_neg' ψ₁
          rw [h1]
          have h2 :
              (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹ ∼(Rew.shift.q ▹ ψ₁)) =
              ∼(Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹ (Rew.shift.q ▹ ψ₁)) :=
            (Rewriting.app (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0))).map_neg' _
          change (Rew.subst (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) ▹
            ∼(Rew.shift.q ▹ ψ₁)) = _
          rw [h2, subst_zero_shift_q_eq_free]
        have d1 : Derivation (⦃ψ₁.free⦄ +
            ⦃Rewriting.subst (Rew.shift.q ▹ ∼ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)⦄) := by
          rw [hneg_eq]; exact d0
        have dexs : Derivation (⦃ψ₁.free⦄ + ⦃∃¹ (Rew.shift.q ▹ ∼ψ₁)⦄) :=
          Derivation.exs (t := Semiterm.fvar 0) d1
        have hsh : (⦃∃¹ (∼ψ₁)⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ∼ψ₁)⦄ := by
          change Multiset.map Rewriting.shift {∃¹ (∼ψ₁)} = {∃¹ (Rew.shift.q ▹ ∼ψ₁)}
          simp [Rewriting.app_exs]
        have d2 : Derivation ((⦃∃¹ (∼ψ₁)⦄ : Sequent L)⁺ + ⦃ψ₁.free⦄) := by
          rw [hsh]
          exact Derivation.contraction dexs (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            exact hx.symm)
        have dall : Derivation (⦃∃¹ (∼ψ₁)⦄ + ⦃∀¹ ψ₁⦄) := Derivation.all d2
        exact ⟨Derivation.contraction dall (by
          intro x hx
          simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
          exact hx.symm)⟩
      | exs ψ₁ =>
        change fSize ψ₁ + 1 ≤ k + 1 at h
        have hψ : fSize (∼ψ₁).free ≤ k := by
          have hsz : fSize (∼ψ₁).free = fSize (∼ψ₁) := fSize_rewAux _ (∼ψ₁)
          have hnsz : fSize (∼ψ₁) = fSize ψ₁ := fSize_neg ψ₁
          omega
        obtain ⟨d0⟩ := ih (∼ψ₁).free hψ
        have hpos_eq :
            Rewriting.subst (Rew.shift.q ▹ ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0) =
              ∼(∼ψ₁).free := by
          have hfree_neg : (∼ψ₁).free = ∼(ψ₁.free) := (Rewriting.app Rew.free).map_neg' ψ₁
          rw [hfree_neg, neg_neg_sf]
          exact subst_zero_shift_q_eq_free ψ₁
        have d1 : Derivation (⦃(∼ψ₁).free⦄ +
            ⦃Rewriting.subst (Rew.shift.q ▹ ψ₁) (![Semiterm.fvar 0] : Fin 1 → Semiterm L ℕ 0)⦄) := by
          rw [hpos_eq]; exact d0
        have dexs : Derivation (⦃(∼ψ₁).free⦄ + ⦃∃¹ (Rew.shift.q ▹ ψ₁)⦄) :=
          Derivation.exs (t := Semiterm.fvar 0) d1
        have hsh : (⦃∃¹ ψ₁⦄ : Sequent L)⁺ = ⦃∃¹ (Rew.shift.q ▹ ψ₁)⦄ := by
          change Multiset.map Rewriting.shift {∃¹ ψ₁} = {∃¹ (Rew.shift.q ▹ ψ₁)}
          simp [Rewriting.app_exs]
        have d2 : Derivation ((⦃∃¹ ψ₁⦄ : Sequent L)⁺ + ⦃(∼ψ₁).free⦄) := by
          rw [hsh]
          exact Derivation.contraction dexs (by
            intro x hx
            simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
            exact hx.symm)
        exact ⟨Derivation.all d2⟩
  exact aux (fSize φ) φ le_rfl

private lemma deriv_or_inv {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋎ ψ⦄)) : Nonempty (Derivation (Γ + ⦃φ, ψ⦄)) := by
  obtain ⟨emφ⟩ := neg_em φ
  obtain ⟨emψ⟩ := neg_em ψ
  have dφ : Derivation (⦃φ, ψ⦄ + ⦃∼φ⦄) :=
    Derivation.contraction emφ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr rfl)
  have dψ : Derivation (⦃φ, ψ⦄ + ⦃∼ψ⦄) :=
    Derivation.contraction emψ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  exact ⟨Derivation.cut d (Derivation.and dφ dψ)⟩

private lemma deriv_and_left {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋏ ψ⦄)) : Nonempty (Derivation (Γ + ⦃φ⦄)) := by
  obtain ⟨emφ⟩ := neg_em φ
  have d1 : Derivation (⦃φ⦄ + ⦃∼φ, ∼ψ⦄) :=
    Derivation.contraction emφ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl))
  exact ⟨Derivation.cut d (Derivation.or d1)⟩

private lemma deriv_and_right {L : FFL.FirstOrder.Language} {Γ : Sequent L} {φ ψ : Proposition L}
    (d : Derivation (Γ + ⦃φ ⋏ ψ⦄)) : Nonempty (Derivation (Γ + ⦃ψ⦄)) := by
  obtain ⟨emψ⟩ := neg_em ψ
  have d1 : Derivation (⦃ψ⦄ + ⦃∼φ, ∼ψ⦄) :=
    Derivation.contraction emψ (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inr rfl))
  exact ⟨Derivation.cut d (Derivation.or d1)⟩

private lemma emb_neg (φ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (∼φ) : Proposition ℒₛₑₜ) = ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_neg' φ

private lemma emb_and (φ ψ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (φ ⋏ ψ) : Proposition ℒₛₑₜ) =
      (Rewriting.emb φ : Proposition ℒₛₑₜ) ⋏ (Rewriting.emb ψ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_and' φ ψ

private lemma emb_imp (φ ψ : Sentence ℒₛₑₜ) :
    (Rewriting.emb (φ 🡒 ψ) : Proposition ℒₛₑₜ) =
      ∼(Rewriting.emb φ : Proposition ℒₛₑₜ) ⋎ (Rewriting.emb ψ : Proposition ℒₛₑₜ) :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_imply' φ ψ

private lemma emb_bot :
    (Rewriting.emb (⊥ : Sentence ℒₛₑₜ) : Proposition ℒₛₑₜ) = ⊥ :=
  (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ).map_bot'

private lemma pullback_of_deriv {T : Theory ℒₛₑₜ} {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (hA : ∀ ψ ∈ A, ψ ∈ T)
    (d : Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) + ⦃Rewriting.emb σ⦄)) :
    Entailment.Provable T σ := by
  refine ⟨⟨A, hA, ?_⟩⟩
  change Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb)
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq]
  exact Derivation.contraction d (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)

private lemma deriv_of_raw {σ : Sentence ℒₛₑₜ} {A : Multiset (Sentence ℒₛₑₜ)}
    (d : OneSidedLK.Pullback Derivation Rewriting.emb (⦃σ⦄ + ∼A)) :
    Nonempty (Derivation ((∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) +
      ⦃Rewriting.emb σ⦄)) := by
  have d' : Derivation ((⦃σ⦄ + ∼A).map Rewriting.emb) := d
  have heq : (⦃σ⦄ + ∼A).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      ⦃Rewriting.emb σ⦄ + (∼A).map Rewriting.emb := by
    simp [Multiset.atom]
  rw [heq] at d'
  exact ⟨Derivation.contraction d' (by
    intro x hx
    simp only [Multiset.mem_add] at hx ⊢
    exact hx.symm)⟩

private lemma neg_ax_add (A B : Multiset (Sentence ℒₛₑₜ)) :
    (∼(A + B)).map (Rewriting.emb : Sentence ℒₛₑₜ →ˡᶜ Proposition ℒₛₑₜ) =
      (∼A).map Rewriting.emb + (∼B).map Rewriting.emb := by
  change ((A + B).map (∼·)).map Rewriting.emb =
    (A.map (∼·)).map Rewriting.emb + (B.map (∼·)).map Rewriting.emb
  rw [Multiset.map_add, Multiset.map_add]

private lemma provable_cut_bot {T : Theory ℒₛₑₜ} {φ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T φ) (h₂ : Entailment.Provable T (∼φ)) :
    Entailment.Provable T ⊥ := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁⟩ := deriv_of_raw d₁_raw
  obtain ⟨d₂⟩ := deriv_of_raw d₂_raw
  rw [emb_neg] at d₂
  have dcut : Derivation ((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) :=
    Derivation.cut d₁ d₂
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro ψ hψ
    rcases Multiset.mem_add.mp hψ with h | h
    · exact hA₁ ψ h
    · exact hA₂ ψ h
  · rw [neg_ax_add]
    exact Derivation.contraction dcut (by
      intro x hx
      exact Multiset.mem_add.mpr (Or.inl hx))

private lemma provable_mp {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (himp : Entailment.Provable T (φ 🡒 ψ)) (hφ : Entailment.Provable T φ) :
    Entailment.Provable T ψ := by
  rcases himp with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases hφ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₁0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  have d₁' : Derivation (((∼A₁).map Rewriting.emb + ⦃Rewriting.emb ψ⦄) + ⦃∼(Rewriting.emb φ)⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl))
  obtain ⟨d₂⟩ := deriv_of_raw d₂_raw
  have dcut := Derivation.cut d₂ d₁'
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro χ hχ
    rcases Multiset.mem_add.mp hχ with h | h
    · exact hA₁ χ h
    · exact hA₂ χ h
  · rw [neg_ax_add]
    exact Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h2 | (h1 | rfl)
      · exact Or.inl (Or.inr h2)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr rfl)

private lemma provable_iff_mp {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡘 ψ)) : Entailment.Provable T (φ 🡒 ψ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d⟩ := deriv_of_raw d_raw
  rw [LogicalConnective.iff, emb_and] at d
  obtain ⟨dl⟩ := deriv_and_left d
  exact pullback_of_deriv hA dl

private lemma provable_iff_mpr {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡘 ψ)) : Entailment.Provable T (ψ 🡒 φ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d⟩ := deriv_of_raw d_raw
  rw [LogicalConnective.iff, emb_and] at d
  obtain ⟨dr⟩ := deriv_and_right d
  exact pullback_of_deriv hA dr

private lemma provable_imp_trans {T : Theory ℒₛₑₜ} {φ ψ χ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T (φ 🡒 ψ)) (h₂ : Entailment.Provable T (ψ 🡒 χ)) :
    Entailment.Provable T (φ 🡒 χ) := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₁0
  obtain ⟨d₂0⟩ := deriv_of_raw d₂_raw
  have d₂ : Derivation ((∼A₂).map Rewriting.emb + ⦃∼(Rewriting.emb ψ) ⋎ Rewriting.emb χ⦄) := by
    rwa [emb_imp] at d₂0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  obtain ⟨d₂_inv⟩ := deriv_or_inv d₂
  have d₁' : Derivation (((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) + ⦃Rewriting.emb ψ⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  have d₂' : Derivation (((∼A₂).map Rewriting.emb + ⦃Rewriting.emb χ⦄) + ⦃∼(Rewriting.emb ψ)⦄) :=
    Derivation.contraction d₂_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inr rfl
      · exact Or.inl (Or.inr rfl))
  have dcut := Derivation.cut d₁' d₂'
  have dor : Derivation (((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) +
      ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb χ⦄) :=
    Derivation.or (Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (h1 | rfl) | (h2 | rfl)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inr rfl)))
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · exact hA₁ a h
    · exact hA₂ a h
  · rw [neg_ax_add, emb_imp]
    exact dor

private lemma provable_imp_neg_to_imp_bot {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡒 ∼ψ)) : Entailment.Provable T (φ 🡒 (ψ 🡒 ⊥)) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d0⟩ := deriv_of_raw d_raw
  have d : Derivation ((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ ∼(Rewriting.emb ψ)⦄) := by
    rwa [emb_imp, emb_neg] at d0
  obtain ⟨d_inv⟩ := deriv_or_inv d
  have d1 : Derivation (((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) +
      ⦃∼(Rewriting.emb ψ), ⊥⦄) :=
    Derivation.contraction d_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with ha | (rfl | rfl)
      · exact Or.inl (Or.inl ha)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr (Or.inl rfl))
  have d2 : Derivation ((∼A).map Rewriting.emb +
      ⦃∼(Rewriting.emb φ), ∼(Rewriting.emb ψ) ⋎ ⊥⦄) :=
    Derivation.contraction (Derivation.or d1) (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (ha | rfl) | rfl
      · exact Or.inl ha
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl))
  refine pullback_of_deriv hA ?_
  rw [emb_imp, emb_imp, emb_bot]
  exact Derivation.or d2

private lemma provable_s_comb {T : Theory ℒₛₑₜ} {φ ψ χ : Sentence ℒₛₑₜ}
    (h₁ : Entailment.Provable T (φ 🡒 (ψ 🡒 χ))) (h₂ : Entailment.Provable T (φ 🡒 ψ)) :
    Entailment.Provable T (φ 🡒 χ) := by
  rcases h₁ with ⟨⟨A₁, hA₁, d₁_raw⟩⟩
  rcases h₂ with ⟨⟨A₂, hA₂, d₂_raw⟩⟩
  obtain ⟨d₁0⟩ := deriv_of_raw d₁_raw
  have d₁ : Derivation ((∼A₁).map Rewriting.emb +
      ⦃∼(Rewriting.emb φ) ⋎ (∼(Rewriting.emb ψ) ⋎ Rewriting.emb χ)⦄) := by
    rwa [emb_imp, emb_imp] at d₁0
  obtain ⟨d₁_inv⟩ := deriv_or_inv d₁
  have d₁a : Derivation (((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) +
      ⦃∼(Rewriting.emb ψ) ⋎ Rewriting.emb χ⦄) :=
    Derivation.contraction d₁_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  obtain ⟨d₁a_inv⟩ := deriv_or_inv d₁a
  have d₁b : Derivation (((∼A₁).map Rewriting.emb + ⦃∼(Rewriting.emb φ), Rewriting.emb χ⦄) +
      ⦃∼(Rewriting.emb ψ)⦄) :=
    Derivation.contraction d₁a_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (h | rfl) | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr (Or.inl rfl))
      · exact Or.inr rfl
      · exact Or.inl (Or.inr (Or.inr rfl)))
  obtain ⟨d₂0⟩ := deriv_of_raw d₂_raw
  have d₂ : Derivation ((∼A₂).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d₂0
  obtain ⟨d₂_inv⟩ := deriv_or_inv d₂
  have d₂' : Derivation (((∼A₂).map Rewriting.emb + ⦃∼(Rewriting.emb φ)⦄) + ⦃Rewriting.emb ψ⦄) :=
    Derivation.contraction d₂_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with h | (rfl | rfl)
      · exact Or.inl (Or.inl h)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr rfl)
  have dcut := Derivation.cut d₂' d₁b
  have dor : Derivation (((∼A₁).map Rewriting.emb + (∼A₂).map Rewriting.emb) +
      ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb χ⦄) :=
    Derivation.or (Derivation.contraction dcut (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with (h2 | rfl) | (h1 | (rfl | rfl))
      · exact Or.inl (Or.inr h2)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inl (Or.inl h1)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)))
  refine pullback_of_deriv (A := A₁ + A₂) ?_ ?_
  · intro a ha
    rcases Multiset.mem_add.mp ha with h | h
    · exact hA₁ a h
    · exact hA₂ a h
  · rw [neg_ax_add, emb_imp]
    exact dor

private lemma provable_contrapose {T : Theory ℒₛₑₜ} {φ ψ : Sentence ℒₛₑₜ}
    (h : Entailment.Provable T (φ 🡒 ψ)) : Entailment.Provable T (∼ψ 🡒 ∼φ) := by
  rcases h with ⟨⟨A, hA, d_raw⟩⟩
  obtain ⟨d0⟩ := deriv_of_raw d_raw
  have d : Derivation ((∼A).map Rewriting.emb + ⦃∼(Rewriting.emb φ) ⋎ Rewriting.emb ψ⦄) := by
    rwa [emb_imp] at d0
  obtain ⟨d_inv⟩ := deriv_or_inv d
  have d1 : Derivation ((∼A).map Rewriting.emb + ⦃∼(∼(Rewriting.emb ψ)), ∼(Rewriting.emb φ)⦄) :=
    Derivation.contraction d_inv (by
      intro x hx
      simp only [Multiset.atom, Multiset.mem_add, Multiset.mem_singleton] at hx ⊢
      rcases hx with ha | (rfl | rfl)
      · exact Or.inl ha
      · exact Or.inr (Or.inr rfl)
      · exact Or.inr (Or.inl (neg_neg_sf _).symm))
  refine pullback_of_deriv hA ?_
  rw [emb_imp, emb_neg, emb_neg]
  exact Derivation.or d1

private lemma godel_second_incompleteness {T : Theory ℒₛₑₜ}
    (P : SetTheorySentence → SetTheorySentence)
    (hCon : ¬ Entailment.Provable T ⊥)
    (hD1 : ∀ φ, Entailment.Provable T φ → Entailment.Provable T (P φ))
    (hD2 : ∀ φ ψ, Entailment.Provable T (P (φ 🡒 ψ) 🡒 (P φ 🡒 P ψ)))
    (hD3 : ∀ φ, Entailment.Provable T (P φ 🡒 P (P φ)))
    {G : SetTheorySentence} (hDiag : Entailment.Provable T (G 🡘 ∼P G)) :
    ¬ Entailment.Provable T (∼P ⊥) := by
  intro hNotPBot
  have hG_to_nPG : Entailment.Provable T (G 🡒 ∼P G) := provable_iff_mp hDiag
  have hnPG_to_G : Entailment.Provable T (∼P G 🡒 G) := provable_iff_mpr hDiag
  have h1 : Entailment.Provable T (G 🡒 (P G 🡒 ⊥)) := provable_imp_neg_to_imp_bot hG_to_nPG
  have h2 : Entailment.Provable T (P (G 🡒 (P G 🡒 ⊥))) := hD1 _ h1
  have h3 : Entailment.Provable T (P G 🡒 P (P G 🡒 ⊥)) := provable_mp (hD2 _ _) h2
  have h4 : Entailment.Provable T (P G 🡒 (P (P G) 🡒 P ⊥)) :=
    provable_imp_trans h3 (hD2 _ _)
  have h5 : Entailment.Provable T (P G 🡒 P ⊥) := provable_s_comb h4 (hD3 G)
  have h6 : Entailment.Provable T (∼P ⊥ 🡒 ∼P G) := provable_contrapose h5
  have h7 : Entailment.Provable T (∼P ⊥ 🡒 G) := provable_imp_trans h6 hnPG_to_G
  have hG : Entailment.Provable T G := provable_mp h7 hNotPBot
  have hPG : Entailment.Provable T (P G) := hD1 G hG
  have hnPG : Entailment.Provable T (∼P G) := provable_mp hG_to_nPG hG
  exact hCon (provable_cut_bot hPG hnPG)

end Helpers

theorem main : H1 → H2 → H3 → H4 → OMA.R_Constant14_c14_upper_bound_R1.H2 := by
  intro h1 h2 h3 h4 hConZFC
  obtain ⟨n, hn, hnz, M₀, ⟨I, hI_init, hI_step, hI_halt⟩,
    code, idx, f, P, hf, hdiag_code, hD1, hD2, hD3, hSim₀⟩ := h1
  let _ : NeZero n := hnz
  let M : BusyBeaver.Machine (Fin 2) (Fin 230) :=
    fun (q : Fin 230) (s : Fin 2) =>
      if h : q.val < n then
        (M₀ ⟨q.val, h⟩ s).map (fun p => (p.1.map (Fin.castLE hn), p.2))
      else none
  have hM₀_incons : M₀.IsHalting → FFL.Entailment.Provable 𝗭𝗙𝗖 ⊥ :=
    halting_implies_bot M₀ I hI_init hI_step hI_halt
  have hNotHalts : ¬ M.IsHalting := fun hH =>
    hConZFC (hM₀_incons ((padMachine_isHalting_iff hn M₀).mp hH))
  let B : SetTheorySentence → SetTheorySentence :=
    fun a => ∃¹ (Constant14.numeral (code a) ⋏ P)
  obtain ⟨Q, hQ⟩ := h2 f hf P
  let R : SetTheorySemisentence 1 := ∼Q
  let G : SetTheorySentence := ∃¹ (Constant14.numeral (idx R) ⋏ R)
  have hBG_eq : B G = ∃¹ (Constant14.numeral (f (idx R)) ⋏ P) := by
    dsimp only [B, G]
    rw [hdiag_code R]
  have hG_diag : FFL.Entailment.Provable 𝗭𝗙𝗖 (G 🡘 ∼B G) := by
    refine h3 (idx R) Q (B G) ?_
    rw [hBG_eq]
    exact hQ (idx R)
  have hNotNBBot : ¬ FFL.Entailment.Provable 𝗭𝗙𝗖 (∼B ⊥) :=
    godel_second_incompleteness B hConZFC hD1 hD2 hD3 hG_diag
  have hPadZFC : FFL.Entailment.Provable 𝗭𝗙𝗖 (Constant14.halts M₀ 🡒 Constant14.halts M) :=
    h4 n 230 hn M₀
  have hSim : FFL.Entailment.Provable 𝗭𝗙𝗖 (B ⊥ 🡒 Constant14.halts M) :=
    provable_imp_trans hSim₀ hPadZFC
  have hRefl : FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M 🡒 ∼B ⊥) :=
    provable_contrapose hSim
  have hNotRefute : ¬ FFL.Entailment.Provable 𝗭𝗙𝗖 (∼Constant14.halts M) := fun hPrf =>
    hNotNBBot (provable_mp hRefl hPrf)
  exact ⟨M, hNotHalts, hNotRefute⟩

end OMA.R_Constant14_c14_upper_bound_R1_H2_R2
