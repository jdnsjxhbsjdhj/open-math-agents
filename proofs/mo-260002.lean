import OMAStatements.S_mo_260002
import Mathlib

-- Credit: @pankajarm

open OMA.S_mo_260002

namespace OMA.P_mo_260002

theorem bp_succ (π : Nat → Bool) (k : Nat) :
    branchPrefix π (k+1) = branchPrefix π k ++ [π k] := rfl

theorem bp_length (π : Nat → Bool) (k : Nat) : (branchPrefix π k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [bp_succ, ih]

theorem bp_of_prefix (π : Nat → Bool) (v : List Bool)
    (hv : ∀ i (h : i < v.length), π i = v[i]) : branchPrefix π v.length = v := by
  induction v using List.reverseRecOn with
  | nil => rfl
  | append_singleton v b ih =>
    have h1 : branchPrefix π v.length = v := by
      apply ih
      intro i h
      rw [hv i (by simp; omega), List.getElem_append_left h]
    have h2 : π v.length = b := by
      rw [hv v.length (by simp)]; simp
    rw [List.length_append, List.length_singleton, bp_succ, h1, h2]

theorem branch_through (f : Nat → List Bool) (b : Nat → Bool)
    (hf : ∀ n, f (n+1) = f n ++ [b n]) :
    ∃ π : Nat → Bool, ∀ n, branchPrefix π ((f 0).length + n) = f n := by
  refine ⟨fun i => if h : i < (f 0).length then (f 0)[i] else b (i - (f 0).length), ?_⟩
  intro n
  induction n with
  | zero =>
    apply bp_of_prefix
    intro i h
    simp [h]
  | succ n ih =>
    rw [← Nat.add_assoc, bp_succ, ih, hf n]
    simp

theorem chain_exists {P : List Bool → Prop} (step : ∀ u, P u → ∃ b, P (u ++ [b]))
    (v : List Bool) (hv : P v) :
    ∃ f : Nat → List Bool, ∃ b : Nat → Bool, f 0 = v ∧ (∀ n, f (n+1) = f n ++ [b n]) ∧
      ∀ n, P (f n) := by
  choose g hg using step
  let F : Nat → {u // P u} := fun n =>
    Nat.rec (motive := fun _ => {u // P u}) ⟨v, hv⟩
      (fun _ s => ⟨s.1 ++ [g s.1 s.2], hg s.1 s.2⟩) n
  exact ⟨fun n => (F n).1, fun n => g (F n).1 (F n).2, rfl, fun n => rfl, fun n => (F n).2⟩

theorem inv_lemma {S : Type} (ρ : List Bool → S) (P : S → Prop) (h0 : P (ρ []))
    (hs : ∀ w, P (ρ w) → P (ρ (w ++ [false])) ∧ P (ρ (w ++ [true]))) : ∀ w, P (ρ w) := by
  intro w
  induction w using List.reverseRecOn with
  | nil => exact h0
  | append_singleton w b ih =>
    cases b
    · exact (hs w ih).1
    · exact (hs w ih).2

/-! automata over an arbitrary finite state type -/
def ofEquiv {S : Type} {N : Nat} (e : S ≃ Fin N) (m : Nat) (init : S → Bool)
    (delta : S → Fin m → S → S → Bool) (acc : S → Bool) : BuchiTreeAuto where
  numStates := N
  numAlpha := m
  init q := init (e.symm q)
  delta q a l r := delta (e.symm q) a (e.symm l) (e.symm r)
  acc q := acc (e.symm q)

theorem lang_ofEquiv {S : Type} {N : Nat} (e : S ≃ Fin N) (m : Nat) (init : S → Bool)
    (delta : S → Fin m → S → S → Bool) (acc : S → Bool) (t : InfTree m) :
    Lang (ofEquiv e m init delta acc) t ↔ ∃ ρ : List Bool → S, init (ρ []) = true ∧
      (∀ w, delta (ρ w) (t w) (ρ (w ++ [false])) (ρ (w ++ [true])) = true) ∧
      (∀ (π : Nat → Bool) (k : Nat), ∃ j, k ≤ j ∧ acc (ρ (branchPrefix π j)) = true) := by
  constructor
  · rintro ⟨ρ, ⟨h1, h2⟩, h3⟩
    exact ⟨fun w => e.symm (ρ w), h1, h2, h3⟩
  · rintro ⟨ρ, h1, h2, h3⟩
    refine ⟨fun w => e (ρ w), ⟨?_, ?_⟩, ?_⟩
    · simpa [ofEquiv] using h1
    · intro w; simpa [ofEquiv] using h2 w
    · intro π k; simpa [ofEquiv] using h3 π k

theorem part1 : ∃ decideNonEmpty : BuchiTreeAuto → Bool,
    ∀ A : BuchiTreeAuto, decideNonEmpty A = true ↔ ∃ t : InfTree A.numAlpha, Lang A t := by
  classical
  exact ⟨fun A => decide (∃ t : InfTree A.numAlpha, Lang A t), fun A => by simp⟩

theorem part2 (A : BuchiTreeAuto) (hne : ∃ t : InfTree A.numAlpha, Lang A t) :
    ∃ t : InfTree A.numAlpha, Lang A t ∧ IsRegularTree t := by
  classical
  obtain ⟨t, ρ, ⟨hinit, hrun⟩, hacc⟩ := hne
  let r : List Bool → List Bool → Prop := fun u v => A.acc (ρ v) = false ∧ ∃ b, u = v ++ [b]
  have hwf : ∀ v, Acc r v := by
    intro v
    by_contra hv
    have step : ∀ u, ¬ Acc r u → ∃ b, ¬ Acc r (u ++ [b]) := by
      intro u hu
      by_contra hcon
      push Not at hcon
      apply hu
      constructor
      rintro y ⟨_, b, rfl⟩
      exact hcon b
    have stepacc : ∀ u, ¬ Acc r u → A.acc (ρ u) = false := by
      intro u hu
      by_contra hcon
      apply hu
      constructor
      rintro y ⟨hy, _, _⟩
      exact absurd hy hcon
    obtain ⟨f, b, hf0, hfs, hfP⟩ := chain_exists step v hv
    obtain ⟨π, hπ⟩ := branch_through f b hfs
    obtain ⟨j, hj, hja⟩ := hacc π (f 0).length
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [hπ n, stepacc _ (hfP n)] at hja
    exact Bool.false_ne_true hja
  obtain ⟨rk, hrk⟩ : ∃ rk : List Bool → Ordinal.{0},
      ∀ v b, A.acc (ρ v) = false → rk (v ++ [b]) < rk v :=
    ⟨fun w => (hwf w).rank, fun v b h => Acc.rank_lt_of_rel (hwf v) ⟨h, b, rfl⟩⟩
  have hWF : WellFounded (InvImage (· < ·) rk) := InvImage.wf rk wellFounded_lt
  have hex : ∀ q : Fin A.numStates, ∃ w' : List Bool,
      ∀ w, ρ w = q → ρ w' = q ∧ ¬ rk w < rk w' := by
    intro q
    by_cases h : ∃ w, ρ w = q
    · refine ⟨hWF.min {w | ρ w = q} h, fun w hw => ⟨hWF.min_mem {w | ρ w = q} h, ?_⟩⟩
      exact hWF.not_lt_min {w | ρ w = q} hw
    · exact ⟨[], fun w hw => absurd ⟨w, hw⟩ h⟩
  choose wq hwq using hex
  let stepL : Fin A.numStates → Fin A.numStates := fun q => ρ (wq q ++ [false])
  let stepR : Fin A.numStates → Fin A.numStates := fun q => ρ (wq q ++ [true])
  let st : List Bool → Fin A.numStates := fun w =>
    w.foldl (fun s b => if b then stepR s else stepL s) (ρ [])
  have hst_snoc : ∀ w b, st (w ++ [b]) = ρ (wq (st w) ++ [b]) := by
    intro w b
    cases b <;> simp [st, stepL, stepR, List.foldl_append]
  have hst_range : ∀ w, ∃ u, st w = ρ u := by
    intro w
    induction w using List.reverseRecOn with
    | nil => exact ⟨[], rfl⟩
    | append_singleton w b _ => exact ⟨_, hst_snoc w b⟩
  have hst_fix : ∀ w, ρ (wq (st w)) = st w := by
    intro w
    obtain ⟨u, hu⟩ := hst_range w
    rw [hu]
    exact (hwq (ρ u) u rfl).1
  refine ⟨fun w => t (wq (st w)), ⟨st, ⟨hinit, ?_⟩, ?_⟩, ?_⟩
  · intro w
    have h := hrun (wq (st w))
    rw [hst_fix w] at h
    rw [hst_snoc, hst_snoc]
    exact h
  · intro π k
    by_contra hcon
    push Not at hcon
    let D : Nat → Ordinal.{0} := fun j => rk (wq (st (branchPrefix π j)))
    have hdec : ∀ n, D (k + n + 1) < D (k + n) := by
      intro n
      have hq := hcon (k + n) (Nat.le_add_right k n)
      simp only [Bool.not_eq_true] at hq
      have hq' : A.acc (ρ (wq (st (branchPrefix π (k+n))))) = false := by
        rw [hst_fix]; exact hq
      have h1 := hrk _ (π (k+n)) hq'
      have h2 := (hwq (ρ (wq (st (branchPrefix π (k + n))) ++ [π (k + n)]))
        (wq (st (branchPrefix π (k + n))) ++ [π (k + n)]) rfl).2
      show rk (wq (st (branchPrefix π (k + n + 1)))) < rk (wq (st (branchPrefix π (k + n))))
      rw [bp_succ, hst_snoc]
      exact lt_of_le_of_lt (not_lt.mp h2) h1
    have key : ∀ o : Ordinal.{0}, ∀ n, D (k + n) ≠ o := fun o =>
      WellFounded.induction (C := fun o => ∀ n, D (k + n) ≠ o) wellFounded_lt o
        (fun o ih n hn => ih (D (k + n + 1)) (hn ▸ hdec n) (n + 1) rfl)
    exact key _ 0 rfl
  · exact ⟨A.numStates, ρ [], stepL, stepR, fun q => t (wq q), fun w => rfl⟩

def uInit (A1 A2 : BuchiTreeAuto) : Fin A1.numStates ⊕ Fin A2.numStates → Bool :=
  Sum.elim A1.init A2.init

def uAcc (A1 A2 : BuchiTreeAuto) : Fin A1.numStates ⊕ Fin A2.numStates → Bool :=
  Sum.elim A1.acc A2.acc

def uDelta (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    Fin A1.numStates ⊕ Fin A2.numStates → Fin A1.numAlpha →
    Fin A1.numStates ⊕ Fin A2.numStates → Fin A1.numStates ⊕ Fin A2.numStates → Bool :=
  fun x a y z =>
    Sum.elim
      (fun q => Sum.elim (fun l => Sum.elim (fun r => A1.delta q a l r) (fun _ => false) z)
        (fun _ => false) y)
      (fun q => Sum.elim (fun _ => false)
        (fun l => Sum.elim (fun _ => false) (fun r => A2.delta q (a.cast h) l r) z) y) x

theorem part3 (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
      ∀ t : InfTree A1.numAlpha,
        Lang A (fun w => (t w).cast hA.symm) ↔
        Lang A1 t ∨ Lang A2 (fun w => (t w).cast h) := by
  refine ⟨ofEquiv finSumFinEquiv A1.numAlpha (uInit A1 A2) (uDelta A1 A2 h) (uAcc A1 A2), rfl,
    fun t => ?_⟩
  show Lang (ofEquiv _ _ _ _ _) t ↔ _
  rw [lang_ofEquiv]
  constructor
  · rintro ⟨ρ, hi, hr, ha⟩
    rcases h0 : ρ [] with q0 | q0
    · left
      have hall : ∀ w, ∃ q, ρ w = Sum.inl q := by
        apply inv_lemma ρ (fun s => ∃ q, s = Sum.inl q) ⟨q0, h0⟩
        rintro w ⟨q, hq⟩
        have := hr w
        rw [hq] at this
        rcases hl : ρ (w ++ [false]) with l | l <;> rcases hr' : ρ (w ++ [true]) with r | r <;>
          rw [hl, hr'] at this <;> simp [uDelta] at this ⊢
      choose ρ1 hρ1 using hall
      refine ⟨ρ1, ⟨?_, ?_⟩, ?_⟩
      · have := hi; rw [hρ1] at this; simpa [uInit] using this
      · intro w; have := hr w; rw [hρ1, hρ1, hρ1] at this; simpa [uDelta] using this
      · intro π k; obtain ⟨j, hj, hja⟩ := ha π k; rw [hρ1] at hja
        exact ⟨j, hj, by simpa [uAcc] using hja⟩
    · right
      have hall : ∀ w, ∃ q, ρ w = Sum.inr q := by
        apply inv_lemma ρ (fun s => ∃ q, s = Sum.inr q) ⟨q0, h0⟩
        rintro w ⟨q, hq⟩
        have := hr w
        rw [hq] at this
        rcases hl : ρ (w ++ [false]) with l | l <;> rcases hr' : ρ (w ++ [true]) with r | r <;>
          rw [hl, hr'] at this <;> simp [uDelta] at this ⊢
      choose ρ1 hρ1 using hall
      refine ⟨ρ1, ⟨?_, ?_⟩, ?_⟩
      · have := hi; rw [hρ1] at this; simpa [uInit] using this
      · intro w; have := hr w; rw [hρ1, hρ1, hρ1] at this; simpa [uDelta] using this
      · intro π k; obtain ⟨j, hj, hja⟩ := ha π k; rw [hρ1] at hja
        exact ⟨j, hj, by simpa [uAcc] using hja⟩
  · rintro (⟨ρ, ⟨hi, hr⟩, ha⟩ | ⟨ρ, ⟨hi, hr⟩, ha⟩)
    · refine ⟨fun w => Sum.inl (ρ w), by simpa [uInit] using hi, fun w => ?_, fun π k => ?_⟩
      · simpa [uDelta] using hr w
      · obtain ⟨j, hj, hja⟩ := ha π k; exact ⟨j, hj, by simpa [uAcc] using hja⟩
    · refine ⟨fun w => Sum.inr (ρ w), by simpa [uInit] using hi, fun w => ?_, fun π k => ?_⟩
      · simpa [uDelta] using hr w
      · obtain ⟨j, hj, hja⟩ := ha π k; exact ⟨j, hj, by simpa [uAcc] using hja⟩

def nfl (A1 A2 : BuchiTreeAuto) (q1 : Fin A1.numStates) (q2 : Fin A2.numStates) (f : Bool) :
    Bool := if f then !(A2.acc q2) else A1.acc q1

def flagGo (g : List Bool → Bool → Bool) : List Bool → Bool → List Bool → Bool
  | _, f, [] => f
  | pref, f, b :: rest => flagGo g (pref ++ [b]) (g pref f) rest

theorem flagGo_snoc (g : List Bool → Bool → Bool) : ∀ (rest pref : List Bool) (f b : Bool),
    flagGo g pref f (rest ++ [b]) = g (pref ++ rest) (flagGo g pref f rest) := by
  intro rest
  induction rest with
  | nil => intro pref f b; simp [flagGo]
  | cons c rest ih =>
    intro pref f b
    simp only [List.cons_append, flagGo]
    rw [ih]
    simp

theorem part4 (A1 A2 : BuchiTreeAuto) (h : A1.numAlpha = A2.numAlpha) :
    ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = A1.numAlpha,
      ∀ t : InfTree A1.numAlpha,
        Lang A (fun w => (t w).cast hA.symm) ↔
        Lang A1 t ∧ Lang A2 (fun w => (t w).cast h) := by
  classical
  let S := Fin A1.numStates × Fin A2.numStates × Bool
  refine ⟨ofEquiv (Fintype.equivFin S) A1.numAlpha
    (fun x => decide (A1.init x.1 = true ∧ A2.init x.2.1 = true ∧ x.2.2 = false))
    (fun x a y z => decide (A1.delta x.1 a y.1 z.1 = true ∧
        A2.delta x.2.1 (a.cast h) y.2.1 z.2.1 = true ∧
        y.2.2 = nfl A1 A2 x.1 x.2.1 x.2.2 ∧ z.2.2 = nfl A1 A2 x.1 x.2.1 x.2.2))
    (fun x => decide (x.2.2 = false ∧ A1.acc x.1 = true)), rfl, fun t => ?_⟩
  show Lang (ofEquiv _ _ _ _ _) t ↔ _
  rw [lang_ofEquiv]
  constructor
  · rintro ⟨ρ, hi, hr, ha⟩
    simp only [decide_eq_true_eq] at hi hr ha
    have hflag : ∀ (π : Nat → Bool) i, (ρ (branchPrefix π (i+1))).2.2 =
        nfl A1 A2 (ρ (branchPrefix π i)).1 (ρ (branchPrefix π i)).2.1
          (ρ (branchPrefix π i)).2.2 := by
      intro π i
      rw [bp_succ]
      cases π i
      · exact (hr _).2.2.1
      · exact (hr _).2.2.2
    refine ⟨⟨fun w => (ρ w).1, ⟨hi.1, fun w => (hr w).1⟩, fun π k => ?_⟩,
      ⟨fun w => (ρ w).2.1, ⟨hi.2.1, fun w => (hr w).2.1⟩, fun π k => ?_⟩⟩
    · obtain ⟨j, hj, hja⟩ := ha π k
      exact ⟨j, hj, hja.2⟩
    · obtain ⟨j1, hj1, hja1⟩ := ha π k
      have hT : (ρ (branchPrefix π (j1 + 1))).2.2 = true := by
        rw [hflag, hja1.1]; simp [nfl, hja1.2]
      obtain ⟨j2, hj2, hja2⟩ := ha π (j1 + 1)
      by_contra hcon
      push Not at hcon
      have hall : ∀ n, (ρ (branchPrefix π (j1 + 1 + n))).2.2 = true := by
        intro n
        induction n with
        | zero => exact hT
        | succ n ih =>
          rw [← Nat.add_assoc, hflag, ih]
          have := hcon (j1 + 1 + n) (by omega)
          simp only [Bool.not_eq_true] at this
          simp [nfl, this]
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj2
      rw [hall n] at hja2
      exact absurd hja2.1 (by simp)
  · rintro ⟨⟨ρ1, ⟨hi1, hr1⟩, ha1⟩, ⟨ρ2, ⟨hi2, hr2⟩, ha2⟩⟩
    let g : List Bool → Bool → Bool := fun pref f => nfl A1 A2 (ρ1 pref) (ρ2 pref) f
    let F : List Bool → Bool := fun w => flagGo g [] false w
    have hF : ∀ w b, F (w ++ [b]) = g w (F w) := by
      intro w b
      simp only [F]
      rw [flagGo_snoc]
      simp
    refine ⟨fun w => (ρ1 w, ρ2 w, F w), ?_, fun w => ?_, fun π k => ?_⟩
    · simp only [decide_eq_true_eq]
      exact ⟨hi1, hi2, rfl⟩
    · simp only [decide_eq_true_eq]
      exact ⟨hr1 w, hr2 w, hF w false, hF w true⟩
    · simp only [decide_eq_true_eq]
      have hFs : ∀ i, F (branchPrefix π (i+1)) = g (branchPrefix π i) (F (branchPrefix π i)) :=
        fun i => by rw [bp_succ, hF]
      have hA : ∃ i0, k ≤ i0 ∧ F (branchPrefix π i0) = false := by
        by_contra hcon
        push Not at hcon
        obtain ⟨j, hj, hja⟩ := ha2 π k
        have h1 := hcon j hj
        have h2 := hcon (j+1) (by omega)
        rw [hFs] at h2
        simp only [Bool.not_eq_false] at h1 h2
        simp [g, nfl, h1, hja] at h2
      obtain ⟨i0, hi0, hFi0⟩ := hA
      by_contra hcon
      push Not at hcon
      have hall : ∀ n, F (branchPrefix π (i0 + n)) = false := by
        intro n
        induction n with
        | zero => exact hFi0
        | succ n ih =>
          rw [← Nat.add_assoc, hFs, ih]
          have := hcon (i0 + n) (by omega) ih
          simp only [Bool.not_eq_true] at this
          simp [g, nfl, this]
      obtain ⟨j, hj, hja⟩ := ha1 π i0
      obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
      have := hcon (i0 + n) (by omega) (hall n)
      rw [hja] at this
      exact absurd rfl this

theorem part5 (A : BuchiTreeAuto) (m' : Nat) (f : Fin A.numAlpha → Fin m') :
    ∃ A' : BuchiTreeAuto, ∃ hA : A'.numAlpha = m',
      ∀ t' : InfTree m',
        Lang A' (fun w => (t' w).cast hA.symm) ↔
        ∃ t : InfTree A.numAlpha, (∀ w : List Bool, f (t w) = t' w) ∧ Lang A t := by
  classical
  refine ⟨⟨A.numStates, m', A.init,
    fun q a' l r => decide (∃ a, f a = a' ∧ A.delta q a l r = true), A.acc⟩, rfl,
    fun t' => ?_⟩
  show Lang (BuchiTreeAuto.mk _ _ _ _ _) t' ↔ _
  constructor
  · rintro ⟨ρ, ⟨hi, hr⟩, ha⟩
    have hr' : ∀ w, ∃ a, f a = t' w ∧
        A.delta (ρ w) a (ρ (w ++ [false])) (ρ (w ++ [true])) = true :=
      fun w => of_decide_eq_true (hr w)
    choose tt htt using hr'
    exact ⟨tt, fun w => (htt w).1, ρ, ⟨hi, fun w => (htt w).2⟩, ha⟩
  · rintro ⟨t, hf, ρ, ⟨hi, hr⟩, ha⟩
    exact ⟨ρ, ⟨hi, fun w => decide_eq_true ⟨t w, hf w, hr w⟩⟩, ha⟩

abbrev A6 : BuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  init q := decide (q = 0)
  delta q a l r := decide ((q = 0 ∧ ((a = 1 ∧ l = 1 ∧ r = 1) ∨ (l = 0 ∧ r = 1) ∨
    (l = 1 ∧ r = 0))) ∨ (q = 1 ∧ l = 1 ∧ r = 1))
  acc q := decide (q = 1)

theorem part6a : ∃ A : BuchiTreeAuto, ∃ hA : A.numAlpha = 2,
    ∀ t : InfTree 2,
      Lang A (fun w => (t w).cast hA.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  refine ⟨A6, rfl, fun t => ?_⟩
  change Lang A6 t ↔ _
  constructor
  · rintro ⟨ρ, ⟨hi, hr⟩, ha⟩
    by_contra hno
    push Not at hno
    have ht : ∀ w, t w = 0 := fun w => Fin.ext (by have := hno w; omega)
    have hi' : ρ [] = 0 := of_decide_eq_true hi
    have step : ∀ u, ρ u = 0 → ∃ b, ρ (u ++ [b]) = 0 := by
      intro u hu
      have := of_decide_eq_true (hr u)
      rw [hu, ht u] at this
      rcases this with ⟨_, h1 | h1 | h1⟩ | ⟨h1, _⟩
      · exact absurd h1.1 (by decide : ¬ ((0 : Fin 2) = 1))
      · exact ⟨false, h1.1⟩
      · exact ⟨true, h1.2⟩
      · exact absurd h1 (by decide : ¬ ((0 : Fin 2) = 1))
    obtain ⟨f, b, hf0, hfs, hfP⟩ := chain_exists step [] hi'
    obtain ⟨π, hπ⟩ := branch_through f b hfs
    obtain ⟨j, -, hja⟩ := ha π 0
    have := hπ j
    rw [hf0] at this
    simp only [List.length_nil, Nat.zero_add] at this
    have h2 := hfP j
    rw [← this] at h2
    have h3 := of_decide_eq_true hja
    rw [h2] at h3
    exact absurd h3 (by decide : ¬ ((0 : Fin 2) = 1))
  · rintro ⟨w, hw⟩
    have htw : t w = 1 := Fin.ext hw
    refine ⟨fun v => if v <+: w then (0 : Fin 2) else 1, ⟨by simp [A6], fun v => ?_⟩, fun π k => ?_⟩
    · apply decide_eq_true
      by_cases hv : v <+: w
      · by_cases hvw : v = w
        · subst hvw
          have hn : ∀ b, ¬ (v ++ [b]) <+: v := fun b hb => by
            have := hb.length_le; simp at this
          simp [hv, hn, htw]
        · obtain ⟨u, rfl⟩ := hv
          cases u with
          | nil => simp at hvw
          | cons c rest =>
            cases c <;> simp
      · have hn : ∀ b, ¬ (v ++ [b]) <+: w := fun b hb =>
          hv (List.IsPrefix.trans (List.prefix_append v [b]) hb)
        simp [hv, hn]
    · refine ⟨k + w.length + 1, by omega, ?_⟩
      have hn : ¬ branchPrefix π (k + w.length + 1) <+: w := fun hb => by
        have := hb.length_le; rw [bp_length] at this; omega
      simp [A6, hn]

theorem go_snoc (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) :
    ∀ (rest pref : List Bool) (q : Fin D.numStates) (b : Bool),
    detRun.go D t pref q (rest ++ [b]) =
      (if b then (D.delta (detRun.go D t pref q rest) (t (pref ++ rest))).2
       else (D.delta (detRun.go D t pref q rest) (t (pref ++ rest))).1) := by
  intro rest
  induction rest with
  | nil => intro pref q b; simp [detRun.go]
  | cons c rest ih =>
    intro pref q b
    simp only [List.cons_append, detRun.go]
    rw [ih]
    simp

theorem detRun_eq (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) :
    detRun D t w = detRun.go D t [] D.q0 w := by
  cases w <;> rfl

theorem detRun_snoc (D : DetBuchiTreeAuto) (t : InfTree D.numAlpha) (w : List Bool) (b : Bool) :
    detRun D t (w ++ [b]) =
      (if b then (D.delta (detRun D t w) (t w)).2 else (D.delta (detRun D t w) (t w)).1) := by
  rw [detRun_eq, detRun_eq, go_snoc]
  simp

theorem detRun_agree (D : DetBuchiTreeAuto) (t t' : InfTree D.numAlpha) (π : Nat → Bool)
    (h : ∀ i, t (branchPrefix π i) = t' (branchPrefix π i)) :
    ∀ j, detRun D t (branchPrefix π j) = detRun D t' (branchPrefix π j) := by
  intro j
  induction j with
  | zero => rfl
  | succ j ih => rw [bp_succ, detRun_snoc, detRun_snoc, ih, h]

abbrev D6 : DetBuchiTreeAuto where
  numStates := 2
  numAlpha := 2
  q0 := 0
  delta q a := if q = 0 ∧ a = 0 then (0, 0) else (1, 1)
  acc q := decide (q = 0)

theorem part6b : ∃ D : DetBuchiTreeAuto, ∃ hD : D.numAlpha = 2,
    ∀ t : InfTree 2,
      DetLang D (fun w => (t w).cast hD.symm) ↔ ¬ ∃ w : List Bool, (t w).val = 1 := by
  refine ⟨D6, rfl, fun t => ?_⟩
  change DetLang D6 t ↔ _
  constructor
  · rintro hD ⟨w, hw⟩
    have htw : t w = 1 := Fin.ext hw
    obtain ⟨π, hπ⟩ := branch_through (fun n => w ++ List.replicate n false) (fun _ => false)
      (fun n => by simp [List.replicate_succ'])
    have hst : ∀ n, detRun D6 t (w ++ List.replicate (n+1) false) = 1 := by
      intro n
      induction n with
      | zero =>
        rw [show w ++ List.replicate (0+1) false = w ++ [false] from rfl, detRun_snoc, htw]
        simp [D6]
      | succ n ih =>
        rw [List.replicate_succ', ← List.append_assoc, detRun_snoc, ih]
        simp [D6]
    obtain ⟨j, hj, hja⟩ := hD π (w.length + 1)
    obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le hj
    have := hπ (n + 1)
    rw [show (w ++ List.replicate 0 false).length = w.length by simp] at this
    rw [show w.length + 1 + n = w.length + (n + 1) by omega, this, hst n] at hja
    revert hja; decide
  · intro hno
    push Not at hno
    have ht : ∀ w, t w = 0 := fun w => Fin.ext (by have := hno w; omega)
    have hst : ∀ w, detRun D6 t w = 0 := by
      intro w
      induction w using List.reverseRecOn with
      | nil => rfl
      | append_singleton w b ih =>
        rw [detRun_snoc, ih, ht]
        cases b <;> simp [D6]
    intro π k
    exact ⟨k, le_refl k, by rw [hst]; decide⟩

theorem part6c : ∀ (D : DetBuchiTreeAuto) (hD : D.numAlpha = 2),
    ¬ ∀ t : InfTree 2,
      DetLang D (fun w => (t w).cast hD.symm) ↔ ∃ w : List Bool, (t w).val = 1 := by
  classical
  intro D hD h
  have h0 := (h (fun _ => 0)).not.mpr (by simp)
  unfold DetLang at h0
  push Not at h0
  obtain ⟨π, k, hk⟩ := h0
  let v := branchPrefix π k ++ [!π k]
  have hv : ∀ i, branchPrefix π i ≠ v := by
    intro i hi
    by_cases hik : i = k + 1
    · subst hik
      rw [bp_succ] at hi
      simp [v] at hi
    · have := congrArg List.length hi
      simp [v, bp_length] at this
      omega
  let t1 : List Bool → Fin 2 := fun w => if w = v then 1 else 0
  have h1 := (h t1).mpr ⟨v, by simp [t1]⟩
  obtain ⟨j, hj, hja⟩ := h1 π k
  have hag := detRun_agree D (fun w => Fin.cast hD.symm (t1 w))
    (fun _ => Fin.cast hD.symm (0 : Fin 2)) π (fun i => by simp [t1, hv i]) j
  rw [hag] at hja
  exact hk j hj hja

end OMA.P_mo_260002

theorem OMA.solution : type_of% @OMA.S_mo_260002.main := by
  exact ⟨OMA.P_mo_260002.part1, OMA.P_mo_260002.part2, OMA.P_mo_260002.part3,
    OMA.P_mo_260002.part4, OMA.P_mo_260002.part5, OMA.P_mo_260002.part6a,
    OMA.P_mo_260002.part6b, OMA.P_mo_260002.part6c⟩
